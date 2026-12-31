import OMAReductions.R_oeis_a284670_R1_H2_R2

-- Credit: @charlesbreeze
-- Credit: @Gonhog-Creator (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406906
-- Credit: @sntntHb (statement)
-- Source: https://oeis.org/A284670
-- Credit: AllInStride (numerical check reported in the parent, note 1046136)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52a1ba40149fa6f3904b15ea4cc76cdb72421dcf/proofs/oeis-a284670.R1.H1.lean
-- The earlier proof uses digit membership for the preceding range.
-- Here a verified lookup table records three digits at a time. The walk
-- keeps only the last 180 decimal places and stops once all digits occur.

-- Credit: Gemini Neon (five-triple checker and bridge drafts), GPT-6 (design, review and verification)

namespace PandigitalBand

def packedTable : Nat := 0x80300a0240882108220480a01c0300e0340c8310c2304c0b01a0380a02c0a8290a2284a0a8190340b0240982509224490a4188320a8260882308a22488a2184310a42508c2108621484a1182308a22488a2188220c82a0981304a1244892148320481a0580b02a0a4288a1282a0680a0380701a0641886118260580e01c0300e0340c8310c2304c0b01c010060140481104210440901e0180601c0681906218460981d014070140581505214450941c812068160481304a12448921c4110641504c1104611444911c2108621484a1184210c42909c110461144491144310441905c090260942489124290640903c050160541485114250540d01a0380a02c0a8290a2284a0a81e0180601c0681906218460981a0180200c0280902208420881b01c0300c0380d0320c4308c1a81a0280e0280b02a0a4288a1a4190240d02c0902609424891a2188220c82a0982208c22889a1184210c4290942308421885a0982208c2288922288620883a0581204c1284912248520c8190340b0240982509224490a41d014070140581505214450941b01c0300c0380d0320c4308c190140300401805012044108419816038060180701a0641886194150340501c050160541485192148320481a0581204c12849911443104419054130441184590942308421885212846108439054130441184511244510c4188320a8260882308a22488a21c812068160481304a12448921a81a0280e0280b02a0a4288a19816038060180701a064188618812028060080300a024088218c1302c0700c0300e0340c8318a1282a0680a0380a02c0a8298912429064090340b024098258892228862088320a826088238852128461084310a42508c2184310a42508c2108621484a11c4110641504c1104611444911a4190240d02c090260942489194150340501c05016054148518c1302c0700c0300e0340c83184110240500c010060140481186118260580e0180601c0681985114250540d014070140581584912248520c812068160481384511244510c4110641504c1182308a22488a2188220c82a09c2108621484a1184210c42909a2188220c82a0982208c2288992148320481a0581204c128498a1282a0680a0380a02c0a82986118260580e0180601c0681982108220480a0180200c028098310c2304c0b01c0300c0380d8290a2284a0a81a0280e0280b82509224490a4190240d02c0981304a1244892148320481a05c110461144491144310441905a1184210c429094230842188591144310441905413044118458912429064090340b0240982585114250540d01407014058158310c2304c0b01c0300c0380d811042104409014030040180581906218460981603806018078150521445094150340501c0580b02a0a4288a1282a0680a03c090260942489124290640903a0982208c228892228862088390942308421885212846108438892228862088320a8260882384912248520c81206816048138290a2284a0a81a0280e0280b8190621846098160380601807809022084208812028060080380d0320c4308c1302c0700c0380701a0641886118260580e01c050160541485114250540d01a0581204c1284912248520c819054130441184511244510c418852128461084310a42508c2184511244510c4110641504c1182509224490a4190240d02c098150521445094150340501c0580d0320c4308c1302c0700c038050120441084110240500c01
def tri (x : Nat) : Nat := (packedTable >>> ((x % 1000)*10)) % 1024
def see : Nat → Nat → Nat → Bool
  | 0, _, m => m == 1023
  | f + 1, x, m => m == 1023 || see f (x / 1000) (m ||| tri x)

def modLim : Nat := 10^180
def fastSee : Nat → Nat → Nat → Bool
  | 0, _, m => m == 1023
  | f+1, x, m => m == 1023 || fastSee f (x / 1000000000000000)
       (m ||| tri x ||| tri (x / 1000) ||| tri (x / 1000000) ||| tri (x / 1000000000) ||| tri (x / 1000000000000))

def walk : Nat → Nat → Bool
  | 0, _ => true
  | n+1, x => fastSee 12 x 0 && walk n ((x*5)%modLim)

def block : ℕ → ℕ
  | 0 => 5 ^ 10001 % modLim
  | i + 1 => (block i * (5 ^ 20000 % modLim)) % modLim

def start (i : ℕ) := block (i / 4) * (5 ^ (5000 * (i % 4)) % modLim) % modLim

def Band (i : ℕ) : Prop := walk 5000 (start i) = true

def Span (a n : ℕ) : Prop := ∀ i, a ≤ i → i < a + n → Band i

private theorem single (a : ℕ) (h : Band a) : Span a 1 := by
  intro i lo hi
  rwa [show i = a by omega]

private theorem join (a n k : ℕ) (h : Span a n) (g : Span (a+n) k) : Span a (n+k) := by
  intro i lo hi
  by_cases t : i < a+n
  · exact h i lo t
  · exact g i (by omega) (by omega)

-- The ten bits starting at offset 10i mark the digits of the
-- zero-padded three-place expansion of i. Verify all 1000 entries.
private def correct (i : ℕ) : Bool :=
  tri i == (2 ^ (i % 10) ||| 2 ^ (i / 10 % 10) ||| 2 ^ (i / 100 % 10))

private def tableOK : ℕ → Bool
  | 0 => true
  | n+1 => correct n && tableOK n

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem checked : tableOK 1000 = true := by decide +kernel

private theorem table_entry (n i : ℕ) (h : tableOK n = true) (hlt : i < n) :
    correct i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [tableOK, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

private lemma tri_spec (x d : ℕ) (hb : (tri x).testBit d = true) :
    d = x % 10 ∨ d = (x / 10) % 10 ∨ d = (x / 100) % 10 := by
  have he := table_entry 1000 (x % 1000) checked (Nat.mod_lt _ (by decide))
  simp only [correct, beq_iff_eq, tri, Nat.mod_mod] at he
  unfold tri at hb
  rw [he] at hb
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hb
  omega


private lemma testBit_of_eq_1023 {m d : ℕ} (hd : d < 10) (hm : (m == 1023) = true) :
    m.testBit d = true := by
  have h : m = 2 ^ 10 - 1 := beq_iff_eq.mp hm
  rw [h, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hd

private lemma digits_unfold_three {y : ℕ} (hy : 1000 ≤ y) :
    Nat.digits 10 y =
      y % 10 :: (y / 10) % 10 :: (y / 100) % 10 :: Nat.digits 10 (y / 1000) := by
  rw [Nat.digits_def' (b := 10) (n := y) (by decide) (by omega)]
  rw [Nat.digits_def' (b := 10) (n := y / 10) (by decide) (by omega)]
  have h1 : y / 10 / 10 = y / 100 := by omega
  rw [h1, Nat.digits_def' (b := 10) (n := y / 100) (by decide) (by omega)]
  have h2 : y / 100 / 10 = y / 1000 := by omega
  rw [h2]

private theorem seen (f x m y d : ℕ) (hd : d < 10) (hsize : 1000 ^ f ≤ y) (hx : x = y % 1000 ^ f)
    (h : see f x m = true) : m.testBit d = true ∨ d ∈ Nat.digits 10 y := by
  induction f generalizing x m y with
  | zero =>
    exact Or.inl (testBit_of_eq_1023 hd h)
  | succ f ih =>
    simp only [see, Bool.or_eq_true] at h
    rcases h with hm | hrec
    · exact Or.inl (testBit_of_eq_1023 hd hm)
    · have hsize' : 1000 ^ f ≤ y / 1000 := by
        rw [Nat.le_div_iff_mul_le (by decide)]
        simpa [pow_succ] using hsize
      have hx' : x / 1000 = (y / 1000) % 1000 ^ f := by
        rw [hx, pow_succ', Nat.mod_mul_right_div_self]
      have hy : 1000 ≤ y := by
        have h1 : 1 ≤ 1000 ^ f := Nat.succ_le_of_lt (pow_pos (by decide) f)
        calc 1000 = 1000 * 1 := by omega
          _ ≤ 1000 * 1000 ^ f := Nat.mul_le_mul_left 1000 h1
          _ = 1000 ^ (f + 1) := (pow_succ' 1000 f).symm
          _ ≤ y := hsize
      rcases ih (x / 1000) (m ||| tri x) (y / 1000) hsize' hx' hrec with hbit | hmem
      · rw [Nat.testBit_or, Bool.or_eq_true] at hbit
        rcases hbit with hm | htri
        · exact Or.inl hm
        · right
          rw [digits_unfold_three hy]
          have hmod : x % 1000 = y % 1000 := by
            rw [hx, pow_succ']
            exact Nat.mod_mod_of_dvd y (dvd_mul_right 1000 (1000 ^ f))
          rcases tri_spec x d htri with h0 | h1 | h2
          · simp [show d = y % 10 by omega]
          · simp [show d = (y / 10) % 10 by omega]
          · simp [show d = (y / 100) % 10 by omega]
      · right
        rw [digits_unfold_three hy]
        simp [hmem]

private theorem fastSee_imp_see (n x m : ℕ) (h : fastSee n x m = true) :
    see (5 * n) x m = true := by
  induction n generalizing x m with
  | zero => exact h
  | succ f ih =>
    simp only [fastSee, Bool.or_eq_true] at h
    have h5 : 5 * (f + 1) = 5 * f + 5 := by omega
    rw [h5]
    rcases h with hm | hrec
    · simp only [see, hm, Bool.true_or]
    · simp only [see, Bool.or_eq_true]
      right; right; right; right; right
      have h1 : x / 1000 / 1000 = x / 1000000 := by rw [Nat.div_div_eq_div_mul]
      have h2 : x / 1000000 / 1000 = x / 1000000000 := by rw [Nat.div_div_eq_div_mul]
      have h3 : x / 1000000000 / 1000 = x / 1000000000000 := by rw [Nat.div_div_eq_div_mul]
      have h4 : x / 1000000000000 / 1000 = x / 1000000000000000 := by rw [Nat.div_div_eq_div_mul]
      rw [h1, h2, h3, h4]
      exact ih _ _ hrec

private theorem block_eq (j : ℕ) : block j = 5 ^ (10001 + 20000 * j) % modLim := by
  induction j with
  | zero => rw [block, Nat.mul_zero, Nat.add_zero]
  | succ j ih =>
    rw [block, ih, show 10001 + 20000 * (j + 1) = 10001 + 20000 * j + 20000 by omega,
        pow_add 5 (10001 + 20000 * j) 20000, ← Nat.mul_mod]

private theorem start_eq (i : ℕ) : start i = 5 ^ (10001 + 5000 * i) % modLim := by
  rw [start, block_eq, ← Nat.mul_mod, ← pow_add,
      show 10001 + 20000 * (i / 4) + 5000 * (i % 4) = 10001 + 5000 * i by omega]

private theorem walk_ok (n a : ℕ) (h : walk n (5^a % modLim) = true) (k : ℕ)
    (lo : a ≤ k) (hi : k < a+n) : see 60 (5^k % modLim) 0 = true := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [walk, Bool.and_eq_true] at h
    by_cases he : k = a
    · exact he.symm ▸ fastSee_imp_see 12 _ 0 h.1
    · apply ih (a + 1) _ (by omega) (by omega)
      rw [pow_succ, ← Nat.mod_mul_mod]
      exact h.2

private theorem finish (k : ℕ) (lo : 10000 < k) (h : see 60 (5^k % modLim) 0 = true) :
    OMA.S_oeis_a284670.P k := by
  unfold OMA.S_oeis_a284670.P
  ext d
  rw [Finset.mem_range, List.mem_toFinset]
  constructor
  · exact Nat.digits_lt_base (by decide)
  intro hd
  have hs : 1000^60 ≤ 5^k :=
    le_trans (show 1000^60 ≤ 5^259 by decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega))
  rcases seen 60 _ 0 (5^k) d hd hs rfl h with h0 | hm
  · simp at h0
  · exact hm

private theorem conclude (all : Span 0 198) : OMA.R_oeis_a284670_R1_H2_R2.H1 := by
  intro k lo hi
  let i := (k - 10001) / 5000
  have hb : Band i := all i (by omega) (by omega)
  unfold Band at hb
  rw [start_eq] at hb
  exact finish k lo (walk_ok 5000 _ hb k (by omega) (by omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 50000000 in
private theorem allBands : Span 0 198 := by
  have b0 : Band 0 := by unfold Band; decide +kernel
  have b1 : Band 1 := by unfold Band; decide +kernel
  have b2 : Band 2 := by unfold Band; decide +kernel
  have b3 : Band 3 := by unfold Band; decide +kernel
  have b4 : Band 4 := by unfold Band; decide +kernel
  have b5 : Band 5 := by unfold Band; decide +kernel
  have b6 : Band 6 := by unfold Band; decide +kernel
  have b7 : Band 7 := by unfold Band; decide +kernel
  have b8 : Band 8 := by unfold Band; decide +kernel
  have b9 : Band 9 := by unfold Band; decide +kernel
  have b10 : Band 10 := by unfold Band; decide +kernel
  have b11 : Band 11 := by unfold Band; decide +kernel
  have b12 : Band 12 := by unfold Band; decide +kernel
  have b13 : Band 13 := by unfold Band; decide +kernel
  have b14 : Band 14 := by unfold Band; decide +kernel
  have b15 : Band 15 := by unfold Band; decide +kernel
  have b16 : Band 16 := by unfold Band; decide +kernel
  have b17 : Band 17 := by unfold Band; decide +kernel
  have b18 : Band 18 := by unfold Band; decide +kernel
  have b19 : Band 19 := by unfold Band; decide +kernel
  have b20 : Band 20 := by unfold Band; decide +kernel
  have b21 : Band 21 := by unfold Band; decide +kernel
  have b22 : Band 22 := by unfold Band; decide +kernel
  have b23 : Band 23 := by unfold Band; decide +kernel
  have b24 : Band 24 := by unfold Band; decide +kernel
  have b25 : Band 25 := by unfold Band; decide +kernel
  have b26 : Band 26 := by unfold Band; decide +kernel
  have b27 : Band 27 := by unfold Band; decide +kernel
  have b28 : Band 28 := by unfold Band; decide +kernel
  have b29 : Band 29 := by unfold Band; decide +kernel
  have b30 : Band 30 := by unfold Band; decide +kernel
  have b31 : Band 31 := by unfold Band; decide +kernel
  have b32 : Band 32 := by unfold Band; decide +kernel
  have b33 : Band 33 := by unfold Band; decide +kernel
  have b34 : Band 34 := by unfold Band; decide +kernel
  have b35 : Band 35 := by unfold Band; decide +kernel
  have b36 : Band 36 := by unfold Band; decide +kernel
  have b37 : Band 37 := by unfold Band; decide +kernel
  have b38 : Band 38 := by unfold Band; decide +kernel
  have b39 : Band 39 := by unfold Band; decide +kernel
  have b40 : Band 40 := by unfold Band; decide +kernel
  have b41 : Band 41 := by unfold Band; decide +kernel
  have b42 : Band 42 := by unfold Band; decide +kernel
  have b43 : Band 43 := by unfold Band; decide +kernel
  have b44 : Band 44 := by unfold Band; decide +kernel
  have b45 : Band 45 := by unfold Band; decide +kernel
  have b46 : Band 46 := by unfold Band; decide +kernel
  have b47 : Band 47 := by unfold Band; decide +kernel
  have b48 : Band 48 := by unfold Band; decide +kernel
  have b49 : Band 49 := by unfold Band; decide +kernel
  have b50 : Band 50 := by unfold Band; decide +kernel
  have b51 : Band 51 := by unfold Band; decide +kernel
  have b52 : Band 52 := by unfold Band; decide +kernel
  have b53 : Band 53 := by unfold Band; decide +kernel
  have b54 : Band 54 := by unfold Band; decide +kernel
  have b55 : Band 55 := by unfold Band; decide +kernel
  have b56 : Band 56 := by unfold Band; decide +kernel
  have b57 : Band 57 := by unfold Band; decide +kernel
  have b58 : Band 58 := by unfold Band; decide +kernel
  have b59 : Band 59 := by unfold Band; decide +kernel
  have b60 : Band 60 := by unfold Band; decide +kernel
  have b61 : Band 61 := by unfold Band; decide +kernel
  have b62 : Band 62 := by unfold Band; decide +kernel
  have b63 : Band 63 := by unfold Band; decide +kernel
  have b64 : Band 64 := by unfold Band; decide +kernel
  have b65 : Band 65 := by unfold Band; decide +kernel
  have b66 : Band 66 := by unfold Band; decide +kernel
  have b67 : Band 67 := by unfold Band; decide +kernel
  have b68 : Band 68 := by unfold Band; decide +kernel
  have b69 : Band 69 := by unfold Band; decide +kernel
  have b70 : Band 70 := by unfold Band; decide +kernel
  have b71 : Band 71 := by unfold Band; decide +kernel
  have b72 : Band 72 := by unfold Band; decide +kernel
  have b73 : Band 73 := by unfold Band; decide +kernel
  have b74 : Band 74 := by unfold Band; decide +kernel
  have b75 : Band 75 := by unfold Band; decide +kernel
  have b76 : Band 76 := by unfold Band; decide +kernel
  have b77 : Band 77 := by unfold Band; decide +kernel
  have b78 : Band 78 := by unfold Band; decide +kernel
  have b79 : Band 79 := by unfold Band; decide +kernel
  have b80 : Band 80 := by unfold Band; decide +kernel
  have b81 : Band 81 := by unfold Band; decide +kernel
  have b82 : Band 82 := by unfold Band; decide +kernel
  have b83 : Band 83 := by unfold Band; decide +kernel
  have b84 : Band 84 := by unfold Band; decide +kernel
  have b85 : Band 85 := by unfold Band; decide +kernel
  have b86 : Band 86 := by unfold Band; decide +kernel
  have b87 : Band 87 := by unfold Band; decide +kernel
  have b88 : Band 88 := by unfold Band; decide +kernel
  have b89 : Band 89 := by unfold Band; decide +kernel
  have b90 : Band 90 := by unfold Band; decide +kernel
  have b91 : Band 91 := by unfold Band; decide +kernel
  have b92 : Band 92 := by unfold Band; decide +kernel
  have b93 : Band 93 := by unfold Band; decide +kernel
  have b94 : Band 94 := by unfold Band; decide +kernel
  have b95 : Band 95 := by unfold Band; decide +kernel
  have b96 : Band 96 := by unfold Band; decide +kernel
  have b97 : Band 97 := by unfold Band; decide +kernel
  have b98 : Band 98 := by unfold Band; decide +kernel
  have b99 : Band 99 := by unfold Band; decide +kernel
  have b100 : Band 100 := by unfold Band; decide +kernel
  have b101 : Band 101 := by unfold Band; decide +kernel
  have b102 : Band 102 := by unfold Band; decide +kernel
  have b103 : Band 103 := by unfold Band; decide +kernel
  have b104 : Band 104 := by unfold Band; decide +kernel
  have b105 : Band 105 := by unfold Band; decide +kernel
  have b106 : Band 106 := by unfold Band; decide +kernel
  have b107 : Band 107 := by unfold Band; decide +kernel
  have b108 : Band 108 := by unfold Band; decide +kernel
  have b109 : Band 109 := by unfold Band; decide +kernel
  have b110 : Band 110 := by unfold Band; decide +kernel
  have b111 : Band 111 := by unfold Band; decide +kernel
  have b112 : Band 112 := by unfold Band; decide +kernel
  have b113 : Band 113 := by unfold Band; decide +kernel
  have b114 : Band 114 := by unfold Band; decide +kernel
  have b115 : Band 115 := by unfold Band; decide +kernel
  have b116 : Band 116 := by unfold Band; decide +kernel
  have b117 : Band 117 := by unfold Band; decide +kernel
  have b118 : Band 118 := by unfold Band; decide +kernel
  have b119 : Band 119 := by unfold Band; decide +kernel
  have b120 : Band 120 := by unfold Band; decide +kernel
  have b121 : Band 121 := by unfold Band; decide +kernel
  have b122 : Band 122 := by unfold Band; decide +kernel
  have b123 : Band 123 := by unfold Band; decide +kernel
  have b124 : Band 124 := by unfold Band; decide +kernel
  have b125 : Band 125 := by unfold Band; decide +kernel
  have b126 : Band 126 := by unfold Band; decide +kernel
  have b127 : Band 127 := by unfold Band; decide +kernel
  have b128 : Band 128 := by unfold Band; decide +kernel
  have b129 : Band 129 := by unfold Band; decide +kernel
  have b130 : Band 130 := by unfold Band; decide +kernel
  have b131 : Band 131 := by unfold Band; decide +kernel
  have b132 : Band 132 := by unfold Band; decide +kernel
  have b133 : Band 133 := by unfold Band; decide +kernel
  have b134 : Band 134 := by unfold Band; decide +kernel
  have b135 : Band 135 := by unfold Band; decide +kernel
  have b136 : Band 136 := by unfold Band; decide +kernel
  have b137 : Band 137 := by unfold Band; decide +kernel
  have b138 : Band 138 := by unfold Band; decide +kernel
  have b139 : Band 139 := by unfold Band; decide +kernel
  have b140 : Band 140 := by unfold Band; decide +kernel
  have b141 : Band 141 := by unfold Band; decide +kernel
  have b142 : Band 142 := by unfold Band; decide +kernel
  have b143 : Band 143 := by unfold Band; decide +kernel
  have b144 : Band 144 := by unfold Band; decide +kernel
  have b145 : Band 145 := by unfold Band; decide +kernel
  have b146 : Band 146 := by unfold Band; decide +kernel
  have b147 : Band 147 := by unfold Band; decide +kernel
  have b148 : Band 148 := by unfold Band; decide +kernel
  have b149 : Band 149 := by unfold Band; decide +kernel
  have b150 : Band 150 := by unfold Band; decide +kernel
  have b151 : Band 151 := by unfold Band; decide +kernel
  have b152 : Band 152 := by unfold Band; decide +kernel
  have b153 : Band 153 := by unfold Band; decide +kernel
  have b154 : Band 154 := by unfold Band; decide +kernel
  have b155 : Band 155 := by unfold Band; decide +kernel
  have b156 : Band 156 := by unfold Band; decide +kernel
  have b157 : Band 157 := by unfold Band; decide +kernel
  have b158 : Band 158 := by unfold Band; decide +kernel
  have b159 : Band 159 := by unfold Band; decide +kernel
  have b160 : Band 160 := by unfold Band; decide +kernel
  have b161 : Band 161 := by unfold Band; decide +kernel
  have b162 : Band 162 := by unfold Band; decide +kernel
  have b163 : Band 163 := by unfold Band; decide +kernel
  have b164 : Band 164 := by unfold Band; decide +kernel
  have b165 : Band 165 := by unfold Band; decide +kernel
  have b166 : Band 166 := by unfold Band; decide +kernel
  have b167 : Band 167 := by unfold Band; decide +kernel
  have b168 : Band 168 := by unfold Band; decide +kernel
  have b169 : Band 169 := by unfold Band; decide +kernel
  have b170 : Band 170 := by unfold Band; decide +kernel
  have b171 : Band 171 := by unfold Band; decide +kernel
  have b172 : Band 172 := by unfold Band; decide +kernel
  have b173 : Band 173 := by unfold Band; decide +kernel
  have b174 : Band 174 := by unfold Band; decide +kernel
  have b175 : Band 175 := by unfold Band; decide +kernel
  have b176 : Band 176 := by unfold Band; decide +kernel
  have b177 : Band 177 := by unfold Band; decide +kernel
  have b178 : Band 178 := by unfold Band; decide +kernel
  have b179 : Band 179 := by unfold Band; decide +kernel
  have b180 : Band 180 := by unfold Band; decide +kernel
  have b181 : Band 181 := by unfold Band; decide +kernel
  have b182 : Band 182 := by unfold Band; decide +kernel
  have b183 : Band 183 := by unfold Band; decide +kernel
  have b184 : Band 184 := by unfold Band; decide +kernel
  have b185 : Band 185 := by unfold Band; decide +kernel
  have b186 : Band 186 := by unfold Band; decide +kernel
  have b187 : Band 187 := by unfold Band; decide +kernel
  have b188 : Band 188 := by unfold Band; decide +kernel
  have b189 : Band 189 := by unfold Band; decide +kernel
  have b190 : Band 190 := by unfold Band; decide +kernel
  have b191 : Band 191 := by unfold Band; decide +kernel
  have b192 : Band 192 := by unfold Band; decide +kernel
  have b193 : Band 193 := by unfold Band; decide +kernel
  have b194 : Band 194 := by unfold Band; decide +kernel
  have b195 : Band 195 := by unfold Band; decide +kernel
  have b196 : Band 196 := by unfold Band; decide +kernel
  have b197 : Band 197 := by unfold Band; decide +kernel
  have span0_1 : Span 0 1 := single 0 b0
  have span1_1 : Span 1 1 := single 1 b1
  have span2_1 : Span 2 1 := single 2 b2
  have span1_2 : Span 1 2 := join 1 1 1 span1_1 span2_1
  have span0_3 : Span 0 3 := join 0 1 2 span0_1 span1_2
  have span3_1 : Span 3 1 := single 3 b3
  have span4_1 : Span 4 1 := single 4 b4
  have span5_1 : Span 5 1 := single 5 b5
  have span4_2 : Span 4 2 := join 4 1 1 span4_1 span5_1
  have span3_3 : Span 3 3 := join 3 1 2 span3_1 span4_2
  have span0_6 : Span 0 6 := join 0 3 3 span0_3 span3_3
  have span6_1 : Span 6 1 := single 6 b6
  have span7_1 : Span 7 1 := single 7 b7
  have span8_1 : Span 8 1 := single 8 b8
  have span7_2 : Span 7 2 := join 7 1 1 span7_1 span8_1
  have span6_3 : Span 6 3 := join 6 1 2 span6_1 span7_2
  have span9_1 : Span 9 1 := single 9 b9
  have span10_1 : Span 10 1 := single 10 b10
  have span11_1 : Span 11 1 := single 11 b11
  have span10_2 : Span 10 2 := join 10 1 1 span10_1 span11_1
  have span9_3 : Span 9 3 := join 9 1 2 span9_1 span10_2
  have span6_6 : Span 6 6 := join 6 3 3 span6_3 span9_3
  have span0_12 : Span 0 12 := join 0 6 6 span0_6 span6_6
  have span12_1 : Span 12 1 := single 12 b12
  have span13_1 : Span 13 1 := single 13 b13
  have span14_1 : Span 14 1 := single 14 b14
  have span13_2 : Span 13 2 := join 13 1 1 span13_1 span14_1
  have span12_3 : Span 12 3 := join 12 1 2 span12_1 span13_2
  have span15_1 : Span 15 1 := single 15 b15
  have span16_1 : Span 16 1 := single 16 b16
  have span17_1 : Span 17 1 := single 17 b17
  have span16_2 : Span 16 2 := join 16 1 1 span16_1 span17_1
  have span15_3 : Span 15 3 := join 15 1 2 span15_1 span16_2
  have span12_6 : Span 12 6 := join 12 3 3 span12_3 span15_3
  have span18_1 : Span 18 1 := single 18 b18
  have span19_1 : Span 19 1 := single 19 b19
  have span20_1 : Span 20 1 := single 20 b20
  have span19_2 : Span 19 2 := join 19 1 1 span19_1 span20_1
  have span18_3 : Span 18 3 := join 18 1 2 span18_1 span19_2
  have span21_1 : Span 21 1 := single 21 b21
  have span22_1 : Span 22 1 := single 22 b22
  have span23_1 : Span 23 1 := single 23 b23
  have span22_2 : Span 22 2 := join 22 1 1 span22_1 span23_1
  have span21_3 : Span 21 3 := join 21 1 2 span21_1 span22_2
  have span18_6 : Span 18 6 := join 18 3 3 span18_3 span21_3
  have span12_12 : Span 12 12 := join 12 6 6 span12_6 span18_6
  have span0_24 : Span 0 24 := join 0 12 12 span0_12 span12_12
  have span24_1 : Span 24 1 := single 24 b24
  have span25_1 : Span 25 1 := single 25 b25
  have span26_1 : Span 26 1 := single 26 b26
  have span25_2 : Span 25 2 := join 25 1 1 span25_1 span26_1
  have span24_3 : Span 24 3 := join 24 1 2 span24_1 span25_2
  have span27_1 : Span 27 1 := single 27 b27
  have span28_1 : Span 28 1 := single 28 b28
  have span29_1 : Span 29 1 := single 29 b29
  have span28_2 : Span 28 2 := join 28 1 1 span28_1 span29_1
  have span27_3 : Span 27 3 := join 27 1 2 span27_1 span28_2
  have span24_6 : Span 24 6 := join 24 3 3 span24_3 span27_3
  have span30_1 : Span 30 1 := single 30 b30
  have span31_1 : Span 31 1 := single 31 b31
  have span32_1 : Span 32 1 := single 32 b32
  have span31_2 : Span 31 2 := join 31 1 1 span31_1 span32_1
  have span30_3 : Span 30 3 := join 30 1 2 span30_1 span31_2
  have span33_1 : Span 33 1 := single 33 b33
  have span34_1 : Span 34 1 := single 34 b34
  have span35_1 : Span 35 1 := single 35 b35
  have span34_2 : Span 34 2 := join 34 1 1 span34_1 span35_1
  have span33_3 : Span 33 3 := join 33 1 2 span33_1 span34_2
  have span30_6 : Span 30 6 := join 30 3 3 span30_3 span33_3
  have span24_12 : Span 24 12 := join 24 6 6 span24_6 span30_6
  have span36_1 : Span 36 1 := single 36 b36
  have span37_1 : Span 37 1 := single 37 b37
  have span38_1 : Span 38 1 := single 38 b38
  have span37_2 : Span 37 2 := join 37 1 1 span37_1 span38_1
  have span36_3 : Span 36 3 := join 36 1 2 span36_1 span37_2
  have span39_1 : Span 39 1 := single 39 b39
  have span40_1 : Span 40 1 := single 40 b40
  have span41_1 : Span 41 1 := single 41 b41
  have span40_2 : Span 40 2 := join 40 1 1 span40_1 span41_1
  have span39_3 : Span 39 3 := join 39 1 2 span39_1 span40_2
  have span36_6 : Span 36 6 := join 36 3 3 span36_3 span39_3
  have span42_1 : Span 42 1 := single 42 b42
  have span43_1 : Span 43 1 := single 43 b43
  have span44_1 : Span 44 1 := single 44 b44
  have span43_2 : Span 43 2 := join 43 1 1 span43_1 span44_1
  have span42_3 : Span 42 3 := join 42 1 2 span42_1 span43_2
  have span45_1 : Span 45 1 := single 45 b45
  have span46_1 : Span 46 1 := single 46 b46
  have span45_2 : Span 45 2 := join 45 1 1 span45_1 span46_1
  have span47_1 : Span 47 1 := single 47 b47
  have span48_1 : Span 48 1 := single 48 b48
  have span47_2 : Span 47 2 := join 47 1 1 span47_1 span48_1
  have span45_4 : Span 45 4 := join 45 2 2 span45_2 span47_2
  have span42_7 : Span 42 7 := join 42 3 4 span42_3 span45_4
  have span36_13 : Span 36 13 := join 36 6 7 span36_6 span42_7
  have span24_25 : Span 24 25 := join 24 12 13 span24_12 span36_13
  have span0_49 : Span 0 49 := join 0 24 25 span0_24 span24_25
  have span49_1 : Span 49 1 := single 49 b49
  have span50_1 : Span 50 1 := single 50 b50
  have span51_1 : Span 51 1 := single 51 b51
  have span50_2 : Span 50 2 := join 50 1 1 span50_1 span51_1
  have span49_3 : Span 49 3 := join 49 1 2 span49_1 span50_2
  have span52_1 : Span 52 1 := single 52 b52
  have span53_1 : Span 53 1 := single 53 b53
  have span54_1 : Span 54 1 := single 54 b54
  have span53_2 : Span 53 2 := join 53 1 1 span53_1 span54_1
  have span52_3 : Span 52 3 := join 52 1 2 span52_1 span53_2
  have span49_6 : Span 49 6 := join 49 3 3 span49_3 span52_3
  have span55_1 : Span 55 1 := single 55 b55
  have span56_1 : Span 56 1 := single 56 b56
  have span57_1 : Span 57 1 := single 57 b57
  have span56_2 : Span 56 2 := join 56 1 1 span56_1 span57_1
  have span55_3 : Span 55 3 := join 55 1 2 span55_1 span56_2
  have span58_1 : Span 58 1 := single 58 b58
  have span59_1 : Span 59 1 := single 59 b59
  have span60_1 : Span 60 1 := single 60 b60
  have span59_2 : Span 59 2 := join 59 1 1 span59_1 span60_1
  have span58_3 : Span 58 3 := join 58 1 2 span58_1 span59_2
  have span55_6 : Span 55 6 := join 55 3 3 span55_3 span58_3
  have span49_12 : Span 49 12 := join 49 6 6 span49_6 span55_6
  have span61_1 : Span 61 1 := single 61 b61
  have span62_1 : Span 62 1 := single 62 b62
  have span63_1 : Span 63 1 := single 63 b63
  have span62_2 : Span 62 2 := join 62 1 1 span62_1 span63_1
  have span61_3 : Span 61 3 := join 61 1 2 span61_1 span62_2
  have span64_1 : Span 64 1 := single 64 b64
  have span65_1 : Span 65 1 := single 65 b65
  have span66_1 : Span 66 1 := single 66 b66
  have span65_2 : Span 65 2 := join 65 1 1 span65_1 span66_1
  have span64_3 : Span 64 3 := join 64 1 2 span64_1 span65_2
  have span61_6 : Span 61 6 := join 61 3 3 span61_3 span64_3
  have span67_1 : Span 67 1 := single 67 b67
  have span68_1 : Span 68 1 := single 68 b68
  have span69_1 : Span 69 1 := single 69 b69
  have span68_2 : Span 68 2 := join 68 1 1 span68_1 span69_1
  have span67_3 : Span 67 3 := join 67 1 2 span67_1 span68_2
  have span70_1 : Span 70 1 := single 70 b70
  have span71_1 : Span 71 1 := single 71 b71
  have span70_2 : Span 70 2 := join 70 1 1 span70_1 span71_1
  have span72_1 : Span 72 1 := single 72 b72
  have span73_1 : Span 73 1 := single 73 b73
  have span72_2 : Span 72 2 := join 72 1 1 span72_1 span73_1
  have span70_4 : Span 70 4 := join 70 2 2 span70_2 span72_2
  have span67_7 : Span 67 7 := join 67 3 4 span67_3 span70_4
  have span61_13 : Span 61 13 := join 61 6 7 span61_6 span67_7
  have span49_25 : Span 49 25 := join 49 12 13 span49_12 span61_13
  have span74_1 : Span 74 1 := single 74 b74
  have span75_1 : Span 75 1 := single 75 b75
  have span76_1 : Span 76 1 := single 76 b76
  have span75_2 : Span 75 2 := join 75 1 1 span75_1 span76_1
  have span74_3 : Span 74 3 := join 74 1 2 span74_1 span75_2
  have span77_1 : Span 77 1 := single 77 b77
  have span78_1 : Span 78 1 := single 78 b78
  have span79_1 : Span 79 1 := single 79 b79
  have span78_2 : Span 78 2 := join 78 1 1 span78_1 span79_1
  have span77_3 : Span 77 3 := join 77 1 2 span77_1 span78_2
  have span74_6 : Span 74 6 := join 74 3 3 span74_3 span77_3
  have span80_1 : Span 80 1 := single 80 b80
  have span81_1 : Span 81 1 := single 81 b81
  have span82_1 : Span 82 1 := single 82 b82
  have span81_2 : Span 81 2 := join 81 1 1 span81_1 span82_1
  have span80_3 : Span 80 3 := join 80 1 2 span80_1 span81_2
  have span83_1 : Span 83 1 := single 83 b83
  have span84_1 : Span 84 1 := single 84 b84
  have span85_1 : Span 85 1 := single 85 b85
  have span84_2 : Span 84 2 := join 84 1 1 span84_1 span85_1
  have span83_3 : Span 83 3 := join 83 1 2 span83_1 span84_2
  have span80_6 : Span 80 6 := join 80 3 3 span80_3 span83_3
  have span74_12 : Span 74 12 := join 74 6 6 span74_6 span80_6
  have span86_1 : Span 86 1 := single 86 b86
  have span87_1 : Span 87 1 := single 87 b87
  have span88_1 : Span 88 1 := single 88 b88
  have span87_2 : Span 87 2 := join 87 1 1 span87_1 span88_1
  have span86_3 : Span 86 3 := join 86 1 2 span86_1 span87_2
  have span89_1 : Span 89 1 := single 89 b89
  have span90_1 : Span 90 1 := single 90 b90
  have span91_1 : Span 91 1 := single 91 b91
  have span90_2 : Span 90 2 := join 90 1 1 span90_1 span91_1
  have span89_3 : Span 89 3 := join 89 1 2 span89_1 span90_2
  have span86_6 : Span 86 6 := join 86 3 3 span86_3 span89_3
  have span92_1 : Span 92 1 := single 92 b92
  have span93_1 : Span 93 1 := single 93 b93
  have span94_1 : Span 94 1 := single 94 b94
  have span93_2 : Span 93 2 := join 93 1 1 span93_1 span94_1
  have span92_3 : Span 92 3 := join 92 1 2 span92_1 span93_2
  have span95_1 : Span 95 1 := single 95 b95
  have span96_1 : Span 96 1 := single 96 b96
  have span95_2 : Span 95 2 := join 95 1 1 span95_1 span96_1
  have span97_1 : Span 97 1 := single 97 b97
  have span98_1 : Span 98 1 := single 98 b98
  have span97_2 : Span 97 2 := join 97 1 1 span97_1 span98_1
  have span95_4 : Span 95 4 := join 95 2 2 span95_2 span97_2
  have span92_7 : Span 92 7 := join 92 3 4 span92_3 span95_4
  have span86_13 : Span 86 13 := join 86 6 7 span86_6 span92_7
  have span74_25 : Span 74 25 := join 74 12 13 span74_12 span86_13
  have span49_50 : Span 49 50 := join 49 25 25 span49_25 span74_25
  have span0_99 : Span 0 99 := join 0 49 50 span0_49 span49_50
  have span99_1 : Span 99 1 := single 99 b99
  have span100_1 : Span 100 1 := single 100 b100
  have span101_1 : Span 101 1 := single 101 b101
  have span100_2 : Span 100 2 := join 100 1 1 span100_1 span101_1
  have span99_3 : Span 99 3 := join 99 1 2 span99_1 span100_2
  have span102_1 : Span 102 1 := single 102 b102
  have span103_1 : Span 103 1 := single 103 b103
  have span104_1 : Span 104 1 := single 104 b104
  have span103_2 : Span 103 2 := join 103 1 1 span103_1 span104_1
  have span102_3 : Span 102 3 := join 102 1 2 span102_1 span103_2
  have span99_6 : Span 99 6 := join 99 3 3 span99_3 span102_3
  have span105_1 : Span 105 1 := single 105 b105
  have span106_1 : Span 106 1 := single 106 b106
  have span107_1 : Span 107 1 := single 107 b107
  have span106_2 : Span 106 2 := join 106 1 1 span106_1 span107_1
  have span105_3 : Span 105 3 := join 105 1 2 span105_1 span106_2
  have span108_1 : Span 108 1 := single 108 b108
  have span109_1 : Span 109 1 := single 109 b109
  have span110_1 : Span 110 1 := single 110 b110
  have span109_2 : Span 109 2 := join 109 1 1 span109_1 span110_1
  have span108_3 : Span 108 3 := join 108 1 2 span108_1 span109_2
  have span105_6 : Span 105 6 := join 105 3 3 span105_3 span108_3
  have span99_12 : Span 99 12 := join 99 6 6 span99_6 span105_6
  have span111_1 : Span 111 1 := single 111 b111
  have span112_1 : Span 112 1 := single 112 b112
  have span113_1 : Span 113 1 := single 113 b113
  have span112_2 : Span 112 2 := join 112 1 1 span112_1 span113_1
  have span111_3 : Span 111 3 := join 111 1 2 span111_1 span112_2
  have span114_1 : Span 114 1 := single 114 b114
  have span115_1 : Span 115 1 := single 115 b115
  have span116_1 : Span 116 1 := single 116 b116
  have span115_2 : Span 115 2 := join 115 1 1 span115_1 span116_1
  have span114_3 : Span 114 3 := join 114 1 2 span114_1 span115_2
  have span111_6 : Span 111 6 := join 111 3 3 span111_3 span114_3
  have span117_1 : Span 117 1 := single 117 b117
  have span118_1 : Span 118 1 := single 118 b118
  have span119_1 : Span 119 1 := single 119 b119
  have span118_2 : Span 118 2 := join 118 1 1 span118_1 span119_1
  have span117_3 : Span 117 3 := join 117 1 2 span117_1 span118_2
  have span120_1 : Span 120 1 := single 120 b120
  have span121_1 : Span 121 1 := single 121 b121
  have span122_1 : Span 122 1 := single 122 b122
  have span121_2 : Span 121 2 := join 121 1 1 span121_1 span122_1
  have span120_3 : Span 120 3 := join 120 1 2 span120_1 span121_2
  have span117_6 : Span 117 6 := join 117 3 3 span117_3 span120_3
  have span111_12 : Span 111 12 := join 111 6 6 span111_6 span117_6
  have span99_24 : Span 99 24 := join 99 12 12 span99_12 span111_12
  have span123_1 : Span 123 1 := single 123 b123
  have span124_1 : Span 124 1 := single 124 b124
  have span125_1 : Span 125 1 := single 125 b125
  have span124_2 : Span 124 2 := join 124 1 1 span124_1 span125_1
  have span123_3 : Span 123 3 := join 123 1 2 span123_1 span124_2
  have span126_1 : Span 126 1 := single 126 b126
  have span127_1 : Span 127 1 := single 127 b127
  have span128_1 : Span 128 1 := single 128 b128
  have span127_2 : Span 127 2 := join 127 1 1 span127_1 span128_1
  have span126_3 : Span 126 3 := join 126 1 2 span126_1 span127_2
  have span123_6 : Span 123 6 := join 123 3 3 span123_3 span126_3
  have span129_1 : Span 129 1 := single 129 b129
  have span130_1 : Span 130 1 := single 130 b130
  have span131_1 : Span 131 1 := single 131 b131
  have span130_2 : Span 130 2 := join 130 1 1 span130_1 span131_1
  have span129_3 : Span 129 3 := join 129 1 2 span129_1 span130_2
  have span132_1 : Span 132 1 := single 132 b132
  have span133_1 : Span 133 1 := single 133 b133
  have span134_1 : Span 134 1 := single 134 b134
  have span133_2 : Span 133 2 := join 133 1 1 span133_1 span134_1
  have span132_3 : Span 132 3 := join 132 1 2 span132_1 span133_2
  have span129_6 : Span 129 6 := join 129 3 3 span129_3 span132_3
  have span123_12 : Span 123 12 := join 123 6 6 span123_6 span129_6
  have span135_1 : Span 135 1 := single 135 b135
  have span136_1 : Span 136 1 := single 136 b136
  have span137_1 : Span 137 1 := single 137 b137
  have span136_2 : Span 136 2 := join 136 1 1 span136_1 span137_1
  have span135_3 : Span 135 3 := join 135 1 2 span135_1 span136_2
  have span138_1 : Span 138 1 := single 138 b138
  have span139_1 : Span 139 1 := single 139 b139
  have span140_1 : Span 140 1 := single 140 b140
  have span139_2 : Span 139 2 := join 139 1 1 span139_1 span140_1
  have span138_3 : Span 138 3 := join 138 1 2 span138_1 span139_2
  have span135_6 : Span 135 6 := join 135 3 3 span135_3 span138_3
  have span141_1 : Span 141 1 := single 141 b141
  have span142_1 : Span 142 1 := single 142 b142
  have span143_1 : Span 143 1 := single 143 b143
  have span142_2 : Span 142 2 := join 142 1 1 span142_1 span143_1
  have span141_3 : Span 141 3 := join 141 1 2 span141_1 span142_2
  have span144_1 : Span 144 1 := single 144 b144
  have span145_1 : Span 145 1 := single 145 b145
  have span144_2 : Span 144 2 := join 144 1 1 span144_1 span145_1
  have span146_1 : Span 146 1 := single 146 b146
  have span147_1 : Span 147 1 := single 147 b147
  have span146_2 : Span 146 2 := join 146 1 1 span146_1 span147_1
  have span144_4 : Span 144 4 := join 144 2 2 span144_2 span146_2
  have span141_7 : Span 141 7 := join 141 3 4 span141_3 span144_4
  have span135_13 : Span 135 13 := join 135 6 7 span135_6 span141_7
  have span123_25 : Span 123 25 := join 123 12 13 span123_12 span135_13
  have span99_49 : Span 99 49 := join 99 24 25 span99_24 span123_25
  have span148_1 : Span 148 1 := single 148 b148
  have span149_1 : Span 149 1 := single 149 b149
  have span150_1 : Span 150 1 := single 150 b150
  have span149_2 : Span 149 2 := join 149 1 1 span149_1 span150_1
  have span148_3 : Span 148 3 := join 148 1 2 span148_1 span149_2
  have span151_1 : Span 151 1 := single 151 b151
  have span152_1 : Span 152 1 := single 152 b152
  have span153_1 : Span 153 1 := single 153 b153
  have span152_2 : Span 152 2 := join 152 1 1 span152_1 span153_1
  have span151_3 : Span 151 3 := join 151 1 2 span151_1 span152_2
  have span148_6 : Span 148 6 := join 148 3 3 span148_3 span151_3
  have span154_1 : Span 154 1 := single 154 b154
  have span155_1 : Span 155 1 := single 155 b155
  have span156_1 : Span 156 1 := single 156 b156
  have span155_2 : Span 155 2 := join 155 1 1 span155_1 span156_1
  have span154_3 : Span 154 3 := join 154 1 2 span154_1 span155_2
  have span157_1 : Span 157 1 := single 157 b157
  have span158_1 : Span 158 1 := single 158 b158
  have span159_1 : Span 159 1 := single 159 b159
  have span158_2 : Span 158 2 := join 158 1 1 span158_1 span159_1
  have span157_3 : Span 157 3 := join 157 1 2 span157_1 span158_2
  have span154_6 : Span 154 6 := join 154 3 3 span154_3 span157_3
  have span148_12 : Span 148 12 := join 148 6 6 span148_6 span154_6
  have span160_1 : Span 160 1 := single 160 b160
  have span161_1 : Span 161 1 := single 161 b161
  have span162_1 : Span 162 1 := single 162 b162
  have span161_2 : Span 161 2 := join 161 1 1 span161_1 span162_1
  have span160_3 : Span 160 3 := join 160 1 2 span160_1 span161_2
  have span163_1 : Span 163 1 := single 163 b163
  have span164_1 : Span 164 1 := single 164 b164
  have span165_1 : Span 165 1 := single 165 b165
  have span164_2 : Span 164 2 := join 164 1 1 span164_1 span165_1
  have span163_3 : Span 163 3 := join 163 1 2 span163_1 span164_2
  have span160_6 : Span 160 6 := join 160 3 3 span160_3 span163_3
  have span166_1 : Span 166 1 := single 166 b166
  have span167_1 : Span 167 1 := single 167 b167
  have span168_1 : Span 168 1 := single 168 b168
  have span167_2 : Span 167 2 := join 167 1 1 span167_1 span168_1
  have span166_3 : Span 166 3 := join 166 1 2 span166_1 span167_2
  have span169_1 : Span 169 1 := single 169 b169
  have span170_1 : Span 170 1 := single 170 b170
  have span169_2 : Span 169 2 := join 169 1 1 span169_1 span170_1
  have span171_1 : Span 171 1 := single 171 b171
  have span172_1 : Span 172 1 := single 172 b172
  have span171_2 : Span 171 2 := join 171 1 1 span171_1 span172_1
  have span169_4 : Span 169 4 := join 169 2 2 span169_2 span171_2
  have span166_7 : Span 166 7 := join 166 3 4 span166_3 span169_4
  have span160_13 : Span 160 13 := join 160 6 7 span160_6 span166_7
  have span148_25 : Span 148 25 := join 148 12 13 span148_12 span160_13
  have span173_1 : Span 173 1 := single 173 b173
  have span174_1 : Span 174 1 := single 174 b174
  have span175_1 : Span 175 1 := single 175 b175
  have span174_2 : Span 174 2 := join 174 1 1 span174_1 span175_1
  have span173_3 : Span 173 3 := join 173 1 2 span173_1 span174_2
  have span176_1 : Span 176 1 := single 176 b176
  have span177_1 : Span 177 1 := single 177 b177
  have span178_1 : Span 178 1 := single 178 b178
  have span177_2 : Span 177 2 := join 177 1 1 span177_1 span178_1
  have span176_3 : Span 176 3 := join 176 1 2 span176_1 span177_2
  have span173_6 : Span 173 6 := join 173 3 3 span173_3 span176_3
  have span179_1 : Span 179 1 := single 179 b179
  have span180_1 : Span 180 1 := single 180 b180
  have span181_1 : Span 181 1 := single 181 b181
  have span180_2 : Span 180 2 := join 180 1 1 span180_1 span181_1
  have span179_3 : Span 179 3 := join 179 1 2 span179_1 span180_2
  have span182_1 : Span 182 1 := single 182 b182
  have span183_1 : Span 183 1 := single 183 b183
  have span184_1 : Span 184 1 := single 184 b184
  have span183_2 : Span 183 2 := join 183 1 1 span183_1 span184_1
  have span182_3 : Span 182 3 := join 182 1 2 span182_1 span183_2
  have span179_6 : Span 179 6 := join 179 3 3 span179_3 span182_3
  have span173_12 : Span 173 12 := join 173 6 6 span173_6 span179_6
  have span185_1 : Span 185 1 := single 185 b185
  have span186_1 : Span 186 1 := single 186 b186
  have span187_1 : Span 187 1 := single 187 b187
  have span186_2 : Span 186 2 := join 186 1 1 span186_1 span187_1
  have span185_3 : Span 185 3 := join 185 1 2 span185_1 span186_2
  have span188_1 : Span 188 1 := single 188 b188
  have span189_1 : Span 189 1 := single 189 b189
  have span190_1 : Span 190 1 := single 190 b190
  have span189_2 : Span 189 2 := join 189 1 1 span189_1 span190_1
  have span188_3 : Span 188 3 := join 188 1 2 span188_1 span189_2
  have span185_6 : Span 185 6 := join 185 3 3 span185_3 span188_3
  have span191_1 : Span 191 1 := single 191 b191
  have span192_1 : Span 192 1 := single 192 b192
  have span193_1 : Span 193 1 := single 193 b193
  have span192_2 : Span 192 2 := join 192 1 1 span192_1 span193_1
  have span191_3 : Span 191 3 := join 191 1 2 span191_1 span192_2
  have span194_1 : Span 194 1 := single 194 b194
  have span195_1 : Span 195 1 := single 195 b195
  have span194_2 : Span 194 2 := join 194 1 1 span194_1 span195_1
  have span196_1 : Span 196 1 := single 196 b196
  have span197_1 : Span 197 1 := single 197 b197
  have span196_2 : Span 196 2 := join 196 1 1 span196_1 span197_1
  have span194_4 : Span 194 4 := join 194 2 2 span194_2 span196_2
  have span191_7 : Span 191 7 := join 191 3 4 span191_3 span194_4
  have span185_13 : Span 185 13 := join 185 6 7 span185_6 span191_7
  have span173_25 : Span 173 25 := join 173 12 13 span173_12 span185_13
  have span148_50 : Span 148 50 := join 148 25 25 span148_25 span173_25
  have span99_99 : Span 99 99 := join 99 49 50 span99_49 span148_50
  have span0_198 : Span 0 198 := join 0 99 99 span0_99 span99_99
  exact span0_198

end PandigitalBand

theorem OMA.solution : OMA.R_oeis_a284670_R1_H2_R2.H1 :=
  PandigitalBand.conclude PandigitalBand.allBands
