import OMAStatements.S_oeis_a078671



private def hits (p : List ℕ) (s : List ℕ) : ℕ :=
  ((List.range (s.length + 1)).filter (fun i => p.isPrefixOf (s.drop i))).length

private theorem hits_finset (p s : List ℕ) :
    hits p s = ((Finset.range (s.length + 1)).filter (fun i => p <+: s.drop i)).card := by
  unfold hits
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext i
  simp [List.isPrefixOf_iff_prefix]

private theorem window_reverse (p s : List ℕ) (i : ℕ) (hi : i + p.length ≤ s.length) :
    p <+: s.reverse.drop i ↔ p.reverse <+: s.drop (s.length - (i + p.length)) := by
  rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take, List.drop_reverse, List.take_reverse]
  have he : (s.take (s.length - i)).length - p.length = s.length - (i + p.length) := by
    rw [List.length_take, min_eq_left (Nat.sub_le _ _)]
    omega
  rw [he]
  have htake : (s.take (s.length - i)).drop (s.length - (i + p.length)) =
      (s.drop (s.length - (i + p.length))).take p.length := by
    rw [List.drop_take]
    congr 1
    omega
  rw [htake]
  exact ⟨fun h => by simpa using congrArg List.reverse h, fun h => by simpa using congrArg List.reverse h⟩

private theorem hits_reverse (p s : List ℕ) : hits p s.reverse = hits p.reverse s := by
  rw [hits_finset, hits_finset]
  simp only [List.length_reverse]
  apply Finset.card_bij (fun i _ => s.length - (i + p.length))
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    have hl := hi.2.length_le
    simp only [List.length_drop, List.length_reverse] at hl
    exact ⟨by omega, (window_reverse p s i (by omega)).1 hi.2⟩
  · intro i hi j hj he
    simp only [Finset.mem_filter, Finset.mem_range] at hi hj
    have hli := hi.2.length_le
    have hlj := hj.2.length_le
    simp only [List.length_drop, List.length_reverse] at hli hlj
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hl := hj.2.length_le
    simp only [List.length_drop, List.length_reverse] at hl
    let i := s.length - (j + p.length)
    have he : s.length - (i + p.length) = j := by dsimp [i]; omega
    have hi : i + p.length ≤ s.length := by dsimp [i]; omega
    refine ⟨i, ?_, he⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (window_reverse p s i hi).2 (he ▸ hj.2)⟩

private def scan (p : List ℕ) : List ℕ → ℕ
  | [] => if p.isPrefixOf [] then 1 else 0
  | x :: xs => (if p.isPrefixOf (x :: xs) then 1 else 0) + scan p xs

private theorem hits_eq_scan (p s : List ℕ) : hits p s = scan p s := by
  induction s with
  | nil => cases p <;> simp [hits, scan, List.range_succ]
  | cons x xs ih =>
    rw [hits, List.length_cons, List.range_succ_eq_map, List.filter_cons]
    have step : (List.filter (fun i => p.isPrefixOf (List.drop i (x :: xs)))
        (List.map Nat.succ (List.range (xs.length + 1)))).length = hits p xs := by
      rw [List.filter_map, List.length_map]
      rfl
    split <;> simp_all [scan, Nat.add_comm]



private def littleDigits (n : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => n % 10 :: littleDigits (n / 10) k

private theorem littleDigits_eq (n k : ℕ) (h : n < 10 ^ k) :
    littleDigits n k = Nat.digitsAppend 10 k n := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [littleDigits, Nat.digitsAppend, hn]
  | succ k ih =>
    have hd : n / 10 < 10 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    rw [littleDigits, ih _ hd]
    by_cases hn : n = 0
    · subst n
      simp [Nat.digitsAppend, List.replicate_succ]
    · have he := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn
      simp only [Nat.digitsAppend, he, List.cons_append, List.length_cons, Nat.succ_sub_succ_eq_sub]


private def positions (m p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w + 1, n => (if n % m = p then 1 else 0) + positions m p w (n / 10)

private theorem scalar_iff_prefix (p : List ℕ) (hp : ∀ x ∈ p, x < 10)
    (hpv : 10 ^ (p.length - 1) ≤ Nat.ofDigits 10 p) (w n : ℕ) (hn : n < 10 ^ w) :
    n % 10 ^ p.length = Nat.ofDigits 10 p ↔ p <+: Nat.digitsAppend 10 w n := by
  let s := Nat.digitsAppend 10 w n
  have hlen : s.length = w := Nat.length_digitsAppend (by decide) w hn
  have hd : ∀ x ∈ s, x < 10 := fun x => Nat.lt_of_mem_digitsAppend (by decide) w x
  have hs : Nat.ofDigits 10 s = n := by
    simp only [s, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  change n % 10 ^ p.length = Nat.ofDigits 10 p ↔ p <+: s
  by_cases hw : p.length ≤ w
  · have hl : (s.take p.length).length = p.length := by simp [hlen, min_eq_left hw]
    rw [← hs, Nat.ofDigits_mod_pow_eq_ofDigits_take _ (by decide) _ hd, List.prefix_iff_eq_take]
    constructor
    · intro he
      exact (Nat.ofDigits_inj_of_len_eq (by decide) hl (fun x hx => hd x (List.mem_of_mem_take hx))
        hp he).symm
    · intro he
      conv_rhs => rw [he]
  · have hn' : n < 10 ^ (p.length - 1) :=
      hn.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hmod : n % 10 ^ p.length ≤ n := Nat.mod_le _ _
    exact ⟨fun he => by omega, fun h => (hw (h.length_le.trans_eq hlen)).elim⟩

private theorem positions_eq_scan (p : List ℕ) (hp : ∀ x ∈ p, x < 10)
    (hpv : 10 ^ (p.length - 1) ≤ Nat.ofDigits 10 p) (w n : ℕ) (hn : n < 10 ^ w) :
    positions (10 ^ p.length) (Nat.ofDigits 10 p) w n =
      scan p (Nat.digitsAppend 10 w n) := by
  induction w generalizing n with
  | zero =>
    have hne : p ≠ [] := by rintro rfl; simp [Nat.ofDigits] at hpv
    have hz : n = 0 := by simpa using hn
    simp [positions, scan, Nat.digitsAppend, hz, hne]
  | succ w ih =>
    have hd : n / 10 < 10 ^ w :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using hn)
    have hprefix := scalar_iff_prefix p hp hpv (w + 1) n hn
    rw [← littleDigits_eq _ _ hn, littleDigits, littleDigits_eq _ _ hd] at hprefix
    rw [positions, ih _ hd, ← littleDigits_eq _ _ hn, littleDigits, littleDigits_eq _ _ hd, scan]
    simp only [List.isPrefixOf_iff_prefix, hprefix]
private theorem positions_append (m p k l n : ℕ) :
    positions m p (k + l) n =
      positions m p k n + positions m p l (n / 10 ^ k) := by
  induction k generalizing n with
  | zero => simp [positions]
  | succ k ih =>
    rw [show k + 1 + l = k + l + 1 by omega, positions, ih, positions,
      Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 10, Nat.add_assoc]

private theorem positions_mod (m p w n : ℕ) :
    positions m p w (n % (10 ^ w * m)) = positions m p w n := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [positions, positions, Nat.mod_mul_left_mod, pow_succ, ← Nat.mul_right_comm,
      Nat.mod_mul_left_div_self, ih]

private def count (m p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | w + 1, n, acc => count m p w (n / 10) (if n % m = p then acc + 1 else acc)

private theorem count_eq (m p w n acc : ℕ) :
    count m p w n acc = acc + positions m p w n := by
  induction w generalizing n acc with
  | zero => simp [count, positions]
  | succ w ih =>
    rw [count, ih, positions]
    split <;> simp_all [Nat.add_assoc]

private def radix : ℕ → ℕ
  | 0 => 10 ^ 64
  | k + 1 => let b := radix k; b * b

private theorem radix_eq (n : ℕ) : radix n = 10 ^ (64 * 2 ^ n) := by
  induction n with
  | zero => simp only [radix, pow_zero, Nat.mul_one]
  | succ n ih =>
    rw [radix, ih, pow_succ 2 n, ← Nat.mul_assoc, pow_mul (10 : ℕ) (64 * 2 ^ n), pow_two]

private def blocks (m p : ℕ) : ℕ → ℕ → ℕ
  | 0, n => count m p 64 n 0
  | k + 1, n => blocks m p k (n % (radix k * m)) + blocks m p k (n / radix k)

private theorem blocks_eq (m p depth n : ℕ) :
    blocks m p depth n = positions m p (64 * 2 ^ depth) n := by
  induction depth generalizing n with
  | zero => simp [blocks, count_eq]
  | succ depth ih =>
    have hw : 64 * 2 ^ (depth + 1) = 64 * 2 ^ depth + 64 * 2 ^ depth := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    rw [blocks, ih, ih, hw, positions_append, radix_eq, positions_mod]
private def fermat (n : ℕ) : ℕ := ((1 : ℕ) <<< (2 ^ n)) + 1

private theorem fermat_eq (n : ℕ) : fermat n = 2 ^ (2 ^ n) + 1 := by
  simp [fermat, Nat.shiftLeft_eq]


private def powerByBits (b i : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) 1
    (fun bit _ v => v * v * (if bit then b else 1)) i

private theorem powerByBits_eq (b i : ℕ) : powerByBits b i = b ^ i := by
  induction i using Nat.binaryRec with
  | zero => simp [powerByBits]
  | bit bit n ih =>
    rw [powerByBits, Nat.binaryRec_eq bit n (Or.inl (by simp)), ← powerByBits, ih,
      Nat.bit_val, pow_add, Nat.mul_comm 2 n, pow_mul, pow_two]
    cases bit <;> simp

private def chunkPower (i : ℕ) : ℕ := powerByBits (radix 10) i

private theorem chunkPower_eq (i : ℕ) : chunkPower i = 10 ^ (65536 * i) := by
  rw [chunkPower, powerByBits_eq, radix_eq, ← pow_mul, show (64 : ℕ) * 2 ^ 10 = 65536 from rfl]

private def window (m i n : ℕ) : ℕ := n / chunkPower i % (radix 10 * m)

private def total (m p n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => total m p n i + blocks m p 10 (window m i n)

private theorem total_eq (m p n i : ℕ) : total m p n i = positions m p (65536 * i) n := by
  induction i with
  | zero => simp [total, positions]
  | succ i ih =>
    rw [total, ih, blocks_eq, window, chunkPower_eq, radix_eq, positions_mod, Nat.mul_succ,
      positions_append, show (64 : ℕ) * 2 ^ 10 = 65536 from rfl]

private theorem less_decimal (a b c : ℕ) (hc : 0 < c)
    (h1 : a ≤ 93 * c) (h2 : 28 * c ≤ b) : (2 : ℕ) ^ a + 1 < 10 ^ b := by
  have hsmall : (2 : ℕ) ^ 93 < 10 ^ 28 := by decide +kernel
  have h2c : (2 : ℕ) ^ a ≤ (2 ^ 93) ^ c := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h1
  have h10c : ((10 : ℕ) ^ 28) ^ c ≤ 10 ^ b := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) h2
  have hs : (2 : ℕ) ^ a < 10 ^ b := h2c.trans_lt ((Nat.pow_lt_pow_left hsmall hc.ne').trans_le h10c)
  have ha : Even ((2 : ℕ) ^ a) ∨ a = 0 := by
    by_cases hz : a = 0
    · exact Or.inr hz
    · exact Or.inl (even_two.pow_of_ne_zero hz)
  have hb : Even ((10 : ℕ) ^ b) := (show Even (10 : ℕ) by decide).pow_of_ne_zero (by omega)
  rcases ha with ⟨x,hx⟩ | rfl
  · obtain ⟨y,hy⟩ := hb
    omega
  · have hlarge : 10 ≤ (10 : ℕ) ^ b := Nat.le_pow (by omega)
    simp only [pow_zero]
    omega

private theorem extend {m p k i v : ℕ}
    (old : total m p (fermat k) i = v) (w : ℕ)
    (h : blocks m p 10 (window m i (fermat k)) = w := by decide +kernel) :
    total m p (fermat k) (i+1) = v+w := by rw [total,old,h]

private theorem sum25_0 : total 100 97 (fermat 25) 0 = 0 := rfl

set_option maxHeartbeats 0 in
private theorem sum25_4 : total 100 97 (fermat 25) 4 = 2581 :=
  extend (extend (extend (extend sum25_0 646) 645) 672) 618

set_option maxHeartbeats 0 in
private theorem sum25_8 : total 100 97 (fermat 25) 8 = 5167 :=
  extend (extend (extend (extend sum25_4 699) 662) 629) 596

set_option maxHeartbeats 0 in
private theorem sum25_12 : total 100 97 (fermat 25) 12 = 7809 :=
  extend (extend (extend (extend sum25_8 675) 680) 655) 632

set_option maxHeartbeats 0 in
private theorem sum25_16 : total 100 97 (fermat 25) 16 = 10405 :=
  extend (extend (extend (extend sum25_12 657) 648) 610) 681

set_option maxHeartbeats 0 in
private theorem sum25_20 : total 100 97 (fermat 25) 20 = 13019 :=
  extend (extend (extend (extend sum25_16 671) 641) 633) 669

set_option maxHeartbeats 0 in
private theorem sum25_24 : total 100 97 (fermat 25) 24 = 15616 :=
  extend (extend (extend (extend sum25_20 651) 664) 655) 627

set_option maxHeartbeats 0 in
private theorem sum25_28 : total 100 97 (fermat 25) 28 = 18318 :=
  extend (extend (extend (extend sum25_24 666) 682) 712) 642

set_option maxHeartbeats 0 in
private theorem sum25_32 : total 100 97 (fermat 25) 32 = 20857 :=
  extend (extend (extend (extend sum25_28 613) 650) 642) 634

private theorem sum26_0 : total 1000 101 (fermat 26) 0 = 0 := rfl

set_option maxHeartbeats 0 in
private theorem sum26_4 : total 1000 101 (fermat 26) 4 = 246 :=
  extend (extend (extend (extend sum26_0 60) 51) 66) 69

set_option maxHeartbeats 0 in
private theorem sum26_8 : total 1000 101 (fermat 26) 8 = 518 :=
  extend (extend (extend (extend sum26_4 67) 61) 62) 82

set_option maxHeartbeats 0 in
private theorem sum26_12 : total 1000 101 (fermat 26) 12 = 797 :=
  extend (extend (extend (extend sum26_8 67) 63) 72) 77

set_option maxHeartbeats 0 in
private theorem sum26_16 : total 1000 101 (fermat 26) 16 = 1068 :=
  extend (extend (extend (extend sum26_12 71) 66) 68) 66

set_option maxHeartbeats 0 in
private theorem sum26_20 : total 1000 101 (fermat 26) 20 = 1335 :=
  extend (extend (extend (extend sum26_16 73) 64) 76) 54

set_option maxHeartbeats 0 in
private theorem sum26_24 : total 1000 101 (fermat 26) 24 = 1624 :=
  extend (extend (extend (extend sum26_20 57) 80) 69) 83

set_option maxHeartbeats 0 in
private theorem sum26_28 : total 1000 101 (fermat 26) 28 = 1871 :=
  extend (extend (extend (extend sum26_24 59) 62) 55) 71

set_option maxHeartbeats 0 in
private theorem sum26_32 : total 1000 101 (fermat 26) 32 = 2144 :=
  extend (extend (extend (extend sum26_28 70) 65) 77) 61

set_option maxHeartbeats 0 in
private theorem sum26_36 : total 1000 101 (fermat 26) 36 = 2426 :=
  extend (extend (extend (extend sum26_32 76) 81) 59) 66

set_option maxHeartbeats 0 in
private theorem sum26_40 : total 1000 101 (fermat 26) 40 = 2705 :=
  extend (extend (extend (extend sum26_36 66) 65) 79) 69

set_option maxHeartbeats 0 in
private theorem sum26_44 : total 1000 101 (fermat 26) 44 = 2973 :=
  extend (extend (extend (extend sum26_40 58) 58) 76) 76

set_option maxHeartbeats 0 in
private theorem sum26_48 : total 1000 101 (fermat 26) 48 = 3243 :=
  extend (extend (extend (extend sum26_44 63) 69) 68) 70

set_option maxHeartbeats 0 in
private theorem sum26_52 : total 1000 101 (fermat 26) 52 = 3508 :=
  extend (extend (extend (extend sum26_48 49) 76) 60) 80

set_option maxHeartbeats 0 in
private theorem sum26_56 : total 1000 101 (fermat 26) 56 = 3772 :=
  extend (extend (extend (extend sum26_52 56) 68) 79) 61

set_option maxHeartbeats 0 in
private theorem sum26_60 : total 1000 101 (fermat 26) 60 = 4029 :=
  extend (extend (extend (extend sum26_56 84) 54) 55) 64

set_option maxHeartbeats 0 in
private theorem sum26_64 : total 1000 101 (fermat 26) 64 = 4302 :=
  extend (extend (extend (extend sum26_60 63) 65) 84) 61

set_option maxHeartbeats 0 in
private theorem sum26_68 : total 1000 101 (fermat 26) 68 = 4564 :=
  extend (extend (extend (extend sum26_64 61) 72) 69) 60

set_option maxHeartbeats 0 in
private theorem sum26_72 : total 1000 101 (fermat 26) 72 = 4817 :=
  extend (extend (extend (extend sum26_68 66) 61) 65) 61

set_option maxHeartbeats 0 in
private theorem sum26_76 : total 1000 101 (fermat 26) 76 = 5065 :=
  extend (extend (extend (extend sum26_72 64) 68) 57) 59

set_option maxHeartbeats 0 in
private theorem sum26_80 : total 1000 101 (fermat 26) 80 = 5296 :=
  extend (extend (extend (extend sum26_76 52) 60) 56) 63

set_option maxHeartbeats 0 in
private theorem sum26_84 : total 1000 101 (fermat 26) 84 = 5557 :=
  extend (extend (extend (extend sum26_80 68) 52) 73) 68

set_option maxHeartbeats 0 in
private theorem sum26_88 : total 1000 101 (fermat 26) 88 = 5812 :=
  extend (extend (extend (extend sum26_84 72) 57) 73) 53

set_option maxHeartbeats 0 in
private theorem sum26_92 : total 1000 101 (fermat 26) 92 = 6063 :=
  extend (extend (extend (extend sum26_88 58) 63) 68) 62

set_option maxHeartbeats 0 in
private theorem sum26_96 : total 1000 101 (fermat 26) 96 = 6324 :=
  extend (extend (extend (extend sum26_92 66) 70) 61) 64

set_option maxHeartbeats 0 in
private theorem sum26_100 : total 1000 101 (fermat 26) 100 = 6586 :=
  extend (extend (extend (extend sum26_96 69) 57) 59) 77

set_option maxHeartbeats 0 in
private theorem sum26_104 : total 1000 101 (fermat 26) 104 = 6826 :=
  extend (extend (extend (extend sum26_100 66) 53) 71) 50

set_option maxHeartbeats 0 in
private theorem sum26_108 : total 1000 101 (fermat 26) 108 = 7101 :=
  extend (extend (extend (extend sum26_104 69) 62) 73) 71

set_option maxHeartbeats 0 in
private theorem sum26_112 : total 1000 101 (fermat 26) 112 = 7348 :=
  extend (extend (extend (extend sum26_108 68) 58) 68) 53

set_option maxHeartbeats 0 in
private theorem sum26_116 : total 1000 101 (fermat 26) 116 = 7600 :=
  extend (extend (extend (extend sum26_112 68) 51) 71) 62

set_option maxHeartbeats 0 in
private theorem sum26_120 : total 1000 101 (fermat 26) 120 = 7875 :=
  extend (extend (extend (extend sum26_116 57) 70) 69) 79

set_option maxHeartbeats 0 in
private theorem sum26_124 : total 1000 101 (fermat 26) 124 = 8165 :=
  extend (extend (extend (extend sum26_120 67) 71) 72) 80

set_option maxHeartbeats 0 in
private theorem sum26_128 : total 1000 101 (fermat 26) 128 = 8414 :=
  extend (extend (extend (extend sum26_124 61) 53) 76) 59

set_option maxHeartbeats 0 in
private theorem sum26_132 : total 1000 101 (fermat 26) 132 = 8684 :=
  extend (extend (extend (extend sum26_128 59) 67) 71) 73

set_option maxHeartbeats 0 in
private theorem sum26_136 : total 1000 101 (fermat 26) 136 = 8957 :=
  extend (extend (extend (extend sum26_132 67) 73) 58) 75

set_option maxHeartbeats 0 in
private theorem sum26_140 : total 1000 101 (fermat 26) 140 = 9204 :=
  extend (extend (extend (extend sum26_136 60) 56) 65) 66

set_option maxHeartbeats 0 in
private theorem sum26_144 : total 1000 101 (fermat 26) 144 = 9487 :=
  extend (extend (extend (extend sum26_140 62) 79) 56) 86

set_option maxHeartbeats 0 in
private theorem sum26_148 : total 1000 101 (fermat 26) 148 = 9755 :=
  extend (extend (extend (extend sum26_144 60) 81) 75) 52

set_option maxHeartbeats 0 in
private theorem sum26_152 : total 1000 101 (fermat 26) 152 = 10009 :=
  extend (extend (extend (extend sum26_148 62) 51) 58) 83

set_option maxHeartbeats 0 in
private theorem sum26_156 : total 1000 101 (fermat 26) 156 = 10272 :=
  extend (extend (extend (extend sum26_152 61) 62) 66) 74

set_option maxHeartbeats 0 in
private theorem sum26_160 : total 1000 101 (fermat 26) 160 = 10541 :=
  extend (extend (extend (extend sum26_156 66) 55) 68) 80

set_option maxHeartbeats 0 in
private theorem sum26_164 : total 1000 101 (fermat 26) 164 = 10791 :=
  extend (extend (extend (extend sum26_160 58) 64) 68) 60

set_option maxHeartbeats 0 in
private theorem sum26_168 : total 1000 101 (fermat 26) 168 = 11035 :=
  extend (extend (extend (extend sum26_164 48) 66) 69) 61

set_option maxHeartbeats 0 in
private theorem sum26_172 : total 1000 101 (fermat 26) 172 = 11281 :=
  extend (extend (extend (extend sum26_168 67) 54) 62) 63

set_option maxHeartbeats 0 in
private theorem sum26_176 : total 1000 101 (fermat 26) 176 = 11561 :=
  extend (extend (extend (extend sum26_172 73) 71) 69) 67

set_option maxHeartbeats 0 in
private theorem sum26_180 : total 1000 101 (fermat 26) 180 = 11850 :=
  extend (extend (extend (extend sum26_176 71) 75) 75) 68

set_option maxHeartbeats 0 in
private theorem sum26_184 : total 1000 101 (fermat 26) 184 = 12122 :=
  extend (extend (extend (extend sum26_180 73) 63) 66) 70

set_option maxHeartbeats 0 in
private theorem sum26_188 : total 1000 101 (fermat 26) 188 = 12368 :=
  extend (extend (extend (extend sum26_184 59) 57) 57) 73

set_option maxHeartbeats 0 in
private theorem sum26_192 : total 1000 101 (fermat 26) 192 = 12642 :=
  extend (extend (extend (extend sum26_188 62) 66) 69) 77

set_option maxHeartbeats 0 in
private theorem sum26_196 : total 1000 101 (fermat 26) 196 = 12909 :=
  extend (extend (extend (extend sum26_192 68) 79) 67) 53

set_option maxHeartbeats 0 in
private theorem sum26_200 : total 1000 101 (fermat 26) 200 = 13195 :=
  extend (extend (extend (extend sum26_196 77) 64) 63) 82

set_option maxHeartbeats 0 in
private theorem sum26_204 : total 1000 101 (fermat 26) 204 = 13478 :=
  extend (extend (extend (extend sum26_200 66) 71) 76) 70

set_option maxHeartbeats 0 in
private theorem sum26_208 : total 1000 101 (fermat 26) 208 = 13762 :=
  extend (extend (extend (extend sum26_204 73) 65) 70) 76

set_option maxHeartbeats 0 in
private theorem sum26_212 : total 1000 101 (fermat 26) 212 = 14017 :=
  extend (extend (extend (extend sum26_208 57) 73) 56) 69

set_option maxHeartbeats 0 in
private theorem sum26_216 : total 1000 101 (fermat 26) 216 = 14276 :=
  extend (extend (extend (extend sum26_212 60) 65) 64) 70

set_option maxHeartbeats 0 in
private theorem sum26_220 : total 1000 101 (fermat 26) 220 = 14532 :=
  extend (extend (extend (extend sum26_216 56) 69) 68) 63

set_option maxHeartbeats 0 in
private theorem sum26_224 : total 1000 101 (fermat 26) 224 = 14790 :=
  extend (extend (extend (extend sum26_220 58) 58) 77) 65

set_option maxHeartbeats 0 in
private theorem sum26_228 : total 1000 101 (fermat 26) 228 = 15056 :=
  extend (extend (extend (extend sum26_224 69) 69) 59) 69

set_option maxHeartbeats 0 in
private theorem sum26_232 : total 1000 101 (fermat 26) 232 = 15335 :=
  extend (extend (extend (extend sum26_228 57) 79) 77) 66

set_option maxHeartbeats 0 in
private theorem sum26_236 : total 1000 101 (fermat 26) 236 = 15568 :=
  extend (extend (extend (extend sum26_232 51) 55) 67) 60

set_option maxHeartbeats 0 in
private theorem sum26_240 : total 1000 101 (fermat 26) 240 = 15823 :=
  extend (extend (extend (extend sum26_236 70) 65) 61) 59

set_option maxHeartbeats 0 in
private theorem sum26_244 : total 1000 101 (fermat 26) 244 = 16096 :=
  extend (extend (extend (extend sum26_240 75) 58) 70) 70

set_option maxHeartbeats 0 in
private theorem sum26_248 : total 1000 101 (fermat 26) 248 = 16389 :=
  extend (extend (extend (extend sum26_244 76) 74) 75) 68

set_option maxHeartbeats 0 in
private theorem sum26_252 : total 1000 101 (fermat 26) 252 = 16669 :=
  extend (extend (extend (extend sum26_248 57) 76) 78) 69

set_option maxHeartbeats 0 in
private theorem sum26_256 : total 1000 101 (fermat 26) 256 = 16925 :=
  extend (extend (extend (extend sum26_252 68) 57) 52) 79

set_option maxHeartbeats 0 in
private theorem sum26_260 : total 1000 101 (fermat 26) 260 = 17182 :=
  extend (extend (extend (extend sum26_256 69) 56) 76) 56

set_option maxHeartbeats 0 in
private theorem sum26_264 : total 1000 101 (fermat 26) 264 = 17469 :=
  extend (extend (extend (extend sum26_260 75) 79) 56) 77

set_option maxHeartbeats 0 in
private theorem sum26_268 : total 1000 101 (fermat 26) 268 = 17728 :=
  extend (extend (extend (extend sum26_264 77) 65) 61) 56

set_option maxHeartbeats 0 in
private theorem sum26_272 : total 1000 101 (fermat 26) 272 = 17967 :=
  extend (extend (extend (extend sum26_268 59) 53) 69) 58

set_option maxHeartbeats 0 in
private theorem sum26_276 : total 1000 101 (fermat 26) 276 = 18223 :=
  extend (extend (extend (extend sum26_272 53) 71) 62) 70

set_option maxHeartbeats 0 in
private theorem sum26_280 : total 1000 101 (fermat 26) 280 = 18482 :=
  extend (extend (extend (extend sum26_276 62) 60) 67) 70

set_option maxHeartbeats 0 in
private theorem sum26_284 : total 1000 101 (fermat 26) 284 = 18735 :=
  extend (extend (extend (extend sum26_280 58) 71) 64) 60

set_option maxHeartbeats 0 in
private theorem sum26_288 : total 1000 101 (fermat 26) 288 = 19021 :=
  extend (extend (extend (extend sum26_284 68) 80) 69) 69

set_option maxHeartbeats 0 in
private theorem sum26_292 : total 1000 101 (fermat 26) 292 = 19300 :=
  extend (extend (extend (extend sum26_288 73) 62) 72) 72

set_option maxHeartbeats 0 in
private theorem sum26_296 : total 1000 101 (fermat 26) 296 = 19565 :=
  extend (extend (extend (extend sum26_292 74) 68) 57) 66

set_option maxHeartbeats 0 in
private theorem sum26_300 : total 1000 101 (fermat 26) 300 = 19839 :=
  extend (extend (extend (extend sum26_296 71) 66) 67) 70

set_option maxHeartbeats 0 in
private theorem sum26_304 : total 1000 101 (fermat 26) 304 = 20101 :=
  extend (extend (extend (extend sum26_300 56) 56) 78) 72

set_option maxHeartbeats 0 in
private theorem sum26_308 : total 1000 101 (fermat 26) 308 = 20367 :=
  extend (extend (extend (extend sum26_304 70) 65) 67) 64

set_option maxHeartbeats 0 in
private theorem sum26_309 : total 1000 101 (fermat 26) 309 = 20382 :=
  extend sum26_308 15

private theorem positions_zero_input (m p width : ℕ) (hp : p ≠ 0) : positions m p width 0 = 0 := by
  induction width with
  | zero => rfl
  | succ k ih => simp [positions, Ne.symm hp, ih]

private theorem positions_standard_digits (p : List ℕ) (hp : ∀ x ∈ p, x < 10)
    (hpv : 10 ^ (p.length - 1) ≤ Nat.ofDigits 10 p) (w n : ℕ) (hn : n < 10 ^ w) :
    positions (10 ^ p.length) (Nat.ofDigits 10 p) w n =
      scan p (Nat.digits 10 n) := by
  let len := (Nat.digits 10 n).length
  have hn' := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10)
  have hlen : len ≤ w := (Nat.digits_length_le_iff (by decide) _).2 hn
  have hq : n / 10 ^ len = 0 := Nat.div_eq_of_lt hn'
  have hp0 : Nat.ofDigits 10 p ≠ 0 := ne_of_gt ((by positivity : 0 < 10 ^ (p.length - 1)).trans_le hpv)
  rw [← Nat.add_sub_of_le hlen, positions_append, hq, positions_zero_input _ _ _ hp0, Nat.add_zero,
    positions_eq_scan p hp hpv len n hn']
  simp [len, Nat.digitsAppend]

private theorem term_value (n q w : ℕ) (hq : Nat.nth Nat.Prime (n - 1) = q)
    (hpv : 10 ^ ((Nat.digits 10 q).length - 1) ≤ q) (hn : fermat n < 10 ^ w) :
    OMA.S_oeis_a078671.a n = positions (10 ^ (Nat.digits 10 q).length) q w (fermat n) := by
  unfold OMA.S_oeis_a078671.a
  rw [hq, ← fermat_eq]
  change hits (Nat.digits 10 q).reverse (Nat.digits 10 (fermat n)).reverse = _
  rw [hits_reverse, List.reverse_reverse, hits_eq_scan]
  have hv : 10 ^ ((Nat.digits 10 q).length - 1) ≤ Nat.ofDigits 10 (Nat.digits 10 q) := by
    simpa only [Nat.ofDigits_digits] using hpv
  have h := positions_standard_digits (Nat.digits 10 q)
    (fun d hd => Nat.digits_lt_base (by decide) hd) hv w (fermat n) hn
  simpa only [Nat.ofDigits_digits] using h.symm

private theorem index25 : Nat.nth Nat.Prime (25 - 1) = 97 := by
  have h : Nat.count Nat.Prime 97 = 24 := by decide +kernel
  have hp : Nat.Prime 97 := by norm_num
  simpa only [h] using Nat.nth_count hp

private theorem index26 : Nat.nth Nat.Prime (26 - 1) = 101 := by
  have h : Nat.count Nat.Prime 101 = 25 := by decide +kernel
  have hp : Nat.Prime 101 := by norm_num
  simpa only [h] using Nat.nth_count hp

private theorem threshold25 : fermat 25 < 10 ^ (65536 * 155) := by
  rw [fermat_eq]
  exact less_decimal _ _ 360801 (by norm_num) (by norm_num) (by norm_num)

private theorem threshold26 : fermat 26 < 10 ^ (65536 * 309) := by
  rw [fermat_eq]
  exact less_decimal _ _ 721601 (by norm_num) (by norm_num) (by norm_num)

private theorem from_counts
    (h25 : total 100 97 (fermat 25) 32 = 20857)
    (h26 : total 1000 101 (fermat 26) 309 = 20382) :
    OMA.S_oeis_a078671.a 26 < OMA.S_oeis_a078671.a 25 := by
  have hlow := term_value 25 97 _ index25 (by exact of_decide_eq_true rfl) threshold25
  have hupp := term_value 26 101 _ index26 (by exact of_decide_eq_true rfl) threshold26
  change OMA.S_oeis_a078671.a 25 = positions 100 97 (65536 * 155) (fermat 25) at hlow
  change OMA.S_oeis_a078671.a 26 = positions 1000 101 (65536 * 309) (fermat 26) at hupp
  rw [total_eq] at h25 h26
  rw [hupp, h26, hlow, show 65536 * 155 = 65536 * 32 + 65536 * 123 by rfl, positions_append, h25]
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078671.main) := by
  intro h
  exact (not_le_of_gt (from_counts sum25_32 sum26_309)) (h.1 25 (by norm_num))