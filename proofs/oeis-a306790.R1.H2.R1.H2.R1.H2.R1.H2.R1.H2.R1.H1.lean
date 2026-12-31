import OMAReductions.R_oeis_a306790_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
A306790. A sharp bound for the square factor on 22501000 < n ≤ 45002000.

This interval needs neither exclusion in the hypothesis. The constant 73
can be reduced to 3. In fact the best non-strict factor is exactly
763541233 / 294431281, attained at n = 31814218 with q = 17159. A strict
factor 2 fails at just the sixteen inputs in peak.

First take the support of a product of sparse polynomials for T(z) and
3 T(y), then convolve that support with positive pentagonal numbers. The
coefficients count witnesses without carrying in base 8192. A truncated
first product gives a strong inequality and leaves 413 explicit triples
to handle. Each triple is checked inside Lean.

To prove optimality, intersect masks modulo twelve primes. Every possible
solution must survive. For surviving positions use exact integer square
roots, and bound the quotient in the divisibility condition by parity.

Source: https://oeis.org/A306790 (Zhi-Wei Sun, 2019)
Source: https://github.com/lefttosolve2/open-math-agents/blob/20bd01449264141bf1d7849b56fabd4ce148444f/reductions/oeis-a306790.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
Source: https://github.com/lefttosolve2/open-math-agents/pull/230270 (via LTS Wiki)
Credit: @lastguru-net for the packed polynomial idea in A254617.R2.H1.
The digit lemmas and balanced traversal adapt my A280455 proofs.
-/

namespace Tetra
open Finset

abbrev width := 13
abbrev radix := 2 ^ width
abbrev win := 11250500
def origin (i : ℕ) := (i+2)*win+1
def start (i : ℕ) := (i+1)*win+1
def tet (z : ℕ) := z*(z+1)*(z+2)/6
def tri (y : ℕ) := 3*tet y
def residue (n : ℕ) := 24*n+1
def root (j : ℕ) := 3*j+1+j%2
def pent (j : ℕ) := (root j)^2 / 24
def weight (y z : ℕ) := 12*(y*(y+1)*(y+2)) + 4*(z*(z+1)*(z+2))

def loc (f : Nat → Nat) (a b i : Nat) := min (f i - a) (b-a)
def stair (f : Nat → Nat) (lo hi i : Nat) : Nat → Nat
  | 0 => if lo ≤ f i ∧ f i < hi then 1 else 0
  | k+1 =>
    if f (i + 2 ^ (k + 1) - 1) < lo ∨ hi ≤ f i then 0
    else
      let j := i + 2 ^ k
      stair f lo hi i k + (stair f lo hi j k <<< (width * (loc f lo hi j - loc f lo hi i)))

def tile (f : Nat → Nat) (lo hi : Nat) :=
  stair f lo hi 0 15 <<< (width * loc f lo hi 0)

def ones (n : Nat) := ((1 <<< (width*n))-1)/(radix-1)
def mark (n v : Nat) : Nat :=
  let u := ones n
  ((v + 4095*u) &&& (4096*u)) >>> 12


def pairs := tile tet 0 (win+1) * tile tri 0 (win+1)
def support := mark (win+1) pairs
def pentagon (i : ℕ) := tile pent (start i) (start i + 2*win)
def bulk (i : ℕ) := (support * pentagon i) >>> (width*win)

/-- The sixteen exceptional inputs and their largest attainable square roots. -/
def peak : ℕ → ℕ
  | 24079673 => 15899
  | 24771239 => 16285
  | 26169233 => 16949
  | 27422688 => 18091
  | 27473288 => 17935
  | 27628803 => 17389
  | 29363858 => 18293
  | 30869443 => 18809
  | 31814218 => 17159
  | 33542519 => 17755
  | 34146704 => 18001
  | 35410143 => 20539
  | 35507674 => 20497
  | 40398574 => 19399
  | 42674418 => 22601
  | 43939958 => 21575
  | _ => 0

def Quality (n q : ℕ) : Prop :=
  residue n < 3*q^2 ∧ residue n * 17159^2 ≤ residue 31814218 * q^2 ∧
  (residue n < 2*q^2 ∨ peak n = q)

instance (n q : ℕ) : Decidable (Quality n q) := by unfold Quality;infer_instance

def Good (n : ℕ) := ∃ y z q : ℕ, weight y z + q^2 = residue n ∧ Quality n q

/- Each 34-bit record holds y, z and q. The ordering and even the number
of records are immaterial to soundness. The leaf test checks the equation
and all the required bounds. -/
def patches : ℕ → ℕ × ℕ
  | 0 => (6, 0x2addb6225b272bcace2adbde33a85634cbaa14b6611b18660c42c398a91ab11aba2bec3791317adf64ec6abda81d1aab3ecd9aebddb2c25a14ac63168ad8c32dad7a36466b82b167a860e435426b4b824dab928f3de9ebb4251a4aecaa72ad7b20709d9a55cae9fcb1a8392f2214f69c7a5ef1a49213c825d3ab4f8a6ca1fc668b3b3e1a9d2ec42ce777a0b0c9d2eb53567d4af2baa2e299ba63ba9932f952a0d4be5e3aecd3a12ac1a424bca9afb9d2ece15663fadece9e3e7ac1675db302599b2b4b2e598b4a3a99aa3347242cb2ca587dab83b268d9c7098c1e314ba3558572d9142a7ba24e1afab2924ecb17648f91519846adb8423b2b360a8c724bc61fceb64107c36d023a1db8011a)
  | 1 => (9, 0xdb5e6845370d99313da32624675a8b4e75d3ba2f4c374a91318dc825245f3d796333d216a2c1773aa6eeadb6e1e47f3c6b54acdd720a46b6fc9bb0eda2674c436abae6bfd9f65646f5e4b4e52dc7e764235e7acadbbffe37d4737292f37d7ae35497737b2e12caeea3c535cab407adbb6cb95f3b48d737d0d6de89351381d2dd5d6d39ab606a2d05d98ac9a136ed8851bdbbe3ac6768cb3459dc12cb8af45c8eb30da36abb63632a1506d7a2d097b6938ad1dca5aba3e36f28071abf36ef1ef435a3714d7569a3df68db0a97d34eb239741ab7230d9a6afb3b6c08f317c862e1a175a28a923d4ba96c035bd8a922c63a9948b37bb5a97d6964b47ea23c146fd892bcacf19ba3d28d68293bf326a94738d9eecc01f4c7b4a76d4ded01cb4dcb04c0cede214cb446b6056cbfe23cdf60bb069ed7de71c3740eb6a06be3af10eb33cb36b9d846c6a03638ac0c7d072cb2af5de9d90ad6b205c7f495b2c9bd7fe62c434fd85d24c16625d1f4e5a78f4b91ee82db522b08abcb6edc1ab4e39ed0fd50a44c77246b28ced6be3bc6b4a6b4466d676cd80b5e1b2e0ccf3ecf2632f7b627ed742cb847174b9615d71a1546b2ebb7603d6facb892f4bbbe11d652b8adb4d7a60f7cd2aa53eeec29bd43b092f81eb50a89b1ecd1eca2c7173b2ed0c932d428b54b8ad1bd4a2943d311cb961bcf463ac9f3f2b543abc7a0552f3c585b29d53acc0833bd96d21cc0ada0f3503a32faba3214d372d5b12c5d3963fc6b41487124cd8ad19fb2b78f52dcff2d308338fb3c83d11e7b4331acb7c4fd2c2c0a8b3119ab1fd0ca5546f3aaa76f7c38e0fcf344cb2e74d26eb6b033d899719cf7629c8f386b2c95cef6d21334efab6cbcf4a7b43b4448491fb0868351b350b523ec4d2e106f34bac8dace422248f492a30f7c7fada92332f9751dcdd64647f413b049fcfce5f453359a70f4d0523bc6b4528b719cd7282c271c18a72fc1ead02f73c3b1097c5568ec5328482529cdfa8a40743b92715cec2cb1af407a5ceeca06d600714d9272ec72a96c23201b10bfc62e384bb404b3002b79eeb962e02a392eb59a25d2f3b4b3624c5268dc4f2e59bb15c2e64bcc717ab3ca2c7a2d0243305b4053b85a774e336298d14ce0e9fba3275a110dcd42a0ba6e77ba618cc4a584673b0b2856c602d49eb37e95515cb1a5bc6b2dbacad0cb8a54c6ad4b98d41978e0d5bb1cab564dc73ad11fb27eb4a12cca68141317caa2f2c622d804b342a58f1bf66d5a92defb9483cde2943c2e41b24e3c976aab872b8b3460c85ad387ee61b9a41c71e76c5724082123c652d6083302b1489cc52ca173293b306bc84e5247b2d0af6acc39e0f4b7309b2464cc1ac996f132af2cdba6ae09d304ab6e06ca5e8abf31eeb4624bda6de933165b3882c286d2a0f0748092dc72ad013b035b36a5c2bad70d2e5eb60a5beca30cc2fd9b5879b67e5d4df1a6b3265c7beabb52b58a0938c38e5fc6ef1f91d2ec06ac1306aab9f33dc616cd0aad4595337c54ec6a231c8b2065c586cd0fef46b6251c226c628713eb363fc3dab2b3b06989d24c33ab83130e7b00abc5d20dc6f168a96dcc31aafb56de3b7c48bfaebab2f0fcafaabc5626ec2f02c9531ec2aa31c7ef01a1514c1a6d090b0579c712be06004a6f5db08bfc42e953c701ab4a01bde2c9a87105b2e32bda647c92f3ab12b5bdb2b1b770e3b2e3ac292434670c6a84e2c36e6bc2f077b0c97baca45ca30509f707bdaa8c41aadd9c338c1a682c0ae34b5e62b17638ce704ba44f7bfc6ca9eb047b2a65bc42bc31af7eb4055bebad087eec1b5630c1ea25466f49b4833bfba7dc1adda8692dc0b66ac2edefb428bbc96d088eff3b1086b896d0202f10acccfbf3282bfef06a0d06b61ead3b2de18eb27b6a2cb28ed3fa6106a9469d46ae7182923b0026c4a2c16ae6e5b6a297402ee58171eb8ee993ded39b5a48bb0a1bc7ac7cb5e69a02270cf6b52b7c34a076e12aec7e9c31eba6ec3a2ecb193324b6ba6544ededae0bab846cb86edb0a52f2b3ce5cc66d4bb3a38b776b8ac63288af58b65664c3ed9c8a519b312a638ed7b9ad0b9eaee78a6d41a8ae0)
  | _ => (0,0)

def recordAt (i j : ℕ) := (patches i).2 >>> (34*j)
def ry (i j : ℕ) := recordAt i j % 512
def rz (i j : ℕ) := (recordAt i j >>> 9) % 1024
def rq (i j : ℕ) := (recordAt i j >>> 19) % 32768
def total (i j : ℕ) := weight (ry i j) (rz i j) + (rq i j)^2
def pos (i j : ℕ) :=
  if 0 < rq i j then min (total i j / 24 - origin i) win else win

def patchTree (i j : ℕ) : ℕ → ℕ
  | 0 => if total i j = residue (origin i + pos i j) ∧
            Quality (origin i + pos i j) (rq i j) then 1 else 0
  | k+1 =>
    let m := j + 2^k
    let a := patchTree i j k
    if pos i j ≤ pos i m then a ||| (patchTree i m k <<< (width*(pos i m - pos i j))) else a
def fixes (i : Nat) := patchTree i 0 (patches i).1 <<< (width*pos i 0)
def band (i : Nat) := mark win (bulk i ||| fixes i) == ones win

def read (a k : ℕ) : ℕ := a / radix ^ k % radix

theorem read_and (a b k : ℕ) : read (a &&& b) k = read a k &&& read b k := by
  simp only [read, ← pow_mul, Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem read_or (a b k : ℕ) : read (a ||| b) k = read a k ||| read b k := by
  simp only [read, ← pow_mul, Nat.or_div_two_pow, Nat.or_mod_two_pow]

theorem read_drop (v t k : ℕ) : read (v >>> (width*t)) k = read v (t+k) := by
  rw [read,read,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,pow_mul,pow_add]

theorem read_shift (v t k : ℕ) :
    read (v <<< (width*t)) k = if t ≤ k then read v (k-t) else 0 := by
  rw [Nat.shiftLeft_eq, pow_mul]
  change read (v * radix ^ t) k = _
  split
  · rename_i h
    rw [read,read,show radix^k = radix^t * radix^(k-t) by rw [← pow_add, Nat.add_sub_of_le h],
      ← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by positivity)]
  · rename_i h
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ t by omega)
    rw [read, hd, pow_add, pow_succ,show v * (radix^k * radix * radix^d) =
        (v * radix^d * radix) * radix^k by ac_rfl, Nat.mul_div_cancel _ (by positivity),Nat.mul_mod_left]

theorem read_pow (c i k : ℕ) (hc : c < radix) :
    read (c * radix^i) k = if k = i then c else 0 := by
  have hr : read (c <<< (width*i)) k = _ := read_shift c i k
  rw [Nat.shiftLeft_eq,pow_mul] at hr
  rw [hr]
  split
  · rename_i h
    split
    · rename_i he
      simp [read,he,Nat.mod_eq_of_lt hc]
    · rename_i he
      have hl : c < radix^(k-i) := hc.trans_le (Nat.le_self_pow (by omega) _)
      simp [read, Nat.div_eq_of_lt hl]
  · split <;> first | rfl | omega

theorem read_sum {α : Type*} (s : Finset α) (f : α → ℕ)
    (h : ∀ k, ∑ i ∈ s, read (f i) k < radix) (t : ℕ) :
    read (∑ i ∈ s, f i) t = ∑ i ∈ s, read (f i) t := by
  have he (k : ℕ) : (∑ i ∈ s, f i) / radix^k = ∑ i ∈ s, f i / radix^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih]
      simp only [← Nat.div_div_eq_div_mul]
      have eq : (∑ i ∈ s, f i / radix^k) =
          (∑ i ∈ s, read (f i) k) + radix * (∑ i ∈ s, f i / radix^k / radix) := by
        simp only [mul_sum, ← sum_add_distrib,read,Nat.mod_add_div]
      rw [eq, Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (h k),zero_add]
  unfold read
  rw [he]
  exact (Finset.sum_nat_mod _ _ _).trans (Nat.mod_eq_of_lt (h t))

theorem read_add (a b : ℕ) (h : ∀ k, read a k + read b k < radix) (t : ℕ) :
    read (a+b) t = read a t + read b t := by
  let f (i : ℕ) := if i = 0 then a else b
  have hh (k : ℕ) : ∑ i ∈ range 2, read (f i) k < radix := by
    simpa [f,sum_range_succ] using h k
  simpa [f,sum_range_succ] using read_sum _ f hh t

theorem ones_eq (n : ℕ) : ones n = ∑ j ∈ range n, radix^j := by
  have hh (t : ℕ) : (∑ j ∈ range t, radix^j) * (radix-1) + 1 = radix^t := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,add_mul,pow_succ]
      rw [add_comm (_ * (radix-1)),add_assoc,ih,← Nat.mul_succ]
      rfl
  rw [ones,Nat.shiftLeft_eq,one_mul,pow_mul,← hh n,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide)]

theorem read_ones (c n k : ℕ) (hc : c < radix) :
    read (c * ones n) k = if k < n then c else 0 := by
  rw [ones_eq,mul_sum]
  have he (t : ℕ) : ∑ j ∈ range n, read (c * radix^j) t = if t < n then c else 0 := by
    simp [read_pow _ _ _ hc]
  rw [read_sum _ _ (by intro t;rw [he];split <;> omega),he]


private theorem read_one (n k : ℕ) :
    read (ones n) k = if k < n then 1 else 0 := by
  simpa only [one_mul] using read_ones 1 n k (by decide)

private theorem read_bit12 (z k : ℕ) :
    read (z >>> 12) k &&& 1 = read z k / 4096 := by
  have he : z >>> 12 / radix^k = z / radix^k / 4096 := by
    rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm]
  rw [show ∀ u : ℕ, u &&& 1 = u%2 from fun u => Nat.and_two_pow_sub_one_eq_mod u 1,read,he,read]
  change _ % 8192 % 2 = _ % 8192 / 4096
  omega

theorem mark_digit {v : ℕ} (n k : ℕ) (hb : ∀ j, read v j < 4096) :
    read (mark n v) k = if k < n ∧ read v k ≠ 0 then 1 else 0 := by
  have hs (j : ℕ) : read v j + read (4095*ones n) j < radix := by
    rw [read_ones _ _ _ (by decide)]
    change _ < 8192
    have := hb j
    split <;> omega
  have he : mark n v = ((v + 4095*ones n) >>> 12) &&& ones n := by
    unfold mark
    rw [Nat.shiftRight_eq_div_pow,Nat.and_div_two_pow,Nat.shiftRight_eq_div_pow,
        Nat.mul_div_cancel_left _ (show 0 < 4096 by decide)]
  rw [he,read_and,read_one]
  split
  · rename_i h
    rw [read_bit12,read_add _ _ hs,read_ones _ _ _ (by decide),if_pos h]
    have := hb k
    split <;> omega
  · rename_i h
    simp [h]

theorem mark_bound {v : ℕ} (n k : ℕ) (hb : ∀ j, read v j < 4096) :
    read (mark n v) k ≤ 1 := by
  rw [mark_digit _ _ hb]; split <;> omega

theorem mark_back {v n k : ℕ} (hb : ∀ j, read v j < 4096)
    (h : mark n v = ones n) (hk : k < n) : read v k ≠ 0 := by
  have eq := congrArg (fun z => read z k) h
  change read (mark n v) k = read (ones n) k at eq
  rw [mark_digit _ _ hb, read_one, if_pos hk] at eq
  by_contra hx
  simp [hx] at eq

theorem from_or {a b k : ℕ} (h : read (a ||| b) k ≠ 0) :
    read a k ≠ 0 ∨ read b k ≠ 0 := by
  by_contra! hp
  apply h
  simp [read_or,hp]


def cut (f : ℕ → ℕ) (lo hi : ℕ) :=
  (range (2^15)).filter fun j => lo ≤ f j ∧ f j < hi

theorem tile_eq {f : ℕ → ℕ} (hf : Monotone f) (lo hi : ℕ) :
    tile f lo hi = ∑ j ∈ cut f lo hi, radix ^ (f j - lo) := by
  let g := loc f lo hi
  have hg : Monotone g := fun _ _ h => min_le_min (Nat.sub_le_sub_right (hf h) _) le_rfl
  have ht (i k : ℕ) : stair f lo hi i k * radix ^ g i =
      ∑ j ∈ range (2^k), if lo ≤ f (i+j) ∧ f (i+j) < hi then radix^(f (i+j) - lo) else 0 := by
    induction k generalizing i with
    | zero =>
      simp only [stair,pow_zero, sum_range_one,add_zero]
      split
      · rename_i h
        rw [one_mul,show g i = f i-lo from min_eq_left (Nat.sub_le_sub_right h.2.le _)]
      · rw [zero_mul]
    | succ k ih =>
      rw [stair]
      split
      · rename_i h
        rw [zero_mul]
        symm
        apply sum_eq_zero
        intro j hj
        have h' := mem_range.mp hj
        apply if_neg
        rcases h with h | h
        · have hu := hf (show i+j ≤ i+2^(k+1)-1 by omega)
          omega
        · have hu := hf (Nat.le_add_right i j)
          omega
      · have hm := hg (Nat.le_add_right i (2^k))
        simp only [Nat.shiftLeft_eq, pow_mul]
        rw [add_mul,ih, mul_assoc,← pow_add, Nat.sub_add_cancel hm, ih]
        rw [pow_succ, Nat.mul_two, sum_range_add]
        simp only [Nat.add_assoc]
  rw [tile,Nat.shiftLeft_eq,pow_mul,ht,cut,sum_filter]
  simp only [zero_add]

theorem move_sum (s : Finset ℕ) (f : ℕ → ℕ) (v : ℕ)
    (h : ∀ k, read v k ≤ 1) (hs : s.card < 4096) (t : ℕ) :
    read (v * ∑ i ∈ s, radix ^ f i) t ≤ s.card ∧
    (read (v * ∑ i ∈ s, radix ^ f i) t ≠ 0 →
      ∃ i ∈ s, f i ≤ t ∧ read v (t-f i) ≠ 0) := by
  have he (i k : ℕ) : read (v * radix ^ f i) k =
      if f i ≤ k then read v (k-f i) else 0 := by
    simpa only [Nat.shiftLeft_eq,pow_mul] using read_shift v (f i) k
  have hb (k : ℕ) : (∑ i ∈ s, read (v * radix ^ f i) k) ≤ s.card :=
    calc
      _ ≤ ∑ _i ∈ s, 1 := sum_le_sum fun i _ => by rw [he];split;exact h _;decide
      _ = _ := by simp
  rw [mul_sum, read_sum _ _ (fun k => (hb k).trans_lt (hs.trans (by decide)))]
  refine ⟨hb t,fun hn => ?_⟩
  by_contra! hu
  apply hn
  refine sum_eq_zero fun i hi => ?_
  rw [he]
  split
  · exact hu _ hi (by assumption)
  · rfl

theorem unique_digit (a : Finset ℕ) (f : ℕ → ℕ)
    (hi : ∀ x ∈ a, ∀ y ∈ a, f x = f y → x = y) (t : ℕ) :
    read (∑ i ∈ a, radix ^ f i) t ≤ 1 ∧
      (read (∑ i ∈ a, radix ^ f i) t ≠ 0 → ∃ i ∈ a, t = f i) := by
  let s (k : ℕ) := a.filter (fun i => k = f i)
  have hs (k : ℕ) : (s k).card ≤ 1 := by
    apply card_le_one.mpr
    intro i ui j uj
    obtain ⟨hi',ei⟩ := mem_filter.mp ui
    obtain ⟨hj',ej⟩ := mem_filter.mp uj
    exact hi i hi' j hj' (ei.symm.trans ej)
  have eq (k : ℕ) : (∑ i ∈ a, read (radix^f i) k) = (s k).card := by
    have hh (i : ℕ) : read (radix^f i) k = if k = f i then 1 else 0 := by
      simpa only [one_mul] using read_pow 1 (f i) k (by decide)
    simp only [hh,s,sum_boole,Nat.cast_id]
  rw [read_sum _ _ (by intro k;rw [eq];exact (hs k).trans_lt (by decide)),eq]
  refine ⟨hs t,fun hn => ?_⟩
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  exact ⟨j,mem_filter.mp hj⟩

open Finset

theorem tet_eq (z : ℕ) : 6*tet z = z*(z+1)*(z+2) := by
  have hd : 6 ∣ z*(z+1)*(z+2) := by
    induction z with
    | zero => simp
    | succ z ih =>
      have he : 2 ∣ (z+1)*(z+2) := by
        rcases show 2 ∣ z+1 ∨ 2 ∣ z+2 by omega with h | h
        · exact dvd_mul_of_dvd_left h _
        · exact dvd_mul_of_dvd_right h _
      rw [show (z+1)*(z+1+1)*(z+1+2) = z*(z+1)*(z+2)+3*((z+1)*(z+2)) by ring]
      exact dvd_add ih (Nat.mul_dvd_mul (dvd_refl 3) he)
  exact Nat.mul_div_cancel' hd

theorem weight_eq (y z : ℕ) : weight y z = 24*(tri y + tet z) := by
  unfold weight tri
  rw [← tet_eq,← tet_eq]
  ring

theorem mono_tet : StrictMono tet := by
  apply strictMono_nat_of_lt_succ
  intro z
  apply lt_of_mul_lt_mul_left _ (by decide : (0:ℕ) ≤ 6)
  rw [tet_eq,tet_eq]
  nlinarith [Nat.zero_le (z^2)]

theorem mono_tri : Monotone tri :=
  fun _ _ h => Nat.mul_le_mul_left _ (mono_tet.monotone h)

theorem pent_eq (j : ℕ) : (root j)^2 = residue (pent j) := by
  let k := j/2
  have hh : root j = 6*k+1 ∨ root j = 6*k+5 := by unfold root k;omega
  suffices ∃ u : ℕ, (root j)^2 = 24*u+1 by
    obtain ⟨u,hu⟩ := this
    unfold residue pent
    rw [hu]
    omega
  rcases hh with hh|hh
  · have hd : 2 ∣ k*(3*k+1) := by
      rcases show 2 ∣ k ∨ 2 ∣ 3*k+1 by omega with h|h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    obtain ⟨u,hu⟩ := hd
    exact ⟨u, by rw [hh];nlinarith only [hu]⟩
  · have hd : 2 ∣ (k+1)*(3*k+2) := by
      rcases show 2 ∣ k+1 ∨ 2 ∣ 3*k+2 by omega with h|h
      · exact dvd_mul_of_dvd_left h _
      · exact dvd_mul_of_dvd_right h _
    obtain ⟨u,hu⟩ := hd
    exact ⟨u, by rw [hh];nlinarith only [hu]⟩

theorem mono_pent : Monotone pent := by
  intro a b hab
  have hr : root a ≤ root b := by
    rcases hab.eq_or_lt with h|h
    · exact h ▸ le_rfl
    · unfold root; omega
  exact Nat.div_le_div_right (Nat.pow_le_pow_left hr _)

theorem cut_card {g : ℕ → ℕ} (hg : Monotone g) (a b lo hi : ℕ)
    (hlo : a = 0 ∨ g (a-1) < lo) (hhi : hi ≤ g b) :
    (cut g lo hi).card ≤ b-a := by
  rw [← Nat.card_Ico]
  apply card_le_card
  intro j hj
  obtain ⟨_,hl,hh⟩ := mem_filter.mp hj
  apply mem_Ico.mpr
  constructor
  · by_contra! h
    have := hg (show j ≤ a-1 by omega)
    omega
  · exact lt_of_not_ge fun h => (hg h).not_gt (hh.trans_le hhi)

theorem psize {i : ℕ} (hi : i < 2) :
    (cut pent (start i) (start i + 2*win)).card < 4096 := by
  rcases show i=0 ∨ i=1 by omega with rfl | rfl
  · exact (cut_card mono_pent 5477 9500 _ _ (by decide) (by decide)).trans_lt (by decide)
  · exact (cut_card mono_pent 7740 11000 _ _ (by decide) (by decide)).trans_lt (by decide)


open Finset

theorem first (k : ℕ) :
    read (tile tet 0 (win+1)) k ≤ 1 ∧
    (read (tile tet 0 (win+1)) k ≠ 0 → ∃ z, k = tet z) := by
  rw [tile_eq mono_tet.monotone]
  simp only [Nat.sub_zero]
  have hp := unique_digit (cut tet 0 (win+1)) tet (fun _ _ _ _ h => mono_tet.injective h) k
  exact ⟨hp.1, fun h => by obtain ⟨z,_,hz⟩ := hp.2 h; exact ⟨z,hz⟩⟩

theorem pairs_spec (k : ℕ) :
    read pairs k < 4096 ∧
    (read pairs k ≠ 0 → ∃ y z, k = tri y + tet z) := by
  have hc : (cut tri 0 (win+1)).card < 4096 :=
    (cut_card mono_tri 0 300 _ _ (Or.inl rfl) (by decide)).trans_lt (by decide)
  rw [pairs,tile_eq mono_tri]
  simp only [Nat.sub_zero]
  have hp := move_sum _ tri _ (fun j => (first j).1) hc k
  refine ⟨hp.1.trans_lt hc, fun h => ?_⟩
  obtain ⟨y,_,hl,hv⟩ := hp.2 h
  obtain ⟨z,hz⟩ := (first _).2 hv
  exact ⟨y,z,by omega⟩

theorem supp_spec (k : ℕ) :
    read support k ≤ 1 ∧
    (read support k ≠ 0 → k ≤ win ∧ ∃ y z, k = tri y + tet z) := by
  have hb (j : ℕ) := (pairs_spec j).1
  refine ⟨mark_bound _ _ hb, fun h => ?_⟩
  rw [support,mark_digit _ _ hb] at h
  split at h
  · rename_i hp
    exact ⟨Nat.le_of_lt_succ hp.1,(pairs_spec k).2 hp.2⟩
  · contradiction

theorem bulk_spec (i t : ℕ) (hi : i < 2) :
    read (bulk i) t < 4096 ∧ (read (bulk i) t ≠ 0 → Good (origin i + t)) := by
  have hc := psize hi
  rw [bulk,read_drop,pentagon,tile_eq mono_pent]
  have hp := move_sum _ (fun j => pent j - start i) _ (fun k => (supp_spec k).1) hc (win+t)
  refine ⟨hp.1.trans_lt hc, fun h => ?_⟩
  obtain ⟨j,hj,hl,hv⟩ := hp.2 h
  obtain ⟨_,hj',_⟩ := mem_filter.mp hj
  obtain ⟨hs,y,z,hz⟩ := (supp_spec _).2 hv
  have he : origin i = start i + win := by unfold origin start; ring
  have hn : origin i + t = tri y + tet z + pent j := by omega
  have hd : tri y + tet z ≤ pent j := by unfold start at hj' hl hz hs; unfold win at *;omega
  refine ⟨y,z,root j,?_,?_⟩
  · rw [weight_eq,pent_eq,hn];unfold residue;ring
  · rw [hn]
    unfold Quality
    rw [pent_eq]
    unfold residue
    exact ⟨by omega,by omega,Or.inl (by omega)⟩

def Safe (u v : ℕ) : Prop := ∀ k, read v k ≤ 1 ∧ (read v k ≠ 0 → Good (u+k))

theorem safe_shift {u v d : ℕ} (h : Safe (u+d) v) : Safe u (v <<< (width*d)) := by
  intro k
  rw [read_shift]
  split
  · rename_i hd
    have hp := h (k-d)
    rw [add_assoc, Nat.add_sub_of_le hd] at hp
    exact hp
  · simp

theorem safe_or {u a b : ℕ} (ha : Safe u a) (hb : Safe u b) : Safe u (a ||| b) := by
  intro k
  constructor
  · rw [read_or]
    have la := (ha k).1
    have lb := (hb k).1
    have h := Nat.or_lt_two_pow (n:=1) (x:=read a k) (y:=read b k)
      (by change _ < 2;omega) (by change _ < 2;omega)
    exact Nat.le_of_lt_succ h
  · intro hp
    exact (from_or hp).elim (ha k).2 (hb k).2

theorem safe_leaf (u v : ℕ) (h : v = 0 ∨ v = 1 ∧ Good u) : Safe u v := by
  intro k
  have hv : v ≤ 1 := by rcases h with h|h <;> omega
  have he : read v k = if k = 0 then v else 0 := by
    simpa only [pow_zero,mul_one] using read_pow v 0 k (hv.trans_lt (by decide))
  rw [he]
  split
  · rename_i hk
    subst k
    exact ⟨hv, fun hn => (h.resolve_left hn).2⟩
  · simp

theorem safe_tree (i j h : ℕ) :
    Safe (origin i + pos i j) (patchTree i j h) := by
  induction h generalizing j with
  | zero =>
    apply safe_leaf
    rw [patchTree]
    split
    · rename_i hv
      right
      exact ⟨rfl, ry i j, rz i j, rq i j,hv.1,hv.2⟩
    · exact Or.inl rfl
  | succ k ih =>
    simp only [patchTree]
    split
    · rename_i hm
      apply safe_or (ih j)
      apply safe_shift
      rw [add_assoc,Nat.add_sub_of_le hm]
      exact ih _
    · exact ih j

theorem fixes_spec (i : ℕ) : Safe (origin i) (fixes i) :=
  safe_shift (safe_tree i 0 (patches i).1)

theorem band_spec (i k : ℕ) (hi : i < 2) (hb : band i = true) (hk : k < win) :
    Good (origin i + k) := by
  have hu (t : ℕ) : read (bulk i ||| fixes i) t < 4096 := by
    rw [read_or]
    exact Nat.or_lt_two_pow (n:=12)
      (bulk_spec i t hi).1 ((fixes_spec i t).1.trans_lt (by decide))
  have hf := mark_back hu (beq_iff_eq.mp hb) hk
  exact (from_or hf).elim (bulk_spec i k hi).2 (fixes_spec i k).2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 120000000 in
private def firstBand : PLift (band 0 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 10000 in
set_option maxHeartbeats 120000000 in
private def secondBand : PLift (band 1 = true) := ⟨by decide +kernel⟩

theorem all_good (n : ℕ) (hlo : 22501000 < n) (hhi : n ≤ 45002000) : Good n := by
  by_cases h : n ≤ 33751500
  · have he : n = origin 0 + (n-22501001) := by unfold origin win;omega
    rw [he]
    exact band_spec 0 _ (by decide) firstBand.down (by unfold win;omega)
  · have he : n = origin 1 + (n-33751501) := by unfold origin win;omega
    rw [he]
    exact band_spec 1 _ (by decide) secondBand.down (by unfold win;omega)

/- A second, independent pass certifies the exceptional inputs. For fixed y
   each modulus gives a bit mask of possible z. We need only that every
   solution survives all masks. -/
def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && every f i

theorem every_ok {f : ℕ → Bool} {l : ℕ} (h : every f l = true) {i : ℕ} (hi : i < l) :
    f i = true := by
  induction l with
  | zero => omega
  | succ k ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl|rfl
    · exact ih h.2 hl
    · exact h.1

def zterm (z : ℕ) := 4*(z*(z+1)*(z+2))
def yterm (y : ℕ) := 12*(y*(y+1)*(y+2))

def checkRow (p tab : ℕ) : Bool :=
  every (fun z => every (fun q => tab.testBit (((zterm z + q^2)%p)*p+z)) p) p

def expand (p x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 =>
    let a := expand p x k
    a ||| (a <<< (p*2^k))

theorem expand_ok {p x z : ℕ} {k : ℕ} (hl : z < p*2^k)
    (hb : x.testBit (z%p) = true) : (expand p x k).testBit z = true := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero,mul_one] at hl
    rw [Nat.mod_eq_of_lt hl] at hb
    exact hb
  | succ k ih =>
    rw [expand,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases h : z < p*2^k
    · simp [ih h hb]
    · have he : (z-p*2^k)%p = z%p := by
        conv => rhs;rw [← Nat.sub_add_cancel (le_of_not_gt h)]
        rw [Nat.add_mul_mod_self_left]
      rw [pow_succ,← mul_assoc] at hl
      have hv := ih (z:=z-p*2^k) (by omega) (by rw [he];exact hb)
      simp [hv, le_of_not_gt h]

def screen (p tab r : ℕ) :=
  expand p ((tab >>> ((r%p)*p)) % 2^p) 8

theorem screen_ok {p tab r z q : ℕ} (hp : 5 ≤ p) (ht : checkRow p tab = true)
    (hz : z < 1024) (he : zterm z + q^2 = r) : (screen p tab r).testBit z = true := by
  have h0 : 0 < p := by omega
  have h1 := Nat.mod_lt z h0
  have h2 := Nat.mod_lt q h0
  have hx := every_ok (every_ok ht h1) h2
  have hm : (zterm (z%p) + (q%p)^2)%p = r%p := by
    rw [← he]
    simp only [zterm, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
  rw [hm] at hx
  apply expand_ok (by change z < p*256;omega)
  rw [Nat.testBit_mod_two_pow,decide_eq_true h1,Bool.true_and,Nat.testBit_shiftRight]
  exact hx

def tables : List (ℕ × ℕ) := [
  (5,0x1b113bf),
  (7,0x70b7b15b78e7),
  (11,0x463968b43f431b39ea1f965bbcee57),
  (13,0x1e333d9662f4fa3761951530dd9be5e8c937b98f891),
  (17,0x19363dd979fb03302a4e942ed7193339bcfe7b319931d6e852e5a81901bf7d3778d939a59),
  (19,0x797330386ed91b36ec05b948295417b5eed3e6220fb07dd8c3a4ca90beab5f6f1bfe46913b244f3fb98b2fb2c9),
  (23,0x72f97077ad80972341f799580a7a4ae3c366ceed2f09603775ab2d7bffb5a6d26d290012b7b52889fcf78524464d9e1c54d0dff6b3287edd8b7f2508f8b059f919d9),
  (29,0x1d2280ab38d4e100fbb3103ed25e2fa680cabc395939e61f9ed4eb55571bbe7a9315e247112df1418389c4b5b09bbd519cd7ff1ffd673357bb21a5a472383051f6911c48f5392bcfba1d555aed6f3f0cf3935387aa602cbe8f496f0119bbe010e563baa02897ecdfb37),
  (31,0x2f265d204c40ee96dbda72f29aaf4905879d20bdc7a9ad86d3e61a245b147836fbe4d0954647362870ed9c0c9a9eb9973b10cff8b7de7f12a1513abd5ba1c20b70047b91cb31435367e32478fdd98ecfab7a6c1049f4fbb2edf3cc1a4e253d0e237da30f2fb68553505cd216db447ee6fda2cdc5e06b4a7f),
  (37,0x1a6ecbc4330da3c379972a6414e3f019b948ee06ee331141cc395d8364466bf6a4b6bdd3d799b1648bcbd679f83ddeed230b8d7c4af0a97e624b681522a96d86331fef643fb30c7cec39e5564759121889566f60decd522309135c4d55f386e7c611bf84deff198c36d2a89502da48dfd2a1ea47d63a1896ef7783f3cd7a7a24d1b23d7977adacadfacc44983753867051198eec1ee253b301f8e504ca9933d878b639847a6ecb8e6b9d671),
  (41,0x1c2fb5a1eebcac5c8584e94524b322c3f89be2d8bba18c65146934e2c8fc8600ce71bd97b93b4c99eb7abb4eb66c7da43a6a2ac83ea7a897f06f7e6e8464281e7157f239723dc66c1d758a46c2bcee80795761112f87676d24afefb639f37336b99b99823830638c18388333333ad99d9f78dbefea494dcdc3e9111dd53c02ee7286c4a35d706cc7789d389fd51cf0284c42ecfdec1fd22bcaf866a8acb84b7c6cdae5babdaf3265b933d37b1ce600c27e268e5b2c514c630bba368fb23f06899a49456e4342746a7aef0b5be8786a342c561),
  (43,0x7a8e70cef632f23503407f25fad3cf2b18684b1c7558204d63f2ec59bb5f649173f2c37a8e9ea01dda8f9e7c6b8cf95b8fc7f3bf45314bc9919470de2cb54393a6733da54648be367fd3141e42b8f5a52092a0b91cc825b53901333c56d06a527e7aa7fad977e01333b627a11b0d11f56b4a83ba793b91dcd399bfc28b3502d50c1dad4fa4ae399bfb1a92df667b17d5b7dad28715ec3eb9a02c9c176cead2198c91b1ead65c2f8eb3b361eb9ae81180e1712f06714e083075223fd4347529e7839bb6c829132c4781ca6fdf6a8e396f6f315861a502d80fedfa9d85bc94678c750fdd1d651d11)]

def audit : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,tab)::ts => decide (5 ≤ p) && checkRow p tab && audit ts

def combine (r : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 2^1024-1
  | (p,tab)::ts => screen p tab r &&& combine r ts

theorem combine_ok {r z q : ℕ} (hz : z < 1024) (he : zterm z + q^2 = r)
    {ts : List (ℕ × ℕ)} (ht : audit ts = true) : (combine r ts).testBit z = true := by
  induction ts with
  | nil =>
    rw [combine,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hz
  | cons a ts ih =>
    rcases a with ⟨p,tab⟩
    simp only [audit,Bool.and_eq_true,decide_eq_true_eq] at ht
    rw [combine,Nat.testBit_and,ih ht.2,Bool.and_true]
    exact screen_ok ht.1.1 ht.1.2 hz he

def leaves (r b i a : ℕ) : ℕ → Bool
  | 0 => a == 0 || decide (r ≤ zterm i + b) ||
          (Nat.sqrt (r-zterm i))^2 != r-zterm i
  | k+1 => if a = 0 then true else
    leaves r b i (a % 2^(2^k)) k && leaves r b (i+2^k) (a >>> (2^k)) k

theorem leaves_ok {r b i a k d q : ℕ} (hd : d < 2^k) (hb : a.testBit d = true)
    (he : zterm (i+d) + q^2 = r) (hc : leaves r b i a k = true) : q^2 ≤ b := by
  have ha : a ≠ 0 := by rintro rfl; simp at hb
  induction k generalizing i a d with
  | zero =>
    have : d = 0 := by rw [pow_zero] at hd; omega
    subst d
    rw [add_zero] at he
    have hm : r-zterm i = q^2 := by omega
    simp [leaves,ha,hm,Nat.sqrt_eq'] at hc
    omega
  | succ k ih =>
    rw [leaves, if_neg ha,Bool.and_eq_true] at hc
    rw [pow_succ] at hd
    by_cases hl : d < 2^k
    · have hp : (a%2^(2^k)).testBit d = true := by
        rw [Nat.testBit_mod_two_pow,decide_eq_true hl,Bool.true_and,hb]
      exact ih hl hp he hc.1 (by intro h;rw [h] at hp;simp at hp)
    · have hp : (a >>> (2^k)).testBit (d-2^k) = true := by
        rw [Nat.testBit_shiftRight,Nat.add_sub_of_le (le_of_not_gt hl),hb]
      have he' : zterm (i+2^k+(d-2^k)) + q^2 = r := by
        rw [add_assoc,Nat.add_sub_of_le (le_of_not_gt hl),he]
      exact ih (by omega) hp he' hc.2 (by intro h;rw [h] at hp;simp at hp)

def exempt (n b : ℕ) : Bool :=
  every (fun y =>
    let r := residue n - yterm y
    decide (r ≤ b^2) || leaves r (b^2) 0 (combine r tables) 10) 450

theorem exempt_ok {n b y z q : ℕ} (hn : n ≤ 45002000)
    (ht : audit tables = true) (hc : exempt n b = true)
    (he : weight y z + q^2 = residue n) : q ≤ b := by
  have hw := weight_eq y z
  have hy : y < 450 := by
    by_contra! h
    have hp : 45002000 < tri 450 := by decide
    have := mono_tri h
    unfold residue at he
    omega
  have hz : z < 1024 := by
    by_contra! h
    have hp : 45002000 < tet 1024 := by decide
    have := mono_tet.monotone h
    unfold residue at he
    omega
  have hm : yterm y + zterm z + q^2 = residue n := he
  have he' : zterm z + q^2 = residue n - yterm y := by omega
  have hb := combine_ok hz he' ht
  have hv := every_ok hc hy
  have hs : q^2 ≤ b^2 := by
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hv
    rcases hv with hv | hv
    · omega
    · exact leaves_ok (by exact hz : z < 2^10) hb (by rw [zero_add];exact he') hv
  exact le_of_not_gt (fun h => hs.not_gt (Nat.pow_lt_pow_left h (by decide)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def tablesOK : PLift (audit tables = true) := ⟨by decide +kernel⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check24079673 : PLift (exempt 24079673 15899 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check24771239 : PLift (exempt 24771239 16285 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check26169233 : PLift (exempt 26169233 16949 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check27422688 : PLift (exempt 27422688 18091 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check27473288 : PLift (exempt 27473288 17935 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check27628803 : PLift (exempt 27628803 17389 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check29363858 : PLift (exempt 29363858 18293 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check30869443 : PLift (exempt 30869443 18809 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check31814218 : PLift (exempt 31814218 17159 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check33542519 : PLift (exempt 33542519 17755 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check34146704 : PLift (exempt 34146704 18001 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check35410143 : PLift (exempt 35410143 20539 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check35507674 : PLift (exempt 35507674 20497 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check40398574 : PLift (exempt 40398574 19399 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check42674418 : PLift (exempt 42674418 22601 = true) := ⟨by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 70000000 in
private def check43939958 : PLift (exempt 43939958 21575 = true) := ⟨by decide +kernel⟩

set_option maxHeartbeats 1000000 in
theorem peak_info (n : ℕ) (hn : peak n ≠ 0) :
    22501000 < n ∧ n ≤ 45002000 ∧ 2*(peak n)^2 ≤ residue n ∧ exempt n (peak n) = true := by
  by_cases h0 : n = 24079673
  · subst n
    exact ⟨by decide,by decide,by decide,check24079673.down⟩
  by_cases h1 : n = 24771239
  · subst n
    exact ⟨by decide,by decide,by decide,check24771239.down⟩
  by_cases h2 : n = 26169233
  · subst n
    exact ⟨by decide,by decide,by decide,check26169233.down⟩
  by_cases h3 : n = 27422688
  · subst n
    exact ⟨by decide,by decide,by decide,check27422688.down⟩
  by_cases h4 : n = 27473288
  · subst n
    exact ⟨by decide,by decide,by decide,check27473288.down⟩
  by_cases h5 : n = 27628803
  · subst n
    exact ⟨by decide,by decide,by decide,check27628803.down⟩
  by_cases h6 : n = 29363858
  · subst n
    exact ⟨by decide,by decide,by decide,check29363858.down⟩
  by_cases h7 : n = 30869443
  · subst n
    exact ⟨by decide,by decide,by decide,check30869443.down⟩
  by_cases h8 : n = 31814218
  · subst n
    exact ⟨by decide,by decide,by decide,check31814218.down⟩
  by_cases h9 : n = 33542519
  · subst n
    exact ⟨by decide,by decide,by decide,check33542519.down⟩
  by_cases h10 : n = 34146704
  · subst n
    exact ⟨by decide,by decide,by decide,check34146704.down⟩
  by_cases h11 : n = 35410143
  · subst n
    exact ⟨by decide,by decide,by decide,check35410143.down⟩
  by_cases h12 : n = 35507674
  · subst n
    exact ⟨by decide,by decide,by decide,check35507674.down⟩
  by_cases h13 : n = 40398574
  · subst n
    exact ⟨by decide,by decide,by decide,check40398574.down⟩
  by_cases h14 : n = 42674418
  · subst n
    exact ⟨by decide,by decide,by decide,check42674418.down⟩
  by_cases h15 : n = 43939958
  · subst n
    exact ⟨by decide,by decide,by decide,check43939958.down⟩
  simp [peak] at hn

/-- The two conditions on the remainder, without the quantitative bound. -/
def Admissible (n q : ℕ) : Prop :=
  ∃ y z : ℕ, weight y z < 24*n ∧ q^2 ∣ residue n - weight y z

theorem make {y z q n : ℕ} (he : weight y z + q^2 = residue n)
    (hq : residue n < 3*q^2) (hn : 0 < n) : Admissible n q := by
  refine ⟨y,z,?_,?_⟩
  · unfold residue at *
    omega
  · rw [show residue n - weight y z = q^2 by omega]

theorem recover {n q : ℕ} (ha : Admissible n q) (hq : residue n < 3*q^2) :
    ∃ y z, weight y z + q^2 = residue n := by
  obtain ⟨y,z,hw,k,hk⟩ := ha
  refine ⟨y,z,?_⟩
  have hsmall : k < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left (q^2) h
    omega
  unfold weight residue at *
  rcases show k=0 ∨ k=1 ∨ k=2 by omega with rfl|rfl|rfl <;> omega

/-- On each listed exception the displayed root is attained and optimal,
    even when the quotient after division by the square can be arbitrary. -/
theorem maximum (n : ℕ) (hp : peak n ≠ 0) :
    Admissible n (peak n) ∧ ∀ q, Admissible n q → q ≤ peak n := by
  obtain ⟨hl,hu,hs,hc⟩ := peak_info n hp
  obtain ⟨y,z,q,he,h3,_,h2⟩ := all_good n hl hu
  have hbound := exempt_ok hu tablesOK.down hc he
  have hh : peak n = q := h2.resolve_left (by
    have := Nat.pow_le_pow_left hbound 2
    omega)
  refine ⟨hh.symm ▸ make he h3 (by omega),fun t ht => ?_⟩
  by_contra! h
  have hlt : q < t := hh ▸ h
  have ht' := Nat.pow_le_pow_left hlt.le 2
  obtain ⟨u,v,hv⟩ := recover ht (by omega)
  exact h.not_ge (exempt_ok hu tablesOK.down hc hv)

/-- A strict factor of two works precisely off the list. -/
theorem threshold (n : ℕ) (hl : 22501000 < n) (hu : n ≤ 45002000) :
    (∃ q, Admissible n q ∧ residue n < 2*q^2) ↔ peak n = 0 := by
  constructor
  · rintro ⟨q,hq,hs⟩
    by_contra hp
    have hle := Nat.pow_le_pow_left ((maximum n hp).2 q hq) 2
    have := (peak_info n hp).2.2.1
    omega
  · intro hp
    obtain ⟨y,z,q,he,h3,_,h2⟩ := all_good n hl hu
    refine ⟨q,make he h3 (by omega),h2.resolve_right ?_⟩
    intro h
    rw [← h,hp] at h3
    simp at h3

/-- Cross multiplication expresses the exact uniform factor without rounding. -/
theorem uniform (n : ℕ) (hl : 22501000 < n) (hu : n ≤ 45002000) :
    ∃ q, Admissible n q ∧ residue n * 17159^2 ≤ 763541233 * q^2 := by
  obtain ⟨y,z,q,he,h3,hb,_⟩ := all_good n hl hu
  exact ⟨q,make he h3 (by omega),hb⟩

/-- The extremum is in the original domain, including both restrictions. -/
theorem sharp :
    22501000 < (31814218 : ℕ) ∧ (31814218 : ℕ) ≤ 45002000 ∧
    ¬ (3:ℕ) ∣ 31814218 ∧ ¬ IsSquare (residue 31814218) ∧
    Admissible 31814218 17159 ∧ ∀ q, Admissible 31814218 q → q ≤ 17159 := by
  refine ⟨by decide,by decide,by decide,?_,maximum 31814218 (by decide)⟩
  rintro ⟨q,hq⟩
  have h : Nat.sqrt (residue 31814218) = 27632 := by decide +kernel
  rw [hq,Nat.sqrt_eq] at h
  subst q
  exact (by decide : residue 31814218 ≠ 27632 * 27632) hq

end Tetra

theorem OMA.solution : OMA.R_oeis_a306790_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _ _
  obtain ⟨q,⟨y,z,hw,hd⟩,hb⟩ := Tetra.uniform n hl hu
  unfold Tetra.residue at hb
  exact ⟨y,z,q,hw,by omega,hd⟩
