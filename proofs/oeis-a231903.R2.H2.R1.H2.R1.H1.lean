import OMAReductions.R_oeis_a231903_R2_H2_R1_H2_R1
import Mathlib

/-!
# A uniform lower bound for the signed short-divisor sum

For every even n in (50300,100600] we prove the stronger bound S(n) > 47 n / 50.
We keep just the fifteen positive moduli through 58, subtract *all* the
negative ones through 76 and keep track of which moduli are coprime to n.
We compute both sides as integers in units (log 2 / 512)². The cost of
sieving out primes dividing n from each positive sum is at most log n
before multiplication by the log of its modulus.

Source: https://oeis.org/A231903. The analytic reduction is by @OreKouNeko.
See also @PythonProgrammer77's proof for the preceding interval.
The radix packing, convolution, logarithm search, prime test and comparison
lemmas here are adapted from @ksepehr's proof
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H1.R2.H1.lean
The prime screen now includes 317, since 317² lies inside the interval.
-/

namespace SignedFinite

def base : ℕ := 2^64
def half : ℕ := 2^63
def len : ℕ := 100601
def cap : ℕ := 1 <<< (64*len)
def small : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]
def pp : ℕ := 19361386640700823163471425054312320082662897612571563761906962414215012369856637179096947335243680669607531475629148240284399976570
def logStep (v : ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | k+1 =>
    let u := t+2^k
    logStep v (if (1 <<< u) ≤ v then u else t) k
def bits (p : ℕ) : ℕ := logStep (p^512) 0 14
def raw (p : ℕ) : ℕ :=
  if (if p ≤ 317 then small.contains p else p.gcd pp == 1) then bits p else 0
def tree (f : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => f s
  | k+1 => tree f s k + (tree f (s+2^k) k <<< (64*2^k))
def weightPack : ℕ := tree (fun i => if i < len then raw i else 0) 0 17
def listPack (d : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range d).foldr (fun i r => f i + base*r) 0
def repeatPack (d p : ℕ) : ℕ :=
  (p * (((1 <<< (64*(d*(len / d + 1)))) - 1) / ((1 <<< (64*d))-1))) % cap
def ones : ℕ := repeatPack 1 1
def num : ℕ := (ones * (ones-1)) % cap
def rsum (d : ℕ) : ℕ := (weightPack * repeatPack d 1) % cap
def mask (d : ℕ) : ℕ :=
  repeatPack d (listPack d (fun i => if d.gcd i == 1 then base-1 else 0))
def high (x : ℕ) : ℕ := (x &&& (half*ones)) / half
def plus : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def minus : List ℕ := [15,21,33,35,39,51,55,57,65,69]

def cost (b d : ℕ) := (bits d + b) * (rsum d &&& mask d)
def total (b : ℕ) (l : List ℕ) := l.foldr (fun d t => cost b d + t) 0
def cmp : ℕ := high (half * ones + total 0 plus - (total 10 minus + 524000 * num))
def required : ℕ := (repeatPack 2 1) - ((repeatPack 2 1) % (1 <<< (64*50301)))

end SignedFinite

namespace SignedFinite
open Finset

theorem base_pos : 0 < base := by decide
theorem base_size : base = 18446744073709551616 := by decide
theorem half_size : half = 9223372036854775808 := by decide
theorem len_size : len = 100601 := by decide
theorem cap_pow : cap = base^len := by
  rw [cap, Nat.shiftLeft_eq, one_mul, pow_mul, base]

def enc (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * base^i
def digit (i x : ℕ) := x / base^i % base
def pack (f : ℕ → ℕ) := enc len f

theorem enc_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) : enc n f = enc n g :=
  sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

theorem same {f g : ℕ → ℕ} (h : ∀ i < len, f i = g i) : pack f = pack g :=
  enc_congr h

theorem enc_step (n : ℕ) (f : ℕ → ℕ) :
    enc (n+1) f = f 0 + base * enc n (fun i => f (i+1)) := by
  unfold enc
  rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]; ring

theorem enc_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < base) : enc n f < base^n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    unfold enc at *
    have ha : (∑ i ∈ range n, f i * base^i) < base^n := ih (fun i hi => h i (by omega))
    rw [sum_range_succ, pow_succ']
    have hb := Nat.mul_le_mul_right (base^n) (show f n + 1 ≤ base from h n (by omega))
    rw [add_mul, one_mul] at hb
    omega

theorem digit_enc {i n : ℕ} {f : ℕ → ℕ} (hi : i < n) (h : ∀ j < n, f j < base) :
    digit i (enc n f) = f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit, pow_zero, Nat.div_one, enc_step, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 hi)]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit, pow_succ', ← Nat.div_div_eq_div_mul, enc_step,
        Nat.add_mul_div_left _ _ base_pos, Nat.div_eq_of_lt (h 0 (by omega)), zero_add]
      exact ih (n := n) (f := fun j => f (j+1)) (by omega) fun j hj => h _ (by omega)

theorem enc_of_digit {n x : ℕ} {f : ℕ → ℕ} (hx : x < base^n)
    (h : ∀ i < n, digit i x = f i) : x = enc n f := by
  induction n generalizing x f with
  | zero =>
    rw [pow_zero] at hx
    simp [enc,show x = 0 by omega]
  | succ n ih =>
    rw [enc_step]
    have h0 : x % base = f 0 := by simpa [digit] using h 0 (by omega)
    have hq : x / base = enc n (fun j => f (j+1)) := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul base_pos, ← pow_succ]
        exact hx
      · intro j hj
        simpa only [digit,pow_succ',Nat.div_div_eq_div_mul] using h (j+1) (by omega)
    rw [← h0, ← hq, Nat.mod_add_div]

theorem enc_split (n m : ℕ) (f : ℕ → ℕ) :
    enc (n+m) f = enc n f + enc m (fun i => f (n+i)) * base^n := by
  unfold enc
  rw [sum_range_add, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]; ring

theorem enc_reduce {m n : ℕ} {f : ℕ → ℕ} (hm : n ≤ m) (hf : ∀ i < n, f i < base) :
    enc m f % base^n = enc n f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [enc_split,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (enc_lt hf)]

theorem digit_mod {i n : ℕ} (hi : i < n) (x : ℕ) :
    digit i (x % base^n) = digit i x := by
  have hd : base^(i+1) ∣ base^n := pow_dvd_pow _ hi
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x, ← pow_succ,
    Nat.mod_mod_of_dvd _ hd]

theorem digit_land (i x y : ℕ) : digit i (x &&& y) = digit i x &&& digit i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit,base,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases h : j < 64 <;> simp [h]

theorem pack_land {f g : ℕ → ℕ} (hf : ∀ i < len, f i < base) (hg : ∀ i < len, g i < base) :
    pack f &&& pack g = pack (fun i => f i &&& g i) := by
  unfold pack
  apply enc_of_digit (lt_of_le_of_lt Nat.and_le_left (enc_lt hf))
  intro i hi
  rw [digit_land,digit_enc hi hf,digit_enc hi hg]

theorem pack_add (f g : ℕ → ℕ) :
    pack f + pack g = pack (fun i => f i + g i) := by
  simp only [pack,enc,add_mul,sum_add_distrib]

theorem pack_scale (a : ℕ) (f : ℕ → ℕ) : a * pack f = pack (fun i => a * f i) := by
  simp only [pack,enc,mul_sum,mul_assoc]

theorem pack_sub {f g : ℕ → ℕ} (h : ∀ i < len, g i ≤ f i) :
    pack f - pack g = pack (fun i => f i - g i) := by
  have he : pack (fun i => f i - g i) + pack g = pack f := by
    rw [pack_add]; exact same fun i hi => Nat.sub_add_cancel (h i hi)
  exact Nat.sub_eq_of_eq_add he.symm

theorem pack_zero : pack (fun _ => 0) = 0 := by simp [pack, enc]

theorem shift_base (n x : ℕ) : (x <<< (64*n)) = x * base^n := by
  rw [Nat.shiftLeft_eq,pow_mul,base]

end SignedFinite

namespace SignedFinite
open Finset

/- Radix convolution from the checked coefficient argument in the forward
edge proof for MO 491762. The packed entries here are prime weights. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/257831
namespace AnalyticPacking
open Polynomial Finset

lemma eval_split (b : ℕ) (p : ℕ[X]) :
    p.eval b = p.coeff 0 + b * p.divX.eval b := by
  have h := congrArg (fun q : ℕ[X] => q.eval b) (Polynomial.X_mul_divX_add p)
  simpa only [eval_add, eval_mul, eval_X, eval_C, add_comm] using h.symm

lemma digit (b j : ℕ) (p : ℕ[X]) (hb : 0 < b)
    (h : ∀ k ≤ j, p.coeff k < b) : (p.eval b / b^j) % b = p.coeff j := by
  induction j generalizing p with
  | zero =>
    rw [pow_zero, Nat.div_one, eval_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 (by omega))]
  | succ j ih =>
    have step : p.eval b / b = p.divX.eval b := by
      rw [eval_split, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (h 0 (by omega)), Nat.zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, step, ih p.divX, coeff_divX]
    intro k hk
    rw [coeff_divX]
    exact h _ (by omega)

lemma coeff_convolution (p q : ℕ[X]) (j : ℕ) :
    (p*q).coeff j = ∑ i ∈ range (j+1), p.coeff i * q.coeff (j-i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => p.coeff i * q.coeff k) j

lemma digit_product (b j P Q : ℕ) (p q : ℕ[X]) (hp : ∀ k ≤ j, p.coeff k ≤ P)
    (hq : ∀ k ≤ j, q.coeff k ≤ Q) (hb : (j+1) * (P*Q) < b) :
    (p.eval b * q.eval b / b^j) % b =
      ∑ i ∈ range (j+1), p.coeff i * q.coeff (j-i) := by
  rw [← eval_mul, ← coeff_convolution]
  apply digit b j _ (by omega)
  intro k hk
  rw [coeff_convolution]
  calc
    _ ≤ ∑ _i ∈ range (k+1), P*Q := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      exact Nat.mul_le_mul (hp i (by omega)) (hq (k-i) (by omega))
    _ = (k+1)*(P*Q) := by simp
    _ ≤ (j+1)*(P*Q) := Nat.mul_le_mul_right _ (by omega)
    _ < b := hb

noncomputable def digitsPoly (M : ℕ) (f : ℕ → ℕ) : ℕ[X] := ∑ i ∈ range (M+1), monomial i (f i)

lemma digitsPoly_coeff (M i : ℕ) (f : ℕ → ℕ) (hi : i ≤ M) :
    (digitsPoly M f).coeff i = f i := by
  simp [digitsPoly, finsetSum_coeff, coeff_monomial, show i < M+1 by omega]

lemma digitsPoly_eval (M b : ℕ) (f : ℕ → ℕ) :
    (digitsPoly M f).eval b = ∑ i ∈ range (M+1), f i * b^i := by
  simp [digitsPoly, eval_finsetSum, eval_monomial]

lemma packed_convolution (b j M P Q : ℕ) (f g : ℕ → ℕ)
    (hj : j ≤ M) (hf : ∀ k ≤ j, f k ≤ P) (hg : ∀ k ≤ j, g k ≤ Q)
    (hb : (j+1)*(P*Q) < b) :
    ((∑ i ∈ range (M+1), f i * b^i) * (∑ i ∈ range (M+1), g i * b^i) / b^j) % b =
      ∑ i ∈ range (j+1), f i * g (j-i) := by
  rw [← digitsPoly_eval M b f, ← digitsPoly_eval M b g,
    digit_product b j P Q (digitsPoly M f) (digitsPoly M g)]
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [digitsPoly_coeff, digitsPoly_coeff] <;> omega
  · intro k hk
    rw [digitsPoly_coeff _ _ _ (by omega)]
    exact hf _ hk
  · intro k hk
    rw [digitsPoly_coeff _ _ _ (by omega)]
    exact hg _ hk
  · exact hb

end AnalyticPacking

theorem packed_mul {f g : ℕ → ℕ} {P Q : ℕ}
    (hf : ∀ i < len, f i ≤ P) (hg : ∀ i < len, g i ≤ Q) (hb : len * (P*Q) < base) :
    pack f * pack g % cap = pack (fun j => ∑ i ∈ range (j+1), f i * g (j-i)) := by
  rw [cap_pow]
  apply enc_of_digit (Nat.mod_lt _ (pow_pos base_pos _))
  intro i hi
  rw [digit_mod hi]
  refine AnalyticPacking.packed_convolution base i 100600 P Q f g (Nat.le_of_lt_succ hi) ?_ ?_ ?_
  · exact fun j hj => hf j (lt_of_le_of_lt hj hi)
  · exact fun j hj => hg j (lt_of_le_of_lt hj hi)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right (P*Q) hi) hb

theorem listPack_eq (n : ℕ) (f : ℕ → ℕ) : listPack n f = enc n f := by
  have h (k : ℕ) (g : ℕ → ℕ) (a : ℕ) :
      (List.range k).foldr (fun i r => g i + base*r) a = enc k g + a * base^k := by
    induction k generalizing a with
    | zero => simp [enc]
    | succ k ih =>
      rw [List.range_succ, List.foldr_append]
      simp only [List.foldr_cons,List.foldr_nil]
      rw [ih]
      unfold enc
      rw [sum_range_succ,pow_succ]
      ring
  simpa [listPack] using h n f 0

theorem tree_eq (f : ℕ → ℕ) (s k : ℕ) :
    tree f s k = enc (2^k) (fun i => f (s+i)) := by
  induction k generalizing s with
  | zero => simp [tree, enc]
  | succ k ih =>
    rw [tree,shift_base,ih,ih,pow_succ,mul_two,enc_split]
    simp only [add_assoc]

theorem periodic_series (d n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f (i+d) = f i) :
    enc d f * (∑ k ∈ range n, (base^d)^k) = enc (d*n) f := by
  have hrep (k i : ℕ) : f (d*k+i) = f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, add_right_comm, hf, ih]
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.mul_succ,enc_split,pow_mul]
    congr 2
    exact (enc_congr (fun i _ => hrep n i)).symm

theorem repeat_ok {d : ℕ} (hd : 0 < d) {f : ℕ → ℕ} (hf : ∀ i, f (i+d) = f i)
    (hb : ∀ i < len, f i < base) :
    repeatPack d (enc d f) = pack f := by
  have hd2 : 2 ≤ base^d := by
    calc
      2 ≤ base^1 := by decide
      _ ≤ base^d := Nat.pow_le_pow_right base_pos hd
  unfold repeatPack
  rw [shift_base,shift_base,one_mul,one_mul,pow_mul,← Nat.geomSum_eq hd2,
    periodic_series d _ f hf,cap_pow,enc_reduce (Nat.lt_mul_div_succ len hd).le hb]
  rfl

theorem series (d : ℕ) (hd : 0 < d) :
    repeatPack d 1 = pack (fun i => if d ∣ i then 1 else 0) := by
  let f : ℕ → ℕ := fun i => if d ∣ i then 1 else 0
  have h : enc d f = 1 := by
    unfold enc
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hd)]
    · simp [f]
    · intro b hb hne
      have hn : ¬ d ∣ b := by
        intro h
        exact (mem_range.mp hb).not_ge (Nat.le_of_dvd (by omega) h)
      simp [f,hn]
  conv_lhs => rw [← h]
  refine repeat_ok hd (f:=f) ?_ ?_
  · intro i; simp [f]
  · intro i hi; dsimp [f]; split <;> decide

theorem ones_eq : ones = pack (fun _ => 1) := by
  rw [ones,series 1 (by decide)]
  simp

theorem mask_eq {d : ℕ} (hd : 0 < d) :
    mask d = pack (fun i => if d.Coprime i then base-1 else 0) := by
  rw [mask,listPack_eq]
  simp only [beq_iff_eq]
  refine repeat_ok hd (f:=fun i => if Nat.gcd d i = 1 then base-1 else 0) ?_ ?_
  · intro i
    have he : d.gcd (i+d) = d.gcd i := by
      rw [Nat.gcd_rec d (i+d),Nat.add_mod_right,← Nat.gcd_rec]
    by_cases hh : d.gcd i = 1
    · rw [if_pos (he.trans hh),if_pos hh]
    · rw [if_neg (fun hh' => hh (he.symm.trans hh')),if_neg hh]
  · intro i _; split <;> exact (by have := base_pos; omega)

theorem num_eq : num = pack (fun i => i) := by
  let f : ℕ → ℕ := fun i => if i = 0 then 1 else 0
  have he : pack f = 1 := by simp [pack,enc,f,len_size]
  have hsub : ones-1 = pack (fun i => if i = 0 then 0 else 1) := by
    conv_lhs => rw [← he, ones_eq]
    rw [pack_sub (f := fun _ => 1) (g := f) (by intro i _; dsimp [f]; split <;> decide)]
    refine same (f:=fun i => 1 - f i) (g:=fun i => if i = 0 then 0 else 1) ?_
    intro i _
    by_cases h : i=0 <;> simp [h,f]
  rw [num,hsub,ones_eq,packed_mul (f:=fun _ => 1) (g:=fun i => if i=0 then 0 else 1) (P:=1) (Q:=1) (by intro i _; exact le_rfl)
      (by intro i _; split <;> decide) (by decide)]
  apply same
  intro j hj
  rw [sum_range_succ]
  have h : ∀ i ∈ range j, (1:ℕ) * (if j-i=0 then 0 else 1) = 1 := by
    intro i hi
    have := mem_range.mp hi
    simp [show j-i≠0 by omega]
  simp only [sum_congr rfl h]
  simp

end SignedFinite

namespace SignedFinite
open Finset

lemma logStep_ok {v : ℕ} (hv : v ≠ 0) {t k : ℕ} (ht : t ≤ v.log2) (hk : v.log2 < t + 2^k) :
    logStep v t k = v.log2 := by
  induction k generalizing t with
  | zero =>
    rw [logStep]
    rw [pow_zero] at hk
    omega
  | succ k ih =>
    rw [pow_succ] at hk
    rw [logStep]
    rw [Nat.shiftLeft_eq,one_mul]
    split
    next h =>
      have hle : t + 2^k ≤ v.log2 := le_of_not_gt fun hlt => (Nat.log2_lt hv |>.mp hlt).not_ge h
      exact ih hle (by omega)
    next h => exact ih ht ((Nat.log2_lt hv).mpr (by omega))

lemma bit_bound (p k : ℕ) (hp : 0 < p) (hp' : p ≤ 100600) (hk : 0 < k) (hk' : k ≤ 512) :
    (p^k).log2 < 2^14 := by
  rw [Nat.log2_lt (pow_ne_zero _ (Nat.ne_of_gt hp) : p^k ≠ 0)]
  calc
    p^k < (2^17)^k := Nat.pow_lt_pow_left (by omega) (by omega)
    _ ≤ 2^(2^14) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

lemma bits_lt (p : ℕ) (hp : 0 < p) (hp' : p ≤ 100600) : (p^512).log2 < 16384 :=
  bit_bound p 512 hp hp' (by decide) le_rfl

lemma bits_ok (p : ℕ) (hp : 0 < p) (hp' : p ≤ 100600) : bits p = (p^512).log2 :=
  logStep_ok (pow_ne_zero _ (Nat.ne_of_gt hp)) (Nat.zero_le _)
    (by rw [zero_add]; exact bits_lt p hp hp')

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a077510.R2.lean#L25-L43 (via LTS Wiki)
lemma prime_of_coprime_primorial (B P n : ℕ) (hB : 1 ≤ B)
    (hP : ∀ d : Fin (B + 1), 2 ≤ d.1 → 1 < Nat.gcd d.1 P)
    (h1 : B < n) (h2 : n < (B + 1) * (B + 1)) (hgcd : Nat.gcd n P = 1) : n.Prime := by
  by_contra hnotprime
  have hn1 : n ≠ 1 := by omega
  have hn0 : 0 < n := by omega
  have hmin_prime : n.minFac.Prime := Nat.minFac_prime hn1
  have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hn0 hnotprime
  have hmin_le : n.minFac ≤ B := by nlinarith
  have hg1 : 1 < Nat.gcd n.minFac P := hP ⟨n.minFac, by omega⟩ hmin_prime.two_le
  have hgdvd : Nat.gcd n.minFac P ∣ n.minFac := Nat.gcd_dvd_left _ _
  have hgeq : Nat.gcd n.minFac P = n.minFac :=
    (hmin_prime.eq_one_or_self_of_dvd _ hgdvd).resolve_left (by omega)
  have hdvdP : n.minFac ∣ P := by
    rw [← hgeq]
    exact Nat.gcd_dvd_right _ _
  have hdvdg : n.minFac ∣ Nat.gcd n P := Nat.dvd_gcd (Nat.minFac_dvd n) hdvdP
  rw [hgcd] at hdvdg
  exact hmin_prime.ne_one (Nat.dvd_one.mp hdvdg)


lemma prime_gcd {p : ℕ} (hp : 317 < p) (hprime : Nat.Prime p) : p.gcd pp = 1 := by
  have h : ∀ l : List ℕ, (∀ i ∈ l, 0 < i ∧ i ≤ 317) → p.Coprime l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hs
      rw [List.prod_cons,Nat.coprime_mul_iff_right]
      obtain ⟨ha,ha'⟩ := hs a (by simp)
      refine ⟨hprime.coprime_iff_not_dvd.mpr (fun hd => ?_), ih (fun i hi => hs i (by simp [hi]))⟩
      have := Nat.le_of_dvd ha hd
      omega
  rw [show pp = small.prod by decide +kernel]
  apply h
  exact of_decide_eq_true (by decide +kernel)

set_option maxRecDepth 10000 in
lemma test_ok (p : ℕ) (hp : p < len) :
    (if p ≤ 317 then small.contains p else p.gcd pp == 1) = true ↔ Nat.Prime p := by
  rw [len_size] at hp
  split
  next h =>
    have hs : ∀ i : Fin 318, small.contains i.val = true ↔ Nat.Prime i.val := by decide +kernel
    exact hs ⟨p,by omega⟩
  next h =>
    rw [beq_iff_eq]
    constructor
    · exact prime_of_coprime_primorial 317 pp p (by decide) (by decide +kernel) (by omega) (by omega)
    · exact prime_gcd (by omega)

def weight (p : ℕ) := if p.Prime then (p^512).log2 else 0

lemma raw_ok (p : ℕ) (hp : p < len) : raw p = weight p := by
  unfold raw weight
  by_cases h : Nat.Prime p
  · rw [if_pos ((test_ok p hp).mpr h),if_pos h]
    exact bits_ok p h.pos (Nat.le_of_lt_succ hp)
  · rw [if_neg (mt (test_ok p hp).mp h),if_neg h]

lemma weight_le (p : ℕ) (hp : p < len) : weight p ≤ 16384 := by
  unfold weight
  split
  next h => exact (bits_lt p h.pos (Nat.le_of_lt_succ hp)).le
  next => omega

lemma weightPack_ok : weightPack = pack weight := by
  rw [weightPack,tree_eq]
  unfold pack enc
  simp only [zero_add]
  let f (i : ℕ) := if i < len then raw i else 0
  have hn : len ≤ 2^17 := by decide
  calc
    _ = ∑ i ∈ range len, f i * base^i := by
      symm
      refine sum_subset (range_mono hn) ?_
      intro i _ hi
      simp [f,show ¬i < len from mt mem_range.mpr hi]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      simp only [f,if_pos h,raw_ok i h]

def residue (d n : ℕ) := ∑ i ∈ range (n+1), weight i * (if d ∣ n-i then 1 else 0)

lemma residue_le (d n : ℕ) (hn : n < len) : residue d n ≤ 2000000000 := by
  unfold residue
  calc
    _ ≤ ∑ _i ∈ range (n+1), 16384 := by
      apply sum_le_sum
      intro i hi
      have h := weight_le i (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hn)
      split <;> simp [h]
    _ = (n+1)*16384 := by simp
    _ ≤ 2000000000 := by rw [len_size] at hn; omega

lemma prime_range (n : ℕ) :
    (range (n+1)).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
  ext i
  simp only [mem_filter,mem_range,mem_Icc]
  constructor
  · rintro ⟨hi,hp⟩
    exact ⟨⟨hp.pos,by omega⟩,hp⟩
  · rintro ⟨⟨_,hi⟩,hp⟩
    exact ⟨by omega,hp⟩

lemma residue_formula (d n : ℕ) :
    residue d n = ∑ p ∈ ((Icc 1 n).filter Nat.Prime).filter (fun p => d ∣ n-p), (p^512).log2 := by
  rw [← prime_range, sum_filter, sum_filter]
  unfold residue weight
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

end SignedFinite

namespace SignedFinite
open Finset

lemma rsum_eq {d : ℕ} (hd : 0 < d) : rsum d = pack (residue d) := by
  rw [rsum,weightPack_ok,series d hd]
  exact packed_mul (f:=weight) (g:=fun i => if d ∣ i then 1 else 0)
    (P:=16384) (Q:=1) weight_le (by intro i _; split <;> decide) (by decide)

lemma and_half (x : ℕ) (hx : x < base) :
    x &&& half = half * (if half ≤ x then 1 else 0) := by
  have hb : base = 2*half := by decide
  rw [half, Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
  change (decide (x / half % 2 = 1)).toNat * half = half * (if half ≤ x then 1 else 0)
  by_cases hh : half ≤ x
  · have he : x / half = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [he, if_pos hh]
    simp
  · rw [Nat.div_eq_of_lt (by omega : x < half),if_neg hh]
    simp

lemma high_eq {f : ℕ → ℕ} (hf : ∀ i < len, f i < base) :
    high (pack f) = pack (fun i => if half ≤ f i then 1 else 0) := by
  have hh : ∀ i < len, half * (fun _ : ℕ => 1) i < base := by intro _ _; exact (by decide : half * 1 < base)
  rw [high,ones_eq,pack_scale,pack_land hf hh]
  let g := fun i => if half ≤ f i then 1 else 0
  have he : pack (fun i => f i &&& half*1) = half * pack g := by
    rw [pack_scale]
    apply same
    intro i hi
    rw [mul_one]
    exact and_half _ (hf i hi)
  rw [he,Nat.mul_div_cancel_left _ (by decide : 0 < half)]

lemma bias {f g : ℕ → ℕ} (hg : ∀ i < len, g i < half) :
    half * ones + pack f - pack g = pack (fun i => half + f i - g i) := by
  rw [ones_eq,pack_scale,pack_add]
  simp only [mul_one]
  exact pack_sub (by intro i hi; have := hg i hi; omega)

lemma biased_lt {f g : ℕ → ℕ} (hf : ∀ i < len, f i < half) :
    ∀ i < len, half + f i - g i < base := by
  intro i hi
  have := hf i hi
  have hb : base = 2*half := by decide
  omega

lemma apply_mask {f : ℕ → ℕ} {d : ℕ} (hd : 0 < d) (hf : ∀ i < len, f i < base) :
    pack f &&& mask d = pack (fun i => if d.Coprime i then f i else 0) := by
  rw [mask_eq hd,pack_land hf (by intro i _; split <;> decide)]
  apply same
  intro i hi
  by_cases h : d.Coprime i
  · rw [if_pos h,if_pos h,base,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (hf i hi)
  · rw [if_neg h,if_neg h,Nat.and_zero]


def single (b d n : ℕ) := ((d^512).log2 + b) * (if d.Coprime n then residue d n else 0)
def score (b : ℕ) (l : List ℕ) (n : ℕ) := (l.map (fun d => single b d n)).sum

lemma cost_ok (b d : ℕ) (hd : 0 < d ∧ d ≤ 76) : cost b d = pack (single b d) := by
  have h : ∀ i < len, residue d i < base := fun i hi =>
    lt_of_le_of_lt (residue_le d i hi) (by decide)
  rw [cost, bits_ok d hd.1 (by omega), rsum_eq hd.1, apply_mask hd.1 h, pack_scale]
  rfl

lemma total_ok (b : ℕ) (l : List ℕ) (hl : ∀ d ∈ l, 0 < d ∧ d ≤ 76) :
    total b l = pack (score b l) := by
  unfold total
  induction l with
  | nil => exact pack_zero.symm
  | cons d l ih =>
    rw [List.foldr_cons, cost_ok b d (hl d (by simp)),
      ih (fun j hj => hl j (by simp [hj])), pack_add]
    apply same
    intro i _
    simp only [score, List.map_cons, List.sum_cons]

lemma score_le (b : ℕ) (hb : b ≤ 10) (l : List ℕ) (hl : ∀ d ∈ l, 0 < d ∧ d ≤ 76)
    (n : ℕ) (hn : n < len) : score b l n ≤ l.length * 33000000000000 := by
  induction l with
  | nil => simp [score]
  | cons d l ih =>
    have hd := hl d (by simp)
    have h₁ : single b d n ≤ 33000000000000 := by
      have hw := bits_lt d hd.1 (by omega)
      have hr := residue_le d n hn
      unfold single
      refine le_trans (Nat.mul_le_mul (show (d^512).log2 + b ≤ 16500 by omega)
        (show (if d.Coprime n then residue d n else 0) ≤ 2000000000 by split <;> omega)) ?_
      decide
    have h₂ := ih (fun j hj => hl j (by simp [hj]))
    change single b d n + score b l n ≤ _
    rw [List.length_cons, add_mul, one_mul, add_comm]
    exact Nat.add_le_add h₂ h₁

lemma plus_small : ∀ d ∈ plus, 0 < d ∧ d ≤ 76 := by decide +kernel
lemma minus_small : ∀ d ∈ minus, 0 < d ∧ d ≤ 76 := by decide +kernel

lemma cmp_ok : cmp = pack
    (fun i => if score 10 minus i + 524000*i ≤ score 0 plus i then 1 else 0) := by
  have hf : ∀ i < len, score 0 plus i < half := by
    intro i hi
    exact lt_of_le_of_lt (score_le 0 (by decide) plus plus_small i hi) (by decide)
  have hg : ∀ i < len, score 10 minus i + 524000*i < half := by
    intro i hi
    have h := score_le 10 (by decide) minus minus_small i hi
    rw [show minus.length = 10 by decide] at h
    rw [len_size] at hi
    rw [half_size]
    omega
  rw [cmp, total_ok 0 plus plus_small, total_ok 10 minus minus_small, num_eq, pack_scale 524000,
    pack_add, bias hg, high_eq (biased_lt (f := score 0 plus)
      (g := fun i => score 10 minus i + 524000*i) hf)]
  apply same
  intro i hi
  have : 0 < half := by decide
  split_ifs <;> omega

lemma upper_digit {n t : ℕ} (ht : t ≤ n) (x : ℕ) :
    digit n (x - x % base^t) = digit n x := by
  have hs : x - x % base^t = base^t * (x / base^t) := by
    have := Nat.mod_add_div x (base^t)
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [hs,digit,digit,pow_add,← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ (pow_pos base_pos _),Nat.div_div_eq_div_mul]

lemma required_ok {n : ℕ} (hlo : 50300 < n) (hhi : n ≤ 100600) (he : Even n) :
    digit n required = 1 := by
  rw [required,shift_base,one_mul,upper_digit hlo,series 2 (by decide)]
  have hn : n < len := Nat.lt_succ_of_le hhi
  have hf : ∀ i < len, (if 2 ∣ i then 1 else 0) < base := by intro i _; split <;> decide
  unfold pack
  rw [digit_enc hn hf, if_pos he.two_dvd]

lemma verified (test : cmp &&& required = required) {n : ℕ}
    (hlo : 50300 < n) (hhi : n ≤ 100600) (he : Even n) :
    score 10 minus n + 524000*n ≤ score 0 plus n := by
  have h := congrArg (digit n) test
  have hn : n < len := Nat.lt_succ_of_le hhi
  have hf : ∀ i < len, (if score 10 minus i + 524000*i ≤ score 0 plus i then 1 else 0) < base := by
    intro i _; split <;> decide
  rw [digit_land,required_ok hlo hhi he,cmp_ok] at h
  unfold pack at h
  rw [digit_enc hn hf] at h
  by_contra hc
  rw [if_neg hc,Nat.zero_and] at h
  exact Nat.zero_ne_one h


noncomputable def θ (n d : ℕ) := ∑ x ∈ (Icc 1 (n-2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n-x)), Real.log (x : ℝ)
noncomputable def unitLog := (Real.log 2 / 512)^2

/- Rounding in each residue class and the total weight of excluded primes. -/
private lemma lb_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_ratios {x : ℕ} (h : 0 < x) :
    (Real.log 2 / 512) * ((x^512).log2 : ℝ) ≤ Real.log x ∧
    Real.log x ≤ (Real.log 2 / 512) * (((x^512).log2 : ℝ) + 1) := by
  have hp : 0 < x^512 := pow_pos h _
  rw [Nat.log2_eq_log_two]
  have hl : (2 : ℝ) ^ Nat.log 2 (x^512) ≤ (x:ℝ)^512 := by
    exact_mod_cast Nat.pow_log_le_self 2 hp.ne'
  have hu : (x:ℝ)^512 ≤ (2 : ℝ) ^ (Nat.log 2 (x^512) + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (b := 2) (by decide) (x^512)).le
  have a := Real.log_le_log (by positivity) hl
  have b := Real.log_le_log (by positivity) hu
  rw [Real.log_pow, Real.log_pow] at a b
  push_cast at a b
  constructor <;> linarith only [a,b]

private lemma lower_length {x : ℕ} (hx : 2 ≤ x) (k : ℕ) :
    k ≤ (x^k).log2 := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by positivity)).mpr
    (Nat.pow_le_pow_left hx k)

private lemma log_512 {x : ℕ} (hx : 2 ≤ x) :
    Real.log x ≤ (Real.log 2 / 512) * (513/512) * ((x^512).log2 : ℝ) := by
  have b := lower_length hx 512
  have bw : (512:ℝ) ≤ ((x^512).log2 : ℝ) := by exact_mod_cast b
  refine (log_ratios (by omega : 0 < x)).2.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [bw]) (by have := lb_pos; positivity)

private lemma upper_length {d : ℕ} (hd : d ≤ 76) (k : ℕ) :
    (d^k).log2 ≤ 8 * k := by
  have hm : d^k ≤ (2:ℕ)^(8*k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega) k
  have hl := Nat.log_mono_right (b := 2) hm
  rw [Nat.log_pow (by decide : 1 < 2)] at hl
  rw [Nat.log2_eq_log_two]
  exact hl

private lemma logadd_bound {d : ℕ} (hd : d ≤ 76) :
    ((d^512).log2 : ℝ) ≤ 4096 := by
  have h : (d^512).log2 ≤ 4096 := upper_length hd 512
  exact_mod_cast h

private lemma log_bad_bound {n : ℕ} (hn : 50300 < n) (hu : n ≤ 100600) :
    ∑ p ∈ n.primeFactors, Real.log p ≤ 17 * Real.log 2 := by
  have hm : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have hp : ∀ p ∈ n.primeFactors, (0 : ℝ) < p :=
    fun p h => by exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  have hle : (∏ p ∈ n.primeFactors, (p:ℝ)) ≤ (2:ℝ)^17 := by
    rw [← Nat.cast_prod]
    exact_mod_cast (show (∏ p ∈ n.primeFactors, p) ≤ (2:ℕ)^17 by omega)
  have hr := Real.log_le_log (prod_pos hp) hle
  rw [Real.log_pow] at hr
  norm_num at hr
  exact hr


private def allCol (n d : ℕ) := ((Icc 1 n).filter Nat.Prime).filter (fun p => d ∣ n-p)
private def goodCol (n d : ℕ) :=
  (Icc 1 (n-2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n-x))

private lemma log_nat_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ Real.log p :=
  Real.log_nonneg (by exact_mod_cast hp.pos)

private lemma column_upper (n d : ℕ) :
    θ n d ≤ ∑ p ∈ allCol n d, Real.log p := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨h, hp', _, hd⟩ := mem_filter.mp hp
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,by omega⟩,hp'⟩,hd⟩
  · intro p hp _
    exact log_nat_nonneg (mem_filter.mp (mem_filter.mp hp).1).2

private lemma column_lower (n d : ℕ) (hn : 50300 < n) (hu : n ≤ 100600)
    (he : Even n) (hd : 2 ≤ d) :
    ∑ p ∈ allCol n d, Real.log p ≤ θ n d + 17 * Real.log 2 := by
  have sub : allCol n d ⊆ goodCol n d ∪ n.primeFactors := by
    intro p hp
    obtain ⟨hp', hr⟩ := mem_filter.mp hp
    obtain ⟨hpi, hpr⟩ := mem_filter.mp hp'
    obtain ⟨hp1, hpn⟩ := mem_Icc.mp hpi
    have hne : p ≠ n := by
      intro h
      subst p
      have := hpr.even_iff.mp he
      omega
    have hdp := Nat.le_of_dvd (show 0 < n-p by omega) hr
    rw [mem_union]
    by_cases h : p ∣ n
    · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hpr,h,by omega⟩)
    · exact Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1, by omega⟩,
        hpr,hpr.coprime_iff_not_dvd.mpr h,hr⟩)
  have nonneg (p : ℕ) (hp : p ∈ goodCol n d ∪ n.primeFactors) : 0 ≤ Real.log p := by
    rcases mem_union.mp hp with h|h
    · exact log_nat_nonneg (mem_filter.mp h).2.1
    · exact log_nat_nonneg (Nat.mem_primeFactors.mp h).1
  calc
    _ ≤ ∑ p ∈ goodCol n d ∪ n.primeFactors, Real.log p :=
      sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => nonneg p hp)
    _ ≤ (∑ p ∈ goodCol n d, Real.log p) + ∑ p ∈ n.primeFactors, Real.log p := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg (fun p hp =>
        nonneg p (mem_union.mpr (.inl (mem_inter.mp hp).1))))
    _ ≤ _ := add_le_add le_rfl (log_bad_bound hn hu)

private lemma column_scaled (n d : ℕ) :
    (Real.log 2 / 512) * (residue d n : ℝ) ≤ (∑ p ∈ allCol n d, Real.log p) ∧
    (∑ p ∈ allCol n d, Real.log p) ≤ (Real.log 2 / 512) * (513/512) * (residue d n : ℝ) := by
  rw [residue_formula, Nat.cast_sum, mul_sum, mul_sum]
  constructor
  · exact sum_le_sum (fun p hp => (log_ratios (mem_filter.mp (mem_filter.mp hp).1).2.pos).1)
  · exact sum_le_sum (fun p hp => log_512 (mem_filter.mp (mem_filter.mp hp).1).2.two_le)


private lemma estimates (n d : ℕ) (hn : 50300 < n) (hu : n ≤ 100600) (he : Even n)
    (hd : 2 ≤ d) (hd' : d ≤ 76) :
    unitLog * (((d^512).log2 : ℝ) * (residue d n : ℝ) - 4096 * 17 * 512) ≤ Real.log d * θ n d ∧
    Real.log d * θ n d ≤ unitLog * ((((d^512).log2 : ℝ) + 10) * (residue d n : ℝ)) := by
  have ht : 0 ≤ θ n d := sum_nonneg (fun p hp => log_nat_nonneg (mem_filter.mp hp).2.1)
  have h2 := lb_pos
  have hw := logadd_bound hd'
  have ⟨h1, h3⟩ := log_ratios (by omega : 0 < d)
  have ⟨hr, hs⟩ := column_scaled n d
  have hm := hr.trans (column_lower n d hn hu he hd)
  constructor
  · have hcost := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ (Real.log 2 / 512) * (17 * Real.log 2) by positivity)
    have hmain := mul_le_mul_of_nonneg_right h1 ht
    have hbound := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ (Real.log 2 / 512) * ((d^512).log2 : ℝ) by positivity)
    unfold unitLog
    linarith only [hcost, hmain, hbound]
  · have hbound := mul_le_mul h3 ((column_upper n d).trans hs) ht (by positivity)
    have hw' : (((d^512).log2 : ℝ) + 1) * (513 / 512) ≤ ((d^512).log2 : ℝ) + 10 := by
      linarith only [hw]
    refine hbound.trans ?_
    unfold unitLog
    have ha := mul_le_mul_of_nonneg_right hw'
      (show 0 ≤ (Real.log 2 / 512)^2 * (residue d n : ℝ) by positivity)
    linarith only [ha]

lemma pos_est (n d : ℕ) (hn : 50300 < n) (hu : n ≤ 100600) (he : Even n)
    (hd : 2 ≤ d) (hd' : d ≤ 76) :
    unitLog * (((d^512).log2 : ℝ) * (residue d n : ℝ) - 4096 * 17 * 512) ≤ Real.log d * θ n d :=
  (estimates n d hn hu he hd hd').1

lemma neg_est (n d : ℕ) (hn : 50300 < n) (hu : n ≤ 100600) (he : Even n)
    (hd : 2 ≤ d) (hd' : d ≤ 76) :
    Real.log d * θ n d ≤ unitLog * ((((d^512).log2 : ℝ) + 10) * (residue d n : ℝ)) :=
  (estimates n d hn hu he hd hd').2

/- Transfer the two integer scores to the signed Möbius sum. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
lemma combine (n D : ℕ) (hn : 50300 < n) (hu : n ≤ 100600) (he : Even n)
    (hd : 58 ≤ D) (hd' : D ≤ 76) :
    unitLog * ((score 0 plus n : ℝ) - (score 10 minus n : ℝ) - 15 * 4096 * 17 * 512) ≤
      -(∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d n),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) * θ n d) := by
  -- A single interval contains the entire variable cutoff. Only the positive
  -- terms up to 53 are needed. Negative terms above the cutoff are harmless.
  have table : ∀ d ∈ Icc 1 76,
      (d ∈ plus ∧ d ∉ minus ∧ 2 ≤ d ∧ d ≤ 58 ∧ ArithmeticFunction.moebius d = -1) ∨
      (d ∉ plus ∧ d ∈ minus ∧ 2 ≤ d ∧ ArithmeticFunction.moebius d = 1) ∨
      (d ∉ plus ∧ d ∉ minus ∧
        (d = 1 ∨ 2 ∣ d ∨ ArithmeticFunction.moebius d = 0 ∨ ArithmeticFunction.moebius d = -1)) := by
    decide +kernel
  have pos_sum :
      (score 0 plus n : ℝ) - 15 * 4096 * 17 * 512 =
      ∑ d ∈ Icc 1 76, if d ∈ plus then (single 0 d n : ℝ) - 4096 * 17 * 512 else 0 := by
    rw [← sum_filter, show (Icc 1 76).filter (fun d => d ∈ plus) = plus.toFinset by decide +kernel,
      sum_sub_distrib, sum_const, nsmul_eq_mul, show plus.toFinset.card = 15 by decide +kernel]
    unfold score
    rw [← List.sum_toFinset (fun d => single 0 d n) (show plus.Nodup by decide +kernel),
      Nat.cast_sum]
    norm_num
  have neg_sum :
      (score 10 minus n : ℝ) =
      ∑ d ∈ Icc 1 76, if d ∈ minus then (single 10 d n : ℝ) else 0 := by
    rw [← sum_filter, show (Icc 1 76).filter (fun d => d ∈ minus) = minus.toFinset by decide +kernel]
    unfold score
    rw [← List.sum_toFinset (fun d => single 10 d n) (show minus.Nodup by decide +kernel),
      Nat.cast_sum]
  have window : (Icc 1 D).filter (fun d => d.Coprime n) =
      (Icc 1 76).filter (fun d => d ≤ D ∧ d.Coprime n) := by
    ext d
    simp only [mem_filter, mem_Icc]
    omega
  have hunit : 0 ≤ unitLog := sq_nonneg _
  rw [sub_right_comm, pos_sum, neg_sum, ← sum_sub_distrib, mul_sum, window, ← sum_neg_distrib,
    sum_filter]
  apply sum_le_sum
  intro d hdmem
  have hbounds := mem_Icc.mp hdmem
  rcases table d hdmem with ⟨hp,hm,lo,hi,hμ⟩ | ⟨hp,hm,lo,hμ⟩ | ⟨hp,hm,rest⟩
  · by_cases hc : d.Coprime n
    · simp only [if_pos hp, if_neg hm, if_pos (And.intro (le_trans hi hd) hc), single, if_pos hc, hμ]
      simpa using pos_est n d hn hu he lo hbounds.2
    · simp [hp, hm, hc, single]
      positivity
  · by_cases use : d ≤ D ∧ d.Coprime n
    · simp only [if_neg hp, if_pos hm, if_pos use, single, if_pos use.2, hμ]
      simpa [mul_neg] using neg_est n d hn hu he lo hbounds.2
    · simp only [if_neg hp, if_pos hm, if_neg use, zero_sub, mul_neg, neg_nonpos]
      positivity
  · simp only [if_neg hp, if_neg hm, sub_zero, mul_zero]
    by_cases use : d ≤ D ∧ d.Coprime n
    · rw [if_pos use]
      rcases rest with rfl | even | hz | hz
      · simp
      · have two := Nat.dvd_gcd even (even_iff_two_dvd.mp he)
        rw [use.2.gcd_eq_one] at two
        omega
      · simp [hz]
      · have hl : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hbounds.1)
        have ht : 0 ≤ θ n d := by
          apply sum_nonneg
          intro x hx
          apply Real.log_nonneg
          exact_mod_cast (mem_Icc.mp (mem_filter.mp hx).1).1
        simpa [hz] using mul_nonneg hl ht
    · rw [if_neg use]

lemma cutoff (n : ℕ) (hn : 50300 < n) (hu : n ≤ 100600) :
    58 ≤ Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ∧
      Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 76 := by
  have fixed (a b k : ℕ) (ha : a ≤ n) (hb : n ≤ b)
      (h₁ : Nat.sqrt (Nat.sqrt a) = k) (h₂ : Nat.sqrt (Nat.sqrt b) = k) :
      n.sqrt.sqrt = k := by
    have l := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt ha)
    have r := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hb)
    rw [h₁] at l
    rw [h₂] at r
    exact le_antisymm r l
  have upper (m : ℕ) : m.sqrt ≤ 76 ↔ m < 77 * 77 := by
    rw [← Nat.lt_succ_iff, Nat.sqrt_lt]
  rw [Nat.le_sqrt, upper]
  by_cases h₁ : n < 50625
  · rw [fixed 50301 50624 14 (by omega) (by omega) (by norm_num) (by norm_num)]
    omega
  by_cases h₂ : n < 65536
  · rw [fixed 50625 65535 15 (by omega) (by omega) (by norm_num) (by norm_num)]
    omega
  by_cases h₃ : n < 83521
  · rw [fixed 65536 83520 16 (by omega) (by omega) (by norm_num) (by norm_num)]
    omega
  rw [fixed 83521 100600 17 (by omega) hu (by norm_num) (by norm_num)]
  omega

lemma margin (n : ℕ) (hn : 50300 < n)
    (h : score 10 minus n + 524000*n ≤ score 0 plus n) :
    (47 : ℝ) / 50 * n <
    unitLog * ((score 0 plus n : ℝ) - (score 10 minus n : ℝ) - 15 * 4096 * 17 * 512) := by
  have hn' : (50300 : ℝ) < n := by exact_mod_cast hn
  have h' : (score 10 minus n : ℝ) + 524000*n ≤ (score 0 plus n : ℝ) := by
    exact_mod_cast h
  have hlo : (693 / 1000 / 512 : ℝ)^2 ≤ unitLog :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [Real.log_two_gt_d9]) 2
  calc
    _ < (693 / 1000 / 512 : ℝ)^2 * (524000*n - 15 * 4096 * 17 * 512) := by
      linarith only [hn']
    _ ≤ _ := mul_le_mul hlo (by linarith only [h']) (by linarith only [hn']) (sq_nonneg _)

theorem strong (test : cmp &&& required = required) (n : ℕ) (hn : 50300 < n)
    (hu : n ≤ 100600) (he : Even n) :
    (47 : ℝ) / 50 * n <
      -(∑ d ∈ (Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) * θ n d) := by
  obtain ⟨hl,hr⟩ := cutoff n hn hu
  exact lt_of_lt_of_le (margin n hn (verified test hn hu he)) (combine n _ hn hu he hl hr)

theorem finish (test : cmp &&& required = required) : OMA.R_oeis_a231903_R2_H2_R1_H2_R1.H1 := by
  intro n hn hu he
  refine lt_trans ?_ (strong test n hn hu he)
  have hn' : (50300 : ℝ) < n := by exact_mod_cast hn
  linarith only [hn']

end SignedFinite

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem OMA.solution : OMA.R_oeis_a231903_R2_H2_R1_H2_R1.H1 :=
  SignedFinite.finish (by decide +kernel)
