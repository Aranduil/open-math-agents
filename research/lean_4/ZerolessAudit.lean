import Mathlib

/-!
# Zeroless powers of four have uniform density zero

For every positive ε, all sufficiently long intervals of exponents contain at most
an ε fraction of k for which the decimal expansion of 4^k has no zero. The finiteness
conjecture for those exponents is recorded in OEIS A238940.

The proof counts residues modulo 100^d. A potential survivor must be divisible by 4^d
and have a nonzero tens digit in each of its d pairs of decimal digits. A new pair
is constrained to one class modulo four, giving at most 23 choices. Distinct exponents
in any window of length 5^(2d−1) have distinct residues, by lifting the exponent at 5.

Source: https://oeis.org/A238940
-/

namespace ZerolessPowersOfFour

/-- Every base-100 block in the indicated suffix has a nonzero decimal tens digit. -/
def highDigits : ℕ → ℕ → Prop
  | 0, _ => True
  | d + 1, n => highDigits d (n % 100 ^ d) ∧ 10 ≤ n / 100 ^ d

noncomputable def residues (d : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (100 ^ d)).filter fun n => 4 ^ d ∣ n ∧ highDigits d n

lemma mem_residues (d n : ℕ) :
    n ∈ residues d ↔ n < 100 ^ d ∧ 4 ^ d ∣ n ∧ highDigits d n := by
  classical
  simp [residues]

lemma splitRadix (d : ℕ) : 100 ^ d = 4 ^ d * 25 ^ d := by
  simpa using (mul_pow (4 : ℕ) 25 d)

lemma extendBounds {d x : ℕ} (h : x ∈ residues (d + 1)) :
    x % 100 ^ d ∈ residues d ∧
    10 ≤ x / 100 ^ d ∧ x / 100 ^ d < 100 ∧
    (x % 100 ^ d / 4 ^ d + x / 100 ^ d) % 4 = 0 := by
  obtain ⟨hbound, hdiv, hbefore, hten⟩ := (mem_residues _ _).1 h
  have hp : 0 < 4 ^ d := by positivity
  have hq : 0 < 100 ^ d := by positivity
  have hdvd : 4 ^ d ∣ 100 ^ d := ⟨25 ^ d, splitRadix d⟩
  have hdivx : 4 ^ d ∣ x :=
    dvd_trans (by rw [pow_succ]; exact dvd_mul_right _ _) hdiv
  have hrdiv : 4 ^ d ∣ x % 100 ^ d := (Nat.dvd_mod_iff hdvd).2 hdivx
  refine ⟨(mem_residues _ _).2 ⟨Nat.mod_lt _ hq, hrdiv, hbefore⟩, hten, ?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul hq).2
    simpa [pow_succ, Nat.mul_comm] using hbound
  · obtain ⟨w, hw⟩ := hdiv
    obtain ⟨v, hv⟩ := hrdiv
    have hcancel : v + 25 ^ d * (x / 100 ^ d) = 4 * w := by
      apply Nat.eq_of_mul_eq_mul_left hp
      calc
        4 ^ d * (v + 25 ^ d * (x / 100 ^ d)) =
            x % 100 ^ d + 100 ^ d * (x / 100 ^ d) := by
              nth_rw 1 [hv]
              rw [Nat.mul_add, ← Nat.mul_assoc, ← splitRadix]
        _ = x := Nat.mod_add_div _ _
        _ = 4 ^ d * (4 * w) := by simpa [pow_succ, Nat.mul_assoc] using hw
    have hbase : 25 ^ d ≡ 1 [MOD 4] := by
      simpa using (show 25 ≡ 1 [MOD 4] by decide).pow d
    have he : v + 25 ^ d * (x / 100 ^ d) ≡ v + x / 100 ^ d [MOD 4] := by
      simpa using (hbase.mul_right (x / 100 ^ d)).add_left v
    rw [hv, Nat.mul_div_cancel_left _ hp]
    have hz : v + 25 ^ d * (x / 100 ^ d) ≡ 0 [MOD 4] := by
      rw [hcancel]
      simp [Nat.ModEq]
    exact he.symm.trans hz

noncomputable def encode (d : ℕ) (u : ↑(residues (d + 1))) :
    ↑(residues d) × Fin 23 :=
  let h := extendBounds u.property
  (⟨u.val % 100 ^ d, h.1⟩, ⟨u.val / 100 ^ d / 4 - 2, by
    have := h.2.2.1
    omega⟩)

lemma encode_injective (d : ℕ) : Function.Injective (encode d) := by
  intro u v he
  have h₁ := congrArg (fun z : ↑(residues d) × Fin 23 => z.1.val) he
  have h₂ := congrArg (fun z : ↑(residues d) × Fin 23 => z.2.val) he
  change u.val % 100 ^ d = v.val % 100 ^ d at h₁
  change u.val / 100 ^ d / 4 - 2 = v.val / 100 ^ d / 4 - 2 at h₂
  have hu := extendBounds u.property
  have hv := extendBounds v.property
  have h₃ := hu.2.2.2
  have h₄ := hv.2.2.2
  rw [h₁] at h₃
  have h₅ := hu.2.1
  have h₆ := hv.2.1
  have hq : u.val / 100 ^ d = v.val / 100 ^ d := by omega
  apply Subtype.ext
  calc
    u.val = u.val % 100 ^ d + 100 ^ d * (u.val / 100 ^ d) := (Nat.mod_add_div _ _).symm
    _ = v.val % 100 ^ d + 100 ^ d * (v.val / 100 ^ d) := by rw [h₁, hq]
    _ = v.val := Nat.mod_add_div _ _

lemma residueStep (d : ℕ) : (residues (d + 1)).card ≤ (residues d).card * 23 := by
  have := Fintype.card_le_of_injective _ (encode_injective d)
  simpa using this

/-- There are at most 23^d surviving residues among the multiples of 4^d below 100^d. -/
lemma residueBound (d : ℕ) : (residues d).card ≤ 23 ^ d := by
  induction d with
  | zero =>
    classical
    simp [residues, highDigits]
  | succ d ih =>
    exact (residueStep d).trans (by simpa [pow_succ] using Nat.mul_le_mul_right 23 ih)


lemma exponentSpacing {a n d : ℕ} (hn : 0 < n)
    (h : 4 ^ a ≡ 4 ^ (a + n) [MOD 100 ^ d]) : 5 ^ (2 * d - 1) ≤ n := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdvd : 5 ^ (2 * d) ∣ 100 ^ d := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by decide : 5 ^ 2 ∣ 100) d
  have hsmall := h.of_dvd hdvd
  have hc : Nat.Coprime (5 ^ (2 * d)) (4 ^ a) := by
    exact ((by decide : Nat.Coprime 5 4).pow_left _).pow_right _
  have h1 : 1 ≡ 4 ^ n [MOD 5 ^ (2 * d)] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    simpa [pow_add] using hsmall
  have h2 : 1 ≡ 16 ^ n [MOD 5 ^ (2 * d)] := by
    simpa [← pow_mul, Nat.mul_comm n 2, pow_mul 4 2] using h1.pow 2
  have hz : 16 ^ n - 1 ≠ 0 := by
    have := one_lt_pow₀ (by decide : 1 < 16) hn.ne'
    omega
  have he := (padicValNat_dvd_iff_le (p := 5) hz).1 h2.dvd'
  have heval := padicValNat.pow_sub_pow (p := 5) (show Odd 5 by decide)
    (by decide : 1 < 16) (by decide : 5 ∣ 16 - 1) (by decide : ¬5 ∣ 16) hn.ne'
  have hv : ¬2 ≤ padicValNat 5 (16 - 1) := by
    intro hbig
    have hb := (padicValNat_dvd_iff_le (p := 5) (by decide : 16 - 1 ≠ 0)).2 hbig
    norm_num at hb
  simp only [one_pow] at heval
  have hval : 2 * d - 1 ≤ padicValNat 5 n := by omega
  exact Nat.le_of_dvd hn ((padicValNat_dvd_iff_le hn.ne').2 hval)

lemma noZeroHighDigits {d n : ℕ} (hsize : 100 ^ d ≤ n) (hn : 0 ∉ Nat.digits 10 n) :
    highDigits d (n % 100 ^ d) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    have hpow : 100 ^ d = 10 ^ (2 * d) := by rw [pow_mul]; rfl
    have hnext : 100 ^ (d + 1) = 10 ^ (2 * (d + 1)) := by rw [pow_mul]; rfl
    have hin : 2 * d + 1 < (Nat.digits 10 n).length := by
      by_contra! h
      have hlt := (Nat.digits_length_le_iff (by decide : 1 < 10) n).1 h
      have hp : 10 ^ (2 * d + 1) ≤ 10 ^ (2 * (d + 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hpos : n / 10 ^ (2 * d + 1) % 10 ≠ 0 := by
      intro hzero
      have hd := Nat.getD_digits n (2 * d + 1) (by decide : 2 ≤ 10)
      rw [hzero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin] at hd
      exact hn (hd ▸ List.getElem_mem hin)
    change highDigits d (n % 100 ^ (d + 1) % 100 ^ d) ∧
        10 ≤ n % 100 ^ (d + 1) / 100 ^ d
    constructor
    · rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ d))]
      apply ih
      exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ d)) hsize
    · rw [pow_succ, Nat.mod_mul_right_div_self]
      have hres : n / 100 ^ d % 100 / 10 = n / 10 ^ (2 * d + 1) % 10 := by
        rw [show 100 = 10 * 10 by decide, Nat.mod_mul_right_div_self,
          Nat.div_div_eq_div_mul, pow_succ]
        congr 3
      omega

lemma pow_residue {d k : ℕ} (hk : 4 * d ≤ k) (hn : 0 ∉ Nat.digits 10 (4 ^ k)) :
    4 ^ k % 100 ^ d ∈ residues d := by
  apply (mem_residues _ _).2
  have hdvd : 4 ^ d ∣ 100 ^ d := ⟨25 ^ d, splitRadix d⟩
  refine ⟨Nat.mod_lt _ (by positivity), (Nat.dvd_mod_iff hdvd).2 (pow_dvd_pow _ (by omega)), ?_⟩
  apply noZeroHighDigits _ hn
  calc
    100 ^ d ≤ (4 ^ 4) ^ d := Nat.pow_le_pow_left (by decide) d
    _ = 4 ^ (4 * d) := (pow_mul ..).symm
    _ ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk

def exceptional (a d : ℕ) : Finset ℕ :=
  (Finset.range (5 ^ (2 * d - 1))).filter fun j => 0 ∉ Nat.digits 10 (4 ^ (a + j))

/-- The suffix sieve bounds the count of genuinely zeroless powers in any exponent window. -/
lemma windowBound (a d : ℕ) (ha : 4 * d ≤ a) : (exceptional a d).card ≤ 23 ^ d := by
  let f (u : ↑(exceptional a d)) : ↑(residues d) :=
    ⟨4 ^ (a + u.val) % 100 ^ d, pow_residue (by omega) (Finset.mem_filter.mp u.property).2⟩
  have hi : Function.Injective f := by
    intro u v he
    have hv := Finset.mem_range.mp (Finset.mem_filter.mp v.property).1
    have hu := Finset.mem_range.mp (Finset.mem_filter.mp u.property).1
    apply Subtype.ext
    have heq : 4 ^ (a + u.val) ≡ 4 ^ (a + v.val) [MOD 100 ^ d] := congrArg Subtype.val he
    rcases lt_trichotomy u.val v.val with huv | huv | huv
    · have hpos : 0 < v.val - u.val := by omega
      have h := exponentSpacing hpos (by
        simpa [show a + u.val + (v.val - u.val) = a + v.val by omega] using heq :
          4 ^ (a + u.val) ≡ 4 ^ (a + u.val + (v.val - u.val)) [MOD 100 ^ d])
      omega
    · exact huv
    · have hpos : 0 < u.val - v.val := by omega
      have h := exponentSpacing hpos (by
        simpa [show a + v.val + (u.val - v.val) = a + u.val by omega] using heq.symm :
          4 ^ (a + v.val) ≡ 4 ^ (a + v.val + (u.val - v.val)) [MOD 100 ^ d])
      omega
  exact le_trans (by simpa using Fintype.card_le_of_injective f hi) (residueBound d)

def count (a n : ℕ) : ℕ :=
  ((Finset.range n).filter fun j => 0 ∉ Nat.digits 10 (4 ^ (a + j))).card

lemma countAdd (a m n : ℕ) : count a (m + n) = count a m + count (a + m) n := by
  simp only [count, Finset.card_filter, Finset.sum_range_add, Nat.add_assoc]

lemma countMono (a : ℕ) {m n : ℕ} (hmn : m ≤ n) : count a m ≤ count a n := by
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.range_mono hmn)

lemma countLE (a n : ℕ) : count a n ≤ n := by
  simpa [count] using Finset.card_filter_le (Finset.range n) (fun j => 0 ∉ Nat.digits 10 (4 ^ (a + j)))

lemma blocks (a d q : ℕ) (ha : 4 * d ≤ a) :
    count a (q * 5 ^ (2 * d - 1)) ≤ q * 23 ^ d := by
  induction q with
  | zero => simp [count]
  | succ q ih =>
    rw [Nat.succ_mul q (5 ^ (2 * d - 1)), Nat.succ_mul q (23 ^ d), countAdd]
    exact Nat.add_le_add ih (windowBound (a + q * 5 ^ (2 * d - 1)) d (by omega))

lemma allWindows (a n d : ℕ) :
    count a n ≤ 4 * d + (n / 5 ^ (2 * d - 1) + 1) * 23 ^ d := by
  let p := 5 ^ (2 * d - 1)
  have hp : 0 < p := by dsimp [p]; positivity
  have hrem := Nat.mod_lt n hp
  have hdiv := Nat.mod_add_div n p
  have cover : n ≤ 4 * d + (n / p + 1) * p := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm (n / p) p]
    omega
  calc
    count a n ≤ count a (4 * d + (n / p + 1) * p) := countMono _ cover
    _ = count a (4 * d) + count (a + 4 * d) ((n / p + 1) * p) := countAdd ..
    _ ≤ _ := Nat.add_le_add (countLE ..) (blocks _ d _ (by omega))

/-- The proportion of zeroless powers tends to zero uniformly in the initial exponent. -/
theorem uniformDensityZero (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ a : ℕ, (count a n : ℝ) ≤ ε * n := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε * 5 / 46 by positivity)
    (show (23 : ℝ) / 25 < 1 by norm_num)
  let d := j + 1
  let p := 5 ^ (2 * d - 1)
  let b := 23 ^ d
  have hp : 0 < p := by dsimp [p]; positivity
  have hb : (b : ℝ) ≤ ε / 2 * p := by
    have H : 2 * d - 1 = 2 * j + 1 := by dsimp [d]; omega
    dsimp [p, b]
    rw [H]
    push_cast
    rw [pow_succ 5, pow_mul]
    change (23 : ℝ) ^ (j + 1) ≤ ε / 2 * ((5 ^ 2) ^ j * 5)
    rw [pow_succ 23]
    norm_num
    rw [div_pow] at hj
    have := (div_lt_iff₀ (by positivity : 0 < (25 : ℝ) ^ j)).1 hj
    nlinarith
  obtain ⟨N, hN⟩ := exists_nat_gt (((4 * d + b : ℕ) : ℝ) * 2 / ε)
  refine ⟨N, ?_⟩
  intro n hn a
  have hbig := (div_lt_iff₀ hε).1 hN
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hbase : (((4 * d + b : ℕ) : ℝ)) ≤ ε / 2 * n := by
    nlinarith [mul_le_mul_of_nonneg_right hNn hε.le]
  have hquot : (n / p : ℕ) * p ≤ n := Nat.div_mul_le_self n p
  have hquot' : ((n / p : ℕ) : ℝ) * p ≤ n := by exact_mod_cast hquot
  have hw : (count a n : ℝ) ≤ (((4 * d : ℕ) : ℝ)) + (((n / p : ℕ) : ℝ) + 1) * b := by
    exact_mod_cast (allWindows a n d)
  have hqnn : 0 ≤ ((n / p : ℕ) : ℝ) := by positivity
  have hq := mul_le_mul_of_nonneg_left hb hqnn
  have hn' := mul_le_mul_of_nonneg_left hquot' (show 0 ≤ ε / 2 by positivity)
  push_cast at hbase hw
  nlinarith


end ZerolessPowersOfFour
#print axioms ZerolessPowersOfFour.uniformDensityZero
#print axioms ZerolessPowersOfFour.windowBound
