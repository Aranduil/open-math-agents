import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2

/-!
# Complementary divisors for polynomial values of degree at least three

On each factor pair a < b use the logarithmic gap log b - log a. The
difference between the sums weighted by μ(a) and μ(b) is exactly twice
the prime power weight. Writing μ(b) using the parity of the entire
value leaves only a squarefree test on the large factor. There is no
squarefree restriction on the polynomial values in the first estimate.

The three remaining estimates concern the small divisors, the signed
correlation, and the logarithmic mass of perfect powers, respectively.
Only the second estimate needs a subsequence of intervals.
-/

namespace OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H2_R1

open Polynomial Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical

private noncomputable def gap (a b : ℕ) : ℝ :=
  ArithmeticFunction.log b - ArithmeticFunction.log a

private noncomputable def small (m : ℕ) : ℝ :=
  ∑ ab ∈ m.divisorsAntidiagonal.filter (fun ab => ab.1 < ab.2),
    (μ ab.1 : ℝ) * gap ab.1 ab.2

private noncomputable def signed (m : ℕ) : ℝ :=
  (liouville m : ℝ) * ∑ ab ∈ m.divisorsAntidiagonal.filter (fun ab => ab.1 < ab.2),
    (liouville ab.1 : ℝ) * (μ ab.2 : ℝ) ^ 2 * gap ab.1 ab.2

private theorem complementary {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (liouville (a*b) : ℝ) * (liouville a : ℝ) * (μ b : ℝ) ^ 2 = (μ b : ℝ) := by
  suffices h : liouville (a*b) * liouville a * μ b ^ 2 = μ b by exact_mod_cast h
  by_cases hs : Squarefree b
  · rw [moebius_sq, if_pos hs, mul_one, liouville_apply (mul_ne_zero ha hb),
      cardFactors_mul ha hb, pow_add, liouville_apply ha, moebius_apply_of_squarefree hs]
    have h : ((-1 : ℤ) ^ cardFactors a) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      simp
    linear_combination (-1 : ℤ) ^ cardFactors b * h
  · simp [moebius_eq_zero_of_not_squarefree hs]

private theorem full_sum (m : ℕ) :
    (∑ ab ∈ m.divisorsAntidiagonal, (μ ab.1 : ℝ) * gap ab.1 ab.2) = 2 * Λ m := by
  have hconv : (μ : ArithmeticFunction ℝ) * ArithmeticFunction.log = Λ := by
    rw [← zeta_mul_vonMangoldt, ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul]
  have hpos := DFunLike.congr_fun hconv m
  rw [ArithmeticFunction.mul_apply] at hpos
  simp only [intCoe_apply] at hpos
  simp only [gap, mul_sub, sum_sub_distrib]
  rw [hpos, Nat.sum_divisorsAntidiagonal
    (fun a _ => (μ a : ℝ) * ArithmeticFunction.log a), sum_moebius_mul_log_eq]
  ring

private theorem detect (m : ℕ) : small m - signed m = 2 * Λ m := by
  rw [← full_sum, ← sum_filter_add_sum_filter_not m.divisorsAntidiagonal
    (fun ab => ab.1 < ab.2)]
  change small m - signed m = small m + _
  rw [sub_eq_add_neg]
  congr 1
  unfold signed
  rw [mul_sum, ← sum_neg_distrib, sum_filter, sum_filter,
    Nat.sum_divisorsAntidiagonal (fun a b => if a < b then
      -((liouville m : ℝ) * ((liouville a : ℝ) * (μ b : ℝ) ^ 2 * gap a b)) else 0),
    Nat.sum_divisorsAntidiagonal' (fun a b => if ¬ a < b then (μ a : ℝ) * gap a b else 0)]
  refine sum_congr rfl fun a ha => ?_
  have hab := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1
  have hn := (Nat.mem_divisors.mp ha).2
  have hne : a * (m / a) ≠ 0 := by rw [hab]; exact hn
  have hc := complementary (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)
  rw [hab] at hc
  rcases lt_trichotomy a (m / a) with h | h | h
  · rw [if_pos h, if_pos (not_lt.mpr h.le)]
    conv_rhs => rw [← hc]
    unfold gap
    ring
  · have he : gap (m / a) a = 0 := sub_eq_zero.mpr (congrArg ArithmeticFunction.log h)
    rw [if_neg (not_lt.mpr h.ge), if_pos (not_lt.mpr h.le), he, mul_zero]
  · rw [if_neg (not_lt.mpr h.le), if_neg (not_not.mpr h)]

/-- A positive linear lower bound for the short divisor average. -/
def H1 : Prop :=
  ∀ g : ℤ[X], 3 ≤ g.natDegree → Irreducible g → 0 < g.leadingCoeff →
    (∀ i < g.natDegree, g.coeff (i+1) < g.coeff i) →
    (∀ p : ℕ, p.Prime → p ≤ g.natDegree → ¬ (p : ℤ) ∣ g.coeff 0) →
    let v (n : ℕ) := (g.eval (n : ℤ)).natAbs
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      c * (X : ℝ) ≤ ∑ n ∈ Ioc X (2 * X),
        ∑ ab ∈ (v n).divisorsAntidiagonal.filter (fun ab => ab.1 < ab.2),
          (μ ab.1 : ℝ) * (ArithmeticFunction.log ab.2 - ArithmeticFunction.log ab.1)

/-- A one-sided correlation bound along arbitrarily late intervals. -/
def H2 : Prop :=
  ∀ g : ℤ[X], 3 ≤ g.natDegree → Irreducible g → 0 < g.leadingCoeff →
    (∀ i < g.natDegree, g.coeff (i+1) < g.coeff i) →
    (∀ p : ℕ, p.Prime → p ≤ g.natDegree → ¬ (p : ℤ) ∣ g.coeff 0) →
    let v (n : ℕ) := (g.eval (n : ℤ)).natAbs
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
      (∑ n ∈ Ioc X (2 * X), (liouville (v n) : ℝ) *
        ∑ ab ∈ (v n).divisorsAntidiagonal.filter (fun ab => ab.1 < ab.2),
          (liouville ab.1 : ℝ) * (μ ab.2 : ℝ) ^ 2 *
            (ArithmeticFunction.log ab.2 - ArithmeticFunction.log ab.1)) < ε * (X : ℝ)

/-- Perfect powers have sublinear logarithmic mass on dyadic intervals. -/
def H3 : Prop :=
    ∀ g : ℤ[X], 3 ≤ g.natDegree → Irreducible g → 0 < g.leadingCoeff →
      (∀ i < g.natDegree, g.coeff (i+1) < g.coeff i) →
      (∀ p : ℕ, p.Prime → p ≤ g.natDegree → ¬ (p : ℤ) ∣ g.coeff 0) →
      let v (n : ℕ) := (g.eval (n : ℤ)).natAbs
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
        (∑ n ∈ (Ioc X (2 * X)).filter (fun n => ∃ b k : ℕ, 2 ≤ k ∧ v n = b ^ k),
          Real.log (v n : ℝ)) ≤ ε * (X : ℝ)

private theorem power_bound (m : ℕ) (hm : ¬m.Prime) :
    2 * Λ m ≤ if ∃ b k : ℕ, 2 ≤ k ∧ m = b ^ k then Real.log (m : ℝ) else 0 := by
  classical
  by_cases h : Λ m = 0
  · rw [h, mul_zero]
    split
    · exact vonMangoldt_nonneg.trans (vonMangoldt_le_log (n := m))
    · exact le_rfl
  obtain ⟨p, k, hp, hk, rfl⟩ := vonMangoldt_ne_zero_iff.mp h
  have hp' := Nat.prime_iff.mpr hp
  have hk1 : k ≠ 1 := fun he => hm (by simpa [he] using hp')
  have hk2 : 2 ≤ k := by omega
  rw [if_pos (show ∃ b j : ℕ, 2 ≤ j ∧ p ^ k = b ^ j from ⟨p,k,hk2,rfl⟩),
    vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp', Nat.cast_pow, Real.log_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk2)
    (Real.log_nonneg (by exact_mod_cast hp'.one_le))

theorem main : H1 → H2 → H3 → OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2.H2 := by
  classical
  intro hsmall hsigned hpowers g hd hi hl hc hp
  obtain ⟨c, hcpos, N, hN⟩ := hsmall g hd hi hl hc hp
  have he : 0 < c / 2 := half_pos hcpos
  obtain ⟨M, hM⟩ := hpowers g hd hi hl hc hp (c / 2) he
  obtain ⟨X, hx, hX⟩ := hsigned g hd hi hl hc hp (c / 2) he (max N M)
  obtain ⟨hn, hm⟩ := max_le_iff.mp hx
  let v (n : ℕ) := (g.eval (n : ℤ)).natAbs
  have h₁ : c * (X : ℝ) ≤ ∑ n ∈ Ioc X (2 * X), small (v n) := hN X hn
  change (∑ n ∈ Ioc X (2 * X), signed (v n)) < c / 2 * (X : ℝ) at hX
  have h₃ := hM X hm
  rw [sum_filter] at h₃
  by_contra! hnoprime
  have hdif : (∑ n ∈ Ioc X (2 * X), small (v n)) -
      (∑ n ∈ Ioc X (2 * X), signed (v n)) ≤ c / 2 * (X : ℝ) := by
    rw [← sum_sub_distrib]
    refine le_trans (sum_le_sum ?_) h₃
    intro n _
    rw [detect]
    exact power_bound (v n) (hnoprime n)
  linarith

end OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R2_H2_R1
