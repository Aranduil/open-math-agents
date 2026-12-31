import OMAReductions.R_Erdos458_erdos_458_R1

/-! Bound each prime power contribution by the upper endpoint logarithm divided by its exponent. -/
-- Credit: @tylerdegroff

namespace OMA.R_Erdos458_erdos_458_R1_H2_R1

open Finset ArithmeticFunction
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ,
    let a := k.nth (_root_.Prime : ℕ → Prop)
    let b := (k + 1).nth (_root_.Prime : ℕ → Prop) - 1
    a < 10000 → (∑ n ∈ Ioc a b, vonMangoldt n) < Real.log (a : ℝ)

-- A square, cube and seventh power together use exactly this allowance.
def H2 : Prop :=
  ∀ k : ℕ,
    let a := k.nth (_root_.Prime : ℕ → Prop)
    let b := (k + 1).nth (_root_.Prime : ℕ → Prop) - 1
    10000 ≤ a →
    (∑ n ∈ (Ioc a b).filter IsPrimePow, 1 / (n.primeFactorsList.length : ℝ)) ≤ 41 / 42

def H3 : Prop :=
  ∀ k : ℕ,
    let a := k.nth (_root_.Prime : ℕ → Prop)
    let b := (k + 1).nth (_root_.Prime : ℕ → Prop) - 1
    10000 ≤ a → b ^ 41 < a ^ 42

private theorem weighted (n : ℕ) (hn : IsPrimePow n) :
    vonMangoldt n = 1 / (n.primeFactorsList.length : ℝ) * Real.log n := by
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff _).1 hn
  rw [vonMangoldt_apply_pow (by omega : e ≠ 0), vonMangoldt_apply_prime hp,
    hp.primeFactorsList_pow, List.length_replicate, Nat.cast_pow, Real.log_pow]
  have h : (e : ℝ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
  field_simp

theorem main : H1 → H2 → H3 → OMA.R_Erdos458_erdos_458_R1.H2 := by
  intro small mass gap k
  let a := k.nth (_root_.Prime : ℕ → Prop)
  let b := (k + 1).nth (_root_.Prime : ℕ → Prop) - 1
  intro _ _ _
  by_cases ha : a < 10000
  · exact small k ha
  have hgap : (b : ℝ) ^ 41 < (a : ℝ) ^ 42 := by
    exact_mod_cast (show b ^ 41 < a ^ 42 from gap k (le_of_not_gt ha))
  by_cases hb : b = 0
  · change (∑ n ∈ Ioc a b, vonMangoldt n) < Real.log (a : ℝ)
    rw [Ioc_eq_empty_of_le (by omega : b ≤ a), sum_empty]
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hlog := Real.log_lt_log (by positivity) hgap
  rw [Real.log_pow, Real.log_pow] at hlog
  let S := (Ioc a b).filter IsPrimePow
  calc
    (∑ n ∈ Ioc a b, vonMangoldt n) = ∑ n ∈ S, vonMangoldt n := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn h
      exact vonMangoldt_eq_zero_iff.mpr fun hp => h (mem_filter.mpr ⟨hn, hp⟩)
    _ ≤ (∑ n ∈ S, 1 / (n.primeFactorsList.length : ℝ)) * Real.log b := by
      rw [sum_mul]
      apply sum_le_sum
      intro n hn
      obtain ⟨hi, hp⟩ := mem_filter.mp hn
      obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
      rw [weighted n hp]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log
        (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hu)) (by positivity)
    _ ≤ 41 / 42 * Real.log b :=
      mul_le_mul_of_nonneg_right (mass k (le_of_not_gt ha)) (Real.log_nonneg hb1)
    _ < Real.log a := by norm_num at hlog; linarith

end OMA.R_Erdos458_erdos_458_R1_H2_R1
