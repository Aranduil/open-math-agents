import FormalConjectures.ErdosProblems.«954»

/-!
# Reciprocal-Exponent Reduction and Split of Erdos Problem 954

Reduces the continuous real error exponent `ε > 0` in `|solutionCount x - x| = O(x^(1/4 + ε))`
to reciprocal exponents `ε = 1 / m` (`m ≥ 1`), split into `m = 1` (`O(x^(5/4))`) and `m ≥ 2`.
-/

namespace OMA.R_Erdos954_erdos_954_R3

open Filter Asymptotics Erdos954

/-- Coarse exponent `ε = 1`: `(solutionCount x - x) = O(x^(5/4))`. -/
def H1 : Prop :=
  (fun x : ℕ ↦ (solutionCount x : ℝ) - x) =O[atTop]
    (fun x : ℕ ↦ (x : ℝ) ^ ((5 : ℝ) / 4))

/-- Fine reciprocal exponents `ε = 1 / m` for `m ≥ 2`. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (fun x : ℕ ↦ (solutionCount x : ℝ) - x) =O[atTop]
      (fun x : ℕ ↦ (x : ℝ) ^ ((1 : ℝ) / 4 + 1 / (m : ℝ)))

private lemma rpow_isBigO_of_le {a b : ℝ} (hab : a ≤ b) :
    (fun x : ℕ ↦ (x : ℝ) ^ a) =O[atTop] (fun x : ℕ ↦ (x : ℝ) ^ b) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hnonneg : (0 : ℝ) ≤ (x : ℝ) := by linarith
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hnonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hnonneg _)]
  exact Real.rpow_le_rpow_of_exponent_le hx1 hab

theorem main : H1 → H2 → type_of% @Erdos954.erdos_954 := by
  intro h1 h2 ε hε
  by_cases hε1 : 1 ≤ ε
  · exact h1.trans (rpow_isBigO_of_le (by linarith))
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hm2 : 2 ≤ m + 2 := by omega
    have hle : (1 : ℝ) / 4 + 1 / ((m + 2 : ℕ) : ℝ) ≤ (1 : ℝ) / 4 + ε := by
      have h1 : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ (1 : ℝ) / ((m : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        push_cast
        linarith
      linarith
    exact (h2 (m + 2) hm2).trans (rpow_isBigO_of_le hle)

end OMA.R_Erdos954_erdos_954_R3
