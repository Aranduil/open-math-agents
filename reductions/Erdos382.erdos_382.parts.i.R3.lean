import FormalConjectures.ErdosProblems.«382»

/-!
Unconditionally discharges `1 ≤ ε` (since `v - u ≤ v ≤ v ^ ε` for `v ≥ 1`), and splits
`0 < ε < 1` across `0 < ε ≤ 1 / 2` (`H1`) and `1 / 2 < ε < 1` (`H2`).
-/

namespace OMA.R_Erdos382_erdos_382_parts_i_R3

open Filter Erdos382

/-- Small positive exponents `0 < ε ≤ 1 / 2`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ᶠ v : ℕ in atTop, ∀ u : ℕ, LargestPrimeRepeated u v →
    ((v - u : ℕ) : ℝ) ≤ (v : ℝ) ^ ε

/-- Moderate positive exponents `1 / 2 < ε < 1`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 1 / 2 < ε → ε < 1 → ∀ᶠ v : ℕ in atTop, ∀ u : ℕ, LargestPrimeRepeated u v →
    ((v - u : ℕ) : ℝ) ≤ (v : ℝ) ^ ε

theorem main : H1 → H2 → type_of% @Erdos382.erdos_382.parts.i := by
  intro h1 h2 ε hε
  by_cases hh : ε ≤ 1 / 2
  · exact h1 ε hε hh
  · by_cases hlt1 : ε < 1
    · exact h2 ε (lt_of_not_ge hh) hlt1
    · have hge1 : 1 ≤ ε := le_of_not_gt hlt1
      refine Filter.eventually_atTop.mpr ⟨1, fun v hv u _ => ?_⟩
      have hv1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
      have hsub : ((v - u : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast Nat.sub_le v u
      have hpow : (v : ℝ) ≤ (v : ℝ) ^ ε := by
        calc (v : ℝ) = (v : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (v : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hv1 hge1
      exact le_trans hsub hpow

end OMA.R_Erdos382_erdos_382_parts_i_R3
