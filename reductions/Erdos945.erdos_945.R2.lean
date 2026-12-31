import FormalConjectures.ErdosProblems.«945»

/-!
# Constant-Exponent Reduction and Floor-Parity Split of Erdos Problem 945

Reduces the `O(1)` exponent function `O =O[atTop] 1` in `F x ≤ (log x)^(O x)` to two
constant exponents split by the parity of `⌊x⌋₊` (`Even ⌊x⌋₊` vs `Odd ⌊x⌋₊`), combining
them via `C = max C₁ C₂`.
-/

namespace OMA.R_Erdos945_erdos_945_R2

open Filter Real Erdos945

/-- Polylogarithmic bound on `F x` for reals `x` with even floor `⌊x⌋₊`. -/
def H1 : Prop :=
  ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, Even ⌊x⌋₊ → (F x : ℝ) ≤ log x ^ C

/-- Polylogarithmic bound on `F x` for reals `x` with odd floor `⌊x⌋₊`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, Odd ⌊x⌋₊ → (F x : ℝ) ≤ log x ^ C

theorem main : H1 → H2 → type_of% @Erdos945.erdos_945 := by
  intro h1 h2
  rcases h1 with ⟨C₁, hC₁⟩
  rcases h2 with ⟨C₂, hC₂⟩
  refine ⟨fun _ => max C₁ C₂, ?_, ?_⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨|max C₁ C₂|, ?_⟩
    filter_upwards with x
    simp
  · have hlog1 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ log x := by
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
      calc (1 : ℝ) = log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ log x := Real.log_le_log (Real.exp_pos 1) hx
    filter_upwards [hC₁, hC₂, hlog1] with x hx1 hx2 h1le
    rcases Nat.even_or_odd ⌊x⌋₊ with he | ho
    · exact le_trans (hx1 he) (Real.rpow_le_rpow_of_exponent_le h1le (le_max_left C₁ C₂))
    · exact le_trans (hx2 ho) (Real.rpow_le_rpow_of_exponent_le h1le (le_max_right C₁ C₂))

end OMA.R_Erdos945_erdos_945_R2
