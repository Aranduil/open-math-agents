import OMAReductions.R_mo_491174_R1_H2_R1

/-!
Bisect H1 band (1, 301] at q = 151.
-/

namespace OMA.R_mo_491174_R1_H2_R1_H1_R1

open Filter Finset
open scoped Topology

def H1 : Prop :=
  ∀ q : ℕ, 1 < q → q ≤ 151 → ∀ g : ℕ → ZMod q,
    (∀ a b : ℕ, 0 < a → 0 < b → g (a * b) = g a + g b) →
    (∃ m : ℕ, 0 < m ∧ g m = 1) →
    {p : ℕ | p.Prime ∧ g p ≠ 0}.Infinite →
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * H + 2 * (∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
        (((range N).filter (fun t => g ((t + 1).ascFactorial (j + 1)) = 0)).card : ℝ))
        ≤ (N : ℝ) * H ^ 2 * (1 / (q : ℝ) + ε)

def H2 : Prop :=
  ∀ q : ℕ, 151 < q → q ≤ 301 → ∀ g : ℕ → ZMod q,
    (∀ a b : ℕ, 0 < a → 0 < b → g (a * b) = g a + g b) →
    (∃ m : ℕ, 0 < m ∧ g m = 1) →
    {p : ℕ | p.Prime ∧ g p ≠ 0}.Infinite →
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * H + 2 * (∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
        (((range N).filter (fun t => g ((t + 1).ascFactorial (j + 1)) = 0)).card : ℝ))
        ≤ (N : ℝ) * H ^ 2 * (1 / (q : ℝ) + ε)

theorem main : H1 → H2 → OMA.R_mo_491174_R1_H2_R1.H1 := by
  intro h1 h2 q hlo hhi
  by_cases h : q ≤ 151
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_491174_R1_H2_R1_H1_R1
