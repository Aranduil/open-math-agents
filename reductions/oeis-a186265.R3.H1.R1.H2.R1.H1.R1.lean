import OMAReductions.R_oeis_a186265_R3_H1_R1_H2_R1

/-!
Bisect H1 band (307, 614] at i = 460.
-/

namespace OMA.R_oeis_a186265_R3_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a186265

def H1 : Prop :=
  ∀ i : ℕ, 307 < i → i ≤ 460 → (¬ ∃ x : ℕ, 3 ≤ x ∧ x < a i ∧ (u x).natAbs = 0 ∧
      (u (a i)).natAbs = 0 ∧
      (∀ j, x < j → j < a i → 0 < (u j).natAbs) ∧
      7 ≤ a i ∧
      (2 * x + 3 - a i + 2)^2 * (2 * x + 5) ≤ (a i - (x + 1))^2) →
    (a i).Prime

def H2 : Prop :=
  ∀ i : ℕ, 460 < i → i ≤ 614 → (¬ ∃ x : ℕ, 3 ≤ x ∧ x < a i ∧ (u x).natAbs = 0 ∧
      (u (a i)).natAbs = 0 ∧
      (∀ j, x < j → j < a i → 0 < (u j).natAbs) ∧
      7 ≤ a i ∧
      (2 * x + 3 - a i + 2)^2 * (2 * x + 5) ≤ (a i - (x + 1))^2) →
    (a i).Prime

theorem main : H1 → H2 → OMA.R_oeis_a186265_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 i hlo hhi
  by_cases h : i ≤ 460
  · exact h1 i hlo h
  · exact h2 i (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a186265_R3_H1_R1_H2_R1_H1_R1
