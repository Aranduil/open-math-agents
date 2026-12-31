import OMAReductions.R_OeisA182510_conjecture2_R2_H1_R1

/-!
Refine H2 at K = 600.
-/

namespace OMA.R_OeisA182510_conjecture2_R2_H1_R1_H2_R1

open OeisA182510

def H1 : Prop :=
  ∀ K : ℕ, 300 < K → K ≤ 600 → ∃ M ≥ K, ∀ i < 6,
    ((Finset.range (M + i)).filter (fun j => OeisA182510.a j < 0)).card <
      ((Finset.range (M + i)).filter (fun j => 0 < OeisA182510.a j)).card

def H2 : Prop :=
  ∀ K : ℕ, 600 < K → ∃ M ≥ K, ∀ i < 6,
    ((Finset.range (M + i)).filter (fun j => OeisA182510.a j < 0)).card <
      ((Finset.range (M + i)).filter (fun j => 0 < OeisA182510.a j)).card

theorem main : H1 → H2 → OMA.R_OeisA182510_conjecture2_R2_H1_R1.H2 := by
  intro h1 h2 K hlo
  by_cases h : K ≤ 600
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_OeisA182510_conjecture2_R2_H1_R1_H2_R1
