import OMAReductions.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Bisect H1 band (316, 632] at k = 474.
-/

namespace OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Classical
open Finset SimpleGraph

def H1 : Prop :=
  ∀ k : ℕ, 316 < k → k ≤ 474 → (k + 1).Prime →
    ¬ ∃ C : Finset (Fin (2*k)) → Fin (k+1),
      (∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → C S ≠ C T) ∧
      (∀ S, S.card = k → C Sᶜ = C S)

def H2 : Prop :=
  ∀ k : ℕ, 474 < k → k ≤ 632 → (k + 1).Prime →
    ¬ ∃ C : Finset (Fin (2*k)) → Fin (k+1),
      (∀ S T, S.card = k → T.card = k → (S ∩ T).card + 1 = k → C S ≠ C T) ∧
      (∀ S, S.card = k → C Sᶜ = C S)

theorem main : H1 → H2 → OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 474
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_Erdos835_johnson_chromaticNumber_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
