import OMAReductions.R_OeisA167918_conjecture_infinite_R2_H2_R1_H1_R1

/-!
Refine H2 at u = 300.
-/

namespace OMA.R_OeisA167918_conjecture_infinite_R2_H2_R1_H1_R1_H2_R1

open OeisA167918

def H1 : Prop :=
  ∀ u v n : ℕ, 150 < u → u ≤ 300 → u ≤ 300 → 1 < u → 1 < v → u.Coprime v → u * v ∣ S n →
    (∀ b : ℕ, ∃ k > b, u ∣ S k) → (∀ b : ℕ, ∃ k > b, v ∣ S k) →
    ∀ b : ℕ, ∃ k > b, u * v ∣ S k

def H2 : Prop :=
  ∀ u v n : ℕ, 300 < u → u ≤ 300 → 1 < u → 1 < v → u.Coprime v → u * v ∣ S n →
    (∀ b : ℕ, ∃ k > b, u ∣ S k) → (∀ b : ℕ, ∃ k > b, v ∣ S k) →
    ∀ b : ℕ, ∃ k > b, u * v ∣ S k

theorem main : H1 → H2 → OMA.R_OeisA167918_conjecture_infinite_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 u v n hlo
  by_cases h : u ≤ 300
  · exact h1 u v n hlo h
  · exact h2 u v n (Nat.lt_of_not_ge h)

end OMA.R_OeisA167918_conjecture_infinite_R2_H2_R1_H1_R1_H2_R1
