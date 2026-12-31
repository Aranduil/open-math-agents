import OMAReductions.R_arxiv_2511_03668_R3_H2_R1_H1_R1

/-!
Bisect H1 band [4, 33] at d = 18.
-/

namespace OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R1_H1_R1

open Matrix Polynomial

def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → d ≤ 18 → d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    d + 2 ≤ X.card → X.card ≤ 2*d + 2 → X.card ≤ (d + 2).choose 2 →
    ∀ a b : ℝ, 0 < a → a < b →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      ∃ c : X → Fin (d + 1), ∀ x y : X, dist x.1 y.1 = b → c x ≠ c y

def H2 : Prop :=
  ∀ d : ℕ, 18 < d → d ≤ 33 → d ≤ 63 → ∀ X : Finset (EuclideanSpace ℝ (Fin d)),
    d + 2 ≤ X.card → X.card ≤ 2*d + 2 → X.card ≤ (d + 2).choose 2 →
    ∀ a b : ℝ, 0 < a → a < b →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b) →
      ∃ c : X → Fin (d + 1), ∀ x y : X, dist x.1 y.1 = b → c x ≠ c y

theorem main : H1 → H2 → OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 18
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_arxiv_2511_03668_R3_H2_R1_H1_R1_H1_R1
