import OMAReductions.R_wp_sunflower_conjecture_R3_H1_R1_H1_R1

/-!
Refine H2 at r = 304.
-/

namespace OMA.R_wp_sunflower_conjecture_R3_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 152 < r → r ≤ 304 → r ≤ 302 → ∃ C₀ K : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ k n : ℕ, K ≤ k →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      (∀ S : Finset (Fin n), S.Nonempty →
        (F.filter (fun A => S ⊆ A)).card ≤ C ^ (k - S.card)) →
        ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
          ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y

def H2 : Prop :=
  ∀ r : ℕ, 304 < r → r ≤ 302 → ∃ C₀ K : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ k n : ℕ, K ≤ k →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      (∀ S : Finset (Fin n), S.Nonempty →
        (F.filter (fun A => S ⊆ A)).card ≤ C ^ (k - S.card)) →
        ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
          ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y

theorem main : H1 → H2 → OMA.R_wp_sunflower_conjecture_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 304
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_wp_sunflower_conjecture_R3_H1_R1_H1_R1_H2_R1
