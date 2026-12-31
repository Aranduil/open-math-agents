import OMAReductions.R_mo_480370_R2_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_mo_480370_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → ∀ (F : Finset (Finset (Fin m))),
    1 < F.card →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ¬ (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) →
    (∀ x : Fin m, ∃ A ∈ F, x ∉ A) →
    ∃ A ∈ F, ∃ B ∈ F, (A \ B).Nonempty ∧
      F.card ≤ 2 * (F.filter (fun C => (A \ B) ⊆ C)).card

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → ∀ (F : Finset (Finset (Fin m))),
    1 < F.card →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ¬ (∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) →
    (∀ x : Fin m, ∃ A ∈ F, x ∉ A) →
    ∃ A ∈ F, ∃ B ∈ F, (A \ B).Nonempty ∧
      F.card ≤ 2 * (F.filter (fun C => (A \ B) ⊆ C)).card

theorem main : H1 → H2 → OMA.R_mo_480370_R2_H2_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 150
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_480370_R2_H2_R1_H1_R1
