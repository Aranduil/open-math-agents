import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H3_R1_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R1_H1_R1_H1_R1

open OMA.S_opg_seymours_self_minor_conjecture

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → ∀ (X : ℕ → Type) [∀ i, Countable (X i)] (G : (i : ℕ) → SimpleGraph (X i))
    (M : (i : ℕ) → Set (X i)), (∀ i, ∃ (I : Type) (T : SimpleGraph I) (bag : I → Finset (X i)), T.IsTree ∧
        (∀ t, (bag t).card ≤ k+1) ∧
        (∀ u v, (G i).Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
        ∀ v, (T.induce {t | v ∈ bag t}).Connected) →
    ∃ s : ℕ ↪o ℕ, ∀ i, ∃ B : X (s i) → Set (X (s (i+1))), (∀ v, ((G (s (i+1))).induce (B v)).Connected) ∧
      (Pairwise fun u v => Disjoint (B u) (B v)) ∧
      (∀ u v, (G (s i)).Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, (G (s (i+1))).Adj x y) ∧
      ∀ v, v ∈ M (s i) → ∃ w ∈ B v, w ∈ M (s (i+1))

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → ∀ (X : ℕ → Type) [∀ i, Countable (X i)] (G : (i : ℕ) → SimpleGraph (X i))
    (M : (i : ℕ) → Set (X i)), (∀ i, ∃ (I : Type) (T : SimpleGraph I) (bag : I → Finset (X i)), T.IsTree ∧
        (∀ t, (bag t).card ≤ k+1) ∧
        (∀ u v, (G i).Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
        ∀ v, (T.induce {t | v ∈ bag t}).Connected) →
    ∃ s : ℕ ↪o ℕ, ∀ i, ∃ B : X (s i) → Set (X (s (i+1))), (∀ v, ((G (s (i+1))).induce (B v)).Connected) ∧
      (Pairwise fun u v => Disjoint (B u) (B v)) ∧
      (∀ u v, (G (s i)).Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, (G (s (i+1))).Adj x y) ∧
      ∀ v, v ∈ M (s i) → ∃ w ∈ B v, w ∈ M (s (i+1))

theorem main : H1 → H2 → OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_opg_seymours_self_minor_conjecture_R3_H3_R1_H1_R1_H1_R1
