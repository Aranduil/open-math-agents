import OMAReductions.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H3 at n = 150.
-/

namespace OMA.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

open SimpleGraph
open OMA.R_wp_1_factorization_conjecture_R1 (coloring_of_pair)

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 150 → 4 ≤ n → ((Odd n ∧ k = n) ∨ (Even n ∧ k = n - 1)) →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.Connected → ¬ G.Colorable 2 →
      ¬ (∃ A : Finset (Fin (2 * n)), ∃ σ : Equiv.Perm (Fin (2 * n)),
          (∀ x, σ (σ x) = x) ∧ (∀ x, x ∈ A ↔ σ x ∉ A) ∧
          (∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) ∧
          (∀ x, G.Adj x (σ x)) ∧ (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y = σ x)) →
      ¬ (∃ (A : Type) (_ : AddCommGroup A) (e : Fin (2 * n) ≃ A),
          ∀ (a : A) (x y : Fin (2 * n)),
            G.Adj (e.symm (e x + a)) (e.symm (e y + a)) ↔ G.Adj x y) →
      ¬ (Even n ∧ k = n - 1 ∧ ∃ A : Finset (Fin (2 * n)), A.card = n ∧
        ∀ x, ((G.neighborFinset x).filter (fun y => ¬ (x ∈ A ↔ y ∈ A))).card ≤ 1) →
      Nonempty (G.lineGraph.Coloring (Fin k))

def H2 : Prop :=
  ∀ n k : ℕ, 150 < n → n ≤ 300 → 4 ≤ n → ((Odd n ∧ k = n) ∨ (Even n ∧ k = n - 1)) →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree k → G.Connected → ¬ G.Colorable 2 →
      ¬ (∃ A : Finset (Fin (2 * n)), ∃ σ : Equiv.Perm (Fin (2 * n)),
          (∀ x, σ (σ x) = x) ∧ (∀ x, x ∈ A ↔ σ x ∉ A) ∧
          (∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) ∧
          (∀ x, G.Adj x (σ x)) ∧ (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y = σ x)) →
      ¬ (∃ (A : Type) (_ : AddCommGroup A) (e : Fin (2 * n) ≃ A),
          ∀ (a : A) (x y : Fin (2 * n)),
            G.Adj (e.symm (e x + a)) (e.symm (e y + a)) ↔ G.Adj x y) →
      ¬ (Even n ∧ k = n - 1 ∧ ∃ A : Finset (Fin (2 * n)), A.card = n ∧
        ∀ x, ((G.neighborFinset x).filter (fun y => ¬ (x ∈ A ↔ y ∈ A))).card ≤ 1) →
      Nonempty (G.lineGraph.Coloring (Fin k))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 150
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
