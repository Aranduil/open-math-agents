import OMAReductions.R_Erdos64_erdos_64_R1_H1_R3

-- Reduction Erdos64.erdos_64.R1.H1.R3.H2.R2 of step Erdos64.erdos_64.R1.H1.R3.H2
-- Credit: @Gonhog-Creator

/-!
Case split on the vertex count of the dyadic-cycle claim for
separated cubic graphs: every cubic graph on Fin n satisfying the
A-B-D omission bound has a cycle of length 2^k, k >= 2. H1
covers n <= 10, where only a handful of cubic graphs exist and
each instance is a decidable finite check. H2 is the open cubic
Erdos-Gyarfas tail; prior notes confirm the premise is not
vacuous for girth-five cubic graphs.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R2

/-- Small graphs n <= 10: finitely many decidable instances. -/
def H1 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    n ≤ 10 → Nonempty (Fin n) → (∀ v, K.degree v = 3) →
    (∀ A B D : Finset (Fin n), Disjoint A B → Disjoint A D → Disjoint B D →
      6 ≤ A.card + B.card + D.card → Even (A.card + B.card + D.card) →
      (∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v) → (∀ u ∈ B, ∀ v ∈ B, ¬ K.Adj u v) →
      (∀ u ∈ A, ∀ v, K.Adj u v → v ∈ B ∪ D) →
      (∀ u ∈ B, ∀ v, K.Adj u v → v ∈ A ∪ D) → 4 ≤ D.card) →
    ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

/-- The open cubic Erdos-Gyarfas tail n > 10. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : SimpleGraph (Fin n)) [DecidableRel K.Adj],
    10 < n → Nonempty (Fin n) → (∀ v, K.degree v = 3) →
    (∀ A B D : Finset (Fin n), Disjoint A B → Disjoint A D → Disjoint B D →
      6 ≤ A.card + B.card + D.card → Even (A.card + B.card + D.card) →
      (∀ u ∈ A, ∀ v ∈ A, ¬ K.Adj u v) → (∀ u ∈ B, ∀ v ∈ B, ¬ K.Adj u v) →
      (∀ u ∈ A, ∀ v, K.Adj u v → v ∈ B ∪ D) →
      (∀ u ∈ B, ∀ v, K.Adj u v → v ∈ A ∪ D) → 4 ≤ D.card) →
    ∃ (k : ℕ) (v : Fin n) (w : K.Walk v v), 2 ≤ k ∧ w.IsCycle ∧ w.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R3.H2 := by
  intro h1 h2 n K hdec hne hdeg hsep
  by_cases hb : n ≤ 10
  · exact h1 n K hb hne hdeg hsep
  · exact h2 n K (by omega) hne hdeg hsep

end OMA.R_Erdos64_erdos_64_R1_H1_R3_H2_R2
