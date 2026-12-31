import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1
/-!
A degree-based reconstruction for arbitrary orders at least five. A missing
vertex's outgoing arcs are visible in its card if the indegree spectrum
contains no consecutive integers. The score "card arcs + recovered outgoing
arcs" recognizes source deletions; reversing all arcs yields the dual result.
Consequently any remaining counterexample has consecutive indegrees AND
consecutive outdegrees, in addition to the pre-existing mixed block.
-/
namespace OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_105613

/-- No connectivity, mixed-block, or missing shortcut is needed here. -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ A B : Fin n → Fin n → Prop,
    WellFounded A → WellFounded B →
    ((∀ x y : Fin n, Nat.card {u : Fin n // A u x} ≠ Nat.card {u : Fin n // A u y} + 1) ∨
     (∀ x y : Fin n, Nat.card {u : Fin n // A x u} ≠ Nat.card {u : Fin n // A y u} + 1)) →
    HaveSameDeck A B → Isomorphic A B

/-- Both degree spectra have consecutive members, not necessarily at
the same two vertices, in the mixed block problem. -/
def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∃ x y z, A x y ∧ A y z ∧ ¬ A x z) → (∃ x y z, B x y ∧ B y z ∧ ¬ B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ A u w ∧ ¬ A w u) →
    (¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ B u w ∧ ¬ B w u) →
    (let d : Fin n → ℕ := fun v =>
      Nat.card {u : Fin n // A u v} + Nat.card {u : Fin n // A v u}
    ∃ x y u v : Fin n, x ≠ y ∧ u ≠ v ∧ d x = d u ∧ d y = d v ∧
      (A x y ∨ A y x) ∧ ¬ (A u v ∨ A v u)) →
    (∃ x y : Fin n, Nat.card {u : Fin n // A u x} = Nat.card {u : Fin n // A u y} + 1) →
    (∃ x y : Fin n, Nat.card {u : Fin n // A x u} = Nat.card {u : Fin n // A y u} + 1) →
    HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hi hr n hn h5 A B wa wb sa sb ia ib ca cb mixed deck
  by_cases a : ∀ x y : Fin n, Nat.card {u : Fin n // A u x} ≠ Nat.card {u : Fin n // A u y} + 1
  · exact hi n h5 A B wa wb (Or.inl a) deck
  by_cases b : ∀ x y : Fin n, Nat.card {u : Fin n // A x u} ≠ Nat.card {u : Fin n // A y u} + 1
  · exact hi n h5 A B wa wb (Or.inr b) deck
  simp only [not_forall, ne_eq, not_not] at a b
  exact hr n hn h5 A B wa wb sa sb ia ib ca cb mixed a b deck

end OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1
