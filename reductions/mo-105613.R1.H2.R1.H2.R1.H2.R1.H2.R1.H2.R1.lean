import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-!
The joint indegree/outdegree spectrum separates the three possible
incidence choices in a card when no two allowed types are adjacent in
the given triangular sense. A second independent obstruction is a gap
immediately below a non-singleton directed-twin fibre size; this includes
the all-twin subclass. These are completed broad reconstruction cases.
The remaining H2 has both an ambiguous joint-degree spectrum and no
such predecessor gap in its true-twin quotient.
-/
namespace OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_105613

def H1 : Prop :=
  ∀ (n : ℕ), 9 ≤ n → ∀ A B : Fin n → Fin n → Prop,
    WellFounded A → WellFounded B →
    (let d : Fin n → ℕ := fun x => Nat.card {u : Fin n // A u x}
      let e : Fin n → ℕ := fun x => Nat.card {u : Fin n // A x u}
      let s : ℕ → ℕ → Prop := fun i j => ∃ x, d x = i ∧ e x = j
      (∀ i j, (s i j → ¬ s (i+1) j ∧ ¬ s i (j+1)) ∧ (s (i+1) j → ¬ s i (j+1))) ∨
      (let c : Fin n → ℕ := fun x => Nat.card {y : Fin n // ∀ z, (A y z ↔ A x z) ∧ (A z y ↔ A z x)}
       ∃ x, 2 ≤ c x ∧ ∀ y, c x ≠ c y + 1)) → HaveSameDeck A B → Isomorphic A B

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
    ¬ (let d : Fin n → ℕ := fun x => Nat.card {u : Fin n // A u x}
      let e : Fin n → ℕ := fun x => Nat.card {u : Fin n // A x u}
      let s : ℕ → ℕ → Prop := fun i j => ∃ x, d x = i ∧ e x = j
      (∀ i j, (s i j → ¬ s (i+1) j ∧ ¬ s i (j+1)) ∧ (s (i+1) j → ¬ s i (j+1))) ∨
      (let c : Fin n → ℕ := fun x => Nat.card {y : Fin n // ∀ z, (A y z ↔ A x z) ∧ (A z y ↔ A z x)}
       ∃ x, 2 ≤ c x ∧ ∀ y, c x ≠ c y + 1)) → HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hi hr n hn h5 A B wa wb sa sb ia ib ca cb mixed iaa oaa deck
  by_cases hg : (let d : Fin n → ℕ := fun x => Nat.card {u : Fin n // A u x}
      let e : Fin n → ℕ := fun x => Nat.card {u : Fin n // A x u}
      let s : ℕ → ℕ → Prop := fun i j => ∃ x, d x = i ∧ e x = j
      (∀ i j, (s i j → ¬ s (i+1) j ∧ ¬ s i (j+1)) ∧ (s (i+1) j → ¬ s i (j+1))) ∨
      (let c : Fin n → ℕ := fun x => Nat.card {y : Fin n // ∀ z, (A y z ↔ A x z) ∧ (A z y ↔ A z x)}
       ∃ x, 2 ≤ c x ∧ ∀ y, c x ≠ c y + 1))
  · exact hi n (by omega) A B wa wb hg deck
  · exact hr n hn h5 A B wa wb sa sb ia ib ca cb mixed iaa oaa hg deck
end OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
