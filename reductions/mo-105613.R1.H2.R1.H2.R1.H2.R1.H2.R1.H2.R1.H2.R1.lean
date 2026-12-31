import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
/-!
Reconstruction from a locally uniquely decodable card, or from a recognized
source/sink with uniform or twin-fibre neighbour marks. A single card's
triangular spectrum can be separated despite global ambiguity. The previous
true-twin fibre size obstruction remains absent in H2; previous global
separation exclusion is subsumed by the stronger local-card exclusion.
The other parent structural assumptions are retained.
-/
namespace OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_105613

def H1 : Prop :=
  ∀ (n : ℕ), 9 ≤ n → ∀ A B : Fin n → Fin n → Prop,
    WellFounded A → WellFounded B →
    ((let s : ℕ → ℕ → Prop := fun i j => ∃ v : Fin n, Nat.card {u : Fin n // A u v} = i ∧ Nat.card {u : Fin n // A v u} = j
      ∃ a : Fin n, ∀ x : Fin n, x ≠ a →
        let i := Nat.card {u : Fin n // u ≠ a ∧ A u x}
        let j := Nat.card {u : Fin n // u ≠ a ∧ A x u}
        (s i j → ¬ s (i+1) j ∧ ¬ s i (j+1)) ∧ (s (i+1) j → ¬ s i (j+1))) ∨ (∃ b : Bool, ∃ a : Fin n,
      let R : Fin n → Fin n → Prop := fun x y => if b then A x y else A y x
      let i := fun x => Nat.card {u : Fin n // R u x}
      let o := fun x => Nat.card {u : Fin n // R x u}
      let d := fun x => Nat.card {u : Fin n // u ≠ a ∧ R u x}
      let e := fun x => Nat.card {u : Fin n // u ≠ a ∧ R x u}
      i a = 0 ∧
      ((∀ x, R a x → d x ≠ 0) ∨ (∀ x, i x + o x = o a → i x ≠ 0 →
        ∃ k, o x < k ∧ k ≤ o a ∧ ∀ y, o y ≠ k)) ∧
      ((∀ x y, x ≠ a → y ≠ a → d x = d y → e x = e y → (R a x ↔ R a y)) ∨
       (∀ x y, x ≠ a → y ≠ a → d x = d y → e x = e y →
         ∀ z, z ≠ a → (R x z ↔ R y z) ∧ (R z x ↔ R z y))))) → HaveSameDeck A B → Isomorphic A B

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
    ¬ (let c : Fin n → ℕ := fun x => Nat.card {y : Fin n // ∀ z, (A y z ↔ A x z) ∧ (A z y ↔ A z x)}
      ∃ x, 2 ≤ c x ∧ ∀ y, c x ≠ c y + 1) →
    ¬ ((let s : ℕ → ℕ → Prop := fun i j => ∃ v : Fin n, Nat.card {u : Fin n // A u v} = i ∧ Nat.card {u : Fin n // A v u} = j
      ∃ a : Fin n, ∀ x : Fin n, x ≠ a →
        let i := Nat.card {u : Fin n // u ≠ a ∧ A u x}
        let j := Nat.card {u : Fin n // u ≠ a ∧ A x u}
        (s i j → ¬ s (i+1) j ∧ ¬ s i (j+1)) ∧ (s (i+1) j → ¬ s i (j+1))) ∨ (∃ b : Bool, ∃ a : Fin n,
      let R : Fin n → Fin n → Prop := fun x y => if b then A x y else A y x
      let i := fun x => Nat.card {u : Fin n // R u x}
      let o := fun x => Nat.card {u : Fin n // R x u}
      let d := fun x => Nat.card {u : Fin n // u ≠ a ∧ R u x}
      let e := fun x => Nat.card {u : Fin n // u ≠ a ∧ R x u}
      i a = 0 ∧
      ((∀ x, R a x → d x ≠ 0) ∨ (∀ x, i x + o x = o a → i x ≠ 0 →
        ∃ k, o x < k ∧ k ≤ o a ∧ ∀ y, o y ≠ k)) ∧
      ((∀ x y, x ≠ a → y ≠ a → d x = d y → e x = e y → (R a x ↔ R a y)) ∨
       (∀ x y, x ≠ a → y ≠ a → d x = d y → e x = e y →
         ∀ z, z ≠ a → (R x z ↔ R y z) ∧ (R z x ↔ R z y))))) → HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hi hr n hn h5 A B wa wb sa sb ia ib ca cb mixed iaa oaa notgap deck
  by_cases hg : ((let s : ℕ → ℕ → Prop := fun i j => ∃ v : Fin n, Nat.card {u : Fin n // A u v} = i ∧ Nat.card {u : Fin n // A v u} = j
      ∃ a : Fin n, ∀ x : Fin n, x ≠ a →
        let i := Nat.card {u : Fin n // u ≠ a ∧ A u x}
        let j := Nat.card {u : Fin n // u ≠ a ∧ A x u}
        (s i j → ¬ s (i+1) j ∧ ¬ s i (j+1)) ∧ (s (i+1) j → ¬ s i (j+1))) ∨ (∃ b : Bool, ∃ a : Fin n,
      let R : Fin n → Fin n → Prop := fun x y => if b then A x y else A y x
      let i := fun x => Nat.card {u : Fin n // R u x}
      let o := fun x => Nat.card {u : Fin n // R x u}
      let d := fun x => Nat.card {u : Fin n // u ≠ a ∧ R u x}
      let e := fun x => Nat.card {u : Fin n // u ≠ a ∧ R x u}
      i a = 0 ∧
      ((∀ x, R a x → d x ≠ 0) ∨ (∀ x, i x + o x = o a → i x ≠ 0 →
        ∃ k, o x < k ∧ k ≤ o a ∧ ∀ y, o y ≠ k)) ∧
      ((∀ x y, x ≠ a → y ≠ a → d x = d y → e x = e y → (R a x ↔ R a y)) ∨
       (∀ x y, x ≠ a → y ≠ a → d x = d y → e x = e y →
         ∀ z, z ≠ a → (R x z ↔ R y z) ∧ (R z x ↔ R z y)))))
  · exact hi n (by omega) A B wa wb hg deck
  · have ng : ¬ (let c : Fin n → ℕ := fun x => Nat.card {y : Fin n // ∀ z, (A y z ↔ A x z) ∧ (A z y ↔ A z x)}
      ∃ x, 2 ≤ c x ∧ ∀ y, c x ≠ c y + 1) := fun h=>notgap (Or.inr h)
    exact hr n hn h5 A B wa wb sa sb ia ib ca cb mixed iaa oaa ng hg deck
end OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
