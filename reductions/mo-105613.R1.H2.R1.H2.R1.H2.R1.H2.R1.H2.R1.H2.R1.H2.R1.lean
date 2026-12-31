import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Acyclic
/-!
The bipartite graph of possible joint-degree changes of a deletion card
has a leaf-elimination ordering, i.e. is a forest. Such a forest has
unique transport counts from its margins. On a recognizable deleted
vertex with partial-twin card fibres, transport and twin permutations
reconstruct the DAG. No separation of the full joint degree spectrum
in either axial direction is needed.
-/
namespace OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.S_mo_105613

def H1 : Prop :=
  ∀ (n : ℕ), 9 ≤ n → ∀ A B : Fin n → Fin n → Prop,
    let i := fun (R : Fin n → Fin n → Prop) x => Nat.card {u // R u x}
    let o := fun R => i (Function.swap R)
    let d := fun (R : Fin n → Fin n → Prop) a x => Nat.card {u // u ≠ a ∧ R u x}
    let e := fun R => d (Function.swap R)
    let p := fun R x => (i R x,o R x)
    let q := fun R a x => (d R a x,e R a x)
    let s := fun k => ∃ v, p A v = k
    let f := fun R a x y => x ≠ a ∧ y ≠ a ∧ q R a x = q R a y
    let t := fun (R : Fin n → Fin n → Prop) a x y => ∀ z, z ≠ a → (R x z ↔ R y z) ∧ (R z x ↔ R z y)
    let G := fun a => SimpleGraph.fromRel (fun (u v : (ℕ × ℕ) ⊕ (ℕ × ℕ)) => match u,v with
      | .inl k,.inr l => (∃ x, x ≠ a ∧ q A a x = k) ∧ s l ∧ (l=k ∨ l=(k.1+1,k.2) ∨ l=(k.1,k.2+1))
      | _,_ => False)
    WellFounded A → WellFounded B →
    (∃ a, (∀ x, i A x + o A x = i A a + o A a → p A x = p A a) ∧
      (∀ x y, f A a x y → p A x ≠ p A y → t A a x y) ∧
      (G a).IsAcyclic) → HaveSameDeck A B → Isomorphic A B

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ A B : Fin n → Fin n → Prop,
    let i := fun (R : Fin n → Fin n → Prop) x => Nat.card {u // R u x}
    let o := fun R => i (Function.swap R)
    let d := fun (R : Fin n → Fin n → Prop) a x => Nat.card {u // u ≠ a ∧ R u x}
    let e := fun R => d (Function.swap R)
    let p := fun R x => (i R x,o R x)
    let q := fun R a x => (d R a x,e R a x)
    let s := fun k => ∃ v, p A v = k
    let f := fun R a x y => x ≠ a ∧ y ≠ a ∧ q R a x = q R a y
    let t := fun (R : Fin n → Fin n → Prop) a x y => ∀ z, z ≠ a → (R x z ↔ R y z) ∧ (R z x ↔ R z y)
    let G := fun a => SimpleGraph.fromRel (fun (u v : (ℕ × ℕ) ⊕ (ℕ × ℕ)) => match u,v with
      | .inl k,.inr l => (∃ x, x ≠ a ∧ q A a x = k) ∧ s l ∧ (l=k ∨ l=(k.1+1,k.2) ∨ l=(k.1,k.2+1))
      | _,_ => False)
    WellFounded A → WellFounded B →
    (∀ R, R = A ∨ R = B →
      (∃ x y z, R x y ∧ R y z ∧ ¬ R x z) ∧ (∀ v, ∃ w, R v w ∨ R w v) ∧
      ¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ R u w ∧ ¬ R w u) → (let t0 := fun v => i A v + o A v
      ∃ x y u v : Fin n, x ≠ y ∧ u ≠ v ∧ t0 x = t0 u ∧ t0 y = t0 v ∧ (A x y ∨ A y x) ∧ ¬ (A u v ∨ A v u)) →
    (∃ x y, i A x = i A y + 1) → (∃ x y, o A x = o A y + 1) →
    ¬ (let c : Fin n → ℕ := fun x => Nat.card {y : Fin n // ∀ z, (A y z ↔ A x z) ∧ (A z y ↔ A z x)}
      ∃ x, 2 ≤ c x ∧ ∀ y, c x ≠ c y + 1) → ¬ ((∃ a : Fin n, ∀ x : Fin n, x ≠ a →
      let (k,l) := q A a x
      (s (k,l) → ¬ s (k+1,l) ∧ ¬ s (k,l+1)) ∧ (s (k+1,l) → ¬ s (k,l+1))) ∨ (∃ (b : Bool) (a : Fin n),
      let R : Fin n → Fin n → Prop := fun x y => if b then A x y else A y x
      i R a = 0 ∧ ((∀ x, R a x → d R a x ≠ 0) ∨ (∀ x, i R x + o R x = o R a → i R x ≠ 0 →
        ∃ k, o R x < k ∧ k ≤ o R a ∧ ∀ y, o R y ≠ k)) ∧
      ((∀ x y, f R a x y → (R a x ↔ R a y)) ∨ (∀ x y, f R a x y → t R a x y)))) → ¬ (∃ a, (∀ x, i A x + o A x = i A a + o A a → p A x = p A a) ∧
      (∀ x y, f A a x y → p A x ≠ p A y → t A a x y) ∧
      (G a).IsAcyclic) → HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hi hr n hn h5 A B wa wb sa sb ia ib ca cb mixed iaa oaa ng ns deck
  by_cases hg : (let i := fun (R : Fin n → Fin n → Prop) x => Nat.card {u // R u x}
    let o := fun R => i (Function.swap R)
    let d := fun (R : Fin n → Fin n → Prop) a x => Nat.card {u // u ≠ a ∧ R u x}
    let e := fun R => d (Function.swap R)
    let p := fun R x => (i R x,o R x)
    let q := fun R a x => (d R a x,e R a x)
    let s := fun k => ∃ v, p A v = k
    let f := fun R a x y => x ≠ a ∧ y ≠ a ∧ q R a x = q R a y
    let t := fun (R : Fin n → Fin n → Prop) a x y => ∀ z, z ≠ a → (R x z ↔ R y z) ∧ (R z x ↔ R z y)
    let G := fun a => SimpleGraph.fromRel (fun (u v : (ℕ × ℕ) ⊕ (ℕ × ℕ)) => match u,v with
      | .inl k,.inr l => (∃ x, x ≠ a ∧ q A a x = k) ∧ s l ∧ (l=k ∨ l=(k.1+1,k.2) ∨ l=(k.1,k.2+1))
      | _,_ => False)
    (∃ a, (∀ x, i A x + o A x = i A a + o A a → p A x = p A a) ∧
      (∀ x y, f A a x y → p A x ≠ p A y → t A a x y) ∧
      (G a).IsAcyclic))
  · exact hi n (by omega) A B wa wb hg deck
  · have hs : (∀ R, R = A ∨ R = B →
      (∃ x y z, R x y ∧ R y z ∧ ¬ R x z) ∧ (∀ v, ∃ w, R v w ∨ R w v) ∧
      ¬ ∃ S : Set (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ u ∈ S, ∀ w ∉ S, ¬ R u w ∧ ¬ R w u) := by
      intro R hR
      rcases hR with h|h
      · subst R; exact ⟨sa,ia,ca⟩
      · subst R; exact ⟨sb,ib,cb⟩
    apply hr n hn A B wa wb hs mixed iaa oaa ng _ hg deck
    rintro (h|⟨b,a,ha,hk,ht⟩)
    · apply ns;left; simpa only [Prod.mk.injEq] using h
    · apply ns; right; refine ⟨b,a,ha,hk,?_⟩
      rcases ht with h|h
      · left; intro x y hx hy hd he; exact h x y ⟨hx,hy,Prod.ext hd he⟩
      · right; intro x y hx hy hd he; exact h x y ⟨hx,hy,Prod.ext hd he⟩
end OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
