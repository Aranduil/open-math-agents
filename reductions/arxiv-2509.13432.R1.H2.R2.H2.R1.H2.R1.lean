import OMAReductions.R_arxiv_2509_13432_R1_H2_R2_H2_R1

/-!
Refine H2 at n = 10.
-/

namespace OMA.R_arxiv_2509_13432_R1_H2_R2_H2_R1_H2_R1

open OMA.S_arxiv_2509_13432

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 10 → ∀ E : Fin n → Fin n → Prop,
    (∀ x, ¬ E x x) → (∀ x y, Relation.ReflTransGen E x y) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (¬ ∃ (m k : ℕ), 2 ≤ m ∧ 0 < k ∧
      ∃ e : Fin n ≃ ZMod m × (ZMod k → ZMod 2),
        ∀ v u, E v u ↔
          (e u).1 = (e v).1 + 1 ∧
            ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) →
    (∀ x y, E x y → ¬ E y x) →
    (Odd n → ∀ p k : ℕ, p.Prime → n ≠ p^k) →
    (∀ G : Subgroup (Equiv.Perm (Fin n)),
      (∀ g : G, ∀ x y, E x y ↔ E (g.val x) (g.val y)) →
      (∀ x y, ∃ g : G, g.val x=y) →
      (∀ x y u v, E x y → E u v → ∃ g : G, g.val x = u ∧ g.val y = v) ∧
      (Odd n → ¬ Group.IsSolvable G) ∧
      (∀ H : Subgroup G, Odd (Nat.card H) → ¬ Nat.Coprime n H.index)) →
    (¬ ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ (A : Type) (I : AddCommGroup A), letI := I
      ∃ (e : Fin n ≃ A) (f g : A ≃+ A) (a b : A),
        (∀ t, e.symm.permCongr (Equiv.addRight t) ∈ Subgroup.closure (Set.range F)) ∧
        (∀ x, e (F 0 x) = f (e x) + a) ∧
        (∀ x, e (F 1 x) = g (e x) + b) ∧
        (f = g ∨ Disjoint (Set.range fun x : A => f x + a - x)
          (Set.range fun x : A => g x + b - x))) →
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧
      (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
        ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

def H2 : Prop :=
  ∀ n : ℕ, 10 < n → ∀ E : Fin n → Fin n → Prop,
    (∀ x, ¬ E x x) → (∀ x y, Relation.ReflTransGen E x y) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (¬ ∃ (m k : ℕ), 2 ≤ m ∧ 0 < k ∧
      ∃ e : Fin n ≃ ZMod m × (ZMod k → ZMod 2),
        ∀ v u, E v u ↔
          (e u).1 = (e v).1 + 1 ∧
            ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) →
    (∀ x y, E x y → ¬ E y x) →
    (Odd n → ∀ p k : ℕ, p.Prime → n ≠ p^k) →
    (∀ G : Subgroup (Equiv.Perm (Fin n)),
      (∀ g : G, ∀ x y, E x y ↔ E (g.val x) (g.val y)) →
      (∀ x y, ∃ g : G, g.val x=y) →
      (∀ x y u v, E x y → E u v → ∃ g : G, g.val x = u ∧ g.val y = v) ∧
      (Odd n → ¬ Group.IsSolvable G) ∧
      (∀ H : Subgroup G, Odd (Nat.card H) → ¬ Nat.Coprime n H.index)) →
    (¬ ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ (A : Type) (I : AddCommGroup A), letI := I
      ∃ (e : Fin n ≃ A) (f g : A ≃+ A) (a b : A),
        (∀ t, e.symm.permCongr (Equiv.addRight t) ∈ Subgroup.closure (Set.range F)) ∧
        (∀ x, e (F 0 x) = f (e x) + a) ∧
        (∀ x, e (F 1 x) = g (e x) + b) ∧
        (f = g ∨ Disjoint (Set.range fun x : A => f x + a - x)
          (Set.range fun x : A => g x + b - x))) →
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, E v (F i v)) ∧
      (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
        ∀ v u, ∃! w, w ∈ W ∧ endpoint F w v = u

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 10
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2509_13432_R1_H2_R2_H2_R1_H2_R1
