import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R2

/-!
Refine H1 at n = 10.
-/

namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R2_H1_R1

open OMA.S_arxiv_2509_13432
open Finset Equiv Function
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 10 → ∀ E : Fin n → Fin n → Prop,
    (∀ v, ¬ E v v) → (∀ x y, Relation.ReflTransGen E x y) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (¬ ∃ m k : ℕ, 2 ≤ m ∧ 0 < k ∧ ∃ e : Fin n ≃ ZMod m × (ZMod k → ZMod 2),
      ∀ v u, E v u ↔ (e u).1 = (e v).1 + 1 ∧
        ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) →
    (∃ v u, E v u ∧ ¬ E u v) →
    (¬ ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y) →
    (∃ k : ℕ, 2 ≤ k ∧ ∃ l : Fin n → ZMod k, ∀ x y, E x y → l y = l x + 1) →
    ∃ F : Fin 2 → Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ d r m : ℕ, 2 ≤ d ∧ 0 < r ∧ 2 ≤ m ∧
      ∃ s : Fin n → ZMod d × Fin r,
        (∀ x, (s (F 0 x)).1 = (s x).1 + 1) ∧
        (let X := (F 0)⁻¹ * F 1
         (∀ (i : Fin m) x, s ((X ^ i.val) x) = s x) ∧
         (∀ x y, s y = s x → ∃! i : Fin m, (X ^ i.val) x = y) ∧
         ∃ g : Fin r → Perm (Fin n),
           (∀ i, g i ∈ Subgroup.closure (Set.range F)) ∧
           (∀ i y, (s (g i y)).1 = (s y).1) ∧
           ∀ y, Injective (fun i => (s (g i y)).2))

def H2 : Prop :=
  ∀ n : ℕ, 10 < n → ∀ E : Fin n → Fin n → Prop,
    (∀ v, ¬ E v v) → (∀ x y, Relation.ReflTransGen E x y) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (¬ ∃ m k : ℕ, 2 ≤ m ∧ 0 < k ∧ ∃ e : Fin n ≃ ZMod m × (ZMod k → ZMod 2),
      ∀ v u, E v u ↔ (e u).1 = (e v).1 + 1 ∧
        ∀ i : ZMod k, i ≠ 0 → (e u).2 i = (e v).2 (i+1)) →
    (∃ v u, E v u ∧ ¬ E u v) →
    (¬ ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y) →
    (∃ k : ℕ, 2 ≤ k ∧ ∃ l : Fin n → ZMod k, ∀ x y, E x y → l y = l x + 1) →
    ∃ F : Fin 2 → Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      ∃ d r m : ℕ, 2 ≤ d ∧ 0 < r ∧ 2 ≤ m ∧
      ∃ s : Fin n → ZMod d × Fin r,
        (∀ x, (s (F 0 x)).1 = (s x).1 + 1) ∧
        (let X := (F 0)⁻¹ * F 1
         (∀ (i : Fin m) x, s ((X ^ i.val) x) = s x) ∧
         (∀ x y, s y = s x → ∃! i : Fin m, (X ^ i.val) x = y) ∧
         ∃ g : Fin r → Perm (Fin n),
           (∀ i, g i ∈ Subgroup.closure (Set.range F)) ∧
           (∀ i y, (s (g i y)).1 = (s y).1) ∧
           ∀ y, Injective (fun i => (s (g i y)).2))

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 10
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R2_H1_R1
