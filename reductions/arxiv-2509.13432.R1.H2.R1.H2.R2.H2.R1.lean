import OMAReductions.R_arxiv_2509_13432_R1_H2_R1_H2_R2

/-!
Refine H2 at n = 10.
-/

namespace OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R2_H2_R1

open OMA.S_arxiv_2509_13432
open Finset Equiv Function
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 10 → ∀ E : Fin n → Fin n → Prop,
    (∀ v, ¬ E v v) → (∀ x y, Relation.ReflTransGen E x y) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (∃ v u, E v u ∧ ¬ E u v) →
    (¬ ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y) →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ ∃ l : Fin n → ZMod k, ∀ x y, E x y → l y = l x + 1) →
    ∃ F : Fin 2 → Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      (let G := Subgroup.closure (Set.range F)
       let X := (F 0)⁻¹ * F 1
       (∃ r m : ℕ, 2 ≤ m ∧ ∃ s : Fin n → Fin r,
         (∀ (i : Fin m) x, s ((X ^ i.val) x) = s x) ∧
         (∀ x y, s y = s x → ∃! i : Fin m, (X ^ i.val) x = y) ∧
         ((∃ g : Fin r → Perm (Fin n), (∀ i, g i ∈ G) ∧
            (∀ y, Injective (fun i => s (g i y))) ∧
            1 ∈ Set.range g ∧ (F 0)⁻¹ ∈ Set.range g) ∨
          (∃ a b : ℕ, 2 ≤ b ∧ ∃ q : Fin n → Fin a, Surjective q ∧
            ∃ u v : Fin a → Fin r,
              (∀ x, u (q x) = s x) ∧ (∀ x, v (q x) = s ((F 0)⁻¹ x)) ∧
              (∀ i, Nat.card {y // u y = i} = b) ∧ (∀ i, Nat.card {y // v y = i} = b) ∧
              (∀ y, v y ≠ u y) ∧
              ∃ K : Subgroup (Perm (Fin a)),
                (alternatingGroup (Fin a) ≤ K ∨
                  (MulAction.IsPreprimitive K (Fin a) ∧ ∃ p ∈ K, Perm.IsThreeCycle p)) ∧
                (∀ p ∈ K, ∃ g ∈ G, ∀ x, q (g x) = p (q x))))) ∨
       (∃ k h : ℕ, 3 ≤ h ∧ ∃ e : Fin n ≃ Fin k × ZMod h,
         ∃ T : Fin k → Perm (Fin k), (1 : Perm (Fin k)) ∈ Set.range T ∧
          (∀ c, Bijective (fun i => T i c)) ∧
          (∀ i (v : Fin k → ZMod h), ∃ g ∈ G, ∀ x,
            e (g x) = (T i (e x).1,(e x).2 + v (e x).1)) ∧
          ∃ (π : Fin 3 → Perm (Fin k)) (δ : Fin 3 → Fin k → ZMod h),
            ∀ j x, e ((![1,F 0,F 1] : Fin 3 → Perm (Fin n)) j x) =
              (π j (e x).1,(e x).2 + δ j (e x).1)))

def H2 : Prop :=
  ∀ n : ℕ, 10 < n → ∀ E : Fin n → Fin n → Prop,
    (∀ v, ¬ E v v) → (∀ x y, Relation.ReflTransGen E x y) →
    vertexTransitive E → (∀ v, {u | E v u}.ncard = 2) →
    (∃ v u, E v u ∧ ¬ E u v) →
    (¬ ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y) →
    (¬ ∃ k : ℕ, 2 ≤ k ∧ ∃ l : Fin n → ZMod k, ∀ x y, E x y → l y = l x + 1) →
    ∃ F : Fin 2 → Perm (Fin n),
      (∀ v i, E v (F i v)) ∧ (∀ v u, E v u → ∃! i, F i v = u) ∧
      (let G := Subgroup.closure (Set.range F)
       let X := (F 0)⁻¹ * F 1
       (∃ r m : ℕ, 2 ≤ m ∧ ∃ s : Fin n → Fin r,
         (∀ (i : Fin m) x, s ((X ^ i.val) x) = s x) ∧
         (∀ x y, s y = s x → ∃! i : Fin m, (X ^ i.val) x = y) ∧
         ((∃ g : Fin r → Perm (Fin n), (∀ i, g i ∈ G) ∧
            (∀ y, Injective (fun i => s (g i y))) ∧
            1 ∈ Set.range g ∧ (F 0)⁻¹ ∈ Set.range g) ∨
          (∃ a b : ℕ, 2 ≤ b ∧ ∃ q : Fin n → Fin a, Surjective q ∧
            ∃ u v : Fin a → Fin r,
              (∀ x, u (q x) = s x) ∧ (∀ x, v (q x) = s ((F 0)⁻¹ x)) ∧
              (∀ i, Nat.card {y // u y = i} = b) ∧ (∀ i, Nat.card {y // v y = i} = b) ∧
              (∀ y, v y ≠ u y) ∧
              ∃ K : Subgroup (Perm (Fin a)),
                (alternatingGroup (Fin a) ≤ K ∨
                  (MulAction.IsPreprimitive K (Fin a) ∧ ∃ p ∈ K, Perm.IsThreeCycle p)) ∧
                (∀ p ∈ K, ∃ g ∈ G, ∀ x, q (g x) = p (q x))))) ∨
       (∃ k h : ℕ, 3 ≤ h ∧ ∃ e : Fin n ≃ Fin k × ZMod h,
         ∃ T : Fin k → Perm (Fin k), (1 : Perm (Fin k)) ∈ Set.range T ∧
          (∀ c, Bijective (fun i => T i c)) ∧
          (∀ i (v : Fin k → ZMod h), ∃ g ∈ G, ∀ x,
            e (g x) = (T i (e x).1,(e x).2 + v (e x).1)) ∧
          ∃ (π : Fin 3 → Perm (Fin k)) (δ : Fin 3 → Fin k → ZMod h),
            ∀ j x, e ((![1,F 0,F 1] : Fin 3 → Perm (Fin n)) j x) =
              (π j (e x).1,(e x).2 + δ j (e x).1)))

theorem main : H1 → H2 → OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 10
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2509_13432_R1_H2_R1_H2_R2_H2_R1
