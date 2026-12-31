-- corrects: arxiv-2607.27500
import Mathlib

/-!
Quillen's conjecture in its rational homology form at p = 2.
Source: https://arxiv.org/abs/2607.27500
Scope: https://lefttosolve.com/p/arxiv-2607.27500
Formalization: AI-generated

Chains are indexed by their number of vertices, so index n represents
degree n − 1. The unique empty simplex supplies the augmentation term.
-/

namespace OMA.S_arxiv_2607_27500_c2

/-- Nontrivial elementary abelian p-subgroups, ordered by inclusion. -/
abbrev Vertex (p : ℕ) (G : Type) [Group G] :=
  {E : Subgroup G // E ≠ ⊥ ∧
    (∀ x y : E, x * y = y * x) ∧ (∀ x : E, x ^ p = 1)}

abbrev Simplex (G : Type) [Group G] (n : ℕ) :=
  {σ : Fin n → Vertex 2 G // StrictMono σ}

abbrev Chain (G : Type) [Group G] (n : ℕ) := Simplex G n → ℚ

open Classical in
/-- The coefficient of a face is obtained by signed deletion of a vertex.
At n = 0 this sums the coefficients of all singletons. -/
noncomputable def boundary (G : Type) [Group G] [Finite G] (n : ℕ)
    (z : Chain G (n + 1)) : Chain G n :=
  letI : Finite (Subgroup G) :=
    Finite.of_injective (fun E : Subgroup G => (E : Set G)) SetLike.coe_injective
  letI := Fintype.ofFinite (Simplex G (n + 1))
  fun τ => ∑ σ : Simplex G (n + 1), z σ *
    ∑ i : Fin (n + 1),
      if ∀ j : Fin n, σ.val (i.succAbove j) = τ.val j then (-1 : ℚ) ^ i.val else 0

def IsCycle (G : Type) [Group G] [Finite G] : (n : ℕ) → Chain G n → Prop
  | 0, _ => True
  | n + 1, z => boundary G n z = 0

/-- If the 2-core is trivial, some augmented rational cycle is not a boundary. -/
theorem main :
    ∀ (G : Type) [Group G] [Finite G],
      (¬ ∃ P : Subgroup G, P ≠ ⊥ ∧ P.Normal ∧ IsPGroup 2 P) →
        ∃ (n : ℕ) (z : Chain G n), IsCycle G n z ∧
          ∀ b : Chain G (n + 1), boundary G n b ≠ z := by
  sorry

end OMA.S_arxiv_2607_27500_c2
