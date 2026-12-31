import OMAReductions.R_mo_164335_R1_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_mo_164335_R1_H2_R1_H1_R1

open CategoryTheory
open Classical
open scoped DirectSum
open ProfiniteGrp.ProfiniteCompletion in

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 150 → 2 ≤ n → n + 2 ≤ m → ∀ (G : Type) [Group G] (s : Fin m → G),
    Subgroup.closure (Set.range s) = ⊤ → Group.ResiduallyFinite G →
    (¬ ∃ t : Fin (n + 1) → G, Subgroup.closure (Set.range t) = ⊤) →
    Nonempty (ProfiniteGrp.profiniteCompletion.obj (GrpCat.of G) ≅
      ProfiniteGrp.profiniteCompletion.obj (GrpCat.of (FreeGroup (Fin n)))) →
    ∃ f : G →* FreeGroup (Fin n), Function.Surjective f

def H2 : Prop :=
  ∀ m n : ℕ, 150 < m → m ≤ 300 → 2 ≤ n → n + 2 ≤ m → ∀ (G : Type) [Group G] (s : Fin m → G),
    Subgroup.closure (Set.range s) = ⊤ → Group.ResiduallyFinite G →
    (¬ ∃ t : Fin (n + 1) → G, Subgroup.closure (Set.range t) = ⊤) →
    Nonempty (ProfiniteGrp.profiniteCompletion.obj (GrpCat.of G) ≅
      ProfiniteGrp.profiniteCompletion.obj (GrpCat.of (FreeGroup (Fin n)))) →
    ∃ f : G →* FreeGroup (Fin n), Function.Surjective f

theorem main : H1 → H2 → OMA.R_mo_164335_R1_H2_R1.H1 := by
  intro h1 h2 m n hhi
  by_cases h : m ≤ 150
  · exact h1 m n h
  · exact h2 m n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_164335_R1_H2_R1_H1_R1
