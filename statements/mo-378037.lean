import Mathlib

/-!
# A bounded-parameter list of maximal abelian collineation groups

Source: https://mathoverflow.net/questions/378037 (Sean Eberhard)
Credit: @asternberg

Here is one list, possibly with repeats, for any finite field K. Use
H = Gal(K) over the prime field and φ the entrywise action on PGL.
In fact any action of a finite cyclic group works. A record needs only
one semilinear element t and at most eight invertible 3 by 3 matrices.

1. Add the identity to the matrices. Require projective pairwise
   commutation and commutation of their projective images with t.
2. In their K-linear span take every invertible matrix whose projective
   image commutes with t and with the supplied projective matrices.
3. Generate from these projective images together with t. Retain the
   row if every collineation commuting with these generators belongs to
   the generated group.

This lists subgroups themselves, so conjugacy representatives can also
be obtained by removing duplicates under conjugation. It needs no list
of subgroups as input. The linear slice in step 2 is important. The
matrices being supplied need not generate the linear part as a group.
-/

namespace OMA.S_mo_378037
open scoped MatrixGroups
open Matrix
noncomputable section

abbrev Mat (K : Type) := Matrix (Fin 3) (Fin 3) K
abbrev L (K : Type) [Field K] := GL (Fin 3) K
abbrev P (K : Type) [Field K] := PGL(Fin 3,K)
variable {K H : Type} [Field K] [Group H] (φ : H →* MulAut (P K))
abbrev G := SemidirectProduct (P K) H φ

def image : L K →* G φ := SemidirectProduct.inl.comp ProjGenLinGroup.mk
def mat (x : L K) : Mat K := x.val

def valid (t : G φ) (B : Finset (L K)) :=
  1 ∈ B ∧ B.card ≤ 9 ∧
  (∀ a ∈ B, Commute t (image φ a)) ∧
  ∀ a ∈ B, ∀ b ∈ B, Commute (image φ a) (image φ b)

def slice (t : G φ) (B : Finset (L K)) : Set (G φ) :=
  {g | ∃ x : L K, image φ x = g ∧ mat x ∈ Submodule.span K (mat '' (B:Set (L K))) ∧
    Commute t g ∧ ∀ a ∈ B, Commute (image φ a) g}

def entries (t : G φ) (B : Finset (L K)) := insert t (slice φ t B)
def row (t : G φ) (B : Finset (L K)) := Subgroup.closure (entries φ t B)
def keep (t : G φ) (B : Finset (L K)) :=
  Subgroup.centralizer (entries φ t B) ≤ row φ t B

def abelian (A : Subgroup (G φ)) := ∀ x ∈ A, ∀ y ∈ A, Commute x y
def maximalAbelian (A : Subgroup (G φ)) :=
  abelian φ A ∧ ∀ D : Subgroup (G φ), A ≤ D → abelian φ D → D = A

theorem main : ∀ (K H : Type) [Field K] [Finite K] [Group H] [Finite H] [IsCyclic H]
    (φ : H →* MulAut (P K)),
    (∀ t B, valid φ t B → abelian φ (row φ t B)) ∧
    ∀ A, maximalAbelian φ A ↔
      ∃ t B, valid φ t B ∧ keep φ t B ∧ row φ t B = A := by
  sorry

end
end OMA.S_mo_378037
