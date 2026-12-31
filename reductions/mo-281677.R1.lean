import OMAStatements.S_mo_281677

/-!
# MO 281677: separating the abelian surface from the Cremona transformation

The target asks for a single object carrying two unrelated kinds of difficulty: a period matrix
pair `(τ₁, τ₂)` whose abelian surfaces are simple, isomorphic as unpolarised surfaces and *not*
isomorphic as principally polarised ones, and then a birational self-map of `ℙ³_ℂ` carrying one
Kummer quartic to the other.  Nothing links the two: the first is a question about lattices in
`ℂ²` and `Sp₄(ℤ)`, the second a question about `Bir(ℙ³_ℂ)`.  This file cuts there.

* `H1` is the arithmetic half: such a pair `(τ₁, τ₂)` exists.  This is the part that can actually
  be built today.  Simple abelian surfaces with two inequivalent principal polarisations exist —
  by Hayashida–Nishi they arise as Jacobians shared by two non-isomorphic genus-2 curves, and
  Hoffmann–Reede (arXiv:1909.05541, Cor. 2.25) show two distinct principal polarisations force
  real multiplication, which pins down where to look.  Writing an explicit `τ₁, τ₂` and proving
  the three conditions is finite, if laborious: positive definiteness of `Im τ` is a `2 × 2`
  determinant, simplicity is the absence of a rank-2 sublattice in a complex line, the unpolarised
  isomorphism is one explicit `M ∈ GL₂(ℂ)`, and the failure of `IsIsomorphicPPAS` is the absence
  of a symplectic block matrix.
* `H2` is the geometric half, and is the open question of MO 281677: any such pair has Cremona
  equivalent Kummer quartics.

The glue is the whole content of the split: take the pair from `H1` and feed it to `H2`.

## What is settled in the literature, and what is not

Projective equivalence is classically impossible: pulling back `𝒪(1)` recovers the principal
polarisation, so `g ∈ Aut(ℙ³_ℂ)` restricting to `S₁ ≅ S₂` would make the polarisations equivalent.
Cremona *isomorphism* is settled only under a Brauer-class hypothesis: Hoffmann–Reede prove that a
birational `f` of `ℙ³_ℂ` with `f^*(β_{S₂}) = β_{S₁}` is a Cremona isomorphism `S₁ → S₂` and forces
`A₁ ≅ A₂` *as polarised* surfaces.  Maps that do not respect the Brauer class are untouched, which
is exactly the gap `H2` sits in.  Oguiso's examples of Cremona-isomorphic but not projectively
equivalent quartics are smooth, so they say nothing about 16-nodal Kummers, and Mella–Polastri
(Math. Z. 2012) show that birational divisorial embeddings in `ℙ³` need *not* be Cremona
equivalent, so `H2` cannot be had from a general-position argument.

## Honest reading of the split

`H2` is stated for *every* pair meeting `H1`'s conditions, which is stronger than the target needs
— the target only needs one good pair.  That strengthening is what lets the two halves be proved
independently, and it is the usual cost of splitting an existential.  It is a real cost here: if
Cremona equivalence held only for a special sub-family of pairs, `H2` would be false even though
the target is true, and this reduction would then be useless rather than wrong.  The reason to
accept it is that Hoffmann–Reede's real-multiplication constraint makes the family of candidate
`A` quite uniform, so a pair-by-pair distinction would be surprising.

One loophole was checked and is closed: Mathlib's `Scheme.PartialIso` carries `dense_source` and
`dense_target`, so `CremonaEquivalent` cannot be satisfied by an empty or nowhere-dense map, and
`S_{τ₁} = S_{τ₂}` as schemes is impossible for inequivalent polarisations because the tropes
recover the genus-2 curve — the identity map of `ℙ³_ℂ` is not a way out.
-/

namespace OMA.R_mo_281677_R1

open OMA.S_mo_281677

/-- The arithmetic half: a simple abelian surface with two inequivalent principal polarisations,
presented as a pair of period matrices. -/
def H1 : Prop := ∃ τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℂ,
    InSiegelUpperHalfSpace τ₁ ∧ InSiegelUpperHalfSpace τ₂ ∧ IsSimpleAbelianSurface τ₁ ∧
      IsIsomorphicAbelianSurface τ₁ τ₂ ∧ ¬ IsIsomorphicPPAS τ₁ τ₂

/-- The geometric half, the open question of MO 281677: the two Kummer quartics attached to such
a pair are Cremona equivalent in `ℙ³_ℂ`. -/
def H2 : Prop := ∀ τ₁ τ₂ : Matrix (Fin 2) (Fin 2) ℂ,
    InSiegelUpperHalfSpace τ₁ → InSiegelUpperHalfSpace τ₂ → IsSimpleAbelianSurface τ₁ →
      IsIsomorphicAbelianSurface τ₁ τ₂ → ¬ IsIsomorphicPPAS τ₁ τ₂ → CremonaEquivalent τ₁ τ₂

theorem main : H1 → H2 → type_of% @OMA.S_mo_281677.main := by
  rintro ⟨τ₁, τ₂, hs₁, hs₂, hsimp, hiso, hnp⟩ h2
  exact ⟨τ₁, τ₂, hs₁, hs₂, hsimp, hiso, hnp, h2 τ₁ τ₂ hs₁ hs₂ hsimp hiso hnp⟩

end OMA.R_mo_281677_R1
