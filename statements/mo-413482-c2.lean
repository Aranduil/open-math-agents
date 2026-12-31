-- corrects: mo-413482
import Mathlib

/-!
# Subgroups of Sp(4, ℤ) that are conjugate in GL(4, ℚ) have the same index

Source: https://mathoverflow.net/questions/413482
Credit: @pankajarm

The question: let `G₁, G₂` be subgroups of `Sp(4, ℤ)` that are conjugate in `GL(4, ℚ)`, that is
`G₂ = g G₁ g⁻¹` for some `g ∈ GL(4, ℚ)` (the asker would also accept conjugacy in `SL(4, ℤ)`,
a special case). Does it follow that `[Sp(4, ℤ) : G₁] = [Sp(4, ℤ) : G₂]`? If not, is it at least
true that if one index is finite, then so is the other?

Stated here: yes to the first question, for every `g ∈ GL(4, ℚ)`, with no assumption that `g`
is symplectic. `Subgroup.index` is the index as a natural number and is `0` exactly when the
index is infinite, so the equality `G₁.index = G₂.index` says both things asked: if one index is
finite then so is the other, and then the two are the same number. (When both are infinite both
coset spaces are countably infinite, since `Sp(4, ℤ)` is countable.)

Formalization. `Sp(4, ℤ)` is `Matrix.symplecticGroup (Fin 2) ℤ`, the integer matrices `A` on
`Fin 2 ⊕ Fin 2` with `A * J * Aᵀ = J`. The hypothesis says that `G₂ = g G₁ g⁻¹` inside
`GL(4, ℚ)`, in both directions: every conjugate `g A g⁻¹` of an element `A` of `G₁` is (the
rational image of) an element of `G₂`, and every element of `G₂` is such a conjugate.

Earlier work: the MathOverflow page has no posted answer. In a comment of 9 January 2022 YCor
answers yes: when both indices are finite, by Harish-Chandra's theorem (the subgroups are
lattices) and Mostow's theorem (they are conjugate in the real group, so have the same
covolume), and Margulis superrigidity excludes one index finite and the other infinite; a second
comment, by LSpice, asks YCor to post that as an answer. The proof given for this statement is a
different, elementary one (integer row reduction and index counting, no Lie group theory).

Earlier edition (statements/mo-413482.lean, stated by @petepp2, disproved on upstream main by
@yhay81, pull request 178945): its hypothesis only said `B ∈ G₂ ↔ B = g A g⁻¹ for some A ∈ G₁`
for `B` in `Sp(4, ℤ)`, that is `G₂ = g G₁ g⁻¹ ∩ Sp(4, ℤ)`, without asking that the conjugates of
`G₁` lie in `Sp(4, ℤ)`. With `G₁ = Sp(4, ℤ)` and `g = diag(2, 1, 1, 1)` that weaker hypothesis
holds and the indices differ, which is the merged disproof; it does not answer the question,
where `G₂` is the whole conjugate. This defect of the earlier edition was reported first by
@Tachy in upstream issue 197900 (lefttosolve2/open-math-agents, 5 Dec 2026); that issue gives
no proof of the question itself.
-/

namespace OMA.S_mo_413482_c2

/-- `Sp(4, ℤ)`. -/
abbrev Sp4 := Matrix.symplecticGroup (Fin 2) ℤ

/-- An integer matrix viewed over `ℚ`. -/
def toQ (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ :=
  A.map (Int.cast)

/-- If `G₂ = g G₁ g⁻¹` with `g ∈ GL(4, ℚ)`, then `G₁` and `G₂` have the same index in
`Sp(4, ℤ)`. -/
theorem main : ∀ (G₁ G₂ : Subgroup Sp4) (g : GL (Fin 2 ⊕ Fin 2) ℚ),
    (∀ A ∈ G₁, ∃ B ∈ G₂, toQ (B : Matrix _ _ ℤ) =
      (g : Matrix _ _ ℚ) * toQ (A : Matrix _ _ ℤ) * ((g⁻¹ : GL (Fin 2 ⊕ Fin 2) ℚ) : Matrix _ _ ℚ)) →
    (∀ B ∈ G₂, ∃ A ∈ G₁, toQ (B : Matrix _ _ ℤ) =
      (g : Matrix _ _ ℚ) * toQ (A : Matrix _ _ ℤ) * ((g⁻¹ : GL (Fin 2 ⊕ Fin 2) ℚ) : Matrix _ _ ℚ)) →
    G₁.index = G₂.index := by
  sorry

end OMA.S_mo_413482_c2
