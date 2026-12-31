import Mathlib

/-!
# Rationality of extremal rotation numbers

Source: https://mathoverflow.net/questions/284408; D. Calegari and A. Walker, Ziggurats and rotation
numbers, arXiv:1110.0080, Definition 4.3 and Conjectures 4.4, 4.5.
Problem: https://lefttosolve.com/p/mo-284408
Credit: @nlhoahiep

Replace the two generators of the free group by lifts to `ℝ` of orientation-preserving
homeomorphisms of the circle. For a word `w` and rational `r, s` two suprema of the rotation number
of `w` are considered: over generators with rotation numbers `r` and `s`, written `R(w, r, s)`, and
over generators conjugate to the rotations by `r` and `s`, written `R(w, r-, s-)`. Are they rational?

Conventions:
* `CircleDeg1Liftˣ` is the group of increasing bijections of `ℝ` that commute with `x ↦ x + 1`,
  that is, of the lifts. Rotation numbers are Mathlib's translation numbers, real numbers rather
  than classes modulo 1. Conjugacy is taken inside this group.
* `w` is any reduced word, inverses of the generators allowed.
* Both sets are nonempty and bounded above, so the real supremum `sSup` is the intended one.
* `main` states both conjectures, 4.4 for `R(w, r-, s-)` and 4.5 for `R(w, r, s)`.
-/

namespace OMA.S_mo_284408

open CircleDeg1Lift

/-- The rotation number of the word `w` when the generators are sent to `a` and `b`. -/
noncomputable def rot (w : FreeGroup (Fin 2)) (a b : CircleDeg1Liftˣ) : ℝ :=
  translationNumber (FreeGroup.lift ![a, b] w : CircleDeg1Liftˣ)

/-- `R(w, r, s)`: the generators have rotation numbers `r` and `s`. -/
noncomputable def R (w : FreeGroup (Fin 2)) (r s : ℝ) : ℝ :=
  sSup {t | ∃ a b : CircleDeg1Liftˣ,
    translationNumber a = r ∧ translationNumber b = s ∧ t = rot w a b}

/-- `R(w, r-, s-)`: the generators are conjugate to the rotations by `r` and `s`. -/
noncomputable def RMinus (w : FreeGroup (Fin 2)) (r s : ℝ) : ℝ :=
  sSup {t | ∃ a b : CircleDeg1Liftˣ, IsConj (translate (Multiplicative.ofAdd r)) a ∧
    IsConj (translate (Multiplicative.ofAdd s)) b ∧ t = rot w a b}

/-- Both suprema are rational for all words and all rational `r` and `s`. -/
theorem main : ∀ (w : FreeGroup (Fin 2)) (r s : ℚ),
    (∃ q : ℚ, RMinus w r s = q) ∧ ∃ q : ℚ, R w r s = q := by
  sorry

end OMA.S_mo_284408
