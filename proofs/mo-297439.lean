import OMAStatements.S_mo_297439
import Mathlib

/-!
# `(|z|² - |w|²)² + |2 z w̄|² = (|z|² + |w|²)²`

Expand in real and imaginary parts.
-/

theorem OMA.solution : type_of% @OMA.S_mo_297439.main := by
  intro z w
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring
