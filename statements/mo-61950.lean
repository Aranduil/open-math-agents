import Mathlib
/-! # Definition of etale neighbourhood
Source: https://mathoverflow.net/questions/61950

The affine field-extension counterexample: C/R is finite separable (the
field criterion for Spec C -> Spec R to be etale), but its residue-field
inclusion is not surjective. There is no R-rational point of Spec C,
although there is a C-valued point. For spectra of fields the residue
fields at the unique points are the fields themselves.
-/
namespace OMA.S_mo_61950
 theorem main :
    Module.Finite ℝ ℂ ∧ Algebra.IsSeparable ℝ ℂ ∧
    ¬ Function.Surjective (algebraMap ℝ ℂ) ∧
    IsEmpty (ℂ →ₐ[ℝ] ℝ) ∧ Nonempty (ℂ →ₐ[ℝ] ℂ) := by sorry
end OMA.S_mo_61950
