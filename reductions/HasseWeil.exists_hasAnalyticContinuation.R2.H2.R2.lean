import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- Euler factors of elliptic curves over arbitrary number fields.
-- The euler and equation fields of Elliptic.IsLFunction in constantterm/gln
-- give H1 after removing N^((s-1/2)/2) from the completed function.
-- https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/EllipticCurves/Modularity/Statement.lean#L27-L39
-- H1 is confined to gln's subfields of the fixed algebraic closure of ℚ.
-- Descent uses @Deathtr0yer's equality of the full Dirichlet coefficients.
-- H2 compares two different infinite limits at the SAME point. It needs
-- no automorphy or analytic continuation. Cut off by residue characteristic
-- so that all places over a split rational prime enter together.

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_R2_H2_R2
open NumberField IsDedekindDomain Polynomial Complex
open scoped Real

/-- Entire completion of the *place* product, in Deligne's normalization.
No conductor, root number, functional equation or zero information is needed. -/
def H1 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ L Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ∀ s : ℂ, 3/2 < s.re →
      HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
        (aeval ((v.asIdeal.absNorm : ℂ)^(-s))
          ((E.baseChange (v.adicCompletion K)).localPolynomial
            (v.adicCompletionIntegers K)))⁻¹) (L s) ∧
      Λ s = Gammaℂ s ^ Module.finrank ℚ K * L s

/-- Comparison with Mathlib's formal Dirichlet coefficients on the full
half-plane of absolute convergence, allowing arbitrary splitting at a prime. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∀ s : ℂ, 3/2 < s.re → ∀ z : ℂ,
      HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
        (aeval ((v.asIdeal.absNorm : ℂ)^(-s))
          ((E.baseChange (v.adicCompletion K)).localPolynomial
            (v.adicCompletionIntegers K)))⁻¹) z → E.LSeries s = z

theorem scale (s : ℂ) (d : ℕ) :
    Gammaℂ s ^ d / (2:ℂ)^d = (((2 * π : ℝ) ^ d : ℝ) : ℂ)^(-s) * Gamma s ^ d := by
  have hp : 0 < (2 * π : ℝ) := by positivity
  have ha : (((2 * π : ℝ) : ℂ)^d)^(-s) = (((2 * π : ℝ) : ℂ)^(-s))^d := by
    rw [← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul']
    · rw [Complex.arg_ofReal_of_nonneg hp.le, mul_zero]; exact neg_lt_zero.mpr Real.pi_pos
    · rw [Complex.arg_ofReal_of_nonneg hp.le, mul_zero]; exact Real.pi_pos.le
  rw [Complex.ofReal_pow, ha, Gammaℂ_def, mul_pow, mul_pow, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  field_simp

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_R2.H2 := by
  intro h1 h2 K _ _ E hE
  let i : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let e : K ≃ₐ[ℚ] i.fieldRange := AlgEquiv.ofInjectiveField i
  have : FiniteDimensional ℚ i.fieldRange := Module.Finite.equiv e.toLinearEquiv
  have : NumberField i.fieldRange := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let W := E.map e.toRingEquiv.toRingHom
  have hw : W.IsElliptic := by
    unfold W
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
    exact (E.isElliptic_iff.mp hE).map e.toRingEquiv.toRingHom
  have eq : E.LSeries = W.LSeries := by
    funext z
    unfold WeierstrassCurve.LSeries
    rw [OMA.R_HasseWeil_exists_hasAnalyticContinuation_R2.LFunction_eq_of_ringEquiv e.toRingEquiv E]
  obtain ⟨L,Λ,diff,h⟩ := h1 i.fieldRange W
  let d := Module.finrank ℚ K
  refine ⟨(2*π:ℝ)^d, fun s => Λ s / (2:ℂ)^d, by positivity,
    diff.div_const _, fun x hx => ?_⟩
  have hr : 3/2 < (x:ℂ).re := by simp only [Complex.ofReal_re]; linarith
  change Λ x / (2:ℂ)^d = _
  rw [eq, (h x hr).2, h2 i.fieldRange W x hr _ (h x hr).1, ← e.toLinearEquiv.finrank_eq,
      mul_div_right_comm, scale]

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_R2_H2_R2
