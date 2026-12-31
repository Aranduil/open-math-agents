import OMAReductions.R_HasseWeil_exists_hasMeromorphicContinuation_R1
import Mathlib

-- Reduction HasseWeil.exists_hasMeromorphicContinuation.R1.H2.R3
-- Credit: @Magicalliuning

/-!
# Restoring an arbitrary finite set of missing Euler factors

The first step is an identity on the half-plane of absolute convergence.
The second step only concerns an incomplete Euler product. The exceptional
set may depend on the curve, so no local comparison at a bad prime or at
a prime above the residual characteristic is demanded by that step.
-/

namespace OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R3

open NumberField IsDedekindDomain Polynomial

/-- Identify the Dirichlet series with its convergent Euler product. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∀ s : ℂ, 2 < s.re →
      HasProd (fun v : HeightOneSpectrum (𝓞 K) =>
        (aeval ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
          ((E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)))⁻¹)
        (E.LSeries s)

/-- Continue the product outside some finite set of places. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∃ (T : Finset (HeightOneSpectrum (𝓞 K))) (G : ℂ → ℂ), Meromorphic G ∧
      ∀ s : ℂ, 2 < s.re →
        HasProd (fun v : {v : HeightOneSpectrum (𝓞 K) // v ∉ T} =>
          (aeval ((Ideal.absNorm v.val.asIdeal : ℂ) ^ (-s))
            ((E.baseChange (v.val.adicCompletion K)).localPolynomial
              (v.val.adicCompletionIntegers K)))⁻¹) (G s)

/-- A finite product of reciprocal Euler polynomials is meromorphic, including
when one of the polynomials vanishes at the point under consideration. -/
theorem finite_correction {ι : Type*} (T : Finset ι) (P : ι → ℤ[X]) (q : ι → ℕ)
    (hq : ∀ v, q v ≠ 0) :
    Meromorphic (fun s : ℂ => ∏ v ∈ T, (aeval ((q v : ℂ) ^ (-s)) (P v))⁻¹) := by
  classical
  have hd (v : ι) : Differentiable ℂ (fun s : ℂ => aeval ((q v : ℂ) ^ (-s)) (P v)) := by
    have hn : (q v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hq v)
    simp only [← Polynomial.eval_map_algebraMap]
    exact (Polynomial.differentiable _).comp (differentiable_id.neg.const_cpow (Or.inl hn))
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact fun z => analyticAt_const.meromorphicAt
  | @insert v T hv ih =>
    simp only [Finset.prod_insert hv]
    exact fun s => ((hd v).analyticAt s).meromorphicAt.inv.mul (ih s)

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1.H2 := by
  intro hprod haway K _ _ E _
  obtain ⟨T, G, hg, he⟩ := haway K E
  let P (v : HeightOneSpectrum (𝓞 K)) :=
    (E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)
  let q (v : HeightOneSpectrum (𝓞 K)) := Ideal.absNorm v.asIdeal
  let f (s : ℂ) (v : HeightOneSpectrum (𝓞 K)) := (aeval ((q v : ℂ) ^ (-s)) (P v))⁻¹
  refine ⟨fun s => (∏ v ∈ T, f s v) * G s,
    (finite_correction T P q (fun v => Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)).mul hg,
    fun s hs => ?_⟩
  exact ((T.hasProd (f s)).mul_compl (he s hs)).unique (hprod K E s hs)

end OMA.R_HasseWeil_exists_hasMeromorphicContinuation_R1_H2_R3
