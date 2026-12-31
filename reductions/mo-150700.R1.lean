import OMAStatements.S_mo_150700
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

namespace OMA.R_mo_150700_R1

open OMA.S_mo_150700 NumberField IsDedekindDomain Filter Polynomial ArithmeticFunction

/-- Weak Eichler–Shimura. Only match the degree-two factors off an unspecified
finite set, without prescribing any reduction type or the conductor. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (N : Ideal (𝓞 K)), N ≠ ⊥ →
    ∀ (F : GL2f K → ((K →+* ℝ) → ℂ) → ℂ) (a : HeightOneSpectrum (𝓞 K) → ℚ),
      IsRationalNewform K N F a →
      ∃ E : WeierstrassCurve K, E.IsElliptic ∧
        ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
          ((E.baseChange (v.adicCompletion K)).localPolynomial
            (v.adicCompletionIntegers K)).map (Int.castRingHom ℚ) =
          1 - C (a v) * X + C (v.asIdeal.absNorm : ℚ) * X ^ 2

open Classical in
/-- Local compatibility and multiplicity one. The cofinite match must force
the conductor exponent and the inverse Euler polynomial at *each* place.
The usual route compares the two Galois representations at an auxiliary
prime different from the residue characteristic of the place in question. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (N : Ideal (𝓞 K)), N ≠ ⊥ →
    ∀ (F : GL2f K → ((K →+* ℝ) → ℂ) → ℂ) (a : HeightOneSpectrum (𝓞 K) → ℚ),
      IsRationalNewform K N F a →
      ∀ E : WeierstrassCurve K, E.IsElliptic →
        (∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
          ((E.baseChange (v.adicCompletion K)).localPolynomial
            (v.adicCompletionIntegers K)).map (Int.castRingHom ℚ) =
          1 - C (a v) * X + C (v.asIdeal.absNorm : ℚ) * X ^ 2) →
        ∀ v : HeightOneSpectrum (𝓞 K),
          localConductorExponent E v = multiplicity v.asIdeal N ∧
          ((E.baseChange (v.adicCompletion K)).localPolynomial
            (v.adicCompletionIntegers K)).map (Int.castRingHom ℚ) =
          1 - C (a v) * X + C (if v.asIdeal ∣ N then 0 else (v.asIdeal.absNorm : ℚ)) * X ^ 2

/-- The residue field used to define the curve's local factor comes from
completion, whereas the Hilbert series uses the index of the global ideal. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)),
    Nonempty ((𝓞 K ⧸ v.asIdeal) ≃+* IsLocalRing.ResidueField (v.adicCompletionIntegers K))

/-- Integral to rational base change for formal Euler products. The supports of
different factors are allowed to overlap, as at primes of equal residue norm. -/
def H4 : Prop :=
  ∀ (ι : Type) (q : ι → ℕ) [Northcott q] (f : ι → ℤ[X]),
    (∀ i, (f i).coeff 0 = 1) → ∀ n : ℕ,
    ((eulerProduct (fun i => ofPowerSeries (q i)
      (PowerSeries.invOfUnit (f i : PowerSeries ℤ) 1)) n : ℤ) : ℚ) =
    eulerProduct (fun i => ofPowerSeries (q i)
      (PowerSeries.invOfUnit ((f i).map (Int.castRingHom ℚ) : PowerSeries ℚ) 1)) n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_150700.main := by
  classical
  intro h1 h2 h3 h4 K _ _ _ N hN F a hf
  obtain ⟨E,hE,hw⟩ := h1 K N hN F a hf
  have hl := h2 K N hN F a hf E hE hw
  refine ⟨E,hE,?_,?_⟩
  · unfold OMA.S_mo_150700.conductor
    simp_rw [fun v => (hl v).1]
    exact Ideal.finprod_heightOneSpectrum_pow_multiplicity hN
  let f := fun v : HeightOneSpectrum (𝓞 K) =>
    (E.baseChange (v.adicCompletion K)).localPolynomial (v.adicCompletionIntegers K)
  have hc : ∀ v, (f v).coeff 0 = 1 := by
    intro v
    apply (Int.cast_injective (α := ℚ))
    have h := congrArg (fun p : ℚ[X] => p.coeff 0) (hl v).2
    simpa [Polynomial.coeff_map, coeff_mul_X_pow, f] using h
  have hn (v : HeightOneSpectrum (𝓞 K)) :
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) = v.asIdeal.absNorm := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (h3 K v).some.toEquiv.symm
  intro n
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
    WeierstrassCurve.localPowerSeries newformLFunction
  simp_rw [hn]
  rw [h4 _ (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal.absNorm) f hc n]
  dsimp only [f]
  simp_rw [fun v => (hl v).2]

end OMA.R_mo_150700_R1

