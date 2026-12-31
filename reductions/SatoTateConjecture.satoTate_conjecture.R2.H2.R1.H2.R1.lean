import OMAReductions.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
-- The test by two distinct Frobenius fields and its use of minimal
-- models come from constantterm/gln, GaussianModel/Foundations/Statement/
-- EllipticCurves.lean at 9924a353b78b2920c20fdf585ae0e302d6206451.
-- A single auxiliary prime suffices. We only prescribe trace 1 and
-- determinant, twice. The finite-field argument is included below.

namespace OMA.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1_H2_R1
open NumberField IsDedekindDomain SatoTateConjecture Filter
open scoped Topology

/-- Normalized trace form of the generic law, with two local witnesses.
This is over the rational primes, including the finitely many bad primes,
and is independent of the list of rational singular moduli. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    let v := fun p : Nat.Primes => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
    let W := fun p : Nat.Primes =>
      (E.baseChange ((v p).adicCompletion ℚ)).minimal ((v p).adicCompletionIntegers ℚ)
    let G := fun p : Nat.Primes => (W p).HasGoodReduction ((v p).adicCompletionIntegers ℚ)
    let a := fun p : Nat.Primes => (p.val : ℤ) + 1 -
      (Nat.card ((W p).reduction ((v p).adicCompletionIntegers ℚ)).toAffine.Point : ℤ)
    (∃ p q : Nat.Primes, G p ∧ G q ∧ a p ≠ 0 ∧ a q ≠ 0 ∧
      ¬IsSquare ((a p ^ 2 - 4 * (p.val : ℤ)) * (a q ^ 2 - 4 * (q.val : ℤ)))) →
    ∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun N : ℕ =>
        (∑ p ∈ Nat.primesBelow N,
          f (if hp : p.Prime then (a ⟨p,hp⟩ : ℝ) / (2 * Real.sqrt p) else 0)) /
          ((Nat.primesBelow N).card : ℝ)) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, f (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2)))

/-- A one-level trace-one consequence of large image and Chebotarev.
There is no uniformity in either the curve or the auxiliary prime here. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    1728 * (4 * (A : ℚ) ^ 3) / (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) ∉ cmJInvariants →
    ∃ ℓ : ℕ, ℓ.Prime ∧ 5 ≤ ℓ ∧ ∀ d : ZMod ℓ, d ≠ 0 →
      ∃ p : Nat.Primes, 5 ≤ p.val ∧ ¬ (p.val : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ∧
        (p.val : ZMod ℓ) = d ∧
        ((-(∑ x ∈ Finset.range p.val, @legendreSym p.val ⟨p.property⟩
          ((x : ℤ) ^ 3 + A * (x : ℤ) + B)) : ℤ) : ZMod ℓ) = 1

/-- Compare the raw cubic character sum with the trace defined by the
minimal model at a height-one prime. -/
def H3 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ∃ E : WeierstrassCurve ℚ, E.IsElliptic ∧
    let v := fun p : Nat.Primes => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
    let W := fun p : Nat.Primes =>
      (E.baseChange ((v p).adicCompletion ℚ)).minimal ((v p).adicCompletionIntegers ℚ)
    let G := fun p : Nat.Primes => (W p).HasGoodReduction ((v p).adicCompletionIntegers ℚ)
    let a := fun p : Nat.Primes => (p.val : ℤ) + 1 -
      (Nat.card ((W p).reduction ((v p).adicCompletionIntegers ℚ)).toAffine.Point : ℤ)
    ∀ p : Nat.Primes, 5 ≤ p.val → ¬ (p.val : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 →
      G p ∧ a p = -(∑ x ∈ Finset.range p.val, @legendreSym p.val ⟨p.property⟩
        ((x : ℤ) ^ 3 + A * (x : ℤ) + B))

/-- Stability under changing finitely many local factors, followed by
the vanishing of nontrivial SU(2) character integrals. -/
def H4 : Prop :=
  ∀ x y : ℕ → ℝ, (∀ᶠ p : ℕ in atTop, p.Prime → x p = y p) →
    (∀ f : ℝ → ℝ, Continuous f →
      Tendsto (fun N : ℕ =>
        (∑ p ∈ Nat.primesBelow N, f (x p)) / ((Nat.primesBelow N).card : ℝ)) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, f (Real.cos (Real.pi * t)) * (2 * Real.sin (Real.pi * t) ^ 2)))) →
    ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun N : ℕ => (∑ p ∈ Nat.primesBelow N,
        (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (y p)) /
        ((Nat.primesBelow N).card : ℝ)) atTop (𝓝 0)

/-- Find one split and one nonsplit polynomial T² − T + d modulo ℓ,
then lift the resulting obstruction to a square over the integers. -/
theorem separate {ℓ : ℕ} (hl : ℓ.Prime) (h5 : 5 ≤ ℓ) {X : Type}
    (t n : X → ℤ) (G : X → Prop)
    (surj : ∀ d : ZMod ℓ, d ≠ 0 → ∃ x, G x ∧ (n x : ZMod ℓ) = d ∧ (t x : ZMod ℓ) = 1) :
    ∃ p q, G p ∧ G q ∧ t p ≠ 0 ∧ t q ≠ 0 ∧
      ¬ IsSquare ((t p ^ 2 - 4 * n p) * (t q ^ 2 - 4 * n q)) := by
  letI : Fact ℓ.Prime := ⟨hl⟩
  have hn (k : ℕ) (hk : 0 < k) (hu : k < ℓ) : (k : ZMod ℓ) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt hk hu ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have h2 : (2 : ZMod ℓ) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  have h3 : (3 : ZMod ℓ) ≠ 0 := by simpa using hn 3 (by decide) (by omega)
  have h4 : (4 : ZMod ℓ) ≠ 0 := by simpa using hn 4 (by decide) (by omega)
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod ℓ)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr fun h => hu ⟨1, by rw [← h, one_mul]⟩
  obtain ⟨p, gp, np, tp⟩ := surj (-3 / 4) (div_ne_zero (neg_ne_zero.mpr h3) h4)
  obtain ⟨q, gq, nq, tq⟩ := surj ((1 - u) / 4) (div_ne_zero hu1 h4)
  refine ⟨p,q,gp,gq,fun h => ?_,fun h => ?_,?_⟩
  · simp [h] at tp
  · simp [h] at tq
  rintro ⟨z,hz⟩
  have eq := congrArg (Int.castRingHom (ZMod ℓ)) hz
  simp only [map_mul, map_sub, map_pow, map_ofNat, Int.coe_castRingHom, np, nq, tp, tq] at eq
  rw [mul_div_cancel₀ _ h4, mul_div_cancel₀ _ h4] at eq
  apply hu
  refine ⟨(z : ZMod ℓ) / 2, ?_⟩
  field_simp
  linear_combination eq

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1.H2 := by
  intro generic aux compare moments A B hD hj
  obtain ⟨E, hE, he⟩ := compare A B hD
  obtain ⟨ℓ,hl,h5,hd⟩ := aux A B hD hj
  let v := fun p : Nat.Primes => (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
  let W := fun p : Nat.Primes =>
    (E.baseChange ((v p).adicCompletion ℚ)).minimal ((v p).adicCompletionIntegers ℚ)
  let G := fun p : Nat.Primes => (W p).HasGoodReduction ((v p).adicCompletionIntegers ℚ)
  let a := fun p : Nat.Primes => (p.val : ℤ) + 1 -
    (Nat.card ((W p).reduction ((v p).adicCompletionIntegers ℚ)).toAffine.Point : ℤ)
  have wit := separate hl h5 a (fun p => (p.val : ℤ)) G (by
    intro d h
    obtain ⟨p,hp,dp,pd,ap⟩ := hd d h
    obtain ⟨gp,tp⟩ := he p hp dp
    change a p = _ at tp
    exact ⟨p,gp,by simpa using pd,by rwa [tp]⟩)
  have law := generic E (by simpa only [Int.cast_natCast] using wit)
  let x := fun p : ℕ => if hp : p.Prime then (a ⟨p,hp⟩ : ℝ) / (2 * Real.sqrt p) else 0
  let y := fun p : ℕ => if hp : p.Prime then
    (-((∑ i ∈ Finset.range p, @legendreSym p ⟨hp⟩
      ((i : ℤ) ^ 3 + A * (i : ℤ) + B) : ℤ) : ℝ)) / (2 * Real.sqrt p) else 0
  refine moments x y ?_ law
  filter_upwards [eventually_ge_atTop 5, eventually_gt_atTop (4 * A ^ 3 + 27 * B ^ 2).natAbs]
    with p h5p hlarge
  intro hp
  have dp : ¬(p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 := fun h =>
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hD) hlarge)
      (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h)
  have t : a ⟨p,hp⟩ = _ := (he ⟨p,hp⟩ h5p dp).2
  simp only [x, y, dif_pos hp, t, Int.cast_neg]
end OMA.R_SatoTateConjecture_satoTate_conjecture_R2_H2_R1_H2_R1
