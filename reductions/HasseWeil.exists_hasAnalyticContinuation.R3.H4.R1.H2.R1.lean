import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R3_H4_R1

-- Reduction HasseWeil.exists_hasAnalyticContinuation.R3.H4.R1.H2.R1 of step HasseWeil.exists_hasAnalyticContinuation.R3.H4.R1.H2
-- Credit: @adavidzh


namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_R3_H4_R1_H2_R1

open scoped Topology
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open Classical in
open Classical in
open WeierstrassCurve IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum NumberField UniformSpace

/-- First half. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty K → 2 < Module.finrank ℚ K → 2 ≤ Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, (∀ z : ℂ, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 2 < s.re → L s = E.LSeries s

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ¬ Nonempty K → 2 < Module.finrank ℚ K → 2 ≤ Module.finrank ℚ K →
    ∀ (E : WeierstrassCurve K) [E.IsElliptic],
      ∃ L : ℂ → ℂ, (∀ z : ℂ, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 2 < s.re → L s = E.LSeries s

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_R3_H4_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 _inst2
  by_cases hc : Nonempty K
  · exact @h1 K _inst1 _inst2 hc
  · exact @h2 K _inst1 _inst2 hc

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_R3_H4_R1_H2_R1
