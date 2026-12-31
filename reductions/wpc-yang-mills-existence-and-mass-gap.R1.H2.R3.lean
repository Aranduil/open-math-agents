import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1

-- Credit: @para1lel
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Filter Set
open scoped Topology

/-- Reconstruct an interacting continuum hierarchy with one state carrying positive energy. -/
def H1 : Prop := ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧ ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧ HasTranslationStressTensor T ∧
    ∃ x : T.H.carrier, T.theory.energyMomentum.diagonal x {p | 0 < time p} ≠ 0

/-- Decay of the positive-energy Laplace moments of individual smeared field words.
Only the rate is common. Each word has its own prefactor and onset time. -/
def H2 : Prop := ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order → T.Properties order →
    HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∃ b : ℝ, 0 < b ∧ ∀ w : List (T.labels.carrier × TestFunction), ∃ K : ℝ,
      ∀ᶠ n : ℕ in atTop, (∫ p in {p : Spacetime | 0 < time p}, Real.exp (-time p)^n
        ∂(T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1)) ≤ K * Real.exp (-b)^n

/-- Abstract spectral transfer for any cyclic field system and any spectral measure.
Positivity of the diagonal measure converts a moment bound into an empty band on each word.
Linearity and density extend this to the whole Hilbert space. -/
def H3 : Prop := ∀ (H : HilbertSpace) (L : FieldLabels) (F : FieldSystem H L) (E : EnergyMomentumMeasure H),
    F.DomainAxioms → (∃ x : H.carrier, E.diagonal x {p | 0 < time p} ≠ 0) →
    (∃ b : ℝ, 0 < b ∧ ∀ w : List (L.carrier × TestFunction), ∃ K : ℝ,
      ∀ᶠ n : ℕ in atTop, (∫ p in {p : Spacetime | 0 < time p}, Real.exp (-time p)^n
        ∂(E.diagonal (F.vector w).1)) ≤ K * Real.exp (-b)^n) →
    ∃ k m : ℕ, E.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 ∧
      E.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H2 := by
  intro build decay transfer g n simple
  obtain ⟨C,reg,order,mono,T,prop,curv,stress,excited⟩ := build g n simple
  exact ⟨C,reg,order,mono,T,prop,curv,stress,transfer _ _ _ _
    prop.reconstruction.wightman.w1.domain excited (decay g C order T n simple reg mono prop curv stress)⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3
