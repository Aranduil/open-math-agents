import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H4.R1.H2.R1 of step wpc-yang-mills-existence-and-mass-gap.R1.H2.R2.H2.R1.H4.R1.H2
-- Credit: @vince-gonzalez

/-!
# The short-distance limit without the lattice limit

The step asks for a hierarchy with a Wilson limit, the Wightman reconstruction, the operator product
expansion and the short-distance law of the trace. This split removes the Wilson limit from it.

H1 (open): the same continuum data, with no convergence asked, and with a nonzero field of dimension
0 whose correlations double when the field is doubled (the unit has this property).

H2: the Wilson limit can be added to every such theory. The lattice observables are taken constant,
so their correlations converge to constants. A second phase makes the mixture right, and two more
channels at dimension 0 make the product expansion hold for all phases at once.

This works because the definitions do not say what the lattice observables are, and do not ask that
correlations are linear in the fields. So H1 does not mention the Yang-Mills dynamics, and a proof of
this step is not a construction of the Yang-Mills theory.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Function Filter
open scoped Topology ContDiff InnerProductSpace

/-- The step without the convergence of the lattice theory, and with a unit field. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple → (∃ C : WilsonFamily g, WilsonRegularity C) →
    ∃ (C : WilsonFamily g) (T : Hierarchy C) (u : T.Field 0),
      WilsonRegularity C ∧ u ≠ 0 ∧
        (∀ (J : Type) [Fintype J] (b : J → T.Tag) (o : Spacetime) (y : J → Spacetime),
          (∀ i, o ≠ y i) → Injective y →
          T.grouped (some T.selected) (fun _ : Unit => ⟨0, (2:ℂ) • u⟩) (fun _ => o) b y =
            2 * T.grouped (some T.selected) (fun _ : Unit => ⟨0, u⟩) (fun _ => o) b y) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : YangMills.TestFunction, inner ℂ T.theory.fields.vacuum.1
          (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0) ∧
        Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r) (𝓝[>] 0)
          (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))

/-- The Wilson limit can be added to every such theory. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ (C : WilsonFamily g) (T : Hierarchy C) (u : T.Field 0),
      WilsonRegularity C ∧ u ≠ 0 ∧
        (∀ (J : Type) [Fintype J] (b : J → T.Tag) (o : Spacetime) (y : J → Spacetime),
          (∀ i, o ≠ y i) → Injective y →
          T.grouped (some T.selected) (fun _ : Unit => ⟨0, (2:ℂ) • u⟩) (fun _ => o) b y =
            2 * T.grouped (some T.selected) (fun _ : Unit => ⟨0, u⟩) (fun _ => o) b y) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : YangMills.TestFunction, inner ℂ T.theory.fields.vacuum.1
          (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0) ∧
        Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r) (𝓝[>] 0)
          (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C,
        C.Converges order (fun v => T.correlation none (T.project ∘ v)) ∧
        T.Reconstructed ∧ T.OperatorProductExpansion ∧
        (∀ f : YangMills.TestFunction, inner ℂ T.theory.fields.vacuum.1
          (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0) ∧
        Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r) (𝓝[>] 0)
          (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ))

theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1.H2 := by
  intro h1 h2 g hn hs hT
  obtain ⟨C, hr, _⟩ := hT
  exact h2 g hn hs (h1 g hn hs ⟨C, hr⟩)

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2_H2_R1_H4_R1_H2_R1
