import Mathlib

/-!
# Fixed, separated zeros do not prevent concentration

Source: https://mathoverflow.net/questions/222846 (Fougeroc)
Credit: @asternberg

The distance here is that of the flat torus C/Λ. Use Lebesgue area on
a closed fundamental parallelogram centered at zero. More generally K
can be any compact neighborhood of zero. Representatives a and -a can
be prescribed in advance as long as the corresponding points differ.

A function is presented as a quotient of entire functions U and V with
no common zeros. Its zeros are those of U. At a zero of V the quotient
has Lean's dummy value zero, irrelevant for the integrals. There are
only simple poles, and their locations are allowed to move. This is
the unrestricted problem in the post. Fixing the poles and using a
length metric weighted by the function, as considered in a follow-up
example by the author, changes the question.
-/

namespace OMA.S_mo_222846
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def mass (K : Set ℂ) (f : ℂ → ℂ) := ∫ z in K, ‖f z‖

theorem main : ∀ (L : PeriodPair) (a : ℂ), 2*a ∉ L.lattice →
    ∀ K : Set ℂ, IsCompact K → K ∈ 𝓝 (0:ℂ) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ L.lattice, δ ≤ dist a (-a+w)) ∧
    ∃ U V : ℕ → ℂ → ℂ, let f := fun n => U n / V n
    (∀ n, Differentiable ℂ (U n) ∧ Differentiable ℂ (V n) ∧
      Meromorphic (f n) ∧ (∀ w ∈ L.lattice, Function.Periodic (f n) w) ∧
      (∀ z, U n z = 0 ↔ z-a ∈ L.lattice ∨ z+a ∈ L.lattice) ∧
      (∀ z, U n z = 0 → V n z ≠ 0 ∧ deriv (f n) z ≠ 0) ∧
      (∀ z, V n z = 0 → U n z ≠ 0 ∧ deriv (V n) z ≠ 0) ∧
      IntegrableOn (f n) K ∧ IntegrableOn (f n)⁻¹ K ∧ mass K (f n) = 1) ∧
    TendstoInMeasure (volume.restrict K) f atTop 0 ∧
    (∀ z, z-a ∈ L.lattice ∨ z+a ∈ L.lattice →
      Tendsto (fun n => deriv (f n) z) atTop (𝓝 0)) ∧
    Tendsto (fun n => mass K (f n)⁻¹) atTop atTop := by
  sorry

end
end OMA.S_mo_222846
