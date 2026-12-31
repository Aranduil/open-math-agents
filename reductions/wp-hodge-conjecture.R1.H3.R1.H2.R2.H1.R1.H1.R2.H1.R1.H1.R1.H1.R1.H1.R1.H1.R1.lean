import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @Zihanbubu

namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
# Finite projection tests for Chow incidence

The parent asks for simultaneous hits for countably many forms with
an algebraic constraint on arbitrary incident matrices. Inspired by
the Chow incidence picture (Eisenbud, Schreyer and Weyman, arXiv:math/0111040),
we separate out a purely algebraic lemma, H1. Its proof can use a
prime specialization preserving independence of the entries. Solving
for one column would force k+1 independent coordinates of the hits.

H2 involves no incident matrices. Only a finite list of forms has to
be handled at a time. Each projection to k+1 scalar coordinates has
its own relation in a common finite-dimensional polynomial space.
The allowed compact windows and that space have to be fixed before
choosing the finite list. The points and relations can vary with it.
This uniform geometric requirement remains conjectural.
-/

open OMA.S_wp_hodge_conjecture Set MvPolynomial
open scoped Classical

def H1 : Prop :=
  ∀ n k : ℕ, ∀ ι : Type, ∀ z : ι → Fin (n+1) → ℂ, (∀ i, z i ≠ 0) →
    (∀ h : Fin (k+1) → Fin (n+1), ∃ P : MvPolynomial (Fin (k+1)) ℂ, P ≠ 0 ∧
      ∀ i, eval (z i ∘ h) P = 0) →
    ∀ A : ι → Fin (k+1) × Fin (n+1) → ℂ, (∀ i j, ∑ l, A i (j,l) * z i l = 0) →
      ∃ Q : MvPolynomial (Fin (k+1) × Fin (n+1)) ℂ, Q ≠ 0 ∧ ∀ i, eval (A i) Q = 0

def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, d ≤ 2*k → k+2 ≤ d →
  ∀ (ι : Type), Countable ι → ∀ f : ι → AmbientForm (HSpace n) (2*k),
    (∀ i, let ω := f i
        (∀ z ∈ X, ‖ω z‖ ≤ 1) ∧ (∀ r : ℕ, ContDiff ℝ r ω) ∧
        (∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ)),
          HolLiftInto X U g → ∀ u ∈ U,
            let F := fun t => projPt (g t)
            let L := fderiv ℝ F u
            ∀ v : Fin (2*k+1) → HChartSpace d,
              extDeriv ω (F u) (fun i => L (v i)) = 0) ∧
        ∃ c : Chain (2*k) (HSpace n), ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c ∧
          (∀ α, OffDiagonalTest X d k α → period α c = 0) ∧ period ω c ≠ 0) →
    ∃ (K : ι → Set (Fin (n+1) → ℂ)) (r : ℕ) (P : Fin r → MvPolynomial (Fin (k+1)) ℂ),
      (∀ i, IsCompact (K i) ∧ ∀ z ∈ K i, z ≠ 0 ∧ projPt z ∈ X ∧ f i (projPt z) ≠ 0) ∧
      LinearIndependent ℂ P ∧
      ∀ F : Finset ι, ∃ b : (Fin (k+1) → Fin (n+1)) → Fin r → ℂ,
        (∀ h, ‖b h‖ = 1) ∧ ∀ i ∈ F, ∃ z ∈ K i, ∀ h, ∑ j, b h j * eval (z ∘ h) (P j) = 0

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro incidence finite n d X sm k h₁ h₂ ι hc f hf
  obtain ⟨K,r,P,hK,hP,tests⟩ := finite n d X sm k h₁ h₂ ι hc f hf
  let D := Fin (k+1) → Fin (n+1)
  let C := D → Fin r → ℂ
  let E := Fin (n+1) → ℂ
  let U : Set C := univ.pi (fun _ => Metric.sphere 0 1)
  have compact : IsCompact U := isCompact_univ_pi fun _ => isCompact_sphere _ _
  let Z : Set (C × E) := ⋂ h : D, {w | ∑ j, w.1 h j * eval (w.2 ∘ h) (P j) = 0}
  have closed : IsClosed Z := by
    refine isClosed_iInter fun h => isClosed_eq (continuous_finsetSum _ fun j _ => ?_) continuous_const
    refine Continuous.mul ?_ ((P j).continuous_eval.comp ?_)
    · exact (continuous_apply j).comp ((continuous_apply h).comp continuous_fst)
    · exact continuous_pi fun l => (continuous_apply (h l)).comp continuous_snd
  let S := fun i => Prod.fst '' ((U ×ˢ K i) ∩ Z)
  have cs (i) : IsClosed (S i) :=
    (((compact.prod (hK i).1).inter_right closed).image continuous_fst).isClosed
  have hits (F : Finset ι) : (U ∩ ⋂ i ∈ F, S i).Nonempty := by
    obtain ⟨b,hb,h⟩ := tests F
    have bu : b ∈ U := fun j _ => by simpa using hb j
    refine ⟨b,bu,mem_iInter₂.mpr fun i hi => ?_⟩
    obtain ⟨z,hz,h'⟩ := h i hi
    exact ⟨(b,z),⟨⟨bu,hz⟩,mem_iInter.mpr h'⟩,rfl⟩
  obtain ⟨b,hb,all⟩ := compact.inter_iInter_nonempty S cs hits
  have good (i) : ∃ z ∈ K i, ∀ h, ∑ j, b h j * eval (z ∘ h) (P j) = 0 := by
    obtain ⟨⟨b',z⟩,⟨⟨_,hz⟩,h⟩,e⟩ := mem_iInter.mp all i
    change b' = b at e
    subst b'
    have hall := mem_iInter.mp h
    exact ⟨z,hz,hall⟩
  choose z hz he using good
  have hz' (i) := (hK i).2 (z i) (hz i)
  refine ⟨z,hz',incidence n k ι z (fun i => (hz' i).1) ?_⟩
  intro h
  refine ⟨∑ j, b h j • P j,?_,?_⟩
  · intro eq
    have e : b h = 0 := funext (Fintype.linearIndependent_iff.mp hP _ eq)
    have pos : ‖b h‖ = 1 := by simpa using hb h (mem_univ h)
    simp [e] at pos
  intro i
  simp only [map_sum,smul_eval]
  exact he i h

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
