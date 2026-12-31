import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R2.H2.R1.H1.R1.H2.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R2.H2.R1.H1.R1.H2
-- Credit: @Zihanbubu

namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1

/-!
## Descent by one dimension with a loss of at most one period

Use a smooth projective source of dimension d-1. Its image need not be
smooth. Require only d independent rational directions of the pulled back
real cochain on Hodge cycles. No representative of any of the original
d+1 classes is prescribed on that source. Local homogeneous presentations are required
only over the source, allowing a resolution map with positive dimensional
fibres. An ambient continuous extension suffices for the chain map.

The first input concerns top classes and divisors. The second concerns
images of low dimensional projective sets independently of cohomology.
The last is the geometric descent problem for codimension at least two.
Taking a smooth general hyperplane alone may miss primitive periods.
The chain operations follow @William7743's Route04 construction in #400093.
-/
open OMA.S_wp_hodge_conjecture Module Submodule Set
open scoped Classical

def H1 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k ≤ d, d ≤ k+1 →
    let V := HSpace n
    let W := span ℚ {c : Chain (2*k) V |
      ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c} ⊓
      ⨅ ω : {ω // OffDiagonalTest X d k ω},
        LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
    W ≤ span ℚ {c : Chain (2*k) V | ∃ b, ChainIn X b ∧ boundary (2*k) b = c} ⊔
      span ℚ {c : Chain (2*k) V | ∃ Z ⊆ X, SmallSupport n k Z ∧ ChainIn Z c ∧ IsCycle c}

def H2 : Prop :=
  ∀ m n d Y, SmoothProj m d Y → ∀ h : C(HSpace m,HSpace n),
    (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Y →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = h (projPt w)) →
    ∀ k, ∀ Z ⊆ Y, SmallSupport m k Z → SmallSupport n k (h '' Z)

def H3 : Prop :=
  ∀ n d X, SmoothProj n d X → ∀ k, k+2 ≤ d →
    let W := fun m j (Y : Set (HSpace m)) =>
      span ℚ {c : Chain (2*k) (HSpace m) |
        ChainIn Y c ∧ IsSmoothChain c ∧ IsCycle c} ⊓
        ⨅ ω : {ω // OffDiagonalTest Y j k ω},
          LinearMap.ker (Finsupp.linearCombination ℚ (simplexPeriod ω.val))
    ∀ f : Chain (2*k) (HSpace n) →ₗ[ℚ] ℝ,
    (∀ b, ChainIn X b → f (boundary (2*k) b) = 0) →
    (∃ c : Fin (d+1) → Chain (2*k) (HSpace n),
      (∀ i, c i ∈ W n d X) ∧ LinearIndependent ℚ (f ∘ c)) →
    ∃ m Y, SmoothProj m (d-1) Y ∧ ∃ h : C(HSpace m,HSpace n),
      MapsTo h Y X ∧
      (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Y →
        ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
          (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
          ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Y →
            (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
            projPt (fun i => MvPolynomial.eval w (P i)) = h (projPt w)) ∧
      let g := f.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) (HSpace m) => h.comp s))
      ∃ a : Fin (d-1+1) → Chain (2*k) (HSpace m),
        (∀ i, a i ∈ W m (d-1) Y) ∧ LinearIndependent ℚ (g ∘ a)

lemma push_in {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j : ℕ} {X : Set E} {Y : Set F} {h : C(E,F)} (hh : MapsTo h X Y)
    {c : Chain j E} (hc : ChainIn X c) :
    ChainIn Y (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => h.comp s) c) := by
  intro s hs u
  rw [Finsupp.lmapDomain_apply] at hs
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact hh (hc v (Finsupp.mem_support_iff.mp hv) u)

lemma push_bd {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (h : C(E,F)) (j : ℕ) (c : Chain (j+1) E) :
    boundary j (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (j+1) E => h.comp s) c) =
      Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => h.comp s) (boundary j c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | single s q =>
    rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    simp only [boundary,Finsupp.linearCombination_single,map_smul,map_sum]
    simp only [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single] <;> rfl

lemma push_cycle {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (h : C(E,F)) {j : ℕ} {c : Chain j E} (hc : IsCycle c) :
    IsCycle (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => h.comp s) c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j _ = 0
    rw [push_bd,hc,map_zero]

set_option maxHeartbeats 1300000 in
theorem main : H1 → H2 → H3 →
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1.H2 := by
  intro base imageSmall step n d
  induction d using Nat.strong_induction_on generalizing n with
  | h d ih =>
    intro X sm k hk V W f closed rich
    by_cases lo : d ≤ k+1
    · obtain ⟨c,mem,li⟩ := rich
      obtain ⟨Z,z,s,a,i,t,u⟩ : ∃ Z ⊆ X, SmallSupport n k Z ∧
          ∃ a : Chain (2*k) V, ChainIn Z a ∧ IsCycle a ∧ f a ≠ 0 := by
        by_contra! bad
        have kill : W ≤ f.ker := by
          apply le_trans (base n d X sm k hk lo)
          apply sup_le
          · apply span_le.mpr
            rintro _ ⟨b,hb,rfl⟩
            exact LinearMap.mem_ker.mpr (closed b hb)
          apply span_le.mpr
          rintro a ⟨Z,z,s,i,t⟩
          exact LinearMap.mem_ker.mpr (bad Z z s a i t)
        exact li.ne_zero 0 (LinearMap.mem_ker.mp (kill (mem 0)))
      refine ⟨Z,z,s,?_⟩
      intro U _ zu
      exact ⟨a,fun v hv y => ⟨z (i v hv y),zu (i v hv y)⟩,t,u⟩
    obtain ⟨m,Y,sy,h,hy,regular,hyperiod⟩ := step n d X sm k (by omega) f closed rich
    let g := f.comp (Finsupp.lmapDomain ℚ ℚ (fun s : Simplex (2*k) (HSpace m) => h.comp s))
    have cg : ∀ b, ChainIn Y b → g (boundary (2*k) b) = 0 := by
      intro b hb
      unfold g
      rw [LinearMap.comp_apply,← push_bd]
      exact closed _ (push_in hy hb)
    obtain ⟨Z,z,s,near⟩ := ih (d-1) (by omega) m Y sy k (by omega) g cg hyperiod
    refine ⟨h '' Z,image_subset_iff.mpr (fun _ a => hy (z a)),
      imageSmall m n _ Y sy h regular k Z z s,?_⟩
    intro U ou su
    obtain ⟨a,i,t,u⟩ := near (h ⁻¹' U) (ou.preimage h.continuous) (image_subset_iff.mp su)
    have map : MapsTo h (Y ∩ h ⁻¹' U) (X ∩ U) := fun _ a => ⟨hy a.1,a.2⟩
    exact ⟨_,push_in map i,push_cycle h t,u⟩

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R2_H2_R1_H1_R1_H2_R1
