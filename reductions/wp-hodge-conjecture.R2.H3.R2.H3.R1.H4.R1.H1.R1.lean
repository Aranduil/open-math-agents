import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1
import Mathlib

-- Reduction wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H1.R1 of step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H1
-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405116
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/400606
-- Credit: @William7743 for smooth source descent and padding.

namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H1_R1
open OMA.S_wp_hodge_conjecture Set
open scoped ContDiff

/-!
H1 is the open geometric input. Fix a projection and a finite monomial
system before choosing the accuracy. At each accuracy one may change
the normalized equation and the detected cycle. Each point of the
cycle only has to be near a sample with small residual. No common
cycle class, mass bound or exact polynomial vanishing is required.

H2 extracts one algebraic support by compactness. A point off the
limiting hypersurface supplies a projection center, so its inverse
image in X misses the common zero locus of j+1 linear forms.

H3 transfers detection in a fixed neighborhood to a finite family of
smooth sources. The neighborhood and sources precede the choice of
degree and form. This part does not use Hodge type or rational periods.
-/

def H1 : Prop :=
  ∀ (n j : ℕ) (X : Set (HSpace n)), SmoothProj n (j+1) X →
  ∀ k : ℕ, k+1 ≤ j → j+1 = 2*k →
  ∀ α : AmbientForm (HSpace n) (2*k),
  ((∀ l : ℕ, ContDiff ℝ l α) ∧
  (∀ (V : Set (HChartSpace (j+1))) g, HolLiftInto X V g → ∀ y ∈ V,
    let f := fun t => projPt (g t)
    let D := fderiv ℝ f y
    (∀ v : Fin (2*k+1) → HChartSpace (j+1),
      extDeriv α (f y) (fun i => D (v i)) = 0) ∧
    ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (j+1),
      α (f y) (fun i => D (z • v i)) =
        (z ^ k * (star z) ^ k) * α (f y) (fun i => D (v i))) ∧
  (∀ u : Chain (2*k) (HSpace n), ChainIn X u → IsSmoothChain u → IsCycle u →
    ∃ q : ℚ, (q:ℂ) = period α u)) →
  (∃ u : Chain (2*k) (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
    period α u ≠ 0) →
  (∀ Y : Set (HSpace n), Y ⊆ X → SmallSupport n j Y → SmoothProj n j Y →
    ¬ (∃ u : Chain (2*k) (HSpace n), ChainIn Y u ∧ IsSmoothChain u ∧ IsCycle u ∧
    period α u ≠ 0)) →
  ∃ (m t : ℕ) (A : Fin (j+2) → Fin (n+1) → ℂ) (W : Fin m → Fin t → Fin (j+2)),
    let R := fun (z : Fin (n+1) → ℂ) i => ∑ l, A i l * z l
    let G := fun (u : Fin m → ℂ) (x : Fin (j+2) → ℂ) => ∑ i, u i * ∏ a, x (W i a)
    (∀ z, z ≠ 0 → projPt z ∈ X → ∃ i, R z i ≠ 0) ∧
    (∀ u, ‖u‖ = 1 → ∃ b, b 0 = 1 ∧ G u b ≠ 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ u, ‖u‖ = 1 ∧ ∃ c : Chain (2*k) (HSpace n),
      (IsSmoothChain c ∧ IsCycle c ∧ period α c ≠ 0) ∧ ChainIn X c ∧
      ∀ s, c s ≠ 0 → ∀ y, ∃ z, ‖z‖ = 1 ∧ projPt z ∈ X ∧
        ‖G u (R z)‖ ≤ ε ∧ dist (s y) (projPt z) ≤ ε

def H2 : Prop :=
  ∀ (n j q m t : ℕ) (Y : Set (HSpace n)), ProjAlg n Y →
  ∀ (A : Fin (j+2) → Fin (n+1) → ℂ) (W : Fin m → Fin t → Fin (j+2)),
    let R := fun (z : Fin (n+1) → ℂ) i => ∑ l, A i l * z l
    let G := fun (u : Fin m → ℂ) (x : Fin (j+2) → ℂ) => ∑ i, u i * ∏ a, x (W i a)
    (∀ z, z ≠ 0 → projPt z ∈ Y → ∃ i, R z i ≠ 0) →
    (∀ u, ‖u‖ = 1 → ∃ b, b 0 = 1 ∧ G u b ≠ 0) →
    ∀ P : Chain q (HSpace n) → Prop,
    (∀ ε : ℝ, 0 < ε → ∃ u, ‖u‖ = 1 ∧ ∃ c, P c ∧ ChainIn Y c ∧
      ∀ s, c s ≠ 0 → ∀ y, ∃ z, ‖z‖ = 1 ∧ projPt z ∈ Y ∧
        ‖G u (R z)‖ ≤ ε ∧ dist (s y) (projPt z) ≤ ε) →
    ∃ D ⊆ Y, SmallSupport n j D ∧
      ∀ U, IsOpen U → D ⊆ U → ∃ c, P c ∧ ChainIn (Y ∩ U) c

def H3 : Prop :=
  ∀ (n d h : ℕ) (X D : Set (HSpace n)), SmoothProj n d X →
  D ⊆ X → SmallSupport n h D →
  ∃ T, IsOpen T ∧ D ⊆ T ∧ ∃ (r m : ℕ) (M : Fin r → Set (HSpace m)) (F : Fin r → C(HSpace m,HSpace n)),
    (∀ i, SmoothProj m h (M i) ∧ MapsTo (F i) (M i) D ∧
      (∀ l : ℕ, ContDiff ℝ l (F i)) ∧
      ∀ (V : Set (HChartSpace h)) g, HolLiftInto (M i) V g → ∀ y ∈ V,
        ∃ W p u, HolLiftInto X (d := d) W p ∧ u ∈ W ∧ F i (projPt (g y)) = projPt (p u) ∧
          ∀ v : HChartSpace h, ∃ w : HChartSpace d, ∀ z : ℂ,
            fderiv ℝ (F i) (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
              fderiv ℝ (fun t => projPt (p t)) u (z • w)) ∧
    ∀ (q : ℕ),
    ∀ (β : AmbientForm (HSpace n) q), (∀ l : ℕ, ContDiff ℝ l β) →
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
      ∀ v : Fin (q+1) → HChartSpace d,
        extDeriv β (projPt (g y)) (fun i => fderiv ℝ (fun t => projPt (g t)) y (v i)) = 0) →
    ∀ c, ChainIn (X ∩ T) c → IsSmoothChain c → IsCycle c → period β c ≠ 0 →
      ∃ i u, ChainIn (M i) u ∧ IsSmoothChain u ∧ IsCycle u ∧
        period β (Finsupp.mapDomain (fun r : Simplex q (HSpace m) => (F i).comp r) u) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1.H1 := by
  intro concentrate extract transfer n j X sx k hk eq α reg hit avoid
  obtain ⟨m,t,A,W,free,indep,approx⟩ := concentrate n j X sx k hk eq α reg hit avoid
  obtain ⟨D,inc,small,near⟩ := extract n j (2*k) m t X sx.1 A W free indep
    (fun c => IsSmoothChain c ∧ IsCycle c ∧ period α c ≠ 0) approx
  obtain ⟨T,ot,dt,r,b,M,F,src,detect⟩ := transfer n (j+1) j X D sx inc small
  obtain ⟨c,⟨sc,zc,nz⟩,hc⟩ := near T ot dt
  obtain ⟨i,v,hv,sv,zv,read⟩ := detect (2*k) α reg.1
    (fun V g hg y hy => (reg.2.1 V g hg y hy).1) c hc sc zc nz
  exact ⟨D,b,M i,F i,inc,small,(src i).1,(src i).2.1,(src i).2.2.1,
    (src i).2.2.2,v,hv,sv,zv,read⟩

end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H1_R1
