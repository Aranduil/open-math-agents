import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
/-!
# Compactification over one simple plane equation

Only the projective model remains geometric. Its input is a homogeneous
rank-one locus over the base ring, intersected with one plane equation
having simple root in the second variable. It suffices to provide one
differentiable transverse curve through each marked point.

The Segre equations capture simultaneous rescaling, even if the original
polynomials are not bihomogeneous. A uniform simple-root neighborhood
then selects exactly one coefficient for every nearby projection value.
The chart argument derives submersivity from the transverse curves.

Projector rescaling from @William7743, with credits to @AnilAlapati and @matthewalbert-tech.
Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H3.R2.H1.lean
-/

open Filter Topology Set OMA.S_wp_hodge_conjecture MvPolynomial
open scoped ContDiff
namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-- Resolution along a marked smooth graph over a simple root. -/
def H1 : Prop :=
  ∀ (s n j : ℕ) (t a : ℂ) (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
  Transcendental L t →
  let V := fun m => Fin (m+1) → ℂ
  let D := Fin 3 × Fin (s+1) × Fin (n+1)
  ∀ Q : MvPolynomial Bool L,
  let q := fun u b => eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then u else b) Q
  q t a = 0 → deriv (q t) a ≠ 0 →
  ∀ U ∈ 𝓝 t, ∀ W ∈ 𝓝 a,
  ∀ (T : Set (MvPolynomial D L)) (Z : Set (HSpace s)) (G : C(HSpace s,HSpace n)),
  let R := fun u b (z : V s) (w : V n) => ∀ P ∈ T, eval₂Hom (algebraMap L ℂ)
    (fun i : D => ![1,u,b] i.1 * z i.2.1 * w i.2.2) P = 0
  (∀ P ∈ T, ∃ e, P.IsHomogeneous e) →
  (∀ x : D → ℂ, (∀ P ∈ T, eval₂Hom (algebraMap L ℂ) x P = 0) →
    ∃ (r : Fin 3 → ℂ) (z : V s) (w : V n), ∀ i, x i = r i.1 * z i.2.1 * w i.2.2) →
  SmoothProj s j Z →
  (∀ z : V s, z ≠ 0 → projPt z ∈ Z →
    ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (s+1)) ℂ),
    (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
    ∀ w, w ≠ 0 → projPt w ∈ Z → (fun i => eval w (P i)) ≠ 0 →
      projPt (fun i => eval w (P i)) = G (projPt w)) →
  (∀ z, z ≠ 0 → ∀ w, w ≠ 0 → (R t a z w ↔ projPt z ∈ Z ∧ projPt w = G (projPt z))) →
  ∃ (m : ℕ) (M : Set (HSpace m)) (F : HSpace m → HSpace n),
  SmoothProj m (j+1) M ∧
  (∀ z : V m, z ≠ 0 → projPt z ∈ M →
    ∃ σ : Fin (n+1) → Fin (m+1), z ∘ σ ≠ 0 ∧
    ∀ w, w ≠ 0 → projPt w ∈ M → w ∘ σ ≠ 0 → projPt (w ∘ σ) = F (projPt w)) ∧
  ∃ (N : Set (HSpace m)) (i : HSpace s → HSpace m) (p : HSpace m → ℂ),
  N ⊆ M ∧ MapsTo i Z N ∧ (∀ z ∈ Z, p (i z) = t) ∧ (∀ z ∈ Z, F (i z) = G z) ∧
  (∀ z ∈ Z, ∃ r : HSpace s → HSpace m, ContDiffAt ℝ ω r z ∧
    ∀ᶠ x in 𝓝 z, x ∈ Z → i x = r x) ∧
  (∀ z ∈ Z, N ∈ 𝓝[M] (i z) ∧ ContDiffAt ℝ ω p (i z) ∧
    ∃ l : ℂ → HSpace m, l t = i z ∧ DifferentiableAt ℝ l t ∧
      ∀ᶠ u in 𝓝 t, l u ∈ M ∧ p (l u) = u) ∧
  ∀ y ∈ N, ∃ b z w, p y ∈ U ∧ b ∈ W ∧ q (p y) b = 0 ∧ z ≠ 0 ∧ w ≠ 0 ∧ projPt w = F y ∧ R (p y) b z w

/-- A homogeneous rank-one model without bihomogeneity assumptions. -/
def H2 : Prop :=
  ∀ (s n : ℕ) (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
  let V := fun m => Fin (m+1) → ℂ
  let D := Fin 3 × Fin (s+1) × Fin (n+1)
  let h := fun u b => eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then u else b)
  ∀ E : Finset (MvPolynomial (Fin (s+1) ⊕ Fin (n+1)) (MvPolynomial Bool L)),
  ∃ T : Set (MvPolynomial D L), (∀ P ∈ T, ∃ e, P.IsHomogeneous e) ∧
  (∀ x : D → ℂ, (∀ P ∈ T, eval₂Hom (algebraMap L ℂ) x P = 0) →
    ∃ (r : Fin 3 → ℂ) (z : V s) (w : V n), ∀ i, x i = r i.1 * z i.2.1 * w i.2.2) ∧
  ∀ u b (z : V s) (w : V n), z ≠ 0 → w ≠ 0 →
  ((∀ P ∈ T, eval₂Hom (algebraMap L ℂ)
    (fun i : D => ![1,u,b] i.1 * z i.2.1 * w i.2.2) P = 0) ↔
    ∀ c d : ℂ, c ≠ 0 → d ≠ 0 → ∀ P ∈ E,
    eval₂Hom (h u b) (Sum.elim (c • z) (d • w)) P = 0)

/-- Recover a submersion chart from one transverse curve. -/
def H3 : Prop :=
  ∀ (m d : ℕ) (M : Set (HSpace m)) (x : HSpace m), SmoothProj m d M → x ∈ M →
  ∃ (a : HChartSpace d) (g : HChartSpace d → HSpace m),
    g a = x ∧ ContDiffAt ℝ ω g a ∧ Function.Injective (fderiv ℝ g a) ∧
    (∀ᶠ u in 𝓝 a, g u ∈ M) ∧
    (∀ W ∈ 𝓝 a, ∀ᶠ y in 𝓝 x, y ∈ M → y ∈ g '' W) ∧
    ∀ (t : ℂ) (p : HSpace m → ℂ), p x = t → ContDiffAt ℝ ω p x →
    (∃ l : ℂ → HSpace m, l t = x ∧ DifferentiableAt ℝ l t ∧
      ∀ᶠ u in 𝓝 t, l u ∈ M ∧ p (l u) = u) →
    Function.Surjective (fderiv ℝ (p ∘ g) a)

/-- One polynomial separates the marked branch on a product neighborhood. -/
def H4 : Prop :=
  ∀ (t a : ℂ) (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
  Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ →
  ∃ Q : MvPolynomial Bool L,
  let q := fun u b => eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then u else b) Q
  q t a = 0 ∧ deriv (q t) a ≠ 0 ∧
  ∃ U ∈ 𝓝 t, ∃ W ∈ 𝓝 a, ∀ u ∈ U, ∀ b ∈ W, ∀ c ∈ W,
    q u b = 0 → q u c = 0 → b = c

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro resolve segre chart simple s n j t a K L tr alg V h E Z G R sz reg graph
  obtain ⟨Q,hq,dq,U,tu,W,aw,uniq⟩ := simple t a K L alg
  obtain ⟨T,hom,rankOne,fibre⟩ := segre s n K L E
  let D := Fin 3 × Fin (s+1) × Fin (n+1)
  let S := fun u b (z : V s) (w : V n) => ∀ P ∈ T, eval₂Hom (algebraMap L ℂ)
    (fun i : D => ![1,u,b] i.1 * z i.2.1 * w i.2.2) P = 0
  have central : ∀ z, z ≠ 0 → ∀ w, w ≠ 0 →
      (S t a z w ↔ projPt z ∈ Z ∧ projPt w = G (projPt z)) := by
    intro z nz w nw
    apply (fibre t a z w nz nw).trans
    constructor
    · intro vanish
      apply (graph z nz w nw).mp
      simpa only [one_smul] using vanish 1 1 one_ne_zero one_ne_zero
    · intro eq c d nc nd
      apply (graph _ (smul_ne_zero nc nz) _ (smul_ne_zero nd nw)).mpr
      rwa [projPt_smul _ nc,projPt_smul _ nd]
  obtain ⟨m,M,F,sm,rows,N,i,p,sub,inc,base,agree,li,lp,lift⟩ :=
    resolve s n j t a K L tr Q hq dq U tu W aw T Z G hom rankOne sz reg central
  refine ⟨m,M,F,sm,rows,N,i,p,sub,inc,base,agree,?_,?_,?_⟩
  · intro z hz
    obtain ⟨r,dr,eq⟩ := li z hz
    obtain ⟨u,g,gu,dg,inj,near,cover,_⟩ := chart s j Z z sz hz
    rw [← gu] at dr eq
    refine ⟨u,g,gu,dg,inj,cover,(dr.comp u dg).congr_of_eventuallyEq ?_⟩
    filter_upwards [dg.continuousAt.eventually eq,near] with v e hv
    exact e hv
  · intro z hz
    obtain ⟨nb,dp,path⟩ := lp z hz
    obtain ⟨u,g,gu,dg,inj,near,cover,sur⟩ := chart m (j+1) M (i z) sm (sub (inc hz))
    refine ⟨u,g,gu,dg,inj,?_,?_,?_,sur t p (base _ hz) dp path⟩
    · have loc := eventually_nhdsWithin_iff.mp (show ∀ᶠ y in 𝓝[M] (i z), y ∈ N from nb)
      rw [← gu] at loc
      filter_upwards [near,dg.continuousAt.eventually loc] with w hw e
      exact e hw
    · intro D hD
      filter_upwards [cover D hD] with y hy yn
      exact hy (sub yn)
    · rw [← gu] at dp
      exact dp.comp u dg
  · filter_upwards [aw] with b hb y hy relations
    obtain ⟨c,z,w,pu,cw,qc,nz,nw,eq,van⟩ := lift y hy
    have bc := uniq _ pu b hb c cw (relations Q hq) qc
    subst c
    refine ⟨z,w,nz,nw,eq,?_⟩
    simpa only [one_smul] using (fibre _ _ _ _ nz nw).mp van 1 1 one_ne_zero one_ne_zero

end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
