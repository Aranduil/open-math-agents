import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Source credits for reused arguments appear with the corresponding lemmas.
/-!
# Regularity of holomorphic maps on smooth projective sources

The proof works in the ambient projector model of the statement.
It derives polynomial relations by sampling homogeneous functions on compact charts.
It then recovers rational formulas by choosing a finite projection transverse along
the entire prescribed fibre. The final section selects this projection by a measure
argument, including when the chosen point lies over the exceptional locus.
-/

section
-- Credit: @drdedge.
/-!
# Algebraicity via sampling the projective graph

H1 has no differentiability assumption on the map. It asks for
regularity from polynomial dependence of every a+2 linear coordinates
on the affine cone of the graph.

H2 packages local lifts into finitely many charts by compactness.
H3 uses O(k^(2a)) samples testing every form of degree 2k².
The 1/k mesh is important here. On the naive 1/k² mesh the exponent
would double. H4 converts this sharp growth exponent into polynomial
dependence by counting homogeneous monomials.
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace ProjectiveGraph

/-- The algebraic input. On a smooth connected projective source,
show that a continuous projective graph with Segre cone of dimension
at most a+1 is regular. This bound is stated via polynomial dependence. -/
def H1 : Prop :=
  ∀ (m n a : ℕ) (X : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
  SmoothProj m a X →
  let V := EuclideanSpace ℂ (Fin (m+1) × Fin (n+1))
  let C := {v : EuclideanSpace ℂ (Fin (m+1) × Fin (n+1)) | ∃ x ∈ X,
    ∃ (z : Fin (m+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
      projPt z = x ∧ projPt w = F x ∧ ∀ i, v i = z i.1 * w i.2}
  let Reg := fun m (U : Set (HSpace m)) (F : C(HSpace m,HSpace n)) =>
    ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ U →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ U → (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
        projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
  (∀ x ∈ X, ∃ w, w ≠ 0 ∧ projPt w = F x) →
  (∀ L : Fin (a+2) → V →L[ℂ] ℂ, ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧
      ∀ v ∈ C, MvPolynomial.eval (fun i => L i v) P = 0) → Reg m X F

/-- A finite family of normalized holomorphic Segre representatives.
The smaller closed balls cover the graph up to nonzero scaling. -/
def H2 : Prop :=
  ∀ (m n a : ℕ) (X : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
  SmoothProj m a X →
  let V := EuclideanSpace ℂ (Fin (m+1) × Fin (n+1))
  let C := {v : EuclideanSpace ℂ (Fin (m+1) × Fin (n+1)) | ∃ x ∈ X,
    ∃ (z : Fin (m+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
      projPt z = x ∧ projPt w = F x ∧ ∀ i, v i = z i.1 * w i.2}
  (∀ (W : Set (HChartSpace a)) g, HolLiftInto X W g → ∀ x ∈ W,
    ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y))) →
  (∀ x ∈ X, ∃ w, w ≠ 0 ∧ projPt w = F x) ∧
  ∃ (r : ℕ) (g : Fin r → (Fin a → ℂ) → V),
    (∀ i, DifferentiableOn ℂ (g i) (ball 0 2)) ∧
    (∀ i, ∀ x ∈ ball (0 : Fin a → ℂ) 2, g i x ∈ C ∧ 1 ≤ ‖g i x‖ ∧ ‖g i x‖ ≤ 2) ∧
    (∀ v ∈ C, ∃ i, ∃ x ∈ closedBall (0 : Fin a → ℂ) 1, ∃ c : ℂ, c ≠ 0 ∧ v = c • g i x)

/-- An analytic family of representatives in a normalized annulus
has finite samples detecting every homogeneous form of degree 2k².
The samples may depend on k but do not depend on the form. -/
def H3 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (C : Set V)
    (a r : ℕ) (g : Fin r → (Fin a → ℂ) → V),
    (∀ i, DifferentiableOn ℂ (g i) (ball 0 2)) →
    (∀ i, ∀ x ∈ ball (0 : Fin a → ℂ) 2, g i x ∈ C ∧ 1 ≤ ‖g i x‖ ∧ ‖g i x‖ ≤ 2) →
    (∀ v ∈ C, ∃ i, ∃ x ∈ closedBall (0 : Fin a → ℂ) 1, ∃ c : ℂ, c ≠ 0 ∧ v = c • g i x) →
    ∃ B : ℕ, ∀ k : ℕ, 0 < k → ∃ S : Finset V, ↑S ⊆ C ∧ S.card ≤ B * k^(2*a) ∧
      ∀ p : V → ℂ, Differentiable ℂ p → (∀ (c : ℂ) v, p (c • v) = c^(2*(k*k)) * p v) →
      (∀ v ∈ S, p v = 0) → ∀ v ∈ C, p v = 0

/-- Count homogeneous monomials at one sufficiently large degree.
The conclusion is polynomial dependence of every list of a+2 linear
coordinates on the affine cone. -/
def H4 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (C : Set V) (a : ℕ),
    (∃ B : ℕ, ∀ k : ℕ, 0 < k → ∃ S : Finset V, ↑S ⊆ C ∧ S.card ≤ B * k^(2*a) ∧
      ∀ p : V → ℂ, Differentiable ℂ p → (∀ (c : ℂ) v, p (c • v) = c^(2*(k*k)) * p v) →
      (∀ v ∈ S, p v = 0) → ∀ v ∈ C, p v = 0) →
    ∀ L : Fin (a+2) → V →L[ℂ] ℂ, ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧
      ∀ v ∈ C, MvPolynomial.eval (fun i => L i v) P = 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro regular charts sample depend m n a X F sx Reg lifts
  obtain ⟨projective,r,g,dg,bound,cover⟩ := charts m n a X F sx lifts
  exact regular m n a X F sx projective (depend _ _ a (sample _ _ a r g dg bound cover))

end ProjectiveGraph
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2. Credit: @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H1.R2.H2.lean#L1447-L1532
-- Compactness and scaling proof from @chrisneeley.
/-!
# Finite normalized charts for a projective graph

In each chart normalize the target by a fixed coordinate. This lets
us differentiate the same lift at every point even when the witnesses
vary with the point. Form the tensor product and rescale by constants
in the domain and image. Compactness gives a finite subcover.
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GraphAtlas

variable {m n a d : ℕ}
-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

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

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [GraphAtlas.eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

noncomputable def coord (k : Fin (n+1)) (x : HSpace n) (i : Fin (n+1)) : ℂ :=
  x (i,k) / x (k,k)

lemma diagonal {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt z (k,k) ≠ 0 := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  exact div_ne_zero (mul_ne_zero hk (star_ne_zero.mpr hk)) (normSum_ne_zero' nz)

lemma normalize {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    coord k (projPt z) = (z k)⁻¹ • z := by
  have nz : z ≠ 0 := fun h => hk (congrFun h k)
  have nd := normSum_ne_zero' nz
  have ns := star_ne_zero.mpr hk
  funext i
  change (z i * star (z k) / _) / (z k * star (z k) / _) = (z k)⁻¹ * z i
  field_simp

lemma normalize_point {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (hk : z k ≠ 0) :
    projPt (coord k (projPt z)) = projPt z := by
  rw [normalize hk,projPt_smul _ (inv_ne_zero hk)]

lemma nonzero_at {k : Fin (n+1)} {z : Fin (n+1) → ℂ} (h : projPt z (k,k) ≠ 0) :
    z k ≠ 0 := by
  intro e
  apply h
  simp [projPt,e]

-- Real differentiability uses the coordinate calculation in
-- RouteEight.TaylorRead.projective_analytic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H2.lean#L1325-L1339
lemma projector_diff {z : Fin (n+1) → ℂ} (nz : z ≠ 0) :
    DifferentiableAt ℝ projPt z := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).differentiableAt
  have h (j k : Fin (n+1)) :
      DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (e j).mul (Complex.conjCLE.differentiableAt.comp z (e k))
  have d : DifferentiableAt ℝ (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    DifferentiableAt.fun_sum fun j _ => h j j
  simp only [projPt,div_eq_mul_inv]
  exact (h i.1 i.2).mul (d.inv (normSum_ne_zero' nz))

lemma coord_diff {k : Fin (n+1)} {x : HSpace n} (nk : x (k,k) ≠ 0) :
    DifferentiableAt ℝ (coord k) x := by
  apply differentiableAt_pi.mpr
  intro i
  have e (j : Fin (n+1)) : DifferentiableAt ℝ (fun a : HSpace n => a (j,k)) x :=
    (ContinuousLinearMap.proj (R:=ℝ)
      (φ:=fun _ : Fin (n+1) × Fin (n+1) => ℂ) (j,k)).differentiableAt
  simp only [coord,div_eq_mul_inv]
  exact (e i).mul ((e k).inv nk)

lemma chart_coord {k : Fin (n+1)} {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (hk : g x k ≠ 0) :
    DifferentiableAt ℂ (coord k ∘ (projPt ∘ g)) x := by
  have e : DifferentiableAt ℂ (fun t => g t k) x := (differentiableAt_pi.mp hg) k
  refine (e.inv hk |>.smul hg).congr_of_eventuallyEq ?_
  filter_upwards [e.continuousAt.eventually_ne hk] with y hy
  exact normalize hy

lemma chart_proj {g : HChartSpace d → Fin (n+1) → ℂ}
    {x : HChartSpace d} (hg : DifferentiableAt ℂ g x) (nz : g x ≠ 0) :
    DifferentiableAt ℝ (projPt ∘ g) x :=
  (GraphAtlas.projector_diff nz).comp x (hg.restrictScalars ℝ)

/-- All nonzero representatives in the same projector fibre are proportional. -/
lemma proportional {z w : Fin (n+1) → ℂ} (_hz : z ≠ 0) (hw : w ≠ 0)
    (eq : projPt z = projPt w) : ∃ c : ℂ, c ≠ 0 ∧ z = c • w := by
  obtain ⟨k,hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have nk : z k ≠ 0 := nonzero_at (eq.symm ▸ diagonal hk)
  have e := congrArg (coord k) eq
  rw [normalize nk,normalize hk] at e
  exact ⟨z k * (w k)⁻¹,mul_ne_zero nk (inv_ne_zero hk),by
    rw [mul_smul,← e,smul_inv_smul₀ nk]⟩

abbrev Ambient (m n : ℕ) := EuclideanSpace ℂ (Fin (m+1) × Fin (n+1))

def fibre (F : C(HSpace m,HSpace n)) (x : HSpace m) (v : Ambient m n) : Prop :=
  ∃ (z : Fin (m+1) → ℂ) (w : Fin (n+1) → ℂ), z ≠ 0 ∧ w ≠ 0 ∧
    projPt z = x ∧ projPt w = F x ∧ ∀ i, v i = z i.1 * w i.2

variable {F : C(HSpace m,HSpace n)} {X : Set (HSpace m)}

lemma fibre_ne {x : HSpace m} {v : Ambient m n} (h : fibre F x v) : v ≠ 0 := by
  obtain ⟨z,w,nz,nw,_,_,e⟩ := h
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨j,hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact nw (funext h)
  intro zero
  have t := e (i,j)
  rw [zero] at t
  exact mul_ne_zero hi hj t.symm

lemma fibre_scale {x : HSpace m} {v : Ambient m n} (h : fibre F x v)
    {c : ℂ} (nc : c ≠ 0) : fibre F x (c • v) := by
  obtain ⟨z,w,nz,nw,ez,ew,e⟩ := h
  refine ⟨c • z,w,smul_ne_zero nc nz,nw,(projPt_smul z nc).trans ez,ew,fun i => ?_⟩
  change c * v i = c * z i.1 * w i.2
  rw [e,mul_assoc]

lemma fibre_eq {x : HSpace m} {v u : Ambient m n} (h : fibre F x v)
    (h' : fibre F x u) : ∃ c : ℂ, c ≠ 0 ∧ v = c • u := by
  obtain ⟨z,w,nz,nw,ez,ew,e⟩ := h
  obtain ⟨z',w',nz',nw',ez',ew',e'⟩ := h'
  obtain ⟨c,nc,rfl⟩ := proportional nz nz' (ez.trans ez'.symm)
  obtain ⟨d,nd,rfl⟩ := proportional nw nw' (ew.trans ew'.symm)
  refine ⟨c*d,mul_ne_zero nc nd,PiLp.ext fun i => ?_⟩
  change v i = c*d*u i
  rw [e,e']
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

lemma local_lifts {W : Set (HChartSpace a)} {g : HChartSpace a → Fin (m+1) → ℂ}
    (hg : HolLiftInto X W g)
    (lift : ∀ x ∈ W, ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y)))
    {x : HChartSpace a} (hx : x ∈ W) :
    ∃ B : HChartSpace a → Ambient m n, ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ B y ∧ projPt (g y) ∈ X ∧ fibre F (projPt (g y)) (B y) := by
  obtain ⟨f,_,law⟩ := lift x hx
  obtain ⟨nz,eq⟩ := law.self_of_nhds
  obtain ⟨k,hk⟩ : ∃ k, f x k ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  let A := F ∘ (projPt ∘ g)
  let R := coord k ∘ A
  let T := fun y (i : Fin (m+1) × Fin (n+1)) => g y i.1 * R y i.2
  let L := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (m+1) × Fin (n+1) => ℂ)).symm
  have ca : ContinuousAt A x := F.continuous.continuousAt.comp
    (chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds hx)) (hg.2.2 x hx).1).continuousAt
  have nk : A x (k,k) ≠ 0 := by
    rw [show A x = projPt (f x) from eq.symm]
    exact diagonal hk
  have ck : ContinuousAt (fun y => A y (k,k)) x := (continuous_apply _).continuousAt.comp ca
  refine ⟨L ∘ T,?_⟩
  filter_upwards [ck.eventually_ne nk,hg.1.mem_nhds hx] with y ny hy
  obtain ⟨b,db,lb⟩ := lift y hy
  obtain ⟨nb,eb⟩ := lb.self_of_nhds
  have e : A y = projPt (b y) := eb.symm
  rw [e] at ny
  have h := nonzero_at ny
  have dr : DifferentiableAt ℂ R y := by
    refine (chart_coord db h).congr_of_eventuallyEq ?_
    exact lb.mono fun t ht => congrArg (coord k) ht.2.symm
  have dt : DifferentiableAt ℂ T y := differentiableAt_pi.mpr fun i =>
    (differentiableAt_pi.mp (hg.2.1.differentiableAt (hg.1.mem_nhds hy)) i.1).mul
      (differentiableAt_pi.mp dr i.2)
  refine ⟨L.differentiableAt.comp y dt,(hg.2.2 y hy).2,g y,R y,(hg.2.2 y hy).1,?_,rfl,?_,fun _ => rfl⟩
  · change coord k (A y) ≠ 0
    rw [e,normalize h]
    exact smul_ne_zero (inv_ne_zero h) nb
  · change projPt (coord k (A y)) = A y
    rw [e,normalize_point h]

/-- Center a lift at the chart point and rescale both source and image
so that all charts have the same radii and norm bounds. -/
lemma shrink {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {B : E → V} {x : E} (nz : 0 < ‖B x‖)
    {Q : E → V → Prop}
    (near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ B y ∧ Q y (B y))
    (scale : ∀ y v, Q y v → ∀ c : ℂ, c ≠ 0 → Q y (c • v)) :
    ∃ H : E → V, DifferentiableOn ℂ H (ball 0 2) ∧
      (∀ t ∈ ball (0 : E) 2, (∃ y, Q y (H t)) ∧ 1 ≤ ‖H t‖ ∧ ‖H t‖ ≤ 2) ∧
      ∀ᶠ y in 𝓝 x, ∃ t ∈ closedBall (0 : E) 1, Q y (H t) := by
  let c := Complex.ofReal (3 / (2 * ‖B x‖))
  have cn : ‖c‖ = 3 / (2 * ‖B x‖) := Complex.norm_of_nonneg (by positivity)
  have nc : c ≠ 0 := norm_pos_iff.mp (by rw [cn]; positivity)
  let G := fun y => c • B y
  have gx : ‖G x‖ = 3/2 := by
    rw [show G x = c • B x from rfl,norm_smul,cn]
    field_simp
  have cg : ContinuousAt (fun y => ‖G y‖) x :=
    (continuousAt_const.smul near.self_of_nhds.1.continuousAt).norm
  have bounds := cg.preimage_mem_nhds (Ioo_mem_nhds
    (show 1 < ‖G x‖ by rw [gx];norm_num) (show ‖G x‖ < 2 by rw [gx];norm_num))
  obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem near bounds)
  let b := Complex.ofReal (r/2)
  have bn : ‖b‖ = r/2 := Complex.norm_of_nonneg (by positivity)
  have nb : b ≠ 0 := norm_pos_iff.mp (by rw [bn]; positivity)
  let h := fun t : E => x + b • t
  have hb (t : E) (ht : t ∈ ball 0 2) : h t ∈ ball x r := by
    rw [mem_ball,dist_eq_norm,show h t = x + b • t from rfl,add_sub_cancel_left,norm_smul,bn]
    rw [mem_ball,dist_zero_right] at ht
    nlinarith
  refine ⟨G ∘ h,?_,?_,?_⟩
  · intro t ht
    have d : DifferentiableAt ℂ h t := differentiableAt_const _ |>.add
      (differentiableAt_const _ |>.smul differentiableAt_id)
    have db : DifferentiableAt ℂ B (h t) := (sub (hb t ht)).1.1
    exact ((differentiableAt_const c |>.smul db).comp t d).differentiableWithinAt
  · intro t ht
    obtain ⟨⟨_,fy⟩,lo,hi⟩ := sub (hb t ht)
    exact ⟨⟨_,scale _ _ fy _ nc⟩,lo.le,hi.le⟩
  · let u := fun y => b⁻¹ • (y-x)
    have cu : ContinuousAt u x := continuousAt_const.smul (continuousAt_id.sub continuousAt_const)
    have ux : u x = 0 := by simp [u]
    have nu : ∀ᶠ y in 𝓝 x, u y ∈ closedBall 0 1 := cu.preimage_mem_nhds
      (ux.symm ▸ closedBall_mem_nhds (0 : E) one_pos)
    filter_upwards [near,nu] with y hy hyu
    refine ⟨u y,hyu,?_⟩
    have he : h (u y) = y := by
      unfold u h
      rw [smul_inv_smul₀ nb,add_sub_cancel]
    rw [Function.comp_apply,he]
    exact scale _ _ hy.2 _ nc

/-- Center a lift at the chart point and rescale both source and image
so that all charts have the same radii and norm bounds. -/
lemma uniform_lift {g : HChartSpace a → Fin (m+1) → ℂ}
    {B : HChartSpace a → Ambient m n} {x : HChartSpace a}
    (near : ∀ᶠ y in 𝓝 x,
      DifferentiableAt ℂ B y ∧ projPt (g y) ∈ X ∧ fibre F (projPt (g y)) (B y)) :
    ∃ H : HChartSpace a → Ambient m n,
      DifferentiableOn ℂ H (ball 0 2) ∧
      (∀ t ∈ ball (0 : HChartSpace a) 2, (∃ z ∈ X, fibre F z (H t)) ∧
        1 ≤ ‖H t‖ ∧ ‖H t‖ ≤ 2) ∧
      ∀ᶠ y in 𝓝 x, ∃ t ∈ closedBall (0 : HChartSpace a) 1, fibre F (projPt (g y)) (H t) := by
  have nz : 0 < ‖B x‖ := norm_pos_iff.mpr (fibre_ne near.self_of_nhds.2.2)
  obtain ⟨H,dH,hH,cover⟩ := shrink (B := B) (x := x) nz
    (Q := fun y v => projPt (g y) ∈ X ∧ fibre F (projPt (g y)) v)
    near (fun _ _ h _ nc => ⟨h.1,fibre_scale h.2 nc⟩)
  refine ⟨H,dH,?_,?_⟩
  · intro t ht
    obtain ⟨⟨y,hy,fy⟩,bd⟩ := hH t ht
    exact ⟨⟨_,hy,fy⟩,bd⟩
  · filter_upwards [cover] with y hy
    obtain ⟨t,ht,_,ft⟩ := hy
    exact ⟨t,ht,ft⟩

lemma local_chart (sx : SmoothProj m a X)
    (lift : ∀ (W : Set (HChartSpace a)) g, HolLiftInto X W g → ∀ x ∈ W,
      ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
        ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y)))
    {z : HSpace m} (hz : z ∈ X) :
    ∃ H : HChartSpace a → Ambient m n,
      DifferentiableOn ℂ H (ball 0 2) ∧
      (∀ t ∈ ball (0 : HChartSpace a) 2, (∃ z ∈ X, fibre F z (H t)) ∧
        1 ≤ ‖H t‖ ∧ ‖H t‖ ≤ 2) ∧
      ∀ᶠ y in 𝓝 z, y ∈ X → ∃ t ∈ closedBall (0 : HChartSpace a) 1, fibre F y (H t) := by
  obtain ⟨W,V,g,h,hg,op,hv,im,inv,e,_⟩ := sx.2.2 z hz
  have hw : h z ∈ W := by
    obtain ⟨x,hx,rfl⟩ := (show z ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨hz,hv⟩)
    rwa [e x hx]
  obtain ⟨B,near⟩ := local_lifts hg (lift W g hg) hw
  obtain ⟨H,dH,bH,rep⟩ := uniform_lift near
  have ret := eventually_nhdsWithin_iff.mp ((inv z ⟨hz,hv⟩).tendsto.eventually rep)
  refine ⟨H,dH,bH,?_⟩
  filter_upwards [ret,op.mem_nhds hv] with y hy vy xy
  obtain ⟨t,ht,fy⟩ := hy ⟨xy,vy⟩
  refine ⟨t,ht,?_⟩
  obtain ⟨u,hu,eu⟩ := (show y ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨xy,vy⟩)
  rw [← eu,e u hu] at fy
  rwa [← eu]

end GraphAtlas
open GraphAtlas

theorem chartCover : ProjectiveGraph.H2 := by
  classical
  intro m n a X F sx V C lift
  have atlas := fun z : X => local_chart sx lift z.property
  choose H dH bH near using atlas
  choose U law op mem using fun z => _root_.eventually_nhds_iff.mp (near z)
  have covers : X ⊆ ⋃ z, U z := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem ⟨z,hz⟩⟩
  obtain ⟨S,cover⟩ := (projective_compact sx.1).elim_finite_subcover U op covers
  let e := Fintype.equivFin S
  refine ⟨?_,Fintype.card S,fun i => H (e.symm i).val,fun i => dH _,fun i => bH _,?_⟩
  · intro x hx
    obtain ⟨t,_,_,w,_,nw,_,ew,_⟩ := law ⟨x,hx⟩ x (mem ⟨x,hx⟩) hx
    exact ⟨w,nw,ew⟩
  · rintro v ⟨x,hx,hv⟩
    obtain ⟨z,hz,uz⟩ := mem_iUnion₂.mp (cover hx)
    obtain ⟨t,ht,h⟩ := law z x uz hx
    refine ⟨e ⟨z,hz⟩,t,ht,?_⟩
    dsimp only
    rw [e.symm_apply_apply]
    exact fibre_eq hv h
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3. Credit: @drdedge.
/-!
# Sampling forms on an analytic cone

A form of degree 2k² is determined on the cone by O(k^(2a)) values,
where a is the complex chart dimension. At a maximum of its weighted
norm, multiply by the exponential of a complex linear functional to
cancel first order norm growth. On a ball of radius 1/(4k), the
remaining growth is bounded by a constant. Schwarz then excludes a
zero at distance at most 1/(32k) unless the maximum vanishes. A single
grid therefore works simultaneously for all the forms.
-/
open Filter Topology Set Metric
open scoped InnerProductSpace

namespace Sampling

variable {V E : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable def tilt (k : ℕ) (v w : V) : ℂ :=
  Complex.exp (Complex.ofReal (-(↑(k*k) : ℝ) * 2 / ‖v‖^2) * innerSL ℂ v (w-v))

@[simp] lemma tilt_self (k : ℕ) (v : V) : tilt k v v = 1 := by
  simp [tilt]

/-- Holomorphic compensation cancels first order growth of the norm
at a peak. The cost on a ball of radius 1/k is bounded independently
of the degree 2k². -/
lemma tilt_cost {k : ℕ} (hk : 0 < k) {v w : V} (hv : 1 ≤ ‖v‖) (dw : ‖w-v‖ ≤ 1/(k:ℝ)) :
    ‖w‖^(2*(k*k)) * ‖tilt k v w‖ ≤ ‖v‖^(2*(k*k)) * 3 := by
  let A := 2 * (innerSL ℂ v (w-v)).re / ‖v‖^2
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hv' : 0 < ‖v‖ := by linarith
  have eq : ‖w‖^2 = ‖v‖^2 + 2 * (innerSL ℂ v (w-v)).re + ‖w-v‖^2 := by
    have e := norm_add_sq (𝕜 := ℂ) v (w-v)
    rw [add_sub_cancel] at e
    exact e
  have bd : ‖w-v‖^2 ≤ ‖v‖^2 * (1/((k*k:ℕ):ℝ)) := by
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) dw 2)
    rw [div_pow,one_pow,Nat.cast_mul,← pow_two]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hv)
  have key : ‖w‖^2 ≤ ‖v‖^2 * Real.exp (A + 1/((k*k:ℕ):ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (sq_nonneg ‖v‖))
    have e : ‖v‖^2 * A = 2 * (innerSL ℂ v (w-v)).re := by
      unfold A
      field_simp
    rw [mul_add,mul_add,e,mul_one,eq]
    linarith
  have htilt : ‖tilt k v w‖ = Real.exp (-(↑(k*k) : ℝ) * A) := by
    rw [tilt,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    unfold A
    congr 1
    ring
  rw [pow_mul ‖w‖ 2 (k*k),pow_mul ‖v‖ 2 (k*k),htilt]
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg _) key (k*k)) (Real.exp_pos _).le)
  rw [mul_pow,mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have nz : ((k*k:ℕ):ℝ) ≠ 0 := by positivity
  rw [show ((k*k:ℕ):ℝ) * (A + 1/((k*k:ℕ):ℝ)) + -((k*k:ℕ):ℝ) * A = 1 by field_simp; ring]
  linarith [Real.exp_one_lt_d9]

lemma peak {k : ℕ} (hk : 0 < k) {g : E → V}
    (dg : DifferentiableOn ℂ g (ball 0 2)) (hg : ∀ y ∈ ball (0:E) 2, 1 ≤ ‖g y‖ ∧ ‖g y‖ ≤ 2)
    {p : V → ℂ} (dp : Differentiable ℂ p) {x y : E} (hx : x ∈ closedBall (0:E) 1)
    (d : dist y x ≤ 1 / (32*(k:ℝ))) (zero : p (g y) = 0)
    (mx : ∀ z ∈ ball (0:E) 2, ‖p (g z)‖ * ‖g x‖^(2*(k*k)) ≤ ‖p (g x)‖ * ‖g z‖^(2*(k*k))) :
    p (g x) = 0 := by
  have kp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have pos : 0 < (k:ℝ) := by linarith
  let r := 1 / (4*(k:ℝ))
  have pr : 0 < r := by unfold r; positivity
  have sr : r ≤ 1 := by unfold r; rw [div_le_iff₀ (by positivity)]; linarith
  have sub : ball x 1 ⊆ ball (0:E) 2 := by
    intro z hz
    exact (dist_triangle z x 0).trans_lt (by linarith [mem_ball.mp hz,mem_closedBall.mp hx])
  have sx := sub (mem_ball_self one_pos)
  have gx := hg x sx
  have lip : ∀ z ∈ ball x r, ‖g z - g x‖ ≤ 1/(k:ℝ) := by
    intro z hz
    have maps : MapsTo g (ball x 1) (closedBall (g x) 4) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [(hg w (sub hw)).2,gx.2])
    rw [← dist_eq_norm]
    apply le_trans (Complex.dist_le_div_mul_dist_of_mapsTo_ball (dg.mono sub) maps
      (ball_subset_ball sr hz))
    have h : 4 * r = 1/(k:ℝ) := by unfold r; field_simp
    linarith [mem_ball.mp hz]
  let f := fun z => p (g z) * tilt k (g x) (g z)
  have df : DifferentiableOn ℂ f (ball x r) := by
    have dd : DifferentiableOn ℂ g (ball x r) := dg.mono ((ball_subset_ball sr).trans sub)
    have dl := (innerSL ℂ (g x)).differentiable.comp_differentiableOn (dd.sub_const (g x))
    exact (dp.comp_differentiableOn dd).mul
      (Complex.differentiable_exp.comp_differentiableOn (dl.const_mul _))
  have fe : f x = p (g x) := by simp [f]
  have mf : MapsTo f (ball x r) (closedBall (f x) (4 * ‖p (g x)‖)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm,fe]
    apply le_trans (norm_sub_le _ _)
    have e := mx z (sub (ball_subset_ball sr hz))
    have h := tilt_cost hk gx.1 (lip z hz)
    have l : ‖f z‖ ≤ ‖p (g x)‖ * 3 := by
      have pg : 0 < ‖g x‖ := by linarith [gx.1]
      apply le_of_mul_le_mul_right _ (pow_pos pg (2*(k*k)))
      change ‖p (g z) * tilt k (g x) (g z)‖ * _ ≤ _
      rw [norm_mul]
      calc
        _ = ‖p (g z)‖ * ‖g x‖^(2*(k*k)) * ‖tilt k (g x) (g z)‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right e (norm_nonneg _)
        _ = ‖p (g x)‖ * (‖g z‖^(2*(k*k)) * ‖tilt k (g x) (g z)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
        _ = _ := by ring
    linarith
  have dy : dist y x ≤ r/8 := d.trans_eq (by unfold r; ring)
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball df mf
    (show y ∈ ball x r from mem_ball.mpr (by linarith))
  rw [show f y = 0 by simp [f,zero],fe,dist_zero_left] at h
  have b := h.trans (mul_le_mul_of_nonneg_left dy (by positivity))
  rw [show 4 * ‖p (g x)‖ / r * (r / 8) = ‖p (g x)‖/2 by field_simp;ring] at b
  exact norm_le_zero_iff.mp (by linarith)

-- See also cube_net for real cubes in the Hodge chain argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/410829
lemma grid {a k : ℕ} (hk : 0 < k) :
    ∃ S : Finset (Fin a → ℂ), S.card ≤ 129^(2*a) * k^(2*a) ∧
    (∀ y ∈ S, y ∈ closedBall (0:Fin a → ℂ) 1) ∧
    ∀ x ∈ closedBall (0:Fin a → ℂ) 1, ∃ y ∈ S, dist y x ≤ 1 / (32*(k:ℝ)) := by
  classical
  let U := (closedBall (0:Fin a → ℂ) 1)
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  let code := fun t : ℝ => ⌊(t+1)*(64*k)⌋₊
  have ub (t : ℝ) (ht : |t| ≤ 1) : code t < 129*k := by
    have h : (t+1)*(64*(k:ℝ)) ≤ ↑(128*k:ℕ) := by
      push_cast
      nlinarith [(abs_le.mp ht).2]
    exact Nat.lt_of_le_of_lt (Nat.floor_le_of_le h) (by omega)
  have close (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) (e : code s = code t) :
      |s-t| ≤ 1 / (64*(k:ℝ)) := by
    have h1 := Nat.floor_le (show 0 ≤ (s+1)*(64*(k:ℝ)) by
      exact mul_nonneg (by linarith [(abs_le.mp hs).1]) (by positivity))
    have h2 := Nat.floor_le (show 0 ≤ (t+1)*(64*(k:ℝ)) by
      exact mul_nonneg (by linarith [(abs_le.mp ht).1]) (by positivity))
    have h3 := Nat.lt_floor_add_one ((s+1)*(64*(k:ℝ)))
    have h4 := Nat.lt_floor_add_one ((t+1)*(64*(k:ℝ)))
    unfold code at e
    rw [e] at h1 h3
    rw [abs_le]
    constructor
    · rw [neg_le,le_div_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith
  have bound (x : U) (i : Fin a) : ‖x.val i‖ ≤ 1 :=
    (norm_le_pi_norm x.val i).trans (by simpa only [U,mem_closedBall,dist_zero_right] using x.property)
  have re (x : U) (i : Fin a) := (Complex.abs_re_le_norm (x.val i)).trans (bound x i)
  have im (x : U) (i : Fin a) := (Complex.abs_im_le_norm (x.val i)).trans (bound x i)
  let I := Fin a → (Fin (129*k) × Fin (129*k))
  let bucket : U → I := fun x i =>
    (⟨_,ub _ (re x i)⟩,⟨_,ub _ (im x i)⟩)
  let pick : range bucket → U := fun v => Classical.choose v.property
  have eq : ∀ v, bucket (pick v) = v.val := fun v => Classical.choose_spec v.property
  refine ⟨Finset.univ.image (fun v => (pick v).val), Finset.card_image_le.trans ?_,?_,?_⟩
  · rw [Finset.card_univ]
    apply (Fintype.card_subtype_le _).trans
    simp only [I,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [← pow_two,← pow_mul,mul_pow]
  · intro y hy
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
    exact (pick v).property
  · intro x hx
    let v : range bucket := ⟨bucket ⟨x,hx⟩,⟨⟨x,hx⟩,rfl⟩⟩
    refine ⟨(pick v).val,Finset.mem_image_of_mem _ (Finset.mem_univ v),?_⟩
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    have e : bucket (pick v) i = bucket ⟨x,hx⟩ i := congrFun (eq v) i
    have r := close _ _ (re (pick v) i) (re ⟨x,hx⟩ i) (congrArg (fun p => p.1.val) e)
    have b := close _ _ (im (pick v) i) (im ⟨x,hx⟩ i) (congrArg (fun p => p.2.val) e)
    rw [dist_eq_norm]
    apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.sub_re,Complex.sub_im]
    exact (add_le_add r b).trans_eq (by ring)
end Sampling
open Sampling

theorem samplingBound : ProjectiveGraph.H3 := by
  classical
  intro V _ _ C a r g dg hg cover
  refine ⟨r * 129^(2*a),fun k hk => ?_⟩
  obtain ⟨S,card,sub,net⟩ := grid (a := a) hk
  let T : Finset (Fin r × (Fin a → ℂ)) := Finset.univ ×ˢ S
  let G := fun w : Fin r × (Fin a → ℂ) => g w.1 w.2
  have inc : closedBall (0 : Fin a → ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  refine ⟨T.image G,?_,?_,?_⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    exact (hg w.1 w.2 (inc (sub w.2 (Finset.mem_product.mp hw).2))).1
  · apply Finset.card_image_le.trans
    rw [show T = Finset.univ ×ˢ S from rfl,Finset.card_product,Finset.card_univ,
      Fintype.card_fin,mul_assoc]
    exact Nat.mul_le_mul_left _ card
  intro p dp hom zero v hv
  let A := (univ : Set (Fin r)) ×ˢ closedBall (0 : Fin a → ℂ) 1
  let D := 2*(k*k)
  let f := fun w => ‖p (G w)‖ / ‖G w‖^D
  have compact : IsCompact A := isCompact_univ.prod (isCompact_closedBall _ _)
  have cg : ContinuousOn G A := by
    intro w hw
    have h := (dg w.1).continuousOn.continuousAt (isOpen_ball.mem_nhds (inc hw.2))
    apply ContinuousAt.continuousWithinAt
    refine (h.comp (continuous_snd.continuousAt (x := w))).congr_of_eventuallyEq ?_
    have constant : ∀ᶠ z : Fin r × (Fin a → ℂ) in 𝓝 w, z.1 = w.1 :=
      (continuous_fst.tendsto w).eventually (show ∀ᶠ i in 𝓝 w.1, i = w.1 by simp)
    filter_upwards [constant] with z hz
    simp only [G,Function.comp_apply,hz]
  have pos : ∀ w ∈ A, 0 < ‖G w‖ :=
    fun w hw => lt_of_lt_of_le zero_lt_one (hg _ _ (inc hw.2)).2.1
  have cf : ContinuousOn f A :=
    (dp.continuous.comp_continuousOn cg).norm.div (cg.norm.pow D)
      (fun w hw => (pow_pos (pos w hw) D).ne')
  obtain ⟨j,u,hu,c,hc,vc⟩ := cover v hv
  obtain ⟨⟨i,x⟩,hx,mx⟩ := compact.exists_isMaxOn (show A.Nonempty from
    ⟨(j,u),mem_univ _,hu⟩) cf
  have bound : ∀ z ∈ C, ‖p z‖ * ‖g i x‖^D ≤ ‖p (g i x)‖ * ‖z‖^D := by
    intro z hz
    obtain ⟨l,y,hy,t,_,rfl⟩ := cover z hz
    have ha : (l,y) ∈ A := ⟨mem_univ _,hy⟩
    have b : ‖p (g l y)‖ * ‖g i x‖^D ≤ ‖p (g i x)‖ * ‖g l y‖^D :=
      (div_le_div_iff₀ (pow_pos (pos _ ha) D) (pow_pos (pos _ hx) D)).mp (mx ha)
    rw [hom,norm_mul,norm_pow,norm_smul,mul_pow]
    calc
      _ = ‖t‖^D * (‖p (g l y)‖ * ‖g i x‖^D) := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by ring
  obtain ⟨y,hy,dy⟩ := net x hx.2
  have zy : p (g i y) = 0 := zero _ (Finset.mem_image_of_mem G
    (show (i,y) ∈ T from Finset.mem_product.mpr ⟨Finset.mem_univ _,hy⟩))
  have zx := peak hk (dg i) (fun z hz => (hg i z hz).2) dp hx.2 dy zy
    (fun z hz => bound _ (hg i z hz).1)
  have e := bound v hv
  rw [zx,norm_zero,zero_mul] at e
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_left e (pow_pos (pos _ hx) D))
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4. Credit: @drdedge.
/-!
# Polynomial dependence from sample growth

Choose a box of exponents for the last a+1 variables. The first
variable absorbs the remaining degree. The resulting homogeneous
monomials are distinct and outnumber the samples. A nonzero linear
relation after evaluation on the sample set holds on the entire cone.
-/
open MvPolynomial

namespace ConeRank

lemma numbers (a B : ℕ) : ∃ k b : ℕ, 0 < k ∧ (a+1)*b ≤ 2*(k*k) ∧ B*k^(2*a) < b^(a+1) := by
  let h := (a+1)^a * (B+1)
  let k := (a+1)*h
  have hp : 0 < h := by unfold h;positivity
  have kp : 0 < k := by unfold k;positivity
  refine ⟨k,k*h,kp,?_,?_⟩
  · rw [show (a+1)*(k*h) = k*k by unfold k;ring]
    omega
  · have e : (k*h)^(a+1) = (((a+1)^a * (B+1)) * k) * (k*h)^a := by
      rw [pow_succ',show (a+1)^a * (B+1) = h from rfl,mul_comm h k]
    have d : k^(2*a) = (a+1)^a * (k*h)^a := by
      rw [pow_mul,← mul_pow]
      congr 1
      unfold k
      ring
    rw [e,d,← mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
    calc
      _ < (a+1)^a * (B+1) := by nlinarith [show 0 < (a+1)^a by positivity]
      _ ≤ _ := Nat.le_mul_of_pos_right _ kp

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

lemma differentiable {j : ℕ} (L : Fin j → V →L[ℂ] ℂ) (P : MvPolynomial (Fin j) ℂ) :
    Differentiable ℂ (fun x => eval (fun i => L i x) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (L i).differentiable

end ConeRank

open ConeRank
theorem coneDependence : ProjectiveGraph.H4 := by
  classical
  intro V _ _ C a samples L
  obtain ⟨B,sample⟩ := samples
  obtain ⟨k,b,kp,ub,lt⟩ := numbers a B
  obtain ⟨S,_,card,test⟩ := sample k kp
  let I := Fin (a+1) → Fin b
  let D := 2*(k*k)
  let e := fun d : I => Finsupp.equivFunOnFinite.symm
    (show Fin (a+2) → ℕ from Fin.cons (D - ∑ j, (d j).val) (fun j => (d j).val))
  have val (d : I) (j : Fin (a+1)) : e d j.succ = (d j).val := by
    change Finsupp.equivFunOnFinite (e d) j.succ = _
    simp [e]
  have inj : Function.Injective e := by
    intro x y h
    funext j
    apply Fin.ext
    rw [← val,← val,h]
  have sum (d : I) : ∑ j, e d j = D := by
    have u : ∑ j, (d j).val ≤ D := by
      apply le_trans (Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => (d j).isLt.le))
      simpa using ub
    rw [Fin.sum_univ_succ]
    simp_rw [val]
    change Finsupp.equivFunOnFinite (e d) 0 + _ = _
    unfold e
    rw [Equiv.apply_symm_apply,Fin.cons_zero,Nat.sub_add_cancel u]
  let A := fun (d : I) (v : S) => ∏ j, L j v.val ^ e d j
  have dep : ¬ LinearIndependent ℂ A := by
    intro ind
    have bound := ind.fintype_card_le_finrank
    simp only [Module.finrank_pi,Fintype.card_coe,I,Fintype.card_fun,Fintype.card_fin] at bound
    exact lt.not_ge (bound.trans card)
  obtain ⟨c,zero,i,ni⟩ := Fintype.not_linearIndependent_iff.mp dep
  let P := ∑ d : I, MvPolynomial.monomial (e d) (c d)
  have nz : P ≠ 0 := by
    intro z
    apply ni
    have h := congrArg (MvPolynomial.coeff (e i)) z
    simp only [P,coeff_sum,coeff_monomial,inj.eq_iff,coeff_zero] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ ne
      simp [ne]
    · simp
  let p := fun v => MvPolynomial.eval (fun j => L j v) P
  have ev (v) : p v = ∑ d : I, c d * ∏ j, L j v ^ e d j := by
    unfold p P
    rw [MvPolynomial.eval_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun j => pow_zero _)]
  refine ⟨P,nz,test p (ConeRank.differentiable L P) ?_ ?_⟩
  · intro t v
    rw [ev,ev,Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [map_smul,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,sum]
    unfold D
    ring
  · intro v hv
    rw [ev]
    have h := congrFun zero (⟨v,hv⟩ : S)
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,A,Pi.zero_apply] using h
end

section
-- Credit: @drdedge.
/-!
# From polynomial dependence on a projective graph to scalar algebraic roots

H1 now concerns a scalar continuous root of a single polynomial on
a dense open subset of the source cone. No projective map occurs in
that hypothesis.

The other steps find an open linear image of the source cone, choose
one affine target chart on a dense set and prove that its missing
locus lies over an explicit proper hypersurface. Density alone would
not suffice for the scalar question, as a branch cut shows.

The proof below then clears denominators and extracts homogeneous
components of the same degree along scalar lines.
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace ScalarDescent

/-- Scalar continuous algebraic functions on the punctured cone.
The domain may omit points only over a proper hypersurface of
a dominant linear projection. Neither homogeneity of the function
nor a homogeneous presentation is required. -/
def H1 : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), SmoothProj m a X →
  let T := {z : Fin (m+1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}
  ∀ (L : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ))
    (U : Set (Fin (m+1) → ℂ)) (f : (Fin (m+1) → ℂ) → ℂ),
  (∃ b, L '' T ∈ 𝓝 b) → U ⊆ T → (∀ x ∈ U, U ∈ 𝓝[T] x) →
  (∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧
    ∀ x ∈ T, MvPolynomial.eval (L x) q ≠ 0 → x ∈ U) →
  ContinuousOn f U →
  (∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
    MvPolynomial.eval (Fin.cons (f x) (L x)) P = 0) →
  ∀ z ∈ U, ∃ A B : MvPolynomial (Fin (m+1)) ℂ,
    MvPolynomial.eval z B ≠ 0 ∧
    ∀ x ∈ U, MvPolynomial.eval x A = MvPolynomial.eval x B * f x

/-- A smooth point already yields a linear projection of the
punctured cone with interior in dimension a+1. -/
def H2 : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), SmoothProj m a X →
  ∃ L : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ),
    ∃ b, L '' {z | z ≠ 0 ∧ projPt z ∈ X} ∈ 𝓝 b

/-- Homogenize scalar root equations in the chart denominator.
One nonzero polynomial on the projected base then covers the
missing locus, even if the base is only a topological space. -/
def H3 : Prop :=
  ∀ (A : Type) [TopologicalSpace A] (n a : ℕ) (T U : Set A)
    (Y : A → HSpace n) (L : A → Fin (a+1) → ℂ)
    (K : (Fin (n+1) → ℂ) →L[ℂ] ℂ) (f : A → Fin (n+1) → ℂ),
  ContinuousOn Y T → ContinuousOn L T → U ⊆ T → T ⊆ closure U →
  (∀ x ∈ T, ∃ w, w ≠ 0 ∧ projPt w = Y x) →
  (∀ x ∈ T, ∀ w, w ≠ 0 → projPt w = Y x → (x ∈ U ↔ K w ≠ 0)) →
  (∀ x ∈ U, K (f x) = 1 ∧ projPt (f x) = Y x) →
  (∀ i, ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
    MvPolynomial.eval (Fin.cons (L x 0 * f x i) (L x)) P = 0) →
  ∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧
    ∀ x ∈ T, MvPolynomial.eval (L x) q ≠ 0 → x ∈ U

/-- A single normalizing functional works at a prescribed point
and on a dense open subset of a second countable source. -/
def H4 : Prop :=
  ∀ (A : Type) [TopologicalSpace A] [SecondCountableTopology A]
    (n : ℕ) (T : Set A) (Y : A → HSpace n),
  ContinuousOn Y T → (∀ x ∈ T, ∃ w, w ≠ 0 ∧ projPt w = Y x) →
  ∀ z ∈ T, ∃ (U : Set A) (K : (Fin (n+1) → ℂ) →L[ℂ] ℂ) (f : A → Fin (n+1) → ℂ),
    z ∈ U ∧ U ⊆ T ∧ T ⊆ closure U ∧ (∀ x ∈ U, U ∈ 𝓝[T] x) ∧
    (∀ x ∈ T, ∀ w, w ≠ 0 → projPt w = Y x → (x ∈ U ↔ K w ≠ 0)) ∧
    (∀ x ∈ U, K (f x) = 1 ∧ projPt (f x) = Y x) ∧
    ContinuousOn f U ∧ ∀ x ∈ U, ∀ y ∈ U, Y x = Y y → f x = f y

-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
-- Real differentiability uses the coordinate calculation in
-- RouteEight.TaylorRead.projective_analytic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H2.lean#L1325-L1339

open MvPolynomial
variable {a m n : ℕ}

/-- Substitution of t by x₀t is injective, including when the
actual source has points at which x₀ vanishes. -/
lemma unscale (P : MvPolynomial (Fin (a+2)) ℂ) (ne : P ≠ 0) :
    ∃ Q : MvPolynomial (Fin (a+2)) ℂ, Q ≠ 0 ∧ ∀ (s : Fin (a+1) → ℂ) (t : ℂ),
      eval (Fin.cons t s) Q = eval (Fin.cons (s 0*t) s) P := by
  let σ : Fin (a+2) → MvPolynomial (Fin (a+2)) ℂ :=
    Fin.cons (X (Fin.succ 0) * X 0) (fun i => X i.succ)
  let Q := bind₁ σ P
  have eq (s : Fin (a+1) → ℂ) (t : ℂ) :
      eval (Fin.cons t s) Q = eval (Fin.cons (s 0*t) s) P := by
    have h := aeval_bind₁ (Fin.cons (α := fun _ => ℂ) t s) σ P
    simp only [aeval_eq_eval] at h
    rw [show Q = _ from rfl,h]
    congr 2
    funext i
    cases i using Fin.cases <;> simp [σ]
  refine ⟨Q,?_,eq⟩
  intro zero
  apply ne
  apply MvPolynomial.funext_set (fun _ => ({0} : Set ℂ)ᶜ)
    (fun _ => (Set.finite_singleton _).infinite_compl)
  intro x hx
  have nz : Fin.tail x 0 ≠ 0 := hx (Fin.succ 0) (mem_univ _)
  have h := eq (Fin.tail x) (x 0 / Fin.tail x 0)
  rw [zero,map_zero,mul_div_cancel₀ _ nz,Fin.cons_self_tail] at h
  exact h.symm.trans (map_zero _).symm

lemma homogeneous_ratio (P Q : MvPolynomial (Fin (m+1)) ℂ) (x : Fin (m+1) → ℂ) (b : ℂ)
    (he : ∀ c : ℂ, c ≠ 0 → eval (c • x) P = eval (c • x) Q * b) (d : ℕ) :
    eval x (homogeneousComponent d P) = eval x (homogeneousComponent d Q) * b := by
  let R := fun p : MvPolynomial (Fin (m+1)) ℂ =>
    ∑ i ∈ Finset.range (p.totalDegree+1), Polynomial.monomial i (eval x (homogeneousComponent i p))
  have value (p) (t : ℂ) : Polynomial.eval t (R p) = eval (t • x) p := by
    unfold R
    rw [Polynomial.eval_finsetSum]
    conv_rhs => rw [← sum_homogeneousComponent p,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_monomial,GraphAtlas.eval_smul (homogeneousComponent_mem i p),mul_comm]
  have coeff (p) : (R p).coeff d = eval x (homogeneousComponent d p) := by
    unfold R
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]
    split
    · rfl
    next h =>
      rw [homogeneousComponent_eq_zero _ _ (by omega),map_zero]
  have poly : R P = R Q * Polynomial.C b := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine ((Set.finite_singleton (0 : ℂ)).infinite_compl).mono ?_
    intro t ht
    change Polynomial.eval t (R P) = Polynomial.eval t (R Q * Polynomial.C b)
    rw [value,Polynomial.eval_mul,value,Polynomial.eval_C,he t ht]
  rw [← coeff,← coeff,poly,Polynomial.coeff_mul_C]

lemma common_presentation (U : Set (Fin (m+1) → ℂ)) (f : (Fin (m+1) → ℂ) → Fin (n+1) → ℂ)
    (z : Fin (m+1) → ℂ) (hz : z ∈ U) (nz : f z ≠ 0)
    (sc : ∀ x ∈ U, ∀ c : ℂ, c ≠ 0 → c • x ∈ U ∧ f (c • x) = f x)
    (rat : ∀ i, ∃ A B : MvPolynomial (Fin (m+1)) ℂ,
        eval z B ≠ 0 ∧ ∀ x ∈ U, eval x A = eval x B * f x i) :
    ∃ (d : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous d) ∧ (fun i => eval z (P i)) ≠ 0 ∧
      ∀ x ∈ U, ∃ c : ℂ, (fun i => eval x (P i)) = c • f x := by
  choose A B nb eq using rat
  let Q := ∏ i, B i
  let R := fun i => (∏ k ∈ Finset.univ.erase i, B k) * A i
  have formula (i) (x) (hx : x ∈ U) : eval x (R i) = eval x Q * f x i := by
    dsimp only [R,Q]
    rw [map_mul,eq i x hx,← mul_assoc,← map_mul,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have q : eval z Q ≠ 0 := by
    rw [show Q = ∏ i, B i from rfl,map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => nb i
  have sum : ∑ d ∈ Finset.range (Q.totalDegree+1), eval z (homogeneousComponent d Q) ≠ 0 := by
    rw [← map_sum,sum_homogeneousComponent]
    exact q
  obtain ⟨d,_,nd⟩ := Finset.exists_ne_zero_of_sum_ne_zero sum
  let P := fun i => homogeneousComponent d (R i)
  have hom (x) (hx : x ∈ U) :
      (fun i => eval x (P i)) = eval x (homogeneousComponent d Q) • f x := by
    funext i
    apply homogeneous_ratio
    intro c hc
    obtain ⟨mem,same⟩ := sc x hx c hc
    rw [formula i _ mem,same]
  refine ⟨d,P,fun i => homogeneousComponent_mem d (R i),?_,fun x hx => ⟨_,hom x hx⟩⟩
  rw [hom z hz]
  exact smul_ne_zero nd nz

theorem main : H1 → H2 → H3 → H4 → ProjectiveGraph.H1 := by
  intro scalar projection boundary generic m n a X F sx V C Reg projective dependence z nz xz
  let T := {x : Fin (m+1) → ℂ | x ≠ 0 ∧ projPt x ∈ X}
  let Y := F ∘ projPt
  have cy : ContinuousOn Y T := fun _ h =>
    (F.continuous.continuousAt.comp (GraphAtlas.projector_diff h.1).continuousAt).continuousWithinAt
  have py : ∀ x ∈ T, ∃ w, w ≠ 0 ∧ projPt w = Y x :=
    fun _ h => projective _ h.2
  obtain ⟨L,dominant⟩ := projection m a X sx
  obtain ⟨U,K,f,zu,sub,dense,op,chart,norm,cf,constant⟩ := generic _ n T Y cy py z ⟨nz,xz⟩
  have fnz (x) (hx : x ∈ U) : f x ≠ 0 := by
    intro e
    have h := (norm x hx).1
    rw [e,map_zero] at h
    exact zero_ne_one h
  have roots (i : Fin (n+1)) : ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧
      ∀ x ∈ U, eval (Fin.cons (L x 0 * f x i) (L x)) P = 0 := by
    let row : V →L[ℂ] (Fin (m+1) → ℂ) :=
      ContinuousLinearMap.pi fun j =>
        K.comp (ContinuousLinearMap.pi fun k => EuclideanSpace.proj (j,k))
    let col : V →L[ℂ] (Fin (m+1) → ℂ) :=
      ContinuousLinearMap.pi fun j => EuclideanSpace.proj (j,i)
    let p : Fin (a+1) → (Fin (a+1) → ℂ) →L[ℂ] ℂ := fun j => ContinuousLinearMap.proj j
    let M : Fin (a+2) → V →L[ℂ] ℂ :=
      Fin.cons ((p 0).comp (L.comp col)) (fun j => (p j).comp (L.comp row))
    obtain ⟨P,ne,zero⟩ := dependence M
    refine ⟨P,ne,?_⟩
    intro x hx
    let v : V := WithLp.toLp 2 (fun jk => x jk.1 * f x jk.2)
    have h : v ∈ C := ⟨projPt x,(sub hx).2,x,f x,(sub hx).1,fnz x hx,rfl,(norm x hx).2,
      fun _ => rfl⟩
    have rv : row v = x := by
      funext j
      change K (x j • f x) = x j
      rw [map_smul,(norm x hx).1,smul_eq_mul,mul_one]
    have cv : col v = f x i • x := by
      funext j
      exact mul_comm _ _
    have read : (fun j => M j v) = Fin.cons (α := fun _ => ℂ) (L x 0 * f x i) (L x) := by
      funext j
      cases j using Fin.cases with
      | zero =>
        dsimp only [M,Fin.cons_zero]
        change L (col v) 0 = L x 0 * f x i
        rw [cv,map_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
      | succ j =>
        dsimp only [M,Fin.cons_succ]
        change L (row v) j = L x j
        rw [rv]
    rw [← read]
    exact zero v h
  have divisor := boundary _ n a T U Y L K f cy L.continuous.continuousOn sub dense py chart norm roots
  have rational (i : Fin (n+1)) := scalar m a X sx L U (fun x => f x i) dominant sub op divisor
    ((continuous_apply i).comp_continuousOn cf)
    (by
      obtain ⟨P,np,h⟩ := roots i
      obtain ⟨Q,nq,e⟩ := unscale P np
      exact ⟨Q,nq,fun x hx => (e (L x) (f x i)).trans (h x hx)⟩) z zu
  have sc (x) (hx : x ∈ U) (c : ℂ) (hc : c ≠ 0) : c • x ∈ U ∧ f (c • x) = f x := by
    have e := GraphAtlas.projPt_smul x hc
    have t : c • x ∈ T := ⟨smul_ne_zero hc (sub hx).1,e.symm ▸ (sub hx).2⟩
    have eq : Y (c • x) = Y x := congrArg F e
    have u := (chart _ t (f x) (fnz x hx) ((norm x hx).2.trans eq.symm)).mpr
      (by rw [(norm x hx).1]; exact one_ne_zero)
    exact ⟨u,constant _ u x hx eq⟩
  obtain ⟨d,P,hom,nonzero,formula⟩ := common_presentation U f z zu (fnz z zu) sc rational
  refine ⟨d,P,hom,nonzero,?_⟩
  intro w nw xw ne
  let R := fun y i => eval y (P i)
  have ct : Continuous R := continuous_pi fun i => (P i).continuous_eval
  have t : w ∈ T := ⟨nw,xw⟩
  have : (𝓝[U] w).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense t)
  have rt : Tendsto R (𝓝[U] w) (𝓝 (R w)) := ct.continuousWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq
    ((GraphAtlas.projector_diff ne).continuousAt.tendsto.comp rt) ((cy w t).mono sub).tendsto ?_
  filter_upwards [self_mem_nhdsWithin,rt.eventually_ne ne] with y hy ny
  obtain ⟨c,eq⟩ := formula y hy
  have nc : c ≠ 0 := by
    intro h
    rw [h,zero_smul] at eq
    exact ny eq
  change projPt (fun i => eval y (P i)) = Y y
  rw [eq,GraphAtlas.projPt_smul _ nc,(norm y hy).2]

end ScalarDescent
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2. Credit: @drdedge.
/-!
# Open linear projection of a smooth punctured cone
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture

namespace ConeProjection

/-- Apply Schwarz to the first order remainder, on balls centered
at a moving point. This argument works in several variables. -/
lemma strict {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F} {x : E}
    {U : Set E} (hg : DifferentiableOn ℂ g U) (hu : U ∈ 𝓝 x) :
    HasStrictFDerivAt g (fderiv ℂ g x) x := by
  let L := fderiv ℂ g x
  let r := fun y => g y - g x - L (y-x)
  have dr : DifferentiableOn ℂ r U :=
    (hg.sub_const (g x)).sub (L.differentiable.comp_differentiableOn
      (differentiableOn_id.sub_const x))
  have diff := (hg.differentiableAt hu).hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at diff
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp ((diff (show 0 < ε/4 by positivity)).and
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hu))
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ/5,by positivity,?_⟩
  rintro ⟨y,z⟩ hyz
  rw [Prod.dist_eq,max_lt_iff] at hyz
  change dist y x < δ / 5 ∧ dist z x < δ / 5 at hyz
  have bound (w : E) (hw : dist w x < δ) : ‖r w‖ ≤ ε/4 * δ := by
    have b : ‖r w‖ ≤ ε/4 * ‖w-x‖ := (h hw).1
    rw [← dist_eq_norm_sub w x] at b
    exact b.trans (mul_le_mul_of_nonneg_left hw.le (by positivity))
  have near (w : E) (hw : w ∈ ball z (δ/2)) : dist w x < δ := by
    rw [mem_ball] at hw
    linarith [dist_triangle w z x]
  have all : ball z (δ/2) ⊆ U := fun w hw => (h (near w hw)).2
  have maps : MapsTo r (ball z (δ/2)) (closedBall (r z) (ε*(δ/2))) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm_sub]
    exact (norm_sub_le _ _).trans (by linarith [bound w (near w hw), bound z (by linarith)])
  have mem : y ∈ ball z (δ/2) := by
    rw [mem_ball]
    linarith [dist_triangle y x z,dist_comm x z]
  have d := Complex.dist_le_div_mul_dist_of_mapsTo_ball (dr.mono all) maps mem
  have eq : r y - r z = g y - g z - L (y-z) := by
    simp only [r,map_sub]
    abel
  rw [mul_div_cancel_right₀ _ (show δ/2 ≠ 0 by positivity),dist_eq_norm_sub,
    dist_eq_norm_sub,eq] at d
  exact d

-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
-- Real differentiability uses the coordinate calculation in
-- RouteEight.TaylorRead.projective_analytic.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H2.lean#L1325-L1339

end ConeProjection
open ConeProjection

theorem sourceProjection : ScalarDescent.H2 := by
  intro m a X sx
  obtain ⟨x,hx⟩ := sx.2.1.nonempty
  obtain ⟨U,V,g,_,hg,_,xV,img,_,_,imm⟩ := sx.2.2 x hx
  obtain ⟨u,hu,_⟩ := img.symm ▸ (show x ∈ X ∩ V from ⟨hx,xV⟩)
  have nz := (hg.2.2 u hu).1
  have du := ConeProjection.strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (1,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    D.comp (ContinuousLinearMap.snd ℂ ℂ _) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    rw [show (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)) p = 1 from rfl,one_smul] at h
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne one_ne_zero
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact GraphAtlas.projPt_smul (g t.2) ht
  have dpf := (GraphAtlas.projector_diff (show f p ≠ 0 by simpa only [f,p,one_smul] using nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (GraphAtlas.projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change D y + b • g u = D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨A,hA⟩ := LinearMap.exists_leftInverse_of_injective J.toLinearMap
    (LinearMap.ker_eq_bot.mpr inj)
  let B : E ≃L[ℂ] (Fin (a+1) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E,HChartSpace,Module.finrank_prod,add_comm])
  let L := B.toContinuousLinearMap.comp A.toContinuousLinearMap
  have split : L.comp J = B.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    change B ((A.comp J.toLinearMap) v) = B v
    rw [hA]
    rfl
  have dh := L.hasStrictFDerivAt.comp p df
  rw [split] at dh
  refine ⟨L,L (f p),?_⟩
  rw [← dh.map_nhds_eq_of_equiv,Filter.mem_map]
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  filter_upwards [fst_ne,snd_mem] with t ht hu'
  obtain ⟨gn,gx⟩ := hg.2.2 t.2 hu'
  exact ⟨f t,⟨smul_ne_zero ht gn,by rw [show f t = t.1 • g t.2 from rfl,GraphAtlas.projPt_smul _ ht]; exact gx⟩,rfl⟩
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3. Credit: @drdedge.
/-!
# The missing affine chart lies over a proper hypersurface
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture

-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
namespace Missing
open Polynomial
variable {n a : ℕ}

noncomputable def form (P : Polynomial (MvPolynomial (Fin (a+1)) ℂ))
    (s : Fin (a+1) → ℂ) (u v : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (P.natDegree+1),
    MvPolynomial.eval s (P.coeff j) * u^j * v^(P.natDegree-j)

lemma scale (P : Polynomial (MvPolynomial (Fin (a+1)) ℂ))
    (s : Fin (a+1) → ℂ) (u v : ℂ) :
    form P s (v*u) v = eval₂ (MvPolynomial.eval s) u P * v^P.natDegree := by
  rw [form,eval₂_eq_sum_range,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [mul_pow,show v^P.natDegree = v^j * v^(P.natDegree-j) by rw [← pow_add,Nat.add_sub_of_le le]]
  ring

lemma at_infinity (P : Polynomial (MvPolynomial (Fin (a+1)) ℂ))
    (s : Fin (a+1) → ℂ) (u : ℂ) :
    form P s u 0 = MvPolynomial.eval s P.leadingCoeff * u^P.natDegree := by
  rw [form,Finset.sum_eq_single_of_mem P.natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))]
  · simp
  intro j hj ne
  have le : j ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [zero_pow (show P.natDegree-j ≠ 0 by omega),mul_zero]

lemma column (w : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (fun j => projPt w (j,i)) =
      (star (w i) / ∑ j, w j * star (w j)) • w := by
  funext j
  simp only [projPt,Pi.smul_apply,smul_eq_mul]
  ring

end Missing
open Missing

theorem divisorBoundary : ScalarDescent.H3 := by
  intro A _ n a T U Y L K f cy cl sub dense projective chart normalized roots
  choose Q hQ zeros using roots
  let P := fun i => MvPolynomial.finSuccEquiv ℂ (a+1) (Q i)
  have ne (i) : (P i).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr
      ((map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℂ (a+1)).injective).mpr (hQ i))
  refine ⟨MvPolynomial.X 0 * ∏ i, (P i).leadingCoeff,
    mul_ne_zero (MvPolynomial.X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ => ne i),?_⟩
  intro x hx nonzero
  obtain ⟨w,nw,ew⟩ := projective x hx
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact nw (funext h)
  rw [map_mul,MvPolynomial.eval_X,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff] at nonzero
  let col := fun y j => Y y (j,i)
  let b := fun y => K (col y)
  let u := fun y => L y 0 * col y i
  let Φ := fun y => form (P i) (L y) (u y) (b y)
  have cc : ContinuousOn col T := continuousOn_pi.mpr fun j =>
    (continuous_apply (j,i)).comp_continuousOn cy
  have cb : ContinuousOn b T := K.continuous.comp_continuousOn cc
  have cu : ContinuousOn u T := ((continuous_apply 0).comp_continuousOn cl).mul
    ((continuous_apply i).comp_continuousOn cc)
  have cf : ContinuousOn Φ T := by
    apply continuousOn_finsetSum
    intro j _
    exact ((((P i).coeff j).continuous_eval.comp_continuousOn cl).mul (cu.pow j)).mul (cb.pow _)
  have vanish : EqOn Φ (fun _ => 0) U := by
    intro y hy
    obtain ⟨norm,point⟩ := normalized y hy
    have e : col y = b y • f y := by
      dsimp only [b,col]
      rw [← point,Missing.column,map_smul,norm,smul_eq_mul,mul_one]
    have eq : u y = b y * (L y 0 * f y i) := by
      unfold u
      rw [e,Pi.smul_apply,smul_eq_mul]
      ring
    have zero := zeros i y hy
    rw [MvPolynomial.eval_eq_eval_mv_eval',Polynomial.eval_map] at zero
    change form (P i) (L y) (u y) (b y) = 0
    rw [eq,scale]
    exact mul_eq_zero_of_left zero _
  have h : form (P i) (L x) (u x) (b x) = 0 :=
    vanish.of_subset_closure cf continuousOn_const sub dense hx
  rw [chart x hx w nw ew]
  intro hw
  have z : b x = 0 := by
    dsimp only [b,col]
    rw [← ew,Missing.column,map_smul,hw,smul_zero]
  have nz : u x ≠ 0 := by
    refine mul_ne_zero nonzero.1 ?_
    dsimp only [col]
    rw [← ew]
    exact div_ne_zero (mul_ne_zero hi (star_ne_zero.mpr hi)) (GraphAtlas.normSum_ne_zero' nw)
  rw [z,at_infinity] at h
  exact mul_ne_zero (nonzero.2 i (Finset.mem_univ _)) (pow_ne_zero _ nz) h
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4. Credit: @drdedge.
/-!
# A dense affine chart through a prescribed point
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture

-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
namespace GenericChart

variable {n : ℕ}

lemma avoids {ι : Type} [Countable ι] (w : ι → Fin (n+1) → ℂ) (nz : ∀ i, w i ≠ 0) :
    ∃ K : (Fin (n+1) → ℂ) →L[ℂ] ℂ, ∀ i, K (w i) ≠ 0 := by
  let ev := fun i => ContinuousLinearMap.apply ℂ ℂ (w i)
  have surj (i) : Function.Surjective (ev i) := by
    obtain ⟨j,hj⟩ : ∃ j, w i j ≠ 0 := by
      by_contra! h
      exact nz i (funext h)
    intro t
    refine ⟨(t / w i j) • ContinuousLinearMap.proj (R := ℂ) j,?_⟩
    exact div_mul_cancel₀ t hj
  have d : Dense (⋂ i, ev i ⁻¹' ({0} : Set ℂ)ᶜ) :=
    dense_iInter_of_isOpen
      (fun i => isClosed_singleton.isOpen_compl.preimage (ev i).continuous)
      (fun i => (dense_compl_singleton (0 : ℂ)).preimage ((ev i).isOpenMap (surj i)))
  obtain ⟨K,hK⟩ := d.nonempty
  exact ⟨K,fun i => mem_iInter.mp hK i⟩

lemma criterion (K : (Fin (n+1) → ℂ) →L[ℂ] ℂ) (w : Fin (n+1) → ℂ) (nw : w ≠ 0) :
    K w ≠ 0 ↔ ∃ i, K (fun j => projPt w (j,i)) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! h'
      exact nw (funext h')
    refine ⟨i,?_⟩
    rw [Missing.column,map_smul,smul_eq_mul]
    exact mul_ne_zero (div_ne_zero (star_ne_zero.mpr hi) (GraphAtlas.normSum_ne_zero' nw)) h
  rintro ⟨i,hi⟩ h
  rw [Missing.column,map_smul,h,smul_zero] at hi
  exact hi rfl

end GenericChart

open GenericChart

theorem genericChart : ScalarDescent.H4 := by
  intro A _ _ n T Y cy projective z hz
  choose! w nw ew using projective
  obtain ⟨D,count,dense⟩ := TopologicalSpace.exists_countable_dense T
  let E := insert (⟨z,hz⟩ : T) D
  have : Countable E := (count.insert _).to_subtype
  obtain ⟨K,hK⟩ := GenericChart.avoids (fun x : E => w x.val.val) (fun x => nw _ x.val.property)
  let c := fun (i : Fin (n+1)) x j => Y x (j,i)
  let U := {x | x ∈ T ∧ ∃ i, K (c i x) ≠ 0}
  have chart (x) (hx : x ∈ T) (v) (nv : v ≠ 0) (pv : projPt v = Y x) :
      x ∈ U ↔ K v ≠ 0 := by
    rw [criterion K v nv,pv]
    exact and_iff_right hx
  have inside (x : E) : x.val.val ∈ U :=
    (chart _ x.val.property _ (nw _ x.val.property) (ew _ x.val.property)).mpr (hK x)
  have sub : U ⊆ T := fun _ p => p.1
  have all : T ⊆ closure U := by
    intro x hx
    have h := mem_closure_image continuous_subtype_val.continuousAt (dense (⟨x,hx⟩ : T))
    exact closure_mono (show Subtype.val '' D ⊆ U from by
      rintro _ ⟨d,hd,rfl⟩
      exact inside ⟨d,mem_insert_of_mem _ hd⟩) h
  have cc (i) : ContinuousOn (c i) T := continuousOn_pi.mpr fun j =>
    (continuous_apply (j,i)).comp_continuousOn cy
  have ck (i) := K.continuous.comp_continuousOn (cc i)
  have op (x) (hx : x ∈ U) : U ∈ 𝓝[T] x := by
    obtain ⟨i,hi⟩ := hx.2
    filter_upwards [self_mem_nhdsWithin, (ck i x hx.1).tendsto.eventually (eventually_ne_nhds hi)]
      with y hy hy'
    exact ⟨hy,i,hy'⟩
  let f := fun x => (K (w x))⁻¹ • w x
  have normalized (x) (hx : x ∈ U) : K (f x) = 1 ∧ projPt (f x) = Y x := by
    have h := (chart x hx.1 _ (nw x hx.1) (ew x hx.1)).mp hx
    unfold f
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h,GraphAtlas.projPt_smul _ (inv_ne_zero h)]
    exact ⟨rfl,ew x hx.1⟩
  have loc (x) (hx : x ∈ U) (i) (hi : K (c i x) ≠ 0) :
      f x = (K (c i x))⁻¹ • c i x := by
    obtain ⟨norm,proj⟩ := normalized x hx
    have e : c i x = K (c i x) • f x := by
      dsimp only [c]
      rw [← proj,Missing.column,map_smul,norm,smul_eq_mul,mul_one]
    exact (inv_smul_eq_iff₀ hi).mpr e |>.symm
  refine ⟨U,K,f,inside ⟨⟨z,hz⟩,mem_insert _ _⟩,sub,all,op,chart,normalized,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hx.2
    refine ((((ck i).mono sub x hx).inv₀ hi).smul ((cc i).mono sub x hx)).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin, ((ck i).mono sub x hx).tendsto.eventually (eventually_ne_nhds hi)]
      with y hy hy'
    exact loc y hy i hy'
  intro x hx y hy eq
  obtain ⟨i,hi⟩ := hx.2
  have ce : c i x = c i y := by simp only [c,eq]
  rw [loc x hx i hi,loc y hy i (ce ▸ hi),ce]
end

section
-- Credit: @drdedge.
/-!
# Descent of a scalar algebraic root by symmetric interpolation

Replace the given projection by one adapted to the point where a
regular formula is wanted. Use a separating coordinate to interpolate
along the finite fibres. Numerator and denominator are symmetric in
the sheets, so each gives one continuous algebraic function on an
affine open with one extra coordinate. Only the special fibre needs
a nonzero interpolation denominator.

The remaining geometric projection and affine scalar questions are
independent. No normality theorem on the source is used separately.
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace FiniteDescent

/-- The affine scalar input. The source is now a full complex
vector space and the equation is polynomial in its own coordinates. -/
def H1 : Prop :=
  ∀ (d : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ),
    IsOpen U → (∃ q : MvPolynomial (Fin d) ℂ, q ≠ 0 ∧
       ∀ x, MvPolynomial.eval x q ≠ 0 → x ∈ U) →
    ContinuousOn f U →
    (∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
       MvPolynomial.eval (Fin.cons (f x) x) P = 0) →
    ∀ z ∈ U, ∃ A B : MvPolynomial (Fin d) ℂ,
       MvPolynomial.eval z B ≠ 0 ∧
       ∀ x ∈ U, MvPolynomial.eval x A = MvPolynomial.eval x B * f x

/-- Geometric input. Use a finite linear projection adapted to
a prescribed point. The sheets over V need only be continuously
labelled locally, and a linear form separates one fibre. The
polynomial functions on the cone should form a domain algebraic
over the projected polynomial ring. -/
def H2 : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), SmoothProj m a X →
  let T := {z : Fin (m+1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}
  ∀ U ⊆ T, (∀ x ∈ U, U ∈ 𝓝[T] x) →
  (∃ p : MvPolynomial (Fin (m+1)) ℂ, (∃ t ∈ T, MvPolynomial.eval t p ≠ 0) ∧
    ∀ x ∈ T, MvPolynomial.eval x p ≠ 0 → x ∈ U) →
  ∀ z ∈ U, ∃ (M : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ))
      (θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ) (V : Set (Fin (a+1) → ℂ)) (r : ℕ)
      (g : (Fin (a+1) → ℂ) → Fin r → Fin (m+1) → ℂ),
    IsOpen V ∧ M z ∈ V ∧
    (∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧
      ∀ y, MvPolynomial.eval y q ≠ 0 → y ∈ V) ∧
    (∀ y ∈ V, (∀ i, g y i ∈ U ∧ M (g y i) = y) ∧
      (∀ t ∈ T, M t = y → ∃ i, g y i = t)) ∧
    T ⊆ closure {t | t ∈ T ∧ M t ∈ V} ∧
    Function.Injective (fun i => θ (g (M z) i)) ∧
    (∀ y ∈ V, ∃ σ : (Fin (a+1) → ℂ) → Equiv.Perm (Fin r),
      ∀ i, ContinuousAt (fun x => g x (σ x i)) y) ∧
    (∀ A B : MvPolynomial (Fin (m+1)) ℂ,
      (∀ x ∈ T, MvPolynomial.eval x A * MvPolynomial.eval x B = 0) →
      (∀ x ∈ T, MvPolynomial.eval x A = 0) ∨ (∀ x ∈ T, MvPolynomial.eval x B = 0)) ∧
    (∀ A : MvPolynomial (Fin (m+1)) ℂ,
      ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (MvPolynomial.eval x A) (M x)) P = 0)

/-- Change the dominant projection in a polynomial root relation.
There is no regularity requirement on the root function. -/
def H3 : Prop :=
  ∀ (m d : ℕ) (T : Set (Fin m → ℂ))
    (L M : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)) (f : (Fin m → ℂ) → ℂ),
    (∃ b, L '' T ∈ 𝓝 b) →
    (∀ A B : MvPolynomial (Fin m) ℂ,
      (∀ x ∈ T, MvPolynomial.eval x A * MvPolynomial.eval x B = 0) →
      (∀ x ∈ T, MvPolynomial.eval x A = 0) ∨ (∀ x ∈ T, MvPolynomial.eval x B = 0)) →
    (∀ A : MvPolynomial (Fin m) ℂ,
      ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (MvPolynomial.eval x A) (M x)) P = 0) →
    (∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (f x) (L x)) P = 0) →
    ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (f x) (M x)) P = 0

/-- Interpolate algebraic values on unordered finite sheets without
division. The interpolated numerator and denominator are continuous
algebraic functions of the base and one extra variable. -/
def H4 : Prop :=
  ∀ (d r : ℕ) (V : Set (Fin d → ℂ)) (v w : (Fin d → ℂ) → Fin r → ℂ),
  let roots := fun h : (Fin d → ℂ) → Fin r → ℂ => ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
    ∀ x ∈ V, ∀ i : Fin r, MvPolynomial.eval (Fin.cons (h x i) x) P = 0
  let W := {t : Fin (d+1) → ℂ | Fin.tail t ∈ V}
  let good := fun F : (Fin (d+1) → ℂ) → ℂ => ContinuousOn F W ∧
    ∃ P : MvPolynomial (Fin (d+2)) ℂ, P ≠ 0 ∧
      ∀ t ∈ W, MvPolynomial.eval (Fin.cons (F t) t) P = 0
  roots v → roots w →
  (∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r), ∀ i,
    ContinuousAt (fun x => v x (σ x i)) y ∧ ContinuousAt (fun x => w x (σ x i)) y) →
  ∃ N D : (Fin (d+1) → ℂ) → ℂ, good N ∧ good D ∧
    ∀ x ∈ V, ∀ i, N (Fin.cons (v x i) x) = D (Fin.cons (v x i) x) * w x i ∧
      (Function.Injective (v x) → D (Fin.cons (v x i) x) ≠ 0)

open MvPolynomial

variable {m d : ℕ}

lemma linear_poly (L : (Fin m → ℂ) →L[ℂ] ℂ) :
    ∃ p : MvPolynomial (Fin m) ℂ, ∀ x, eval x p = L x := by
  let b := Pi.basisFun ℂ (Fin m)
  refine ⟨∑ i, X i * C (L (b i)),fun x => ?_⟩
  have h : ∑ i, x i • b i = x := b.sum_repr x
  have k := congrArg L h
  simpa only [map_sum,map_mul,eval_X,eval_C,map_smul,smul_eq_mul] using k

lemma linear_pull (L : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)) :
    ∃ F : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin m) ℂ,
      ∀ p x, eval x (F p) = eval (L x) p := by
  choose P h using fun i => FiniteDescent.linear_poly ((ContinuousLinearMap.proj i).comp L)
  refine ⟨(bind₁ P).toRingHom,fun p x => ?_⟩
  have h' := aeval_bind₁ x P p
  simp only [aeval_eq_eval] at h'
  have e : (fun i => eval x (P i)) = L x := funext fun i => h i x
  rw [e] at h'
  exact h'

lemma dominant_nonzero {s : Set (Fin d → ℂ)} (dom : ∃ b, s ∈ 𝓝 b)
    {q : MvPolynomial (Fin d) ℂ} (ne : q ≠ 0) : ∃ x ∈ s, eval x q ≠ 0 := by
  obtain ⟨b,hb⟩ := dom
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hb
  by_contra! h
  apply ne
  apply MvPolynomial.funext_set (fun i => ball (b i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr))
  intro x hx
  rw [map_zero]
  apply h x
  apply sub
  rw [mem_ball,dist_eq_norm_sub,pi_norm_lt_iff hr]
  intro i
  have hi := hx i (mem_univ _)
  rw [mem_ball,dist_eq_norm_sub] at hi
  exact hi

lemma all_root {U T : Set (Fin m → ℂ)} {f : (Fin m → ℂ) → ℂ}
    {L : (Fin m → ℂ) →L[ℂ] (Fin d → ℂ)}
    {q : MvPolynomial (Fin d) ℂ} (nq : q ≠ 0)
    (op : ∀ x ∈ T, eval (L x) q ≠ 0 → x ∈ U)
    (h : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
      eval (Fin.cons (f x) (L x)) P = 0) :
    ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
      eval (Fin.cons (f x) (L x)) P = 0 := by
  obtain ⟨P,np,eq⟩ := h
  refine ⟨P * rename Fin.succ q,mul_ne_zero np
    ((map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective _))).mpr nq),?_⟩
  intro x hx
  rw [map_mul,eval_rename]
  by_cases z : eval (L x) q = 0
  · apply mul_eq_zero_of_right
    simpa only [Function.comp_def,Fin.cons_succ] using z
  rw [eq x (op x hx z),zero_mul]

lemma formula_on_sheets {r : ℕ} (V : Set (Fin d → ℂ)) (op : IsOpen V)
    (U : Set (Fin m → ℂ)) (f : (Fin m → ℂ) → ℂ) (cf : ContinuousOn f U)
    (g : (Fin d → ℂ) → Fin r → Fin m → ℂ) (θ : (Fin m → ℂ) →L[ℂ] ℂ)
    (sub : ∀ y ∈ V, ∀ i, g y i ∈ U)
    (localSplit : ∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r),
       ∀ i, ContinuousAt (fun x => g x (σ x i)) y) :
    ∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r), ∀ i,
       ContinuousAt (fun x => θ (g x (σ x i))) y ∧
       ContinuousAt (fun x => f (g x (σ x i))) y := by
  intro y hy
  obtain ⟨σ,h⟩ := localSplit y hy
  refine ⟨σ,fun i => ⟨θ.continuous.continuousAt.comp (h i),?_⟩⟩
  have t : Tendsto (fun x => g x (σ x i)) (𝓝 y) (𝓝[U] g y (σ y i)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨h i, (show ∀ᶠ x in 𝓝 y, x ∈ V from op.mem_nhds hy).mono fun x hx => sub x hx _⟩
  exact (cf _ (sub y hy _)).tendsto.comp t

theorem main : H1 → H2 → H3 → H4 → ScalarDescent.H1 := by
  intro affine project transfer interp m a X sx T L U f dom sub op basic cf hp z hz
  obtain ⟨q,nq,cover⟩ := basic
  obtain ⟨l,hl⟩ := FiniteDescent.linear_pull L
  obtain ⟨_,⟨y,hy,rfl⟩,ny⟩ := FiniteDescent.dominant_nonzero dom nq
  obtain ⟨M,θ,V,r,g,vo,vz,base,sheets,dense,separate,loc,domain,alg⟩ :=
    project m a X sx U sub op ⟨l q,⟨y,hy,(hl q y).symm ▸ ny⟩,
      fun x hx h => cover x hx (by rwa [hl] at h)⟩ z hz
  obtain ⟨p,pe⟩ := FiniteDescent.linear_poly θ
  obtain ⟨P,np,hP⟩ := alg p
  obtain ⟨Q,nQ,hQ⟩ := transfer _ _ T L M f dom domain alg (all_root nq cover hp)
  let v := fun x i => θ (g x i)
  let w := fun x i => f (g x i)
  have vp : ∀ x ∈ V, ∀ i, eval (Fin.cons (v x i) x) P = 0 := by
    intro x hx i
    obtain ⟨u,h⟩ := (sheets x hx).1 i
    have e := hP _ (sub u)
    rw [pe,h] at e
    exact e
  have wp : ∀ x ∈ V, ∀ i, eval (Fin.cons (w x i) x) Q = 0 := by
    intro x hx i
    obtain ⟨u,h⟩ := (sheets x hx).1 i
    have e := hQ _ (sub u)
    rw [h] at e
    exact e
  obtain ⟨N,D,hn,hd,ch⟩ := interp _ _ V v w ⟨P,np,vp⟩ ⟨Q,nQ,wp⟩
    (formula_on_sheets V vo U f cf g θ (fun y h i => ((sheets y h).1 i).1) loc)
  let W := {t : Fin (a+2) → ℂ | Fin.tail t ∈ V}
  have wo : IsOpen W :=
    vo.preimage (show Continuous (fun t : Fin (a+2) → ℂ => Fin.tail t) from
      continuous_pi fun i => continuous_apply i.succ)
  obtain ⟨b,nb,hb⟩ := base
  have wb : ∃ q : MvPolynomial (Fin (a+2)) ℂ, q ≠ 0 ∧ ∀ t, eval t q ≠ 0 → t ∈ W := by
    refine ⟨rename Fin.succ b,(map_ne_zero_iff _ (rename_injective _ (Fin.succ_injective _))).mpr nb,?_⟩
    intro t ht
    rw [eval_rename] at ht
    exact hb _ ht
  let J : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+2) → ℂ) :=
    ContinuousLinearMap.pi (Fin.cons (α := fun _ => (Fin (m+1) → ℂ) →L[ℂ] ℂ)
      θ (fun j => (ContinuousLinearMap.proj j).comp M))
  have je (x) : J x = Fin.cons (α := fun _ => ℂ) (θ x) (M x) := by
    funext i
    cases i using Fin.cases <;> simp [J]
  have jm (x) (h : M x ∈ V) : J x ∈ W := by
    change Fin.tail (J x) ∈ V
    rwa [je,Fin.tail_cons]
  have vals (x) (t : x ∈ T) (h : M x ∈ V) :
      N (J x) = D (J x) * f x ∧ (Function.Injective (v (M x)) → D (J x) ≠ 0) := by
    obtain ⟨i,e⟩ := (sheets _ h).2 x t rfl
    have s := ch _ h i
    rw [show v (M x) i = θ x from congrArg θ e,show w (M x) i = f x from congrArg f e,← je] at s
    exact s
  obtain ⟨A,B,nb,ea⟩ := affine _ W N wo wb hn.1 hn.2 _ (jm z vz)
  obtain ⟨C,D',nd,ec⟩ := affine _ W D wo wb hd.1 hd.2 _ (jm z vz)
  obtain ⟨F,ef⟩ := FiniteDescent.linear_pull J
  refine ⟨F (A*D'),F (B*C),?_,?_⟩
  · rw [ef,map_mul,ec _ (jm _ vz)]
    exact mul_ne_zero nb (mul_ne_zero nd ((vals z (sub hz) vz).2 separate))
  let S := {x | x ∈ T ∧ M x ∈ V}
  have su : S ⊆ U := by
    intro x hx
    obtain ⟨i,e⟩ := (sheets _ hx.2).2 x hx.1 rfl
    exact e ▸ ((sheets _ hx.2).1 i).1
  have e : EqOn (fun x => eval x (F (A*D'))) (fun x => eval x (F (B*C)) * f x) S := by
    intro x hx
    dsimp only
    rw [ef,ef,map_mul,map_mul,ea _ (jm _ hx.2),ec _ (jm _ hx.2),(vals _ hx.1 hx.2).1]
    ring
  have agree := e.of_subset_closure (F (A*D')).continuous_eval.continuousOn
    ((F (B*C)).continuous_eval.continuousOn.mul cf) su (sub.trans dense)
  exact fun x hx => agree hx

end FiniteDescent
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3. Credit: @drdedge.
/-!
# Change of dominant projection in algebraic root equations
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture

open MvPolynomial

variable {m d : ℕ}

open MvPolynomial

variable {k : ℕ} {I : Type}

noncomputable def table (l : I → Fin k → ℂ) :
    MvPolynomial (Fin k) ℂ →+* (I → ℂ) where
  toFun p i := eval (l i) p
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

def rootOver {R A : Type} [CommRing R] [CommRing A] (e : R →+* A) (a : A) : Prop :=
  ∃ p : Polynomial R, p ≠ 0 ∧ Polynomial.eval₂ e a p = 0

lemma root_iff {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) :
    rootOver (algebraMap R A) a ↔ IsAlgebraic R a := by
  simp only [rootOver,IsAlgebraic,Polynomial.aeval_def]

lemma change_ring {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
    [NoZeroDivisors S] (i l : R →+* S) (j : S →+* A) (hi : Function.Injective i)
    (hl : ∀ s, rootOver l s) (a : A) (h : rootOver (j.comp i) a) :
    rootOver (j.comp l) a := by
  let : Algebra R S := l.toAlgebra
  let : Algebra S A := j.toAlgebra
  let : Algebra R A := (j.comp l).toAlgebra
  have tower : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have base : Algebra.IsAlgebraic R S := ⟨fun s => (root_iff s (R := R)).mp (hl s)⟩
  have alg : IsAlgebraic S a := by
    obtain ⟨p,np,z⟩ := h
    refine ⟨p.map i,(Polynomial.map_ne_zero_iff hi).mpr np,?_⟩
    rw [Polynomial.aeval_def,Polynomial.eval₂_map]
    exact z
  exact (root_iff a (R := R)).mpr (alg.restrictScalars R)

lemma table_apply (l : I → Fin k → ℂ) (p : MvPolynomial (Fin k) ℂ) (i : I) :
    table l p i = eval (l i) p := rfl

lemma at_one (l : I → Fin k → ℂ) (f : I → ℂ)
    (P : Polynomial (MvPolynomial (Fin k) ℂ)) (i : I) :
    Polynomial.eval₂ (eval (l i)) (f i) P = (Polynomial.eval₂ (table l) f P) i := by
  rw [Polynomial.eval₂_eq_sum_range,Polynomial.eval₂_eq_sum_range,Finset.sum_apply]
  simp only [Pi.mul_apply,Pi.pow_apply,table_apply]

lemma table_roots (l : I → Fin k → ℂ) (f : I → ℂ) :
    rootOver (table l) f ↔
    ∃ P : MvPolynomial (Fin (k+1)) ℂ, P ≠ 0 ∧ ∀ i, eval (Fin.cons (f i) (l i)) P = 0 := by
  unfold rootOver
  rw [(finSuccEquiv ℂ k).surjective.exists]
  apply exists_congr
  intro P
  rw [map_ne_zero_iff _ (finSuccEquiv ℂ k).injective]
  apply and_congr_right
  intro _
  rw [funext_iff]
  apply forall_congr'
  intro i
  rw [MvPolynomial.eval_eq_eval_mv_eval',Polynomial.eval_map,at_one,Pi.zero_apply]

theorem algebraicValues : FiniteDescent.H3 := by
  intro m d T L M f dom domain coord old
  obtain ⟨ls,rl⟩ := FiniteDescent.linear_pull L
  obtain ⟨ms,rm⟩ := FiniteDescent.linear_pull M
  let e := table (fun x : T => x.val)
  let R := MvPolynomial (Fin d) ℂ
  let S := e.range
  let A := T → ℂ
  let l : R →+* S := e.rangeRestrict.comp ls
  let m' : R →+* S := e.rangeRestrict.comp ms
  let j : S →+* A := S.subtype
  have eval_l (p : R) (x : T) : j (l p) x = eval (L x.val) p := rl p x.val
  have ev_m (p : R) (x : T) : j (m' p) x = eval (M x.val) p := rm p x.val
  have inj : Function.Injective l := by
    intro p q eq
    by_contra ne
    obtain ⟨_,⟨x,hx,rfl⟩,neq⟩ := FiniteDescent.dominant_nonzero dom (sub_ne_zero.mpr ne)
    have h := congrArg (fun t => j t ⟨x,hx⟩) eq
    change j (l p) _ = j (l q) _ at h
    rw [eval_l,eval_l] at h
    exact neq ((map_sub _ _ _).trans (sub_eq_zero.mpr h))
  have nz : NoZeroDivisors S := by
    constructor
    intro u v uv
    obtain ⟨P,hp⟩ := u.property
    obtain ⟨Q,hq⟩ := v.property
    have h : ∀ x ∈ T, eval x P * eval x Q = 0 := by
      intro x hx
      change (e P * e Q) (⟨x,hx⟩ : T) = 0
      rw [hp,hq]
      exact congrFun (congrArg j uv) ⟨x,hx⟩
    rcases domain P Q h with h|h
    · left
      apply Subtype.ext
      exact hp.symm.trans (funext fun x => h x.val x.property)
    right
    apply Subtype.ext
    exact hq.symm.trans (funext fun x => h x.val x.property)
  have alg (u : S) : rootOver m' u := by
    obtain ⟨P,hp⟩ := u.property
    obtain ⟨Q,nq,eq⟩ := coord P
    have a : rootOver (table (fun x : T => M x.val)) (j u) := by
      apply (table_roots (fun x : T => M x.val) (j u)).mpr
      refine ⟨Q,nq,fun x => ?_⟩
      change eval (Fin.cons (u.val x) (M x.val)) Q = 0
      rw [← hp]
      exact eq x.val x.property
    obtain ⟨p,np,z⟩ := a
    refine ⟨p,np,?_⟩
    have ev : j.comp m' = table (fun x : T => M x.val) := by
      apply RingHom.ext
      intro q
      funext x
      rw [RingHom.comp_apply,table_apply]
      exact ev_m q x
    apply (show Function.Injective j from Subtype.val_injective)
    rw [Polynomial.hom_eval₂,ev,z,map_zero]
  let F := fun x : T => f x.val
  have root : rootOver (j.comp l) F := by
    have ev : j.comp l = table (fun x : T => L x.val) := by
      apply RingHom.ext
      intro q
      funext x
      rw [RingHom.comp_apply,table_apply]
      exact eval_l q x
    rw [ev,table_roots]
    obtain ⟨Q,nq,eq⟩ := old
    exact ⟨Q,nq,fun x => eq x.val x.property⟩
  have c := change_ring l m' j inj alg F root
  have ev : j.comp m' = table (fun x : T => M x.val) := by
    apply RingHom.ext
    intro q
    funext x
    rw [RingHom.comp_apply,table_apply]
    exact ev_m q x
  rw [ev,table_roots] at c
  obtain ⟨P,np,zero⟩ := c
  exact ⟨P,np,fun x hx => zero ⟨x,hx⟩⟩
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4. Credit: @drdedge.
/-!
# Interpolation of unordered finite algebraic data
-/

open Filter Topology Set Metric OMA.S_wp_hodge_conjecture

open MvPolynomial

variable {k : ℕ} {I : Type}

variable {r d : ℕ}

noncomputable def interp (v w : Fin r → ℂ) (u : ℂ) : ℂ :=
  ∑ i, (∏ j, if j = i then 1 else u - v j) * w i

lemma permute (v w : Fin r → ℂ) (u : ℂ) (σ : Equiv.Perm (Fin r)) :
    interp (v ∘ σ) (w ∘ σ) u = interp v w u := by
  apply Fintype.sum_equiv σ
  intro i
  congr 1
  apply Fintype.prod_equiv σ
  intro j
  simp only [Function.comp_apply,σ.injective.eq_iff]

lemma plug (v w : Fin r → ℂ) (i : Fin r) :
    interp v w (v i) = (∏ j, if j = i then 1 else v i - v j) * w i := by
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro k _ ne
  apply mul_eq_zero_of_left
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [ne.symm]

noncomputable def sectionValue (v w : (Fin d → ℂ) → Fin r → ℂ)
    (t : Fin (d+1) → ℂ) : ℂ := interp (v (Fin.tail t)) (w (Fin.tail t)) (t 0)

lemma csum {A : Type} [TopologicalSpace A] {x : A} {f : Fin r → A → ℂ}
    (hf : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun y => ∑ i, f i y) x :=
  tendsto_finsetSum _ fun i _ => hf i

lemma cprod {A : Type} [TopologicalSpace A] {x : A} {f : Fin r → A → ℂ}
    (hf : ∀ i, ContinuousAt (f i) x) : ContinuousAt (fun y => ∏ i, f i y) x :=
  tendsto_finsetProd _ fun i _ => hf i

lemma cont_value (V : Set (Fin d → ℂ)) (v w : (Fin d → ℂ) → Fin r → ℂ)
    (localSplit : ∀ y ∈ V, ∃ σ : (Fin d → ℂ) → Equiv.Perm (Fin r), ∀ i,
      ContinuousAt (fun x => v x (σ x i)) y ∧ ContinuousAt (fun x => w x (σ x i)) y) :
    ContinuousOn (sectionValue v w) {t | Fin.tail t ∈ V} := by
  intro t ht
  obtain ⟨σ,h⟩ := localSplit (Fin.tail t) ht
  have tail : ContinuousAt (fun x : Fin (d+1) → ℂ => Fin.tail x) t :=
    (continuous_pi fun i => continuous_apply i.succ).continuousAt
  have e : sectionValue v w = fun x =>
      interp (v (Fin.tail x) ∘ σ (Fin.tail x)) (w (Fin.tail x) ∘ σ (Fin.tail x)) (x 0) :=
    funext fun x => (permute _ _ _ _).symm
  rw [e]
  apply ContinuousAt.continuousWithinAt
  unfold interp
  apply csum
  intro i
  apply ContinuousAt.mul _ ((h i).2.comp tail)
  apply cprod
  intro j
  by_cases eq : j = i
  · simp only [eq, ↓reduceIte]
    exact continuousAt_const
  simp only [eq, ↓reduceIte]
  exact (continuous_apply 0).continuousAt.sub ((h j).1.comp tail)

lemma lifted {V : Set (Fin d → ℂ)} (h : (Fin d → ℂ) → Fin r → ℂ)
    (p : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ x ∈ V, ∀ i, eval (Fin.cons (h x i) x) P = 0)
    (W : Set (Fin (d+1) → ℂ)) (sub : ∀ t ∈ W, Fin.tail t ∈ V) (i : Fin r) :
    rootOver (table (fun t : W => t.val)) (fun t => h (Fin.tail t.val) i) := by
  let l : W → Fin d → ℂ := fun t => Fin.tail t.val
  let g : W → ℂ := fun t => h (l t) i
  have a : rootOver (table l) g := by
    obtain ⟨P,np,eq⟩ := p
    exact (table_roots l g).mpr ⟨P,np,fun t => eq _ (sub _ t.property) i⟩
  let sh : MvPolynomial (Fin d) ℂ →+* MvPolynomial (Fin (d+1)) ℂ := (rename Fin.succ).toRingHom
  have inj : Function.Injective sh := rename_injective _ (Fin.succ_injective _)
  have e : (table (fun t : W => t.val)).comp sh = table l := by
    apply RingHom.ext
    intro q
    exact funext fun t => eval_rename Fin.succ t.val q
  obtain ⟨P,np,zero⟩ := a
  refine ⟨P.map sh,(Polynomial.map_ne_zero_iff inj).mpr np,?_⟩
  rw [Polynomial.eval₂_map,e]
  exact zero

lemma interpolate_alg {V : Set (Fin d → ℂ)} (v w : (Fin d → ℂ) → Fin r → ℂ)
    (pv : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ x ∈ V, ∀ i, eval (Fin.cons (v x i) x) P = 0)
    (pw : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧
      ∀ x ∈ V, ∀ i, eval (Fin.cons (w x i) x) P = 0) :
    ∃ P : MvPolynomial (Fin (d+2)) ℂ, P ≠ 0 ∧
      ∀ t : Fin (d+1) → ℂ, Fin.tail t ∈ V →
        eval (Fin.cons (sectionValue v w t) t) P = 0 := by
  let W := {t : Fin (d+1) → ℂ | Fin.tail t ∈ V}
  let R := MvPolynomial (Fin (d+1)) ℂ
  let ρ := table (fun t : W => t.val)
  let : Algebra R (W → ℂ) := ρ.toAlgebra
  let S := Subalgebra.algebraicClosure R (W → ℂ)
  let u := fun t : W => t.val 0
  let a := fun i (t : W) => v (Fin.tail t.val) i
  let b := fun i (t : W) => w (Fin.tail t.val) i
  have hu : u ∈ S := by
    have e : u = algebraMap R (W → ℂ) (X 0) := funext fun t => (eval_X (f := t.val) 0).symm
    rw [e]
    exact S.algebraMap_mem _
  have ha (i) : a i ∈ S :=
    (root_iff _ (R := R)).mp (lifted v pv W (fun _ h => h) i)
  have hb (i) : b i ∈ S :=
    (root_iff _ (R := R)).mp (lifted w pw W (fun _ h => h) i)
  let F := fun t : W => sectionValue v w t.val
  have mem : F ∈ S := by
    have e : F = ∑ i, (∏ j, if j = i then (1 : W → ℂ) else u - a j) * b i := by
      funext t
      simp only [F,sectionValue,interp,Finset.sum_apply,Pi.mul_apply,Finset.prod_apply,
        ite_apply,Pi.one_apply,Pi.sub_apply,u,a,b]
    rw [e]
    apply S.sum_mem
    intro i _
    apply S.mul_mem _ (hb i)
    apply S.prod_mem
    intro j _
    split
    · exact S.one_mem
    exact S.sub_mem hu (ha j)
  have root : rootOver ρ F := (root_iff F (R := R)).mpr mem
  obtain ⟨P,np,z⟩ := (table_roots _ _).mp root
  exact ⟨P,np,fun t ht => z ⟨t,ht⟩⟩

theorem sheetInterpolation : FiniteDescent.H4 := by
  intro d r V v w roots W good pv pw localSplit
  let ones : (Fin d → ℂ) → Fin r → ℂ := fun _ _ => 1
  have po : roots ones := by
    refine ⟨X 0 - 1,?_,fun _ _ _ => ?_⟩
    · intro h
      have e := congrArg (eval (fun _ => (0 : ℂ))) h
      simp at e
    simp [ones]
  refine ⟨sectionValue v w,sectionValue v ones,
    ⟨cont_value V v w localSplit,interpolate_alg v w pv pw⟩,
    ⟨cont_value V v ones ?_,interpolate_alg v ones pv po⟩,?_⟩
  · intro y hy
    obtain ⟨σ,h⟩ := localSplit y hy
    exact ⟨σ,fun i => ⟨(h i).1,continuousAt_const⟩⟩
  intro x _ i
  simp only [sectionValue,Fin.tail_cons,Fin.cons_zero,plug,ones,mul_one,true_and]
  intro inj
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  split
  · exact one_ne_zero
  next ne => exact sub_ne_zero.mpr (inj.ne (Ne.symm ne))
end

section
-- Step wp-hodge-conjecture.R2.H3.R2.H3.R1.H4.R1.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1. Credit: @drdedge.
/-!
# A continuous algebraic branch on a principal open is regular

A complex affine space is the only source used here. The result
allows an arbitrary Euclidean open containing a principal Zariski
open. We obtain one denominator nonzero everywhere on that set.

1. LocalRegular removes common factors from a continuous rational
   function. On the quotient by a prime polynomial, a translation
   parameter is algebraic over the translated coordinates. If the
   numerator is nonzero in the quotient, the corresponding family
   of lines meeting both zero loci cannot contain a neighborhood.
   The maximum principle on moving discs gives the converse at any
   common zero near which all denominator zeros force numerator zeros.
2. PlaneRoot gives differentiability away from finitely many base
   points by factoring polynomials over the univariate coefficient
   ring. A difference quotient gives the derivative at simple roots.
   Multiplication by the leading coefficient controls the size,
   and a factor for the omitted locus gives a continuous extension.
   Removable singularities and Liouville give polynomiality.
3. LineTest obtains uniform bounds on lines through each point
   of a generic open ball. Tensor interpolation on that ball and
   polynomial identity along lines suffice for a global numerator.
-/

open Filter Topology Set Metric
namespace LocalRegular
open MvPolynomial
variable {d : ℕ}

lemma polynomial_value {R A : Type} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    {u : A} (hu : IsAlgebraic R u) (p : Polynomial R) :
    IsAlgebraic R (Polynomial.aeval u p) := by
  induction p using Polynomial.induction_on with
  | C c => rw [Polynomial.aeval_C]; exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c _ =>
    rw [map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X]
    exact (isAlgebraic_algebraMap _).mul (hu.pow _)

lemma evalC {R B : Type} [CommRing R] [CommRing B] (a : R →+* B) (u : B) (x : R) :
    Polynomial.eval₂RingHom a u (Polynomial.C x) = a x := by simp

lemma evalX {R B : Type} [CommRing R] [CommRing B] (a : R →+* B) (u : B) :
    Polynomial.eval₂RingHom a u Polynomial.X = u := by simp

lemma obs {p A : MvPolynomial (Fin d) ℂ} (np : p ≠ 0) (v : Fin d → ℂ)
    {D : Type} [CommRing D] [IsDomain D] (j : MvPolynomial (Fin d) ℂ →+* D)
    (u : D) (jp : j p = 0) (ja : j A ≠ 0) :
    let α := eval₂Hom (j.comp C) (fun i => j (X i) - u * j (C (v i)))
    ∃ R, R ≠ 0 ∧ j A ∣ α R := by
  intro α
  let S := MvPolynomial (Fin d) ℂ
  let π : S →+* Polynomial S := eval₂Hom (Polynomial.C.comp C)
    (fun i => Polynomial.C (X i) + Polynomial.X * Polynomial.C (C (v i)))
  have split : (Polynomial.evalRingHom (0 : S)).comp π = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [π]
    intro i
    simp [π]
    rfl
  have aC (r) : α (C r) = j (C r) := MvPolynomial.eval₂Hom_C _ _ _
  have aX (i) : α (X i) = j (X i) - u * j (C (v i)) := MvPolynomial.eval₂Hom_X' _ _ _
  have comp : (Polynomial.eval₂RingHom α u).comp π = j := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,show π (C r) = Polynomial.C (C r) from eval₂Hom_C _ _ _,evalC,aC]
    intro i
    rw [RingHom.comp_apply,show π (X i) = Polynomial.C (X i) + Polynomial.X * Polynomial.C (C (v i))
      from eval₂Hom_X' _ _ _,map_add,map_mul,evalC,evalX,evalC,aX,aC,sub_add_cancel]
  let : Algebra S D := α.toAlgebra
  have eq (g : S) : Polynomial.aeval u (π g) = j g := DFunLike.congr_fun comp g
  have alg : IsAlgebraic S u := by
    refine ⟨π p,?_,?_⟩
    · intro he
      have h := DFunLike.congr_fun split p
      rw [RingHom.comp_apply,he,map_zero] at h
      exact np h.symm
    rw [eq,jp]
  have algA : IsAlgebraic S (j A) := eq A ▸ polynomial_value alg (π A)
  exact algA.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ja)

/-- Eliminate a translation parameter on the hypersurface ring.
This gives one nonzero obstruction that works for the whole set
of lines meeting both zero loci. -/
lemma eliminate {p A : MvPolynomial (Fin d) ℂ} (hp : Prime p) (nd : ¬ p ∣ A)
    (v : Fin d → ℂ) :
    ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ (y : Fin d → ℂ) (t : ℂ), eval y p = 0 → eval y A = 0 → eval (y - t • v) R = 0 := by
  let S := MvPolynomial (Fin d) ℂ
  let I : Ideal S := Ideal.span {p}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let B := S ⧸ I
  let j : S →+* Polynomial B := Polynomial.C.comp (Ideal.Quotient.mk I)
  let α : S →+* Polynomial B := eval₂Hom (j.comp C)
    (fun i => j (X i) - Polynomial.X * j (C (v i)))
  have jp : j p = 0 := by
    have he : Ideal.Quotient.mk I p = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl)
    rw [show j p = Polynomial.C (Ideal.Quotient.mk I p) from rfl,he,map_zero]
  have na : j A ≠ 0 :=
    Polynomial.C_ne_zero.mpr fun h => nd (Ideal.mem_span_singleton.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨R,nR,D,hD⟩ := obs (A := A) (D := Polynomial B) hp.ne_zero v j (Polynomial.X : Polynomial B) jp na
  refine ⟨R,nR,?_⟩
  intro y t yp ya
  have van (a : S) (h : a ∈ I) : eval y a = 0 := by
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,yp,zero_mul]
  let ρ := Polynomial.eval₂RingHom (Ideal.Quotient.lift I (eval y) van) t
  have e (q) : ρ (j q) = eval y q := by
    simp [ρ,j]
    rfl
  have shift : ρ.comp α = eval (y - t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply,show α (C r) = j (C r) from eval₂Hom_C _ _ _,e,eval_C,eval_C]
    intro i
    rw [RingHom.comp_apply,show α (X i) = j (X i) - Polynomial.X * j (C (v i))
      from eval₂Hom_X' _ _ _,map_sub,map_mul,e,e,eval_X,eval_C,eval_X]
    simp [ρ]
  change α R = j A * D at hD
  rw [← shift,RingHom.comp_apply,hD,map_mul,e,ya,zero_mul]
open MvPolynomial
variable {d : ℕ}

lemma ray_diff (p : MvPolynomial (Fin d) ℂ) (z v : Fin d → ℂ) :
    Differentiable ℂ (fun t : ℂ => eval (z + t • v) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact hp.mul ((differentiable_const _).add (differentiable_id.mul_const _))

lemma interior_zero {g : ℂ → ℂ} (dg : Differentiable ℂ g) {r : ℝ} (hr : 0 < r)
    (greater : ∀ t ∈ sphere (0 : ℂ) r, 2 * ‖g 0‖ < ‖g t‖) :
    ∃ t ∈ closedBall (0 : ℂ) r, g t = 0 := by
  by_contra! h
  have hn : 0 < ‖g 0‖ := norm_pos_iff.mpr (h 0 (mem_closedBall_self hr.le))
  have r0 : (0 : ℂ) ∈ closure (ball 0 r) := subset_closure (mem_ball_self hr)
  have diff : DifferentiableOn ℂ (fun t => (g t)⁻¹) (closure (ball 0 r)) := by
    rw [closure_ball _ hr.ne']
    exact dg.differentiableOn.inv h
  have cmp (t) (ht : t ∈ frontier (ball (0 : ℂ) r)) : ‖(g t)⁻¹‖ ≤ (2*‖g 0‖)⁻¹ := by
    rw [frontier_ball _ hr.ne'] at ht
    rw [norm_inv]
    exact (inv_strictAnti₀ (by positivity) (greater t ht)).le
  have bad := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball diff.diffContOnCl cmp r0
  rw [norm_inv] at bad
  exact (not_lt.mpr bad) (inv_strictAnti₀ hn (by linarith))

lemma nearby {p : MvPolynomial (Fin d) ℂ} {z v : Fin d → ℂ} (zero : eval z p = 0)
    (one : eval (z + v) p ≠ 0) {U : Set (Fin d → ℂ)} (hu : IsOpen U) (hz : z ∈ U) :
    ∀ᶠ x in 𝓝 z, ∃ t : ℂ, x + t • v ∈ U ∧ eval (x + t • v) p = 0 := by
  let g := fun x (t : ℂ) => eval (x + t • v) p
  have h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), g z t ≠ 0 := by
    rcases ((ray_diff p z v).analyticAt 0).eventually_eq_zero_or_eventually_ne_zero with h|h
    · have eq : EqOn (g z) (fun _ => 0) univ :=
        (show AnalyticOnNhd ℂ (g z) univ from fun x _ => (ray_diff p z v).analyticAt x).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) h
      exact (one (by simpa [g] using eq (mem_univ (1 : ℂ)))).elim
    exact h
  have cc : Continuous (fun q : (Fin d → ℂ) × ℂ => q.1 + q.2 • v) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have near : ∀ᶠ t in 𝓝 (0 : ℂ), z + t • v ∈ U :=
    (show Continuous (fun t : ℂ => z + t • v) from continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds (hu.mem_nhds (by simpa using hz))
  obtain ⟨δ,hd,mem⟩ := Metric.eventually_nhds_iff.mp
    (near.and (eventually_nhdsWithin_iff.mp h))
  let r := δ/2
  have hr : 0 < r := by unfold r; positivity
  have all : ∀ᶠ x in 𝓝 z, ∀ t ∈ closedBall (0 : ℂ) r, x + t • v ∈ U := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro t ht
    exact cc.continuousAt.preimage_mem_nhds
      (hu.mem_nhds (mem (lt_of_le_of_lt (mem_closedBall.mp ht) (by unfold r; linarith))).1)
  have bound : ∀ᶠ x in 𝓝 z, ∀ t ∈ sphere (0 : ℂ) r, 2 * ‖g x 0‖ < ‖g x t‖ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro t ht
    have h0 : t ≠ 0 := by
      intro ht'
      rw [mem_sphere,ht',dist_self] at ht
      exact hr.ne ht
    have nz : g z t ≠ 0 :=
      (mem (show dist t 0 < δ by rw [mem_sphere.mp ht]; unfold r; linarith)).2 h0
    have d1 : Continuous (fun q : (Fin d → ℂ) × ℂ => 2 * ‖g q.1 0‖) := by
      simp only [g,zero_smul,add_zero]
      exact continuous_const.mul (p.continuous_eval.comp continuous_fst).norm
    have d2 : Continuous (fun q : (Fin d → ℂ) × ℂ => ‖g q.1 q.2‖) :=
      (p.continuous_eval.comp cc).norm
    exact (isOpen_lt d1 d2).mem_nhds (show 2 * ‖g z 0‖ < ‖g z t‖ by
      simpa [g,zero] using (norm_pos_iff.mpr nz))
  filter_upwards [all,bound] with x hx hb
  obtain ⟨t,ht,e⟩ := interior_zero (ray_diff p x v) hr hb
  exact ⟨t,hx t ht,e⟩

lemma local_divides {p A : MvPolynomial (Fin d) ℂ} (hp : Prime p)
    {z : Fin d → ℂ} {U : Set (Fin d → ℂ)} (hu : IsOpen U) (hz : z ∈ U) (pz : eval z p = 0)
    (van : ∀ y ∈ U, eval y p = 0 → eval y A = 0) : p ∣ A := by
  obtain ⟨x,_,nx⟩ := FiniteDescent.dominant_nonzero (s := univ) ⟨z,univ_mem⟩ hp.ne_zero
  let v := x-z
  by_contra h
  obtain ⟨R,nr,e⟩ := eliminate hp h v
  have ev := nearby (v := v) pz (by simpa [v] using nx) hu hz
  obtain ⟨y,⟨t,mem,zero⟩,ny⟩ := FiniteDescent.dominant_nonzero ⟨z,ev⟩ nr
  exact ny (by simpa using e _ t zero (van _ mem zero))

lemma prime_at {B : MvPolynomial (Fin d) ℂ} {z : Fin d → ℂ} (nb : B ≠ 0) (zero : eval z B = 0) :
    ∃ p, Prime p ∧ p ∣ B ∧ eval z p = 0 := by
  induction B using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (nb rfl).elim
  | h₂ b hb => exact ((hb.map (eval z)).ne_zero zero).elim
  | h₃ a p na hp ih =>
    rw [map_mul,mul_eq_zero] at zero
    rcases zero with h|h
    · exact ⟨p,hp,dvd_mul_right _ _,h⟩
    obtain ⟨q,hq,dq,zq⟩ := ih na h
    exact ⟨q,hq,dvd_mul_of_dvd_right dq _,zq⟩

theorem affine_regular (d : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ)
    (hu : IsOpen U) (cf : ContinuousOn f U)
    (rat : ∃ A B : MvPolynomial (Fin d) ℂ, B ≠ 0 ∧
      ∀ x ∈ U, eval x A = eval x B * f x) :
    ∃ A B : MvPolynomial (Fin d) ℂ,
      ∀ x ∈ U, eval x B ≠ 0 ∧ eval x A = eval x B * f x := by
  obtain ⟨A,B,nb,eq⟩ := rat
  obtain ⟨a,b,c,copr,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' A B nb
  obtain ⟨nc,nb'⟩ := mul_ne_zero_iff.mp nb
  have simple (x) (hx : x ∈ U) : eval x a = eval x b * f x := by
    by_contra ne
    have cont := a.continuous_eval.continuousAt.sub (b.continuous_eval.continuousAt.mul
      ((cf x hx).continuousAt (hu.mem_nhds hx)))
    have ev := (cont.eventually_ne (sub_ne_zero.mpr ne)).and
      (show ∀ᶠ y in 𝓝 x, y ∈ U from hu.mem_nhds hx)
    obtain ⟨y,⟨h,hy⟩,ny⟩ := FiniteDescent.dominant_nonzero ⟨x,ev⟩ nc
    have e := eq y hy
    rw [map_mul,map_mul,mul_assoc] at e
    exact h (sub_eq_zero.mpr (mul_left_cancel₀ ny e))
  refine ⟨a,b,fun x hx => ⟨?_,simple x hx⟩⟩
  intro h
  obtain ⟨p,hp,dv,z⟩ := prime_at nb' h
  refine hp.not_isUnit (copr (local_divides hp hu hx z ?_) dv)
  intro y hy pz
  have bv : eval y b = 0 := zero_dvd_iff.mp (pz ▸ map_dvd (eval y) dv)
  rw [simple y hy,bv,zero_mul]

end LocalRegular

namespace PlaneRoot
open Polynomial
abbrev R := Polynomial ℂ
abbrev F := Polynomial R

noncomputable def atXY (x y : ℂ) : F →+* ℂ := eval₂RingHom (evalRingHom x) y
@[simp] lemma xy_C (x y : ℂ) (p : R) : atXY x y (C p) = eval x p := by simp [atXY]
@[simp] lemma xy_X (x y : ℂ) : atXY x y X = y := by simp [atXY]

lemma xy_cont (p : F) {f : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z) :
    ContinuousAt (fun t => atXY t (f t) p) z := by
  induction p using Polynomial.induction_on with
  | C c => simp only [xy_C]; exact c.continuous.continuousAt
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n c _ =>
    simp only [map_mul,map_pow,xy_C,xy_X]
    exact c.continuous.continuousAt.mul (hf.pow _)

lemma eliminate_t {K : Type} [CommRing K] [IsDomain K] {p q : Polynomial K} (hp : Prime p) (nd : ¬p ∣ q) :
    ∃ b : K, b ≠ 0 ∧ ∀ φ : Polynomial K →+* ℂ, φ p = 0 → φ q = 0 → φ (C b) = 0 := by
  let I : Ideal (Polynomial K) := Ideal.span {p}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  let B := Polynomial K ⧸ I
  let j := Ideal.Quotient.mk I
  let : Algebra K B := @RingHom.toAlgebra K B _ _ (j.comp C)
  have e (r : Polynomial K) : aeval (j X) r = j r := by
    induction r using Polynomial.induction_on with
    | C c => rw [aeval_C]; rfl
    | add p q hp hq => rw [map_add,map_add,hp,hq]
    | monomial n c _ =>
      rw [map_mul,map_pow,aeval_C,aeval_X,map_mul,map_pow]
      rfl
  have alg : IsAlgebraic K (j X) :=
    ⟨p,hp.ne_zero,(e p).trans (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr dvd_rfl))⟩
  have aq : IsAlgebraic K (j q) := e q ▸ LocalRegular.polynomial_value alg q
  have nq : j q ≠ 0 :=
    fun h => nd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨b,nb,D,eD⟩ := aq.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero nq)
  change j (C b) = j q * D at eD
  refine ⟨b,nb,?_⟩
  intro φ yp yq
  have van (a : Polynomial K) (h : a ∈ I) : φ a = 0 := by
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp h
    rw [map_mul,yp,zero_mul]
  let l := Ideal.Quotient.lift I φ van
  have h := congrArg l eD
  rw [map_mul] at h
  change φ (C b) = φ q * l D at h
  rw [h,yq,zero_mul]

private lemma away_from_roots {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∀ᶠ x in cofinite, p.eval x ≠ 0 :=
  (Polynomial.finite_setOfPred_isRoot hp).compl_mem_cofinite

lemma avoid {p q : F} (hp : Prime p) (nd : ¬p ∣ q) :
    ∀ᶠ t : ℂ in cofinite, ∀ y, atXY t y p = 0 → atXY t y q ≠ 0 := by
  obtain ⟨b,nb,h⟩ := eliminate_t hp nd
  filter_upwards [away_from_roots nb] with x hx
  intro y yp yq
  exact hx ((xy_C x y b).symm.trans (h (atXY x y) yp yq))

lemma regular_root (p : F) {z : ℂ} {f : ℂ → ℂ} (cf : ContinuousAt f z)
    (root : ∀ᶠ x in 𝓝 z, atXY x (f x) p = 0)
    (simple : atXY z (f z) (derivative p) ≠ 0) : DifferentiableAt ℂ f z := by
  let c : R := C (f z)
  let q := p /ₘ (X - C c)
  let a := eval c p
  let g := fun t => atXY t (f t) q
  have nz : g z ≠ 0 := by
    have e := congrArg (atXY z (f z)) (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative p c)
    simp only [map_add,map_mul,map_sub,xy_X,xy_C,c,eval_C,sub_self,zero_mul,add_zero] at e
    exact fun h => simple (e.symm.trans h)
  have identity (x) (hx : atXY x (f x) p = 0) : (f x-f z) * g x = -eval x a := by
    have e := congrArg (atXY x (f x)) (X_sub_C_mul_divByMonic_eq_sub_modByMonic p c)
    rw [map_mul,map_sub,xy_X,xy_C,show eval x c = f z from eval_C,map_sub,hx,zero_sub,
      modByMonic_X_sub_C_eq_C_eval,xy_C] at e
    exact e
  have az : eval z a = 0 := by
    have e := identity z root.self_of_nhds
    simpa using e.symm
  have cg : ContinuousAt g z := xy_cont q cf
  have h := hasDerivAt_iff_tendsto_slope.mp (a.differentiable z).hasDerivAt
  have d := (h.neg.div (cg.tendsto.mono_left nhdsWithin_le_nhds) nz)
  refine (hasDerivAt_iff_tendsto_slope.mpr (d.congr' (f₂ := slope f z) ?_)).differentiableAt
  filter_upwards [root.filter_mono nhdsWithin_le_nhds,
    cg.tendsto.eventually_ne nz |>.filter_mono nhdsWithin_le_nhds] with x hx hn
  simp only [Pi.div_apply,slope_def_field,az,sub_zero]
  rw [← neg_div,← identity x hx]
  field_simp

lemma generic_root (p : F) (np : p ≠ 0) :
    ∀ᶠ z : ℂ in cofinite, ∀ f : ℂ → ℂ, ContinuousAt f z →
      (∀ᶠ x in 𝓝 z, atXY x (f x) p = 0) → DifferentiableAt ℂ f z := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (np rfl).elim
  | h₂ b hb =>
    exact Eventually.of_forall fun z f _ h => ((hb.map (atXY z (f z))).ne_zero h.self_of_nhds).elim
  | h₃ a p na hp ih =>
    by_cases dv : p ∣ a
    · filter_upwards [ih na] with z hz
      intro f cf eq
      apply hz f cf
      filter_upwards [eq] with x hx
      rw [map_mul,mul_eq_zero] at hx
      rcases hx with h|h
      · have d := map_dvd (atXY x (f x)) dv
        rwa [h,zero_dvd_iff] at d
      exact h
    by_cases deg : p.natDegree = 0
    · have nc : p.coeff 0 ≠ 0 := fun h => hp.ne_zero
        ((eq_C_of_natDegree_eq_zero deg).trans (by rw [h,map_zero]))
      filter_upwards [ih na,away_from_roots nc] with z hz hn
      intro f cf eq
      apply hz f cf
      filter_upwards [eq,(p.coeff 0).continuous.continuousAt.eventually_ne hn] with x hx hnx
      rw [map_mul,eq_C_of_natDegree_eq_zero deg,xy_C] at hx
      exact (mul_eq_zero.mp hx).resolve_left hnx
    have simple : ¬p ∣ derivative p := fun h =>
      (natDegree_derivative_lt deg).not_ge (natDegree_le_of_dvd h (derivative_ne_zero.mpr deg))
    filter_upwards [ih na,avoid hp dv,avoid hp simple] with z hz sep good
    intro f cf eq
    by_cases zero : atXY z (f z) p = 0
    · apply regular_root p cf _ (good _ zero)
      filter_upwards [eq,(xy_cont a cf).eventually_ne (sep _ zero)] with x hx h
      rw [map_mul] at hx
      exact (mul_eq_zero.mp hx).resolve_right h
    apply hz f cf
    filter_upwards [eq,(xy_cont p cf).eventually_ne zero] with x hx h
    rw [map_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left h
lemma coeff_bound (p : F) (t y : ℂ) (root : atXY t y p = 0) :
    ‖eval t p.leadingCoeff * y‖ ≤ ∑ i ∈ Finset.range (p.natDegree+1), ‖eval t (p.coeff i)‖ := by
  rw [Finset.sum_range_succ,coeff_natDegree]
  change eval₂ (evalRingHom t) y p = 0 at root
  rw [eval₂_eq_sum_range,Finset.sum_range_succ,coeff_natDegree] at root
  simp only [coe_evalRingHom] at root
  rcases le_or_gt ‖y‖ 1 with h|h
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans
      (le_add_of_nonneg_left (by positivity)))
  by_cases pn : p.natDegree = 0
  · simp [pn] at root
    rw [root,zero_mul,norm_zero]
    positivity
  apply le_add_of_le_of_nonneg _ (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos (show 0 < ‖y‖ by linarith) (p.natDegree-1))
  rw [norm_mul,mul_assoc,← pow_succ',Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr pn),
    ← norm_pow,← norm_mul]
  have e := eq_neg_of_add_eq_zero_right root
  rw [e,norm_neg,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le
    (show i ≤ p.natDegree - 1 by have := Finset.mem_range.mp hi; omega)) (norm_nonneg _)

lemma extend (p : F) (np : p ≠ 0) (q : R) (nq : q ≠ 0)
    (f : ℂ → ℂ) (cf : ∀ x, eval x q ≠ 0 → ContinuousAt f x)
    (root : ∀ x, eval x q ≠ 0 → atXY x (f x) p = 0) :
    let h := fun x => eval x q * (eval x p.leadingCoeff * f x)
    Differentiable ℂ h ∧
      ∀ x, ‖h x‖ ≤ ∑ i ∈ Finset.range (p.natDegree+1), ‖eval x (q*p.coeff i)‖ := by
  intro h
  let H := fun x => ∑ i ∈ Finset.range (p.natDegree+1), ‖eval x (q*p.coeff i)‖
  have bound (x) : ‖h x‖ ≤ H x := by
    by_cases qx : eval x q = 0
    · simp only [h,qx,zero_mul,norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    simp only [h,H,eval_mul,norm_mul,← Finset.mul_sum]
    have b := coeff_bound p x (f x) (root x qx)
    rw [norm_mul] at b
    exact mul_le_mul_of_nonneg_left b (norm_nonneg _)
  refine ⟨?_,bound⟩
  have diff : ∀ᶠ t in cofinite, DifferentiableAt ℂ h t := by
    filter_upwards [generic_root p np,away_from_roots nq] with t ht qt
    have df := ht f (cf t qt) ((q.continuous.continuousAt.eventually_ne qt).mono root)
    exact (q.differentiable _).mul ((p.leadingCoeff.differentiable _).mul df)
  intro x
  apply AnalyticAt.differentiableAt
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (diff.filter_mono (nhdsNE_le_cofinite _))
  by_cases hx : eval x q = 0
  · have ct : Continuous H := continuous_finsetSum _ fun i _ => (q*p.coeff i).continuous.norm
    have zero : H x = 0 := by simp [H,hx]
    have hx' : h x = 0 := by simp [h,hx]
    rw [ContinuousAt,hx']
    exact squeeze_zero_norm bound (zero ▸ ct.continuousAt.tendsto)
  exact q.continuous.continuousAt.mul
    (p.leadingCoeff.continuous.continuousAt.mul (cf x hx))

lemma entire_polynomial (f : ℂ → ℂ) (df : Differentiable ℂ f) (D : ℕ) (C₀ : ℝ)
    (bound : ∀ z, 1 ≤ ‖z‖ → ‖f z‖ ≤ C₀ * ‖z‖^D) :
    ∃ p : R, p.natDegree ≤ D ∧ ∀ z, eval z p = f z := by
  induction D generalizing f C₀ with
  | zero =>
    obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      df.continuous.continuousOn
    have b : Bornology.IsBounded (range f) := by
      apply (isBounded_closedBall (x := (0 : ℂ)) (r := max K C₀)).subset
      rintro _ ⟨z,rfl⟩
      rw [mem_closedBall,dist_zero_right]
      rcases le_total ‖z‖ 1 with le|le
      · exact (hK z (by simpa using le)).trans (le_max_left _ _)
      exact le_max_of_le_right (by simpa using bound z le)
    exact ⟨C (f 0),by simp,fun z => (eval_C).trans (df.apply_eq_apply_of_bounded b 0 z)⟩
  | succ d ih =>
    let g := dslope f 0
    have dg : Differentiable ℂ g :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr df.differentiableOn)
    have formula (z) : z * g z = f z - f 0 := by
      simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z
    have b (z) (hz : 1 ≤ ‖z‖) : ‖g z‖ ≤ (C₀+‖f 0‖)*‖z‖^d := by
      apply le_of_mul_le_mul_left _ (show 0 < ‖z‖ by linarith)
      rw [← norm_mul,formula]
      apply (norm_sub_le _ _).trans
      calc
        _ ≤ C₀ * ‖z‖^(d+1) + ‖f 0‖ * ‖z‖^(d+1) :=
          add_le_add (bound z hz) (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz))
        _ = _ := by ring
    obtain ⟨p,hp,e⟩ := ih g dg _ b
    refine ⟨X*p+C (f 0),natDegree_add_le_of_degree_le ?_ ?_,?_⟩
    · exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    · simp
    intro z
    rw [eval_add,eval_mul,eval_X,eval_C,e,formula,sub_add_cancel]
end PlaneRoot

namespace LineTest
open MvPolynomial
variable {d : ℕ}

noncomputable def ray (b v : Fin d → ℂ) :
    MvPolynomial (Fin d) ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (v i))

lemma eval_ray (b v : Fin d → ℂ) (p : MvPolynomial (Fin d) ℂ) (t : ℂ) :
    Polynomial.eval t (ray b v p) = eval (b + t • v) p := by
  have e : (Polynomial.evalRingHom t).comp (ray b v) = eval (b + t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [ray]
    intro i
    simp [ray]
    exact mul_comm _ _
  exact DFunLike.congr_fun e p

lemma substitute (x : Fin (d+1) → ℂ) (c : ℂ) (p : Polynomial ℂ) :
    eval x (Polynomial.eval₂ C (X 0 - C c) p) = Polynomial.eval (x 0 - c) p := by
  rw [Polynomial.hom_eval₂,map_sub,eval_X,eval_C]
  have e : (eval x).comp C = RingHom.id ℂ := RingHom.ext fun t => eval_C _
  rw [e]
  rfl

lemma box (D d : ℕ) (V : Fin d → Set ℂ) (c : Fin d → ℂ)
    (mem : ∀ i, V i ∈ 𝓝 (c i)) (h : (Fin d → ℂ) → ℂ)
    (line : ∀ b, (∀ i, b i ∈ V i) → ∀ v, ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧
      ∀ t : ℂ, Polynomial.eval t p = h (b + t • v)) :
    ∃ P : MvPolynomial (Fin d) ℂ, ∀ b, (∀ i, b i ∈ V i) → eval b P = h b := by
  induction d with
  | zero =>
    refine ⟨C (h c),fun b _ => ?_⟩
    rw [eval_C,Subsingleton.elim b c]
  | succ d ih =>
    let W : Set ℂ := {t | c 0 + t ∈ V 0}
    have big : W.Infinite := infinite_of_mem_nhds (0 : ℂ)
      ((continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
        (show V 0 ∈ 𝓝 (c 0 + (0 : ℂ)) by simpa using mem 0))
    let a := fun i : Fin (D+1) => (big.natEmbedding W i.val).val
    have inj : Function.Injective a := fun i j e => Fin.ext
      ((big.natEmbedding W).injective (Subtype.ext e))
    let add := fun (t : ℂ) (x : Fin d → ℂ) => Fin.cons (α := fun _ => ℂ) t x
    let U := fun i : Fin d => V i.succ
    have lift (t) (ht : t ∈ V 0) (x) (hx : ∀ i, x i ∈ U i) : ∀ i, add t x i ∈ V i := by
      intro i
      cases i using Fin.cases with
      | zero => exact ht
      | succ i => exact hx i
    have child (i : Fin (D+1)) : ∃ P : MvPolynomial (Fin d) ℂ, ∀ x,
        (∀ j, x j ∈ U j) → eval x P = h (add (c 0 + a i) x) := by
      apply ih U (Fin.tail c) (fun j => mem j.succ) (fun x => h (add (c 0+a i) x))
      intro b hb v
      have hi : c 0 + a i ∈ V 0 := (big.natEmbedding W i.val).property
      obtain ⟨p,hp,e⟩ := line _ (lift _ hi b hb) (add 0 v)
      refine ⟨p,hp,fun t => ?_⟩
      rw [e]
      apply congrArg h
      funext j
      cases j using Fin.cases <;> simp [add]
    choose P e using child
    let Q := fun i => Polynomial.eval₂ C (X (0 : Fin (d+1)) - C (c 0))
      (Lagrange.basis Finset.univ a i)
    refine ⟨∑ i, rename Fin.succ (P i) * Q i,?_⟩
    intro b hb
    let x := Fin.tail b
    have hx : ∀ j, x j ∈ U j := fun j => hb j.succ
    obtain ⟨p,hp,ep⟩ := line _ (lift _ (mem_of_mem_nhds (mem 0)) x hx) (add 1 0)
    have formula (t : ℂ) : Polynomial.eval t p = h (add (c 0 + t) x) := by
      rw [ep]
      apply congrArg h
      funext j
      cases j using Fin.cases <;> simp [add]
    have deg : p.degree < ↑(Finset.univ : Finset (Fin (D+1))).card := by
      rw [Finset.card_univ,Fintype.card_fin]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (by exact_mod_cast Nat.lt_succ_of_le hp)
    have same := formula (b 0 - c 0)
    rw [add_sub_cancel,show add (b 0) x = b from Fin.cons_self_tail b,
      Lagrange.eq_interpolate inj.injOn deg,Lagrange.interpolate_apply,Polynomial.eval_finsetSum] at same
    rw [← same,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,eval_rename,show b ∘ Fin.succ = x from rfl,e i _ hx,Polynomial.eval_mul,
      Polynomial.eval_C,formula,show Q i = _ from rfl,substitute]

lemma polynomial (h : (Fin d → ℂ) → ℂ) (D : ℕ) (b : Fin d → ℂ)
    (line : ∀ᶠ x in 𝓝 b, ∀ v, ∃ p : Polynomial ℂ, p.natDegree ≤ D ∧
      ∀ t : ℂ, Polynomial.eval t p = h (x + t • v)) :
    ∃ P : MvPolynomial (Fin d) ℂ, ∀ x, eval x P = h x := by
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp line
  let V := fun i => ball (b i) r
  have cond (x : Fin d → ℂ) : (∀ i, x i ∈ V i) ↔ dist x b < r := by
    rw [dist_eq_norm_sub,pi_norm_lt_iff hr]
    simp [V,dist_eq_norm_sub]
  obtain ⟨P,e⟩ := box D d V b (fun _ => ball_mem_nhds _ hr) h
    (fun x hx => hr' ((cond x).mp hx))
  refine ⟨P,fun x => ?_⟩
  let v := x-b
  obtain ⟨p,_,hp⟩ := line.self_of_nhds v
  have eq : ray b v P = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply infinite_of_mem_nhds (0 : ℂ)
    have ct : Continuous (fun t : ℂ => b + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [ct.continuousAt.preimage_mem_nhds
      (show ball b r ∈ 𝓝 (b + (0 : ℂ) • v) by simpa using ball_mem_nhds b hr)] with t ht
    change Polynomial.eval t (ray b v P) = Polynomial.eval t p
    rw [eval_ray,hp,e _ ((cond _).mpr ht)]
  have g := hp 1
  rw [← eq,eval_ray] at g
  simpa [v] using g

end LineTest
namespace LineTest
open MvPolynomial
variable {d : ℕ}

lemma power_bound (p : MvPolynomial (Fin d) ℂ) :
    ∃ D : ℕ, ∀ (b v : Fin d → ℂ), ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℂ,
      1 ≤ ‖t‖ → ‖eval (b + t • v) p‖ ≤ K * ‖t‖^D := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun _ _ => ⟨‖c‖,norm_nonneg _,fun _ _ => by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨m,hm⟩ := hp
    obtain ⟨n,hn⟩ := hq
    refine ⟨m+n,fun b v => ?_⟩
    obtain ⟨M,nm,bm⟩ := hm b v
    obtain ⟨N,nn,bn⟩ := hn b v
    refine ⟨M+N,add_nonneg nm nn,fun t ht => ?_⟩
    rw [map_add,add_mul]
    apply (norm_add_le _ _).trans
    exact add_le_add ((bm t ht).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) nm))
      ((bn t ht).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) nn))
  | mul_X p i hp =>
    obtain ⟨m,hm⟩ := hp
    refine ⟨m+1,fun b v => ?_⟩
    obtain ⟨M,nm,bm⟩ := hm b v
    refine ⟨M*(‖b i‖+‖v i‖),by positivity,fun t ht => ?_⟩
    rw [map_mul,norm_mul,eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul,pow_succ,
      mul_mul_mul_comm M]
    apply mul_le_mul (bm t ht) _ (by positivity) (by positivity)
    apply (norm_add_le _ _).trans
    rw [norm_mul,add_mul,mul_comm ‖v i‖]
    exact add_le_add
      (le_mul_of_one_le_right (norm_nonneg _) ht) (le_refl _)

lemma sum_bound (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial (Fin d) ℂ) :
    ∃ D : ℕ, ∀ (b v : Fin d → ℂ), ∃ K : ℝ, ∀ t : ℂ, 1 ≤ ‖t‖ →
      (∑ i ∈ Finset.range (p.natDegree+1), ‖eval (b + t • v) (q*p.coeff i)‖) ≤ K * ‖t‖^D := by
  let S := Finset.range (p.natDegree+1)
  choose D hD using fun i => power_bound (q*p.coeff i)
  refine ⟨∑ i ∈ S, D i,fun b v => ?_⟩
  choose K nK hK using fun i => hD i b v
  refine ⟨∑ i ∈ S, K i,fun t ht => ?_⟩
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact (hK i t ht).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (Finset.single_le_sum (fun i _ => Nat.zero_le (D i)) hi)) (nK i))

end LineTest

namespace LineTest
open MvPolynomial
variable {d : ℕ}

lemma on_line (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial (Fin d) ℂ)
    (f : (Fin d → ℂ) → ℂ)
    (cf : ∀ x, eval x q ≠ 0 → ContinuousAt f x)
    (eq : ∀ x, eval x q ≠ 0 → Polynomial.eval₂ (eval x) (f x) p = 0)
    (b v : Fin d → ℂ) (qb : eval b q ≠ 0) (pb : eval b p.leadingCoeff ≠ 0)
    (D : ℕ) (K : ℝ) (bound : ∀ t : ℂ, 1 ≤ ‖t‖ →
      (∑ i ∈ Finset.range (p.natDegree+1), ‖eval (b + t • v) (q*p.coeff i)‖) ≤ K * ‖t‖^D) :
    ∃ r : Polynomial ℂ, r.natDegree ≤ D ∧ ∀ t : ℂ,
      Polynomial.eval t r = eval (b + t • v) q *
        (eval (b + t • v) p.leadingCoeff * f (b + t • v)) := by
  let z := fun t : ℂ => b + t • v
  have ct : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  let ψ := ray b v
  have nz (A) (n : eval b A ≠ 0) : ψ A ≠ 0 := by
    intro h
    have e := eval_ray b v A 0
    rw [show ray b v A = 0 from h,Polynomial.eval_zero,zero_smul,add_zero] at e
    exact n e.symm
  have lc : (p.map ψ).leadingCoeff = ψ p.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ (nz _ pb)
  have np : p.map ψ ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mp (by rw [lc]; exact nz _ pb)
  have em (t) : (Polynomial.evalRingHom t).comp ψ = eval (z t) :=
    RingHom.ext fun A => eval_ray b v A t
  have c (t) (h : Polynomial.eval t (ψ q) ≠ 0) : ContinuousAt (f ∘ z) t :=
    (cf _ (by rwa [← show Polynomial.eval t (ψ q) = eval (z t) q from eval_ray b v q t])).comp
      ct.continuousAt
  have e (t) (h : Polynomial.eval t (ψ q) ≠ 0) :
      PlaneRoot.atXY t ((f ∘ z) t) (p.map ψ) = 0 := by
    change Polynomial.eval₂ (Polynomial.evalRingHom t) (f (z t)) (p.map ψ) = 0
    rw [Polynomial.eval₂_map,em]
    exact eq _ (by rwa [← show Polynomial.eval t (ψ q) = eval (z t) q from eval_ray b v q t])
  obtain ⟨df,H⟩ := PlaneRoot.extend (p.map ψ) np (ψ q) (nz _ qb) (f ∘ z) c e
  obtain ⟨r,dr,er⟩ := PlaneRoot.entire_polynomial _ df D K (fun t ht => (H t).trans (by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero ψ (nz _ pb)]
    apply le_trans _ (bound t ht)
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.coeff_map,← map_mul]
    exact congrArg norm (eval_ray b v _ t)))
  refine ⟨r,dr,fun t => ?_⟩
  rw [er,lc]
  simp only [ψ,eval_ray,Function.comp_apply,z]

/-- Continuous algebraic functions on a complex Euclidean open
containing a principal Zariski open admit a single quotient formula
whose denominator is nowhere zero on the specified open. -/
theorem affine_root_regular (d : ℕ) (U : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ)
    (op : IsOpen U) (big : ∃ q : MvPolynomial (Fin d) ℂ, q ≠ 0 ∧
       ∀ x, eval x q ≠ 0 → x ∈ U)
    (cf : ContinuousOn f U)
    (root : ∃ P : MvPolynomial (Fin (d+1)) ℂ, P ≠ 0 ∧ ∀ x ∈ U,
       eval (Fin.cons (f x) x) P = 0) :
    ∃ A B : MvPolynomial (Fin d) ℂ, ∀ x ∈ U, eval x B ≠ 0 ∧ eval x A = eval x B * f x := by
  obtain ⟨q,nq,mem⟩ := big
  obtain ⟨P,nP,zero⟩ := root
  let p := finSuccEquiv ℂ d P
  have np : p ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv ℂ d).injective).mpr nP
  have eq (x) (n : eval x q ≠ 0) : Polynomial.eval₂ (eval x) (f x) p = 0 := by
    have e := zero x (mem _ n)
    rw [MvPolynomial.eval_eq_eval_mv_eval',Polynomial.eval_map] at e
    exact e
  have ct (x) (n : eval x q ≠ 0) : ContinuousAt f x :=
    (cf x (mem _ n)).continuousAt (op.mem_nhds (mem _ n))
  let h := fun x => eval x q * (eval x p.leadingCoeff * f x)
  let B := q * p.leadingCoeff
  have nb : B ≠ 0 := mul_ne_zero nq (Polynomial.leadingCoeff_ne_zero.mpr np)
  obtain ⟨b,_,ne⟩ := FiniteDescent.dominant_nonzero (s := univ) ⟨0,univ_mem⟩ nb
  obtain ⟨D,k⟩ := sum_bound p q
  have all : ∀ᶠ x in 𝓝 b, ∀ v, ∃ r : Polynomial ℂ, r.natDegree ≤ D ∧
      ∀ t : ℂ, Polynomial.eval t r = h (x + t • v) := by
    filter_upwards [B.continuous_eval.continuousAt.eventually_ne ne] with x nx
    intro v
    rw [show B = q * p.leadingCoeff from rfl,map_mul,mul_ne_zero_iff] at nx
    obtain ⟨K,hK⟩ := k x v
    exact on_line p q f ct eq x v nx.1 nx.2 D K hK
  obtain ⟨A,hA⟩ := polynomial h D b all
  apply LocalRegular.affine_regular d U f op cf
  refine ⟨A,B,nb,fun x _ => ?_⟩
  rw [hA,show B = q*p.leadingCoeff from rfl,map_mul,mul_assoc]

end LineTest

theorem scalarRegularity : FiniteDescent.H1 := by
  intro d U f op big cf root z hz
  obtain ⟨A,B,h⟩ := LineTest.affine_root_regular d U f op big cf root
  exact ⟨A,B,(h z hz).1,fun x hx => (h x hx).2⟩
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace ConeFacts
open MvPolynomial

variable {k : ℕ} {I : Type}

theorem projection_algebraic {m a : ℕ} {X : Set (HSpace m)} (sx : SmoothProj m a X)
    (L : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ)) :
    let T := {x : Fin (m+1) → ℂ | x ≠ 0 ∧ projPt x ∈ X}
    ∀ A : MvPolynomial (Fin (m+1)) ℂ,
      ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        eval (Fin.cons (eval x A) (L x)) P = 0 := by
  intro T A
  let V := EuclideanSpace ℂ (Fin (m+1) × Fin (0+1))
  let w : Fin (0+1) → ℂ := 1
  have nw : w ≠ 0 := one_ne_zero
  let F : C(HSpace m,HSpace 0) := ContinuousMap.const _ (projPt w)
  let D := {v : V | ∃ x ∈ X,
    ∃ (z : Fin (m+1) → ℂ) (t : Fin (0+1) → ℂ), z ≠ 0 ∧ t ≠ 0 ∧
      projPt z = x ∧ projPt t = F x ∧ ∀ i, v i = z i.1 * t i.2}
  obtain ⟨_,r,g,dg,bounds,cover⟩ := chartCover m 0 a X F sx
    (fun _ _ _ _ _ => ⟨fun _ => w,differentiableAt_const _,Eventually.of_forall fun _ => ⟨nw,rfl⟩⟩)
  have samples := samplingBound _ D a r g dg bounds cover
  have rel := coneDependence _ D a samples
  let R := MvPolynomial (Fin (a+1)) ℂ
  let l := fun t : T => L t.val
  let : Algebra R (T → ℂ) := (table l).toAlgebra
  let S := Subalgebra.algebraicClosure R (T → ℂ)
  let U := table (fun t : T => t.val)
  have coord (i : Fin (m+1)) : U (MvPolynomial.X i) ∈ S := by
    let row : V →L[ℂ] (Fin (m+1) → ℂ) := ContinuousLinearMap.pi fun j => EuclideanSpace.proj (j,0)
    let p : Fin (a+1) → (Fin (a+1) → ℂ) →L[ℂ] ℂ := fun j => ContinuousLinearMap.proj j
    let M : Fin (a+2) → V →L[ℂ] ℂ :=
      Fin.cons (EuclideanSpace.proj (i,0)) (fun j => (p j).comp (L.comp row))
    obtain ⟨P,ne,zero⟩ := rel M
    apply (root_iff _ (R := R)).mp
    apply (table_roots l _).mpr
    refine ⟨P,ne,?_⟩
    intro x
    let v : V := WithLp.toLp 2 (fun jk => x.val jk.1)
    have h : v ∈ D := ⟨projPt x.val,x.property.2,x.val,w,x.property.1,nw,rfl,rfl,
      fun _ => (mul_one _).symm⟩
    have read : (fun j => M j v) = Fin.cons (α := fun _ => ℂ) (U (MvPolynomial.X i) x) (l x) := by
      funext j
      cases j using Fin.cases with
      | zero =>
        dsimp only [M,Fin.cons_zero]
        exact (eval_X (f := x.val) i).symm
      | succ j =>
        dsimp only [M,Fin.cons_succ]
        rfl
    rw [← read]
    exact zero v h
  have mem : U A ∈ S := by
    induction A using MvPolynomial.induction_on with
    | C c =>
      have e : U (C c) = algebraMap R (T → ℂ) (C c) :=
        funext fun t => (eval_C (f := t.val) c).trans (eval_C (f := l t) c).symm
      rw [e]
      exact S.algebraMap_mem _
    | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul_X x i hx => rw [map_mul]; exact S.mul_mem hx (coord i)
  obtain ⟨P,nP,h⟩ := (table_roots l (U A)).mp ((root_iff _ (R := R)).mpr mem)
  exact ⟨P,nP,fun x hx => h ⟨x,hx⟩⟩

end ConeFacts
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
open MvPolynomial
variable {m a : ℕ} {X : Set (HSpace m)}
abbrev V (n : ℕ) := Fin (n+1) → ℂ
abbrev R (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ
def cone (X : Set (HSpace m)) : Set (V m) := {x | x ≠ 0 ∧ projPt x ∈ X}

lemma poly (sx : SmoothProj m a X) (L : V m →L[ℂ] V a) (A : R m) :
    ∃ F : Polynomial (R a), F ≠ 0 ∧ ∀ x ∈ cone X,
      (F.map (eval (L x))).eval (eval x A) = 0 := by
  obtain ⟨P,hP,h⟩ := ConeFacts.projection_algebraic sx L A
  refine ⟨finSuccEquiv ℂ (a+1) P, (map_ne_zero_iff _ (finSuccEquiv ℂ (a+1)).injective).mpr hP, ?_⟩
  intro x hx
  have t := h x hx
  rw [MvPolynomial.eval_eq_eval_mv_eval'] at t
  exact t

lemma finite (sx : SmoothProj m a X) (L : V m →L[ℂ] V a) :
    ∃ q : R a, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 → {x ∈ cone X | L x = y}.Finite := by
  classical
  choose F ne h using fun i => poly sx L (MvPolynomial.X i)
  refine ⟨∏ i, (F i).leadingCoeff, Finset.prod_ne_zero_iff.mpr (fun i _ =>
    Polynomial.leadingCoeff_ne_zero.mpr (ne i)), ?_⟩
  intro y hy
  rw [map_prod, Finset.prod_ne_zero_iff] at hy
  let S := fun i => (↑((F i).map (eval y)).roots.toFinset : Set ℂ)
  refine (Set.Finite.pi' (t := fun i => S i) (fun i => Finset.finite_toSet _)).subset ?_
  rintro x ⟨hx,rfl⟩ i
  have z : (F i).map (eval (L x)) ≠ 0 := by
    intro he
    apply hy i (Finset.mem_univ i)
    unfold Polynomial.leadingCoeff
    rw [← Polynomial.coeff_map, he, Polynomial.coeff_zero]
  have eq := h i x hx
  rw [eval_X] at eq
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots z).mpr eq)

lemma avoid (sx : SmoothProj m a X) (L : V m →L[ℂ] V a) (A : R m)
    (dense : cone X ⊆ closure {x ∈ cone X | eval x A ≠ 0}) :
    ∃ q : R a, q ≠ 0 ∧ ∀ x ∈ cone X, eval (L x) q ≠ 0 → eval x A ≠ 0 := by
  obtain ⟨F,nF,hF⟩ := poly sx L A
  obtain ⟨G,hG,g⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd nF 0
  rw [map_zero,sub_zero] at hG g
  refine ⟨G.coeff 0, mt Polynomial.X_dvd_iff.mpr g, ?_⟩
  let f := fun x => (G.map (eval (L x))).eval (eval x A)
  have cont : Continuous f := by
    simp only [f, Polynomial.eval_map,Polynomial.eval₂_eq_sum_range]
    apply continuous_finsetSum
    intro i _
    exact ((continuous_eval _).comp L.continuous).mul ((continuous_eval A).pow i)
  have sub : closure {x ∈ cone X | eval x A ≠ 0} ⊆ {x | f x = 0} := by
    apply closure_minimal _ (isClosed_eq cont continuous_const)
    rintro x ⟨hx,hn⟩
    have t := hF x hx
    rw [hG,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
      Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X] at t
    exact (mul_eq_zero.mp t).resolve_left (pow_ne_zero _ hn)
  intro x hx hq hz
  have e : f x = 0 := sub (dense hx)
  unfold f at e
  rw [hz,Polynomial.eval_zero_map,← Polynomial.coeff_zero_eq_eval_zero] at e
  exact hq e

theorem finite_good (sx : SmoothProj m a X) (L : V m →L[ℂ] V a) (A : R m)
    (dense : cone X ⊆ closure {x ∈ cone X | eval x A ≠ 0}) :
    ∃ q : R a, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 →
      {x ∈ cone X | L x = y}.Finite ∧ ∀ x ∈ cone X, L x = y → eval x A ≠ 0 := by
  obtain ⟨r,nr,hr⟩ := finite sx L
  obtain ⟨s,ns,hs⟩ := avoid sx L A dense
  refine ⟨r*s,mul_ne_zero nr ns,?_⟩
  intro y hy
  rw [map_mul,mul_ne_zero_iff] at hy
  exact ⟨hr y hy.1,fun x hx e => hs x hx (e.symm ▸ hy.2)⟩
end GenericFiber
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture GraphAtlas
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}

lemma closed_full (sx : SmoothProj m a X) : IsClosed (insert 0 (cone X)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have nz : x ≠ 0 := fun e => hx (Or.inl e)
  have cp : ContinuousAt projPt x := by
    apply continuousAt_pi.mpr
    intro ij
    exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
      (continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)
  have out : projPt x ∈ Xᶜ := fun h => hx (Or.inr ⟨nz,h⟩)
  filter_upwards [cp.preimage_mem_nhds ((projective_compact sx.1).isClosed.isOpen_compl.mem_nhds out),
    isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({0} : Set (V m))ᶜ from nz)] with z hz hn
  rintro (e|h)
  · exact hn e
  · exact hz h.2

lemma coercive (sx : SmoothProj m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ cone X, c * ‖x‖ ≤ ‖L x‖ := by
  let K := sphere (0 : V m) 1 ∩ insert 0 (cone X)
  have compact : IsCompact K := (isCompact_sphere _ _).inter_right (closed_full sx)
  have normed : ∀ x ∈ cone X, (‖x‖ : ℂ)⁻¹ • x ∈ K := by
    intro x hx
    have hn := norm_ne_zero_iff.mpr hx.1
    have nc : (‖x‖ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
    refine ⟨?_,Or.inr ⟨smul_ne_zero nc hx.1,?_⟩⟩
    · rw [mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hn]
    · rw [projPt_smul _ nc]
      exact hx.2
  by_cases h : K.Nonempty
  · obtain ⟨z,hz,minz⟩ := compact.exists_isMinOn h L.continuous.norm.continuousOn
    have nz : z ≠ 0 := by
      intro e
      have t := hz.1
      rw [e,mem_sphere,dist_self] at t
      exact zero_ne_one t
    refine ⟨‖L z‖,norm_pos_iff.mpr (ker z (hz.2.resolve_left nz)),?_⟩
    intro x hx
    have t : ‖L z‖ ≤ ‖L ((‖x‖ : ℂ)⁻¹ • x)‖ := minz (normed x hx)
    rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_eq_div] at t
    exact (le_div_iff₀ (norm_pos_iff.mpr hx.1)).mp t
  · exact ⟨1,one_pos,fun x hx => False.elim (h ⟨_,normed x hx⟩)⟩

theorem no_escape (sx : SmoothProj m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (W : Set (V m)) (oW : IsOpen W) (hit : ∀ x ∈ cone X, L x = y → x ∈ W) :
    ∀ᶠ v in 𝓝 y, ∀ x ∈ cone X, L x = v → x ∈ W := by
  obtain ⟨c,hc,b⟩ := coercive sx L ker
  let B := ‖y‖ + 1
  let K := closedBall (0 : V m) (B/c) ∩ insert 0 (cone X) ∩ Wᶜ
  have compact : IsCompact K :=
    ((isCompact_closedBall _ _).inter_right (closed_full sx)).inter_right oW.isClosed_compl
  have out : y ∈ (L '' K)ᶜ := by
    rintro ⟨x,⟨⟨_,hx⟩,hw⟩,eq⟩
    rcases hx with h|h
    · exact ny (eq.symm.trans (h ▸ map_zero L))
    · exact hw (hit x h eq)
  filter_upwards [(compact.image L.continuous).isClosed.isOpen_compl.mem_nhds out,
    continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖y‖ < B by unfold B; linarith))]
    with v hv hnorm
  intro x hx e
  by_contra hn
  apply hv
  refine ⟨x,⟨⟨?_,Or.inr hx⟩,hn⟩,e⟩
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ hc,mul_comm]
  exact (b x hx).trans ((congrArg norm e).le.trans (le_of_lt hnorm))

end GenericFiber
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}
def fiber (X : Set (HSpace m)) (L : V m →L[ℂ] V a) (y : V a) :=
  {x ∈ cone X | L x = y}

def branch (X : Set (HSpace m)) (L : V m →L[ℂ] V a) (y : V a) (x : V m) :=
  ∃ g : V a → V m, ContinuousAt g y ∧ g y = x ∧
    (∀ᶠ v in 𝓝 y, g v ∈ cone X ∧ L (g v) = v) ∧
    (∀ᶠ t in 𝓝 x, t ∈ cone X → g (L t) = t)

theorem sheets (sx : SmoothProj m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (fin : (fiber X L y).Finite)
    (br : ∀ x ∈ fiber X L y, branch X L y x) :
    ∃ g : fiber X L y → V a → V m,
      (∀ i, ContinuousAt (g i) y ∧ g i y = i.val) ∧
      ∀ᶠ v in 𝓝 y, Function.Injective (fun i => g i v) ∧
        range (fun i => g i v) = fiber X L v := by
  classical
  let I := ↥(fiber X L y)
  let : Fintype I := fin.fintype
  choose g cg eq fg inv using fun i : I => br i.val i.property
  refine ⟨g, fun i => ⟨cg i,eq i⟩, ?_⟩
  let W := ⋃ i : I, interior {t | t ∈ cone X → g i (L t) = t}
  have hit : ∀ x ∈ cone X, L x = y → x ∈ W := by
    intro x hx e
    let i : I := ⟨x,hx,e⟩
    exact mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr (inv i)⟩
  have inj : ∀ᶠ v in 𝓝 y, ∀ i j : I, i ≠ j → g i v ≠ g j v := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ ne => False.elim (ne e)
    have ne : g i y ≠ g j y := by rw [eq,eq]; exact fun t => e (Subtype.ext t)
    filter_upwards [((cg i).ne_iff_eventually_ne (cg j)).mp ne] with v hv
    exact fun _ => hv
  filter_upwards [inj,eventually_all.mpr fg,no_escape sx L ker ny W
    (isOpen_iUnion fun _ => isOpen_interior) hit] with v hi hf he
  refine ⟨fun i j t => Classical.byContradiction fun n => hi i j n t,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact hf i
  · rintro ⟨hx,e⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (he x hx e)
    have h : g i (L x) = x := interior_subset hi hx
    exact ⟨i,e ▸ h⟩
end GenericFiber
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}

lemma matching {r : ℕ} (f g : Fin r → V m)
    (fi : Function.Injective f) (_gi : Function.Injective g) (h : range f = range g) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, g (σ i) = f i := by
  classical
  choose σ s using fun i => show ∃ j, g j = f i from (show f i ∈ range g by rw [← h]; exact mem_range_self i)
  have inj : Function.Injective σ := fun i j e => fi ((s i).symm.trans ((congrArg g e).trans (s j)))
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj),s⟩

theorem globalize (sx : SmoothProj m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {U : Set (V a)} (oU : IsOpen U) (cU : IsPreconnected U)
    {z : V a} (hz : z ∈ U) (nz : ∀ y ∈ U, y ≠ 0)
    (fin : ∀ y ∈ U, (fiber X L y).Finite)
    (br : ∀ y ∈ U, ∀ x ∈ fiber X L y, branch X L y x) :
    ∃ (r : ℕ) (g : V a → Fin r → V m),
      (∀ y ∈ U, Function.Injective (g y) ∧ range (g y) = fiber X L y) ∧
      (∀ y ∈ U, ∃ σ : V a → Equiv.Perm (Fin r),
        ∀ i, ContinuousAt (fun v => g v (σ v i)) y) := by
  classical
  let n := fun y => Nat.card (fiber X L y)
  have ct : ContinuousOn n U := by
    intro y hy
    obtain ⟨g,_,h⟩ := sheets sx L ker (nz y hy) (fin y hy) (br y hy)
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := n y)).congr_of_eventuallyEq
    filter_upwards [h] with v hv
    change Nat.card (fiber X L v) = Nat.card (fiber X L y)
    rw [← hv.2]
    exact (Nat.card_congr (Equiv.ofInjective _ hv.1)).symm
  let r := n z
  have eqv : ∀ y ∈ U, Nonempty (Fin r ≃ fiber X L y) := by
    intro y hy
    let : Finite (fiber X L y) := (fin y hy).to_subtype
    have e : r = Nat.card (fiber X L y) := cU.constant ct hz hy
    rw [e]
    exact ⟨(Finite.equivFin _).symm⟩
  let e := fun y hy => Classical.choice (eqv y hy)
  let g : V a → Fin r → V m := fun y i => if h : y ∈ U then (e y h i).val else 0
  have spec : ∀ y ∈ U, Function.Injective (g y) ∧ range (g y) = fiber X L y := by
    intro y hy
    have eg : g y = fun i => (e y hy i).val := by funext i; simp only [g,hy, ↓reduceDIte]
    rw [eg]
    refine ⟨Subtype.val_injective.comp (e y hy).injective,Set.ext fun x => ⟨?_,?_⟩⟩
    · rintro ⟨i,rfl⟩
      exact (e y hy i).property
    · intro h
      exact ⟨(e y hy).symm ⟨x,h⟩,congrArg Subtype.val ((e y hy).apply_symm_apply _)⟩
  refine ⟨r,g,spec,?_⟩
  intro y hy
  obtain ⟨f,cf,hf⟩ := sheets sx L ker (nz y hy) (fin y hy) (br y hy)
  let p := fun v i => f (e y hy i) v
  have loc : ∀ᶠ v in 𝓝 y, ∃ σ : Equiv.Perm (Fin r), ∀ i, g v (σ i) = p v i := by
    filter_upwards [hf,oU.mem_nhds hy] with v hv hu
    apply matching _ _ (hv.1.comp (e y hy).injective) (spec v hu).1
    rw [(spec v hu).2,← hv.2]
    exact (e y hy).surjective.range_comp (fun i => f i v)
  choose σ hσ using fun v => show ∃ σ : Equiv.Perm (Fin r),
      (∃ τ : Equiv.Perm (Fin r), ∀ i, g v (τ i) = p v i) → ∀ i, g v (σ i) = p v i from by
    by_cases b : ∃ τ : Equiv.Perm (Fin r), ∀ i, g v (τ i) = p v i
    · exact ⟨b.choose,fun _ => b.choose_spec⟩
    · exact ⟨1,fun h => (b h).elim⟩
  refine ⟨σ,fun i => (cf (e y hy i)).1.congr_of_eventuallyEq ?_⟩
  filter_upwards [loc] with v hv
  exact hσ v hv i
end GenericFiber
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture GraphAtlas MvPolynomial
namespace ConeDomain
variable {a m : ℕ} {X : Set (HSpace m)}

def cone (X : Set (HSpace m)) : Set (Fin (m+1) → ℂ) := {x | x ≠ 0 ∧ projPt x ∈ X}

lemma chart (sx : SmoothProj m a X) {z : HSpace m} (hz : z ∈ X) :
    ∃ (u : HChartSpace a) (ε : ℝ) (g : HChartSpace a → Fin (m+1) → ℂ),
      HolLiftInto X (ball u ε) g ∧
      ∀ᶠ y in 𝓝 z, y ∈ X → ∃ t ∈ ball u ε, projPt (g t) = y := by
  obtain ⟨W,V,g,h,hg,op,hv,im,inv,e,_⟩ := sx.2.2 z hz
  have hw : h z ∈ W := by
    obtain ⟨x,hx,rfl⟩ := (show z ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨hz,hv⟩)
    rwa [e x hx]
  obtain ⟨ε,hε,sub⟩ := isOpen_iff.mp hg.1 _ hw
  have ret := eventually_nhdsWithin_iff.mp
    ((inv z ⟨hz,hv⟩).tendsto.eventually (show ∀ᶠ y in 𝓝 (h z), y ∈ ball (h z) ε from ball_mem_nhds _ hε))
  refine ⟨h z,ε,g,⟨isOpen_ball,hg.2.1.mono sub,fun x hx => hg.2.2 x (sub hx)⟩,?_⟩
  filter_upwards [ret,op.mem_nhds hv] with y hy vy xy
  obtain ⟨u,hu,eu⟩ := (show y ∈ (fun x => projPt (g x)) '' W by rw [im]; exact ⟨xy,vy⟩)
  refine ⟨u,?_,eu⟩
  have hh := hy ⟨xy,vy⟩
  rwa [← eu,e u hu] at hh

lemma diff_eval (B : MvPolynomial (Fin (m+1)) ℂ) :
    Differentiable ℂ (fun x => eval x B) := by
  induction B using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiable_const _
  | add x y dx dy => simp only [map_add]; exact dx.add dy
  | mul_X x i dx => simp only [map_mul,eval_X]; exact dx.mul (differentiable_apply i)

lemma continue_ball {u v y : HChartSpace a} {ε : ℝ}
    {f : HChartSpace a → ℂ} (df : DifferentiableOn ℂ f (ball u ε))
    (hv : v ∈ ball u ε) (hy : y ∈ ball u ε) (h : ∀ᶠ x in 𝓝 v, f x = 0) :
    f y = 0 := by
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight (y-v)
  let l := fun t => v + L t
  let U := l ⁻¹' ball u ε
  have dl : Differentiable ℂ l := (differentiable_const v).add L.differentiable
  have o : IsOpen U := isOpen_ball.preimage dl.continuous
  have cv : Convex ℝ U := by
    let A : ℂ →ᵃ[ℝ] HChartSpace a :=
      (AffineMap.const ℝ ℂ v) + ((L.restrictScalars ℝ).toLinearMap.toAffineMap)
    exact (convex_ball u ε).affine_preimage A
  have e : l 0 = v := by simp [l]
  have r : l 1 = y := by simp [l,L]
  have hu : (0 : ℂ) ∈ U := show l 0 ∈ ball u ε by rwa [e]
  have hy' : (1 : ℂ) ∈ U := show l 1 ∈ ball u ε by rwa [r]
  have d : DifferentiableOn ℂ (f ∘ l) U := df.comp dl.differentiableOn (fun _ h => h)
  have b : (f ∘ l) =ᶠ[𝓝 0] fun _ => 0 :=
    (dl.continuous.tendsto 0).eventually (show ∀ᶠ y in 𝓝 (l 0), f y = 0 by rwa [e])
  have z := (d.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      cv.isPreconnected hu b hy'
  simpa only [Function.comp_apply,r] using z

def vanishes (B : MvPolynomial (Fin (m+1)) ℂ) (x : HSpace m) : Prop :=
  ∀ z, z ≠ 0 → projPt z = x → eval z B = 0

lemma unique_chart {u v : HChartSpace a} {ε : ℝ} {g : HChartSpace a → Fin (m+1) → ℂ}
    (hg : HolLiftInto X (ball u ε) g)
    {B : MvPolynomial (Fin (m+1)) ℂ} (hv : v ∈ ball u ε)
    (h : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t))) :
    ∀ y ∈ ball u ε, vanishes B (projPt (g y)) := by
  intro y hy z nz ez
  obtain ⟨c,nc,rfl⟩ := proportional nz (hg.2.2 y hy).1 ez
  have d : DifferentiableOn ℂ (fun t => eval (c • g t) B) (ball u ε) :=
    (diff_eval B).comp_differentiableOn (hg.2.1.const_smul c)
  apply continue_ball d hv hy
  filter_upwards [h,hg.1.mem_nhds hv] with t ht htm
  exact ht _ (smul_ne_zero nc (hg.2.2 t htm).1) (projPt_smul _ nc)

def region (X : Set (HSpace m)) (B : MvPolynomial (Fin (m+1)) ℂ) :=
  {x | ∀ᶠ y in 𝓝 x, y ∈ X → vanishes B y}

lemma region_all (sx : SmoothProj m a X) {B : MvPolynomial (Fin (m+1)) ℂ}
    (non : (X ∩ region X B).Nonempty) : X ⊆ region X B := by
  have op : IsOpen (region X B) := isOpen_setOfPred_eventually_nhds
  have closed : X ∩ closure (X ∩ region X B) ⊆ region X B := by
    rintro x ⟨hx,cl⟩
    obtain ⟨u,ε,g,hg,near⟩ := chart sx hx
    obtain ⟨y,hy,xy,ry⟩ := mem_closure_iff_nhds.mp cl _ near
    obtain ⟨v,hv,ev⟩ := hy xy
    have cv := (chart_proj (hg.2.1.differentiableAt (hg.1.mem_nhds hv)) (hg.2.2 v hv).1).continuousAt
    have loc : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t)) := by
      have rv : projPt (g v) ∈ region X B := ev.symm ▸ ry
      filter_upwards [cv.eventually (show ∀ᶠ z in 𝓝 (projPt (g v)), z ∈ X → vanishes B z from rv),
        hg.1.mem_nhds hv] with t ht hu
      exact ht (hg.2.2 t hu).2
    change ∀ᶠ y in 𝓝 x, y ∈ X → vanishes B y
    filter_upwards [near] with w hw xw
    obtain ⟨t,ht,rfl⟩ := hw xw
    exact unique_chart hg hv loc t ht
  intro x hx
  by_contra nh
  let V := (closure (X ∩ region X B))ᶜ
  have sub : X ⊆ region X B ∪ V := fun y hy => or_iff_not_imp_right.mpr
    (fun ny => closed ⟨hy,not_not.mp ny⟩)
  obtain ⟨y,hy,ry,ny⟩ := sx.2.1.2 _ _ op isClosed_closure.isOpen_compl sub non
    ⟨x,hx,fun h => nh (closed ⟨hx,h⟩)⟩
  exact ny (subset_closure ⟨hy,ry⟩)

lemma lift_vanish {z : Fin (m+1) → ℂ} (hz : z ∈ cone X)
    {B : MvPolynomial (Fin (m+1)) ℂ} (h : ∀ᶠ w in 𝓝 z, w ∈ cone X → eval w B = 0) :
    vanishes B (projPt z) := by
  intro w nw ew
  obtain ⟨c,_,rfl⟩ := proportional nw hz.1 ew
  let L := fun t : ℂ => t • z
  have d : Differentiable ℂ L := ((ContinuousLinearMap.id ℂ ℂ).smulRight z).differentiable
  have e : L 1 = z := one_smul _ _
  have zero : (fun t => eval (L t) B) =ᶠ[𝓝 1] fun _ => 0 := by
    have loc : ∀ᶠ w in 𝓝 (L 1), w ∈ cone X → eval w B = 0 := by rwa [e]
    filter_upwards [(d.continuous.tendsto 1).eventually loc,
      (continuousAt_id (x := (1 : ℂ))).eventually_ne one_ne_zero] with t ht nt
    exact ht ⟨smul_ne_zero nt hz.1,(projPt_smul z nt).symm ▸ hz.2⟩
  have a := (((diff_eval B).comp d).differentiableOn.analyticOnNhd isOpen_univ)
  exact a.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
    (mem_univ 1) zero (mem_univ c)

lemma propagate (sx : SmoothProj m a X) {z : Fin (m+1) → ℂ} (hz : z ∈ cone X)
    {B : MvPolynomial (Fin (m+1)) ℂ} (h : ∀ᶠ w in 𝓝 z, w ∈ cone X → eval w B = 0) :
    ∀ w ∈ cone X, eval w B = 0 := by
  obtain ⟨u,ε,g,hg,near⟩ := chart sx hz.2
  obtain ⟨v,hv,ev⟩ := near.self_of_nhds hz.2
  obtain ⟨c,nc,ec⟩ := proportional hz.1 (hg.2.2 v hv).1 ev.symm
  have cg : ContinuousAt (fun y => c • g y) v :=
    (hg.2.1.differentiableAt (hg.1.mem_nhds hv)).continuousAt.const_smul c
  have loc : ∀ᶠ t in 𝓝 v, vanishes B (projPt (g t)) := by
    have ss := h.eventually_nhds
    rw [ec] at ss
    filter_upwards [cg.eventually ss,hg.1.mem_nhds hv] with t ht hu
    rw [← projPt_smul (g t) nc]
    exact lift_vanish ⟨smul_ne_zero nc (hg.2.2 t hu).1,(projPt_smul _ nc).symm ▸ (hg.2.2 t hu).2⟩ ht
  have mem : projPt z ∈ region X B := by
    change ∀ᶠ y in 𝓝 (projPt z), y ∈ X → vanishes B y
    filter_upwards [near] with w hw xw
    obtain ⟨t,ht,rfl⟩ := hw xw
    exact unique_chart hg hv loc t ht
  intro w hw
  have r : ∀ᶠ y in 𝓝 (projPt w), y ∈ X → vanishes B y := region_all sx ⟨_,hz.2,mem⟩ hw.2
  exact r.self_of_nhds hw.2 w hw.1 rfl

theorem cone_domain (sx : SmoothProj m a X)
    (A B : MvPolynomial (Fin (m+1)) ℂ)
    (h : ∀ x ∈ cone X, eval x A * eval x B = 0) :
    (∀ x ∈ cone X, eval x A = 0) ∨ (∀ x ∈ cone X, eval x B = 0) := by
  by_cases ha : ∀ x ∈ cone X, eval x A = 0
  · exact Or.inl ha
  push Not at ha
  obtain ⟨z,hz,nz⟩ := ha
  right
  apply propagate sx hz
  filter_upwards [A.continuous_eval.continuousAt.eventually_ne nz] with x nx hx
  exact (mul_eq_zero.mp (h x hx)).resolve_left nx

theorem cone_density (sx : SmoothProj m a X) {B : MvPolynomial (Fin (m+1)) ℂ}
    (non : ∃ x ∈ cone X, eval x B ≠ 0) :
    cone X ⊆ closure {x | x ∈ cone X ∧ eval x B ≠ 0} := by
  obtain ⟨x,hx,nx⟩ := non
  intro z hz
  by_contra nh
  apply nx
  refine propagate sx hz ?_ x hx
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds nh] with t ht h
  exact not_not.mp fun n => ht (subset_closure ⟨h,n⟩)

end ConeDomain
end

section
namespace GoodProjection
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
open MvPolynomial

variable {m d : ℕ}

variable {n : ℕ}

open ConeDomain
variable {a : ℕ} {X : Set (HSpace m)}

/-- A single form distinguishes the members of any countable family
of distinct points. No upper degree bound for the fibre is needed. -/
theorem separates {ι : Type} [Countable ι] (v : ι → Fin (m+1) → ℂ)
    (inj : Function.Injective v) :
    ∃ θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ, Function.Injective (fun i => θ (v i)) := by
  let I := {p : ι × ι // p.1 ≠ p.2}
  obtain ⟨K,h⟩ := GenericChart.avoids (fun p : I => v p.val.1 - v p.val.2)
    (fun p => sub_ne_zero.mpr (inj.ne p.property))
  refine ⟨K,?_⟩
  intro i j e
  by_contra n
  apply h ⟨(i,j),n⟩
  rw [map_sub]
  exact sub_eq_zero.mpr e

theorem separates_set {S : Set (Fin (m+1) → ℂ)} (fin : S.Finite) :
    ∃ θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ, InjOn θ S := by
  let : Countable S := fin.countable.to_subtype
  obtain ⟨θ,h⟩ := separates (fun x : S => x.val) Subtype.val_injective
  exact ⟨θ,fun x hx y hy e => congrArg Subtype.val (@h ⟨x,hx⟩ ⟨y,hy⟩ e)⟩

theorem pull_dense (sx : SmoothProj m a X)
    (M : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ))
    (dom : ∃ b, M '' cone X ∈ 𝓝 b)
    {V : Set (Fin (a+1) → ℂ)}
    (big : ∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 → y ∈ V) :
    cone X ⊆ closure {x | x ∈ cone X ∧ M x ∈ V} := by
  obtain ⟨q,nq,sub⟩ := big
  obtain ⟨_,⟨x,hx,rfl⟩,n⟩ := FiniteDescent.dominant_nonzero dom nq
  obtain ⟨F,hF⟩ := FiniteDescent.linear_pull M
  rw [← hF] at n
  apply (cone_density sx ⟨x,hx,n⟩).trans
  apply closure_mono
  rintro t ⟨ht,ne⟩
  rw [hF] at ne
  exact ⟨ht,sub _ ne⟩

end GoodProjection
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture MvPolynomial
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
abbrev RingOf (a : ℕ) := MvPolynomial (Fin (a+1)) ℂ
abbrev Space (a : ℕ) := Fin (a+1) → ℂ

lemma subst_poly (M : Space m →L[ℂ] Space a) (A : RingOf m)
    (F : Polynomial (RingOf a)) :
    ∃ P : RingOf m, ∀ x, eval x P = (F.map (eval (M x))).eval (eval x A) := by
  obtain ⟨L,e⟩ := FiniteDescent.linear_pull M
  refine ⟨Polynomial.eval₂ L A F,fun x => ?_⟩
  rw [Polynomial.eval_map,Polynomial.eval₂_eq_sum_range,Polynomial.eval₂_eq_sum_range,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_pow,e]

theorem simple_relation (sx : SmoothProj m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) (A : RingOf m) :
    ∃ (F : Polynomial (RingOf a)) (q : RingOf a), q ≠ 0 ∧
      (∀ x ∈ cone X, (F.map (eval (M x))).eval (eval x A) = 0) ∧
      (∀ x ∈ cone X, eval (M x) q ≠ 0 →
        ((Polynomial.derivative F).map (eval (M x))).eval (eval x A) ≠ 0) := by
  classical
  let Rel := fun n : ℕ => ∃ F : Polynomial (RingOf a), F ≠ 0 ∧ F.natDegree = n ∧
    ∀ x ∈ cone X, (F.map (eval (M x))).eval (eval x A) = 0
  have non : ∃ n, Rel n := by
    obtain ⟨F,hF,e⟩ := GenericFiber.poly sx M A
    exact ⟨_,F,hF,rfl,e⟩
  obtain ⟨F,nF,deg,zero⟩ := Nat.find_spec non
  have pos : F.natDegree ≠ 0 := by
    intro e
    have eq := Polynomial.eq_C_of_natDegree_eq_zero e
    have nz : F.coeff 0 ≠ 0 := fun h => nF (eq.trans (by rw [h,map_zero]))
    obtain ⟨_,⟨x,hx,rfl⟩,ne⟩ := FiniteDescent.dominant_nonzero dom nz
    apply ne
    have z := zero x hx
    rwa [eq,Polynomial.map_C,Polynomial.eval_C] at z
  obtain ⟨P,p⟩ := subst_poly M A (Polynomial.derivative F)
  have exists_ne : ∃ x ∈ cone X, eval x P ≠ 0 := by
    by_contra! z
    apply Nat.find_min non (show (Polynomial.derivative F).natDegree < Nat.find non from
      (Polynomial.natDegree_derivative_lt pos).trans_eq deg)
    exact ⟨_,Polynomial.derivative_ne_zero.mpr pos,rfl,fun x hx => (p x).symm.trans (z x hx)⟩
  obtain ⟨q,nq,hq⟩ := GenericFiber.avoid sx M P (cone_density sx exists_ne)
  exact ⟨F,q,nq,zero,fun x hx ne => (p x) ▸ hq x hx ne⟩

theorem simple_coordinates (sx : SmoothProj m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) :
    ∃ (F : Fin (m+1) → Polynomial (RingOf a)) (q : RingOf a), q ≠ 0 ∧
      (∀ x ∈ cone X, ∀ i, ((F i).map (eval (M x))).eval (x i) = 0) ∧
      (∀ x ∈ cone X, eval (M x) q ≠ 0 → ∀ i,
        ((Polynomial.derivative (F i)).map (eval (M x))).eval (x i) ≠ 0) := by
  choose F q n h g using fun i => simple_relation sx M dom (MvPolynomial.X i)
  refine ⟨F,∏ i, q i,Finset.prod_ne_zero_iff.mpr (fun i _ => n i),?_,?_⟩
  · intro x hx i
    simpa only [eval_X] using h i x hx
  intro x hx ne i
  rw [map_prod,Finset.prod_ne_zero_iff] at ne
  simpa only [eval_X] using g i x hx (ne i (Finset.mem_univ _))

end GoodProjection
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture MvPolynomial
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}

lemma curve_derivative {b : ℂ → Space a} {u : ℂ → ℂ} {c : ℂ}
    (db : HasDerivAt b 0 0) (du : HasDerivAt u c 0) (P : Polynomial (RingOf a)) :
    HasDerivAt (fun t => (P.map (eval (b t))).eval (u t))
      (((Polynomial.derivative P).map (eval (b 0))).eval (u 0) * c) 0 := by
  have coeff (A : RingOf a) : HasDerivAt (fun t => eval (b t) A) 0 0 := by
    have h := ((diff_eval A) (b 0)).hasFDerivAt.comp_hasDerivAt 0 db
    rw [map_zero] at h
    exact h
  induction P using Polynomial.induction_on with
  | C A =>
    simp only [Polynomial.derivative_C,Polynomial.map_C,Polynomial.eval_C,Polynomial.map_zero,
      Polynomial.eval_zero,zero_mul]
    exact coeff A
  | add P Q dp dq =>
    simp only [map_add,Polynomial.map_add,Polynomial.eval_add,add_mul]
    exact dp.add dq
  | monomial n A _ =>
    simp only [Polynomial.derivative_C_mul_X_pow,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_C,Polynomial.map_X,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
      Polynomial.eval_X,map_mul,map_natCast,Polynomial.map_natCast,Polynomial.eval_natCast]
    convert! (coeff A).mul (du.pow (n+1)) using 1
    all_goals first | rfl | simp only [Pi.pow_apply]; ring

/-- A tangent vector can be tested on holomorphic arcs. -/
def Regular (T : Set (Space m)) (M : Space m →L[ℂ] Space a) (x : Space m) : Prop :=
  ∀ (u : ℂ → Space m) (v : Space m), u 0 = x → HasDerivAt u v 0 →
    (∀ᶠ t in 𝓝 0, u t ∈ T) → M v = 0 → v = 0

theorem generic_regular (sx : SmoothProj m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) :
    ∃ q : RingOf a, q ≠ 0 ∧ ∀ x ∈ cone X, eval (M x) q ≠ 0 → Regular (cone X) M x := by
  obtain ⟨F,q,nq,h,d⟩ := simple_coordinates sx M dom
  refine ⟨q,nq,?_⟩
  rintro _ hx hn u v rfl du hu mv
  have db := M.hasFDerivAt.comp_hasDerivAt 0 du
  rw [mv] at db
  funext i
  let p : Space m →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have der := curve_derivative db (p.hasFDerivAt.comp_hasDerivAt 0 du) (F i)
  have eq : (fun t => (((F i).map (eval ((M ∘ u) t))).eval ((p ∘ u) t))) =ᶠ[𝓝 0]
      fun _ => 0 := hu.mono fun t ht => h (u t) ht i
  have z := (der.congr_of_eventuallyEq eq.symm).unique (hasDerivAt_const _ _)
  exact (mul_eq_zero.mp z).resolve_left (d _ hx hn i)

end GoodProjection
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture GraphAtlas
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
/-- Apply Schwarz to the first order remainder, on balls centered
at a moving point. This argument works in several variables. -/

abbrev Param (a : ℕ) := ℂ × HChartSpace a

lemma lifted_chart (sx : SmoothProj m a X) {z : Space m} (hz : z ∈ cone X) :
    ∃ (p : Param a) (f : Param a → Space m) (J : Param a →L[ℂ] Space m) (s : Space m → Param a),
      f p = z ∧ HasStrictFDerivAt f J p ∧ Function.Injective J ∧
      (∀ᶠ t in 𝓝 p, f t ∈ cone X) ∧ Tendsto s (𝓝[cone X] z) (𝓝 p) ∧
      ∀ᶠ w in 𝓝[cone X] z, f (s w) = w := by
  obtain ⟨U,V,g,h,hg,op,xV,img,inv,left,imm⟩ := sx.2.2 _ hz.2
  obtain ⟨u,hu,eu⟩ := img.symm ▸ (show projPt z ∈ X ∩ V from ⟨hz.2,xV⟩)
  obtain ⟨k,nk,ek⟩ := proportional hz.1 (hg.2.2 u hu).1 eu.symm
  have nz := (hg.2.2 u hu).1
  have du := ConeProjection.strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (k,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    k • (D.comp (ContinuousLinearMap.snd ℂ ℂ _)) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne nk
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact projPt_smul (g t.2) ht
  have dpf := (GraphAtlas.projector_diff (show f p ≠ 0 by exact smul_ne_zero nk nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (GraphAtlas.projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change k • D y + b • g u = k • D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨j,nj⟩ : ∃ j, g u j ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  let H : Space m → HChartSpace a := h ∘ projPt
  let s : Space m → E := fun w => (w j / g (H w) j,H w)
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  have tp : Tendsto projPt (𝓝[cone X] z) (𝓝[X ∩ V] (projPt z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have c := (GraphAtlas.projector_diff hz.1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X))
    refine ⟨c,?_⟩
    filter_upwards [self_mem_nhdsWithin,c.eventually (op.eventually_mem xV)] with w hw hv
    exact ⟨hw.2,hv⟩
  have th : Tendsto H (𝓝[cone X] z) (𝓝 u) := by
    have b := (inv _ ⟨hz.2,xV⟩).tendsto.comp tp
    rw [← eu,left u hu] at b
    exact b
  have gj := (continuous_apply j).continuousAt.tendsto.comp
    ((du.hasFDerivAt.continuousAt.tendsto).comp th)
  refine ⟨p,f,J,s,ek.symm,df,inj,?_,?_,?_⟩
  · filter_upwards [fst_ne,snd_mem] with t ht htm
    exact ⟨smul_ne_zero ht (hg.2.2 _ htm).1,(projPt_smul _ ht).symm ▸ (hg.2.2 _ htm).2⟩
  · have lim := ((continuous_apply j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X) (a := z))).div gj nj
    have ez : z j / g u j = k := by rw [ek,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nj]
    rw [ez] at lim
    exact lim.prodMk_nhds th
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.mp tp).2, gj.eventually_ne nj]
    with w hw hm hn
  obtain ⟨t,ht,et⟩ := img.symm ▸ (show projPt w ∈ X ∩ V from hm)
  have et' : H w = t := by unfold H; rw [Function.comp_apply,← et,left t ht]
  obtain ⟨b,_,eb⟩ := proportional hw.1 (hg.2.2 t ht).1 et.symm
  change g (H w) j ≠ 0 at hn
  change (w j / g (H w) j) • g (H w) = w
  rw [et'] at hn ⊢
  rw [eb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]

end GoodProjection
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture MvPolynomial
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}

/-- Transversality implies a continuous local section that is also
a left inverse on an entire relative neighborhood. -/
theorem local_section (sx : SmoothProj m a X) (M : Space m →L[ℂ] Space a)
    {x : Space m} (hx : x ∈ cone X) (regular : Regular (cone X) M x) :
    ∃ g : Space a → Space m, ContinuousAt g (M x) ∧ g (M x) = x ∧
      (∀ᶠ v in 𝓝 (M x), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 x, t ∈ cone X → g (M t) = t) := by
  obtain ⟨p,f,J,s,rfl,df,inj,near,ts,fs⟩ := lifted_chart sx hx
  let D := M.comp J
  have ider : Function.Injective D := by
    suffices ∀ v, D v = 0 → v = 0 from
      fun u v h => sub_eq_zero.mp (this _ (by rw [map_sub,sub_eq_zero.mpr h]))
    intro v hv
    let A : ℂ → Param a := fun t => p + t • v
    have da : HasDerivAt A v 0 := by
      have h := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).hasFDerivAt.hasDerivAt (x := 0)
      simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
        using h.const_add p
    have e : A 0 = p := by simp [A]
    have d := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 da e.symm
    have mem : ∀ᶠ t in 𝓝 0, (f ∘ A) t ∈ cone X :=
      da.continuousAt.eventually (show ∀ᶠ t in 𝓝 (A 0), f t ∈ cone X by rwa [e])
    have r := regular _ _ (congrArg f e) d mem hv
    exact inj (r.trans (map_zero J).symm)
  have dim : Module.finrank ℂ (Param a) = Module.finrank ℂ (Space a) := by
    simp [Param,Space,HChartSpace,Module.finrank_prod,add_comm]
  have sur : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) dim).mp ider
  let E := (LinearEquiv.ofBijective D.toLinearMap ⟨ider,sur⟩).toContinuousLinearEquiv
  have d : HasStrictFDerivAt (M ∘ f) E.toContinuousLinearMap p :=
    M.hasStrictFDerivAt.comp p df
  let r := d.localInverse _ E p
  have e : r (M (f p)) = p := d.localInverse_apply_image
  have tr : Tendsto r (𝓝 (M (f p))) (𝓝 p) := d.localInverse_tendsto
  refine ⟨f ∘ r,?_,congrArg f e,?_,?_⟩
  · exact (show ContinuousAt f (r (M (f p))) by rw [e]; exact df.hasFDerivAt.continuousAt).comp d.localInverse_continuousAt
  · exact (tr.eventually near).and d.eventually_right_inverse
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [ts.eventually d.eventually_left_inverse,fs] with t ht eq
  change r (M (f (s t))) = s t at ht
  rw [eq] at ht
  exact (congrArg f ht).trans eq

theorem generic_section (sx : SmoothProj m a X) (M : Space m →L[ℂ] Space a)
    (dom : ∃ b, M '' cone X ∈ 𝓝 b) :
    ∃ q : RingOf a, q ≠ 0 ∧ ∀ x ∈ cone X, eval (M x) q ≠ 0 →
    ∃ g : Space a → Space m, ContinuousAt g (M x) ∧ g (M x) = x ∧
      (∀ᶠ v in 𝓝 (M x), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 x, t ∈ cone X → g (M t) = t) := by
  obtain ⟨q,nq,h⟩ := generic_regular sx M dom
  exact ⟨q,nq,fun x hx n => local_section sx M hx (h _ hx n)⟩
end GoodProjection
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture MvPolynomial
namespace GenericFiber
variable {m a : ℕ} {X : Set (HSpace m)}

theorem finite_of_branch (sx : SmoothProj m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (br : ∀ x ∈ fiber X L y, branch X L y x) : (fiber X L y).Finite := by
  obtain ⟨c,hc,b⟩ := coercive sx L ker
  have eq : fiber X L y = closedBall 0 (‖y‖/c) ∩ insert 0 (cone X) ∩ L ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨hx,e⟩
      refine ⟨⟨?_,Or.inr hx⟩,e⟩
      rw [mem_closedBall,dist_zero_right,le_div_iff₀ hc,mul_comm,← e]
      exact b x hx
    · rintro ⟨⟨_,h⟩,e⟩
      refine ⟨h.resolve_left ?_,e⟩
      intro he
      subst x
      exact ny ((show L 0 = y from e).symm.trans (map_zero L))
  have compact : IsCompact (fiber X L y) := by
    rw [eq]
    exact ((isCompact_closedBall _ _).inter_right (closed_full sx)).inter_right
      (isClosed_singleton.preimage L.continuous)
  apply compact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  obtain ⟨g,_,gx,_,loc⟩ := br x hx
  obtain ⟨W,sub,oW,hW⟩ := _root_.mem_nhds_iff.mp loc
  refine ⟨W,oW,Set.ext fun t => ⟨?_,?_⟩⟩
  · rintro ⟨ht,hc',e⟩
    have h : g (L t) = t := sub ht hc'
    rw [e,gx] at h
    exact h.symm
  · rintro rfl
    exact ⟨hW,hx⟩

theorem generic_branch (sx : SmoothProj m a X) (L : V m →L[ℂ] V a)
    (dom : ∃ b, L '' cone X ∈ 𝓝 b) {U : Set (V m)} {A : R m}
    (nA : ∃ x ∈ cone X, eval x A ≠ 0) (hA : ∀ x ∈ cone X, eval x A ≠ 0 → x ∈ U) :
    ∃ q : R a, q ≠ 0 ∧ ∀ y, eval y q ≠ 0 →
      y ≠ 0 ∧ ∀ x ∈ fiber X L y, x ∈ U ∧ branch X L y x := by
  obtain ⟨r,nr,hr⟩ := avoid sx L A (ConeDomain.cone_density sx nA)
  obtain ⟨s,ns,hs⟩ := GoodProjection.generic_section sx L dom
  refine ⟨r*s*MvPolynomial.X 0,mul_ne_zero (mul_ne_zero nr ns) (X_ne_zero _),?_⟩
  intro y hy
  rw [map_mul,map_mul,eval_X,mul_ne_zero_iff,mul_ne_zero_iff] at hy
  refine ⟨fun e => hy.2 (congrFun e 0),?_⟩
  rintro x ⟨hx,rfl⟩
  exact ⟨hA x hx (hr x hx hy.1.1),hs x hx hy.1.2⟩

end GenericFiber
end

section
open Filter Topology Metric Set OMA.S_wp_hodge_conjecture GraphAtlas
namespace GoodProjection
open ConeDomain
variable {m a : ℕ} {X : Set (HSpace m)}
lemma chart_open (sx : SmoothProj m a X) {z : Space m} (hz : z ∈ cone X) :
    ∃ (p : Param a) (f : Param a → Space m) (J : Param a →L[ℂ] Space m) (s : Space m → Param a),
      f p = z ∧ HasStrictFDerivAt f J p ∧ Function.Injective J ∧
      (∀ᶠ t in 𝓝 p, f t ∈ cone X) ∧ (∀ᶠ t in 𝓝 p, ContinuousAt f t) ∧ Tendsto s (𝓝[cone X] z) (𝓝 p) ∧
      ∀ᶠ w in 𝓝[cone X] z, f (s w) = w := by
  obtain ⟨U,V,g,h,hg,op,xV,img,inv,left,imm⟩ := sx.2.2 _ hz.2
  obtain ⟨u,hu,eu⟩ := img.symm ▸ (show projPt z ∈ X ∩ V from ⟨hz.2,xV⟩)
  obtain ⟨k,nk,ek⟩ := proportional hz.1 (hg.2.2 u hu).1 eu.symm
  have nz := (hg.2.2 u hu).1
  have du := ConeProjection.strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (k,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    k • (D.comp (ContinuousLinearMap.snd ℂ ℂ _)) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne nk
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact projPt_smul (g t.2) ht
  have dpf := (GraphAtlas.projector_diff (show f p ≠ 0 by exact smul_ne_zero nk nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (GraphAtlas.projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change k • D y + b • g u = k • D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨j,nj⟩ : ∃ j, g u j ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  let H : Space m → HChartSpace a := h ∘ projPt
  let s : Space m → E := fun w => (w j / g (H w) j,H w)
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  have tp : Tendsto projPt (𝓝[cone X] z) (𝓝[X ∩ V] (projPt z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have c := (GraphAtlas.projector_diff hz.1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X))
    refine ⟨c,?_⟩
    filter_upwards [self_mem_nhdsWithin,c.eventually (op.eventually_mem xV)] with w hw hv
    exact ⟨hw.2,hv⟩
  have th : Tendsto H (𝓝[cone X] z) (𝓝 u) := by
    have b := (inv _ ⟨hz.2,xV⟩).tendsto.comp tp
    rw [← eu,left u hu] at b
    exact b
  have gj := (continuous_apply j).continuousAt.tendsto.comp
    ((du.hasFDerivAt.continuousAt.tendsto).comp th)
  refine ⟨p,f,J,s,ek.symm,df,inj,?_,?_,?_,?_⟩
  · filter_upwards [fst_ne,snd_mem] with t ht htm
    exact ⟨smul_ne_zero ht (hg.2.2 _ htm).1,(projPt_smul _ ht).symm ▸ (hg.2.2 _ htm).2⟩
  · filter_upwards [snd_mem] with t ht
    exact continuousAt_fst.smul
      ((hg.2.1.differentiableAt (hg.1.mem_nhds ht)).continuousAt.comp continuousAt_snd)
  · have lim := ((continuous_apply j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X) (a := z))).div gj nj
    have ez : z j / g u j = k := by rw [ek,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nj]
    rw [ez] at lim
    exact lim.prodMk_nhds th
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.mp tp).2, gj.eventually_ne nj]
    with w hw hm hn
  obtain ⟨t,ht,et⟩ := img.symm ▸ (show projPt w ∈ X ∩ V from hm)
  have et' : H w = t := by unfold H; rw [Function.comp_apply,← et,left t ht]
  obtain ⟨b,_,eb⟩ := proportional hw.1 (hg.2.2 t ht).1 et.symm
  change g (H w) j ≠ 0 at hn
  change (w j / g (H w) j) • g (H w) = w
  rw [et'] at hn ⊢
  rw [eb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]

/-- Transversality implies a continuous local section that is also
a left inverse on an entire relative neighborhood. -/
theorem open_section (sx : SmoothProj m a X) (M : Space m →L[ℂ] Space a)
    {x : Space m} (hx : x ∈ cone X) (regular : Regular (cone X) M x) :
    ∃ g : Space a → Space m, (∀ᶠ y in 𝓝 (M x), ContinuousAt g y) ∧ g (M x) = x ∧
      (∀ᶠ v in 𝓝 (M x), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 x, t ∈ cone X → g (M t) = t) := by
  obtain ⟨p,f,J,s,rfl,df,inj,near,cf,ts,fs⟩ := chart_open sx hx
  let D := M.comp J
  have ider : Function.Injective D := by
    suffices ∀ v, D v = 0 → v = 0 from
      fun u v h => sub_eq_zero.mp (this _ (by rw [map_sub,sub_eq_zero.mpr h]))
    intro v hv
    let A : ℂ → Param a := fun t => p + t • v
    have da : HasDerivAt A v 0 := by
      have h := ((ContinuousLinearMap.id ℂ ℂ).smulRight v).hasFDerivAt.hasDerivAt (x := 0)
      simpa only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
        using h.const_add p
    have e : A 0 = p := by simp [A]
    have d := df.hasFDerivAt.comp_hasDerivAt_of_eq 0 da e.symm
    have mem : ∀ᶠ t in 𝓝 0, (f ∘ A) t ∈ cone X :=
      da.continuousAt.eventually (show ∀ᶠ t in 𝓝 (A 0), f t ∈ cone X by rwa [e])
    have r := regular _ _ (congrArg f e) d mem hv
    exact inj (r.trans (map_zero J).symm)
  have dim : Module.finrank ℂ (Param a) = Module.finrank ℂ (Space a) := by
    simp [Param,Space,HChartSpace,Module.finrank_prod,add_comm]
  have sur : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) dim).mp ider
  let E := (LinearEquiv.ofBijective D.toLinearMap ⟨ider,sur⟩).toContinuousLinearEquiv
  have d : HasStrictFDerivAt (M ∘ f) E.toContinuousLinearMap p :=
    M.hasStrictFDerivAt.comp p df
  let r := d.localInverse _ E p
  have e : r (M (f p)) = p := d.localInverse_apply_image
  have tr : Tendsto r (𝓝 (M (f p))) (𝓝 p) := d.localInverse_tendsto
  refine ⟨f ∘ r,?_,congrArg f e,?_,?_⟩
  · let H := d.toOpenPartialHomeomorph (M ∘ f)
    have mem : H.target ∈ 𝓝 (M (f p)) := H.open_target.mem_nhds d.image_mem_toOpenPartialHomeomorph_target
    filter_upwards [mem,tr.eventually cf] with y hy h
    exact h.comp (H.continuousAt_symm hy)
  · exact (tr.eventually near).and d.eventually_right_inverse
  apply eventually_nhdsWithin_iff.mp
  filter_upwards [ts.eventually d.eventually_left_inverse,fs] with t ht eq
  change r (M (f (s t))) = s t at ht
  rw [eq] at ht
  exact (congrArg f ht).trans eq

theorem nearby_sections (sx : SmoothProj m a X) (M : Space m →L[ℂ] Space a)
    {x : Space m} (hx : x ∈ cone X) (regular : Regular (cone X) M x) :
    ∀ᶠ w in 𝓝 x, w ∈ cone X →
    ∃ g : Space a → Space m, ContinuousAt g (M w) ∧ g (M w) = w ∧
      (∀ᶠ v in 𝓝 (M w), g v ∈ cone X ∧ M (g v) = v) ∧
      (∀ᶠ t in 𝓝 w, t ∈ cone X → g (M t) = t) := by
  obtain ⟨g,cg,_,right,left⟩ := open_section sx M hx regular
  filter_upwards [M.continuous.continuousAt.eventually cg,M.continuous.continuousAt.eventually right.eventually_nhds,
    left,left.eventually_nhds] with w cw rw' lw llw hw
  exact ⟨g,cw,lw hw,rw',llw⟩

end GoodProjection
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture
namespace GenericFiber
open GoodProjection
variable {m a : ℕ} {X : Set (HSpace m)}

theorem near_special (sx : SmoothProj m a X) (L : V m →L[ℂ] V a)
    (ker : ∀ x ∈ cone X, L x ≠ 0) {y : V a} (ny : y ≠ 0)
    (reg : ∀ x ∈ fiber X L y, Regular (cone X) L x)
    {U : Set (V m)} (uop : ∀ x ∈ U, U ∈ 𝓝[cone X] x)
    (all : fiber X L y ⊆ U) :
    ∀ᶠ v in 𝓝 y, v ≠ 0 ∧ (fiber X L v).Finite ∧
      ∀ x ∈ fiber X L v, x ∈ U ∧ branch X L v x := by
  let W := {x | x ∈ cone X → x ∈ U ∧ branch X L (L x) x}
  have hit : ∀ x ∈ cone X, L x = y → x ∈ interior W := by
    intro x hx e
    have r := nearby_sections sx L hx (reg x ⟨hx,e⟩)
    have t : ∀ᶠ w in 𝓝[cone X] x, w ∈ U := uop x (all ⟨hx,e⟩)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [r,eventually_nhdsWithin_iff.mp t] with w hw wu hc
    exact ⟨wu hc,hw hc⟩
  filter_upwards [no_escape sx L ker ny _ isOpen_interior hit,
    continuousAt_id.eventually_ne ny] with v hv nv
  have h : ∀ x ∈ fiber X L v, x ∈ U ∧ branch X L v x := by
    rintro x ⟨hx,rfl⟩
    exact (interior_subset (hv x hx rfl) : x ∈ W) hx
  exact ⟨nv,finite_of_branch sx L ker nv (fun x hx => (h _ hx).2),h⟩

end GenericFiber
end

section
namespace GenericFiber
open Set MvPolynomial

private noncomputable def joinRay {d : ℕ} (b v : Fin d → ℂ) :
    MvPolynomial (Fin d) ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (v i))

private lemma eval_joinRay {d : ℕ} (b v : Fin d → ℂ) (p : MvPolynomial (Fin d) ℂ) (t : ℂ) :
    Polynomial.eval t (joinRay b v p) = eval (b + t • v) p := by
  have e : (Polynomial.evalRingHom t).comp (joinRay b v) = eval (b + t • v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [joinRay]
    intro i
    simp [joinRay]
    exact mul_comm _ _
  exact DFunLike.congr_fun e p

/-- Any set containing a principal open of complex affine space is connected
provided the defining polynomial is nonzero. Each complex line through two
points of the principal open loses only finitely many parameters. -/
theorem connected_big {a : ℕ} {U : Set (Fin (a+1) → ℂ)}
    (q : MvPolynomial (Fin (a+1)) ℂ) (nq : q ≠ 0)
    (sub : ∀ y, MvPolynomial.eval y q ≠ 0 → y ∈ U) : IsPreconnected U := by
  let D := {y : Fin (a+1) → ℂ | eval y q ≠ 0}
  have dens : Dense D := by
    intro x
    rw [mem_closure_iff]
    intro s hs hxs
    obtain ⟨z,hz,hq⟩ := FiniteDescent.dominant_nonzero ⟨x,hs.mem_nhds hxs⟩ nq
    exact ⟨z,hz,hq⟩
  suffices IsPreconnected D from this.subset_closure (fun y hy => sub y hy) (fun y _ => dens y)
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let P := joinRay x (y-x) q
  let f := fun t : ℂ => x + t • (y-x)
  have f0 : f 0 = x := by simp [f]
  have f1 : f 1 = y := by simp [f]
  have he (t : ℂ) : P.eval t = eval (f t) q := eval_joinRay _ _ _ _
  have ne : P ≠ 0 := by
    intro e
    apply hx
    have h := he 0
    rwa [f0,e,Polynomial.eval_zero,eq_comm] at h
  let T := {t : ℂ | P.IsRoot t}ᶜ
  have conn : IsPathConnected T :=
    (Polynomial.finite_setOfPred_isRoot ne).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
  have equiv (t) : t ∈ T ↔ f t ∈ D := by
    change P.eval t ≠ 0 ↔ eval (f t) q ≠ 0
    rw [he]
  refine ⟨f '' T, image_subset_iff.mpr (fun t ht => (equiv t).mp ht),
    ⟨0,(equiv 0).mpr (f0.symm ▸ hx),f0⟩,⟨1,(equiv 1).mpr (f1.symm ▸ hy),f1⟩,?_⟩
  exact conn.isConnected.isPreconnected.image f (show Continuous f by unfold f; fun_prop).continuousOn

end GenericFiber
end

section
open Filter Topology Set Metric OMA.S_wp_hodge_conjecture MvPolynomial
namespace GenericFiber

def Adapted : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), SmoothProj m a X →
  ∀ U ⊆ cone X, (∀ x ∈ U, U ∈ 𝓝[cone X] x) →
  (∃ p : R m, (∃ t ∈ cone X, eval t p ≠ 0) ∧
    ∀ x ∈ cone X, eval x p ≠ 0 → x ∈ U) →
  ∀ z ∈ U, ∃ L : V m →L[ℂ] V a, (∀ x ∈ cone X, L x ≠ 0) ∧
    ∀ x ∈ cone X, L x = L z → x ∈ U ∧ GoodProjection.Regular (cone X) L x

def Goal : Prop :=
  ∀ (m a : ℕ) (X : Set (HSpace m)), SmoothProj m a X →
  let T := {z : Fin (m+1) → ℂ | z ≠ 0 ∧ projPt z ∈ X}
  ∀ U ⊆ T, (∀ x ∈ U, U ∈ 𝓝[T] x) →
  (∃ p : MvPolynomial (Fin (m+1)) ℂ, (∃ t ∈ T, MvPolynomial.eval t p ≠ 0) ∧
    ∀ x ∈ T, MvPolynomial.eval x p ≠ 0 → x ∈ U) →
  ∀ z ∈ U, ∃ (M : (Fin (m+1) → ℂ) →L[ℂ] (Fin (a+1) → ℂ))
      (θ : (Fin (m+1) → ℂ) →L[ℂ] ℂ) (V : Set (Fin (a+1) → ℂ)) (r : ℕ)
      (g : (Fin (a+1) → ℂ) → Fin r → Fin (m+1) → ℂ),
    IsOpen V ∧ M z ∈ V ∧
    (∃ q : MvPolynomial (Fin (a+1)) ℂ, q ≠ 0 ∧
      ∀ y, MvPolynomial.eval y q ≠ 0 → y ∈ V) ∧
    (∀ y ∈ V, (∀ i, g y i ∈ U ∧ M (g y i) = y) ∧
      (∀ t ∈ T, M t = y → ∃ i, g y i = t)) ∧
    T ⊆ closure {t | t ∈ T ∧ M t ∈ V} ∧
    Function.Injective (fun i => θ (g (M z) i)) ∧
    (∀ y ∈ V, ∃ σ : (Fin (a+1) → ℂ) → Equiv.Perm (Fin r),
      ∀ i, ContinuousAt (fun x => g x (σ x i)) y) ∧
    (∀ A B : MvPolynomial (Fin (m+1)) ℂ,
      (∀ x ∈ T, MvPolynomial.eval x A * MvPolynomial.eval x B = 0) →
      (∀ x ∈ T, MvPolynomial.eval x A = 0) ∨ (∀ x ∈ T, MvPolynomial.eval x B = 0)) ∧
    (∀ A : MvPolynomial (Fin (m+1)) ℂ,
      ∃ P : MvPolynomial (Fin (a+2)) ℂ, P ≠ 0 ∧ ∀ x ∈ T,
        MvPolynomial.eval (Fin.cons (MvPolynomial.eval x A) (M x)) P = 0)

theorem complete (adapt : Adapted) : Goal := by
  intro m a X sx T U sub op big z hz
  obtain ⟨L,ker,regular⟩ := adapt m a X sx U sub op big z hz
  have hx : z ∈ cone X := sub hz
  obtain ⟨g,_,_,rg,_⟩ := GoodProjection.local_section sx L hx (regular z hx rfl).2
  have dom : ∃ b, L '' cone X ∈ 𝓝 b := by
    refine ⟨L z,?_⟩
    filter_upwards [rg] with v hv
    exact ⟨g v,hv⟩
  obtain ⟨A,nA,hA⟩ := big
  obtain ⟨q,nq,good⟩ := generic_branch sx L dom nA hA
  let B := {y | y ≠ 0 ∧ ∀ x ∈ fiber X L y, x ∈ U ∧ branch X L y x}
  let S := interior B
  have center : L z ∈ S := by
    apply mem_interior_iff_mem_nhds.mpr
    have h := near_special sx L ker (ker z hx) (fun x h => (regular _ h.1 h.2).2)
      op (fun x h => (regular _ h.1 h.2).1)
    exact h.mono fun v hv => ⟨hv.1,hv.2.2⟩
  have large : ∀ y, eval y q ≠ 0 → y ∈ S := fun y n =>
    mem_interior_iff_mem_nhds.mpr ((q.continuous_eval.continuousAt.eventually_ne n).mono good)
  have spec : ∀ y ∈ S, y ∈ B := fun _ h => interior_subset h
  have br : ∀ y ∈ S, ∀ x ∈ fiber X L y, branch X L y x :=
    fun y h x t => ((spec y h).2 x t).2
  have fin : ∀ y ∈ S, (fiber X L y).Finite := fun y h =>
    finite_of_branch sx L ker (spec y h).1 (br y h)
  obtain ⟨r,f,hf,cf⟩ := globalize sx L ker isOpen_interior (connected_big q nq large)
    center (fun y h => (spec y h).1) fin br
  obtain ⟨θ,sep⟩ := GoodProjection.separates_set (fin _ center)
  have mem : ∀ y ∈ S, ∀ i, f y i ∈ fiber X L y := by
    intro y hy i
    rw [← (hf y hy).2]
    exact mem_range_self i
  refine ⟨L,θ,S,r,f,isOpen_interior,center,⟨q,nq,large⟩,?_,
    GoodProjection.pull_dense sx L dom ⟨q,nq,large⟩,?_,cf,
    ConeDomain.cone_domain sx,ConeFacts.projection_algebraic sx L⟩
  · intro y hy
    refine ⟨fun i => ⟨((spec y hy).2 _ (mem y hy i)).1,(mem y hy i).2⟩,?_⟩
    intro t ht e
    change t ∈ range (f y)
    rw [(hf y hy).2]
    exact ⟨ht,e⟩
  · intro i j e
    exact (hf _ center).1 (sep (mem _ center i) (mem _ center j) e)
end GenericFiber
end

section
open MeasureTheory Set Filter Topology
namespace Transverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]

/-- Real equal-dimensional Sard applied to a complex parameterization. -/
theorem singular_null (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (F : E → E) (S : Set E) (diff : ∀ x ∈ S, DifferentiableAt ℂ F x)
    (sing : ∀ x ∈ S, ¬ Function.Surjective (fderiv ℂ F x)) :
    μ (F '' S) = 0 := by
  let J := fun x => (fderiv ℂ F x).restrictScalars ℝ
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
    (f' := J) (fun x hx => ((diff x hx).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
  intro x hx
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot (f := (J x).toLinearMap)).mpr
  intro e
  apply sing x hx
  exact (LinearMap.injective_iff_surjective (f := (J x).toLinearMap)).mp
    (LinearMap.ker_eq_bot.mp e)

abbrev V (n : ℕ) := Fin (n+1) → ℂ
abbrev Mat (m a : ℕ) := V m →L[ℂ] V a
variable {m a : ℕ}

/-- Any holomorphic parametrization of an incidence relation M(t−z)=0
gives a null set of matrices at which the incidence is nontransverse. -/
theorem incident_null (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    (F : Mat m a → Mat m a) (u : Mat m a → V m)
    (S : Set (Mat m a))
    (dF : ∀ x ∈ S, DifferentiableAt ℂ F x)
    (du : ∀ x ∈ S, DifferentiableAt ℂ u x)
    (nz : ∀ x ∈ S, u x ≠ 0)
    (eq : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, F y (u y) = 0)
    (bad : ∀ x ∈ S, ¬ Function.Surjective ((F x).comp (fderiv ℂ u x))) :
    μ (F '' S) = 0 := by
  apply singular_null μ F S dF
  intro x hx sur
  have d := (dF x hx).hasFDerivAt.clm_apply (du x hx).hasFDerivAt
  have e := d.unique ((hasFDerivAt_const (𝕜 := ℂ) (0 : V a) x).congr_of_eventuallyEq (eq x hx))
  obtain ⟨j,nj⟩ : ∃ j, u x j ≠ 0 := by
    by_contra! h
    exact nz x hx (funext h)
  apply bad x hx
  intro v
  let B : Mat m a := (ContinuousLinearMap.proj j).smulRight ((u x j)⁻¹ • (-v))
  obtain ⟨h,hh⟩ := sur B
  refine ⟨h,?_⟩
  have z := DFunLike.congr_fun e h
  change F x (fderiv ℂ u x h) + fderiv ℂ F x h (u x) = 0 at z
  rw [hh,show B (u x) = -v from smul_inv_smul₀ nj _,← sub_eq_add_neg,sub_eq_zero] at z
  exact z
end Transverse
end

section
open Filter MeasureTheory Set Topology MvPolynomial
namespace Transverse

private lemma many_good {d : ℕ} (b v : Fin d → ℂ) (q : MvPolynomial (Fin d) ℂ)
    (good : eval b q ≠ 0) :
    ∀ᵐ t : ℂ, eval (b + t • v) q ≠ 0 := by
  let R := eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) + Polynomial.X * Polynomial.C (v i))
  have he (t : ℂ) : Polynomial.eval t (R q) = eval (b + t • v) q := by
    have e : (Polynomial.evalRingHom t).comp R = eval (b + t • v) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [R]
      intro i
      simp [R]
      exact mul_comm _ _
    exact DFunLike.congr_fun e q
  have nq : R q ≠ 0 := by
    intro h
    exact good (by simpa [h] using (he 0).symm)
  rw [ae_iff]
  exact measure_mono_null (fun t h => (he t).trans (not_not.mp h))
    ((Polynomial.finite_setOfPred_isRoot nq).measure_zero volume)

/-- Apply Fubini to rays through one point off the divisor. Almost every
homothety pulls the divisor back to a null set, hence so does the identity. -/
theorem column_null {m a : ℕ} (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    (j : Fin (m+1)) (q : MvPolynomial (Fin (a+1)) ℂ) (nq : q ≠ 0) :
    μ {M : Mat m a | MvPolynomial.eval (M (Pi.single j 1)) q = 0} = 0 := by
  let e : V m := Pi.single j 1
  obtain ⟨b, hb⟩ : ∃ b, eval b q ≠ 0 := by
    by_contra! h
    exact nq (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)
  let B : Mat m a := (ContinuousLinearMap.proj j).smulRight b
  have eb : B e = b := by simp only [B,e,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply,Pi.single_eq_same,one_smul]
  let P := fun (M : Mat m a) (t : ℂ) => eval (b + t • M e) q ≠ 0
  have cp : Continuous (fun x : Mat m a × ℂ => b + x.2 • x.1 e) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.clm_apply continuous_const))
  have ms : MeasurableSet {x : Mat m a × ℂ | P x.1 x.2} :=
    (isOpen_ne.preimage (q.continuous_eval.comp cp)).measurableSet
  have tgood : ∀ᵐ t : ℂ, ∀ᵐ M ∂μ, P M t :=
    (Measure.ae_ae_comm (p := P) ms).mp (Eventually.of_forall fun M => many_good b (M e) q hb)
  have tn : ∀ᵐ t : ℂ, t ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton 0
  obtain ⟨t, ht, nt⟩ := (tgood.and tn).exists
  let F := fun M : Mat m a => B + t • M
  have df : Differentiable ℝ F :=
    (differentiable_const B).add (differentiable_id.const_smul t)
  apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    df.differentiableOn (ae_iff.mp ht))
  intro M hM
  let A := t⁻¹ • (M - B)
  have h : F A = M := by simp only [F,A,smul_inv_smul₀ nt,add_sub_cancel]
  refine ⟨A,?_,h⟩
  intro n
  apply n
  change eval (M e) q = 0 at hM
  rwa [← h,show F A e = b + t • A e by change B e + t • A e = _; rw [eb]] at hM

end Transverse

open OMA.S_wp_hodge_conjecture
namespace Transverse
variable {m a : ℕ}

lemma radial_aux {x : V m} {M : Mat m a} {X : Set (HSpace m)}
    (hx : x ∈ ConeDomain.cone X) (reg : GoodProjection.Regular (ConeDomain.cone X) M x) :
    M x ≠ 0 := by
  intro zero
  apply hx.1
  apply reg (fun t => (1 + t) • x) x (by simp) _ _ zero
  · simpa using ((hasDerivAt_id' (𝕜 := ℂ) 0).const_add 1).smul_const x
  · have nz : ∀ᶠ t : ℂ in 𝓝 0, 1 + t ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne (by simp)
    filter_upwards [nz] with t ht
    exact ⟨smul_ne_zero ht hx.1,(GraphAtlas.projPt_smul x ht).symm ▸ hx.2⟩

theorem patch {A : Set (V m)} (μ : Measure (Mat m a))
    (Bad : V m → Set (Mat m a))
    (h : ∀ x ∈ A, ∃ s ∈ 𝓝[A] x, μ (⋃ y ∈ s, Bad y) = 0) :
    μ (⋃ y ∈ A, Bad y) = 0 := by
  choose! s loc nul using h
  obtain ⟨t, sub, cnt, cov⟩ := TopologicalSpace.countable_cover_nhdsWithin loc
  have aux : μ (⋃ x ∈ t, ⋃ y ∈ s x, Bad y) = 0 :=
    (measure_biUnion_null_iff cnt).mpr fun x hx => nul x (sub hx)
  apply measure_mono_null _ aux
  intro M hM
  obtain ⟨y,hy,hmy⟩ := mem_iUnion₂.mp hM
  obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp (cov hy)
  exact mem_iUnion₂.mpr ⟨x,hx,mem_iUnion₂.mpr ⟨y,hyx,hmy⟩⟩
end Transverse
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

lemma strict_diff {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : E → F} {x : E} {J : E →L[ℂ] F}
    (hf : HasStrictFDerivAt f J x) (diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    Tendsto (fderiv ℂ f) (𝓝 x) (𝓝 J) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have d := hf.sub J.hasStrictFDerivAt
  rw [sub_self] at d
  let b : NNReal := ⟨ε/2,(half_pos he).le⟩
  have hb : ‖(0 : E →L[ℂ] F)‖₊ < b := by rw [nnnorm_zero]; exact half_pos he
  obtain ⟨S,hS,L⟩ := d.exists_lipschitzOnWith_of_nnnorm_lt b hb
  have loc : ∀ᶠ y in 𝓝 x, S ∈ 𝓝 y := (show ∀ᶠ y in 𝓝 x, y ∈ S from hS).eventually_nhds
  filter_upwards [diff,loc] with y dy sy
  have bound := (dy.hasFDerivAt.sub J.hasFDerivAt).le_of_lipschitzOn sy L
  rw [dist_eq_norm_sub]
  exact bound.trans_lt (half_lt_self he)

lemma choose_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    (J : E →L[ℂ] F) (inj : Function.Injective J) :
    ∃ L : F →L[ℂ] E, ∀ y, L (J y) = y := by
  obtain ⟨g,h⟩ := J.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨g.toContinuousLinearMap,fun y => LinearMap.congr_fun h y⟩

lemma inv_near {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {f : E → F} {x : E} {J : E ≃L[ℂ] F}
    (hf : HasStrictFDerivAt f J.toContinuousLinearMap x)
    (diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    ∀ᶠ v in 𝓝 (f x), DifferentiableAt ℂ (hf.localInverse _ J x) v := by
  have hit : ∀ᶠ y in 𝓝 x, Function.Injective (fderiv ℂ f y) :=
    (strict_diff hf diff).eventually (ContinuousLinearMap.isOpen_injective.mem_nhds
      (show Function.Injective J.toContinuousLinearMap from J.injective))
  let g := hf.localInverse _ J x
  have l : ∀ᶠ y in 𝓝 x, g (f y) = y := hf.eventually_left_inverse
  rw [← hf.map_nhds_eq_of_equiv,Filter.eventually_map]
  filter_upwards [hit,diff.eventually_nhds,l.eventually_nhds] with y inj dy ly
  have sur : Function.Surjective (fderiv ℂ f y) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℂ f y).toLinearMap)
      J.toLinearEquiv.finrank_eq).mp inj
  let K := (LinearEquiv.ofBijective (fderiv ℂ f y).toLinearMap ⟨inj,sur⟩).toContinuousLinearEquiv
  have df : HasStrictFDerivAt f K.toContinuousLinearMap y :=
    ConeProjection.strict (U := {t | DifferentiableAt ℂ f t}) (fun _ h => h.differentiableWithinAt) dy
  exact (df.to_local_left_inverse ly).hasFDerivAt.differentiableAt

end Transverse
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain GraphAtlas
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

lemma hol_lift (sx : SmoothProj m a X) {z : Space m} (hz : z ∈ cone X) :
    ∃ (p : GoodProjection.Param a) (f : GoodProjection.Param a → Space m) (J : GoodProjection.Param a →L[ℂ] Space m) (s : Space m → GoodProjection.Param a),
      f p = z ∧ HasStrictFDerivAt f J p ∧ Function.Injective J ∧
      (∀ᶠ t in 𝓝 p, f t ∈ cone X) ∧ (∀ᶠ t in 𝓝 p, DifferentiableAt ℂ f t) ∧ Tendsto s (𝓝[cone X] z) (𝓝 p) ∧
      ∀ᶠ w in 𝓝[cone X] z, f (s w) = w := by
  obtain ⟨U,V,g,h,hg,op,xV,img,inv,left,imm⟩ := sx.2.2 _ hz.2
  obtain ⟨u,hu,eu⟩ := img.symm ▸ (show projPt z ∈ X ∩ V from ⟨hz.2,xV⟩)
  obtain ⟨k,nk,ek⟩ := proportional hz.1 (hg.2.2 u hu).1 eu.symm
  have nz := (hg.2.2 u hu).1
  have du := ConeProjection.strict hg.2.1 (hg.1.mem_nhds hu)
  let D := fderiv ℂ g u
  let E := ℂ × HChartSpace a
  let p : E := (k,u)
  let f : E → Fin (m+1) → ℂ := fun t => t.1 • g t.2
  let J : E →L[ℂ] (Fin (m+1) → ℂ) :=
    k • (D.comp (ContinuousLinearMap.snd ℂ ℂ _)) + (ContinuousLinearMap.fst ℂ ℂ _).smulRight (g u)
  have df : HasStrictFDerivAt f J p := by
    have h := (ContinuousLinearMap.fst ℂ ℂ (HChartSpace a)).hasStrictFDerivAt.smul
      (du.comp p (ContinuousLinearMap.snd ℂ ℂ (HChartSpace a)).hasStrictFDerivAt)
    exact h
  have fst_ne : ∀ᶠ t in 𝓝 p, t.1 ≠ 0 := continuousAt_fst.eventually_ne nk
  have eq : projPt ∘ f =ᶠ[𝓝 p] (projPt ∘ g) ∘ Prod.snd := by
    filter_upwards [fst_ne] with t ht
    exact projPt_smul (g t.2) ht
  have dpf := (GraphAtlas.projector_diff (show f p ≠ 0 by exact smul_ne_zero nk nz)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)
  have dpg := (GraphAtlas.projector_diff nz).hasFDerivAt.comp u
    (du.hasFDerivAt.restrictScalars ℝ)
  have e := (dpf.congr_of_eventuallyEq eq.symm).fderiv.symm.trans
    (dpg.comp p (hasFDerivAt_snd (𝕜 := ℝ))).fderiv
  have inj : Function.Injective J := by
    rintro ⟨b,y⟩ ⟨c,z⟩ he
    have same : y = z := by
      apply imm u hu
      rw [show fderiv ℝ (fun t => projPt (g t)) u = _ from dpg.fderiv]
      have h := congrArg (fderiv ℝ projPt (f p)) he
      change (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (b,y) =
        (fderiv ℝ projPt (f p) ∘L J.restrictScalars ℝ) (c,z) at h
      rw [e] at h
      exact h
    subst z
    change k • D y + b • g u = k • D y + c • g u at he
    exact Prod.ext (smul_left_injective ℂ nz (add_left_cancel he)) rfl
  obtain ⟨j,nj⟩ : ∃ j, g u j ≠ 0 := by
    by_contra! no
    exact nz (funext no)
  let H : Space m → HChartSpace a := h ∘ projPt
  let s : Space m → E := fun w => (w j / g (H w) j,H w)
  have snd_mem : ∀ᶠ t in 𝓝 p, t.2 ∈ U :=
    continuousAt_snd.preimage_mem_nhds (hg.1.mem_nhds hu)
  have tp : Tendsto projPt (𝓝[cone X] z) (𝓝[X ∩ V] (projPt z)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have c := (GraphAtlas.projector_diff hz.1).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X))
    refine ⟨c,?_⟩
    filter_upwards [self_mem_nhdsWithin,c.eventually (op.eventually_mem xV)] with w hw hv
    exact ⟨hw.2,hv⟩
  have th : Tendsto H (𝓝[cone X] z) (𝓝 u) := by
    have b := (inv _ ⟨hz.2,xV⟩).tendsto.comp tp
    rw [← eu,left u hu] at b
    exact b
  have gj := (continuous_apply j).continuousAt.tendsto.comp
    ((du.hasFDerivAt.continuousAt.tendsto).comp th)
  refine ⟨p,f,J,s,ek.symm,df,inj,?_,?_,?_,?_⟩
  · filter_upwards [fst_ne,snd_mem] with t ht htm
    exact ⟨smul_ne_zero ht (hg.2.2 _ htm).1,(projPt_smul _ ht).symm ▸ (hg.2.2 _ htm).2⟩
  · filter_upwards [snd_mem] with t ht
    exact differentiableAt_fst.smul
      ((hg.2.1.differentiableAt (hg.1.mem_nhds ht)).comp t differentiableAt_snd)
  · have lim := ((continuous_apply j).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := cone X) (a := z))).div gj nj
    have ez : z j / g u j = k := by rw [ek,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ nj]
    rw [ez] at lim
    exact lim.prodMk_nhds th
  filter_upwards [self_mem_nhdsWithin, (tendsto_nhdsWithin_iff.mp tp).2, gj.eventually_ne nj]
    with w hw hm hn
  obtain ⟨t,ht,et⟩ := img.symm ▸ (show projPt w ∈ X ∩ V from hm)
  have et' : H w = t := by unfold H; rw [Function.comp_apply,← et,left t ht]
  obtain ⟨b,_,eb⟩ := proportional hw.1 (hg.2.2 t ht).1 et.symm
  change g (H w) j ≠ 0 at hn
  change (w j / g (H w) j) • g (H w) = w
  rw [et'] at hn ⊢
  rw [eb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]

/-- Use an ambient projection as the coordinates on the smooth cone. -/
lemma projected (sx : SmoothProj m a X) {x : V m} (hx : x ∈ cone X) :
    ∃ (L : Mat m a) (f : V a → V m),
      (∀ᶠ y in 𝓝 (L x), DifferentiableAt ℂ f y ∧ L (f y) = y) ∧
      ∀ᶠ t in 𝓝[cone X] x, f (L t) = t := by
  obtain ⟨u,g,J,s,rfl,dg,inj,_,near,ts,gs⟩ := hol_lift sx hx
  obtain ⟨P,l⟩ := choose_linear J inj
  have dim : Module.finrank ℂ (GoodProjection.Param a) = Module.finrank ℂ (V a) := by
    simp [GoodProjection.Param,V,HChartSpace,Module.finrank_prod,add_comm]
  obtain ⟨E⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq dim
  let L := E.toContinuousLinearMap.comp P
  have iden : L.comp J = E.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext; intro z
    exact congrArg E (l z)
  have df := L.hasStrictFDerivAt.comp u dg
  rw [iden] at df
  let r := df.localInverse _ E u
  have dn : ∀ᶠ y in 𝓝 u, DifferentiableAt ℂ (L ∘ g) y :=
    near.mono fun y hy => L.differentiableAt.comp y hy
  refine ⟨L,g ∘ r,?_,?_⟩
  · filter_upwards [inv_near df dn,df.localInverse_tendsto.eventually near,df.eventually_right_inverse]
      with y dy dg' hy
    exact ⟨dg'.comp y dy,hy⟩
  filter_upwards [gs, ts.eventually df.eventually_left_inverse] with t ht e
  change r (L (g (s t))) = s t at e
  rw [ht] at e
  exact (congrArg g e).trans ht

end Transverse
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

lemma regular_of_injective {L M : Mat m a} {f : V a → V m} {x : V m}
    (diff : DifferentiableAt ℂ f (L x)) (inv : ∀ᶠ t in 𝓝[cone X] x, f (L t) = t)
    (inj : Function.Injective (M.comp (fderiv ℂ f (L x)))) : Regular (cone X) M x := by
  intro u v e d mem kill
  subst x
  have tend := tendsto_nhdsWithin_iff.mpr ⟨d.continuousAt.tendsto,mem⟩
  have eq : f ∘ L ∘ u =ᶠ[𝓝 0] u := tend.eventually inv
  have t : fderiv ℂ f (L (u 0)) (L v) = v :=
    ((diff.hasFDerivAt.comp_hasDerivAt 0 (L.hasFDerivAt.comp_hasDerivAt 0 d)).congr_of_eventuallyEq
      eq.symm).unique d
  have z : L v = 0 := by
    apply inj
    rw [map_zero,ContinuousLinearMap.comp_apply,t,kill]
  rw [z,map_zero] at t
  exact t.symm

lemma exists_regular (sx : SmoothProj m a X) {x : V m} (hx : x ∈ cone X) :
    ∃ L : Mat m a, ∀ᶠ M in 𝓝 L, Regular (cone X) M x := by
  obtain ⟨L,f,near,inv⟩ := projected sx hx
  obtain ⟨diff,_⟩ := near.self_of_nhds
  let D := fderiv ℂ f (L x)
  have e : L.comp D = ContinuousLinearMap.id ℂ (V a) := by
    have eq : (L ∘ f) =ᶠ[𝓝 (L x)] id := near.mono fun _ h => h.2
    exact ((L.hasFDerivAt.comp (L x) diff.hasFDerivAt).congr_of_eventuallyEq eq.symm).unique
      (hasFDerivAt_id _)
  have stay : ∀ᶠ M in 𝓝 L, Function.Injective (M.comp D) := by
    have c : Continuous (fun M : Mat m a => M.comp D) :=
      ((ContinuousLinearMap.compL ℂ (V a) (V m) (V a)).continuous).clm_apply continuous_const
    have o : IsOpen {M : Mat m a | Function.Injective (M.comp D)} :=
      ContinuousLinearMap.isOpen_injective.preimage c
    exact o.mem_nhds (show Function.Injective (L.comp D) by rw [e]; exact Function.injective_id)
  exact ⟨L,stay.mono fun M h => regular_of_injective diff inv h⟩

end Transverse
end

section
open MeasureTheory Set Filter Topology
namespace Transverse
variable {m a : ℕ}
noncomputable section

def col (j : Fin (m+1)) : Mat m a →L[ℂ] V a :=
  ContinuousLinearMap.apply ℂ (V a) (Pi.single j 1)

def ray (j : Fin (m+1)) : V a →L[ℂ] Mat m a :=
  ContinuousLinearMap.smulRightL ℂ (V m) (V a) (ContinuousLinearMap.proj j)

lemma ray_apply (j : Fin (m+1)) (v : V a) (x : V m) : ray j v x = x j • v := rfl

lemma col_ray (j : Fin (m+1)) (v : V a) : col j (ray j v) = v := by
  change ray j v (Pi.single j 1) = v
  rw [ray_apply,Pi.single_eq_same,one_smul]

def sweep (j : Fin (m+1)) (u : Mat m a → V m) (S : Mat m a) : Mat m a :=
  S - ray j ((u S j)⁻¹ • S (u S))

lemma sweep_eq (j : Fin (m+1)) (u : Mat m a → V m) (S : Mat m a) (ne : u S j ≠ 0) :
    sweep j u S (u S) = 0 := by
  unfold sweep
  change S (u S) - ray j ((u S j)⁻¹ • S (u S)) (u S) = 0
  rw [ray_apply,smul_inv_smul₀ ne,sub_self]

lemma sweep_diff (j : Fin (m+1)) (u : Mat m a → V m) (S : Mat m a) (ne : u S j ≠ 0)
    (du : DifferentiableAt ℂ u S) : DifferentiableAt ℂ (sweep j u) S := by
  have c : DifferentiableAt ℂ (fun T => u T j) S :=
    ((ContinuousLinearMap.proj j : V m →L[ℂ] ℂ).differentiableAt.comp S du)
  exact differentiableAt_id.sub ((ray (a:=a) j).differentiableAt.comp S
    ((c.inv ne).smul (differentiableAt_id.clm_apply du)))

lemma sweep_hit (j : Fin (m+1)) (φ : V a → V m) (M : Mat m a) (w : V a)
    (ne : φ w j ≠ 0) (kill : M (φ w) = 0) :
    ∃ S : Mat m a, col j S = w ∧ sweep j (φ ∘ col j) S = M := by
  let v := w - col j M
  let S := M + ray j v
  have e : col j S = w := by unfold S v; rw [map_add,col_ray,add_sub_cancel]
  refine ⟨S,e,?_⟩
  unfold sweep
  rw [Function.comp_apply,e]
  change M + ray j v - ray j ((φ w j)⁻¹ • (M (φ w) + ray j v (φ w))) = M
  rw [kill,zero_add,ray_apply,inv_smul_smul₀ ne,add_sub_cancel_right]

end
end Transverse
end

section
open MeasureTheory Set Filter Topology MvPolynomial
namespace Transverse
variable {m a : ℕ}

theorem swept_null (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    (j : Fin (m+1)) (u : Mat m a → V m)
    (q : MvPolynomial (Fin (a+1)) ℂ) (nq : q ≠ 0) :
    μ (sweep j u '' {S | u S j ≠ 0 ∧ DifferentiableAt ℂ u S ∧
      (eval (col j S) q = 0 ∨ ¬ Function.Surjective ((sweep j u S).comp (fderiv ℂ u S)))}) = 0 := by
  let F := sweep j u
  let D := {S | u S j ≠ 0 ∧ DifferentiableAt ℂ u S}
  let A := {S ∈ D | eval (col j S) q = 0}
  let B := {S ∈ D | ¬ Function.Surjective ((F S).comp (fderiv ℂ u S))}
  have nA : μ (F '' A) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
    · exact fun S hS => ((sweep_diff j u S hS.1.1 hS.1.2).restrictScalars ℝ).differentiableWithinAt
    · exact measure_mono_null (fun _ h => h.2) (column_null μ j q nq)
  have nB : μ (F '' B) = 0 := by
    refine incident_null μ F u B (fun S h => sweep_diff j u S h.1.1 h.1.2)
      (fun _ h => h.1.2) ?_ ?_ (fun _ h => h.2)
    · intro S h e
      exact h.1.1 (congrFun e j)
    · intro S h
      have c : ContinuousAt (fun T => u T j) S :=
        (continuous_apply j).continuousAt.comp h.1.2.continuousAt
      exact (c.eventually_ne h.1.1).mono fun T ht => sweep_eq j u T ht
  apply measure_mono_null _ (measure_union_null nA nB)
  rintro _ ⟨S,⟨ns,ds,h⟩,rfl⟩
  rcases h with h|h
  · exact Or.inl ⟨S,⟨⟨ns,ds⟩,h⟩,rfl⟩
  · exact Or.inr ⟨S,⟨⟨ns,ds⟩,h⟩,rfl⟩

end Transverse
end

section
open MeasureTheory Set Filter Topology Metric OMA.S_wp_hodge_conjecture MvPolynomial
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

lemma singular_of_not_regular {t z : V m} {L M : Mat m a} {f : V a → V m}
    (d : DifferentiableAt ℂ f (L t)) (inv : ∀ᶠ y in 𝓝[cone X] t, f (L y) = y)
    {j : Fin (m+1)} {S : Mat m a} (cs : col j S = L t)
    (bad : ¬ Regular (cone X) M t) :
    ¬ Function.Surjective (M.comp (fderiv ℂ ((fun w => f w - z) ∘ col j) S)) := by
  intro sur
  apply bad
  apply regular_of_injective d inv
  apply (LinearMap.injective_iff_surjective (f := (M.comp (fderiv ℂ f (L t))).toLinearMap)).mpr
  intro v
  obtain ⟨h,e⟩ := sur v
  refine ⟨col j h,?_⟩
  have df : HasFDerivAt (fun w => f w - z) (fderiv ℂ f (L t)) (col j S) := by
    rw [cs]
    exact d.hasFDerivAt.sub_const z
  have eq := (df.comp S (col j).hasFDerivAt).fderiv
  rw [eq] at e
  exact e

def bad (X : Set (HSpace m)) (U : Set (V m)) (z t : V m) : Set (Mat m a) :=
  {M | M (t-z) = 0 ∧ ¬ (t ∈ U ∧ Regular (cone X) M t)}

theorem bad_null (sx : SmoothProj m a X) (μ : Measure (Mat m a)) [Measure.IsAddHaarMeasure μ]
    {U : Set (V m)} {p : MvPolynomial (Fin (m+1)) ℂ}
    (np : ∃ t ∈ cone X, eval t p ≠ 0) (sub : ∀ t ∈ cone X, eval t p ≠ 0 → t ∈ U)
    (z : V m) : μ (⋃ t ∈ cone X \ {z}, bad X U z t) = 0 := by
  apply patch μ
  rintro x ⟨hx,nx⟩
  obtain ⟨j,nj⟩ : ∃ j, (x-z) j ≠ 0 := by
    by_contra! e
    exact nx (sub_eq_zero.mp (funext e))
  obtain ⟨L,f,df,inv⟩ := projected sx hx
  obtain ⟨q,nq,avoid⟩ := GenericFiber.avoid sx L p (cone_density sx np)
  let φ := fun w => f w - z
  let u : Mat m a → V m := φ ∘ col j
  let W := {t | t ∈ cone X ∧ (t-z) j ≠ 0 ∧ f (L t) = t ∧
    DifferentiableAt ℂ f (L t) ∧ ∀ᶠ y in 𝓝[cone X] t, f (L y) = y}
  have w : W ∈ 𝓝[cone X] x := by
    have c : Continuous (fun t : V m => (t-z) j) :=
      (continuous_apply j).comp (continuous_id.sub continuous_const)
    have left : ∀ᶠ y in 𝓝 x, y ∈ cone X → f (L y) = y := eventually_nhdsWithin_iff.mp inv
    filter_upwards [self_mem_nhdsWithin, inv, (c.continuousAt.eventually_ne nj).filter_mono
      nhdsWithin_le_nhds, (L.continuous.continuousAt.eventually df).filter_mono nhdsWithin_le_nhds,
      left.eventually_nhds.filter_mono nhdsWithin_le_nhds] with t h e ne d l
    exact ⟨h,ne,e,d.1,eventually_nhdsWithin_iff.mpr l⟩
  refine ⟨W,nhdsWithin_mono x (fun _ h => h.1) w,?_⟩
  apply measure_mono_null _ (swept_null μ j u q nq)
  intro M hm
  obtain ⟨t,⟨ht,ne,ft,dt,lt⟩,kill,b⟩ := mem_iUnion₂.mp hm
  have et : φ (L t) = t - z := by unfold φ; rw [ft]
  obtain ⟨S,cs,eq⟩ := sweep_hit j φ M (L t) (by rw [et]; exact ne) (by rw [et]; exact kill)
  have du : DifferentiableAt ℂ u S := by
    have d : DifferentiableAt ℂ φ (col j S) := by rw [cs]; exact dt.sub_const z
    exact d.comp S (col j).differentiableAt
  refine ⟨S,⟨?_,du,?_⟩,eq⟩
  · unfold u; rw [Function.comp_apply,cs,et]; exact ne
  · by_cases h : eval (col j S) q = 0
    · exact Or.inl h
    right
    change sweep j u S = M at eq
    rw [eq]
    apply singular_of_not_regular dt lt cs
    intro r
    rw [cs] at h
    exact b ⟨sub _ ht (avoid _ ht h),r⟩

end Transverse
end

section
open MeasureTheory Set Filter Topology OMA.S_wp_hodge_conjecture
open GoodProjection ConeDomain
namespace Transverse
variable {m a : ℕ} {X : Set (HSpace m)}

theorem adapted : GenericFiber.Adapted := by
  intro m a X sx U sub _ big z uz
  obtain ⟨p,np,hp⟩ := big
  have hz : z ∈ cone X := sub uz
  let μ : Measure (Mat m a) := Measure.addHaar
  obtain ⟨L,stay⟩ := exists_regular sx hz
  let B := fun c : V m => ⋃ t ∈ cone X \ {c}, (bad X U c t : Set (Mat m a))
  have none : μ (B 0 ∪ B z) = 0 := measure_union_null (bad_null sx μ np hp 0) (bad_null sx μ np hp z)
  obtain ⟨M,reg,out⟩ : ∃ M : Mat m a, Regular (cone X) M z ∧ M ∉ B 0 ∪ B z := by
    by_contra! h
    have small := measure_mono_null (show {M : Mat m a | Regular (cone X) M z} ⊆ B 0 ∪ B z
      from fun M hM => h M hM) none
    exact (Measure.measure_pos_of_mem_nhds μ (show {M : Mat m a | Regular (cone X) M z} ∈ 𝓝 L from stay)).ne' small
  refine ⟨M,?_,?_⟩
  · intro t ht kill
    apply out
    left
    apply mem_iUnion₂.mpr
    refine ⟨t,⟨ht,ht.1⟩,?_,fun h => radial_aux ht h.2 kill⟩
    rwa [sub_zero]
  · intro t ht eq
    by_cases e : t = z
    · subst t
      exact ⟨uz,reg⟩
    by_contra no
    apply out
    right
    exact mem_iUnion₂.mpr ⟨t,⟨ht,e⟩,by rw [map_sub,eq,sub_self],no⟩

theorem projection : GenericFiber.Goal := GenericFiber.complete adapted

end Transverse
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 :=
  ProjectiveGraph.main
    (ScalarDescent.main
      (FiniteDescent.main scalarRegularity (Transverse.projection) algebraicValues sheetInterpolation)
      sourceProjection divisorBoundary genericChart)
    chartCover samplingBound coneDependence
