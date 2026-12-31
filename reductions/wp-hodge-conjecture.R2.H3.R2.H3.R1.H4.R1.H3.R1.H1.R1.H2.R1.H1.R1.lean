import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge. The regularity predicate is from the regular image
-- problem of the same Hodge tree.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/reductions/wp-hodge-conjecture.R2.H3.R2.lean
/-!
# Separate algebraicity of a map from spreading its graph

The spread problem no longer assumes that the original map has
any ambient smoothness. It sees only homogeneous formulas on the
projective source. The return to tangent tests uses the converse
chart criterion and differentiation of those formulas. All field
considerations are confined to H2.
-/

open Filter Topology Set OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-- The projective algebraicity input. At each chart point the
homogeneous lift can be different. -/
def H1 : Prop :=
  ∀ (m n a : ℕ) (X : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
  SmoothProj m a X →
  let Reg := fun m (U : Set (HSpace m)) (F : C(HSpace m,HSpace n)) =>
    ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ U →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ U → (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
        projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
  (∀ (W : Set (HChartSpace a)) g, HolLiftInto X W g → ∀ x ∈ W,
    ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y))) → Reg m X F

/-- Spread a regular projective map, with no intermediate variety,
pencil or ambient smoothness assumption on the input. -/
def H2 : Prop :=
  ∀ (n j : ℕ) (X : Set (HSpace n)), SmoothProj n (j+2) X →
  ∀ (t : ℂ) (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
    Transcendental L t → Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ →
    (∀ τ : ℂ ≃+* ℂ, (∀ z : L, τ z = z.val) →
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ X → projPt (τ ∘ z) ∈ X) →
  let Reg := fun m (U : Set (HSpace m)) (F : C(HSpace m,HSpace n)) =>
    ∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ U →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
      (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
      ∀ w, w ≠ 0 → projPt w ∈ U → (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
        projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w)
  ∀ (s : ℕ) (Z : Set (HSpace s)) (G : C(HSpace s,HSpace n)),
    SmoothProj s j Z → MapsTo G Z X → Reg s Z G →
  ∃ (m : ℕ) (M : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
    MapsTo F M X ∧ SmallSupport n (j+1) (F '' M) ∧ SmoothProj m (j+1) M ∧
    (∀ l : ℕ, ContDiff ℝ l F) ∧ Reg m M F ∧
    ∃ (N : Set (HSpace m)) (i : HSpace s → HSpace m) (p : HSpace m → ℂ),
    N ⊆ M ∧ MapsTo i Z N ∧ (∀ z ∈ Z, p (i z) = t) ∧ (∀ z ∈ Z, F (i z) = G z) ∧
    (∀ z ∈ Z, ∃ (a : HChartSpace j) (g : HChartSpace j → HSpace s),
      g a = z ∧ ContDiffAt ℝ ω g a ∧ Function.Injective (fderiv ℝ g a) ∧
      (∀ W ∈ 𝓝 a, ∀ᶠ y in 𝓝 z, y ∈ Z → y ∈ g '' W) ∧ ContDiffAt ℝ ω (i ∘ g) a) ∧
    (∀ z ∈ Z, ∃ (a : HChartSpace (j+1)) (g : HChartSpace (j+1) → HSpace m),
      g a = i z ∧ ContDiffAt ℝ ω g a ∧ Function.Injective (fderiv ℝ g a) ∧
      (∀ᶠ w in 𝓝 a, g w ∈ N) ∧
      (∀ W ∈ 𝓝 a, ∀ᶠ y in 𝓝 (i z), y ∈ N → y ∈ g '' W) ∧
      ContDiffAt ℝ ω (p ∘ g) a ∧ Function.Surjective (fderiv ℝ (p ∘ g) a)) ∧
    ∃ a : ℂ, ∀ᶠ b in 𝓝 a, ∀ y ∈ N, ∀ τ : ℂ ≃+* ℂ,
      (∀ z : L, τ z = z.val) → τ t = p y → τ a = b →
      ∃ z, z ≠ 0 ∧ projPt z ∈ G '' Z ∧ F y = projPt (τ ∘ z)

/-- Projector tangent compatibility is equivalent to local
homogeneous representatives differentiable at the chosen point.
This direction includes the possibly nonimmersive source tests. -/
def H3 : Prop :=
  ∀ (m n a b : ℕ) (X : Set (HSpace m)) (Y : Set (HSpace n))
    (F : C(HSpace m,HSpace n)), SmoothProj n b Y → MapsTo F X Y → Differentiable ℝ F →
  ((∀ (W : Set (HChartSpace a)) g, HolLiftInto X W g → ∀ y ∈ W,
    ∃ D p u, HolLiftInto Y (d := b) D p ∧ u ∈ D ∧ F (projPt (g y)) = projPt (p u) ∧
      ∀ v : HChartSpace a, ∃ w : HChartSpace b, ∀ z : ℂ,
        fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
          fderiv ℝ (fun t => projPt (p t)) u (z • w)) ↔
   ∀ (W : Set (HChartSpace a)) g, HolLiftInto X W g → ∀ x ∈ W,
    ∃ f : HChartSpace a → Fin (n+1) → ℂ, DifferentiableAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ projPt (f y) = F (projPt (g y)))

lemma polynomial_diff {m n : ℕ} (q : MvPolynomial (Fin (m+1)) ℂ)
    {x : HChartSpace n} {g : HChartSpace n → Fin (m+1) → ℂ}
    (dg : DifferentiableAt ℂ g x) :
    DifferentiableAt ℂ (fun y => MvPolynomial.eval (g y) q) x := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using
      (differentiableAt_const c : DifferentiableAt ℂ (fun _ : HChartSpace n => c) x)
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
      simp only [map_mul,MvPolynomial.eval_X]; exact hp.mul (differentiableAt_pi.mp dg i)

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro chow spread test n j X Y sx t K L tr alg inv Hol sy part s Z G sz into smooth hol
  have dg : Differentiable ℝ G := (smooth 1).differentiable (by simp)
  have lift := (test s n j (j+1) Z Y G sy into dg).mp hol
  have regular := chow s n j Z G sz lift
  obtain ⟨m,M,F,maps,small,sm,sf,reg,rest⟩ :=
    spread n j X sx t K L tr alg inv s Z G sz (fun _ hz => part (into hz)) regular
  refine ⟨m,M,F,maps,small,sm,sf,?_,rest⟩
  have df : Differentiable ℝ F := (sf 1).differentiable (by simp)
  apply (test m n (j+1) (j+2) M X F sx maps df).mpr
  intro W g hg x hx
  obtain ⟨nz,mem⟩ := hg.2.2 x hx
  obtain ⟨e,P,_,ne,formula⟩ := reg (g x) nz mem
  let f := fun y i => MvPolynomial.eval (g y) (P i)
  have diff : DifferentiableAt ℂ f x := differentiableAt_pi.mpr fun i =>
    polynomial_diff (P i) (hg.2.1.differentiableAt (hg.1.mem_nhds hx))
  have nonzero : f x ≠ 0 := ne
  refine ⟨f,diff,?_⟩
  filter_upwards [diff.continuousAt.eventually_ne nonzero,hg.1.mem_nhds hx] with y hy hyW
  exact ⟨hy,formula _ (hg.2.2 y hyW).1 (hg.2.2 y hyW).2 hy⟩

end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
