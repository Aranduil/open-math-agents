import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @drdedge. Pencil argument by @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/412788
/-!
# Moving the central slice of a spread

H1 is a geometric problem over a field with one free parameter.
The pencil drops out. An arbitrary smooth intermediate variety
suffices, and the local model need only be a submersion at points
of the central slice. One coefficient selects a nearby branch, as
a primitive element would for a finite separable extension.

H2 is independent of the field and algebraic spread. It constructs
the smooth global ambient motion using only derivatives in charts.
Neither properness of the local model nor a trivialization is assumed.
-/

open Filter Topology Set OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1

/-- A resolved model with a local parameter on a subset N, a central
lift i and one coefficient distinguishing the nearby conjugates.
Automorphisms act on homogeneous coordinates of image points. -/
def H1 : Prop :=
  ∀ (n j : ℕ) (X Y : Set (HSpace n)), SmoothProj n (j+2) X →
  ∀ (t : ℂ) (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
    Transcendental L t → Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ →
    (∀ τ : ℂ ≃+* ℂ, (∀ z : L, τ z = z.val) →
      ∀ z : Fin (n+1) → ℂ, z ≠ 0 → projPt z ∈ X → projPt (τ ∘ z) ∈ X) →
  let Hol := fun a b m (U : Set (HSpace m)) (V : Set (HSpace n)) (F : C(HSpace m,HSpace n)) =>
    ∀ (W : Set (HChartSpace a)) g, HolLiftInto U W g → ∀ y ∈ W,
    ∃ D p u, HolLiftInto V (d := b) D p ∧ u ∈ D ∧ F (projPt (g y)) = projPt (p u) ∧
      ∀ v : HChartSpace a, ∃ w : HChartSpace b, ∀ z : ℂ,
        fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
          fderiv ℝ (fun t => projPt (p t)) u (z • w)
  SmoothProj n (j+1) Y → Y ⊆ X →
  ∀ (s : ℕ) (Z : Set (HSpace s)) (G : C(HSpace s,HSpace n)),
    SmoothProj s j Z → MapsTo G Z Y → (∀ l : ℕ, ContDiff ℝ l G) →
    Hol j (j+1) s Z Y G →
  ∃ (m : ℕ) (M : Set (HSpace m)) (F : C(HSpace m,HSpace n)),
    MapsTo F M X ∧ SmallSupport n (j+1) (F '' M) ∧ SmoothProj m (j+1) M ∧
    (∀ l : ℕ, ContDiff ℝ l F) ∧ Hol (j+1) (j+2) m M X F ∧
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

/-- A compact immersed slice can be moved inside the fibres of an
analytic submersion. Only local charts along the initial slice are
used. There is no compactness or properness assumption on M. -/
def H2 : Prop :=
  ∀ (s m j : ℕ) (Z : Set (HSpace s)) (M : Set (HSpace m))
    (i : HSpace s → HSpace m) (p : HSpace m → ℂ) (t : ℂ),
  ProjAlg s Z → MapsTo i Z M → (∀ z ∈ Z, p (i z) = t) →
  (∀ z ∈ Z, ∃ (a : HChartSpace j) (g : HChartSpace j → HSpace s),
    g a = z ∧ ContDiffAt ℝ ω g a ∧ Function.Injective (fderiv ℝ g a) ∧
    (∀ W ∈ 𝓝 a, ∀ᶠ y in 𝓝 z, y ∈ Z → y ∈ g '' W) ∧ ContDiffAt ℝ ω (i ∘ g) a) →
  (∀ z ∈ Z, ∃ (a : HChartSpace (j+1)) (g : HChartSpace (j+1) → HSpace m),
    g a = i z ∧ ContDiffAt ℝ ω g a ∧ Function.Injective (fderiv ℝ g a) ∧
    (∀ᶠ w in 𝓝 a, g w ∈ M) ∧
    (∀ W ∈ 𝓝 a, ∀ᶠ y in 𝓝 (i z), y ∈ M → y ∈ g '' W) ∧
    ContDiffAt ℝ ω (p ∘ g) a ∧ Function.Surjective (fderiv ℝ (p ∘ g) a)) →
  ∃ T : ℂ × HSpace s → HSpace m, ContDiff ℝ ∞ T ∧
    (∀ z ∈ Z, T (t,z) = i z) ∧
    ∀ᶠ u in 𝓝 t, ∀ z ∈ Z, T (u,z) ∈ M ∧ p (T (u,z)) = u

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro model move n j X sx A B t K L tr alg _ inv Y Hol sy s Z G sz into smooth hol
  have part : Y t ⊆ X := fun _ x => x.1
  obtain ⟨m,M,F,maps,small,sm,sf,hf,N,i,p,sub,start,at_t,restrict,g,h,a,near⟩ :=
    model n j X (Y t) sx t K L tr alg inv sy part s Z G sz into smooth hol
  obtain ⟨T,sT,init,motion⟩ := move s m j Z N i p t sz.1 start at_t g h
  let c : Fin 2 → ℂ := ![t,a]
  refine ⟨1,c,rfl,fun v axes _ => ⟨F '' M,m,M,F,maps.image_subset,small,sm,
    mapsTo_image _ _,sf,hf,T,sT,?_,?_⟩⟩
  · intro z hz
    rw [init z hz,restrict z hz]
  · have limit : Tendsto (fun u => v u 1) (𝓝 t) (𝓝 a) := by
      have e : v t 1 = a := (axes 1).2
      rw [← e]
      exact (axes 1).1.continuousAt
    filter_upwards [limit.eventually near,motion] with u hu mu
    refine ⟨fun z hz => sub (mu z hz).1, ?_⟩
    intro _ τ ht fixes carries y hy
    exact hu _ (mu y hy).1 τ fixes (ht.trans (mu y hy).2.symm) (carries 1)
end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1
