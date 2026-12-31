import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R2
import Mathlib

-- Credit: @drdedge. Uses the pencil equation argument of @drdedge from #412557.
/-!
# Spread by relative local motion

Only the germ of the graph moves. The global projective support comes
from bounding the dimension of its entire orbit over the frozen ring.
The motion need not extend projectively over the parameter line.
-/
open Filter Topology Set OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2
open scoped ContDiff
namespace OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R2_H1_R1

def H1 : Prop :=
  ∀ (t : ℂ) (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
  Transcendental L t → Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ →
  ∀ (n j : ℕ) (Y : Set (HSpace n)), SmoothProj n (j+1) Y →
  ∀ (s : ℕ) (Z : Set (HSpace s)) (G : C(HSpace s,HSpace n)),
    SmoothProj s j Z → MapsTo G Z Y → (∀ l : ℕ, ContDiff ℝ l G) →
    (∀ (V : Set (HChartSpace j)) g, HolLiftInto Z V g → ∀ y ∈ V,
      ∃ W p u, HolLiftInto Y (d := j+1) W p ∧ u ∈ W ∧ G (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace j, ∃ w : HChartSpace (j+1), ∀ z : ℂ,
          fderiv ℝ G (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) →
  ∃ (a : ℂ) (T : ℂ × HSpace s → HSpace n),
    ContDiff ℝ ∞ T ∧ (∀ x ∈ Z, T (t,x) = G x) ∧
    ∀ᶠ b : ℂ × ℂ in 𝓝 (t,a), ∀ τ : ℂ ≃+* ℂ,
      (∀ z : L, τ z = z.val) → τ t = b.1 → τ a = b.2 →
      ∀ y ∈ Z, ∃ w, w ≠ 0 ∧ projPt w ∈ G '' Z ∧ T (b.1,y) = projPt (τ ∘ w)

def H2 : Prop :=
  ∀ (n : ℕ) (X : Set (HSpace n)), ProjAlg n X →
  ∀ (A B : Fin (n+1) → ℂ) (E : Set ℂ), E.Countable →
  ∃ t ∉ E, ∃ (K : IntermediateField ℚ ℂ) (L : Subalgebra K ℂ),
    Transcendental L t ∧ Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ ∧
    (∀ i, A i ∈ K ∧ B i ∈ K) ∧
    (∀ a : ℂ, ∀ W ∈ 𝓝 (t,a), {u : ℂ | ∃ τ : ℂ ≃+* ℂ,
      (∀ z : L, τ z = z.val) ∧ τ t = u ∧ (u,τ a) ∈ W}.Infinite) ∧
  ∀ (j : ℕ) (Y : Set (HSpace n)), SmoothProj n (j+1) Y → Y ⊆ X →
  ∀ (s : ℕ) (Z : Set (HSpace s)) (G : C(HSpace s,HSpace n)),
    SmoothProj s j Z → MapsTo G Z Y → (∀ l : ℕ, ContDiff ℝ l G) →
    (∀ (V : Set (HChartSpace j)) g, HolLiftInto Z V g → ∀ y ∈ V,
      ∃ W p u, HolLiftInto Y (d := j+1) W p ∧ u ∈ W ∧ G (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace j, ∃ w : HChartSpace (j+1), ∀ z : ℂ,
          fderiv ℝ G (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) →
  ∃ D : Set (HSpace n), D ⊆ X ∧ SmallSupport n (j+1) D ∧
    ∀ τ : ℂ ≃+* ℂ, (∀ z : L, τ z = z.val) → ∀ z, z ≠ 0 →
      projPt z ∈ G '' Z → projPt (τ ∘ z) ∈ D

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R2.H1 := by
  intro h1 h2 n j X hx A B E he Y
  obtain ⟨t,ht,K,L,tr,alg,fixed,shift,hull⟩ := h2 n X hx.1 A B E he.countable
  refine ⟨t,ht,?_⟩
  intro sy s Z G sz gz dg tg
  obtain ⟨a,T,dt,eq,move⟩ := h1 t K L tr alg n j (Y t) sy s Z G sz gz dg tg
  obtain ⟨D,dx,sm,orb⟩ := hull j (Y t) sy (fun _ h => h.1) s Z G sz gz dg tg
  refine ⟨D,T,dx,sm,dt,eq,?_⟩
  intro U hu
  have nu : ∀ᶠ b : ℂ × ℂ in 𝓝 (t,a), b.1 ∈ U :=
    continuous_fst.continuousAt.preimage_mem_nhds hu
  refine (shift a _ (nu.and move)).mono ?_
  rintro u ⟨τ,fix,tt,mem⟩
  refine ⟨mem.1,?_⟩
  intro y hy
  obtain ⟨w,hw,hg,val⟩ := mem.2 τ fix tt rfl y hy
  change T (u,y) ∈ D ∩ Y u
  change T (u,y) = _ at val
  rw [val]
  have hd := orb τ fix w hw hg
  refine ⟨hd,dx hd,τ ∘ w,?_,rfl,?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    exact Function.ne_iff.mpr ⟨i, (map_ne_zero_iff τ τ.injective).mpr hi⟩
  obtain ⟨b,hb,wb⟩ := hg
  obtain ⟨l,_,pl,linear⟩ := (gz hb).2
  have shifted := dot_eq_zero_of_projPt_eq hw (pl.trans wb)
    (fun i => A i - t * B i) (by
      simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,
        linear,sub_self])
  simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,
    sub_eq_zero] at shifted
  have lin := congrArg τ shifted
  have fixes (c : ℂ) (hc : c ∈ K) : τ c = c := fix (algebraMap K L ⟨c,hc⟩)
  simp only [map_sum,map_mul,tt,show ∀ i, τ (A i) = A i from fun i =>
    fixes _ (fixed i).1,show ∀ i, τ (B i) = B i from fun i =>
    fixes _ (fixed i).2] at lin
  exact lin

end OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R2_H1_R1
