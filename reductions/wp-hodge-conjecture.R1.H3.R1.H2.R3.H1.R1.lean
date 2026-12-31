import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R3
import Mathlib

-- Credit: @drdedge. Original statement by @Hennyrick, parent by @William7743.
/-!
# Finite point tests for the middle case

H1 is the unresolved Hodge input. Each normalized closed test can be
modified by an arbitrary exact form. Its lower bound may depend on the
original test but must survive all modifications. For each finite list
one needs just one point and bounded frame per modified test. The rank
test on v*x holds on complex k-planes. No compatibility of the points
between lists, weights, integrality or cycles through the points are
required. Only finitely many linear shadows of the projector matrices
are tested at a time, to arbitrary precision. The degree may depend on
the shadow and the original cycle.

H2 is relative de Rham separation for the given chain model, independent
of the Hodge condition. H3 concerns only local geometry and exact forms.
The intended argument for H3 is to stratify the complex Zariski closure
of the matrices (dimension at most 2k by the shadow equations). Retain
the strata with column image of dimension at most k. Elsewhere on a
top stratum a nonzero tangent volume is obtained by wedging k+1
independent column differentials with complementary covectors. It
vanishes on the tested frames. Terms vanishing on the tangent space
can be removed along the stratum by exact corrections with primitives
vanishing there. This geometric step is left open.

The proof assembles a single set from incompatible finite samples by a
common ultrafilter, then uses H2 and H3 to contradict a point test on
that very set if it has no suitable algebraic carrier.
-/
noncomputable section
open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R1 (sum_mul_star_ne_zero projPt_eq_iff)
open Set Filter
open scoped Classical Topology BigOperators
namespace OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R1

def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (2*k) X → 2 ≤ k →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω, OffDiagonalTest X (2*k) k ω → period ω c = 0) →
    let E := HSpace n
    let L := Fin (2*k+1) → E →L[ℂ] ℂ
    let A := {β : AmbientForm E (2*k) // period β c = 1 ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
      ∀ (U : Set (HChartSpace (2*k))) g, HolLiftInto X U g → ∀ u ∈ U,
        let f := fun t => projPt (g t)
        ∀ v : Fin (2*k+1) → HChartSpace (2*k),
          extDeriv β (f u) (fun j => fderiv ℝ f u (v j)) = 0}
    let B := {p : A × AmbientForm E (2*k) // Continuous p.2 ∧
      ∃ (q : ℕ) (h : q+1 = 2*k) (η : AmbientForm E q), (∀ r : ℕ, ContDiff ℝ r η) ∧
        ∀ x v, p.2 x v = p.1.val x v - extDeriv η x (v ∘ Fin.cast h)}
    ∃ (δ : A → ℝ) (e : L → ℕ), (∀ a, 0 < δ a) ∧
      ∀ (S : Finset B) (J : Finset L) (ε : ℝ), 0 < ε →
      ∃ (w : B → E × (Fin (2*k) → E)) (P : ∀ l, (Fin (2*k+1) → Fin (e l+1)) → ℂ),
        (∀ b ∈ S, let x := (w b).1; let v := (w b).2;
          (x ∈ X ∧ v ∈ Metric.closedBall 0 1) ∧ δ b.val.1 ≤ ‖b.val.2 x v‖ ∧
          ∀ (s : Fin (k+1) → Fin (2*k)) (t : Fin (k+1) → Fin (n+1) × Fin (n+1)),
            (Matrix.of fun i j => ∑ a, v (s i) ((t j).1,a) * x (a,(t j).2)).det = 0) ∧
        ∀ l ∈ J, P l ∈ Metric.sphere 0 1 ∧ ∀ b ∈ S,
          ‖∑ j, P l j * ∏ a, l a (w b).1 ^ (j a).val‖ ≤ ε

def H2 : Prop :=
  ∀ (n k : ℕ) (X Y : Set (HSpace n)), SmoothProj n (2*k) X → 2 ≤ k →
    Y ⊆ X → SmallSupport n k Y →
    ∀ c : Chain (2*k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (¬ ∃ a : Chain (2*k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2*k+1) (HSpace n), ChainIn X b ∧ boundary (2*k) b = c - a) →
    ∃ β : AmbientForm (HSpace n) (2*k), (period β c = 1 ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
      ∀ (U : Set (HChartSpace (2*k))) g, HolLiftInto X U g → ∀ u ∈ U,
        let f := fun t => projPt (g t)
        ∀ v : Fin (2*k+1) → HChartSpace (2*k),
          extDeriv β (f u) (fun j => fderiv ℝ f u (v j)) = 0) ∧
      ∃ V : Set (HSpace n), IsOpen V ∧ Y ⊆ V ∧ ∀ x ∈ V, β x = 0

def H3 : Prop :=
  ∀ (n k : ℕ) (X W : Set (HSpace n)), SmoothProj n (2*k) X → 2 ≤ k → W ⊆ X →
    (∀ l : Fin (2*k+1) → HSpace n →L[ℂ] ℂ,
      ∃ (e : ℕ) (P : (Fin (2*k+1) → Fin (e+1)) → ℂ),
        P ∈ Metric.sphere 0 1 ∧ ∀ x ∈ W, ∑ j, P j * ∏ a, l a x ^ (j a).val = 0) →
    ∃ Y ⊆ X, SmallSupport n k Y ∧
      ∀ β : AmbientForm (HSpace n) (2*k), (∀ r : ℕ, ContDiff ℝ r β) →
      (∃ V : Set (HSpace n), IsOpen V ∧ Y ⊆ V ∧ ∀ x ∈ V, β x = 0) →
      ∀ δ : ℝ, 0 < δ →
      ∃ ω : AmbientForm (HSpace n) (2*k), (Continuous ω ∧
        ∃ (q : ℕ) (h : q+1 = 2*k) (η : AmbientForm (HSpace n) q), (∀ r : ℕ, ContDiff ℝ r η) ∧
          ∀ x v, ω x v = β x v - extDeriv η x (v ∘ Fin.cast h)) ∧
        ∀ x ∈ W, ∀ v : Fin (2*k) → HSpace n, v ∈ Metric.closedBall 0 1 →
          (∀ (s : Fin (k+1) → Fin (2*k)) (t : Fin (k+1) → Fin (n+1) × Fin (n+1)),
            (Matrix.of fun i j => ∑ a, v (s i) ((t j).1,a) * x (a,(t j).2)).det = 0) →
          ‖ω x v‖ < δ

/-- Each test has its own point and each probe its own compact parameter space.
The simultaneous constraints on probes and tests need only hold to arbitrary
accuracy for finite lists on each side. -/
lemma assemble {A I K : Type} {Q : I → Type} [TopologicalSpace K]
    [∀ i, TopologicalSpace (Q i)] {S : Set K} {T : ∀ i, Set (Q i)}
    (hs : IsCompact S) (ht : ∀ i, IsCompact (T i))
    (D : A → Set K) (hd : ∀ a, IsClosed (D a))
    (F : ∀ i, Q i × K → ℝ) (hf : ∀ i, Continuous (F i))
    (finite : ∀ (B : Finset A) (J : Finset I) (ε : ℝ), 0 < ε →
      ∃ (x : A → K) (q : ∀ i, Q i), (∀ a ∈ B, x a ∈ S ∩ D a) ∧
        ∀ i ∈ J, q i ∈ T i ∧ ∀ a ∈ B, F i (q i, x a) ≤ ε) :
    ∃ x : A → K, (∀ a, x a ∈ S ∩ D a) ∧
      ∀ i, ∃ q ∈ T i, ∀ a, F i (q, x a) ≤ 0 := by
  let R := Finset A × Finset I × ℕ
  let U := Ultrafilter.of (atTop : Filter R)
  let l := (U : Filter R)
  have big (r : R) : ∀ᶠ t in l, r ≤ t :=
    (eventually_ge_atTop r).filter_mono (Ultrafilter.of_le _)
  choose x q good err using fun t : R =>
    finite t.1 t.2.1 (1 / ((t.2.2 : ℝ) + 1)) (by positivity)
  have lim {E : Type} [TopologicalSpace E] {s : Set E} (hc : IsCompact s)
      (f : R → E) (he : ∀ᶠ t in l, f t ∈ s) : ∃ z ∈ s, Tendsto f l (𝓝 z) := by
    have h : (U.map f : Filter E) ≤ 𝓟 s := by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact he
    obtain ⟨z,hz,hl⟩ := hc.ultrafilter_le_nhds _ h
    rw [Ultrafilter.coe_map] at hl
    exact ⟨z,hz,hl⟩
  have ha (a : A) : ∀ᶠ t in l, x t a ∈ S ∩ D a := by
    filter_upwards [big ({a}, ∅, 0)] with t h
    exact good t a (h.1 (Finset.mem_singleton_self a))
  choose z hz tz using fun a => lim (hs.inter_right (hd a)) (fun t => x t a) (ha a)
  refine ⟨z,hz,?_⟩
  intro i
  have hi : ∀ᶠ t in l, i ∈ t.2.1 := by
    filter_upwards [big (∅, {i}, 0)] with t h
    exact h.2.1 (Finset.mem_singleton_self i)
  obtain ⟨p,hp,tp⟩ := lim (ht i) (fun t => q t i)
    (hi.mono fun t h => (err t i h).1)
  refine ⟨p,hp,?_⟩
  intro a
  have tf := (hf i).continuousAt.tendsto.comp (tp.prodMk_nhds (tz a))
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  rw [zero_add]
  apply le_of_tendsto tf
  filter_upwards [big ({a}, {i}, n)] with t h
  refine ((err t i (h.2.1 (Finset.mem_singleton_self i))).2 a
    (h.1 (Finset.mem_singleton_self a))).trans (le_trans ?_ hn.le)
  exact one_div_le_one_div_of_le (by positivity)
    (by have : n ≤ t.2.2 := h.2.2; gcongr)

-- Projective compactness as in @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e5b32a280ebd01fbf6ca28b1265308fbec12440a/reductions/wp-hodge-conjecture.R1.H3.R1.H2.R1.lean#L279-L335
lemma eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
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
      have hnz : a • z ≠ 0 := smul_ne_zero ha hz
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact ((projPt_eq_iff hnz hz).mpr ⟨a, ha, fun _ => rfl⟩).trans hproj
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
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (sum_mul_star_ne_zero nz)

lemma hit_closed {n k : ℕ} {ω : AmbientForm (HSpace n) (2*k)} (hc : Continuous ω)
    (δ : ℝ) : IsClosed {w : HSpace n × (Fin (2*k) → HSpace n) |
        δ ≤ ‖ω w.1 w.2‖ ∧
        ∀ (s : Fin (k+1) → Fin (2*k)) (t : Fin (k+1) → Fin (n+1) × Fin (n+1)),
          (Matrix.of fun i j => ∑ a, w.2 (s i) ((t j).1,a) * w.1 (a,(t j).2)).det = 0} := by
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · apply isClosed_le continuous_const
    exact ((ContinuousAlternatingMap.continuous_toContinuousMultilinearMap.comp
      (hc.comp continuous_fst)).eval continuous_snd).norm
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_eq ?_ continuous_const
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.of_apply]
  fun_prop

lemma pol_cont {n m e : ℕ} (l : Fin (m+1) → HSpace n →L[ℂ] ℂ) :
    Continuous (fun w : ((Fin (m+1) → Fin (e+1)) → ℂ) ×
        (HSpace n × (Fin m → HSpace n)) =>
      ‖∑ j, w.1 j * ∏ a, l a w.2.1 ^ (j a).val‖) := by
  fun_prop

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3.H1 := by
  intro finite separate compress n k X hx hk c hc hs hz hh
  let E := HSpace n
  let L := Fin (2*k+1) → E →L[ℂ] ℂ
  let A := {β : AmbientForm E (2*k) // period β c = 1 ∧ (∀ r : ℕ, ContDiff ℝ r β) ∧
    ∀ (U : Set (HChartSpace (2*k))) g, HolLiftInto X U g → ∀ u ∈ U,
      let f := fun t => projPt (g t)
      ∀ v : Fin (2*k+1) → HChartSpace (2*k),
        extDeriv β (f u) (fun j => fderiv ℝ f u (v j)) = 0}
  let B := {p : A × AmbientForm E (2*k) // Continuous p.2 ∧
    ∃ (q : ℕ) (h : q+1 = 2*k) (η : AmbientForm E q), (∀ r : ℕ, ContDiff ℝ r η) ∧
      ∀ x v, p.2 x v = p.1.val x v - extDeriv η x (v ∘ Fin.cast h)}
  obtain ⟨δ,e,pos,tests⟩ := finite n k X hx hk c hc hs hz hh
  obtain ⟨w,hw,ann⟩ := assemble
    ((projective_compact hx.1).prod (isCompact_closedBall (0 : Fin (2*k) → E) 1))
    (fun l : L => isCompact_sphere (0 : (Fin (2*k+1) → Fin (e l+1)) → ℂ) 1)
    _ (fun b : B => hit_closed b.property.1 (δ b.val.1))
    _ (fun l : L => pol_cont (e := e l) l) tests
  let W := Set.range (fun b => (w b).1)
  have sub : W ⊆ X := by
    rintro x ⟨b,rfl⟩
    exact (hw b).1.1
  obtain ⟨Y,sy,small,move⟩ := compress n k X W hx hk sub (by
    intro l
    obtain ⟨P,hP,hzP⟩ := ann l
    refine ⟨e l,P,hP,?_⟩
    rintro x ⟨b,rfl⟩
    exact norm_le_zero_iff.mp (hzP b))
  refine ⟨Y,sy,small,?_⟩
  by_contra no
  obtain ⟨β,hβ,van⟩ := separate n k X Y hx hk sy small c hc hs hz no
  let a : A := ⟨β,hβ⟩
  obtain ⟨ω,hω,bound⟩ := move β hβ.2.1 van (δ a) (pos a)
  let b : B := ⟨(a,ω),hω⟩
  exact (not_lt_of_ge (hw b).2.1)
    (bound (w b).1 ⟨b,rfl⟩ (w b).2 (hw b).1.2 (hw b).2.2)

end OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R3_H1_R1
end
