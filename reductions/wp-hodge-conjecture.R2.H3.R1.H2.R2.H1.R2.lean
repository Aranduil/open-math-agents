import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2
import Mathlib.Topology.Instances.Matrix

/-!
# Local cochain probes and coordinate determinants

Reduction of H1 in #327251. Credit: @William7743.
Statement by @Hennyrick, earlier support reductions by
@matthewalbert-tech and @gdyan2022.

H1 is the open geometric step. Fix a finite independent family of
homogeneous forms before any probes. For each finite set of cochains
vanishing on cycles, one small simplex per cochain must distinguish
it from the detector. The witnesses do not have to fit into a cycle.
Only the coordinate projections of the first vertices are tested.
All square evaluation determinants must be small. There is no
compatibility condition between two different lists of probes.

The proof minimizes a compact set of unit lifts on which the
finite tests persist. If a determinant is nonzero at a tuple of that
set, excluding a neighborhood of each tuple entry gives finitely
many obstructions. A single probe list combines them, forcing one
witness near each entry at once.

H2 is a rank statement. H3 passes from coordinate equations to
arbitrary linear images. H4 is extension of a local coboundary.
None of these three statements assumes a Hodge class.
-/

noncomputable section
open OMA.S_wp_hodge_conjecture Metric Set
open OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2 (min_persistent projective_compact pull vanishes)
open OMA.R_wp_hodge_conjecture_R2 (normSum_ne_zero')
open scoped Classical BigOperators Topology

namespace OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2

def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, 3 ≤ k → k + 2 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k → j + 1 ≤ n →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∀ φ : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ,
    (∀ b, ChainIn X b → φ (boundary (2*k) b) = 0) → φ c ≠ 0 →
  ∃ (e r : ℕ) (p : Fin r → MvPolynomial (Fin (j+2)) ℂ), 0 < r ∧
    LinearIndependent ℂ p ∧ (∀ i, (p i).IsHomogeneous e) ∧
    ∀ G : Finset {g : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ //
      ∀ a, IsCycle a → g a = 0},
    ∀ δ : ℝ, 0 < δ →
      ∃ z : ↥G → Fin (n+1) → ℂ,
        (∀ g, ‖z g‖ = 1 ∧
          ∃ s : Simplex (2*k) (HSpace n),
            s (_root_.stdSimplex.vertex 0) = projPt (z g) ∧
            (∀ t, s t ∈ X ∧ dist (s t) (projPt (z g)) < δ) ∧
            φ (Finsupp.single s 1) ≠ g.val.val (Finsupp.single s 1)) ∧
        ∀ (u : Fin (j+2) ↪ Fin (n+1)) (a : Fin r → ↥G),
          ‖(Matrix.of fun i l => MvPolynomial.eval (z (a i) ∘ u) (p l)).det‖ < δ

def H2 : Prop :=
  ∀ (j e r : ℕ) (p : Fin r → MvPolynomial (Fin (j+2)) ℂ),
    0 < r → LinearIndependent ℂ p → (∀ i, (p i).IsHomogeneous e) →
    ∀ S : Set (Fin (j+2) → ℂ),
    (∀ a : Fin r → Fin (j+2) → ℂ, (∀ i, a i ∈ S) →
      (Matrix.of fun i l => MvPolynomial.eval (a i) (p l)).det = 0) →
    ∃ q : MvPolynomial (Fin (j+2)) ℂ, q ≠ 0 ∧ q.IsHomogeneous e ∧
      ∀ z ∈ S, MvPolynomial.eval z q = 0

def H3 : Prop :=
  ∀ (n j : ℕ) (S : Set (Fin (n+1) → ℂ)),
    (∀ u : Fin (j+2) ↪ Fin (n+1),
      ∃ (e : ℕ) (p : MvPolynomial (Fin (j+2)) ℂ), p ≠ 0 ∧ p.IsHomogeneous e ∧
        ∀ z ∈ S, MvPolynomial.eval (z ∘ u) p = 0) →
    ∀ L : Fin (j+2) → Fin (n+1) → ℂ,
      ∃ (e : ℕ) (p : MvPolynomial (Fin (j+2)) ℂ), p ≠ 0 ∧ p.IsHomogeneous e ∧
        ∀ z ∈ S, MvPolynomial.eval (fun q => ∑ i, L q i * z i) p = 0

def H4 : Prop :=
  ∀ (n m : ℕ) (U : Set (HSpace n)) (φ : Chain m (HSpace n) →ₗ[ℚ] ℚ),
    (∀ a, ChainIn U a → IsCycle a → φ a = 0) →
    ∃ g : Chain m (HSpace n) →ₗ[ℚ] ℚ, (∀ a, IsCycle a → g a = 0) ∧
      ∀ s : Simplex m (HSpace n), (∀ t, s t ∈ U) →
        φ (Finsupp.single s 1) = g (Finsupp.single s 1)

/-- Local tests for compactness with no consistency requirement on probe answers. -/
lemma simultaneous {E A D : Type} [MetricSpace E] {r : ℕ} (hr : 0 < r)
    {B : Set E} (cb : IsCompact B)
    (R : ℝ → A → E → Prop)
    (mono : ∀ {δ ε : ℝ}, δ ≤ ε → ∀ a z, R δ a z → R ε a z)
    (F : D → (Fin r → E) → ℝ) (cont : ∀ d, Continuous (F d))
    (init : ∀ (G : Finset A) (δ : ℝ), 0 < δ →
      ∃ z : ↥G → E, (∀ i, z i ∈ B ∧ R δ i.val (z i)) ∧
        ∀ d a, F d (z ∘ a) < δ) :
    ∃ K ⊆ B, IsCompact K ∧
      (∀ d (x : Fin r → E), (∀ i, x i ∈ K) → F d x ≤ 0) ∧
      ∀ (g : A) (W : Set E), IsOpen W → K ⊆ W →
        ∀ δ : ℝ, 0 < δ → ∃ z ∈ W, R δ g z := by
  classical
  let P (V : Set E) := ∀ (G : Finset A) (δ : ℝ), 0 < δ →
    ∃ z : ↥G → E, (∀ i, z i ∈ V ∧ R δ i.val (z i)) ∧
      ∀ d a, F d (z ∘ a) < δ
  have start : ∀ V, IsOpen V → B ⊆ V → P V := by
    intro V _ sub G δ hδ
    obtain ⟨z,hz,score⟩ := init G δ hδ
    exact ⟨z,fun i => ⟨sub (hz i).1,(hz i).2⟩,score⟩
  obtain ⟨K,sub,ck,persist,minimal⟩ := min_persistent P cb start
  refine ⟨K,sub,ck,?_,?_⟩
  · intro d x hx
    by_contra! positive
    let b := F d x / 2
    have bp : 0 < b := half_pos positive
    have ox : IsOpen {t | b < F d t} := isOpen_lt continuous_const (cont d)
    obtain ⟨ρ,rpos,near⟩ := isOpen_iff.mp ox x (half_lt_self positive)
    let U (i : Fin r) := ball (x i) ρ
    have fails (i : Fin r) : ∃ V, IsOpen V ∧ K \ U i ⊆ V ∧ ¬ P V := by
      have h := minimal (K \ U i) sdiff_subset (ck.diff isOpen_ball)
        (fun s => (s (hx i)).2 (mem_ball_self rpos))
      push Not at h
      exact h
    choose V ov outside bad using fails
    choose G ng using fun i => not_forall.mp (bad i)
    choose t nt using fun i => not_forall.mp (ng i)
    have tp (i) := (Classical.not_imp.mp (nt i)).1
    have refuse (i) := (Classical.not_imp.mp (nt i)).2
    let T := Finset.univ.biUnion G
    have un : (Finset.univ : Finset (Fin r)).Nonempty :=
      ⟨⟨0,hr⟩,Finset.mem_univ _⟩
    let δ := min b (Finset.univ.inf' un t)
    have dp : 0 < δ :=
      lt_min bp ((Finset.lt_inf'_iff un).mpr (fun i _ => tp i))
    have dt (i) : δ ≤ t i :=
      (min_le_right _ _).trans (Finset.inf'_le t (Finset.mem_univ i))
    let W := ⋂ i, U i ∪ V i
    have ow : IsOpen W := isOpen_iInter_of_finite fun i => isOpen_ball.union (ov i)
    have kw : K ⊆ W := by
      intro y hy
      apply mem_iInter.mpr
      intro i
      by_cases h : y ∈ U i
      · exact Or.inl h
      exact Or.inr (outside i ⟨hy,h⟩)
    obtain ⟨z,hz,score⟩ := persist W ow kw T δ dp
    have hit (i : Fin r) : ∃ g, z g ∈ U i := by
      by_contra! miss
      let embed (a : ↥(G i)) : ↥T :=
        ⟨a.val,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,a.property⟩⟩
      apply refuse i
      refine ⟨z ∘ embed,fun a => ?_,?_⟩
      · exact ⟨(mem_iInter.mp (hz (embed a)).1 i).resolve_left (miss _),
          mono (dt i) _ _ (hz (embed a)).2⟩
      · intro f a
        exact (score f (embed ∘ a)).trans_le (dt i)
    choose a ha using hit
    have close : z ∘ a ∈ ball x ρ := (dist_pi_lt_iff rpos).mpr ha
    exact (near close : b < F d (z ∘ a)).not_ge
      ((score d a).le.trans (min_le_left _ _))
  · intro g W ow kw δ pos
    obtain ⟨z,hz,_⟩ := persist W ow kw {g} δ pos
    exact ⟨_,hz ⟨g,Finset.mem_singleton_self _⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/87426c4824014bf83f37c88fcd81f1c0f5da11c4/reductions/wp-hodge-conjecture.R2.H3.R1.H2.R2.lean#L651-L665
-- Credit: @William7743. This is the continuity argument in projective_compact.
lemma lift_cont {n : ℕ} {z : Fin (n+1) → ℂ} (hz : ‖z‖ = 1) :
    ContinuousAt projPt z := by
  have ne : z ≠ 0 := fun h => by simp [h] at hz
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star).continuousAt (normSum_ne_zero' ne)

lemma unit_carrier {n : ℕ} {X : Set (HSpace n)} (cx : IsClosed X) :
    IsCompact (sphere (0 : Fin (n+1) → ℂ) 1 ∩ projPt ⁻¹' X) := by
  have onS : ContinuousOn projPt (sphere (0 : Fin (n+1) → ℂ) 1) := by
    intro z hz
    exact (lift_cont (by simpa only [mem_sphere, dist_zero_right] using hz)).continuousWithinAt
  exact (isCompact_sphere _ _).of_isClosed_subset
    (onS.preimage_isClosed_of_isClosed isClosed_sphere cx) inter_subset_left

lemma coord_below {n j e r : ℕ} (rank : H2)
    (p : Fin r → MvPolynomial (Fin (j+2)) ℂ) (pos : 0 < r)
    (li : LinearIndependent ℂ p) (hom : ∀ i, (p i).IsHomogeneous e)
    (T : Set (Fin (n+1) → ℂ))
    (zero : ∀ (u : Fin (j+2) ↪ Fin (n+1)) (a : Fin r → Fin (n+1) → ℂ),
      (∀ i, a i ∈ T) →
        ‖(Matrix.of fun i l => MvPolynomial.eval (a i ∘ u) (p l)).det‖ ≤ 0)
    (u : Fin (j+2) ↪ Fin (n+1)) :
    ∃ (d : ℕ) (q : MvPolynomial (Fin (j+2)) ℂ),
      q ≠ 0 ∧ q.IsHomogeneous d ∧ ∀ z ∈ T, MvPolynomial.eval (z ∘ u) q = 0 := by
  let S := (fun z : Fin (n+1) → ℂ => z ∘ u) '' T
  have h := rank j e r p pos li hom S
  obtain ⟨q,nq,hq,hv⟩ := h (by
    intro a ha
    choose z hz hza using fun i => (ha i : ∃ z ∈ T, z ∘ u = a i)
    have eq : a = fun i => z i ∘ u := funext (fun i => (hza i).symm)
    rw [eq]
    exact norm_le_zero_iff.mp (zero u z hz))
  exact ⟨e,q,nq,hq,fun z hz => hv _ ⟨z,hz,rfl⟩⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2.H1 := by
  intro search rank project extend n d X hx k j hk kj jd jk jn c ic sc zc per old φ cl nz
  obtain ⟨e,r,p,pos,li,hom,probes⟩ := search n d X hx k j hk kj jd jk jn c ic sc zc per old φ cl nz
  let A := {g : Chain (2*k) (HSpace n) →ₗ[ℚ] ℚ // ∀ a, IsCycle a → g a = 0}
  let R (δ : ℝ) (g : A) (y : Fin (n+1) → ℂ) :=
    ∃ s : Simplex (2*k) (HSpace n),
      s (_root_.stdSimplex.vertex 0) = projPt y ∧
      (∀ t, s t ∈ X ∧ dist (s t) (projPt y) < δ) ∧
      φ (Finsupp.single s 1) ≠ g.val (Finsupp.single s 1)
  let F (u : Fin (j+2) ↪ Fin (n+1)) (a : Fin r → Fin (n+1) → ℂ) :=
    ‖(Matrix.of fun i l => MvPolynomial.eval (a i ∘ u) (p l)).det‖
  have cm (u) : Continuous (F u) := by
    apply Continuous.norm
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i l
    exact (p l).continuous_eval.comp
      (continuous_pi fun t => (continuous_apply (u t)).comp (continuous_apply i))
  have more {δ η : ℝ} (le : δ ≤ η) (g y) : R δ g y → R η g y := by
    rintro ⟨s,hs,close,det⟩
    exact ⟨s,hs,fun t => ⟨(close t).1,(close t).2.trans_le le⟩,det⟩
  have cx := (projective_compact hx.1).isClosed
  obtain ⟨T,tx,ct,test,witness⟩ := simultaneous pos (unit_carrier cx) R more F cm (by
    intro G δ hδ
    obtain ⟨z,hz,small⟩ := probes G δ hδ
    refine ⟨z,fun a => ?_,small⟩
    obtain ⟨hu,s,first,near,diff⟩ := hz a
    refine ⟨⟨by simpa only [mem_sphere,dist_zero_right] using hu,?_⟩,
      s,first,near,diff⟩
    exact show projPt (z a) ∈ X from first ▸ (near (_root_.stdSimplex.vertex 0)).1)
  let K := projPt '' T
  have kx : K ⊆ X := by
    rintro _ ⟨z,hz,rfl⟩
    exact (tx hz).2
  have unit (z) (hz : z ∈ T) : ‖z‖ = 1 := by
    simpa only [mem_sphere,dist_zero_right] using (tx hz).1
  have ck : IsCompact K :=
    ct.image_of_continuousOn fun z hz => (lift_cont (unit z hz)).continuousWithinAt
  refine ⟨K,kx,ck,⟨K,kx,fun _ => K,fun _ => ⟨ck.isClosed,kx⟩,
    fun y hy => ⟨0,hy⟩,?_,?_⟩,?_⟩
  · intro i l _
    simp
  · intro _ L
    obtain ⟨b,q,nq,hq,van⟩ := project n j T (coord_below rank p pos li hom T test) L
    obtain ⟨f,hf,ef⟩ := pull L hq
    refine ⟨b,fun D hD _ => ⟨q,nq,hq,?_⟩⟩
    intro z hz
    obtain ⟨ne,hit⟩ := hD z hz
    obtain ⟨w,hw,eq⟩ := show projPt z ∈ K from (union_self K) ▸ hit
    rw [← ef]
    exact vanishes hf ne eq.symm ((ef w).trans (van w hw))
  · intro W ow kw
    by_contra! zero
    obtain ⟨g,hg,he⟩ := extend n (2*k) (X ∩ W) φ zero
    obtain ⟨δ,hδ,inW⟩ := ck.exists_thickening_subset_open ow kw
    let V := interior (projPt ⁻¹' thickening (δ/2) K)
    have tv : T ⊆ V := by
      intro y hy
      have here : projPt y ∈ thickening (δ/2) K :=
        mem_thickening_iff.mpr ⟨projPt y,⟨y,hy,rfl⟩,by rw [dist_self]; positivity⟩
      exact mem_interior_iff_mem_nhds.mpr ((lift_cont (unit y hy)).preimage_mem_nhds
        (isOpen_thickening.mem_nhds here))
    obtain ⟨y,hy,s,_,loc,diff⟩ := witness ⟨g,hg⟩ V isOpen_interior tv (δ/2) (by positivity)
    obtain ⟨x,hx,near⟩ := mem_thickening_iff.mp
      (show projPt y ∈ thickening (δ/2) K from (show y ∈ projPt ⁻¹' thickening (δ/2) K from interior_subset hy))
    apply diff
    apply he
    intro t
    refine ⟨(loc t).1,inW (mem_thickening_iff.mpr ⟨x,hx,?_⟩)⟩
    exact (dist_triangle _ (projPt y) _).trans_lt
      ((add_lt_add (loc t).2 near).trans_eq (add_halves δ))

end OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R2
