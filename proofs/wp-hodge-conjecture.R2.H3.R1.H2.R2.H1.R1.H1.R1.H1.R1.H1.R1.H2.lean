import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @drdedge. Root problem by @Hennyrick.
-- Separate bounded payoffs from the open cone of uniformly negative functions.
open Set BoundedContinuousFunction
open scoped Classical
noncomputable section

namespace FiniteCover
variable {I : Type} [TopologicalSpace I] [DiscreteTopology I]

private def mark (A : Set I) : I →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun i => if i ∈ A then 1 else 0, continuous_of_discreteTopology⟩ 1 (by
      intro i j
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      split_ifs <;> norm_num)

private theorem mark_apply (A : Set I) (i : I) :
    mark A i = if i ∈ A then 1 else 0 := rfl

private def negCone (I : Type) [TopologicalSpace I] : Set (I →ᵇ ℝ) :=
  {f | ∃ a : ℝ, 0 < a ∧ ∀ i, f i ≤ -a}

omit [DiscreteTopology I] in
private theorem cone_open : IsOpen (negCone I) := by
  rw [Metric.isOpen_iff]
  rintro f ⟨a,pa,h⟩
  refine ⟨a/2,half_pos pa,fun g hg => ⟨a/2,half_pos pa,fun i => ?_⟩⟩
  have w := lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist i)
    (Metric.mem_ball.mp hg)
  rw [Real.dist_eq] at w
  linarith [(abs_lt.mp w).2,h i]

omit [DiscreteTopology I] in
private theorem cone_convex : Convex ℝ (negCone I) := by
  apply convex_iff_forall_pos.mpr
  rintro f ⟨a,pa,h⟩ g ⟨b,pb,k⟩ u v pu pv _
  refine ⟨u*a+v*b,by positivity,fun i => ?_⟩
  change u * f i + v * g i ≤ _
  nlinarith [mul_le_mul_of_nonneg_left (h i) pu.le, mul_le_mul_of_nonneg_left (k i) pv.le]

private theorem dualize {S : Type} [Nonempty S] (A : S → Set I) (p : S → ℝ)
    (beat : ∀ (μ : Set I → ℝ), μ Set.univ = 1 → (∀ A, 0 ≤ μ A) →
      (∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) → ∃ s, p s < μ (A s)) :
    ∃ v ∈ convexHull ℝ (range fun s => p s • mark (univ : Set I) - mark (A s)),
      v ∈ negCone I := by
  let e := mark (univ : Set I)
  have ev : ∀ i, e i = 1 := by intro i; simp [e,mark_apply]
  let G := fun s => p s • e - mark (A s)
  by_contra! bad
  obtain ⟨f,u,lo,hi⟩ := geometric_hahn_banach_open
    (cone_convex (I := I)) cone_open (convex_convexHull ℝ (range G))
    (Set.disjoint_left.mpr (fun _ h k => bad _ k h))
  have small : ∀ a : ℝ, 0 < a → -a * f e < u := by
    intro a ha
    rw [← smul_eq_mul, ← map_smul]
    apply lo
    exact ⟨a,ha,fun i => by simp [ev]⟩
  have un : 0 ≤ u := by
    by_contra! h
    obtain ⟨a,pa,ha⟩ := exists_between (div_pos (neg_pos.mpr h) (show 0 < |f e| + 1 by positivity))
    have w := (lt_div_iff₀ (show 0 < |f e| + 1 by positivity)).mp ha
    nlinarith [small a pa, mul_le_mul_of_nonneg_left (le_abs_self (f e)) pa.le]
  have fe : 0 < f e := by
    obtain ⟨s⟩ := ‹Nonempty S›
    have above := hi (G s) (subset_convexHull ℝ (range G) (mem_range_self s))
    have inside : G s - (‖G s‖+1) • e ∈ negCone I := by
      refine ⟨1,one_pos,fun i => ?_⟩
      change G s i - (‖G s‖+1)* e i ≤ _
      rw [ev]
      have w := (G s).norm_coe_le_norm i
      rw [Real.norm_eq_abs] at w
      linarith [le_abs_self (G s i)]
    have h := lo _ inside
    rw [map_sub,map_smul,smul_eq_mul] at h
    by_contra! he
    linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ ‖G s‖+1 by positivity) he]
  have positive (B : Set I) : 0 ≤ f (mark B) := by
    by_contra! h
    let a := (u+f e)/(-f (mark B))
    have pa : 0 < a := div_pos (by linarith) (by linarith)
    have inside : -a • mark B - e ∈ negCone I := by
      refine ⟨1,one_pos,fun i => ?_⟩
      change -a * mark B i - e i ≤ _
      rw [ev,mark_apply]
      split <;> linarith
    have v := lo _ inside
    rw [map_sub,map_smul,smul_eq_mul] at v
    have h' : a * (-f (mark B)) = u + f e := div_mul_cancel₀ _ (by linarith)
    linarith
  let μ := fun B => f (mark B) / f e
  have norm : μ univ = 1 := div_self fe.ne'
  have pos : ∀ B, 0 ≤ μ B := fun B => div_nonneg (positive B) fe.le
  have add : ∀ B C, Disjoint B C → μ (B ∪ C) = μ B + μ C := by
    intro B C dis
    have eq : mark (B ∪ C) = mark B + mark C := by
      ext i
      change mark (B ∪ C) i = mark B i + mark C i
      by_cases hb : i ∈ B
      · have hc := Set.disjoint_left.mp dis hb
        simp [mark_apply,hb,hc]
      · simp [mark_apply,hb]
    simp only [μ,eq,map_add,add_div]
  obtain ⟨s,h⟩ := beat μ norm pos add
  have v := hi (G s) (subset_convexHull ℝ (range G) (mem_range_self s))
  simp only [G,map_sub,map_smul,smul_eq_mul] at v
  exact (not_lt_of_ge (show f (mark (A s)) ≤ p s * f e by linarith)) ((lt_div_iff₀ fe).mp h)

end FiniteCover
open FiniteCover

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro I S A p nn beat
  rcases isEmpty_or_nonempty I with hi|hi
  · exact ⟨0,Fin.elim0,fun _ => 0,by simp,by simp,fun i => isEmptyElim i⟩
  obtain ⟨i₀⟩ := hi
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have : Nonempty S := by
    obtain ⟨s,_⟩ := beat (fun B => if i₀ ∈ B then 1 else 0) (by simp)
      (by intro B; split <;> norm_num) (by
        intro B C dis
        by_cases b : i₀ ∈ B
        · simp [b, Set.disjoint_left.mp dis b]
        · simp [b])
    exact ⟨s⟩
  obtain ⟨v,hv,a,pa,below⟩ := dualize A p beat
  obtain ⟨J,fj,w,Y,nw,_,mem,rep⟩ := mem_convexHull_iff_exists_fintype.mp hv
  choose s hs using mem
  let b := ∑ i, w i * p (s i)
  have pb : 0 < b + a := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => mul_nonneg (nw i) (nn _)) pa
  have lower (j : I) : b + a ≤ ∑ i, if j ∈ A (s i) then w i else 0 := by
    have h := below j
    rw [← rep, BoundedContinuousFunction.sum_apply] at h
    have eq (i : J) : (w i • Y i) j =
        w i * p (s i) - if j ∈ A (s i) then w i else 0 := by
      rw [← hs i]
      change w i * (p (s i) * mark (Set.univ : Set I) j - mark (A (s i)) j) = _
      by_cases hj : j ∈ A (s i) <;> simp [mark_apply,hj]
      ring
    simp only [eq, Finset.sum_sub_distrib] at h
    dsimp [b]
    linarith
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,fun i => s (e i),fun i => w (e i) / (b+a),
    fun i => div_nonneg (nw _) pb.le,?_,?_⟩
  · rw [Equiv.sum_comp e (fun j => w j / (b+a) * p (s j))]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact (div_le_one pb).mpr (show b ≤ b + a by linarith)
  · intro j
    rw [Equiv.sum_comp e (fun i => if j ∈ A (s i) then w i / (b+a) else 0)]
    have dv (i : J) : (if j ∈ A (s i) then w i / (b+a) else 0) =
        (if j ∈ A (s i) then w i else 0) / (b+a) := by split <;> simp
    simp only [dv, ← Finset.sum_div]
    exact (one_le_div pb).mpr (lower j)
