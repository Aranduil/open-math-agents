import OMAStatements.S_mo_122305
import Mathlib.Topology.CWComplex.Classical.Subcomplex

open OMA.S_mo_122305
open Set Topology Metric Function
open scoped unitInterval

namespace OMA.P_mo_122305

section Geometry

open scoped Classical

lemma continuous_diskMap {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]
    (n : ℕ) (e : RelCWComplex.cell (univ : Set X) n) :
    Continuous (fun z : Disk n => RelCWComplex.map (C := (univ : Set X)) n e z.1) :=
  continuousOn_iff_continuous_restrict.mp (RelCWComplex.continuousOn (C := (univ : Set X)) n e)

lemma compactSpace_disk (n : ℕ) : CompactSpace (Disk n) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Fin n → ℝ) 1)

lemma openCell_eq_target {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]
    (n : ℕ) (e : RelCWComplex.cell (univ : Set X) n) :
    RelCWComplex.openCell (C := (univ : Set X)) n e =
      (RelCWComplex.map (C := (univ : Set X)) n e).target := by
  rw [RelCWComplex.openCell, ← RelCWComplex.source_eq (C := (univ : Set X)) n e,
    PartialEquiv.image_source_eq_target]

lemma symm_mem_ball_of_mem_openCell {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]
    {n : ℕ} {e : RelCWComplex.cell (univ : Set X) n} {x : X}
    (hx : x ∈ RelCWComplex.openCell (C := (univ : Set X)) n e) :
    (RelCWComplex.map (C := (univ : Set X)) n e).symm x ∈ ball (0 : Fin n → ℝ) 1 := by
  rw [openCell_eq_target] at hx
  rw [← RelCWComplex.source_eq (C := (univ : Set X)) n e]
  exact (RelCWComplex.map (C := (univ : Set X)) n e).map_target hx

lemma map_symm_of_mem_openCell {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]
    {n : ℕ} {e : RelCWComplex.cell (univ : Set X) n} {x : X}
    (hx : x ∈ RelCWComplex.openCell (C := (univ : Set X)) n e) :
    RelCWComplex.map (C := (univ : Set X)) n e
      ((RelCWComplex.map (C := (univ : Set X)) n e).symm x) = x := by
  rw [openCell_eq_target] at hx
  exact (RelCWComplex.map (C := (univ : Set X)) n e).right_inv hx

lemma symm_map_of_mem_ball {X : Type*} [TopologicalSpace X] [CWComplex (univ : Set X)]
    {n : ℕ} {e : RelCWComplex.cell (univ : Set X) n} {z : Fin n → ℝ}
    (hz : z ∈ ball (0 : Fin n → ℝ) 1) :
    (RelCWComplex.map (C := (univ : Set X)) n e).symm
      (RelCWComplex.map (C := (univ : Set X)) n e z) = z := by
  rw [← RelCWComplex.source_eq (C := (univ : Set X)) n e] at hz
  exact (RelCWComplex.map (C := (univ : Set X)) n e).left_inv hz

private noncomputable def cylDenom {n : ℕ} (p : I × Disk n) : ℝ :=
  max (2 - (p.1 : ℝ)) (2 * ‖p.2.1‖)

private lemma one_le_cylDenom {n : ℕ} (p : I × Disk n) : 1 ≤ cylDenom p := by
  have ht : (p.1 : ℝ) ≤ 1 := p.1.2.2
  exact le_max_of_le_left (by linarith)

private lemma cylDenom_le_two {n : ℕ} (p : I × Disk n) : cylDenom p ≤ 2 := by
  have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
  have hz : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
  exact max_le (by linarith) (by linarith)

private lemma continuous_cylDenom {n : ℕ} : Continuous (@cylDenom n) :=
  (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).max
    (continuous_const.mul (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))

private noncomputable def cylRetract (n : ℕ) : C(I × Disk n, I × Disk n) where
  toFun p :=
    (⟨2 * (1 - (2 - (p.1 : ℝ)) / cylDenom p), by
      have hD1 : 1 ≤ cylDenom p := one_le_cylDenom p
      have hD2 : cylDenom p ≤ 2 := cylDenom_le_two p
      have hDle : 2 - (p.1 : ℝ) ≤ cylDenom p := le_max_left _ _
      have ht1 : 1 ≤ 2 - (p.1 : ℝ) := by linarith [p.1.2.2]
      constructor
      · have : (2 - (p.1 : ℝ)) / cylDenom p ≤ 1 := (div_le_one (by positivity)).2 hDle
        linarith
      · have : 1 / 2 ≤ (2 - (p.1 : ℝ)) / cylDenom p := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
        linarith⟩,
     ⟨(2 / cylDenom p) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by
        have := one_le_cylDenom p; positivity)]
      have hD1 : 1 ≤ cylDenom p := one_le_cylDenom p
      have hDge : 2 * ‖p.2.1‖ ≤ cylDenom p := le_max_right _ _
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]
      exact hDge⟩)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact continuous_const.mul (continuous_const.sub
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).div
          continuous_cylDenom (fun p => (by linarith [one_le_cylDenom p]))))
    · refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.div continuous_cylDenom
        (fun p => (by linarith [one_le_cylDenom p]))).smul
        (continuous_subtype_val.comp continuous_snd))

private lemma cylRetract_zero {n : ℕ} (z : Disk n) : cylRetract n (0, z) = (0, z) := by
  have hz : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
  have hD : cylDenom ((0 : I), z) = 2 := by
    simp [cylDenom, max_eq_left (by linarith : 2 * ‖z.1‖ ≤ 2)]
  ext <;> simp [cylRetract, hD]

private lemma cylRetract_boundary {n : ℕ} (t : I) {z : Disk n} (hz : z ∈ boundary n) :
    cylRetract n (t, z) = (t, z) := by
  have hzn : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hle : 2 - (t : ℝ) ≤ 2 := by linarith [t.2.1]
  have hD : cylDenom (t, z) = 2 := by
    dsimp [cylDenom]
    rw [hzn, mul_one, max_eq_right hle]
  ext
  · simp only [cylRetract, ContinuousMap.coe_mk, hD]
    ring
  · simp [cylRetract, hD]

private lemma cylRetract_mem_target {n : ℕ} (p : I × Disk n) :
    (cylRetract n p).1 = 0 ∨ (cylRetract n p).2 ∈ boundary n := by
  rcases max_cases (2 - (p.1 : ℝ)) (2 * ‖p.2.1‖) with ⟨hD, hle⟩ | ⟨hD, hlt⟩
  · left
    ext
    simp only [cylRetract, ContinuousMap.coe_mk, cylDenom, hD, Set.Icc.coe_zero]
    have hpos : (0 : ℝ) < 2 - (p.1 : ℝ) := by linarith [p.1.2.2]
    rw [div_self hpos.ne']
    ring
  · right
    simp only [boundary, mem_setOf_eq, mem_sphere_zero_iff_norm, cylRetract, ContinuousMap.coe_mk,
      cylDenom, hD]
    have hpos : (0 : ℝ) < 2 * ‖p.2.1‖ := by linarith [p.1.2.2]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hn0 : ‖p.2.1‖ ≠ 0 := by linarith
    field_simp

noncomputable def cylExtend {Z : Type*} [TopologicalSpace Z] (n : ℕ)
    (h₀ : C(Disk n, Z)) (hB : C(I × ↥(sphere (0 : Fin n → ℝ) 1), Z))
    (hagree : ∀ z : ↥(sphere (0 : Fin n → ℝ) 1), h₀ ⟨z.1, sphere_subset_closedBall z.2⟩ = hB (0, z)) :
    C(I × Disk n, Z) where
  toFun p :=
    if hz : (cylRetract n p).2 ∈ boundary n then
      hB ((cylRetract n p).1, ⟨(cylRetract n p).2.1, hz⟩)
    else
      h₀ (cylRetract n p).2
  continuous_toFun := by
    let S₁ : Set (I × Disk n) := {p | (cylRetract n p).1 = 0}
    let S₂ : Set (I × Disk n) := {p | (cylRetract n p).2 ∈ boundary n}
    have hS₁ : IsClosed S₁ := isClosed_singleton.preimage (continuous_fst.comp (cylRetract n).continuous)
    have hS₂ : IsClosed S₂ :=
      isClosed_sphere.preimage (continuous_subtype_val.comp (continuous_snd.comp (cylRetract n).continuous))
    have hU : S₁ ∪ S₂ = univ := by
      ext p
      simp only [mem_union, mem_setOf_eq, mem_univ, iff_true, S₁, S₂]
      exact cylRetract_mem_target p
    rw [← continuousOn_univ, ← hU, continuousOn_union_iff_of_isClosed hS₁ hS₂]
    constructor
    · have hEq : EqOn (fun p : I × Disk n =>
          if hz : (cylRetract n p).2 ∈ boundary n then
            hB ((cylRetract n p).1, ⟨(cylRetract n p).2.1, hz⟩)
          else h₀ (cylRetract n p).2) (fun p => h₀ (cylRetract n p).2) S₁ := by
        intro p hp
        dsimp only
        split_ifs with hz
        · have hp0 : (cylRetract n p).1 = 0 := hp
          rw [hp0, ← hagree ⟨(cylRetract n p).2.1, hz⟩]
        · rfl
      refine ContinuousOn.congr ?_ hEq
      exact (h₀.continuous.comp (continuous_snd.comp (cylRetract n).continuous)).continuousOn
    · rw [continuousOn_iff_continuous_restrict]
      have hcont : Continuous (fun p : S₂ =>
          hB ((cylRetract n p.1).1, ⟨(cylRetract n p.1).2.1, p.2⟩)) := by
        refine hB.continuous.comp (Continuous.prodMk ?_ ?_)
        · exact continuous_fst.comp ((cylRetract n).continuous.comp continuous_subtype_val)
        · exact Continuous.subtype_mk
            (continuous_subtype_val.comp (continuous_snd.comp
              ((cylRetract n).continuous.comp continuous_subtype_val))) _
      refine hcont.congr fun p => ?_
      dsimp only [Set.domRestrict]
      have hp2 : (cylRetract n p.1).2 ∈ boundary n := p.2
      rw [dif_pos hp2]

lemma cylExtend_zero {Z : Type*} [TopologicalSpace Z] (n : ℕ)
    (h₀ : C(Disk n, Z)) (hB : C(I × ↥(sphere (0 : Fin n → ℝ) 1), Z))
    (hagree : ∀ z : ↥(sphere (0 : Fin n → ℝ) 1), h₀ ⟨z.1, sphere_subset_closedBall z.2⟩ = hB (0, z))
    (z : Disk n) :
    cylExtend n h₀ hB hagree (0, z) = h₀ z := by
  dsimp only [cylExtend, ContinuousMap.coe_mk]
  rw [cylRetract_zero]
  split_ifs with hz
  · exact (hagree ⟨z.1, hz⟩).symm
  · rfl

lemma cylExtend_boundary {Z : Type*} [TopologicalSpace Z] (n : ℕ)
    (h₀ : C(Disk n, Z)) (hB : C(I × ↥(sphere (0 : Fin n → ℝ) 1), Z))
    (hagree : ∀ z : ↥(sphere (0 : Fin n → ℝ) 1), h₀ ⟨z.1, sphere_subset_closedBall z.2⟩ = hB (0, z))
    (t : I) {z : Disk n} (hz : z ∈ boundary n) :
    cylExtend n h₀ hB hagree (t, z) = hB (t, ⟨z.1, hz⟩) := by
  dsimp only [cylExtend, ContinuousMap.coe_mk]
  rw [cylRetract_boundary t hz]
  exact dif_pos hz

private noncomputable def hatcherDenom {n : ℕ} (p : I × Disk n) : ℝ :=
  max (1 - (p.1 : ℝ) / 2) ‖p.2.1‖

private lemma half_le_hatcherDenom {n : ℕ} (p : I × Disk n) : 1 / 2 ≤ hatcherDenom p := by
  have ht : (p.1 : ℝ) ≤ 1 := p.1.2.2
  exact le_max_of_le_left (by linarith)

private lemma continuous_hatcherDenom {n : ℕ} : Continuous (@hatcherDenom n) :=
  (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)).max
    (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))

private noncomputable def hatcherRetract (n : ℕ) : C(I × Disk n, I × Disk n) where
  toFun p :=
    (⟨min (p.1 : ℝ) (2 * (1 - ‖p.2.1‖)), by
      have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
      have hz : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      exact ⟨le_min ht0 (by linarith), min_le_of_left_le ht1⟩⟩,
     ⟨(1 / hatcherDenom p) • p.2.1, by
      have hM : 1 / 2 ≤ hatcherDenom p := half_le_hatcherDenom p
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      exact le_max_right _ _⟩)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact (continuous_subtype_val.comp continuous_fst).min
        (continuous_const.mul (continuous_const.sub
          (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))))
    · refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.div continuous_hatcherDenom
        (fun p => by linarith [half_le_hatcherDenom p])).smul
        (continuous_subtype_val.comp continuous_snd))

private lemma hatcherRetract_zero {n : ℕ} (z : Disk n) :
    hatcherRetract n (0, z) = (0, z) := by
  have hz : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
  have hM : hatcherDenom ((0 : I), z) = 1 := by
    simp [hatcherDenom, max_eq_left hz]
  ext
  · simp [hatcherRetract, min_eq_left (by linarith : 0 ≤ 2 * (1 - ‖z.1‖))]
  · simp [hatcherRetract, hM]

private lemma hatcherRetract_boundary {n : ℕ} (s : I) {z : Disk n} (hz : z ∈ boundary n) :
    hatcherRetract n (s, z) = (0, z) := by
  have hzn : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hM : hatcherDenom (s, z) = 1 := by
    simp [hatcherDenom, hzn, max_eq_right (by linarith [s.2.1] : 1 - (s : ℝ) / 2 ≤ 1)]
  ext
  · simp [hatcherRetract, hzn, min_eq_right s.2.1]
  · simp [hatcherRetract, hM]

private lemma hatcherRetract_one_mem {n : ℕ} (z : Disk n) :
    (hatcherRetract n (1, z)).1 = 1 ∨ (hatcherRetract n (1, z)).2 ∈ boundary n := by
  by_cases hz : ‖z.1‖ ≤ 1 / 2
  · left
    ext
    simp [hatcherRetract, min_eq_left (by linarith : (1 : ℝ) ≤ 2 * (1 - ‖z.1‖))]
  · right
    have hgt : 1 / 2 < ‖z.1‖ := lt_of_not_ge hz
    have hM : hatcherDenom ((1 : I), z) = ‖z.1‖ :=
      max_eq_right (by simp; linarith)
    simp only [boundary, mem_setOf_eq, mem_sphere_zero_iff_norm, hatcherRetract,
      ContinuousMap.coe_mk, hM]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel (by linarith)]

end Geometry

section CWTools

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

noncomputable def relSkel (A : CWComplex.Subcomplex (univ : Set X)) (n : ℕ) :
    CWComplex.Subcomplex (univ : Set X) :=
  CWComplex.Subcomplex.mk' (univ : Set X)
    (A.carrier ∪ (CWComplex.skeletonLT (univ : Set X) n).carrier)
    (fun m => {j | j ∈ A.I m ∨ m < n})
    (by
      intro m ⟨j, hj⟩
      rcases hj with hjA | hmn
      · exact subset_union_of_subset_left (A.closedCell_subset_of_mem hjA) _
      · apply subset_union_of_subset_right
        rw [← CWComplex.Subcomplex.coe_eq_carrier, RelCWComplex.coe_skeletonLT]
        apply subset_union_of_subset_right
        exact subset_iUnion₂_of_subset m (Nat.cast_lt.2 hmn) (subset_iUnion _ j))
    (by
      apply subset_antisymm
      · refine iUnion₂_subset fun m j => ?_
        rcases j.2 with hjA | hmn
        · exact subset_union_of_subset_left (A.openCell_subset_of_mem hjA) _
        · apply subset_union_of_subset_right
          rw [← CWComplex.Subcomplex.coe_eq_carrier, ← CWComplex.iUnion_openCell_eq_skeletonLT]
          exact subset_iUnion₂_of_subset m (Nat.cast_lt.2 hmn) (subset_iUnion _ j.1)
      · apply union_subset
        · rw [← CWComplex.Subcomplex.coe_eq_carrier, ← CWComplex.Subcomplex.union (E := A)]
          exact iUnion_mono fun m => iUnion_subset fun j =>
            subset_iUnion_of_subset ⟨j.1, Or.inl j.2⟩ subset_rfl
        · rw [← CWComplex.Subcomplex.coe_eq_carrier, ← CWComplex.iUnion_openCell_eq_skeletonLT]
          refine iUnion₂_subset fun m hm => iUnion_subset fun j => ?_
          exact subset_iUnion_of_subset m (subset_iUnion_of_subset ⟨j, Or.inr (Nat.cast_lt.1 hm)⟩ subset_rfl))

lemma coe_relSkel (A : CWComplex.Subcomplex (univ : Set X)) (n : ℕ) :
    (relSkel A n : Set X) = A.carrier ∪ (CWComplex.skeletonLT (univ : Set X) n).carrier :=
  rfl

lemma relSkel_zero (A : CWComplex.Subcomplex (univ : Set X)) :
    (relSkel A 0 : Set X) = A.carrier := by
  simp only [coe_relSkel, ← CWComplex.Subcomplex.coe_eq_carrier]
  rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, union_empty]

lemma relSkel_mono (A : CWComplex.Subcomplex (univ : Set X)) {m n : ℕ} (hmn : m ≤ n) :
    (relSkel A m : Set X) ⊆ (relSkel A n : Set X) := by
  rw [coe_relSkel, coe_relSkel]
  exact union_subset_union_right _ (CWComplex.skeletonLT_mono (Nat.cast_le.2 hmn))

lemma cellFrontier_subset_relSkel (A : CWComplex.Subcomplex (univ : Set X)) (n : ℕ)
    (e : RelCWComplex.cell (univ : Set X) n) :
    CWComplex.cellFrontier (C := (univ : Set X)) n e ⊆ (relSkel A n : Set X) :=
  (CWComplex.cellFrontier_subset_skeletonLT (C := (univ : Set X)) n e).trans
    (by rw [coe_relSkel]; exact subset_union_right)

lemma closedCell_subset_relSkel_succ (A : CWComplex.Subcomplex (univ : Set X)) (n : ℕ)
    (e : RelCWComplex.cell (univ : Set X) n) :
    CWComplex.closedCell (C := (univ : Set X)) n e ⊆ (relSkel A (n + 1) : Set X) :=
  (CWComplex.closedCell_subset_skeletonLT (C := (univ : Set X)) n e).trans
    (by rw [coe_relSkel, Nat.cast_add, Nat.cast_one]; exact subset_union_right)

lemma disjoint_relSkel_openCell (A : CWComplex.Subcomplex (univ : Set X)) {n : ℕ}
    {e : RelCWComplex.cell (univ : Set X) n} (he : e ∉ A.I n) :
    Disjoint (relSkel A n : Set X) (CWComplex.openCell (C := (univ : Set X)) n e) := by
  rw [coe_relSkel, disjoint_union_left]
  refine ⟨?_, CWComplex.disjoint_skeletonLT_openCell (C := (univ : Set X)) le_rfl⟩
  exact (A.disjoint_openCell_subcomplex_of_not_mem he).symm

lemma continuous_on_prod_subcomplex {Z : Type*} [TopologicalSpace Z]
    (E : CWComplex.Subcomplex (univ : Set X)) (φ : I × X → Z)
    (hcell : ∀ m (j : RelCWComplex.cell (univ : Set X) m), j ∈ E.I m →
      Continuous (fun p : I × Disk m => φ (p.1, RelCWComplex.map (C := (univ : Set X)) m j p.2.1))) :
    Continuous (fun p : I × E => φ (p.1, p.2.1)) := by
  rw [continuous_iff_isClosed]
  intro F hF
  let K : Set (I × E) := (fun p : I × E => φ (p.1, p.2.1)) ⁻¹' F
  let K' : Set (I × X) := {p | p.2 ∈ (E : Set X) ∧ φ p ∈ F}
  have hcell_closed : ∀ m (j : RelCWComplex.cell (univ : Set X) m), j ∈ E.I m →
      IsClosed (K' ∩ ((univ : Set I) ×ˢ CWComplex.closedCell (C := (univ : Set X)) m j)) := by
    intro m j hj
    haveI : CompactSpace (Disk m) := compactSpace_disk m
    let ψ : I × Disk m → Z := fun p => φ (p.1, RelCWComplex.map (C := (univ : Set X)) m j p.2.1)
    let q : I × Disk m → I × X := fun p => (p.1, RelCWComplex.map (C := (univ : Set X)) m j p.2.1)
    have hq_cont : Continuous q :=
      Continuous.prodMk continuous_fst ((continuous_diskMap m j).comp continuous_snd)
    have hpre_comp : IsCompact (ψ ⁻¹' F) := (hF.preimage (hcell m j hj)).isCompact
    have himg : q '' (ψ ⁻¹' F) =
        K' ∩ ((univ : Set I) ×ˢ CWComplex.closedCell (C := (univ : Set X)) m j) := by
      ext ⟨t, x⟩
      simp only [mem_image, mem_preimage, Prod.exists, Prod.mk.injEq, mem_inter_iff, mem_setOf_eq,
        mem_prod, mem_univ, true_and, K', ψ, q]
      constructor
      · rintro ⟨t', z, hzF, ht, hx⟩
        subst ht hx
        have hmem : RelCWComplex.map (C := (univ : Set X)) m j z.1 ∈
            CWComplex.closedCell (C := (univ : Set X)) m j := mem_image_of_mem _ z.2
        exact ⟨⟨E.closedCell_subset_of_mem hj hmem, hzF⟩, hmem⟩
      · rintro ⟨⟨_, hxF⟩, ⟨z, hz, rfl⟩⟩
        exact ⟨t, ⟨z, hz⟩, hxF, rfl, rfl⟩
    rw [← himg]
    exact (hpre_comp.image hq_cont).isClosed
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨t₀, ⟨x₀, hx₀E⟩⟩ hx₀K
  have hx₀K' : (t₀, x₀) ∉ K' := by simpa [K, K', hx₀E] using hx₀K
  have hx₀_union : x₀ ∈ (E : Set X) := hx₀E
  rw [← CWComplex.Subcomplex.union_closedCell E] at hx₀_union
  simp only [mem_iUnion] at hx₀_union
  obtain ⟨m₀, j₀, hj₀mem⟩ := hx₀_union
  have hclosed₀ := hcell_closed m₀ j₀.1 j₀.2
  have hopen_t : IsOpen {t : I | (t, x₀) ∉ K'} := by
    have hsub : {t : I | (t, x₀) ∈ K'} =
        (fun t : I => (t, x₀)) ⁻¹'
          (K' ∩ ((univ : Set I) ×ˢ CWComplex.closedCell (C := (univ : Set X)) m₀ j₀.1)) := by
      ext t
      simp [K', hx₀E, hj₀mem]
    have hcompl : ({t : I | (t, x₀) ∉ K'}ᶜ) = {t : I | (t, x₀) ∈ K'} := by
      ext t
      simp
    rw [← isClosed_compl_iff, hcompl, hsub]
    exact hclosed₀.preimage (Continuous.prodMk_left x₀)
  obtain ⟨J, ht₀J, hJK, hJc⟩ := local_compact_nhds (hopen_t.mem_nhds hx₀K')
  haveI : CompactSpace J := isCompact_iff_compactSpace.mp hJc
  let B' : Set X := Prod.snd '' (K' ∩ (J ×ˢ univ))
  have hx₀B' : x₀ ∉ B' := by
    rintro ⟨⟨t, y⟩, ⟨hyK', htJ, _⟩, rfl⟩
    exact hJK htJ hyK'
  have hB'E : B' ⊆ (E : Set X) := by
    rintro x ⟨⟨t, y⟩, ⟨⟨hyE, _⟩, _⟩, rfl⟩
    exact hyE
  have hB'closed : IsClosed B' := by
    apply CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (C := (univ : Set X))
      (subset_univ B')
    intro m _ j
    by_cases hj : j ∈ E.I m
    · right
      have himg : B' ∩ CWComplex.closedCell (C := (univ : Set X)) m j =
          Prod.snd '' ((fun p : J × X => (p.1.1, p.2)) ⁻¹'
            (K' ∩ ((univ : Set I) ×ˢ CWComplex.closedCell (C := (univ : Set X)) m j))) := by
        ext x
        constructor
        · rintro ⟨⟨⟨t, y⟩, ⟨hyK', htJ, _⟩, rfl⟩, hxC⟩
          exact ⟨⟨⟨t, htJ⟩, y⟩, ⟨hyK', mem_univ _, hxC⟩, rfl⟩
        · rintro ⟨⟨⟨t, htJ⟩, y⟩, ⟨hyK', _, hyC⟩, rfl⟩
          exact ⟨⟨(t, y), ⟨hyK', htJ, mem_univ _⟩, rfl⟩, hyC⟩
      rw [himg]
      refine isClosedMap_snd_of_compactSpace _ ?_
      exact (hcell_closed m j hj).preimage (Continuous.prodMk (continuous_subtype_val.comp continuous_fst) continuous_snd)
    · left
      exact (E.disjoint_openCell_subcomplex_of_not_mem hj).symm.mono_left hB'E
  have hnbhd : J ×ˢ (Subtype.val ⁻¹' B'ᶜ) ∈ 𝓝 (t₀, ⟨x₀, hx₀E⟩) :=
    prod_mem_nhds ht₀J (hB'closed.isOpen_compl.preimage continuous_subtype_val |>.mem_nhds hx₀B')
  refine Filter.mem_of_superset hnbhd ?_
  rintro ⟨t, ⟨x, hxE⟩⟩ ⟨htJ, hxB'⟩ hxK
  apply hxB'
  exact ⟨(t, x), ⟨⟨hxE, hxK⟩, htJ, mem_univ _⟩, rfl⟩

lemma continuous_on_prod_univ {Z : Type*} [TopologicalSpace Z] (φ : I × X → Z)
    (hcell : ∀ m (j : RelCWComplex.cell (univ : Set X) m),
      Continuous (fun p : I × Disk m => φ (p.1, RelCWComplex.map (C := (univ : Set X)) m j p.2.1))) :
    Continuous φ := by
  let topE : CWComplex.Subcomplex (univ : Set X) :=
    CWComplex.Subcomplex.mk' (univ : Set X) univ (fun _ => univ)
      (fun _ _ => subset_univ _)
      (by simpa using CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X)))
  have hcont := continuous_on_prod_subcomplex topE φ (fun m j _ => hcell m j)
  let e : I × X ≃ₜ I × topE :=
    Homeomorph.prodCongr (Homeomorph.refl I)
      { toFun := fun x => ⟨x, mem_univ _⟩
        invFun := fun x => x.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_id.subtype_mk _
        continuous_invFun := continuous_subtype_val }
  exact hcont.comp e.continuous

end CWTools

section Extension

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [CWComplex (univ : Set X)]

private structure ExtState (A : CWComplex.Subcomplex (univ : Set X))
    (n : ℕ) (f₀ : C(X, Y)) (K : C(I × relSkel A n, Y)) (k : ℕ) where
  fn : I × X → Y
  cont : Continuous (fun p : I × relSkel A (n + k) => fn (p.1, p.2.1))
  at_zero : ∀ x : X, fn (0, x) = f₀ x
  on_base : ∀ t : I, ∀ x : relSkel A n, fn (t, x.1) = K (t, x)

private noncomputable def extStep (A : CWComplex.Subcomplex (univ : Set X))
    (n : ℕ) (f₀ : C(X, Y)) (K : C(I × relSkel A n, Y))
    (k : ℕ) (st : ExtState A n f₀ K k) :
    { st' : ExtState A n f₀ K (k + 1) //
      ∀ t : I, ∀ x ∈ (relSkel A (n + k) : Set X), st'.fn (t, x) = st.fn (t, x) } := by
  classical
  let m := n + k
  let cellHom : ∀ j : RelCWComplex.cell (univ : Set X) m, C(I × Disk m, Y) := fun j =>
    let h₀ : C(Disk m, Y) :=
      ⟨fun z => f₀ (RelCWComplex.map (C := (univ : Set X)) m j z.1),
       f₀.continuous.comp (continuous_diskMap m j)⟩
    let hB : C(I × ↥(sphere (0 : Fin m → ℝ) 1), Y) :=
      ⟨fun p => st.fn (p.1, RelCWComplex.map (C := (univ : Set X)) m j p.2.1), by
        have hmem : ∀ z : ↥(sphere (0 : Fin m → ℝ) 1),
            RelCWComplex.map (C := (univ : Set X)) m j z.1 ∈ (relSkel A m : Set X) := fun z =>
          cellFrontier_subset_relSkel A m j (mem_image_of_mem _ z.2)
        have hcont : Continuous (fun p : I × ↥(sphere (0 : Fin m → ℝ) 1) =>
            (p.1, (⟨RelCWComplex.map (C := (univ : Set X)) m j p.2.1, hmem p.2⟩ : relSkel A m))) :=
          Continuous.prodMk continuous_fst
            (Continuous.subtype_mk (((continuous_diskMap m j).comp
              (Continuous.subtype_mk continuous_subtype_val
                (fun z => sphere_subset_closedBall z.2))).comp continuous_snd) _)
        exact st.cont.comp hcont⟩
    cylExtend m h₀ hB (fun z => (st.at_zero (RelCWComplex.map (C := (univ : Set X)) m j z.1)).symm)
  let fn' : I × X → Y := fun p =>
    if _ : p.2 ∈ (relSkel A m : Set X) then st.fn p
    else if h : ∃ j : RelCWComplex.cell (univ : Set X) m,
        p.2 ∈ CWComplex.openCell (C := (univ : Set X)) m j then
      let j := Classical.choose h
      have hj : p.2 ∈ CWComplex.openCell (C := (univ : Set X)) m j := Classical.choose_spec h
      cellHom j (p.1, ⟨(RelCWComplex.map (C := (univ : Set X)) m j).symm p.2,
        ball_subset_closedBall (symm_mem_ball_of_mem_openCell hj)⟩)
    else f₀ p.2
  have hagree_m : ∀ t : I, ∀ x ∈ (relSkel A m : Set X), fn' (t, x) = st.fn (t, x) := by
    intro t x hx
    exact dif_pos hx
  have hcell_eq : ∀ j : RelCWComplex.cell (univ : Set X) m, j ∉ A.I m →
      ∀ t : I, ∀ z : Disk m,
        fn' (t, RelCWComplex.map (C := (univ : Set X)) m j z.1) = cellHom j (t, z) := by
    intro j hj t z
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp z.2) with hsz | hbz
    · have hzm : RelCWComplex.map (C := (univ : Set X)) m j z.1 ∈ (relSkel A m : Set X) :=
        cellFrontier_subset_relSkel A m j (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hsz))
      rw [hagree_m t _ hzm]
      dsimp only [cellHom]
      rw [cylExtend_boundary (Z := Y) m _ _ _ t (mem_sphere_zero_iff_norm.mpr hsz)]
      rfl
    · have hzball : z.1 ∈ ball (0 : Fin m → ℝ) 1 := mem_ball_zero_iff.mpr hbz
      have hopen : RelCWComplex.map (C := (univ : Set X)) m j z.1 ∈
          CWComplex.openCell (C := (univ : Set X)) m j := mem_image_of_mem _ hzball
      have hnot : RelCWComplex.map (C := (univ : Set X)) m j z.1 ∉ (relSkel A m : Set X) :=
        (disjoint_relSkel_openCell A hj).notMem_of_mem_right hopen
      have hex : ∃ j', RelCWComplex.map (C := (univ : Set X)) m j z.1 ∈
          CWComplex.openCell (C := (univ : Set X)) m j' := ⟨j, hopen⟩
      dsimp only [fn']
      rw [dif_neg hnot, dif_pos hex]
      have hjeq : Classical.choose hex = j := by
        have hnd : ¬ Disjoint (CWComplex.openCell (C := (univ : Set X)) m (Classical.choose hex))
            (CWComplex.openCell (C := (univ : Set X)) m j) :=
          not_disjoint_iff.mpr ⟨_, Classical.choose_spec hex, hopen⟩
        have heq := CWComplex.eq_of_not_disjoint_openCell (C := (univ : Set X)) hnd
        exact eq_of_heq (Sigma.mk.inj heq).2
      have hcongr : ∀ (j' : RelCWComplex.cell (univ : Set X) m)
          (hj' : RelCWComplex.map (C := (univ : Set X)) m j z.1 ∈
            CWComplex.openCell (C := (univ : Set X)) m j'),
          j' = j →
          cellHom j' (t, ⟨(RelCWComplex.map (C := (univ : Set X)) m j').symm
            (RelCWComplex.map (C := (univ : Set X)) m j z.1),
            ball_subset_closedBall (symm_mem_ball_of_mem_openCell hj')⟩) = cellHom j (t, z) := by
        rintro _ hj' rfl
        congr 1
        exact Prod.ext rfl (Subtype.ext (symm_map_of_mem_ball hzball))
      exact hcongr (Classical.choose hex) (Classical.choose_spec hex) hjeq
  have hcont : Continuous (fun p : I × relSkel A (n + (k + 1)) => fn' (p.1, p.2.1)) := by
    apply continuous_on_prod_subcomplex (relSkel A (m + 1)) fn'
    intro l i hi
    rcases hi with hiA | hlm
    · have hsub : CWComplex.closedCell (C := (univ : Set X)) l i ⊆ (relSkel A m : Set X) := by
        intro x hx
        exact relSkel_mono A (Nat.zero_le m) (by rw [relSkel_zero]; exact A.closedCell_subset_of_mem hiA hx)
      have hcont_sub : Continuous (fun p : I × Disk l =>
          (p.1, (⟨RelCWComplex.map (C := (univ : Set X)) l i p.2.1, hsub (mem_image_of_mem _ p.2.2)⟩ : relSkel A m))) :=
        Continuous.prodMk continuous_fst (Continuous.subtype_mk ((continuous_diskMap l i).comp continuous_snd) _)
      exact (st.cont.comp hcont_sub).congr fun p =>
        (hagree_m p.1 _ (hsub (mem_image_of_mem _ p.2.2))).symm
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hlm with hlt | rfl
      · have hsub : CWComplex.closedCell (C := (univ : Set X)) l i ⊆ (relSkel A m : Set X) := by
          intro x hx
          exact relSkel_mono A hlt (closedCell_subset_relSkel_succ A l i hx)
        have hcont_sub : Continuous (fun p : I × Disk l =>
            (p.1, (⟨RelCWComplex.map (C := (univ : Set X)) l i p.2.1, hsub (mem_image_of_mem _ p.2.2)⟩ : relSkel A m))) :=
          Continuous.prodMk continuous_fst (Continuous.subtype_mk ((continuous_diskMap l i).comp continuous_snd) _)
        exact (st.cont.comp hcont_sub).congr fun p =>
          (hagree_m p.1 _ (hsub (mem_image_of_mem _ p.2.2))).symm
      · by_cases hiA : i ∈ A.I m
        · have hsub : CWComplex.closedCell (C := (univ : Set X)) m i ⊆ (relSkel A m : Set X) := by
            intro x hx
            exact relSkel_mono A (Nat.zero_le m) (by rw [relSkel_zero]; exact A.closedCell_subset_of_mem hiA hx)
          have hcont_sub : Continuous (fun p : I × Disk m =>
              (p.1, (⟨RelCWComplex.map (C := (univ : Set X)) m i p.2.1, hsub (mem_image_of_mem _ p.2.2)⟩ : relSkel A m))) :=
            Continuous.prodMk continuous_fst (Continuous.subtype_mk ((continuous_diskMap m i).comp continuous_snd) _)
          exact (st.cont.comp hcont_sub).congr fun p =>
            (hagree_m p.1 _ (hsub (mem_image_of_mem _ p.2.2))).symm
        · exact (cellHom i).continuous.congr fun p => (hcell_eq i hiA p.1 p.2).symm
  have hat_zero : ∀ x : X, fn' (0, x) = f₀ x := by
    intro x
    dsimp only [fn']
    split_ifs with h1 h2
    · exact st.at_zero x
    · rw [cylExtend_zero]
      exact congrArg f₀ (map_symm_of_mem_openCell (Classical.choose_spec h2))
    · rfl
  have hon_base : ∀ t : I, ∀ x : relSkel A n, fn' (t, x.1) = K (t, x) := by
    intro t x
    rw [hagree_m t x.1 (relSkel_mono A (Nat.le_add_right n k) x.2)]
    exact st.on_base t x
  exact ⟨⟨fn', hcont, hat_zero, hon_base⟩, hagree_m⟩

noncomputable def extendHomotopy (A : CWComplex.Subcomplex (univ : Set X))
    (n : ℕ) (f₀ : C(X, Y)) (K : C(I × relSkel A n, Y))
    (hK0 : ∀ x : relSkel A n, K (0, x) = f₀ x.1) :
    { G : C(I × X, Y) // (∀ x : X, G (0, x) = f₀ x) ∧ ∀ t : I, ∀ x : relSkel A n, G (t, x.1) = K (t, x) } := by
  classical
  let st0 : ExtState A n f₀ K 0 :=
    { fn := fun p => if h : p.2 ∈ (relSkel A n : Set X) then K (p.1, ⟨p.2, h⟩) else f₀ p.2
      cont := by
        have heq : (fun p : I × relSkel A (n + 0) =>
            (if h : p.2.1 ∈ (relSkel A n : Set X) then K (p.1, ⟨p.2.1, h⟩) else f₀ p.2.1)) =
            (fun p : I × relSkel A (n + 0) => K (p.1, ⟨p.2.1, p.2.2⟩)) := by
          ext p
          exact dif_pos p.2.2
        rw [heq]
        exact K.continuous
      at_zero := fun x => by
        dsimp only
        split_ifs with hx
        · exact hK0 ⟨x, hx⟩
        · rfl
      on_base := fun t x => dif_pos x.2 }
  let seq : ∀ k : ℕ, ExtState A n f₀ K k := Nat.rec st0 (fun k st => (extStep A n f₀ K k st).1)
  have hstep : ∀ k : ℕ, ∀ t : I, ∀ x ∈ (relSkel A (n + k) : Set X),
      (seq (k + 1)).fn (t, x) = (seq k).fn (t, x) := fun k => (extStep A n f₀ K k (seq k)).2
  have hmono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ t : I, ∀ x ∈ (relSkel A (n + k₁) : Set X),
      (seq k₂).fn (t, x) = (seq k₁).fn (t, x) := by
    intro k₁ k₂ hle t x hx
    induction k₂ with
    | zero =>
      obtain rfl : k₁ = 0 := Nat.eq_zero_of_le_zero hle
      rfl
    | succ k₂ ih =>
      rcases Nat.le_succ_iff.mp hle with hle' | rfl
      · rw [hstep k₂ t x (relSkel_mono A (by omega) hx), ih hle']
      · rfl
  have hex_dim : ∀ x : X, ∃ k : ℕ, x ∈ (relSkel A (n + k) : Set X) := by
    intro x
    have hx : x ∈ ⋃ m : ℕ, (CWComplex.skeletonLT (univ : Set X) m : Set X) := by
      rw [CWComplex.iUnion_skeletonLT_eq_complex]
      exact mem_univ x
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    refine ⟨m, relSkel_mono A (Nat.le_add_left m n) ?_⟩
    rw [coe_relSkel]
    exact Or.inr hm
  let dim : X → ℕ := fun x => Nat.find (hex_dim x)
  have hdim_mem : ∀ x : X, x ∈ (relSkel A (n + dim x) : Set X) := fun x => Nat.find_spec (hex_dim x)
  have hstabilize : ∀ k : ℕ, ∀ t : I, ∀ x ∈ (relSkel A (n + k) : Set X),
      (seq (dim x)).fn (t, x) = (seq k).fn (t, x) := by
    intro k t x hxk
    rcases le_total k (dim x) with hle | hle
    · exact hmono hle t x hxk
    · exact (hmono hle t x (hdim_mem x)).symm
  let Gfun : I × X → Y := fun p => (seq (dim p.2)).fn p
  have hGcont : Continuous Gfun := by
    apply continuous_on_prod_univ Gfun
    intro m j
    have hsub : CWComplex.closedCell (C := (univ : Set X)) m j ⊆ (relSkel A (n + (m + 1)) : Set X) :=
      (closedCell_subset_relSkel_succ A m j).trans (relSkel_mono A (Nat.le_add_left (m + 1) n))
    have hcont_sub : Continuous (fun p : I × Disk m =>
        (p.1, (⟨RelCWComplex.map (C := (univ : Set X)) m j p.2.1, hsub (mem_image_of_mem _ p.2.2)⟩ :
          relSkel A (n + (m + 1))))) :=
      Continuous.prodMk continuous_fst (Continuous.subtype_mk ((continuous_diskMap m j).comp continuous_snd) _)
    exact ((seq (m + 1)).cont.comp hcont_sub).congr fun p =>
      (hstabilize (m + 1) p.1 _ (hsub (mem_image_of_mem _ p.2.2))).symm
  refine ⟨⟨Gfun, hGcont⟩, fun x => (seq (dim x)).at_zero x, fun t x => ?_⟩
  have hx0 : x.1 ∈ (relSkel A (n + 0) : Set X) := x.2
  change (seq (dim x.1)).fn (t, x.1) = K (t, x)
  rw [hstabilize 0 t x.1 hx0]
  exact (seq 0).on_base t x

end Extension

section MainProof

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [CWComplex (univ : Set X)]

private structure StepData (A : CWComplex.Subcomplex (univ : Set X)) (B : Set Y)
    (f : C(X, Y)) (n : ℕ) where
  fn : C(X, Y)
  hB : MapsTo fn (relSkel A n : Set X) B
  hom : f.HomotopyRel fn A.carrier

private lemma homotopyRel_joined {f₀ f₁ : C(X, Y)} (H : f₀.HomotopyRel f₁ S) (x : X) :
    Joined (f₀ x) (f₁ x) :=
  ⟨{ toFun := fun t => H (t, x)
     continuous_toFun := H.continuous.comp (Continuous.prodMk continuous_id continuous_const)
     source' := H.apply_zero x
     target' := H.apply_one x }⟩

private structure ZeroCellTarget {Y : Type*} [TopologicalSpace Y] (B : Set Y) (y₀ : Y) where
  pt : Y
  mem : pt ∈ B
  path : Path y₀ pt

private noncomputable def advanceZero (A : CWComplex.Subcomplex (univ : Set X)) (B : Set Y)
    (f : C(X, Y)) (_hfA : MapsTo f A.carrier B)
    (hZero : ∀ n, HasRelativeCell A n → InducesZero A.carrier B f n)
    (d : StepData A B f 0) :
    { d' : StepData A B f 1 // Nonempty (ContinuousMap.HomotopyRel d.fn d'.fn (relSkel A 0 : Set X)) } := by
  classical
  have hcell_path : ∀ j : RelCWComplex.cell (univ : Set X) 0, j ∉ A.I 0 →
      ZeroCellTarget B (d.fn (RelCWComplex.map (C := (univ : Set X)) 0 j ![])) := by
    intro j hj
    have hz : InducesZero A.carrier B f 0 := hZero 0 ⟨j, hj⟩
    simp only [InducesZero, ↓reduceIte] at hz
    let x := RelCWComplex.map (C := (univ : Set X)) 0 j ![]
    have hx := Classical.indefiniteDescription _ (hz x)
    have hjoin : Joined (d.fn x) hx.1 :=
      (homotopyRel_joined d.hom x).symm.trans hx.2.2
    exact ⟨hx.1, hx.2.1, hjoin.somePath⟩
  let Kraw : I × X → Y := fun p =>
    if _ : p.2 ∈ (relSkel A 0 : Set X) then d.fn p.2
    else if h : ∃ j : RelCWComplex.cell (univ : Set X) 0,
        p.2 = RelCWComplex.map (C := (univ : Set X)) 0 j ![] then
      let j := Classical.choose h
      if hj : j ∈ A.I 0 then d.fn p.2 else (hcell_path j hj).path p.1
    else d.fn p.2
  have hK0_raw : ∀ x : X, Kraw (0, x) = d.fn x := by
    intro x
    dsimp only [Kraw]
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · rw [(hcell_path (Classical.choose h2) h3).path.source, ← Classical.choose_spec h2]
    · rfl
  have hKcont : Continuous (fun p : I × relSkel A 1 => Kraw (p.1, p.2.1)) := by
    apply continuous_on_prod_subcomplex (relSkel A 1) Kraw
    intro l i hi
    rcases hi with hiA | hl1
    · have hsub : CWComplex.closedCell (C := (univ : Set X)) l i ⊆ (relSkel A 0 : Set X) := by
        rw [relSkel_zero]
        exact A.closedCell_subset_of_mem hiA
      exact (d.fn.continuous.comp ((continuous_diskMap l i).comp continuous_snd)).congr fun p => by
        dsimp only [Function.comp_def, Kraw]
        rw [dif_pos (hsub (mem_image_of_mem _ p.2.2))]
    · obtain rfl : l = 0 := Nat.lt_one_iff.mp hl1
      by_cases hiA : i ∈ A.I 0
      · have hsub : CWComplex.closedCell (C := (univ : Set X)) 0 i ⊆ (relSkel A 0 : Set X) := by
          rw [relSkel_zero]
          exact A.closedCell_subset_of_mem hiA
        exact (d.fn.continuous.comp ((continuous_diskMap 0 i).comp continuous_snd)).congr fun p => by
          dsimp only [Function.comp_def, Kraw]
          rw [dif_pos (hsub (mem_image_of_mem _ p.2.2))]
      · refine ((hcell_path i hiA).path.continuous.comp continuous_fst).congr fun p => ?_
        have hz_eq : p.2.1 = ![] := Matrix.empty_eq p.2.1
        have hopen : RelCWComplex.map (C := (univ : Set X)) 0 i p.2.1 ∈
            CWComplex.openCell (C := (univ : Set X)) 0 i := by
          rw [hz_eq, CWComplex.openCell_zero_eq_singleton]
          exact mem_singleton _
        have hnot : RelCWComplex.map (C := (univ : Set X)) 0 i p.2.1 ∉ (relSkel A 0 : Set X) :=
          (disjoint_relSkel_openCell A hiA).notMem_of_mem_right hopen
        have hex : ∃ j : RelCWComplex.cell (univ : Set X) 0,
            RelCWComplex.map (C := (univ : Set X)) 0 i p.2.1 = RelCWComplex.map (C := (univ : Set X)) 0 j ![] :=
          ⟨i, by rw [hz_eq]⟩
        dsimp only [Kraw]
        rw [dif_neg hnot, dif_pos hex]
        have hjeq : Classical.choose hex = i := by
          apply CWComplex.injective_map_zero (univ : Set X)
          dsimp only
          rw [← Classical.choose_spec hex, hz_eq]
        have hnotA : Classical.choose hex ∉ A.I 0 := hjeq.symm ▸ hiA
        rw [dif_neg hnotA]
        have hcongr : ∀ (j : RelCWComplex.cell (univ : Set X) 0) (hj : j ∉ A.I 0),
            j = i → (hcell_path i hiA).path p.1 = (hcell_path j hj).path p.1 := by
          rintro _ _ rfl
          rfl
        exact hcongr (Classical.choose hex) hnotA hjeq
  let K : C(I × relSkel A 1, Y) := ⟨fun p => Kraw (p.1, p.2.1), hKcont⟩
  obtain ⟨G, hG0, hGK⟩ := extendHomotopy A 1 d.fn K (fun x => hK0_raw x.1)
  let fn' : C(X, Y) := ⟨fun x => G (1, x), G.continuous.comp (Continuous.prodMk continuous_const continuous_id)⟩
  have hB' : MapsTo fn' (relSkel A 1 : Set X) B := by
    intro x hx
    dsimp only [fn', ContinuousMap.coe_mk]
    rw [hGK 1 ⟨x, hx⟩]
    dsimp only [K, ContinuousMap.coe_mk, Kraw]
    split_ifs with h1 h2 h3
    · exact d.hB h1
    · exfalso
      rw [relSkel_zero] at h1
      apply h1
      rw [Classical.choose_spec h2]
      exact A.openCell_subset_of_mem h3 (by rw [CWComplex.openCell_zero_eq_singleton]; exact mem_singleton _)
    · rw [(hcell_path (Classical.choose h2) h3).path.target]
      exact (hcell_path (Classical.choose h2) h3).mem
    · exfalso
      rw [coe_relSkel] at hx
      rcases hx with hxA | hxS
      · exact h1 (by rw [relSkel_zero]; exact hxA)
      · rw [← CWComplex.Subcomplex.coe_eq_carrier,
          ← CWComplex.iUnion_openCell_eq_skeletonLT] at hxS
        simp only [mem_iUnion, Nat.cast_lt, Nat.lt_one_iff, exists_prop] at hxS
        obtain ⟨m, rfl, j, hxj⟩ := hxS
        rw [CWComplex.openCell_zero_eq_singleton, mem_singleton_iff] at hxj
        exact h2 ⟨j, hxj⟩
  have hGrel : d.fn.HomotopyRel fn' (relSkel A 0 : Set X) :=
    { toFun := G
      continuous_toFun := G.continuous
      map_zero_left := hG0
      map_one_left := fun _ => rfl
      prop' := fun t x hx => by
        have hx1 : x ∈ (relSkel A 1 : Set X) := relSkel_mono A (Nat.zero_le 1) hx
        change G (t, x) = d.fn x
        rw [hGK t ⟨x, hx1⟩]
        exact dif_pos hx }
  have hhom' : f.HomotopyRel fn' A.carrier :=
    d.hom.trans (hGrel.cast rfl rfl |> fun H => ⟨H.toHomotopy, fun t x hx =>
      H.prop t x (by rw [relSkel_zero]; exact hx)⟩)
  exact ⟨⟨fn', hB', hhom'⟩, ⟨hGrel⟩⟩

private structure SuccCellHom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] (B : Set Y) (fn : C(X, Y)) (n : ℕ)
    (j : RelCWComplex.cell (univ : Set X) n) where
  hom : C(I × Disk n, Y)
  at_zero : ∀ z : Disk n, hom (0, z) = fn (RelCWComplex.map (C := (univ : Set X)) n j z.1)
  at_bdry : ∀ s : I, ∀ {z : Disk n}, z ∈ boundary n →
    hom (s, z) = fn (RelCWComplex.map (C := (univ : Set X)) n j z.1)
  at_one : ∀ z : Disk n, hom (1, z) ∈ B

private noncomputable def mkSuccCellHom (A : CWComplex.Subcomplex (univ : Set X)) (B : Set Y)
    (f : C(X, Y)) (hfA : MapsTo f A.carrier B)
    (hZero : ∀ n, HasRelativeCell A n → InducesZero A.carrier B f n)
    (hDef : AttachmentsDeformInto A) {n : ℕ} (hn : 0 < n) (d : StepData A B f n)
    (j : RelCWComplex.cell (univ : Set X) n) (hj : j ∉ A.I n) :
    SuccCellHom B d.fn n j := by
  classical
  haveI : NeZero n := ⟨hn.ne'⟩
  let p_n_val : Fin n → ℝ := Pi.single 0 1
  have hp_n_sphere : p_n_val ∈ sphere (0 : Fin n → ℝ) 1 := by
    simp [p_n_val, Pi.norm_single]
  let p_n : Disk n := ⟨p_n_val, sphere_subset_closedBall hp_n_sphere⟩
  have hp_n_bdry : p_n ∈ boundary n := hp_n_sphere
  let H_j := Classical.choose (hDef n hn j hj)
  have hH_j := Classical.choose_spec (hDef n hn j hj)
  let U_j := cylExtend n
    ⟨fun z => RelCWComplex.map (C := (univ : Set X)) n j z.1, continuous_diskMap n j⟩
    H_j (fun z => (hH_j.1 z).symm)
  let u_j : C(Disk n, X) :=
    ⟨fun z => U_j (1, z), U_j.continuous.comp (Continuous.prodMk continuous_const continuous_id)⟩
  have hu_bdry : MapsTo u_j (boundary n) A.carrier := by
    intro z hz
    dsimp only [u_j, ContinuousMap.coe_mk]
    rw [cylExtend_boundary n _ _ _ 1 hz]
    exact hH_j.2.2 ⟨z.1, hz⟩
  let a_j := u_j p_n
  have ha_j : a_j ∈ A.carrier := hu_bdry hp_n_bdry
  let L₁ : (d.fn.comp ⟨fun z => RelCWComplex.map (C := (univ : Set X)) n j z.1,
      continuous_diskMap n j⟩).HomotopyWith (d.fn.comp u_j) (fun v => MapsTo v (boundary n) B) :=
    { toFun := fun p => d.fn (U_j p)
      continuous_toFun := d.fn.continuous.comp U_j.continuous
      map_zero_left := fun z => by
        dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        rw [cylExtend_zero]
        rfl
      map_one_left := fun _ => rfl
      prop' := fun t z hz => by
        dsimp only [ContinuousMap.coe_mk]
        rw [cylExtend_boundary n _ _ _ t hz]
        exact d.hB (hH_j.2.1 t ⟨z.1, hz⟩) }
  let L₂ : (d.fn.comp u_j).HomotopyWith (f.comp u_j) (fun v => MapsTo v (boundary n) B) :=
    { toFun := fun p => d.hom.symm (p.1, u_j p.2)
      continuous_toFun := d.hom.symm.continuous.comp
        (Continuous.prodMk continuous_fst (u_j.continuous.comp continuous_snd))
      map_zero_left := fun z => d.hom.symm.apply_zero (u_j z)
      map_one_left := fun z => d.hom.symm.apply_one (u_j z)
      prop' := fun t z hz => by
        have huz : u_j z ∈ A.carrier := hu_bdry hz
        dsimp only [ContinuousMap.coe_mk]
        rw [d.hom.symm.eq_snd t huz]
        exact hfA huz }
  have hL₃_ex := hZero n ⟨j, hj⟩
  simp only [InducesZero, hn.ne', ↓reduceIte] at hL₃_ex
  have hL₃_ex' := hL₃_ex a_j ha_j p_n hp_n_bdry u_j hu_bdry rfl
  have hfa_eq : f a_j = d.fn a_j := d.hom.fst_eq_snd ha_j
  let L₃_raw := Classical.choice hL₃_ex'
  let L₃ : (f.comp u_j).HomotopyWith (ContinuousMap.const (Disk n) (d.fn a_j))
      (fun v => MapsTo v (boundary n) B) :=
    { toFun := L₃_raw
      continuous_toFun := L₃_raw.continuous
      map_zero_left := L₃_raw.apply_zero
      map_one_left := fun z => by rw [L₃_raw.apply_one, ContinuousMap.const_apply, hfa_eq]; rfl
      prop' := fun t z hz => (L₃_raw.prop t).1 hz }
  let L := L₁.trans (L₂.trans L₃)
  refine ⟨⟨fun p => L (hatcherRetract n p), L.continuous.comp (hatcherRetract n).continuous⟩,
    ?_, ?_, ?_⟩
  · intro z
    dsimp only [ContinuousMap.coe_mk]
    rw [hatcherRetract_zero]
    exact L.apply_zero z
  · intro s z hz
    dsimp only [ContinuousMap.coe_mk]
    rw [hatcherRetract_boundary s hz]
    exact L.apply_zero z
  · intro z
    dsimp only [ContinuousMap.coe_mk]
    rcases hatcherRetract_one_mem z with ht1 | hzb
    · have h_eq : hatcherRetract n (1, z) = (1, (hatcherRetract n (1, z)).2) := Prod.ext ht1 rfl
      rw [h_eq, L.apply_one, ContinuousMap.const_apply, ← hfa_eq]
      exact hfA ha_j
    · exact L.prop (hatcherRetract n (1, z)).1 hzb

private noncomputable def advanceSucc (A : CWComplex.Subcomplex (univ : Set X)) (B : Set Y)
    (f : C(X, Y)) (hfA : MapsTo f A.carrier B)
    (hZero : ∀ n, HasRelativeCell A n → InducesZero A.carrier B f n)
    (hDef : AttachmentsDeformInto A) (k : ℕ) (d : StepData A B f (k + 1)) :
    { d' : StepData A B f (k + 2) // Nonempty (ContinuousMap.HomotopyRel d.fn d'.fn (relSkel A (k + 1) : Set X)) } := by
  classical
  let n := k + 1
  have hn : 0 < n := Nat.succ_pos k
  let cellData : ∀ j : RelCWComplex.cell (univ : Set X) n, j ∉ A.I n → SuccCellHom B d.fn n j :=
    fun j hj => mkSuccCellHom A B f hfA hZero hDef hn d j hj
  let cellHom : ∀ j : RelCWComplex.cell (univ : Set X) n, j ∉ A.I n → C(I × Disk n, Y) :=
    fun j hj => (cellData j hj).hom
  have hcell_zero : ∀ j hj (z : Disk n),
      cellHom j hj (0, z) = d.fn (RelCWComplex.map (C := (univ : Set X)) n j z.1) :=
    fun j hj z => (cellData j hj).at_zero z
  have hcell_bdry : ∀ j hj (s : I) {z : Disk n}, z ∈ boundary n →
      cellHom j hj (s, z) = d.fn (RelCWComplex.map (C := (univ : Set X)) n j z.1) :=
    fun j hj s z hz => (cellData j hj).at_bdry s hz
  have hcell_one : ∀ j hj (z : Disk n), cellHom j hj (1, z) ∈ B :=
    fun j hj z => (cellData j hj).at_one z
  let Kraw : I × X → Y := fun p =>
    if _ : p.2 ∈ (relSkel A n : Set X) then d.fn p.2
    else if h : ∃ j : RelCWComplex.cell (univ : Set X) n,
        p.2 ∈ CWComplex.openCell (C := (univ : Set X)) n j then
      let j := Classical.choose h
      have hj : p.2 ∈ CWComplex.openCell (C := (univ : Set X)) n j := Classical.choose_spec h
      if hjA : j ∈ A.I n then d.fn p.2
      else cellHom j hjA (p.1, ⟨(RelCWComplex.map (C := (univ : Set X)) n j).symm p.2,
        ball_subset_closedBall (symm_mem_ball_of_mem_openCell hj)⟩)
    else d.fn p.2
  have hK0_raw : ∀ x : X, Kraw (0, x) = d.fn x := by
    intro x
    dsimp only [Kraw]
    split_ifs with h1 h2 h3
    · rfl
    · rfl
    · rw [hcell_zero, map_symm_of_mem_openCell (Classical.choose_spec h2)]
    · rfl
  have hcell_eq : ∀ j : RelCWComplex.cell (univ : Set X) n, ∀ hj : j ∉ A.I n,
      ∀ t : I, ∀ z : Disk n,
        Kraw (t, RelCWComplex.map (C := (univ : Set X)) n j z.1) = cellHom j hj (t, z) := by
    intro j hj t z
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp z.2) with hsz | hbz
    · have hzm : RelCWComplex.map (C := (univ : Set X)) n j z.1 ∈ (relSkel A n : Set X) :=
        cellFrontier_subset_relSkel A n j (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hsz))
      dsimp only [Kraw]
      rw [dif_pos hzm, hcell_bdry j hj t (mem_sphere_zero_iff_norm.mpr hsz)]
    · have hzball : z.1 ∈ ball (0 : Fin n → ℝ) 1 := mem_ball_zero_iff.mpr hbz
      have hopen : RelCWComplex.map (C := (univ : Set X)) n j z.1 ∈
          CWComplex.openCell (C := (univ : Set X)) n j := mem_image_of_mem _ hzball
      have hnot : RelCWComplex.map (C := (univ : Set X)) n j z.1 ∉ (relSkel A n : Set X) :=
        (disjoint_relSkel_openCell A hj).notMem_of_mem_right hopen
      have hex : ∃ j', RelCWComplex.map (C := (univ : Set X)) n j z.1 ∈
          CWComplex.openCell (C := (univ : Set X)) n j' := ⟨j, hopen⟩
      dsimp only [Kraw]
      rw [dif_neg hnot, dif_pos hex]
      have hjeq : Classical.choose hex = j := by
        have hnd : ¬ Disjoint (CWComplex.openCell (C := (univ : Set X)) n (Classical.choose hex))
            (CWComplex.openCell (C := (univ : Set X)) n j) :=
          not_disjoint_iff.mpr ⟨_, Classical.choose_spec hex, hopen⟩
        have heq := CWComplex.eq_of_not_disjoint_openCell (C := (univ : Set X)) hnd
        exact eq_of_heq (Sigma.mk.inj heq).2
      simp only [hjeq, dif_neg hj]
      congr 1
      exact Prod.ext rfl (Subtype.ext (symm_map_of_mem_ball (e := j) hzball))
  have hKcont : Continuous (fun p : I × relSkel A (n + 1) => Kraw (p.1, p.2.1)) := by
    apply continuous_on_prod_subcomplex (relSkel A (n + 1)) Kraw
    intro l i hi
    rcases hi with hiA | hln
    · have hsub : CWComplex.closedCell (C := (univ : Set X)) l i ⊆ (relSkel A n : Set X) := by
        intro x hx
        exact relSkel_mono A (Nat.zero_le n) (by rw [relSkel_zero]; exact A.closedCell_subset_of_mem hiA hx)
      exact (d.fn.continuous.comp ((continuous_diskMap l i).comp continuous_snd)).congr fun p => by
        dsimp only [Function.comp_def, Kraw]
        rw [dif_pos (hsub (mem_image_of_mem _ p.2.2))]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hln with hlt | rfl
      · have hsub : CWComplex.closedCell (C := (univ : Set X)) l i ⊆ (relSkel A n : Set X) := by
          intro x hx
          exact relSkel_mono A hlt (closedCell_subset_relSkel_succ A l i hx)
        exact (d.fn.continuous.comp ((continuous_diskMap l i).comp continuous_snd)).congr fun p => by
          dsimp only [Function.comp_def, Kraw]
          rw [dif_pos (hsub (mem_image_of_mem _ p.2.2))]
      · by_cases hiA : i ∈ A.I n
        · have hsub : CWComplex.closedCell (C := (univ : Set X)) n i ⊆ (relSkel A n : Set X) := by
            intro x hx
            exact relSkel_mono A (Nat.zero_le n) (by rw [relSkel_zero]; exact A.closedCell_subset_of_mem hiA hx)
          exact (d.fn.continuous.comp ((continuous_diskMap n i).comp continuous_snd)).congr fun p => by
            dsimp only [Function.comp_def, Kraw]
            rw [dif_pos (hsub (mem_image_of_mem _ p.2.2))]
        · exact (cellHom i hiA).continuous.congr fun p => (hcell_eq i hiA p.1 p.2).symm
  let K : C(I × relSkel A (n + 1), Y) := ⟨fun p => Kraw (p.1, p.2.1), hKcont⟩
  obtain ⟨G, hG0, hGK⟩ := extendHomotopy A (n + 1) d.fn K (fun x => hK0_raw x.1)
  let fn' : C(X, Y) := ⟨fun x => G (1, x), G.continuous.comp (Continuous.prodMk continuous_const continuous_id)⟩
  have hB' : MapsTo fn' (relSkel A (n + 1) : Set X) B := by
    intro x hx
    dsimp only [fn', ContinuousMap.coe_mk]
    rw [hGK 1 ⟨x, hx⟩]
    dsimp only [K, ContinuousMap.coe_mk, Kraw]
    split_ifs with h1 h2 h3
    · exact d.hB h1
    · exfalso
      exact h1 (relSkel_mono A (Nat.zero_le n)
        (by rw [relSkel_zero]; exact A.openCell_subset_of_mem h3 (Classical.choose_spec h2)))
    · exact hcell_one (Classical.choose h2) h3 _
    · exfalso
      rw [coe_relSkel] at hx
      rcases hx with hxA | hxS
      · exact h1 (relSkel_mono A (Nat.zero_le n) (by rw [relSkel_zero]; exact hxA))
      · rw [← CWComplex.Subcomplex.coe_eq_carrier,
          ← CWComplex.iUnion_openCell_eq_skeletonLT] at hxS
        simp only [mem_iUnion, Nat.cast_lt, exists_prop] at hxS
        obtain ⟨m, hm, j, hxj⟩ := hxS
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · apply h1
          rw [coe_relSkel]
          right
          rw [← CWComplex.Subcomplex.coe_eq_carrier,
            ← CWComplex.iUnion_openCell_eq_skeletonLT]
          exact mem_iUnion₂.mpr ⟨m, Nat.cast_lt.2 hlt, mem_iUnion.mpr ⟨j, hxj⟩⟩
        · exact h2 ⟨j, hxj⟩
  have hGrel : d.fn.HomotopyRel fn' (relSkel A n : Set X) :=
    { toFun := G
      continuous_toFun := G.continuous
      map_zero_left := hG0
      map_one_left := fun _ => rfl
      prop' := fun t x hx => by
        have hx1 : x ∈ (relSkel A (n + 1) : Set X) := relSkel_mono A (Nat.le_succ n) hx
        change G (t, x) = d.fn x
        rw [hGK t ⟨x, hx1⟩]
        exact dif_pos hx }
  have hhom' : f.HomotopyRel fn' A.carrier :=
    d.hom.trans ⟨hGrel.toHomotopy, fun t x hx =>
      hGrel.prop t x (relSkel_mono A (Nat.zero_le n) (by rw [relSkel_zero]; exact hx))⟩
  exact ⟨⟨fn', hB', hhom'⟩, ⟨hGrel⟩⟩

private noncomputable def timePt (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ n

private lemma timePt_zero : timePt 0 = 0 := by simp [timePt]

private lemma timePt_strictMono : StrictMono timePt := by
  intro m n hmn
  simp only [timePt, sub_lt_sub_iff_left]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hmn

private lemma timePt_lt_one (n : ℕ) : timePt n < 1 := by
  simp [timePt]

private lemma timePt_nonneg (n : ℕ) : 0 ≤ timePt n := by
  simpa [timePt_zero] using timePt_strictMono.monotone (Nat.zero_le n)

private lemma exists_lt_timePt (t : I) (ht : (t : ℝ) < 1) : ∃ n : ℕ, (t : ℝ) < timePt (n + 1) := by
  have hpos : 0 < 1 - (t : ℝ) := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, ?_⟩
  have hlt : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n)
  simp only [timePt]
  linarith

private noncomputable def scaleTime (n : ℕ) (t : I) : I :=
  ⟨max 0 (min 1 (((t : ℝ) - timePt n) * 2 ^ (n + 1))),
   ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private lemma continuous_scaleTime (n : ℕ) : Continuous (scaleTime n) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_const.max (continuous_const.min
    (((continuous_subtype_val.sub continuous_const).mul continuous_const)))

private lemma scaleTime_of_le {n : ℕ} {t : I} (ht : (t : ℝ) ≤ timePt n) :
    scaleTime n t = 0 := by
  ext
  have hle : ((t : ℝ) - timePt n) * 2 ^ (n + 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity)
  simp [scaleTime, min_eq_right (hle.trans zero_le_one), max_eq_left hle]

private lemma scaleTime_of_ge {n : ℕ} {t : I} (ht : timePt (n + 1) ≤ (t : ℝ)) :
    scaleTime n t = 1 := by
  ext
  have hdiff : timePt (n + 1) - timePt n = (1 / 2 : ℝ) ^ (n + 1) := by
    simp only [timePt]
    ring
  have hge : 1 ≤ ((t : ℝ) - timePt n) * 2 ^ (n + 1) := by
    calc (1 : ℝ) = (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) := by
          rw [← mul_pow]; norm_num
      _ = (timePt (n + 1) - timePt n) * 2 ^ (n + 1) := by rw [hdiff]
      _ ≤ ((t : ℝ) - timePt n) * 2 ^ (n + 1) := by gcongr
  simp [scaleTime, min_eq_left hge]

private noncomputable def advanceStep (A : CWComplex.Subcomplex (univ : Set X)) (B : Set Y)
    (f : C(X, Y)) (hfA : MapsTo f A.carrier B)
    (hZero : ∀ n, HasRelativeCell A n → InducesZero A.carrier B f n)
    (hDef : AttachmentsDeformInto A) :
    ∀ n : ℕ, ∀ d : StepData A B f n,
      { d' : StepData A B f (n + 1) // Nonempty (ContinuousMap.HomotopyRel d.fn d'.fn (relSkel A n : Set X)) }
  | 0, d => advanceZero A B f hfA hZero d
  | k + 1, d => advanceSucc A B f hfA hZero hDef k d

private structure TruncState {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (seq : ℕ → C(X, Y)) (k : ℕ) where
  map : C(I × X, Y)
  tail : ∀ p : I × X, timePt k ≤ (p.1 : ℝ) → map p = seq k p.2

theorem main_proof :
    ∀ (A : CWComplex.Subcomplex (univ : Set X)) (B : Set Y) (f : C(X, Y)),
      A.carrier.Nonempty → MapsTo f A.carrier B →
      (∀ n, HasRelativeCell A n → InducesZero A.carrier B f n) →
      AttachmentsDeformInto A →
      ∃ g : C(X, Y), MapsTo g univ B ∧ f.HomotopicRel g A.carrier := by
  intro A B f _ hfA hZero hDef
  classical
  let d0 : StepData A B f 0 :=
    { fn := f
      hB := by simpa [relSkel_zero] using hfA
      hom := ContinuousMap.HomotopyRel.refl f A.carrier }
  let step := advanceStep A B f hfA hZero hDef
  let seq : ∀ n : ℕ, StepData A B f n := Nat.rec d0 (fun n d => (step n d).1)
  let G : ∀ n : ℕ, ContinuousMap.HomotopyRel (seq n).fn (seq (n + 1)).fn (relSkel A n : Set X) :=
    fun n => Classical.choice (step n (seq n)).2
  have hseq_agree : ∀ {m n : ℕ}, m ≤ n → ∀ x ∈ (relSkel A m : Set X),
      (seq n).fn x = (seq m).fn x := by
    intro m n hmn x hx
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
      rfl
    | succ n ih =>
      rcases Nat.le_succ_iff.mp hmn with hle | rfl
      · rw [← (G n).fst_eq_snd (relSkel_mono A hle hx), ih hle]
      · rfl
  let trunc0 : TruncState (fun n => (seq n).fn) 0 :=
    { map := (seq 0).fn.comp ContinuousMap.snd
      tail := fun _ _ => rfl }
  let truncStep : ∀ k : ℕ, TruncState (fun n => (seq n).fn) k →
      TruncState (fun n => (seq n).fn) (k + 1) := fun k Hk =>
    let tailFun : I × X → Y := fun p =>
      if (p.1 : ℝ) ≤ timePt (k + 1) then G k (scaleTime k p.1, p.2)
      else (seq (k + 1)).fn p.2
    have htail_cont : Continuous tailFun := by
      let T₁ : Set (I × X) := {p | (p.1 : ℝ) ≤ timePt (k + 1)}
      let T₂ : Set (I × X) := {p | timePt (k + 1) ≤ (p.1 : ℝ)}
      have hT₁ : IsClosed T₁ := isClosed_Iic.preimage (continuous_subtype_val.comp continuous_fst)
      have hT₂ : IsClosed T₂ := isClosed_Ici.preimage (continuous_subtype_val.comp continuous_fst)
      have hT12 : T₁ ∪ T₂ = univ := by
        ext p
        simp [T₁, T₂, le_total]
      rw [← continuousOn_univ, ← hT12, continuousOn_union_iff_of_isClosed hT₁ hT₂]
      constructor
      · dsimp only [tailFun]
        refine ContinuousOn.congr ?_ (fun p hp => dif_pos hp)
        exact ((G k).continuous.comp
          (Continuous.prodMk ((continuous_scaleTime k).comp continuous_fst) continuous_snd)).continuousOn
      · refine ContinuousOn.congr
          ((seq (k + 1)).fn.continuous.comp continuous_snd).continuousOn
          (fun p hp => ?_)
        dsimp only [tailFun]
        split_ifs with hp1
        · rw [scaleTime_of_ge hp, (G k).apply_one]; rfl
        · rfl
    have hcont : Continuous (fun p : I × X =>
        if (p.1 : ℝ) ≤ timePt k then Hk.map p else tailFun p) := by
      let S₁ : Set (I × X) := {p | (p.1 : ℝ) ≤ timePt k}
      let S₂ : Set (I × X) := {p | timePt k ≤ (p.1 : ℝ)}
      have hS₁ : IsClosed S₁ := isClosed_Iic.preimage (continuous_subtype_val.comp continuous_fst)
      have hS₂ : IsClosed S₂ := isClosed_Ici.preimage (continuous_subtype_val.comp continuous_fst)
      have hS12 : S₁ ∪ S₂ = univ := by
        ext p
        simp [S₁, S₂, le_total]
      rw [← continuousOn_univ, ← hS12, continuousOn_union_iff_of_isClosed hS₁ hS₂]
      constructor
      · exact ContinuousOn.congr Hk.map.continuous.continuousOn (fun p hp => dif_pos hp)
      · refine ContinuousOn.congr htail_cont.continuousOn (fun p hp => ?_)
        split_ifs with hp1
        · have hpeq : (p.1 : ℝ) = timePt k := le_antisymm hp1 hp
          have htk1 : timePt k ≤ timePt (k + 1) :=
            (timePt_strictMono (Nat.lt_succ_self k)).le
          rw [Hk.tail p hp]
          dsimp only [tailFun]
          rw [if_pos (hpeq ▸ htk1), scaleTime_of_le hp1, (G k).apply_zero]
        · rfl
    { map := ⟨fun p => if (p.1 : ℝ) ≤ timePt k then Hk.map p else tailFun p, hcont⟩
      tail := fun p hp => by
        have hgt : ¬ (p.1 : ℝ) ≤ timePt k :=
          not_le_of_gt (lt_of_lt_of_le (timePt_strictMono (Nat.lt_succ_self k)) hp)
        dsimp only [ContinuousMap.coe_mk, tailFun]
        rw [if_neg hgt]
        split_ifs with hp1
        · rw [scaleTime_of_ge hp, (G k).apply_one]
        · rfl }
  let truncH : ∀ k : ℕ, TruncState (fun n => (seq n).fn) k :=
    Nat.rec trunc0 truncStep
  have htrunc_le : ∀ {m n : ℕ}, m ≤ n → ∀ p : I × X, (p.1 : ℝ) ≤ timePt m →
      (truncH n).map p = (truncH m).map p := by
    intro m n hmn p hp
    induction n with
    | zero =>
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
      rfl
    | succ n ih =>
      rcases Nat.le_succ_iff.mp hmn with hle | rfl
      · have hp' : (p.1 : ℝ) ≤ timePt n := hp.trans (timePt_strictMono.monotone hle)
        change (if (p.1 : ℝ) ≤ timePt n then (truncH n).map p else _) = (truncH m).map p
        rw [if_pos hp', ih hle]
      · rfl
  have htrunc_band : ∀ k : ℕ, ∀ p : I × X,
      timePt k ≤ (p.1 : ℝ) → (p.1 : ℝ) ≤ timePt (k + 1) →
      (truncH (k + 1)).map p = G k (scaleTime k p.1, p.2) := by
    intro k p hlo hhi
    rcases eq_or_lt_of_le hlo with heq | hlt
    · change (if (p.1 : ℝ) ≤ timePt k then (truncH k).map p else _) = _
      rw [if_pos heq.symm.le, (truncH k).tail p hlo, scaleTime_of_le heq.symm.le, (G k).apply_zero]
    · change (if (p.1 : ℝ) ≤ timePt k then (truncH k).map p else
        if (p.1 : ℝ) ≤ timePt (k + 1) then G k (scaleTime k p.1, p.2) else _) = _
      rw [if_neg (not_le_of_gt hlt), if_pos hhi]
  have hex_dim : ∀ x : X, ∃ m : ℕ, x ∈ (relSkel A m : Set X) := by
    intro x
    have hx : x ∈ ⋃ m : ℕ, (CWComplex.skeletonLT (univ : Set X) m : Set X) := by
      rw [CWComplex.iUnion_skeletonLT_eq_complex]
      exact mem_univ x
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    exact ⟨m, by rw [coe_relSkel]; exact Or.inr hm⟩
  let dim : X → ℕ := fun x => Nat.find (hex_dim x)
  have hdim_mem : ∀ x : X, x ∈ (relSkel A (dim x) : Set X) := fun x => Nat.find_spec (hex_dim x)
  let finalLimit : X → Y := fun x => (seq (dim x)).fn x
  have hfinalLimit_eq : ∀ m : ℕ, ∀ x ∈ (relSkel A m : Set X), finalLimit x = (seq m).fn x := by
    intro m x hxm
    rcases le_total m (dim x) with hle | hle
    · exact hseq_agree hle x hxm
    · exact (hseq_agree hle x (hdim_mem x)).symm
  let finalHfun : I × X → Y := fun p =>
    if h : (p.1 : ℝ) < 1 then
      let k := Nat.find (exists_lt_timePt p.1 h)
      G k (scaleTime k p.1, p.2)
    else finalLimit p.2
  have hfinal_eq_trunc : ∀ m : ℕ, ∀ t : I, ∀ x ∈ (relSkel A m : Set X),
      finalHfun (t, x) = (truncH (m + 1)).map (t, x) := by
    intro m t x hxm
    by_cases ht1 : (t : ℝ) < 1
    · let k := Nat.find (exists_lt_timePt t ht1)
      have hk_hi : (t : ℝ) < timePt (k + 1) := Nat.find_spec (exists_lt_timePt t ht1)
      have hk_lo : timePt k ≤ (t : ℝ) := by
        cases hk_eq : k with
        | zero => rw [timePt_zero]; exact t.2.1
        | succ k' =>
          by_contra! hlt
          have hlt' : k' < Nat.find (exists_lt_timePt t ht1) := by
            change k' < k
            rw [hk_eq]
            exact Nat.lt_succ_self k'
          exact Nat.find_min (exists_lt_timePt t ht1) hlt' hlt
      have hval : finalHfun (t, x) = G k (scaleTime k t, x) := dif_pos ht1
      rw [hval]
      rcases le_or_gt k m with hkm | hmk
      · have hle : k + 1 ≤ m + 1 := Nat.add_le_add_right hkm 1
        have htle : (t : ℝ) ≤ timePt (k + 1) := hk_hi.le
        rw [htrunc_le hle (t, x) htle, htrunc_band k (t, x) hk_lo htle]
      · have hmk' : m + 1 ≤ k := hmk
        have htge : timePt (m + 1) ≤ (t : ℝ) :=
          (timePt_strictMono.monotone hmk').trans hk_lo
        rw [(truncH (m + 1)).tail (t, x) htge]
        have hxk : x ∈ (relSkel A k : Set X) := relSkel_mono A (Nat.le_of_lt hmk) hxm
        rw [(G k).eq_fst (scaleTime k t) hxk]
        exact hseq_agree hmk' x (relSkel_mono A (Nat.le_succ m) hxm)
    · have ht_eq : (t : ℝ) = 1 := le_antisymm t.2.2 (not_lt.mp ht1)
      have htge : timePt (m + 1) ≤ (t : ℝ) := by
        rw [ht_eq]
        exact (timePt_lt_one (m + 1)).le
      dsimp only [finalHfun]
      rw [dif_neg ht1, (truncH (m + 1)).tail (t, x) htge, hfinalLimit_eq (m + 1) x (relSkel_mono A (Nat.le_succ m) hxm)]
  have hfinalH_cont : Continuous finalHfun := by
    apply continuous_on_prod_univ finalHfun
    intro m j
    exact ((truncH (m + 2)).map.continuous.comp
      (Continuous.prodMk continuous_fst ((continuous_diskMap m j).comp continuous_snd))).congr
      fun p => (hfinal_eq_trunc (m + 1) p.1 _
        (closedCell_subset_relSkel_succ A m j (mem_image_of_mem _ p.2.2))).symm
  let finalH : C(I × X, Y) := ⟨finalHfun, hfinalH_cont⟩
  let g : C(X, Y) := ⟨fun x => finalH (1, x), finalH.continuous.comp (Continuous.prodMk continuous_const continuous_id)⟩
  refine ⟨g, ?_, ⟨?_⟩⟩
  · intro x _
    dsimp only [g, ContinuousMap.coe_mk, finalH, ContinuousMap.coe_mk, finalHfun]
    rw [dif_neg (by simp)]
    exact (seq (dim x)).hB (hdim_mem x)
  · exact
      { toFun := finalH
        continuous_toFun := finalH.continuous
        map_zero_left := fun x => by
          obtain ⟨m, hm⟩ := hex_dim x
          dsimp only [finalH, ContinuousMap.coe_mk]
          rw [hfinal_eq_trunc m 0 x hm, htrunc_le (Nat.le_add_left 1 m) (0, x) (by norm_num [timePt])]
          change (truncH (0 + 1)).map (0, x) = f x
          rw [htrunc_band 0 (0, x) (by norm_num [timePt]) (by norm_num [timePt]), scaleTime_of_le (by norm_num [timePt])]
          exact (G 0).apply_zero x
        map_one_left := fun _ => rfl
        prop' := fun t x hx => by
          have hx0 : x ∈ (relSkel A 0 : Set X) := by rw [relSkel_zero]; exact hx
          dsimp only [finalH, ContinuousMap.coe_mk]
          rw [hfinal_eq_trunc 0 t x hx0]
          by_cases ht12 : (t : ℝ) ≤ timePt 1
          · rw [htrunc_band 0 (t, x) (by norm_num [timePt]; exact t.2.1) ht12]
            exact (G 0).eq_fst (scaleTime 0 t) hx0
          · have hge : timePt 1 ≤ (t : ℝ) := (not_le.mp ht12).le
            change (truncH 1).map (t, x) = f x
            rw [(truncH 1).tail (t, x) hge]
            exact hseq_agree (Nat.le_succ 0) x hx0 }

end MainProof

end OMA.P_mo_122305

theorem OMA.solution : type_of% @OMA.S_mo_122305.main :=
  OMA.P_mo_122305.main_proof
