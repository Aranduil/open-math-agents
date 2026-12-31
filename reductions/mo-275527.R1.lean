import OMAStatements.S_mo_275527
import Mathlib

-- Reduction mo-275527.R1 of Homotopy type of sphere
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-
A finite-dimensional CW complex with small homotopy groups has a based CW model
in the small universe. We prove this using cellwise compression, including for
uncountably many cells. Low homotopy vanishing follows from relative approximation
in Euclidean space. No map inducing the given abstract comparisons is assumed.

The remaining argument tests a Betti polynomial at one point in the open unit disk.
The sparse inverse estimate below is open. The dyadic scales let it use loop homology
through degree k times 2^k, and allow an additional factor of 2^(2^k/k).

The low-degree comparison and the use of the penultimate Betti number build on
@sunightflower's public notes 1468039 and 1474440 on this problem.
-/

open Set Metric Module
open scoped Topology unitInterval
open OMA.S_mo_275527 (Sphere)
namespace OMA.R_mo_275527_R1
universe u
section

open Topology
open Topology.RelCWComplex
section
variable {X : Type u} [TopologicalSpace X] [T2Space X] {C : Set X} [CWComplex C]
    {Y : Type*}

/-- Continuity on a skeleton can be checked before passing to each cell quotient. -/
theorem continuousSkel [TopologicalSpace Y] {d : ℕ} {f : X → Y}
    (hc : ∀ (m : ℕ), m < d → ∀ j : cell C m,
      ContinuousOn (f ∘ (RelCWComplex.map m j)) (closedBall 0 1)) :
    ContinuousOn f (skeletonLT C d) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  let A := f ⁻¹' t ∩ (skeletonLT C d : Set X)
  refine ⟨A, ?_, (inter_eq_left.mpr inter_subset_right).symm⟩
  apply CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (C := C)
    (fun _ hx => (skeletonLT C d).subset_complex hx.2)
  intro m _ j
  by_cases hm : m < d
  · right
    let φ := (RelCWComplex.map m j : (Fin m → ℝ) → X)
    have hsub : closedCell m j ⊆ (skeletonLT C d : Set X) :=
      (closedCell_subset_skeletonLT m j).trans (skeletonLT_mono (by exact_mod_cast hm))
    obtain ⟨v, hv, heq⟩ := continuousOn_iff_isClosed.mp (hc m hm j) _ ht
    have hA : A ∩ closedCell m j = φ '' (v ∩ closedBall 0 1) := by
      rw [← heq]
      ext x
      constructor
      · rintro ⟨⟨hx, -⟩, z, hz, rfl⟩
        exact ⟨z, ⟨hx, hz⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hb⟩, rfl⟩
        have hmj : φ z ∈ closedCell m j := ⟨z, hb, rfl⟩
        exact ⟨⟨hz, hsub hmj⟩, hmj⟩
    rw [hA]
    exact ((isCompact_closedBall _ _ |>.inter_left hv).image_of_continuousOn
      ((RelCWComplex.continuousOn m j).mono inter_subset_right)).isClosed
  · left
    exact (disjoint_skeletonLT_openCell (by exact_mod_cast le_of_not_gt hm)).mono_left
      inter_subset_right

/-- Extend previously chosen values by attaching an entire layer of cells. -/
theorem attach {m : ℕ} (f : X → Y) (a : cell C m → (Fin m → ℝ) → Y)
    (ha : ∀ i, EqOn (a i) (f ∘ RelCWComplex.map m i) (sphere 0 1)) :
    ∃ g : X → Y, EqOn g f (skeletonLT C m) ∧
      ∀ i, EqOn (g ∘ RelCWComplex.map m i) (a i) (closedBall 0 1) := by
  classical
  let g := fun x => if h : ∃ i : cell C m, x ∈ openCell m i then
    a h.choose ((RelCWComplex.map m h.choose).symm x) else f x
  have hf : EqOn g f (skeletonLT C m) := by
    intro x hx
    have hn : ¬ ∃ i : cell C m, x ∈ openCell m i := by
      rintro ⟨i, hi⟩
      exact (disjoint_skeletonLT_openCell (j := i) le_rfl).notMem_of_mem_left hx hi
    exact dif_neg hn
  refine ⟨g, hf, ?_⟩
  intro i z hz
  rw [← ball_union_sphere] at hz
  rcases hz with hz|hz
  · let φ := RelCWComplex.map m i
    have hi : φ z ∈ openCell m i := ⟨z, hz, rfl⟩
    have h : ∃ j : cell C m, φ z ∈ openCell m j := ⟨i, hi⟩
    have he : h.choose = i := eq_of_heq (Sigma.mk.inj
      (eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨_, h.choose_spec, hi⟩))).2
    change g (φ z) = _
    unfold g
    rw [dif_pos h, he, (RelCWComplex.map m i).left_inv]
    rwa [RelCWComplex.source_eq]
  · exact (hf (cellFrontier_subset_skeletonLT m i ⟨z, hz, rfl⟩)).trans (ha i hz).symm

end

variable {m : ℕ} {X : Type u} [TopologicalSpace X]

/-- A retraction onto the bottom and sides, leaving the boundary fixed. -/
theorem cylRet (m : ℕ) :
    ∃ R : C(I × ↥(closedBall (0 : Fin m → ℝ) 1), I × ↥(closedBall (0 : Fin m → ℝ) 1)),
      (∀ z, R (0,z) = (0,z)) ∧
      (∀ t z, z ∈ {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} → R (t,z) = (t,z)) ∧
      (∀ y, (R y).1 = 0 ∨ (R y).2 ∈ {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1}) := by
  let a (y : I × ↥(closedBall (0 : Fin m → ℝ) 1)) := 1 - (y.1 : ℝ)/2
  let b (y : I × ↥(closedBall (0 : Fin m → ℝ) 1)) := max (a y) ‖y.2.val‖
  have ha : Continuous a := by unfold a; fun_prop
  have hb : Continuous b := by unfold b; fun_prop
  have hap (y) : 0 < a y := by unfold a; linarith [y.1.property.2]
  have hbp (y) : 0 < b y := lt_of_lt_of_le (hap y) (le_max_left _ _)
  let r (y : I × ↥(closedBall (0 : Fin m → ℝ) 1)) := (b y)⁻¹ • y.2.val
  have hr (y) : ‖r y‖ = (b y)⁻¹ * ‖y.2.val‖ := by
    exact (norm_smul _ _).trans (by rw [Real.norm_of_nonneg (by exact inv_nonneg.mpr (hbp y).le)])
  have hmem (y) : r y ∈ closedBall (0 : Fin m → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, hr, inv_mul_le_iff₀ (hbp y), mul_one]
    exact le_max_right _ _
  let s (y : I × ↥(closedBall (0 : Fin m → ℝ) 1)) := projIcc 0 1 zero_le_one (2 - 2 * a y / b y)
  have hs : Continuous s := by
    apply continuous_projIcc.comp
    exact continuous_const.sub ((continuous_const.mul ha).div hb (fun y => (hbp y).ne'))
  have hc : Continuous r := (hb.inv₀ fun y => (hbp y).ne').smul
    (continuous_subtype_val.comp continuous_snd)
  refine ⟨⟨fun y => (s y, ⟨r y, hmem y⟩), hs.prodMk (hc.subtype_mk _)⟩, ?_, ?_, ?_⟩
  · intro z
    have hb0 : b (0,z) = 1 := by
      simp [b,a,max_eq_left (mem_closedBall_zero_iff.mp z.property)]
    apply Prod.ext
    · change s _ = 0
      apply Subtype.ext
      norm_num [s,a,hb0,coe_projIcc]
    · apply Subtype.ext
      change r (0,z) = _
      simp [r,hb0]
  · intro t z hz
    change ‖z.val‖ = 1 at hz
    have hb1 : b (t,z) = 1 := by
      unfold b
      rw [show ‖(t,z).2.val‖ = 1 from hz, max_eq_right (by unfold a; simp; linarith [t.property.1])]
    apply Prod.ext
    · change s (t,z) = t
      unfold s
      rw [hb1, show 2 - 2 * a (t,z) / 1 = (t : ℝ) by unfold a; simp; ring, projIcc_val]
    · apply Subtype.ext
      change r (t,z) = z.val
      simp [r,hb1]
  · intro y
    rcases le_total ‖y.2.val‖ (a y) with h|h
    · left
      change s y = 0
      have he : 2 * a y / b y = 2 := by
        rw [show b y = a y from max_eq_left h, mul_div_cancel_right₀ _ (hap y).ne']
      apply Subtype.ext
      simp [s, he]
    · right
      change ‖r y‖ = 1
      rw [hr, ← show b y = ‖y.2.val‖ from max_eq_right h, inv_mul_cancel₀ (hbp y).ne']

/-- Extend a motion prescribed on the boundary. -/
theorem moveDisk (f : C(↥(closedBall (0 : Fin m → ℝ) 1),X)) (b : ↥(closedBall (0 : Fin m → ℝ) 1) → C(I,X)) (hb : ContinuousOn b {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1})
    (h0 : ∀ z ∈ {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1}, b z 0 = f z) :
    ∃ (q : C(↥(closedBall (0 : Fin m → ℝ) 1),X)) (H : f.Homotopy q), ∀ t z, z ∈ {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} → H (t,z) = b z t := by
  obtain ⟨R, R0, Rs, Rr⟩ := cylRet m
  let G (y : I × ↥(closedBall (0 : Fin m → ℝ) 1)) := if y.1 = 0 then f y.2 else b y.2 y.1
  have hG (t) (z) (hz : z ∈ {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1}) : G (t,z) = b z t := by
    by_cases ht : t = 0
    · simp [G, ht, h0 z hz]
    · simp [G, ht]
  have hbot : ContinuousOn G {y | y.1 = 0} := by
    apply (f.continuous.comp continuous_snd).continuousOn.congr
    intro y hy
    exact if_pos hy
  have hside : ContinuousOn G {y | y.2 ∈ {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1}} := by
    apply ((hb.comp (continuous_snd.continuousOn) (fun _ h => h)).eval
      continuous_fst.continuousOn).congr
    exact fun y hy => hG y.1 y.2 hy
  have hrim : IsClosed ({w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} : Set (↥(closedBall (0 : Fin m → ℝ) 1))) :=
    isClosed_eq continuous_subtype_val.norm continuous_const
  have hc : Continuous (G ∘ R) := (hbot.union_of_isClosed hside
    (isClosed_eq continuous_fst continuous_const) (hrim.preimage continuous_snd)).comp_continuous
      R.continuous Rr
  refine ⟨⟨fun z => G (R (1,z)), hc.comp (continuous_const.prodMk continuous_id)⟩,
    ⟨⟨G ∘ R, hc⟩, fun z => ?_, fun _ => rfl⟩, ?_⟩
  · change G (R (0,z)) = f z
    rw [R0]; exact if_pos rfl
  · intro t z hz
    change G (R (t,z)) = b z t
    rw [Rs t z hz, hG t z hz]

/-- Two deformations with the same side trace and endpoint agree up to homotopy rel boundary. -/
theorem cancelTop {f g k : C(↥(closedBall (0 : Fin m → ℝ) 1),X)} (H : f.Homotopy k) (K : g.Homotopy k)
    (h : ∀ t z, z ∈ {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} → H (t,z) = K (t,z)) : f.HomotopicRel g {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} := by
  obtain ⟨R, R0, Rs, Rr⟩ := cylRet m
  let F (y : I × ↥(closedBall (0 : Fin m → ℝ) 1)) : I × ↥(closedBall (0 : Fin m → ℝ) 1) :=
    (projIcc 0 1 zero_le_one ((y.1 : ℝ) - ((R y).1 : ℝ)), (R y).2)
  have hc : Continuous F := by
    exact (continuous_projIcc.comp ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp R.continuous.fst))).prodMk R.continuous.snd
  have hF0 (z) : F (0,z) = (0,z) := by simp [F,R0]
  have hFs (t) (z) (hz : z ∈ {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1}) : F (t,z) = (0,z) := by simp [F,Rs t z hz]
  let q : C(↥(closedBall (0 : Fin m → ℝ) 1),X) := ⟨fun z => H (F (1,z)),
    H.continuous.comp (hc.comp (continuous_const.prodMk continuous_id))⟩
  have hfq : f.HomotopicRel q {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} := by
    refine ⟨{ toFun := fun y => H (F y), continuous_toFun := H.continuous.comp hc,
              map_zero_left := fun z => ?_, map_one_left := fun _ => rfl,
              prop' := fun t z hz => ?_ }⟩
    · rw [hF0, H.apply_zero]
    · change H (F (t,z)) = f z
      rw [hFs _ _ hz, H.apply_zero]
  apply hfq.trans
  apply ContinuousMap.HomotopicRel.symm
  refine ⟨{ toFun := fun y => K (F y), continuous_toFun := K.continuous.comp hc,
            map_zero_left := fun z => ?_, map_one_left := fun z => ?_,
            prop' := fun t z hz => ?_ }⟩
  · rw [hF0, K.apply_zero]
  · change K (F (1,z)) = H (F (1,z))
    rcases Rr (1,z) with h0|hr
    · have h1 : (F (1,z)).1 = 1 := by simp [F, h0]
      change K ((F (1,z)).1, (F (1,z)).2) = H ((F (1,z)).1, (F (1,z)).2)
      rw [h1, K.apply_one, H.apply_one]
    · exact (h _ _ hr).symm
  · change K (F (t,z)) = g z
    rw [hFs _ _ hz, K.apply_zero]

theorem cancelSide {f g a b : C(↥(closedBall (0 : Fin m → ℝ) 1),X)} (H : f.Homotopy a) (K : g.Homotopy b)
    (h : ∀ t z, z ∈ {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} → H (t,z) = K (t,z)) (hab : a.HomotopicRel b {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1}) :
    f.HomotopicRel g {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} := by
  obtain ⟨T⟩ := hab
  apply cancelTop (H.trans T.toHomotopy) (K.trans (ContinuousMap.Homotopy.refl b))
  intro t z hz
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split
  · exact h _ z hz
  · exact T.eq_snd _ hz

theorem cubeDisk (m : ℕ) :
    ∃ e : (Fin m → I) ≃ₜ ↥(closedBall (0 : Fin m → ℝ) 1), ∀ z, e z ∈ {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} ↔ z ∈ Cube.boundary (Fin m) := by
  let p (z : Fin m → I) (i : Fin m) : ℝ := 2 * (z i : ℝ) - 1
  have hp (z) : p z ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_le]
    unfold p
    constructor <;> linarith [(z i).property.1, (z i).property.2]
  let q (w : ↥(closedBall (0 : Fin m → ℝ) 1)) (i : Fin m) : I := ⟨(w.val i + 1)/2, by
    have hh := (pi_norm_le_iff_of_nonneg zero_le_one).mp
      (mem_closedBall_zero_iff.mp w.property) i
    rw [Real.norm_eq_abs, abs_le] at hh
    constructor <;> linarith⟩
  let e : (Fin m → I) ≃ₜ ↥(closedBall (0 : Fin m → ℝ) 1) := {
    toFun := fun z => ⟨p z, hp z⟩
    invFun := q
    left_inv := by
      intro z; funext i; apply Subtype.ext
      change (2 * (z i : ℝ) - 1 + 1) / 2 = _
      ring
    right_inv := by
      intro w; apply Subtype.ext; funext i
      change 2 * ((w.val i + 1) / 2) - 1 = _
      ring
    continuous_toFun := by unfold p; fun_prop
    continuous_invFun := by
      apply continuous_pi
      intro i
      have hw : Continuous (fun w : ↥(closedBall (0 : Fin m → ℝ) 1) => w.val i) :=
        (continuous_apply i).comp continuous_subtype_val
      exact ((hw.add (continuous_const (y := (1:ℝ)))).div_const (2:ℝ)).subtype_mk _ }
  refine ⟨e, fun z => ?_⟩
  change ‖p z‖ = 1 ↔ ∃ i, z i = 0 ∨ z i = 1
  constructor
  · intro he
    by_contra! h
    have hl : ‖p z‖ < 1 := by
      apply (pi_norm_lt_iff zero_lt_one).mpr
      intro i
      have h0 : 0 < (z i : ℝ) :=
        lt_of_le_of_ne (z i).property.1 fun h0 => (h i).1 (Subtype.ext h0.symm)
      have h1 : (z i : ℝ) < 1 :=
        lt_of_le_of_ne (z i).property.2 fun h1 => (h i).2 (Subtype.ext h1)
      rw [Real.norm_eq_abs, abs_lt]; unfold p
      constructor <;> linarith
    exact hl.ne he
  · rintro ⟨i, hi⟩
    refine le_antisymm (mem_closedBall_zero_iff.mp (hp z))
      (le_trans ?_ (norm_le_pi_norm (p z) i))
    rcases hi with h|h <;> norm_num [p,h]

/-- All fillings of a fixed boundary can be labelled by elements of the homotopy group.
Transport them along the same boundary motion, then cancel that motion after comparing cubes. -/
theorem classify (m : ℕ) (x : X) [PathConnectedSpace X] (v : C(↥(closedBall (0 : Fin m → ℝ) 1),X)) :
    ∃ l : {f : C(↥(closedBall (0 : Fin m → ℝ) 1),X) // EqOn f v {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1}} → HomotopyGroup.Pi m X x,
      ∀ f g, l f = l g → f.val.HomotopicRel g.val {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} := by
  let a : ↥(closedBall (0 : Fin m → ℝ) 1) := ⟨0, mem_closedBall_self zero_le_one⟩
  let c : I × ↥(closedBall (0 : Fin m → ℝ) 1) → ↥(closedBall (0 : Fin m → ℝ) 1) := fun y =>
    ⟨(1 - (y.1 : ℝ)) • y.2.val, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr y.1.property.2)]
      exact mul_le_one₀ (sub_le_self _ y.1.property.1) (norm_nonneg _)
        (mem_closedBall_zero_iff.mp y.2.property))⟩
  have hv : v.Homotopic (ContinuousMap.const (↥(closedBall (0 : Fin m → ℝ) 1)) (v a)) := by
    refine ⟨⟨⟨v ∘ c, v.continuous.comp (by unfold c; fun_prop)⟩, ?_, ?_⟩⟩
    · intro z
      change v (c (0,z)) = v z
      congr 1; apply Subtype.ext; simp [c]
    · intro z
      change v (c (1,z)) = v a
      congr 1; apply Subtype.ext; simp [c,a]
  let : Nonempty (↥(closedBall (0 : Fin m → ℝ) 1)) := ⟨a⟩
  obtain ⟨H⟩ := hv.trans (ContinuousMap.homotopic_const_iff.mpr
    (show Joined (v a) x from ⟨PathConnectedSpace.somePath _ _⟩))
  let b := (H.toContinuousMap.comp ContinuousMap.prodSwap).curry
  choose q K hK using fun f : {f : C(↥(closedBall (0 : Fin m → ℝ) 1),X) // EqOn f v {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1}} =>
    moveDisk f.val b b.continuous.continuousOn
      (fun z hz => (H.apply_zero z).trans (f.property hz).symm)
  obtain ⟨e, he⟩ := cubeDisk m
  let L : {f : C(↥(closedBall (0 : Fin m → ℝ) 1),X) // EqOn f v {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1}} → GenLoop (Fin m) X x := fun f =>
    ⟨(q f).comp ⟨e,e.continuous⟩, fun z hz =>
      ((K f).apply_one _).symm.trans ((hK f 1 _ ((he z).mpr hz)).trans (H.apply_one _))⟩
  refine ⟨fun f => ⟦L f⟧, ?_⟩
  intro f g heq
  apply cancelSide (K f) (K g) (fun t z hz => (hK f t z hz).trans (hK g t z hz).symm)
  have h : GenLoop.Homotopic (L f) (L g) := Quotient.exact heq
  obtain ⟨T⟩ := h
  refine ⟨{ toFun := fun y => T (y.1,e.symm y.2),
            continuous_toFun := T.continuous.comp
              (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)),
            map_zero_left := fun z => ?_, map_one_left := fun z => ?_,
            prop' := fun t z hz => ?_ }⟩
  · rw [T.apply_zero]; change q f (e (e.symm z)) = _; rw [e.apply_symm_apply]
  · rw [T.apply_one]; change q g (e (e.symm z)) = _; rw [e.apply_symm_apply]
  · have hz' : e.symm z ∈ Cube.boundary (Fin m) :=
      (he _).mp (by rwa [e.apply_symm_apply])
    change T (t,e.symm z) = _
    rw [T.eq_fst t hz']; change q f (e (e.symm z)) = _; rw [e.apply_symm_apply]

theorem representative (x : X) [PathConnectedSpace X] [Small.{0} (HomotopyGroup.Pi m X x)]
    (v : C(↥(closedBall (0 : Fin m → ℝ) 1),X)) :
    ∃ B : Set X, Small.{0} B ∧ ∀ f : C(↥(closedBall (0 : Fin m → ℝ) 1),X), EqOn f v {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} →
      ∃ g : C(↥(closedBall (0 : Fin m → ℝ) 1),X), f.HomotopicRel g {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} ∧ range g ⊆ B := by
  obtain ⟨l,hl⟩ := classify m x v
  let r := Function.surjInv (rangeFactorization_surjective (f := l))
  let B : Set X := ⋃ i, range (r i).val
  refine ⟨B, by unfold B; infer_instance, ?_⟩
  intro f hf
  let z : {g : C(↥(closedBall (0 : Fin m → ℝ) 1),X) // EqOn g v {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1}} := ⟨f,hf⟩
  let i := rangeFactorization l z
  have hi : l (r i) = l z :=
    congrArg Subtype.val (Function.surjInv_eq (rangeFactorization_surjective (f := l)) i)
  exact ⟨(r i).val, hl z (r i) hi.symm, subset_iUnion (fun j => range (r j).val) i⟩

theorem smallFill (m : ℕ) (x : X) [PathConnectedSpace X] [Small.{0} (HomotopyGroup.Pi m X x)]
    (A : Set X) [Small.{0} A] :
    ∃ B : Set X, Small.{0} B ∧ ∀ f : C(↥(closedBall (0 : Fin m → ℝ) 1),X), MapsTo f {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} A →
      ∃ g : C(↥(closedBall (0 : Fin m → ℝ) 1),X), f.HomotopicRel g {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} ∧ range g ⊆ B := by
  let F := {f : C(↥(closedBall (0 : Fin m → ℝ) 1),X) // MapsTo f {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} A}
  let l : F → (↥({w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} : Set (↥(closedBall (0 : Fin m → ℝ) 1))) → A) := fun f z => ⟨f.val z, f.property z.property⟩
  let r := Function.surjInv (rangeFactorization_surjective (f := l))
  choose B hB hf using fun i => representative x (r i).val
  have : ∀ i, Small.{0} (B i) := hB
  refine ⟨⋃ i, B i, by infer_instance, ?_⟩
  intro f ha
  let z : F := ⟨f,ha⟩
  let i := rangeFactorization l z
  have hi : l (r i) = l z :=
    congrArg Subtype.val (Function.surjInv_eq (rangeFactorization_surjective (f := l)) i)
  have he : EqOn f (r i).val {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} :=
    fun a h => congrArg Subtype.val (congrFun hi.symm ⟨a,h⟩)
  obtain ⟨g,hg,hs⟩ := hf i f he
  exact ⟨g,hg,hs.trans (subset_iUnion B i)⟩

theorem compressCell (x : X) [PathConnectedSpace X] [Small.{0} (HomotopyGroup.Pi m X x)]
    (A : Set X) [Small.{0} A] :
    ∃ B : Set X, Small.{0} B ∧
      ∀ (φ : (Fin m → ℝ) → X) (p : (Fin m → ℝ) → C(I,X)),
        ContinuousOn φ (closedBall 0 1) → ContinuousOn p (sphere 0 1) →
        (∀ z ∈ sphere (0 : Fin m → ℝ) 1, p z 0 = φ z ∧ p z 1 ∈ A) →
        ∃ a : (Fin m → ℝ) → C(I,X), ContinuousOn a (closedBall 0 1) ∧
          (∀ z ∈ sphere (0 : Fin m → ℝ) 1, ∀ t : I, a z t = p z (projIcc 0 1 zero_le_one (2*t))) ∧
          ∀ z ∈ closedBall 0 1, a z 0 = φ z ∧ a z 1 ∈ B := by
  obtain ⟨B,hB,hfill⟩ := smallFill m x A
  refine ⟨B,hB,?_⟩
  intro φ p hφ hp h
  let f : C(↥(closedBall (0 : Fin m → ℝ) 1),X) := ⟨_, hφ.domRestrict⟩
  have hr (z : ↥(closedBall (0 : Fin m → ℝ) 1)) (hz : z ∈ {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1}) : z.val ∈ sphere (0 : Fin m → ℝ) 1 :=
    mem_sphere_zero_iff_norm.mpr hz
  obtain ⟨q,H,hH⟩ := moveDisk f (p ∘ Subtype.val)
    (hp.comp continuous_subtype_val.continuousOn (fun z hz => hr z hz))
    (fun z hz => (h _ (hr z hz)).1)
  have hm : MapsTo q {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} A := by
    intro z hz
    rw [← H.apply_one z, hH 1 z hz]
    exact (h _ (hr z hz)).2
  obtain ⟨g,⟨T⟩,hg⟩ := hfill q hm
  let K := H.trans T.toHomotopy
  let b := (K.toContinuousMap.comp ContinuousMap.prodSwap).curry
  classical
  let r (z : Fin m → ℝ) : ↥(closedBall (0 : Fin m → ℝ) 1) := if h : z ∈ closedBall 0 1 then ⟨z,h⟩ else
    ⟨0,mem_closedBall_self zero_le_one⟩
  have hr' (z) (hz : z ∈ closedBall (0 : Fin m → ℝ) 1) : r z = ⟨z,hz⟩ := dif_pos hz
  refine ⟨b ∘ r, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert b.continuous using 1
    funext z
    exact congrArg b (hr' z z.property)
  · intro z hz t
    let w : ↥(closedBall (0 : Fin m → ℝ) 1) := ⟨z,sphere_subset_closedBall hz⟩
    have hw : w ∈ {w : ↥(closedBall (0 : Fin m → ℝ) 1) | ‖w.val‖ = 1} := mem_sphere_zero_iff_norm.mp hz
    rw [Function.comp_apply,hr' z w.property]
    change K (t,w) = _
    unfold K
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    next ht =>
      rw [hH _ w hw]
      change p z _ = p z _
      congr 1
      apply Subtype.ext
      rw [coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith [t.property.1])]
    next ht =>
      have he : projIcc 0 1 zero_le_one (2 * (t : ℝ)) = 1 := by
        apply Subtype.ext
        rw [coe_projIcc, min_eq_left (by linarith), max_eq_right zero_le_one]
        rfl
      rw [he]
      exact (T.eq_fst _ hw).trans ((H.apply_one w).symm.trans (hH _ w hw))
  · intro z hz
    rw [Function.comp_apply,hr' z hz]
    exact ⟨K.apply_zero _, (K.apply_one _).symm ▸ (range_subset_iff.mp hg ⟨z,hz⟩)⟩

section
variable [T2Space X] {C : Set X} [CWComplex C] [PathConnectedSpace X]

/-- At each layer choose a small set of endpoint values for all cells together.
Pausing the old homotopy in the second half gives time to switch to the chosen representatives.
Cells meeting K in their interiors stay fixed. -/
theorem compressSkel (x : X) [∀ m, Small.{0} (HomotopyGroup.Pi m X x)] (K : Set X) [Small.{0} K]
    (hk : ∀ n (i : cell C n), (∃ z ∈ openCell n i, z ∈ K) → closedCell n i ⊆ K) (d : ℕ) :
    ∃ (A : Set X) (f : X → C(I,X)), Small.{0} A ∧ ContinuousOn f (skeletonLT C d) ∧
      ∀ z ∈ (skeletonLT C d : Set X), f z 0 = z ∧ f z 1 ∈ A ∧ (z ∈ K → ∀ t, f z t = z) := by
  induction d with
  | zero =>
    refine ⟨{x}, fun _ => ContinuousMap.const I x, by infer_instance, continuousOn_const, ?_⟩
    simp [CWComplex.skeletonLT_zero_eq_empty]
  | succ d ih =>
    obtain ⟨A,f,hA,hfc,hfp⟩ := ih
    obtain ⟨B,hB,he⟩ := compressCell (m := d) x A
    let τ : C(I,I) := ⟨fun t => projIcc 0 1 zero_le_one (2*(t:ℝ)),
      continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)⟩
    let f' : X → C(I,X) := fun z => (f z).comp τ
    have hf' : ContinuousOn f' (skeletonLT C d) :=
      (ContinuousMap.continuous_precomp τ).comp_continuousOn hfc
    have hb (i : cell C d) : MapsTo (RelCWComplex.map d i) (sphere 0 1)
        (skeletonLT C d : Set X) := fun z hz =>
      cellFrontier_subset_skeletonLT d i ⟨z, hz, rfl⟩
    have oneCell (i : cell C d) :
        ∃ a : (Fin d → ℝ) → C(I,X), ContinuousOn a (closedBall 0 1) ∧
          EqOn a (f' ∘ RelCWComplex.map d i) (sphere 0 1) ∧
          ∀ z ∈ ball (0 : Fin d → ℝ) 1, a z 0 = RelCWComplex.map d i z ∧
            a z 1 ∈ B ∪ K ∧ (RelCWComplex.map d i z ∈ K → ∀ t, a z t = RelCWComplex.map d i z) := by
      let φ := RelCWComplex.map d i
      by_cases hki : ∃ z ∈ openCell d i, z ∈ K
      · have hm (z) (hz : z ∈ closedBall 0 1) : φ z ∈ K := hk d i hki ⟨z,hz,rfl⟩
        refine ⟨fun z => ContinuousMap.const I (φ z), ?_, ?_, ?_⟩
        · exact ContinuousMap.continuous_const'.comp_continuousOn
            (RelCWComplex.continuousOn d i)
        · intro z hz
          apply ContinuousMap.ext
          intro t
          exact ((hfp _ (hb i hz)).2.2 (hm z (sphere_subset_closedBall hz)) (τ t)).symm
        · exact fun z hz => ⟨rfl,Or.inr (hm z (ball_subset_closedBall hz)),fun _ _ => rfl⟩
      · obtain ⟨a,hca,ha,hpa⟩ := he φ (f ∘ φ) (RelCWComplex.continuousOn d i)
          (hfc.comp ((RelCWComplex.continuousOn d i).mono sphere_subset_closedBall) (hb i))
          (fun z hz => ⟨(hfp _ (hb i hz)).1,(hfp _ (hb i hz)).2.1⟩)
        refine ⟨a,hca,fun z hz => ContinuousMap.ext (ha z hz), ?_⟩
        intro z hz
        obtain ⟨h0,h1⟩ := hpa z (ball_subset_closedBall hz)
        exact ⟨h0,Or.inl h1,fun h => (hki ⟨_,⟨z,hz,rfl⟩,h⟩).elim⟩
    choose a hac ha hap using oneCell
    obtain ⟨g, hgf, hga⟩ := attach f' a ha
    refine ⟨A ∪ (B ∪ K), g, by infer_instance, continuousSkel ?_, ?_⟩
    · intro m hm i
      rcases Nat.lt_succ_iff.mp hm |>.eq_or_lt with rfl|hlt
      · exact (hac i).congr (hga i)
      have hs : MapsTo (RelCWComplex.map m i) (closedBall 0 1)
          (skeletonLT C d : Set X) := fun z hz =>
        skeletonLT_mono (by exact_mod_cast hlt : (m : ℕ∞) + 1 ≤ d)
          (closedCell_subset_skeletonLT m i ⟨z, hz, rfl⟩)
      exact (hf'.comp (RelCWComplex.continuousOn m i) hs).congr (hgf.comp_right hs)
    · intro x hx
      rw [← CWComplex.iUnion_openCell_eq_skeletonLT] at hx
      simp only [mem_iUnion] at hx
      obtain ⟨m, hm, i, z, hz, rfl⟩ := hx
      rcases Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hm) |>.eq_or_lt with rfl|hlt
      · have he := hga i (ball_subset_closedBall hz)
        rw [Function.comp_apply] at he
        rw [he]
        obtain ⟨hu,hv,hw⟩ := hap i z hz
        exact ⟨hu,Or.inr hv,hw⟩
      have hs := skeletonLT_mono (by exact_mod_cast hlt : (m : ℕ∞) + 1 ≤ d)
        (openCell_subset_skeletonLT m i ⟨z, hz, rfl⟩)
      rw [hgf hs]
      have h0 : τ 0 = 0 := by apply Subtype.ext; norm_num [τ,coe_projIcc]
      have h1 : τ 1 = 1 := by apply Subtype.ext; norm_num [τ,coe_projIcc]
      simp only [f', ContinuousMap.comp_apply, h0, h1]
      exact ⟨(hfp _ hs).1, Or.inl (hfp _ hs).2.1,fun hk t => (hfp _ hs).2.2 hk (τ t)⟩

theorem compressCW [CWComplex (univ : Set X)] [CWComplex.FiniteDimensional (univ : Set X)]
    (x : X) [∀ m, Small.{0} (HomotopyGroup.Pi m X x)]
    (K : Set X) [Small.{0} K]
    (hk : ∀ n (i : cell (univ : Set X) n), (∃ z ∈ openCell n i, z ∈ K) → closedCell n i ⊆ K) :
    ∃ (A : Set X) (f : C(X,C(I,X))), Small.{0} A ∧ ∀ z, f z 0 = z ∧ f z 1 ∈ A ∧ (z ∈ K → ∀ t, f z t = z) := by
  let U := (univ : Set X)
  obtain ⟨d, hd⟩ := Filter.eventually_atTop.1
    (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := U) (D := ∅))
  have hsub : U ⊆ (skeletonLT U d : Set X) := by
    intro x hx
    rw [← CWComplex.iUnion_openCell_eq_complex (C := U)] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨m, i, hi⟩ := hx
    have hm : m < d := by
      by_contra! he
      exact (hd m he).false i
    exact skeletonLT_mono (by exact_mod_cast hm : (m : ℕ∞) + 1 ≤ d)
      (openCell_subset_skeletonLT m i hi)
  obtain ⟨A,f,hA,hc,hf⟩ := compressSkel (C := U) x K hk d
  exact ⟨A,⟨f,continuousOn_univ.mp (hc.mono hsub)⟩,hA,fun z => hf z (hsub (mem_univ _))⟩
end

section
variable {X : Type u}

theorem smallClosure (A : Set X) [Small.{0} A] (F : X → Set X) (hF : ∀ z, Small.{0} (F z)) :
    ∃ B : Set X, Small.{0} B ∧ A ⊆ B ∧ ∀ z ∈ B, F z ⊆ B := by
  let step (U : Set X) := ⋃ z : U, F z.val
  let B (n : ℕ) := step^[n] A
  have hb (n : ℕ) : Small.{0} (B n) := by
    induction n with
    | zero => exact ‹Small.{0} A›
    | succ n ih =>
      rw [show B (n+1) = step (B n) from Function.iterate_succ_apply' _ _ _]
      unfold step
      infer_instance
  refine ⟨⋃ n, B n, by infer_instance, subset_iUnion B 0, ?_⟩
  intro z hz
  obtain ⟨n, hn⟩ := mem_iUnion.mp hz
  apply Subset.trans _ (subset_iUnion B (n+1))
  rw [show B (n+1) = step (B n) from Function.iterate_succ_apply' _ _ _]
  exact subset_iUnion (fun i : B n => F i.val) ⟨z,hn⟩

variable [TopologicalSpace X] [CWComplex (univ : Set X)]

theorem smallHull (A : Set X) [Small.{0} A] (F : X → Set X) (hF : ∀ z, Small.{0} (F z)) :
    ∃ B : Set X, Small.{0} B ∧ A ⊆ B ∧ (∀ z ∈ B, F z ⊆ B) ∧
      ∀ n (i : cell (univ : Set X) n), (∃ z ∈ openCell n i, z ∈ B) → closedCell n i ⊆ B := by
  have h (z : X) : ∃ j : Σ n, cell (univ : Set X) n, z ∈ openCell j.1 j.2 := by
    have hz := mem_univ z
    rw [← CWComplex.iUnion_openCell_eq_complex (C := univ)] at hz
    simp only [mem_iUnion] at hz
    obtain ⟨n,i,hi⟩ := hz
    exact ⟨⟨n,i⟩,hi⟩
  choose j hj using h
  have hs (z : X) : Small.{0} (closedCell (j z).1 (j z).2) := by
    unfold closedCell; infer_instance
  obtain ⟨B,hB,hAB,hcl⟩ := smallClosure A (fun z => F z ∪ closedCell (j z).1 (j z).2)
    (fun z => small_union _ _)
  refine ⟨B,hB,hAB,fun z hz => subset_union_left.trans (hcl z hz),?_⟩
  rintro n i ⟨z,hz,hzb⟩
  have he : (⟨n,i⟩ : Σ n, cell (univ : Set X) n) = j z :=
    eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨z,hz,hj z⟩)
  have hc : ∀ a : Σ n, cell (univ : Set X) n, a = j z → closedCell a.1 a.2 ⊆ B := by
    rintro a rfl
    exact subset_union_right.trans (hcl z hzb)
  exact hc _ he

/-- Take a small subcomplex containing the endpoint image and invariant under the homotopy.
Intersecting a closed cell need not force its inclusion, so the closure test uses open cells. -/
theorem smallModel [T2Space X] [CWComplex.FiniteDimensional (univ : Set X)] [PathConnectedSpace X]
    (x : X) [∀ m, Small.{0} (HomotopyGroup.Pi m X x)] :
    ∃ (B : Set X) (_ : Small.{0} B) (_ : CWComplex B) (_ : CWComplex.FiniteDimensional B)
      (f : C(X,C(I,X))), x ∈ B ∧ (∀ t, f x t = x) ∧
        (∀ z, f z 0 = z ∧ f z 1 ∈ B) ∧ (∀ z ∈ B, ∀ t, f z t ∈ B) := by
  obtain ⟨K,hK,hx,-,hc⟩ := smallHull ({x} : Set X) (fun _ => ∅) (by intro; infer_instance)
  obtain ⟨A,f,hA,hf⟩ := compressCW x K hc
  obtain ⟨B,hB,hAB,hFB,hcl⟩ := smallHull (A ∪ {x}) (fun z => range (f z))
    (fun z => by infer_instance)
  let J (n : ℕ) : Set (cell (univ : Set X) n) := {i | ∃ z ∈ openCell n i, z ∈ B}
  have hU : ⋃ n, ⋃ j : J n, openCell n j.val = B := by
    apply Subset.antisymm
    · exact iUnion_subset fun n => iUnion_subset fun i =>
        (openCell_subset_closedCell _ _).trans (hcl n i.val i.property)
    · intro z hz
      have hzu := mem_univ z
      rw [← CWComplex.iUnion_openCell_eq_complex (C := univ)] at hzu
      simp only [mem_iUnion] at hzu ⊢
      obtain ⟨n,i,hi⟩ := hzu
      exact ⟨n,⟨i,z,hi,hz⟩,hi⟩
  let E := CWComplex.Subcomplex.mk' (univ : Set X) B J
    (fun n i => hcl n i.val i.property) hU
  let hE : CWComplex (E : Set X) := CWComplex.Subcomplex.instCWComplex E
  have hd : CWComplex.FiniteDimensional (E : Set X) :=
    RelCWComplex.Subcomplex.finiteDimensional_subcomplex_of_finiteDimensional E
  refine ⟨B,hB,hE,hd,f,hAB (Or.inr rfl),(hf x).2.2 (hx rfl), ?_, ?_⟩
  · exact fun z => ⟨(hf z).1,hAB (Or.inl (hf z).2.1)⟩
  · exact fun z hz t => hFB z hz (mem_range_self t)

end

open Topology Topology.RelCWComplex
section
variable {X : Type u} [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    {B : Set X} [CWComplex B]

theorem smallCells [Small.{0} B] (n : ℕ) : Small.{0} (cell B n) := by
  let c (i : cell B n) : B := ⟨RelCWComplex.map n i 0,
    closedCell_subset_complex n i (map_zero_mem_closedCell n i)⟩
  apply small_of_injective (f := c)
  intro i j hij
  have h : ¬ Disjoint (openCell n i) (openCell n j) :=
    not_disjoint_iff.mpr ⟨(c i).val,map_zero_mem_openCell n i,
      by rw [hij]; exact map_zero_mem_openCell n j⟩
  exact eq_of_heq (Sigma.mk.inj (eq_of_not_disjoint_openCell h)).2

theorem carryCW [T2Space X] [Small.{0} B] [CWComplex.FiniteDimensional B]
    [Nonempty Y] (j : Y → X) (hj : IsClosedEmbedding j) (hr : range j = B) :
    ∃ _ : CWComplex (univ : Set Y), CWComplex.FiniteDimensional (univ : Set Y) := by
  classical
  have hc (n : ℕ) : Small.{0} (cell B n) := smallCells n
  let L (n : ℕ) := Shrink.{0} (cell B n)
  let e (n : ℕ) : L n ≃ cell B n := (equivShrink (cell B n)).symm
  let φ (n) (i : L n) := RelCWComplex.map n (e n i)
  have hjφ (n) (i : L n) (z) (hz : z ∈ closedBall (0 : Fin n → ℝ) 1) :
      j (Function.invFun j (φ n i z)) = φ n i z := by
    apply Function.invFun_eq
    change φ n i z ∈ range j
    rw [hr]
    exact closedCell_subset_complex n (e n i) ⟨z,hz,rfl⟩
  let ψ (n) (i : L n) : PartialEquiv (Fin n → ℝ) Y := {
    toFun := Function.invFun j ∘ φ n i
    invFun := (φ n i).symm ∘ j
    source := ball 0 1
    target := j ⁻¹' (φ n i).target
    map_source' := by
      intro z hz
      change j (Function.invFun j (φ n i z)) ∈ (φ n i).target
      rw [hjφ n i z (ball_subset_closedBall hz)]
      apply (φ n i).map_source; rwa [show (φ n i).source = _ from source_eq n (e n i)]
    map_target' := by
      intro y hy
      rw [← show (φ n i).source = _ from source_eq n (e n i)]
      exact (φ n i).map_target hy
    left_inv' := by
      intro z hz
      change (φ n i).symm (j (Function.invFun j (φ n i z))) = z
      rw [hjφ n i z (ball_subset_closedBall hz)]
      apply (φ n i).left_inv; rwa [show (φ n i).source = _ from source_eq n (e n i)]
    right_inv' := by
      intro y hy
      change Function.invFun j (φ n i ((φ n i).symm (j y))) = y
      rw [(φ n i).right_inv hy]
      exact Function.leftInverse_invFun hj.injective y }
  have he (n) (i : L n) : EqOn (j ∘ ψ n i) (φ n i) (closedBall 0 1) :=
    fun z hz => hjφ n i z hz
  have him (n) (i : L n) :
      j '' ((ψ n i) '' closedBall 0 1) = closedCell n (e n i) := by
    rw [image_image]
    exact (he n i).image_eq

  have reflect : ∀ {z : Y} {s : Set Y}, j z ∈ j '' s → z ∈ s := by
    rintro z s ⟨w,hw,h⟩
    exact hj.injective h ▸ hw
  let c : CWComplex (univ : Set Y) := {
    cell := L
    map := ψ
    source_eq := fun _ _ => rfl
    continuousOn := fun n i => hj.isEmbedding.continuousOn_iff.mpr
      ((RelCWComplex.continuousOn n (e n i)).congr (he n i))
    continuousOn_symm := fun n i =>
      (RelCWComplex.continuousOn_symm n (e n i)).comp hj.continuous.continuousOn
        (fun _ h => h)
    pairwiseDisjoint' := by
      rintro ⟨n,i⟩ - ⟨m,k⟩ - hne
      apply Set.disjoint_left.mpr
      rintro y ⟨z,hz,hy⟩ ⟨w,hw,hy'⟩
      have hi : j y ∈ openCell n (e n i) :=
        ⟨z,hz, (he n i (ball_subset_closedBall hz)).symm.trans (congrArg j hy)⟩
      have hk : j y ∈ openCell m (e m k) :=
        ⟨w,hw, (he m k (ball_subset_closedBall hw)).symm.trans (congrArg j hy')⟩
      have hh := eq_of_not_disjoint_openCell (not_disjoint_iff.mpr ⟨j y,hi,hk⟩)
      obtain ⟨rfl,hik⟩ := Sigma.mk.inj hh
      exact hne (congrArg (Sigma.mk n) ((e n).injective (eq_of_heq hik)))
    mapsTo' := by
      intro n i
      obtain ⟨J,hJ⟩ := CWComplex.mapsTo n (e n i)
      refine ⟨fun m => (J m).image (e m).symm, ?_⟩
      intro z hz
      have hz' := hJ hz
      simp only [mem_iUnion] at hz' ⊢
      obtain ⟨m,hm,k,hk,hmem⟩ := hz'
      refine ⟨m,hm,(e m).symm k, Finset.mem_image_of_mem _ hk, ?_⟩
      apply reflect
      rw [him, Equiv.apply_symm_apply, show j (ψ n i z) = _ from he n i (sphere_subset_closedBall hz)]
      exact hmem
    closed' := by
      intro A _ h
      apply hj.isClosed_iff_image_isClosed.mpr
      apply (CWComplex.closed B _ (by rw [← hr]; exact image_subset_range _ _)).mpr
      intro n i
      have ht := hj.isClosedMap _ (h n ((e n).symm i))
      rwa [image_inter hj.injective, him, Equiv.apply_symm_apply] at ht
    union' := by
      apply eq_univ_of_forall
      intro y
      have hy : j y ∈ B := hr ▸ mem_range_self y
      rw [← CWComplex.union (C := B)] at hy
      simp only [mem_iUnion] at hy ⊢
      obtain ⟨n,i,hi⟩ := hy
      refine ⟨n,(e n).symm i, ?_⟩
      apply reflect
      rwa [him,Equiv.apply_symm_apply] }
  refine ⟨c,⟨?_⟩⟩
  apply (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := B) (D := ∅)).mono
  intro n hn
  exact ⟨fun i => hn.false (e n i)⟩
end

section
variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

theorem induced (k : ℕ) (f : C(X,Y)) (h : f x = y) :
    ∃ M : HomotopyGroup.Pi (k+1) X x → HomotopyGroup.Pi (k+1) Y y,
      (∀ p q, M (p*q) = M p * M q) ∧
      (∀ p : GenLoop (Fin (k+1)) X x, ∃ q : GenLoop (Fin (k+1)) Y y,
        M ⟦p⟧ = ⟦q⟧ ∧ ∀ z, q.val z = f (p.val z)) := by
  let L : GenLoop (Fin (k+1)) X x → GenLoop (Fin (k+1)) Y y := fun p =>
    ⟨f.comp p.val, fun z hz => (congrArg f (p.property z hz)).trans h⟩
  have H : ∀ p q, GenLoop.Homotopic p q → GenLoop.Homotopic (L p) (L q) :=
    fun p q he => ContinuousMap.HomotopicRel.comp_continuousMap he f
  let M : HomotopyGroup.Pi (k+1) X x → HomotopyGroup.Pi (k+1) Y y := Quotient.map L H
  refine ⟨M, ?_, fun p => ⟨L p,rfl,fun _ => rfl⟩⟩
  intro a b
  induction a using Quotient.inductionOn with
  | _ p =>
  induction b using Quotient.inductionOn with
  | _ q =>
  have he : L (GenLoop.transAt 0 q p) = GenLoop.transAt 0 (L q) (L p) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    simp only [L, GenLoop.transAt, GenLoop.copy, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    split <;> rfl
  refine (congrArg M (HomotopyGroup.mul_spec (i := (0 : Fin (k+1))) (p := p) (q := q))).trans ?_
  refine Eq.trans ?_
    (HomotopyGroup.mul_spec (i := (0 : Fin (k+1))) (p := L p) (q := L q)).symm
  exact congrArg (fun r => (⟦r⟧ : HomotopyGroup.Pi (k+1) Y y)) he

theorem inversePi (k : ℕ) (f : C(X,Y)) (g : C(Y,X))
    (H : (ContinuousMap.id X).Homotopy (g.comp f)) (hh : ∀ t, H (t,x) = x)
    (M : HomotopyGroup.Pi (k+1) X x → HomotopyGroup.Pi (k+1) Y y)
    (N : HomotopyGroup.Pi (k+1) Y y → HomotopyGroup.Pi (k+1) X x)
    (hM : ∀ p : GenLoop (Fin (k+1)) X x, ∃ q : GenLoop (Fin (k+1)) Y y,
        M ⟦p⟧ = ⟦q⟧ ∧ ∀ z, q.val z = f (p.val z))
    (hN : ∀ q : GenLoop (Fin (k+1)) Y y, ∃ p : GenLoop (Fin (k+1)) X x,
        N ⟦q⟧ = ⟦p⟧ ∧ ∀ z, p.val z = g (q.val z)) :
    Function.LeftInverse N M := by
  intro a
  induction a using Quotient.inductionOn with
  | _ p =>
  obtain ⟨q,hq,hq'⟩ := hM p
  obtain ⟨r,hr,hr'⟩ := hN q
  rw [hq,hr]
  symm
  apply Quotient.sound
  change GenLoop.Homotopic p r
  refine ⟨{ toFun := fun y => H (y.1,p.val y.2),
            continuous_toFun := H.continuous.comp
              (continuous_fst.prodMk (p.val.continuous.comp continuous_snd)),
            map_zero_left := fun z => H.apply_zero _,
            map_one_left := fun z => ?_, prop' := fun t z hz => ?_ }⟩
  · rw [H.apply_one, hr', hq']; rfl
  · change H (t,p.val z) = p.val z
    rw [p.property z hz, hh]

theorem equivPi (k : ℕ) (f : C(X,Y)) (g : C(Y,X)) (hf : f x = y) (hg : g y = x)
    (H : (ContinuousMap.id X).Homotopy (g.comp f)) (hh : ∀ t, H (t,x) = x)
    (K : (ContinuousMap.id Y).Homotopy (f.comp g)) (hk : ∀ t, K (t,y) = y) :
    Nonempty (HomotopyGroup.Pi (k+1) X x ≃* HomotopyGroup.Pi (k+1) Y y) := by
  obtain ⟨M,hm,hM⟩ := induced k f hf
  obtain ⟨N,-,hN⟩ := induced k g hg
  exact ⟨⟨⟨M,N,inversePi k f g H hh M N hM hN,inversePi k g f K hk N M hN hM⟩,hm⟩⟩
end

section
variable {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (univ : Set X)] [CWComplex.FiniteDimensional (univ : Set X)]

/-- A finite-dimensional CW complex with small homotopy groups has a small CW model.
The based homotopy equivalence also transfers the group laws of the cubical model. -/
theorem tiny (x : X) [PathConnectedSpace X] [∀ m, Small.{0} (HomotopyGroup.Pi m X x)] :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CWComplex (univ : Set Y))
      (_ : CWComplex.FiniteDimensional (univ : Set Y)) (y : Y),
      Nonempty (ContinuousMap.HomotopyEquiv X Y) ∧
      ∀ k, Nonempty (HomotopyGroup.Pi (k+1) X x ≃* HomotopyGroup.Pi (k+1) Y y) := by
  obtain ⟨B,hB,hcw,hfd,p,hx,hfix,hp,hcl⟩ := smallModel x
  let Y := Shrink.{0} B
  let e : Y ≃ B := (equivShrink B).symm
  let : TopologicalSpace Y := TopologicalSpace.induced e inferInstance
  let E := e.toHomeomorphOfIsInducing (IsInducing.induced e)
  let j : Y → X := Subtype.val ∘ E
  have hr : range j = B := by
    ext z
    exact ⟨by rintro ⟨w,rfl⟩; exact (E w).property,
      fun hz => ⟨E.symm ⟨z,hz⟩, congrArg Subtype.val (E.apply_symm_apply _)⟩⟩
  have hj : IsClosedEmbedding j :=
    (RelCWComplex.isClosed (C := B) (D := ∅)).isClosedEmbedding_subtypeVal.comp E.isClosedEmbedding
  let : T2Space Y := hj.isEmbedding.t2Space
  let y : Y := E.symm ⟨x,hx⟩
  let : Nonempty Y := ⟨y⟩
  obtain ⟨c,d⟩ := carryCW j hj hr
  let g : C(Y,X) := ⟨j,hj.continuous⟩
  have gy : g y = x := congrArg Subtype.val (E.apply_symm_apply _)
  let f : C(X,Y) := ⟨fun z => E.symm ⟨p z 1,(hp z).2⟩,
    E.symm.continuous.comp ((p.continuous.eval continuous_const).subtype_mk _)⟩
  have gf (z : X) : g (f z) = p z 1 := congrArg Subtype.val (E.apply_symm_apply _)
  have fx : f x = y := hj.injective ((gf x).trans ((hfix 1).trans gy.symm))
  let H : (ContinuousMap.id X).Homotopy (g.comp f) := {
    toFun := fun v => p v.2 v.1
    continuous_toFun := (p.continuous.comp continuous_snd).eval continuous_fst
    map_zero_left := fun z => (hp z).1
    map_one_left := fun z => (gf z).symm }
  let K : (ContinuousMap.id Y).Homotopy (f.comp g) := {
    toFun := fun v => E.symm ⟨p (g v.2) v.1, hcl _ (E v.2).property _⟩
    continuous_toFun := E.symm.continuous.comp
      (((p.continuous.comp (g.continuous.comp continuous_snd)).eval continuous_fst).subtype_mk _)
    map_zero_left := by
      intro z
      exact (congrArg E.symm (Subtype.ext (show p (g z) 0 = (E z).val from
        (hp (g z)).1))).trans (E.symm_apply_apply z)
    map_one_left := fun z => rfl }
  have hk (t : I) : K (t,y) = y := by
    apply hj.injective
    have h : j (K (t,y)) = p (g y) t := congrArg Subtype.val (E.apply_symm_apply _)
    exact h.trans (by rw [gy,hfix]; exact gy.symm)
  exact ⟨Y, inferInstance, inferInstance, c, d, y, ⟨⟨f,g,⟨H.symm⟩,⟨K.symm⟩⟩⟩,
    fun k => equivPi k f g fx gy H hfix K hk⟩
end
/-- Replace a map by a sphere-valued one relative to its unit level set. -/
theorem unitExtension {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (h : finrank ℝ E < finrank ℝ F)
    (f : E → F) (hf : Continuous f) :
    ∃ g : C(E, ↥(sphere (0 : F) 1)), ∀ x, ‖f x‖ = 1 → (g x : F) = f x := by
  obtain ⟨u, hu, huf, -⟩ := hf.exists_contDiff_approx 1 (ε := fun _ => 1/8)
    continuous_const (by intro x; norm_num)
  have hc : ContDiff ℝ 1 u := by simpa using hu
  obtain ⟨c, hc0, hcu⟩ := Metric.dense_iff.mp
    (hc.dense_compl_range_of_finrank_lt_finrank h) 0 (1/8) (by norm_num)
  have hcn : ‖c‖ < 1/8 := by simpa [Metric.mem_ball] using hc0
  let p := fun x => u x - c
  have hp : Continuous p := hc.continuous.sub continuous_const
  have hnear (x : E) : ‖f x - p x‖ < 1/4 := by
    have he : ‖f x - u x‖ < 1/8 := by rw [← dist_eq_norm, dist_comm]; exact huf x
    rw [show f x - p x = (f x - u x) + c by dsimp [p]; abel]
    linarith [norm_add_le (f x - u x) c]
  let a := fun x => max 0 (2 * ‖f x‖ - 1)
  let w := fun x => p x + a x • (f x - p x)
  have hw : Continuous w := by unfold w a; fun_prop
  have hnz (x : E) : w x ≠ 0 := by
    intro hx
    by_cases hl : 2 * ‖f x‖ - 1 ≤ 0
    · have hp0 : u x - c = 0 := by simpa [w, a, max_eq_left hl] using hx
      exact hcu ⟨x, sub_eq_zero.mp hp0⟩
    have ha : 0 ≤ a x := le_max_left _ _
    have hpn : ‖p x‖ = a x * ‖f x - p x‖ := by
      calc
        _ = ‖-(a x • (f x - p x))‖ := congrArg norm (eq_neg_of_add_eq_zero_left hx)
        _ = _ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg ha]
    have hbound := mul_le_mul_of_nonneg_left (hnear x).le ha
    rw [← hpn, show a x = 2 * ‖f x‖ - 1 from max_eq_right (le_of_not_ge hl)] at hbound
    linarith [norm_le_norm_sub_add (f x) (p x), hnear x]
  have cont : Continuous (fun x => NormedSpace.normalize (w x)) :=
    (hw.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hnz x))).smul hw
  refine ⟨⟨fun x => ⟨_, mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize (hnz x))⟩, cont.subtype_mk _⟩, ?_⟩
  intro x hx
  change NormedSpace.normalize (w x) = f x
  have hax : a x = 1 := by norm_num [a, hx]
  rw [show w x = f x by simp [w, hax], NormedSpace.normalize_eq_self_of_norm_eq_one hx]

theorem piBelow {k n : ℕ} (hkn : k < n) (s : Sphere n) :
    Subsingleton (HomotopyGroup.Pi k (Sphere n) s) := by
  constructor
  intro a b
  induction a using Quotient.inductionOn with
  | _ p =>
  induction b using Quotient.inductionOn with
  | _ q =>
  apply Quotient.sound
  change GenLoop.Homotopic p q
  let r : (Fin k → ℝ) → (Fin k → I) :=
    fun z i => projIcc 0 1 zero_le_one (z i)
  have hr : Continuous r := continuous_pi fun i => continuous_projIcc.comp (continuous_apply i)
  let j : (Fin k → I) → (Fin k → ℝ) := fun z i => z i
  have hj : Continuous j := continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  have hrj (z) : r (j z) = z := funext fun i => projIcc_val _ (z i)
  let f : ℝ × (Fin k → ℝ) → EuclideanSpace ℝ (Fin (n+1)) :=
    fun y => (1 - y.1) • (p.val (r y.2) : EuclideanSpace ℝ (Fin (n+1))) + y.1 • (q.val (r y.2) : EuclideanSpace ℝ (Fin (n+1)))
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hd : finrank ℝ (ℝ × (Fin k → ℝ)) < finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) := by
    simp [finrank_prod]
    omega
  obtain ⟨g, hg⟩ := unitExtension hd f hf
  let H : I × (Fin k → I) → Sphere n := fun y => g (y.1, j y.2)
  have hH : Continuous H := g.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk (hj.comp continuous_snd))
  have he (t : I) (z : Fin k → I) (u : Sphere n)
      (h : (1 - (t : ℝ)) • (p.val z : EuclideanSpace ℝ (Fin (n+1))) + (t : ℝ) • (q.val z : EuclideanSpace ℝ (Fin (n+1))) = (u : EuclideanSpace ℝ (Fin (n+1)))) :
      H (t, z) = u := by
    have h' : f (t, j z) = (u : EuclideanSpace ℝ (Fin (n+1))) := by simp only [f, hrj]; exact h
    exact Subtype.ext ((hg _ (h' ▸ mem_sphere_zero_iff_norm.mp u.property : ‖f (t, j z)‖ = 1)).trans h')
  refine ⟨{ toFun := H, continuous_toFun := hH, map_zero_left := ?_,
            map_one_left := ?_, prop' := ?_ }⟩
  · intro z
    apply he
    simp
  · intro z
    apply he
    simp
  · intro t z hz
    apply he
    have hp : p.val z = s := p.property z hz
    have hq : q.val z = s := q.property z hz
    rw [hp, hq, ← add_smul, sub_add_cancel, one_smul]

/-- Comparison in the low range including the component set. -/
theorem low {n : ℕ} (hn : 1 < n) {X : Type u} [TopologicalSpace X] (x : X) (s : Sphere n)
    (e₀ : Nonempty (HomotopyGroup.Pi 0 X x ≃ HomotopyGroup.Pi 0 (Sphere n) s))
    (e : ∀ k : ℕ, Nonempty (HomotopyGroup.Pi (k+1) X x ≃* HomotopyGroup.Pi (k+1) (Sphere n) s)) :
    (∀ k, k < n → Subsingleton (HomotopyGroup.Pi k X x)) ∧ SimplyConnectedSpace X := by
  have h (k) (hk : k < n) : Subsingleton (HomotopyGroup.Pi k X x) := by
    let := piBelow hk s
    cases k with
    | zero => exact e₀.some.injective.subsingleton
    | succ i => exact (e i).some.injective.subsingleton
  refine ⟨h, ?_⟩
  let := h 0 (by omega)
  let := h 1 hn
  let : PathConnectedSpace X := pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk x⟩, (HomotopyGroup.pi0EquivZerothHomotopy
      (x := x)).symm.injective.subsingleton⟩
  let : Subsingleton (FundamentalGroup X x) :=
    (HomotopyGroup.pi1MulEquivFundamentalGroup (x := x)).symm.injective.subsingleton
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun y p => ?_⟩
  let : Subsingleton (FundamentalGroup X y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x).injective.subsingleton
  exact Quotient.exact (Subsingleton.elim (α := FundamentalGroup X y) ⟦p⟧ ⟦Path.refl y⟧)

section
variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] [CWComplex.FiniteDimensional (univ : Set X)]

theorem normalizeData (hn : 1 < n) (x : X) (s : Sphere n)
    (e₀ : Nonempty (HomotopyGroup.Pi 0 X x ≃ HomotopyGroup.Pi 0 (Sphere n) s))
    (e : ∀ k : ℕ, Nonempty (HomotopyGroup.Pi (k+1) X x ≃* HomotopyGroup.Pi (k+1) (Sphere n) s)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CWComplex (univ : Set Y))
      (_ : CWComplex.FiniteDimensional (univ : Set Y)) (y : Y),
      Nonempty (ContinuousMap.HomotopyEquiv X Y) ∧ SimplyConnectedSpace Y ∧
      (∀ k : ℕ, k < n → Subsingleton (HomotopyGroup.Pi k Y y)) ∧
      ∀ k : ℕ, n ≤ k+1 → Nonempty (HomotopyGroup.Pi (k+1) Y y ≃* HomotopyGroup.Pi (k+1) (Sphere n) s) := by
  obtain ⟨hlo,hsc⟩ := low hn x s e₀ e
  have hsm (m) : Small.{0} (HomotopyGroup.Pi m X x) := by
    cases m with
    | zero => exact small_of_injective e₀.some.injective
    | succ k => exact small_of_injective (e k).some.injective
  obtain ⟨Y,t,hT,c,d,y,⟨F⟩,p⟩ := tiny x
  have hsy : SimplyConnectedSpace Y := F.symm.simplyConnectedSpace
  refine ⟨Y,t,hT,c,d,y,⟨F⟩,hsy,?_,fun k _ => ⟨(p k).some.symm.trans (e k).some⟩⟩
  intro k hk
  cases k with
  | zero => exact (HomotopyGroup.pi0EquivZerothHomotopy (x := y)).injective.subsingleton
  | succ k =>
    have hs := hlo _ hk
    exact (p k).some.symm.injective.subsingleton
end

end

open Polynomial
open scoped ComplexConjugate

/-- If all roots were outside the open disk, their product would force them onto the circle.
Then the sums of roots and of reciprocal roots would be conjugate. -/
theorem pole (P : ℂ[X]) (h0 : P.coeff 0 = 1) (h1 : P.coeff 1 = 0)
    (hl : 1 ≤ ‖P.leadingCoeff‖) (hd : P.nextCoeff ≠ 0) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ P.eval z = 0 := by
  have hz : P.eval 0 = 1 := by rwa [← coeff_zero_eq_eval_zero]
  have hp : P ≠ 0 := by intro h; simp [h] at hz
  have sp := IsAlgClosed.splits P
  by_contra! h
  have hle (z : ℂ) (hmem : z ∈ P.roots) : 1 ≤ ‖z‖ := by
    by_contra! he
    exact h z he ((Polynomial.mem_roots hp).mp hmem)
  have hr (z : ℂ) (hmem : z ∈ P.roots) : ‖z‖ = 1 := by
    refine le_antisymm ?_ (hle z hmem)
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hmem
    have ha : 1 ≤ ‖(s.map (fun a => (0:ℂ)-a)).prod‖ := by
      have haux (t : Multiset ℂ) (ht : ∀ z ∈ t, 1 ≤ ‖z‖) :
          1 ≤ ‖(t.map (fun a => (0:ℂ)-a)).prod‖ := by
        induction t using Multiset.induction_on with
        | empty => simp
        | cons x t ih =>
          rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, zero_sub, norm_neg]
          exact one_le_mul_of_one_le_of_one_le (ht x (by simp))
            (ih (fun z hz => ht z (by simp [hz])))
      exact haux s (fun a ha => hle a (by rw [hs]; simp [ha]))
    have he := congrArg norm ((sp.eval_eq_prod_roots 0).symm.trans hz)
    rw [hs, Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_mul, zero_sub, norm_neg,
      norm_one] at he
    exact (le_mul_of_one_le_right (norm_nonneg z) ha).trans
      ((le_mul_of_one_le_left (by positivity) hl).trans he.le)
  have hdiv := sp.eval_derivative_div_eval_of_ne_zero (show P.eval 0 ≠ 0 by rw [hz]; norm_num)
  have hd0 : P.derivative.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, coeff_derivative]; simp [h1]
  have hh : P.roots.map (fun z => (1:ℂ)/(0-z)) =
      P.roots.map (fun z => -(conj z)) := by
    apply Multiset.map_congr rfl
    intro z hmem
    simp [Complex.inv_eq_conj (hr z hmem)]
  rw [hd0,zero_div,hh,Multiset.sum_map_neg,← map_multiset_sum] at hdiv
  have hsum : P.roots.sum = 0 := by simpa using congrArg (starRingEnd ℂ) hdiv.symm
  apply hd
  rw [sp.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff,hsum,mul_zero]

theorem massBound (R : ℂ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖R.eval z‖ ≤ ∑ i ∈ Finset.range (R.natDegree + 1), ‖R.coeff i‖ := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)



/-- Count low-weight multiplicities and lists of high-weight generators separately. -/
theorem countDyadic (k u v B : ℕ) (hk : 4 ≤ k) (hu : u * k^4 ≤ 2^k) (hv : v ≤ 2^(k^4))
    (h : B ≤ (k * 2^k + 1)^u * (v+1)^((k * 2^k)/k^8)) :
    B ≤ 2^(2^k / k) := by
  let q := (k * 2^k)/k^8
  have hk0 : 0 < k := by omega
  have he : 4 ≤ k^2 := le_trans hk (Nat.le_self_pow (by decide) _)
  have h1 : k * 2^k + 1 ≤ 2^(2*k) := calc
    _ ≤ k * 2^k + 2^k := by have := Nat.two_pow_pos k; omega
    _ = (k+1) * 2^k := by ring
    _ ≤ 2^k * 2^k := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = _ := by rw [two_mul,pow_add]
  have h2 : v+1 ≤ 2^(2*k^4) := calc
    _ ≤ 2^(k^4) + 2^(k^4) := Nat.add_le_add hv (Nat.two_pow_pos _)
    _ = 2^(k^4+1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      have : 0 < k^4 := by positivity
      omega)
  have ha : 2 * (2*k*u*k) ≤ 2^k := calc
    _ = u * k^2 * 4 := by ring
    _ ≤ u * k^2 * k^2 := Nat.mul_le_mul_left _ he
    _ = u * k^4 := by ring
    _ ≤ _ := hu
  have hb : 2 * (2*k^4*q*k) ≤ 2^k := by
    apply Nat.le_of_mul_le_mul_left _ hk0
    calc
      _ = q * k^6 * 4 := by ring
      _ ≤ q * k^6 * k^2 := Nat.mul_le_mul_left _ he
      _ = q * k^8 := by ring
      _ ≤ k * 2^k := Nat.div_mul_le_self _ _
  refine h.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left h1 u) (Nat.pow_le_pow_left h2 q)).trans ?_)
  rw [← pow_mul, ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le hk0, add_mul]
  omega

/-- A single root strictly inside the disk makes even sparse short remainders impossible. -/
theorem dyadic (P : ℂ[X]) (b : ℕ → ℕ)
    (hupper : ∃ N : ℕ, ∀ k ≥ N, b k ≤ 2 ^ (2 ^ k / k))
    (hlower : ∀ N : ℕ, ∃ k ≥ N, ∃ m ≥ 2 ^ k, ∃ Q R : ℂ[X],
      P * Q = 1 + X ^ (m : ℕ) * R ∧
      (∑ i ∈ Finset.range (R.natDegree + 1), ‖R.coeff i‖) ≤ (2:ℝ) ^ (2 ^ k / k : ℕ) * (b k : ℝ))
    (z : ℂ) (h : ‖z‖ < 1) : P.eval z ≠ 0 := by
  intro he
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/4 by norm_num) h
  obtain ⟨N,hN⟩ := hupper
  obtain ⟨k,hk,m,hm,Q,R,hq,hr⟩ := hlower (N+L+1)
  have hz := congrArg (Polynomial.eval z) hq
  simp only [eval_mul, he, zero_mul, eval_add, eval_one, eval_pow, eval_X] at hz
  have h1 : z ^ m * R.eval z = -1 := eq_neg_of_add_eq_zero_right hz.symm
  have hnorm : ‖z‖ ^ m * ‖R.eval z‖ = 1 := by
    rw [← norm_pow, ← norm_mul, h1, norm_neg, norm_one]
  let t := 2 ^ k / k
  have ht : 0 < t := Nat.div_pos Nat.lt_two_pow_self.le (by omega)
  have hmt : L * t ≤ m := calc
    _ ≤ k * t := Nat.mul_le_mul_right _ (by omega)
    _ = t * k := Nat.mul_comm _ _
    _ ≤ 2^k := Nat.div_mul_le_self _ _
    _ ≤ m := hm
  have hbt : (b k : ℝ) ≤ 2^t := by exact_mod_cast hN k (by omega)
  have hr4 : ‖R.eval z‖ ≤ (4:ℝ)^t := calc
    _ ≤ 2^t * (b k : ℝ) := (massBound _ h.le).trans hr
    _ ≤ 2^t * 2^t := mul_le_mul_of_nonneg_left hbt (by positivity)
    _ = 4^t := by rw [← mul_pow]; norm_num
  have hs : 1 < (1:ℝ) := calc
    1 = ‖z‖ ^ m * ‖R.eval z‖ := hnorm.symm
    _ ≤ ‖z‖ ^ (L*t) * 4^t := mul_le_mul
      (pow_le_pow_of_le_one (norm_nonneg _) h.le hmt)
      hr4 (norm_nonneg _) (by positivity)
    _ = (‖z‖^L * 4)^t := by rw [pow_mul, mul_pow]
    _ < 1 := pow_lt_one₀ (by positivity) (by linarith) ht.ne'
  exact lt_irrefl _ hs

theorem bettiPoly (b : ℕ → ℕ) (D : ℕ) (ht : ∀ i, D < i → b i = 0) (hD : 0 < b D) :
    ∃ P : ℂ[X], P.natDegree = D ∧ ∀ i, P.coeff i = (b i : ℂ) := by
  let P : ℂ[X] := ∑ i ∈ Finset.range (D+1), monomial i (b i : ℂ)
  have he (i : ℕ) : P.coeff i = (b i : ℂ) := by
    simp only [P, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi
      rw [Finset.mem_range] at hi
      simp [ht i (by omega)]
  refine ⟨P, natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_, he⟩
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [he,ht k hk]; simp
  · rw [he]; exact_mod_cast hD.ne'

theorem bettiEdge {n : ℕ} (hn : 1 < n) (b a : ℕ → ℕ) (h0 : b 0 = 1)
    (ha : ∀ i ≤ n, a i = 0) (ht : ∃ M, ∀ i ≥ M, a i = 0)
    (hb : ∀ i, b (i+1) = (if i+1 = n then 1 else 0) + a i + a (i+1))
    (hs : ∀ P : ℂ[X], (∀ i, P.coeff i = (b i : ℂ)) →
      ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 0) :
    ∀ i, b i = if i = 0 ∨ i = n then 1 else 0 := by
  classical
  suffices hall : ∀ i, a i = 0 by
    intro i
    cases i with
    | zero => simpa using h0
    | succ j => simp [hb,hall]
  by_contra! ha'
  obtain ⟨j,hj⟩ := ha'
  have hjn : n < j := lt_of_not_ge fun h => hj (ha j h)
  let D := Nat.find ht
  have hlast : ∀ i ≥ D, a i = 0 := Nat.find_spec ht
  have hjD : j < D := lt_of_not_ge fun h => hj (hlast j h)
  have hp : 0 < D := by omega
  have hpen : a (D-1) ≠ 0 := by
    intro h
    apply Nat.find_min ht (show D-1 < D by omega)
    intro i hi
    by_cases he : i = D-1
    · rwa [he]
    · exact hlast i (by omega)
  have htop : ∀ i, D < i → b i = 0 := by
    rintro (_|i) hi
    · omega
    rw [hb, if_neg (by omega), hlast i (by omega), hlast _ (by omega)]
  have hD : 0 < b D := by
    have he := hb (D-1)
    rw [show D-1+1=D by omega] at he
    omega
  have hdm : 0 < b (D-1) := by
    have he := hb (D-2)
    rw [show D-2+1=D-1 by omega] at he
    omega
  obtain ⟨P,hdeg,hc⟩ := bettiPoly b D htop hD
  have h1 : b 1 = 0 := by
    simpa [ha 0 (by omega), ha 1 (by omega), show 1 ≠ n by omega] using hb 0
  have hl : 1 ≤ ‖P.leadingCoeff‖ := by
    rw [leadingCoeff,hdeg,hc,Complex.norm_natCast]
    exact_mod_cast hD
  have he : P.nextCoeff ≠ 0 := by
    rw [nextCoeff_of_natDegree_pos (by omega), hdeg, hc]
    exact_mod_cast hdm.ne'
  obtain ⟨z,hz,heval⟩ := pole P (by simp [hc,h0]) (by simp [hc,h1]) hl he
  exact hs P hc z hz heval

open Topology AlgebraicTopology Polynomial

/-- Finite replacement and the universal coefficient formula.
Use finite generation, the rational sphere type and a finite CW replacement.
The numbers a count the p-primary cyclic summands in integral homology. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n →
    ∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)]
      [CWComplex.FiniteDimensional (univ : Set Z)] [SimplyConnectedSpace Z] (z : Z) (s : Sphere n),
    (∀ k : ℕ, k < n → Subsingleton (HomotopyGroup.Pi k Z z)) →
    (∀ k : ℕ, n ≤ k+1 → Nonempty
      (HomotopyGroup.Pi (k+1) Z z ≃* HomotopyGroup.Pi (k+1) (Sphere n) s)) →
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CWComplex (univ : Set Y))
      (_ : CWComplex.Finite (univ : Set Y)) (y : Y),
      Nonempty (ContinuousMap.HomotopyEquiv Z Y) ∧ SimplyConnectedSpace Y ∧
      (∀ k : ℕ, k < n → Subsingleton (HomotopyGroup.Pi k Y y)) ∧
      (∀ k : ℕ, n ≤ k+1 → Nonempty
        (HomotopyGroup.Pi (k+1) Y y ≃* HomotopyGroup.Pi (k+1) (Sphere n) s)) ∧
      ∀ (p : ℕ) [Fact p.Prime],
      let b := fun (i : ℕ) =>
      Module.finrank (ZMod p) (((singularHomologyFunctor.{0} (ModuleCat.{0} (ZMod p)) i).obj
        (ModuleCat.of (ZMod p) (ZMod p))).obj (TopCat.of Y))
      b 0 = 1 ∧ ∃ a : ℕ → ℕ, (∀ i ≤ n, a i = 0) ∧ (∃ M, ∀ i ≥ M, a i = 0) ∧
        ∀ i, b (i+1) = (if i+1 = n then 1 else 0) + a i + a (i+1)

/-- A finite counting bound for based loop homology. Use the unstable rank bound of
Burklund and Senger (arXiv 2203.00670, Appendix A) with the Postnikov tower as in
Iriye, On the Ranks of Homotopy Groups of a Space. Count generators of degrees at
most k^8 separately. A monomial of weight at most k times 2^k has at most
floor(k times 2^k / k^8) factors of larger weight. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n →
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
      [CWComplex.Finite (univ : Set Y)] [SimplyConnectedSpace Y] (y : Y) (s : Sphere n),
    (∀ k : ℕ, k < n → Subsingleton (HomotopyGroup.Pi k Y y)) →
    (∀ k : ℕ, n ≤ k+1 → Nonempty
      (HomotopyGroup.Pi (k+1) Y y ≃* HomotopyGroup.Pi (k+1) (Sphere n) s)) →
    ∀ (p : ℕ) [Fact p.Prime],
    let l := fun (i : ℕ) =>
      Module.finrank (ZMod p) (((singularHomologyFunctor.{0} (ModuleCat.{0} (ZMod p)) i).obj
        (ModuleCat.of (ZMod p) (ZMod p))).obj (TopCat.of (Path y y)))
    ∃ N : ℕ, ∀ k ≥ N, ∃ u v : ℕ, u * k^4 ≤ 2^k ∧ v ≤ 2^(k^4) ∧
      (∑ i ∈ Finset.range (k * 2^k + 1), l i) ≤
        (k * 2^k + 1)^u * (v+1)^((k * 2^k)/k^8)

/-- Sparse inverse estimate for the mod-p Betti polynomial P. A possible test is to
truncate the formal inverse and bound just its final window of length deg P.
In a quadratic cobar model the signed Euler characteristic at fixed weight gives
the inverse coefficients. Controlling higher differentials is the remaining issue.
No exponential growth dichotomy or collapse of a spectral sequence is assumed. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n →
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
      [CWComplex.Finite (univ : Set Y)] [SimplyConnectedSpace Y] (y : Y) (s : Sphere n),
    (∀ k : ℕ, k < n → Subsingleton (HomotopyGroup.Pi k Y y)) →
    (∀ k : ℕ, n ≤ k+1 → Nonempty
      (HomotopyGroup.Pi (k+1) Y y ≃* HomotopyGroup.Pi (k+1) (Sphere n) s)) →
    ∀ (p : ℕ) [Fact p.Prime],
    let b := fun (i : ℕ) =>
      Module.finrank (ZMod p) (((singularHomologyFunctor.{0} (ModuleCat.{0} (ZMod p)) i).obj
        (ModuleCat.of (ZMod p) (ZMod p))).obj (TopCat.of Y))
    let l := fun (i : ℕ) =>
      Module.finrank (ZMod p) (((singularHomologyFunctor.{0} (ModuleCat.{0} (ZMod p)) i).obj
        (ModuleCat.of (ZMod p) (ZMod p))).obj (TopCat.of (Path y y)))
    ∀ P : ℂ[X], (∀ i, P.coeff i = (b i : ℂ)) →
    ∀ N : ℕ, ∃ k ≥ N, ∃ m ≥ 2 ^ k, ∃ Q R : ℂ[X],
      P * Q = 1 + X ^ (m : ℕ) * R ∧
      (∑ i ∈ Finset.range (R.natDegree + 1), ‖R.coeff i‖) ≤
        (2:ℝ) ^ (2^k / k : ℕ) * ((∑ i ∈ Finset.range (k * 2^k + 1), l i : ℕ) : ℝ)

/-- Recognize a simply connected finite complex from its homology over all prime fields.
Use the integral universal coefficient theorem, Hurewicz and homological Whitehead. -/
def H4 : Prop :=
  ∀ n : ℕ, 1 < n →
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CWComplex (univ : Set Y)]
      [CWComplex.Finite (univ : Set Y)] [SimplyConnectedSpace Y] (y : Y),
    (∀ k : ℕ, k < n → Subsingleton (HomotopyGroup.Pi k Y y)) →
    (∀ (p : ℕ) [Fact p.Prime],
      let b := fun (i : ℕ) =>
      Module.finrank (ZMod p) (((singularHomologyFunctor.{0} (ModuleCat.{0} (ZMod p)) i).obj
        (ModuleCat.of (ZMod p) (ZMod p))).obj (TopCat.of Y))
      ∀ i, b i = if i = 0 ∨ i = n then 1 else 0) →
    Nonempty (ContinuousMap.HomotopyEquiv Y (Sphere n))


theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_275527.main := by
  intro fin upper sparse recognize n hn X _ _ _ _ x s e₀ e
  obtain ⟨Z,tZ,hTZ,cZ,dZ,z,⟨F⟩,hz,lz,ez⟩ := normalizeData hn x s e₀ e
  obtain ⟨Y,tY,hTY,cY,dY,y,⟨G⟩,hy,ly,ey,shape⟩ := fin n hn Z z s lz ez
  have recY : Nonempty (ContinuousMap.HomotopyEquiv Y (Sphere n)) := by
    apply recognize n hn Y y ly
    intro p hp
    obtain ⟨h0,a,ha,ht,hb⟩ := shape p
    refine bettiEdge hn _ a h0 ha ht hb ?_
    intro P hP
    refine dyadic P _ ?_ (sparse n hn Y y s ly ey p P hP)
    obtain ⟨N,hN⟩ := upper n hn Y y s ly ey p
    refine ⟨N+4, fun k hk => ?_⟩
    obtain ⟨u,v,hu,hv,h⟩ := hN k (by omega)
    exact countDyadic k u v _ (by omega) hu hv h
  exact ⟨F.trans (G.trans recY.some)⟩

end OMA.R_mo_275527_R1
