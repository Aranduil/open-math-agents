import OMAReductions.R_mo_491880_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_491880_R2_H2_R1_H2_R1_H2

open Set MeasureTheory

theorem interior_and_domain_measurable (A : Set (ℝ × ℝ))
    (hConv : ∀ x : ℝ, Convex ℝ {y : ℝ | (x, y) ∈ A})
    (hRat : ∀ q : ℚ, MeasurableSet {x : ℝ | (x, (q : ℝ)) ∈ A}) :
    MeasurableSet {p : ℝ × ℝ | p.2 ∈ interior {y : ℝ | (p.1, y) ∈ A}} ∧
    MeasurableSet {x : ℝ | (interior {y : ℝ | (x, y) ∈ A}).Nonempty} := by
  let E (q : ℚ) : Set ℝ := {x : ℝ | (x, (q : ℝ)) ∈ A}
  have hcover : {p : ℝ × ℝ | p.2 ∈ interior {y : ℝ | (p.1, y) ∈ A}} =
      ⋃ p : ℚ, ⋃ q : ℚ, (E p ∩ E q) ×ˢ Ioo (p : ℝ) (q : ℝ) := by
    ext ⟨x, y⟩
    simp only [mem_setOf_eq, mem_iUnion, mem_prod, mem_inter_iff, mem_Ioo, E]
    constructor
    · intro hy
      obtain ⟨l, u, hyI, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hy)
      obtain ⟨p, hlp, hpy⟩ := exists_rat_btwn hyI.1
      obtain ⟨q, hyq, hqu⟩ := exists_rat_btwn hyI.2
      exact ⟨p, q,
        ⟨(interior_subset (hsub ⟨hlp, hpy.trans hyI.2⟩) : (p : ℝ) ∈ {z : ℝ | (x, z) ∈ A}),
         (interior_subset (hsub ⟨hyI.1.trans hyq, hqu⟩) : (q : ℝ) ∈ {z : ℝ | (x, z) ∈ A})⟩,
        hpy, hyq⟩
    · rintro ⟨p, q, ⟨hp, hq⟩, hpy, hyq⟩
      have hsub : Ioo (p : ℝ) (q : ℝ) ⊆ {z : ℝ | (x, z) ∈ A} := fun z hz =>
        (hConv x).ordConnected.out hp hq ⟨hz.1.le, hz.2.le⟩
      exact interior_maximal hsub isOpen_Ioo ⟨hpy, hyq⟩
  have hdom : {x : ℝ | (interior {y : ℝ | (x, y) ∈ A}).Nonempty} =
      ⋃ p : ℚ, ⋃ q : ℚ, if (p : ℝ) < (q : ℝ) then E p ∩ E q else ∅ := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, E]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨l, u, hyI, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hy)
      obtain ⟨p, hlp, hpy⟩ := exists_rat_btwn hyI.1
      obtain ⟨q, hyq, hqu⟩ := exists_rat_btwn hyI.2
      refine ⟨p, q, ?_⟩
      rw [if_pos (hpy.trans hyq)]
      exact ⟨(interior_subset (hsub ⟨hlp, hpy.trans hyI.2⟩) : (p : ℝ) ∈ {z : ℝ | (x, z) ∈ A}),
             (interior_subset (hsub ⟨hyI.1.trans hyq, hqu⟩) : (q : ℝ) ∈ {z : ℝ | (x, z) ∈ A})⟩
    · rintro ⟨p, q, hpq⟩
      split_ifs at hpq with hlt
      · refine ⟨((p : ℝ) + (q : ℝ)) / 2, ?_⟩
        have hsub : Ioo (p : ℝ) (q : ℝ) ⊆ {z : ℝ | (x, z) ∈ A} := fun z hz =>
          (hConv x).ordConnected.out hpq.1 hpq.2 ⟨hz.1.le, hz.2.le⟩
        exact interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩
      · exact False.elim hpq
  constructor
  · rw [hcover]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q =>
      ((hRat p).inter (hRat q)).prod measurableSet_Ioo
  · rw [hdom]
    exact MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun q => by
      split_ifs
      · exact (hRat p).inter (hRat q)
      · exact MeasurableSet.empty

end OMA.P_mo_491880_R2_H2_R1_H2_R1_H2

open Set MeasureTheory

theorem OMA.solution : OMA.R_mo_491880_R2_H2_R1_H2_R1.H2 := by
  classical
  intro A hConv hGraph
  let F (x : ℝ) : Set ℝ := {y : ℝ | (x, y) ∈ A}
  let E (q : ℚ) : Set ℝ := {x : ℝ | (x, (q : ℝ)) ∈ A}
  have hRat (q : ℚ) : MeasurableSet (E q) := hGraph (fun _ => (q : ℝ)) measurable_const
  have hIntDom := OMA.P_mo_491880_R2_H2_R1_H2_R1_H2.interior_and_domain_measurable A hConv hRat
  let S : Set ℝ := {x : ℝ | (interior (F x)).Nonempty}
  have hS : MeasurableSet S := hIntDom.2
  have hBddBelow_iff (x : ℝ) (hx : x ∈ S) :
      BddBelow (F x) ↔ ∃ r : ℚ, ∀ q : ℚ, x ∈ E q → (r : ℝ) ≤ (q : ℝ) := by
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨r, hr⟩ := exists_rat_lt m
      exact ⟨r, fun q hq => hr.le.trans (hm hq)⟩
    · rintro ⟨r, hr⟩
      refine ⟨(r : ℝ), fun y hy => ?_⟩
      by_contra! hlt
      obtain ⟨y₀, hy₀⟩ := hx
      obtain ⟨l, u, hy₀I, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hy₀)
      obtain ⟨q₀, hq₀l, hq₀u⟩ := exists_rat_btwn (hy₀I.1.trans hy₀I.2)
      have hq₀A : (q₀ : ℝ) ∈ F x := interior_subset (hsub ⟨hq₀l, hq₀u⟩)
      have hrq₀ : (r : ℝ) ≤ (q₀ : ℝ) := hr q₀ hq₀A
      obtain ⟨p, hyp, hpr⟩ := exists_rat_btwn hlt
      have hpA : (p : ℝ) ∈ F x :=
        (hConv x).ordConnected.out hy hq₀A ⟨hyp.le, (hpr.trans_le hrq₀).le⟩
      exact (hr p hpA).not_gt hpr
  have hBddAbove_iff (x : ℝ) (hx : x ∈ S) :
      BddAbove (F x) ↔ ∃ r : ℚ, ∀ q : ℚ, x ∈ E q → (q : ℝ) ≤ (r : ℝ) := by
    constructor
    · rintro ⟨m, hm⟩
      obtain ⟨r, hr⟩ := exists_rat_gt m
      exact ⟨r, fun q hq => (hm hq).trans hr.le⟩
    · rintro ⟨r, hr⟩
      refine ⟨(r : ℝ), fun y hy => ?_⟩
      by_contra! hgt
      obtain ⟨y₀, hy₀⟩ := hx
      obtain ⟨l, u, hy₀I, hsub⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hy₀)
      obtain ⟨q₀, hq₀l, hq₀u⟩ := exists_rat_btwn (hy₀I.1.trans hy₀I.2)
      have hq₀A : (q₀ : ℝ) ∈ F x := interior_subset (hsub ⟨hq₀l, hq₀u⟩)
      have hq₀r : (q₀ : ℝ) ≤ (r : ℝ) := hr q₀ hq₀A
      obtain ⟨p, hrp, hpy⟩ := exists_rat_btwn hgt
      have hpA : (p : ℝ) ∈ F x :=
        (hConv x).ordConnected.out hq₀A hy ⟨(hq₀r.trans hrp.le), hpy.le⟩
      exact (hr p hpA).not_gt hrp
  let L : Set ℝ := S ∩ ⋃ r : ℚ, ⋂ q : ℚ, if (r : ℝ) ≤ (q : ℝ) then univ else (E q)ᶜ
  have hL_mem (x : ℝ) : x ∈ L ↔ x ∈ S ∧ BddBelow (F x) := by
    simp only [L, mem_inter_iff, mem_iUnion, mem_iInter]
    refine and_congr_right fun hx => ?_
    rw [hBddBelow_iff x hx]
    refine exists_congr fun r => forall_congr' fun q => ?_
    by_cases hle : (r : ℝ) ≤ (q : ℝ) <;> simp [hle]
  have hL_meas : MeasurableSet L := by
    refine hS.inter (MeasurableSet.iUnion fun r => MeasurableSet.iInter fun q => ?_)
    split_ifs
    · exact MeasurableSet.univ
    · exact (hRat q).compl
  let U : Set ℝ := S ∩ ⋃ r : ℚ, ⋂ q : ℚ, if (q : ℝ) ≤ (r : ℝ) then univ else (E q)ᶜ
  have hU_mem (x : ℝ) : x ∈ U ↔ x ∈ S ∧ BddAbove (F x) := by
    simp only [U, mem_inter_iff, mem_iUnion, mem_iInter]
    refine and_congr_right fun hx => ?_
    rw [hBddAbove_iff x hx]
    refine exists_congr fun r => forall_congr' fun q => ?_
    by_cases hle : (q : ℝ) ≤ (r : ℝ) <;> simp [hle]
  have hU_meas : MeasurableSet U := by
    refine hS.inter (MeasurableSet.iUnion fun r => MeasurableSet.iInter fun q => ?_)
    split_ifs
    · exact MeasurableSet.univ
    · exact (hRat q).compl
  let lo (x : ℝ) : ℝ := if x ∈ L then sInf (F x) else 0
  have hlo_meas : Measurable lo := by
    apply measurable_of_Iio
    intro c
    have hpre : lo ⁻¹' Iio c =
        (L ∩ ⋃ q : ℚ, if (q : ℝ) < c then E q else ∅) ∪
        (if (0 : ℝ) < c then Lᶜ else ∅) := by
      ext x
      simp only [mem_preimage, mem_Iio, lo, mem_union, mem_inter_iff, mem_iUnion]
      by_cases hxL : x ∈ L
      · have hnotR : x ∉ (if (0 : ℝ) < c then Lᶜ else ∅) := by
          split_ifs <;> simp [hxL]
        rw [if_pos hxL]
        simp only [hxL, true_and, hnotR, or_false]
        have hxLB : x ∈ S ∧ BddBelow (F x) := (hL_mem x).mp hxL
        obtain ⟨y₀, hy₀⟩ := hxLB.1
        have hne : (F x).Nonempty := ⟨y₀, interior_subset hy₀⟩
        rw [csInf_lt_iff hxLB.2 hne]
        constructor
        · rintro ⟨y, hyF, hyc⟩
          obtain ⟨l, u, hy₀I, hsub⟩ :=
            mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hy₀)
          obtain ⟨q₀, hq₀l, hq₀u⟩ := exists_rat_btwn (hy₀I.1.trans hy₀I.2)
          have hq₀A : (q₀ : ℝ) ∈ F x := interior_subset (hsub ⟨hq₀l, hq₀u⟩)
          by_cases hqc : (q₀ : ℝ) < c
          · exact ⟨q₀, by rw [if_pos hqc]; exact hq₀A⟩
          · push_neg at hqc
            obtain ⟨q, hyq, hqc2⟩ := exists_rat_btwn hyc
            refine ⟨q, ?_⟩
            rw [if_pos hqc2]
            exact (hConv x).ordConnected.out hyF hq₀A ⟨hyq.le, (hqc2.le.trans hqc)⟩
        · rintro ⟨q, hq⟩
          split_ifs at hq with hlt
          · exact ⟨(q : ℝ), hq, hlt⟩
          · exact False.elim hq
      · by_cases h0c : (0 : ℝ) < c <;> simp [hxL, h0c]
    rw [hpre]
    refine (hL_meas.inter (MeasurableSet.iUnion fun q => ?_)).union ?_
    · split_ifs
      · exact hRat q
      · exact MeasurableSet.empty
    · split_ifs
      · exact hL_meas.compl
      · exact MeasurableSet.empty
  let hi (x : ℝ) : ℝ := if x ∈ U then sSup (F x) else 0
  have hhi_meas : Measurable hi := by
    apply measurable_of_Ioi
    intro c
    have hpre : hi ⁻¹' Ioi c =
        (U ∩ ⋃ q : ℚ, if c < (q : ℝ) then E q else ∅) ∪
        (if c < (0 : ℝ) then Uᶜ else ∅) := by
      ext x
      simp only [mem_preimage, mem_Ioi, hi, mem_union, mem_inter_iff, mem_iUnion]
      by_cases hxU : x ∈ U
      · have hnotR : x ∉ (if c < (0 : ℝ) then Uᶜ else ∅) := by
          split_ifs <;> simp [hxU]
        rw [if_pos hxU]
        simp only [hxU, true_and, hnotR, or_false]
        have hxUB : x ∈ S ∧ BddAbove (F x) := (hU_mem x).mp hxU
        obtain ⟨y₀, hy₀⟩ := hxUB.1
        have hne : (F x).Nonempty := ⟨y₀, interior_subset hy₀⟩
        rw [lt_csSup_iff hxUB.2 hne]
        constructor
        · rintro ⟨y, hyF, hcy⟩
          obtain ⟨l, u, hy₀I, hsub⟩ :=
            mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hy₀)
          obtain ⟨q₀, hq₀l, hq₀u⟩ := exists_rat_btwn (hy₀I.1.trans hy₀I.2)
          have hq₀A : (q₀ : ℝ) ∈ F x := interior_subset (hsub ⟨hq₀l, hq₀u⟩)
          by_cases hcq : c < (q₀ : ℝ)
          · exact ⟨q₀, by rw [if_pos hcq]; exact hq₀A⟩
          · push_neg at hcq
            obtain ⟨q, hcq2, hqy⟩ := exists_rat_btwn hcy
            refine ⟨q, ?_⟩
            rw [if_pos hcq2]
            exact (hConv x).ordConnected.out hq₀A hyF ⟨(hcq.trans hcq2.le), hqy.le⟩
        · rintro ⟨q, hq⟩
          split_ifs at hq with hlt
          · exact ⟨(q : ℝ), hq, hlt⟩
          · exact False.elim hq
      · by_cases hc0 : c < (0 : ℝ) <;> simp [hxU, hc0]
    rw [hpre]
    refine (hU_meas.inter (MeasurableSet.iUnion fun q => ?_)).union ?_
    · split_ifs
      · exact hRat q
      · exact MeasurableSet.empty
    · split_ifs
      · exact hU_meas.compl
      · exact MeasurableSet.empty
  let Lin : Set ℝ := L ∩ ({x : ℝ | (x, lo x) ∈ A} \ {x : ℝ | lo x ∈ interior (F x)})
  let Uin : Set ℝ := U ∩ ({x : ℝ | (x, hi x) ∈ A} \ {x : ℝ | hi x ∈ interior (F x)})
  have hInt : MeasurableSet {p : ℝ × ℝ | p.2 ∈ interior (F p.1)} := hIntDom.1
  have hLin_meas : MeasurableSet Lin :=
    hL_meas.inter ((hGraph lo hlo_meas).diff (hInt.preimage (measurable_id.prodMk hlo_meas)))
  have hUin_meas : MeasurableSet Uin :=
    hU_meas.inter ((hGraph hi hhi_meas).diff (hInt.preimage (measurable_id.prodMk hhi_meas)))
  have hbdry_eq : {p : ℝ × ℝ | p ∈ A ∧ (interior (F p.1)).Nonempty ∧ p.2 ∉ interior (F p.1)} =
      ({p : ℝ × ℝ | p.1 ∈ Lin} ∩ {p : ℝ × ℝ | p.2 = lo p.1}) ∪
      ({p : ℝ × ℝ | p.1 ∈ Uin} ∩ {p : ℝ × ℝ | p.2 = hi p.1}) := by
    ext ⟨x, y⟩
    simp only [mem_setOf_eq, mem_union, mem_inter_iff, Lin, Uin, mem_diff]
    constructor
    · rintro ⟨hyA, hxS, hynot⟩
      have ⟨y₀, hy₀⟩ := hxS
      have hne_y₀ : y ≠ y₀ := fun h => hynot (h ▸ hy₀)
      rcases lt_or_gt_of_ne hne_y₀ with hlt | hgt
      · left
        have hlb : ∀ z ∈ F x, y ≤ z := by
          intro z hz
          by_contra! hzy
          have hsub : Ioo z y₀ ⊆ F x := fun w hw =>
            (hConv x).ordConnected.out hz (interior_subset hy₀) ⟨hw.1.le, hw.2.le⟩
          exact hynot (interior_maximal hsub isOpen_Ioo ⟨hzy, hlt⟩)
        have hxL : x ∈ L := (hL_mem x).mpr ⟨hxS, ⟨y, hlb⟩⟩
        have hy_eq : y = lo x := by
          simp only [lo, if_pos hxL]
          exact le_antisymm (le_csInf ⟨y, hyA⟩ hlb) (csInf_le ⟨y, hlb⟩ hyA)
        exact ⟨⟨hxL, by rw [← hy_eq]; exact hyA, by rw [← hy_eq]; exact hynot⟩, hy_eq⟩
      · right
        have hub : ∀ z ∈ F x, z ≤ y := by
          intro z hz
          by_contra! hyz
          have hsub : Ioo y₀ z ⊆ F x := fun w hw =>
            (hConv x).ordConnected.out (interior_subset hy₀) hz ⟨hw.1.le, hw.2.le⟩
          exact hynot (interior_maximal hsub isOpen_Ioo ⟨hgt, hyz⟩)
        have hxU : x ∈ U := (hU_mem x).mpr ⟨hxS, ⟨y, hub⟩⟩
        have hy_eq : y = hi x := by
          simp only [hi, if_pos hxU]
          exact le_antisymm (le_csSup ⟨y, hub⟩ hyA) (csSup_le ⟨y, hyA⟩ hub)
        exact ⟨⟨hxU, by rw [← hy_eq]; exact hyA, by rw [← hy_eq]; exact hynot⟩, hy_eq⟩
    · rintro (⟨⟨hxL, hloA, hlonot⟩, rfl⟩ | ⟨⟨hxU, hhiA, hhinot⟩, rfl⟩)
      · exact ⟨hloA, ((hL_mem x).mp hxL).1, hlonot⟩
      · exact ⟨hhiA, ((hU_mem x).mp hxU).1, hhinot⟩
  rw [hbdry_eq]
  exact ((measurable_fst hLin_meas).inter (measurableSet_eq_fun measurable_snd (hlo_meas.comp measurable_fst))).union
        ((measurable_fst hUin_meas).inter (measurableSet_eq_fun measurable_snd (hhi_meas.comp measurable_fst)))
