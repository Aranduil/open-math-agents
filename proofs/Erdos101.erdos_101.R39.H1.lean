import OMAReductions.R_Erdos101_erdos_101_R39

namespace Erdos101R39H1Helpers

open EuclideanGeometry
open scoped Classical

private lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply]

private lemma lineMap_inj {a b : ℝ²} (hab : a ≠ b) :
    Function.Injective (fun r : ℝ => AffineMap.lineMap a b r) := by
  intro r s h
  have hne : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hab (r2_ext (by linarith [h0.1]) (by linarith [h0.2]))
  rcases hne with h0 | h1
  · have := congrArg (fun p : ℝ² => p 0) h
    rw [lineMap_coord a b r 0, lineMap_coord a b s 0] at this
    exact mul_right_cancel₀ h0 (by linarith)
  · have := congrArg (fun p : ℝ² => p 1) h
    rw [lineMap_coord a b r 1, lineMap_coord a b s 1] at this
    exact mul_right_cancel₀ h1 (by linarith)

private def det2 (a b o : ℝ²) : ℝ :=
  (a 0 - o 0) * (b 1 - o 1) - (a 1 - o 1) * (b 0 - o 0)

private lemma det2_lineMap (u v o : ℝ²) (r s : ℝ) :
    det2 (AffineMap.lineMap u v r) (AffineMap.lineMap u v s) o = (s - r) * det2 u v o := by
  dsimp only [det2]
  rw [lineMap_coord u v r 0, lineMap_coord u v r 1,
      lineMap_coord u v s 0, lineMap_coord u v s 1]
  ring

private lemma det2_ne_zero_of_not_mem {u v o : ℝ²} (huv : u ≠ v) (ho : o ∉ line[ℝ, u, v]) :
    det2 u v o ≠ 0 := by
  intro hd
  apply ho
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have hne : v 0 - u 0 ≠ 0 ∨ v 1 - u 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact huv (r2_ext (by linarith [h.1]) (by linarith [h.2]))
  have hcross : (u 0 - o 0) * (v 1 - u 1) = (u 1 - o 1) * (v 0 - u 0) := by
    dsimp only [det2] at hd
    linarith
  rcases hne with h0 | h1
  · refine ⟨(o 0 - u 0) / (v 0 - u 0), r2_ext ?_ ?_⟩
    · rw [lineMap_coord u v _ 0]
      field_simp [h0]
      ring
    · rw [lineMap_coord u v _ 1]
      field_simp [h0]
      linarith
  · refine ⟨(o 1 - u 1) / (v 1 - u 1), r2_ext ?_ ?_⟩
    · rw [lineMap_coord u v _ 0]
      field_simp [h1]
      linarith
    · rw [lineMap_coord u v _ 1]
      field_simp [h1]
      ring

private lemma line_four_data {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ (q₀ q₁ q₂ q₃ : ℝ²) (χ : ℝ),
      S.filter (fun p => p ∈ L) = {q₀, q₁, q₂, q₃} ∧
      1 < χ ∧
      ∀ o : ℝ², o ∉ L →
        ((q₂ 0 - o 0) * (q₁ 1 - o 1) - (q₂ 1 - o 1) * (q₁ 0 - o 0)) *
          ((q₃ 0 - o 0) * (q₀ 1 - o 1) - (q₃ 1 - o 1) * (q₀ 0 - o 0)) ≠ 0 ∧
        ((q₂ 0 - o 0) * (q₀ 1 - o 1) - (q₂ 1 - o 1) * (q₀ 0 - o 0)) *
          ((q₃ 0 - o 0) * (q₁ 1 - o 1) - (q₃ 1 - o 1) * (q₁ 0 - o 0)) =
        χ * (((q₂ 0 - o 0) * (q₁ 1 - o 1) - (q₂ 1 - o 1) * (q₁ 0 - o 0)) *
          ((q₃ 0 - o 0) * (q₀ 1 - o 1) - (q₃ 1 - o 1) * (q₀ 0 - o 0))) := by
  have hL4 : (S.filter (fun p => p ∈ L)).card = 4 := by
    have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
      ext p; simp [and_comm]
    rw [← Set.ncard_coe_finset, he]
    exact hL.2
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  let SL := S.filter (fun p => p ∈ line[ℝ, a, b])
  have hparam_ex : ∀ p ∈ SL, ∃ t : ℝ, AffineMap.lineMap a b t = p := fun p hp =>
    mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hp).2
  let param : ℝ² → ℝ := fun p =>
    if h : p ∈ SL then Classical.choose (hparam_ex p h) else 0
  have hparam_eq : ∀ p ∈ SL, AffineMap.lineMap a b (param p) = p := by
    intro p hp
    dsimp only [param]
    rw [dif_pos hp]
    exact Classical.choose_spec (hparam_ex p hp)
  have hparam_inj : Set.InjOn param (SL : Set ℝ²) := by
    intro p hp q hq heq
    rw [← hparam_eq p hp, ← hparam_eq q hq, heq]
  let T := SL.image param
  have hT4 : T.card = 4 := by
    rw [Finset.card_image_of_injOn hparam_inj]
    exact hL4
  let e := T.orderEmbOfFin hT4
  let t : Fin 4 → ℝ := fun i => e i
  have ht_lt : t 0 < t 1 ∧ t 1 < t 2 ∧ t 2 < t 3 :=
    ⟨e.strictMono (by decide), e.strictMono (by decide), e.strictMono (by decide)⟩
  let q : Fin 4 → ℝ² := fun i => AffineMap.lineMap a b (t i)
  have hq_mem : ∀ i : Fin 4, q i ∈ SL := by
    intro i
    have htT : t i ∈ T := Finset.orderEmbOfFin_mem T hT4 i
    obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp htT
    have hqp : q i = p := by
      dsimp only [q]
      rw [← hpe]
      exact hparam_eq p hp
    exact hqp ▸ hp
  have hq_inj : Function.Injective q := fun i j h =>
    e.injective (lineMap_inj hab h)
  have hsub : ({q 0, q 1, q 2, q 3} : Finset ℝ²) ⊆ SL := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact hq_mem _
  have hcard_q : ({q 0, q 1, q 2, q 3} : Finset ℝ²).card = 4 := by
    have h01 : q 0 ≠ q 1 := fun h => by have := hq_inj h; contradiction
    have h02 : q 0 ≠ q 2 := fun h => by have := hq_inj h; contradiction
    have h03 : q 0 ≠ q 3 := fun h => by have := hq_inj h; contradiction
    have h12 : q 1 ≠ q 2 := fun h => by have := hq_inj h; contradiction
    have h13 : q 1 ≠ q 3 := fun h => by have := hq_inj h; contradiction
    have h23 : q 2 ≠ q 3 := fun h => by have := hq_inj h; contradiction
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]),
        Finset.card_singleton]
  have hSL_eq : SL = {q 0, q 1, q 2, q 3} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hL4, hcard_q])).symm
  have hden_pos : 0 < (t 2 - t 1) * (t 3 - t 0) := by
    nlinarith [ht_lt.1, ht_lt.2.1, ht_lt.2.2]
  have hnum_gt : (t 2 - t 1) * (t 3 - t 0) < (t 2 - t 0) * (t 3 - t 1) := by
    have hdiff : (t 2 - t 0) * (t 3 - t 1) - (t 2 - t 1) * (t 3 - t 0) =
        (t 1 - t 0) * (t 3 - t 2) := by ring
    have hpos : 0 < (t 1 - t 0) * (t 3 - t 2) := by
      nlinarith [ht_lt.1, ht_lt.2.2]
    linarith
  let χ : ℝ := ((t 2 - t 0) * (t 3 - t 1)) / ((t 2 - t 1) * (t 3 - t 0))
  have hχ_gt : 1 < χ := (one_lt_div hden_pos).mpr hnum_gt
  refine ⟨q 0, q 1, q 2, q 3, χ, hSL_eq, hχ_gt, ?_⟩
  intro o ho
  have hD : det2 a b o ≠ 0 := det2_ne_zero_of_not_mem hab ho
  have h21 : det2 (q 2) (q 1) o = (t 1 - t 2) * det2 a b o := det2_lineMap a b o (t 2) (t 1)
  have h30 : det2 (q 3) (q 0) o = (t 0 - t 3) * det2 a b o := det2_lineMap a b o (t 3) (t 0)
  have h20 : det2 (q 2) (q 0) o = (t 0 - t 2) * det2 a b o := det2_lineMap a b o (t 2) (t 0)
  have h31 : det2 (q 3) (q 1) o = (t 1 - t 3) * det2 a b o := det2_lineMap a b o (t 3) (t 1)
  change det2 (q 2) (q 1) o * det2 (q 3) (q 0) o ≠ 0 ∧
      det2 (q 2) (q 0) o * det2 (q 3) (q 1) o = χ * (det2 (q 2) (q 1) o * det2 (q 3) (q 0) o)
  rw [h21, h30, h20, h31]
  refine ⟨?_, ?_⟩
  · have h1 : t 1 - t 2 ≠ 0 := by linarith [ht_lt.2.1]
    have h2 : t 0 - t 3 ≠ 0 := by linarith [ht_lt.1, ht_lt.2.1, ht_lt.2.2]
    exact mul_ne_zero (mul_ne_zero h1 hD) (mul_ne_zero h2 hD)
  · dsimp only [χ]
    rw [div_mul_eq_mul_div, eq_div_iff hden_pos.ne']
    ring

end Erdos101R39H1Helpers

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R39.H1 := by
  constructor
  · intro o u v u' v' p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ r₀ r₁ r₂ r₃ s₀ s₁ s₂ s₃
      huv huv' ho ho' hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3 _ _ _ _
      hm0 hm1 hm2 hm3
    obtain ⟨l₀, hl₀⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm0
    obtain ⟨l₁, hl₁⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm1
    obtain ⟨l₂, hl₂⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm2
    obtain ⟨l₃, hl₃⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm3
    have hdq : ∀ (qi qj pi pj : ℝ²) (li lj : ℝ),
        AffineMap.lineMap o pi li = qi → AffineMap.lineMap o pj lj = qj →
        Erdos101R39H1Helpers.det2 qi qj o = li * lj * Erdos101R39H1Helpers.det2 pi pj o := by
      intro qi qj pi pj li lj hqi hqj
      rw [← hqi, ← hqj]
      dsimp only [Erdos101R39H1Helpers.det2]
      rw [Erdos101R39H1Helpers.lineMap_coord o pi li 0,
          Erdos101R39H1Helpers.lineMap_coord o pi li 1,
          Erdos101R39H1Helpers.lineMap_coord o pj lj 0,
          Erdos101R39H1Helpers.lineMap_coord o pj lj 1]
      ring
    have hq20 := hdq q₂ q₀ p₂ p₀ l₂ l₀ hl₂ hl₀
    have hq31 := hdq q₃ q₁ p₃ p₁ l₃ l₁ hl₃ hl₁
    have hq21 := hdq q₂ q₁ p₂ p₁ l₂ l₁ hl₂ hl₁
    have hq30 := hdq q₃ q₀ p₃ p₀ l₃ l₀ hl₃ hl₀
    have hcross :
        Erdos101R39H1Helpers.det2 p₂ p₀ o * Erdos101R39H1Helpers.det2 p₃ p₁ o *
          (Erdos101R39H1Helpers.det2 q₂ q₁ o * Erdos101R39H1Helpers.det2 q₃ q₀ o) =
        Erdos101R39H1Helpers.det2 q₂ q₀ o * Erdos101R39H1Helpers.det2 q₃ q₁ o *
          (Erdos101R39H1Helpers.det2 p₂ p₁ o * Erdos101R39H1Helpers.det2 p₃ p₀ o) := by
      rw [hq20, hq31, hq21, hq30]
      ring
    rw [hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3] at hcross
    simp only [Erdos101R39H1Helpers.det2_lineMap] at hcross
    have hD : Erdos101R39H1Helpers.det2 u v o ≠ 0 :=
      Erdos101R39H1Helpers.det2_ne_zero_of_not_mem huv ho
    have hD' : Erdos101R39H1Helpers.det2 u' v' o ≠ 0 :=
      Erdos101R39H1Helpers.det2_ne_zero_of_not_mem huv' ho'
    have hD2 : Erdos101R39H1Helpers.det2 u v o ^ 2 * Erdos101R39H1Helpers.det2 u' v' o ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hD) (pow_ne_zero 2 hD')
    have hfac :
        (Erdos101R39H1Helpers.det2 u v o ^ 2 * Erdos101R39H1Helpers.det2 u' v' o ^ 2) *
          (((r₂ - r₀) * (r₃ - r₁)) * ((s₂ - s₁) * (s₃ - s₀))) =
        (Erdos101R39H1Helpers.det2 u v o ^ 2 * Erdos101R39H1Helpers.det2 u' v' o ^ 2) *
          (((r₂ - r₁) * (r₃ - r₀)) * ((s₂ - s₀) * (s₃ - s₁))) := by
      linear_combination hcross
    exact mul_left_cancel₀ hD2 hfac
  · intro S B hB
    classical
    choose q₀ q₁ q₂ q₃ χ hspec using
      fun L : B => Erdos101R39H1Helpers.line_four_data (hB L.1 L.2)
    refine ⟨fun L => if h : L ∈ B then q₀ ⟨L, h⟩ else 0,
            fun L => if h : L ∈ B then q₁ ⟨L, h⟩ else 0,
            fun L => if h : L ∈ B then q₂ ⟨L, h⟩ else 0,
            fun L => if h : L ∈ B then q₃ ⟨L, h⟩ else 0,
            fun L => if h : L ∈ B then χ ⟨L, h⟩ else 0, ?_⟩
    intro L hL
    simpa only [dif_pos hL] using hspec ⟨L, hL⟩
