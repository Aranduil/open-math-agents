-- Credit: @GusEllerm
import OMAReductions.R_sharp_plane_spanner_stretch_factor_R1_H2_R1

namespace SharpPlaneH1

open Real Set EuclideanGeometry

abbrev E := EuclideanSpace ℝ (Fin 2)

private def rot90 (v : E) : E :=
  WithLp.toLp 2 ![-(v 1), v 0]

private def det2 (a b : E) : ℝ :=
  a 0 * b 1 - a 1 * b 0

private lemma inner_eq_coords (a b : E) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two, mul_comm]

private lemma norm_sq_eq_coords (a : E) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coords]
  ring

private lemma inner_rot90_eq_det2 (a b : E) :
    inner ℝ (rot90 a) b = det2 a b := by
  rw [inner_eq_coords]
  simp [rot90, det2]
  ring

private lemma det2_self (a : E) : det2 a a = 0 := by
  simp [det2]; ring

private lemma det2_antisymm (a b : E) : det2 a b = -det2 b a := by
  simp [det2]; ring

private lemma det2_add_right (a b c : E) : det2 a (b + c) = det2 a b + det2 a c := by
  simp [det2]; ring

private lemma det2_smul_right (a b : E) (r : ℝ) : det2 a (r • b) = r * det2 a b := by
  simp [det2]; ring

private lemma det2_sub_right (a b c : E) : det2 a (b - c) = det2 a b - det2 a c := by
  simp [det2]; ring

private lemma eq_of_coords_eq {a b : E} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma norm_sq_sub_pos {x y : E} (hxy : x ≠ y) : 0 < ‖y - x‖ ^ 2 := by
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

private lemma collinear_of_det2_zero {x y p : E} (hxy : x ≠ y) (hd : det2 (y - x) (p - x) = 0) :
    let t := inner ℝ (p - x) (y - x) / ‖y - x‖ ^ 2
    p = (1 - t) • x + t • y := by
  intro t
  have hpos : 0 < ‖y - x‖ ^ 2 := norm_sq_sub_pos hxy
  have hne : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 ≠ 0 := by
    have hns := norm_sq_eq_coords (y - x)
    simp only [PiLp.sub_apply] at hns
    linarith
  have hd' : (y 0 - x 0) * (p 1 - x 1) - (y 1 - x 1) * (p 0 - x 0) = 0 := by
    simpa [det2] using hd
  have ht : t = ((p 0 - x 0) * (y 0 - x 0) + (p 1 - x 1) * (y 1 - x 1)) /
      ((y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2) := by
    dsimp only [t]
    rw [inner_eq_coords, norm_sq_eq_coords]
    simp only [PiLp.sub_apply]
  apply eq_of_coords_eq <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ht]
  · field_simp [hne]
    linear_combination -(y 1 - x 1) * hd'
  · field_simp [hne]
    linear_combination (y 0 - x 0) * hd'

private lemma sbtw_iff_exists_combo {x z y : E} :
    Sbtw ℝ x z y ↔ x ≠ y ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = (1 - t) • x + t • y := by
  constructor
  · rintro ⟨⟨t, ⟨ht0, ht1⟩, htz⟩, hzx, hzy⟩
    have hxy : x ≠ y := by
      rintro rfl
      apply hzx
      rw [← htz, AffineMap.lineMap_apply_module]
      simp [sub_smul]
    refine ⟨hxy, t, ?_, ?_, ?_⟩
    · refine lt_of_le_of_ne ht0 ?_
      rintro rfl
      apply hzx
      rw [← htz, AffineMap.lineMap_apply_zero]
    · refine lt_of_le_of_ne ht1 ?_
      rintro rfl
      apply hzy
      rw [← htz, AffineMap.lineMap_apply_one]
    · rw [← htz, AffineMap.lineMap_apply_module]
  · rintro ⟨hxy, t, ht0, ht1, rfl⟩
    refine ⟨⟨t, ⟨le_of_lt ht0, le_of_lt ht1⟩, ?_⟩, ?_, ?_⟩
    · rw [AffineMap.lineMap_apply_module]
    · intro h
      have h1 : t • (y - x) = 0 := by
        ext i
        have hi := congrArg (fun p : E => p i) h
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
        linarith
      rcases smul_eq_zero.mp h1 with ht | hyx
      · linarith
      · exact hxy (sub_eq_zero.mp hyx).symm
    · intro h
      have h1 : (1 - t) • (x - y) = 0 := by
        ext i
        have hi := congrArg (fun p : E => p i) h
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
        linarith
      rcases smul_eq_zero.mp h1 with ht | hxy'
      · linarith
      · exact hxy (sub_eq_zero.mp hxy')

private lemma norm_sq_strict_convex_pair {x y : E} (hxy : x ≠ y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ‖(1 - t) • x + t • y‖ ^ 2 < (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 := by
  have hpos : 0 < ‖y - x‖ ^ 2 := norm_sq_sub_pos hxy
  have hdiff : (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - ‖(1 - t) • x + t • y‖ ^ 2 =
      t * (1 - t) * ‖y - x‖ ^ 2 := by
    simp only [norm_sq_eq_coords, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hterm : 0 < t * (1 - t) * ‖y - x‖ ^ 2 :=
    mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) hpos
  linarith

private lemma norm_sq_strict_convex_triple {u v w : E} {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1)
    (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u)
    (hne : ¬ (a = 1 ∨ b = 1 ∨ c = 1)) :
    ‖a • u + b • v + c • w‖ ^ 2 < a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 + c * ‖w‖ ^ 2 := by
  have hdiff : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 + c * ‖w‖ ^ 2 - ‖a • u + b • v + c • w‖ ^ 2 =
      a * b * ‖u - v‖ ^ 2 + b * c * ‖v - w‖ ^ 2 + c * a * ‖w - u‖ ^ 2 := by
    have h1 : 1 = a + b + c := hsum.symm
    simp only [norm_sq_eq_coords, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    calc
      a * (u 0 ^ 2 + u 1 ^ 2) + b * (v 0 ^ 2 + v 1 ^ 2) + c * (w 0 ^ 2 + w 1 ^ 2) -
          ((a * u 0 + b * v 0 + c * w 0) ^ 2 + (a * u 1 + b * v 1 + c * w 1) ^ 2)
        = (a + b + c) * (a * (u 0 ^ 2 + u 1 ^ 2) + b * (v 0 ^ 2 + v 1 ^ 2) + c * (w 0 ^ 2 + w 1 ^ 2)) -
          ((a * u 0 + b * v 0 + c * w 0) ^ 2 + (a * u 1 + b * v 1 + c * w 1) ^ 2) := by
            rw [hsum, one_mul]
      _ = a * b * ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) +
          b * c * ((v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2) +
          c * a * ((w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2) := by ring
  have hpos1 : 0 < ‖u - v‖ ^ 2 := norm_sq_sub_pos huv.symm
  have hpos2 : 0 < ‖v - w‖ ^ 2 := norm_sq_sub_pos hvw.symm
  have hpos3 : 0 < ‖w - u‖ ^ 2 := norm_sq_sub_pos hwu.symm
  have hterm : 0 < a * b * ‖u - v‖ ^ 2 + b * c * ‖v - w‖ ^ 2 + c * a * ‖w - u‖ ^ 2 := by
    by_cases ha0 : a = 0
    · have hb0 : 0 < b := by
        rcases lt_or_eq_of_le hb with h | h
        · exact h
        · exfalso; apply hne; right; right; linarith
      have hc0 : 0 < c := by
        rcases lt_or_eq_of_le hc with h | h
        · exact h
        · exfalso; apply hne; right; left; linarith
      have hbc_pos : 0 < b * c * ‖v - w‖ ^ 2 := mul_pos (mul_pos hb0 hc0) hpos2
      have h1 : 0 ≤ a * b * ‖u - v‖ ^ 2 := by positivity
      have h3 : 0 ≤ c * a * ‖w - u‖ ^ 2 := by positivity
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      by_cases hb0 : b = 0
      · have hc0 : 0 < c := by
          rcases lt_or_eq_of_le hc with h | h
          · exact h
          · exfalso; apply hne; left; linarith
        have hca_pos : 0 < c * a * ‖w - u‖ ^ 2 := mul_pos (mul_pos hc0 ha_pos) hpos3
        have h1 : 0 ≤ a * b * ‖u - v‖ ^ 2 := by positivity
        have h2 : 0 ≤ b * c * ‖v - w‖ ^ 2 := by positivity
        linarith
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hab_pos : 0 < a * b * ‖u - v‖ ^ 2 := mul_pos (mul_pos ha_pos hb_pos) hpos1
        have h2 : 0 ≤ b * c * ‖v - w‖ ^ 2 := by positivity
        have h3 : 0 ≤ c * a * ‖w - u‖ ^ 2 := by positivity
        linarith
  linarith

private lemma bary_coords {u v w p : E} (hD : det2 (v - u) (w - u) ≠ 0) :
    let D := det2 (v - u) (w - u)
    let cb := det2 (p - u) (w - u) / D
    let cc := det2 (v - u) (p - u) / D
    let ca := 1 - cb - cc
    ca + cb + cc = 1 ∧ ca • u + cb • v + cc • w = p := by
  intro D cb cc ca
  refine ⟨by ring, ?_⟩
  have hD' : (v 0 - u 0) * (w 1 - u 1) - (v 1 - u 1) * (w 0 - u 0) ≠ 0 := by
    simpa [det2] using hD
  have hD0 : D ≠ 0 := hD
  apply eq_of_coords_eq <;>
    simp only [ca, cb, cc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · field_simp [hD0]
    dsimp only [D, det2]; simp only [PiLp.sub_apply]; ring
  · field_simp [hD0]
    dsimp only [D, det2]; simp only [PiLp.sub_apply]; ring

private lemma bary_coords_unique {u v w p : E} (hD : det2 (v - u) (w - u) ≠ 0)
    {a b c : ℝ} (hsum : a + b + c = 1) (hcomb : a • u + b • v + c • w = p) :
    b = det2 (p - u) (w - u) / det2 (v - u) (w - u) ∧
    c = det2 (v - u) (p - u) / det2 (v - u) (w - u) ∧
    a = 1 - b - c := by
  have hpu : p - u = b • (v - u) + c • (w - u) := by
    have ha : a = 1 - b - c := by linarith
    rw [← hcomb, ha]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h1 : det2 (p - u) (w - u) = b * det2 (v - u) (w - u) := by
    rw [hpu]
    simp only [det2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have h2 : det2 (v - u) (p - u) = c * det2 (v - u) (w - u) := by
    rw [hpu]
    simp only [det2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, by linarith⟩
  · field_simp [hD]; linarith
  · field_simp [hD]; linarith

private lemma exists_unique_affine_triple {u v w : E} (hD : det2 (v - u) (w - u) ≠ 0)
    (hu hv hw : ℝ) :
    ∃ (a : E) (b : ℝ),
      inner ℝ a u + b = hu ∧ inner ℝ a v + b = hv ∧ inner ℝ a w + b = hw := by
  let D := det2 (v - u) (w - u)
  let a0 : ℝ := ((hv - hu) * (w 1 - u 1) - (hw - hu) * (v 1 - u 1)) / D
  let a1 : ℝ := ((v 0 - u 0) * (hw - hu) - (w 0 - u 0) * (hv - hu)) / D
  let a : E := WithLp.toLp 2 ![a0, a1]
  let b : ℝ := hu - inner ℝ a u
  have hD0 : D ≠ 0 := hD
  have ha0 : a 0 = a0 := rfl
  have ha1 : a 1 = a1 := rfl
  refine ⟨a, b, by ring, ?_, ?_⟩
  · rw [inner_eq_coords, ha0, ha1]
    simp only [b, inner_eq_coords, ha0, ha1, a0, a1]
    field_simp [hD0]
    dsimp only [D, det2]; simp only [PiLp.sub_apply]; ring
  · rw [inner_eq_coords, ha0, ha1]
    simp only [b, inner_eq_coords, ha0, ha1, a0, a1]
    field_simp [hD0]
    dsimp only [D, det2]; simp only [PiLp.sub_apply]; ring

private lemma affine_eval_combo (a : E) (b : ℝ) {u v w : E} {ca cb cc : ℝ}
    (hsum : ca + cb + cc = 1) :
    inner ℝ a (ca • u + cb • v + cc • w) + b =
      ca * (inner ℝ a u + b) + cb * (inner ℝ a v + b) + cc * (inner ℝ a w + b) := by
  simp only [inner_add_right, inner_smul_right]
  have : (ca + cb + cc) * b = b := by rw [hsum, one_mul]
  linarith

private lemma affine_eval_pair (a : E) (b : ℝ) {x y : E} {t : ℝ} :
    inner ℝ a ((1 - t) • x + t • y) + b =
      (1 - t) * (inner ℝ a x + b) + t * (inner ℝ a y + b) := by
  simp only [inner_add_right, inner_smul_right]
  ring

private lemma exists_pos_forall_of_finset {ι : Type*} (I : Finset ι) (P : ι → ℝ → Prop)
    (h : ∀ i ∈ I, ∃ ε > 0, ∀ t, 0 < t → t < ε → P i t) :
    ∃ ε > 0, ∀ t, 0 < t → t < ε → ∀ i ∈ I, P i t := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ _ _ _ hi => (Finset.notMem_empty _ hi).elim⟩
  | @insert a s ha ih =>
    obtain ⟨ε₁, hε₁, hP₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨ε₂, hε₂, hP₂⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht0 htlt i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hP₁ t ht0 (lt_of_lt_of_le htlt (min_le_left _ _))
    · exact hP₂ t ht0 (lt_of_lt_of_le htlt (min_le_right _ _)) i his

private def No3Collinear (a b c d : E) : Prop :=
  det2 (b - a) (c - a) ≠ 0 ∧
  det2 (b - a) (d - a) ≠ 0 ∧
  det2 (c - a) (d - a) ≠ 0 ∧
  det2 (c - b) (d - b) ≠ 0

private lemma det2_perm_ne_zero {a b c : E} (h : det2 (b - a) (c - a) ≠ 0) :
    det2 (c - a) (b - a) ≠ 0 ∧ det2 (a - b) (c - b) ≠ 0 ∧ det2 (c - b) (a - b) ≠ 0 ∧
    det2 (a - c) (b - c) ≠ 0 ∧ det2 (b - c) (a - c) ≠ 0 := by
  have h1 : det2 (c - a) (b - a) = -det2 (b - a) (c - a) := by simp [det2]; ring
  have h2 : det2 (a - b) (c - b) = -det2 (b - a) (c - a) := by simp [det2]; ring
  have h3 : det2 (c - b) (a - b) = det2 (b - a) (c - a) := by simp [det2]; ring
  have h4 : det2 (a - c) (b - c) = det2 (b - a) (c - a) := by simp [det2]; ring
  have h5 : det2 (b - c) (a - c) = -det2 (b - a) (c - a) := by simp [det2]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hz <;> apply h <;> linarith

private lemma exists_good_perturbation (S : Finset E) :
    ∃ δ : S → ℝ, ∀ a b c d : S,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      No3Collinear (a : E) (b : E) (c : E) (d : E) →
      ∀ (u : E) (v : ℝ),
        ¬ (inner ℝ u (a : E) + v = δ a ∧ inner ℝ u (b : E) + v = δ b ∧
           inner ℝ u (c : E) + v = δ c ∧ inner ℝ u (d : E) + v = δ d) := by
  classical
  suffices ∀ T : Finset S, ∃ δ : S → ℝ, ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      No3Collinear (a : E) (b : E) (c : E) (d : E) →
      ∀ (u : E) (v : ℝ),
        ¬ (inner ℝ u (a : E) + v = δ a ∧ inner ℝ u (b : E) + v = δ b ∧
           inner ℝ u (c : E) + v = δ c ∧ inner ℝ u (d : E) + v = δ d) by
    obtain ⟨δ, hδ⟩ := this Finset.univ
    exact ⟨δ, fun a b c d => hδ a (Finset.mem_univ _) b (Finset.mem_univ _)
      c (Finset.mem_univ _) d (Finset.mem_univ _)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ ha => (Finset.notMem_empty _ ha).elim⟩
  | @insert w T hw ih =>
    obtain ⟨δ, hδ⟩ := ih
    let val : S × S × S → ℝ := fun ⟨p, q, r⟩ =>
      let D := det2 ((q : E) - p) ((r : E) - p)
      let cb := det2 ((w : E) - p) ((r : E) - p) / D
      let cc := det2 ((q : E) - p) ((w : E) - p) / D
      let ca := 1 - cb - cc
      ca * δ p + cb * δ q + cc * δ r
    let bad : Finset ℝ := (T ×ˢ (T ×ˢ T)).image val
    have hnot : ∃ r0 : ℝ, r0 ∉ bad := by
      by_cases hne : bad.Nonempty
      · refine ⟨bad.max' hne + 1, fun hmem => ?_⟩
        have hle := Finset.le_max' bad _ hmem
        linarith
      · exact ⟨0, fun hmem => hne ⟨0, hmem⟩⟩
    obtain ⟨r0, hr0⟩ := hnot
    let δ' : S → ℝ := fun z => if z = w then r0 else δ z
    have hδ'_eq : ∀ z ∈ T, δ' z = δ z := fun z hz => if_neg (fun (h : z = w) => hw (h ▸ hz))
    have hcheck_w : ∀ p ∈ T, ∀ q ∈ T, ∀ r ∈ T, det2 ((q : E) - p) ((r : E) - p) ≠ 0 →
        ∀ (u : E) (v : ℝ),
          ¬ (inner ℝ u (p : E) + v = δ' p ∧ inner ℝ u (q : E) + v = δ' q ∧
             inner ℝ u (r : E) + v = δ' r ∧ inner ℝ u (w : E) + v = δ' w) := by
      intro p hp q hq r hr hD u v ⟨hup, huq, hur, huw⟩
      obtain ⟨hsum, hcomb⟩ := bary_coords (u := (p : E)) (v := (q : E)) (w := (r : E)) (p := (w : E)) hD
      have heval := affine_eval_combo u v (u := (p : E)) (v := (q : E)) (w := (r : E)) hsum
      rw [hcomb, huw, hup, huq, hur, hδ'_eq p hp, hδ'_eq q hq, hδ'_eq r hr] at heval
      simp only [δ', if_pos rfl] at heval
      apply hr0
      refine Finset.mem_image.mpr ⟨(p, q, r), Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, hr⟩⟩, ?_⟩
      exact heval.symm
    refine ⟨δ', fun a ha b hb c hc d hd hab hac had hbc hbd hcd hno u v haff => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | haT
    · have hbT : b ∈ T := (Finset.mem_insert.mp hb).resolve_left hab.symm
      have hcT : c ∈ T := (Finset.mem_insert.mp hc).resolve_left hac.symm
      have hdT : d ∈ T := (Finset.mem_insert.mp hd).resolve_left had.symm
      exact hcheck_w b hbT c hcT d hdT hno.2.2.2 u v ⟨haff.2.1, haff.2.2.1, haff.2.2.2, haff.1⟩
    · rcases Finset.mem_insert.mp hb with rfl | hbT
      · have hcT : c ∈ T := (Finset.mem_insert.mp hc).resolve_left hbc.symm
        have hdT : d ∈ T := (Finset.mem_insert.mp hd).resolve_left hbd.symm
        exact hcheck_w a haT c hcT d hdT hno.2.2.1 u v ⟨haff.1, haff.2.2.1, haff.2.2.2, haff.2.1⟩
      · rcases Finset.mem_insert.mp hc with rfl | hcT
        · have hdT : d ∈ T := (Finset.mem_insert.mp hd).resolve_left hcd.symm
          exact hcheck_w a haT b hbT d hdT hno.2.1 u v ⟨haff.1, haff.2.1, haff.2.2.2, haff.2.2.1⟩
        · rcases Finset.mem_insert.mp hd with rfl | hdT
          · exact hcheck_w a haT b hbT c hcT hno.1 u v haff
          · rw [hδ'_eq a haT, hδ'_eq b hbT, hδ'_eq c hcT, hδ'_eq d hdT] at haff
            exact hδ a haT b hbT c hcT d hdT hab hac had hbc hbd hcd hno u v haff

private structure GoodHeight (S : Finset E) (h : S → ℝ) : Prop where
  strict_collinear : ∀ (x z y : S) (t : ℝ), x ≠ y → 0 < t → t < 1 →
    (z : E) = (1 - t) • (x : E) + t • (y : E) → h z < (1 - t) * h x + t * h y
  strict_triangle : ∀ (u v w y : S), det2 ((v : E) - u) ((w : E) - u) ≠ 0 →
    y ≠ u → y ≠ v → y ≠ w →
    let D := det2 ((v : E) - u) ((w : E) - u)
    let cb := det2 ((y : E) - u) ((w : E) - u) / D
    let cc := det2 ((v : E) - u) ((y : E) - u) / D
    let ca := 1 - cb - cc
    0 ≤ ca → 0 ≤ cb → 0 ≤ cc → h y < ca * h u + cb * h v + cc * h w
  no_four_coplanar : ∀ (a b c d : S),
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    No3Collinear (a : E) (b : E) (c : E) (d : E) →
    ∀ (u : E) (v : ℝ),
      ¬ (inner ℝ u (a : E) + v = h a ∧ inner ℝ u (b : E) + v = h b ∧
         inner ℝ u (c : E) + v = h c ∧ inner ℝ u (d : E) + v = h d)
  empty_circle_transfer : ∀ (x y z₁ z₂ : S), x ≠ y →
    let d₁ := det2 ((y : E) - x) ((z₁ : E) - x)
    let d₂ := det2 ((y : E) - x) ((z₂ : E) - x)
    d₁ < 0 → 0 < d₂ →
    let α := d₂ / (d₂ - d₁)
    let β := (-d₁) / (d₂ - d₁)
    let p := α • (z₁ : E) + β • (z₂ : E)
    let lam := inner ℝ (p - (x : E)) ((y : E) - x) / ‖(y : E) - x‖ ^ 2
    α * ‖(z₁ : E)‖ ^ 2 + β * ‖(z₂ : E)‖ ^ 2 < (1 - lam) * ‖(x : E)‖ ^ 2 + lam * ‖(y : E)‖ ^ 2 →
    α * h z₁ + β * h z₂ < (1 - lam) * h x + lam * h y

private lemma exists_small_pos_linear (A B : ℝ) (hA : 0 < A) :
    ∃ ε > 0, ∀ t, 0 < t → t < ε → 0 < A + t * B := by
  refine ⟨A / (|B| + 1), div_pos hA (by positivity), fun t ht0 htlt => ?_⟩
  have hB : |B| + 1 > 0 := by positivity
  have h1 : t * (|B| + 1) < A := (lt_div_iff₀ hB).mp htlt
  have h2 : -(t * B) ≤ t * |B| := by
    have : -B ≤ |B| := neg_le_abs B
    nlinarith
  nlinarith

private lemma exists_good_height (S : Finset E) : ∃ h : S → ℝ, GoodHeight S h := by
  classical
  obtain ⟨δ, hδ⟩ := exists_good_perturbation S
  let h : ℝ → S → ℝ := fun t z => ‖(z : E)‖ ^ 2 + t * δ z
  have h1 : ∃ ε₁ > 0, ∀ t, 0 < t → t < ε₁ →
      ∀ (x z y : S) (lam : ℝ), x ≠ y → 0 < lam → lam < 1 →
        (z : E) = (1 - lam) • (x : E) + lam • (y : E) →
        h t z < (1 - lam) * h t x + lam * h t y := by
    let I : Finset (S × S × S) := Finset.univ
    have hI : ∀ i ∈ I, ∃ ε > 0, ∀ t, 0 < t → t < ε →
        let (x, z, y) := i
        ∀ (lam : ℝ), x ≠ y → 0 < lam → lam < 1 →
          (z : E) = (1 - lam) • (x : E) + lam • (y : E) →
          h t z < (1 - lam) * h t x + lam * h t y := by
      rintro ⟨x, z, y⟩ _
      by_cases hcond : x ≠ y ∧ ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ (z : E) = (1 - lam) • (x : E) + lam • (y : E)
      · rcases hcond with ⟨hxy, lam0, hlam0, hlam1, hz0⟩
        have hxyE : (x : E) ≠ (y : E) := fun heq => hxy (Subtype.ext heq)
        have hsc := norm_sq_strict_convex_pair hxyE hlam0 hlam1
        rw [← hz0] at hsc
        obtain ⟨ε, hε, hlin⟩ := exists_small_pos_linear
          ((1 - lam0) * ‖(x : E)‖ ^ 2 + lam0 * ‖(y : E)‖ ^ 2 - ‖(z : E)‖ ^ 2)
          ((1 - lam0) * δ x + lam0 * δ y - δ z) (sub_pos.mpr hsc)
        refine ⟨ε, hε, fun t ht0 htlt lam _ _ _ hz => ?_⟩
        have hlam_eq : lam = lam0 := by
          have hsub : (lam - lam0) • ((y : E) - x) = 0 := by
            have heq := hz0.symm.trans hz
            ext i
            have hi := congrArg (fun p : E => p i) heq
            simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
            linarith
          rcases smul_eq_zero.mp hsub with h0 | hyx
          · linarith
          · exact (hxyE (sub_eq_zero.mp hyx).symm).elim
        subst hlam_eq
        have := hlin t ht0 htlt
        dsimp only [h]
        linarith
      · refine ⟨1, one_pos, fun t _ _ lam hxy hl0 hl1 hz => ?_⟩
        exact (hcond ⟨hxy, lam, hl0, hl1, hz⟩).elim
    obtain ⟨ε₁, hε₁, hP⟩ := exists_pos_forall_of_finset I _ hI
    exact ⟨ε₁, hε₁, fun t ht0 htlt x z y => hP t ht0 htlt (x, z, y) (Finset.mem_univ _)⟩
  have h2 : ∃ ε₂ > 0, ∀ t, 0 < t → t < ε₂ →
      ∀ (u v w y : S), det2 ((v : E) - u) ((w : E) - u) ≠ 0 →
        y ≠ u → y ≠ v → y ≠ w →
        let D := det2 ((v : E) - u) ((w : E) - u)
        let cb := det2 ((y : E) - u) ((w : E) - u) / D
        let cc := det2 ((v : E) - u) ((y : E) - u) / D
        let ca := 1 - cb - cc
        0 ≤ ca → 0 ≤ cb → 0 ≤ cc →
        h t y < ca * h t u + cb * h t v + cc * h t w := by
    let I : Finset (S × S × S × S) := Finset.univ
    have hI : ∀ i ∈ I, ∃ ε > 0, ∀ t, 0 < t → t < ε →
        let (u, v, w, y) := i
        det2 ((v : E) - u) ((w : E) - u) ≠ 0 →
        y ≠ u → y ≠ v → y ≠ w →
        let D := det2 ((v : E) - u) ((w : E) - u)
        let cb := det2 ((y : E) - u) ((w : E) - u) / D
        let cc := det2 ((v : E) - u) ((y : E) - u) / D
        let ca := 1 - cb - cc
        0 ≤ ca → 0 ≤ cb → 0 ≤ cc →
        h t y < ca * h t u + cb * h t v + cc * h t w := by
      rintro ⟨u, v, w, y⟩ _
      let D := det2 ((v : E) - u) ((w : E) - u)
      let cb := det2 ((y : E) - u) ((w : E) - u) / D
      let cc := det2 ((v : E) - u) ((y : E) - u) / D
      let ca := 1 - cb - cc
      by_cases hcond : D ≠ 0 ∧ y ≠ u ∧ y ≠ v ∧ y ≠ w ∧ 0 ≤ ca ∧ 0 ≤ cb ∧ 0 ≤ cc
      · rcases hcond with ⟨hD, hyu, hyv, hyw, hca, hcb, hcc⟩
        obtain ⟨hsum, hcomb⟩ := bary_coords (u := (u : E)) (v := (v : E)) (w := (w : E)) (p := (y : E)) hD
        have huv : (u : E) ≠ (v : E) := by
          intro heq; apply hD; dsimp only [D]; rw [heq, sub_self]; simp [det2]
        have hvw : (v : E) ≠ (w : E) := by
          intro heq; apply hD; dsimp only [D]; rw [heq]; exact det2_self _
        have hwu : (w : E) ≠ (u : E) := by
          intro heq; apply hD; dsimp only [D]; rw [heq, sub_self]; simp [det2]
        have hne1 : ¬ (ca = 1 ∨ cb = 1 ∨ cc = 1) := by
          rintro (hca1 | hcb1 | hcc1)
          · have hcb0 : cb = 0 := by linarith
            have hcc0 : cc = 0 := by linarith
            change ca • (u : E) + cb • (v : E) + cc • (w : E) = (y : E) at hcomb
            rw [hca1, hcb0, hcc0, one_smul, zero_smul, zero_smul, add_zero, add_zero] at hcomb
            exact hyu (Subtype.ext hcomb.symm)
          · have hca0 : ca = 0 := by linarith
            have hcc0 : cc = 0 := by linarith
            change ca • (u : E) + cb • (v : E) + cc • (w : E) = (y : E) at hcomb
            rw [hca0, hcb1, hcc0, one_smul, zero_smul, zero_smul, zero_add, add_zero] at hcomb
            exact hyv (Subtype.ext hcomb.symm)
          · have hca0 : ca = 0 := by linarith
            have hcb0 : cb = 0 := by linarith
            change ca • (u : E) + cb • (v : E) + cc • (w : E) = (y : E) at hcomb
            rw [hca0, hcb0, hcc1, one_smul, zero_smul, zero_smul, zero_add, zero_add] at hcomb
            exact hyw (Subtype.ext hcomb.symm)
        have hsc := norm_sq_strict_convex_triple hca hcb hcc hsum huv hvw hwu hne1
        rw [hcomb] at hsc
        obtain ⟨ε, hε, hlin⟩ := exists_small_pos_linear
          (ca * ‖(u : E)‖ ^ 2 + cb * ‖(v : E)‖ ^ 2 + cc * ‖(w : E)‖ ^ 2 - ‖(y : E)‖ ^ 2)
          (ca * δ u + cb * δ v + cc * δ w - δ y) (sub_pos.mpr hsc)
        refine ⟨ε, hε, fun t ht0 htlt _ _ _ _ _ _ _ => ?_⟩
        have := hlin t ht0 htlt
        dsimp only [h]
        linarith
      · refine ⟨1, one_pos, fun t _ _ hD hyu hyv hyw hca hcb hcc => ?_⟩
        exact (hcond ⟨hD, hyu, hyv, hyw, hca, hcb, hcc⟩).elim
    obtain ⟨ε₂, hε₂, hP⟩ := exists_pos_forall_of_finset I _ hI
    exact ⟨ε₂, hε₂, fun t ht0 htlt u v w y => hP t ht0 htlt (u, v, w, y) (Finset.mem_univ _)⟩
  have h3 : ∃ ε₃ > 0, ∀ t, 0 < t → t < ε₃ →
      ∀ (a b c d : S), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        No3Collinear (a : E) (b : E) (c : E) (d : E) →
        ∀ (u : E) (v : ℝ),
          ¬ (inner ℝ u (a : E) + v = h t a ∧ inner ℝ u (b : E) + v = h t b ∧
             inner ℝ u (c : E) + v = h t c ∧ inner ℝ u (d : E) + v = h t d) := by
    let I : Finset (S × S × S × S) := Finset.univ
    have hI : ∀ i ∈ I, ∃ ε > 0, ∀ t, 0 < t → t < ε →
        let (a, b, c, d) := i
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        No3Collinear (a : E) (b : E) (c : E) (d : E) →
        ∀ (u : E) (v : ℝ),
          ¬ (inner ℝ u (a : E) + v = h t a ∧ inner ℝ u (b : E) + v = h t b ∧
             inner ℝ u (c : E) + v = h t c ∧ inner ℝ u (d : E) + v = h t d) := by
      rintro ⟨a, b, c, d⟩ _
      by_cases hcond : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          No3Collinear (a : E) (b : E) (c : E) (d : E)
      · rcases hcond with ⟨hab, hac, had, hbc, hbd, hcd, hno⟩
        have hD : det2 ((b : E) - a) ((c : E) - a) ≠ 0 := hno.1
        obtain ⟨hsum, hcomb⟩ := bary_coords (u := (a : E)) (v := (b : E)) (w := (c : E)) (p := (d : E)) hD
        let D := det2 ((b : E) - a) ((c : E) - a)
        let cb := det2 ((d : E) - a) ((c : E) - a) / D
        let cc := det2 ((b : E) - a) ((d : E) - a) / D
        let ca := 1 - cb - cc
        let A := ‖(d : E)‖ ^ 2 - (ca * ‖(a : E)‖ ^ 2 + cb * ‖(b : E)‖ ^ 2 + cc * ‖(c : E)‖ ^ 2)
        let B := δ d - (ca * δ a + cb * δ b + cc * δ c)
        have hB : B ≠ 0 := by
          intro hB0
          obtain ⟨u, v, hua, hub, huc⟩ := exists_unique_affine_triple hD (δ a) (δ b) (δ c)
          have hud : inner ℝ u (d : E) + v = δ d := by
            have he := affine_eval_combo u v (u := (a : E)) (v := (b : E)) (w := (c : E)) hsum
            rw [hcomb, hua, hub, huc] at he
            dsimp only [B] at hB0
            linarith
          exact hδ a b c d hab hac had hbc hbd hcd hno u v ⟨hua, hub, huc, hud⟩
        have hε : ∃ ε > 0, ∀ t, 0 < t → t < ε → A + t * B ≠ 0 := by
          by_cases hA0 : A = 0
          · refine ⟨1, one_pos, fun t ht0 _ hzero => ?_⟩
            rw [hA0, zero_add] at hzero
            rcases mul_eq_zero.mp hzero with rfl | hB'
            · linarith
            · exact hB hB'
          · refine ⟨|A| / |B|, div_pos (abs_pos.mpr hA0) (abs_pos.mpr hB), fun t ht0 htlt hzero => ?_⟩
            have h1 : t * |B| < |A| := (lt_div_iff₀ (abs_pos.mpr hB)).mp htlt
            have h2 : |A| = |-(t * B)| := by congr 1; linarith
            rw [abs_neg, abs_mul, abs_of_pos ht0] at h2
            linarith
        obtain ⟨ε, hεpos, hne0⟩ := hε
        refine ⟨ε, hεpos, fun t ht0 htlt _ _ _ _ _ _ _ u v ⟨hua, hub, huc, hud⟩ => ?_⟩
        have he := affine_eval_combo u v (u := (a : E)) (v := (b : E)) (w := (c : E)) hsum
        rw [hcomb, hua, hub, huc, hud] at he
        apply hne0 t ht0 htlt
        dsimp only [A, B, h] at he ⊢
        linarith
      · refine ⟨1, one_pos, fun t _ _ hab hac had hbc hbd hcd hno _ _ _ => ?_⟩
        exact (hcond ⟨hab, hac, had, hbc, hbd, hcd, hno⟩).elim
    obtain ⟨ε₃, hε₃, hP⟩ := exists_pos_forall_of_finset I _ hI
    exact ⟨ε₃, hε₃, fun t ht0 htlt a b c d => hP t ht0 htlt (a, b, c, d) (Finset.mem_univ _)⟩
  have h4 : ∃ ε₄ > 0, ∀ t, 0 < t → t < ε₄ →
      ∀ (x y z₁ z₂ : S), x ≠ y →
        let d₁ := det2 ((y : E) - x) ((z₁ : E) - x)
        let d₂ := det2 ((y : E) - x) ((z₂ : E) - x)
        d₁ < 0 → 0 < d₂ →
        let α := d₂ / (d₂ - d₁)
        let β := (-d₁) / (d₂ - d₁)
        let p := α • (z₁ : E) + β • (z₂ : E)
        let lam := inner ℝ (p - (x : E)) ((y : E) - x) / ‖(y : E) - x‖ ^ 2
        α * ‖(z₁ : E)‖ ^ 2 + β * ‖(z₂ : E)‖ ^ 2 < (1 - lam) * ‖(x : E)‖ ^ 2 + lam * ‖(y : E)‖ ^ 2 →
        α * h t z₁ + β * h t z₂ < (1 - lam) * h t x + lam * h t y := by
    let I : Finset (S × S × S × S) := Finset.univ
    have hI : ∀ i ∈ I, ∃ ε > 0, ∀ t, 0 < t → t < ε →
        let (x, y, z₁, z₂) := i
        x ≠ y →
        let d₁ := det2 ((y : E) - x) ((z₁ : E) - x)
        let d₂ := det2 ((y : E) - x) ((z₂ : E) - x)
        d₁ < 0 → 0 < d₂ →
        let α := d₂ / (d₂ - d₁)
        let β := (-d₁) / (d₂ - d₁)
        let p := α • (z₁ : E) + β • (z₂ : E)
        let lam := inner ℝ (p - (x : E)) ((y : E) - x) / ‖(y : E) - x‖ ^ 2
        α * ‖(z₁ : E)‖ ^ 2 + β * ‖(z₂ : E)‖ ^ 2 < (1 - lam) * ‖(x : E)‖ ^ 2 + lam * ‖(y : E)‖ ^ 2 →
        α * h t z₁ + β * h t z₂ < (1 - lam) * h t x + lam * h t y := by
      rintro ⟨x, y, z₁, z₂⟩ _
      let d₁ := det2 ((y : E) - x) ((z₁ : E) - x)
      let d₂ := det2 ((y : E) - x) ((z₂ : E) - x)
      let α := d₂ / (d₂ - d₁)
      let β := (-d₁) / (d₂ - d₁)
      let p := α • (z₁ : E) + β • (z₂ : E)
      let lam := inner ℝ (p - (x : E)) ((y : E) - x) / ‖(y : E) - x‖ ^ 2
      by_cases hcond : x ≠ y ∧ d₁ < 0 ∧ 0 < d₂ ∧
          α * ‖(z₁ : E)‖ ^ 2 + β * ‖(z₂ : E)‖ ^ 2 < (1 - lam) * ‖(x : E)‖ ^ 2 + lam * ‖(y : E)‖ ^ 2
      · rcases hcond with ⟨_, _, _, hlt⟩
        obtain ⟨ε, hε, hlin⟩ := exists_small_pos_linear
          ((1 - lam) * ‖(x : E)‖ ^ 2 + lam * ‖(y : E)‖ ^ 2 - (α * ‖(z₁ : E)‖ ^ 2 + β * ‖(z₂ : E)‖ ^ 2))
          ((1 - lam) * δ x + lam * δ y - (α * δ z₁ + β * δ z₂)) (sub_pos.mpr hlt)
        refine ⟨ε, hε, fun t ht0 htlt _ _ _ _ => ?_⟩
        have := hlin t ht0 htlt
        dsimp only [h]
        linarith
      · refine ⟨1, one_pos, fun t _ _ hxy hd1 hd2 hlt => ?_⟩
        exact (hcond ⟨hxy, hd1, hd2, hlt⟩).elim
    obtain ⟨ε₄, hε₄, hP⟩ := exists_pos_forall_of_finset I _ hI
    exact ⟨ε₄, hε₄, fun t ht0 htlt x y z₁ z₂ => hP t ht0 htlt (x, y, z₁, z₂) (Finset.mem_univ _)⟩
  obtain ⟨ε₁, hε₁, hP1⟩ := h1
  obtain ⟨ε₂, hε₂, hP2⟩ := h2
  obtain ⟨ε₃, hε₃, hP3⟩ := h3
  obtain ⟨ε₄, hε₄, hP4⟩ := h4
  let ε := min (min ε₁ ε₂) (min ε₃ ε₄)
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)
  let t0 := ε / 2
  have ht0 : 0 < t0 := half_pos hε
  have ht1 : t0 < ε₁ := lt_of_lt_of_le (half_lt_self hε) (le_trans (min_le_left _ _) (min_le_left _ _))
  have ht2 : t0 < ε₂ := lt_of_lt_of_le (half_lt_self hε) (le_trans (min_le_left _ _) (min_le_right _ _))
  have ht3 : t0 < ε₃ := lt_of_lt_of_le (half_lt_self hε) (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht4 : t0 < ε₄ := lt_of_lt_of_le (half_lt_self hε) (le_trans (min_le_right _ _) (min_le_right _ _))
  exact ⟨h t0, ⟨hP1 t0 ht0 ht1, hP2 t0 ht0 ht2, hP3 t0 ht0 ht3, hP4 t0 ht0 ht4⟩⟩

private lemma no_three_collinear_on_affine {S : Finset E} {h : S → ℝ} (hg : GoodHeight S h)
    {a : E} {b : ℝ} {p q r : S} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : inner ℝ a (p : E) + b = h p)
    (hq : inner ℝ a (q : E) + b = h q)
    (hr : inner ℝ a (r : E) + b = h r) :
    det2 ((q : E) - p) ((r : E) - p) ≠ 0 := by
  intro hd
  have hpqE : (p : E) ≠ (q : E) := fun heq => hpq (Subtype.ext heq)
  have hcol := collinear_of_det2_zero hpqE hd
  dsimp only at hcol
  set t := inner ℝ ((r : E) - p) ((q : E) - p) / ‖(q : E) - p‖ ^ 2
  have ht0 : t ≠ 0 := by
    intro ht
    rw [ht, sub_zero, one_smul, zero_smul, add_zero] at hcol
    exact hpr (Subtype.ext hcol.symm)
  have ht1 : t ≠ 1 := by
    intro ht
    rw [ht, sub_self, zero_smul, one_smul, zero_add] at hcol
    exact hqr (Subtype.ext hcol.symm)
  rcases lt_or_gt_of_ne ht0 with hlt0 | hgt0
  · let s := (-t) / (1 - t)
    have hs0 : 0 < s := div_pos (by linarith) (by linarith)
    have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hp_combo : (p : E) = (1 - s) • (r : E) + s • (q : E) := by
      rw [hcol]
      ext i; simp only [s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [show (1 - t : ℝ) ≠ 0 by linarith]; ring
    have hlt := hg.strict_collinear r p q s hqr.symm hs0 hs1 hp_combo
    have he := affine_eval_pair a b (x := (r : E)) (y := (q : E)) (t := s)
    rw [← hp_combo, hp, hr, hq] at he
    linarith
  · rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
    · have hlt := hg.strict_collinear p r q t hpq hgt0 hlt1 hcol
      have he := affine_eval_pair a b (x := (p : E)) (y := (q : E)) (t := t)
      rw [← hcol, hr, hp, hq] at he
      linarith
    · let s := 1 / t
      have hs0 : 0 < s := div_pos one_pos (by linarith)
      have hs1 : s < 1 := (div_lt_one (by linarith)).mpr hgt1
      have hq_combo : (q : E) = (1 - s) • (p : E) + s • (r : E) := by
        rw [hcol]
        ext i; simp only [s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [show (t : ℝ) ≠ 0 by linarith]; ring
      have hlt := hg.strict_collinear p q r s hpr hs0 hs1 hq_combo
      have he := affine_eval_pair a b (x := (p : E)) (y := (r : E)) (t := s)
      rw [← hq_combo, hq, hp, hr] at he
      linarith

private lemma at_most_three_on_affine {S : Finset E} {h : S → ℝ} (hg : GoodHeight S h)
    {a : E} {b : ℝ} {p q r s : S}
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hp : inner ℝ a (p : E) + b = h p)
    (hq : inner ℝ a (q : E) + b = h q)
    (hr : inner ℝ a (r : E) + b = h r)
    (hs : inner ℝ a (s : E) + b = h s) : False := by
  have hno : No3Collinear (p : E) (q : E) (r : E) (s : E) :=
    ⟨no_three_collinear_on_affine hg hpq hpr hqr hp hq hr,
     no_three_collinear_on_affine hg hpq hps hqs hp hq hs,
     no_three_collinear_on_affine hg hpr hps hrs hp hr hs,
     no_three_collinear_on_affine hg hqr hqs hrs hq hr hs⟩
  exact hg.no_four_coplanar p q r s hpq hpr hps hqr hqs hrs hno a b ⟨hp, hq, hr, hs⟩

private def LowerHullGraph (S : Finset E) (h : S → ℝ) : SimpleGraph S where
  Adj x y := x ≠ y ∧ ∃ (a : E) (b : ℝ),
    inner ℝ a (x : E) + b = h x ∧ inner ℝ a (y : E) + b = h y ∧
    ∀ z : S, z ≠ x → z ≠ y → inner ℝ a (z : E) + b < h z
  symm := ⟨fun _ _ ⟨hxy, a, b, hx, hy, hlt⟩ =>
    ⟨hxy.symm, a, b, hy, hx, fun z hzy hzx => hlt z hzx hzy⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma tilt_edge_of_weak_support {S : Finset E} {h : S → ℝ} (hg : GoodHeight S h)
    {u v : S} (huv : u ≠ v) {a : E} {b : ℝ}
    (hu : inner ℝ a (u : E) + b = h u)
    (hv : inner ℝ a (v : E) + b = h v)
    (hle : ∀ z : S, inner ℝ a (z : E) + b ≤ h z) :
    (LowerHullGraph S h).Adj u v := by
  classical
  let F := Finset.univ.filter (fun z : S => z ≠ u ∧ z ≠ v ∧ inner ℝ a (z : E) + b = h z)
  by_cases hF : F.Nonempty
  · obtain ⟨r, hrF⟩ := hF
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hrF
    rcases hrF with ⟨hru, hrv, hr_eq⟩
    have hstrict : ∀ z : S, z ≠ u → z ≠ v → z ≠ r → inner ℝ a (z : E) + b < h z := by
      intro z hzu hzv hzr
      refine lt_of_le_of_ne (hle z) ?_
      intro hz_eq
      exact at_most_three_on_affine hg huv hru.symm hzu.symm hrv.symm hzv.symm hzr.symm hu hv hr_eq hz_eq
    have hd : det2 ((v : E) - u) ((r : E) - u) ≠ 0 :=
      no_three_collinear_on_affine hg huv hru.symm hrv.symm hu hv hr_eq
    let sgn : ℝ := if 0 < det2 ((v : E) - u) ((r : E) - u) then 1 else -1
    let n : E := sgn • rot90 ((v : E) - u)
    have hnu : inner ℝ n ((u : E) - u) = 0 := by simp
    have hnv : inner ℝ n ((v : E) - u) = 0 := by
      simp only [n, inner_smul_left, inner_rot90_eq_det2, det2_self, mul_zero]
    have hnr : 0 < inner ℝ n ((r : E) - u) := by
      simp only [n, inner_smul_left, inner_rot90_eq_det2, conj_trivial]
      by_cases hpos : 0 < det2 ((v : E) - u) ((r : E) - u)
      · simp [sgn, hpos]
      · simp only [sgn, if_neg hpos]
        have hneg : det2 ((v : E) - u) ((r : E) - u) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd
        linarith
    have hfin : ∃ ε > 0, ∀ t, 0 < t → t < ε →
        ∀ z ∈ Finset.univ, z ≠ u → z ≠ v → z ≠ r →
          inner ℝ a (z : E) + b - t * inner ℝ n ((z : E) - u) < h z := by
      apply exists_pos_forall_of_finset
      intro z _
      by_cases h3 : z ≠ u ∧ z ≠ v ∧ z ≠ r
      · rcases h3 with ⟨hzu, hzv, hzr⟩
        have hgap : 0 < h z - (inner ℝ a (z : E) + b) := sub_pos.mpr (hstrict z hzu hzv hzr)
        obtain ⟨ε, hε, hlin⟩ := exists_small_pos_linear (h z - (inner ℝ a (z : E) + b))
          (inner ℝ n ((z : E) - u)) hgap
        exact ⟨ε, hε, fun t ht0 htlt _ _ _ => by have := hlin t ht0 htlt; linarith⟩
      · exact ⟨1, one_pos, fun _ _ _ hzu hzv hzr => (h3 ⟨hzu, hzv, hzr⟩).elim⟩
    obtain ⟨ε, hε, hP⟩ := hfin
    let t := ε / 2
    have ht0 : 0 < t := half_pos hε
    have htlt : t < ε := half_lt_self hε
    let a' : E := a - t • n
    let b' : ℝ := b + t * inner ℝ n (u : E)
    have heval' : ∀ p : E, inner ℝ a' p + b' = inner ℝ a p + b - t * inner ℝ n (p - u) := by
      intro p
      simp only [a', b', inner_sub_left, inner_smul_left, inner_sub_right, conj_trivial]
      ring
    refine ⟨huv, a', b', ?_, ?_, ?_⟩
    · rw [heval', sub_self, inner_zero_right, mul_zero, sub_zero, hu]
    · rw [heval', hnv, mul_zero, sub_zero, hv]
    · intro z hzu hzv
      rw [heval']
      by_cases hzr : z = r
      · subst hzr; rw [hr_eq]; nlinarith
      · exact hP t ht0 htlt z (Finset.mem_univ _) hzu hzv hzr
  · refine ⟨huv, a, b, hu, hv, fun z hzu hzv => ?_⟩
    refine lt_of_le_of_ne (hle z) ?_
    intro hz_eq
    exact hF ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, hzv, hz_eq⟩⟩

private lemma exists_min_support_weights {S : Finset E} (h : S → ℝ) {x y : S} (hxy : x ≠ y) :
    let m : E := (1 / 2 : ℝ) • ((x : E) + (y : E))
    ∃ w : S → ℝ,
      (∀ z, 0 ≤ w z) ∧ (∑ z, w z = 1) ∧ (∑ z, w z • (z : E) = m) ∧
      (∀ w' : S → ℝ, (∀ z, 0 ≤ w' z) → (∑ z, w' z = 1) → (∑ z, w' z • (z : E) = m) →
        ∑ z, w z * h z ≤ ∑ z, w' z * h z) ∧
      (∀ w' : S → ℝ, (∀ z, 0 ≤ w' z) → (∑ z, w' z = 1) → (∑ z, w' z • (z : E) = m) →
        ∑ z, w' z * h z = ∑ z, w z * h z →
        (Finset.univ.filter (fun z => w z ≠ 0)).card ≤
        (Finset.univ.filter (fun z => w' z ≠ 0)).card) := by
  classical
  intro m
  let W : Set (S → ℝ) :=
    { w | (∀ z, 0 ≤ w z) ∧ (∑ z, w z = 1) ∧ (∑ z, w z • (z : E) = m) }
  have hW_ne : W.Nonempty := by
    let w0 : S → ℝ := fun z => if z = x then 1 / 2 else if z = y then 1 / 2 else 0
    refine ⟨w0, ?_, ?_, ?_⟩
    · intro z; dsimp only [w0]; split_ifs <;> linarith
    · have hsum : ∑ z : S, w0 z = w0 x + w0 y := by
        rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset S))]
        · rw [Finset.sum_pair hxy]
        · intro z _ hz
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          simp [w0, hz.1, hz.2]
      rw [hsum]
      simp [w0, hxy.symm]
      norm_num
    · have hsum : ∑ z : S, w0 z • (z : E) = w0 x • (x : E) + w0 y • (y : E) := by
        rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset S))]
        · rw [Finset.sum_pair hxy]
        · intro z _ hz
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          simp [w0, hz.1, hz.2]
      rw [hsum]
      simp [w0, hxy.symm, m, smul_add]
  have hW_sub : W ⊆ Set.pi Set.univ (fun _ : S => Set.Icc (0 : ℝ) 1) := by
    intro w ⟨hnn, hsum, _⟩ z _
    refine ⟨hnn z, ?_⟩
    have := Finset.single_le_sum (fun u _ => hnn u) (Finset.mem_univ z)
    linarith
  have hW_closed : IsClosed W := by
    have h1 : IsClosed { w : S → ℝ | ∀ z, 0 ≤ w z } := by
      have : { w : S → ℝ | ∀ z, 0 ≤ w z } = ⋂ z : S, { w : S → ℝ | 0 ≤ w z } := by
        ext w; simp
      rw [this]
      exact isClosed_iInter (fun z => isClosed_le continuous_const (continuous_apply z))
    have h2 : IsClosed { w : S → ℝ | ∑ z, w z = 1 } :=
      isClosed_eq (continuous_finsetSum _ (fun z _ => continuous_apply z)) continuous_const
    have h3 : IsClosed { w : S → ℝ | ∑ z, w z • (z : E) = m } :=
      isClosed_eq (continuous_finsetSum _ (fun z _ => (continuous_apply z).smul continuous_const))
        continuous_const
    have hW_eq : W = { w : S → ℝ | ∀ z, 0 ≤ w z } ∩ ({ w : S → ℝ | ∑ z, w z = 1 } ∩
        { w : S → ℝ | ∑ z, w z • (z : E) = m }) := by
      ext w; simp [W]
    rw [hW_eq]
    exact h1.inter (h2.inter h3)
  have hW_compact : IsCompact W :=
    (isCompact_univ_pi (fun _ : S => isCompact_Icc)).of_isClosed_subset hW_closed hW_sub
  have hf_cont : Continuous (fun w : S → ℝ => ∑ z, w z * h z) :=
    continuous_finsetSum _ (fun z _ => (continuous_apply z).mul continuous_const)
  obtain ⟨w_min, hw_minW, hw_min⟩ := hW_compact.exists_isMinOn hW_ne hf_cont.continuousOn
  let P : ℕ → Prop := fun k => ∃ w ∈ W, ∑ z, w z * h z = ∑ z, w_min z * h z ∧
    (Finset.univ.filter (fun z => w z ≠ 0)).card = k
  have hP : ∃ k, P k := ⟨_, w_min, hw_minW, rfl, rfl⟩
  let k0 := Nat.find hP
  obtain ⟨w, hwW, hwf, hwk⟩ := Nat.find_spec hP
  refine ⟨w, hwW.1, hwW.2.1, hwW.2.2, ?_, ?_⟩
  · intro w' h1 h2 h3
    rw [hwf]
    exact hw_min ⟨h1, h2, h3⟩
  · intro w' h1 h2 h3 hfeq
    rw [hwk]
    exact Nat.find_min' hP ⟨w', ⟨h1, h2, h3⟩, hfeq.trans hwf, rfl⟩

private lemma min_support_affinely_independent {S : Finset E} {h : S → ℝ} {m : E} {w : S → ℝ}
    (hnn : ∀ z, 0 ≤ w z) (hsum : ∑ z, w z = 1) (hbar : ∑ z, w z • (z : E) = m)
    (hmin : ∀ w' : S → ℝ, (∀ z, 0 ≤ w' z) → (∑ z, w' z = 1) → (∑ z, w' z • (z : E) = m) →
      ∑ z, w z * h z ≤ ∑ z, w' z * h z)
    (hcard : ∀ w' : S → ℝ, (∀ z, 0 ≤ w' z) → (∑ z, w' z = 1) → (∑ z, w' z • (z : E) = m) →
      ∑ z, w' z * h z = ∑ z, w z * h z →
      (Finset.univ.filter (fun z => w z ≠ 0)).card ≤
      (Finset.univ.filter (fun z => w' z ≠ 0)).card)
    {c : S → ℝ}
    (hsupp : ∀ z, w z = 0 → c z = 0)
    (hcsum : ∑ z, c z = 0) (hcbar : ∑ z, c z • (z : E) = 0) :
    ∀ z, c z = 0 := by
  classical
  by_contra hc_ne
  push Not at hc_ne
  obtain ⟨z0, hz0⟩ := hc_ne
  have hneg_exists : ∀ c' : S → ℝ, (∀ z, w z = 0 → c' z = 0) → (∑ z, c' z = 0) →
      (∑ z, c' z • (z : E) = 0) → (∑ z, c' z * h z < 0) → False := by
    intro c' hs' hcs' hcb' hch'
    have hε : ∃ ε > 0, ∀ z ∈ Finset.univ, 0 ≤ w z + ε * c' z := by
      have : ∃ ε > 0, ∀ t, 0 < t → t < ε → ∀ z ∈ Finset.univ, 0 ≤ w z + t * c' z := by
        apply exists_pos_forall_of_finset
        intro z _
        by_cases hwz : w z = 0
        · refine ⟨1, one_pos, fun t _ _ => ?_⟩
          rw [hwz, hs' z hwz, mul_zero, add_zero]
        · have hpos : 0 < w z := lt_of_le_of_ne (hnn z) (Ne.symm hwz)
          obtain ⟨ε, hε, hlin⟩ := exists_small_pos_linear (w z) (c' z) hpos
          exact ⟨ε, hε, fun t ht0 htlt => le_of_lt (hlin t ht0 htlt)⟩
      obtain ⟨ε, hε, hP⟩ := this
      exact ⟨ε / 2, half_pos hε, hP (ε / 2) (half_pos hε) (half_lt_self hε)⟩
    obtain ⟨ε, hε, hnn'⟩ := hε
    let w' : S → ℝ := fun z => w z + ε * c' z
    have h1 : ∑ z, w' z = 1 := by
      simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hcs', mul_zero, add_zero]
    have h2 : ∑ z, w' z • (z : E) = m := by
      have : ∑ z, (w z + ε * c' z) • (z : E) =
          (∑ z, w z • (z : E)) + ε • (∑ z, c' z • (z : E)) := by
        simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      rw [this, hbar, hcb', smul_zero, add_zero]
    have h3 : ∑ z, w' z * h z = (∑ z, w z * h z) + ε * (∑ z, c' z * h z) := by
      simp only [w', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    have hle := hmin w' (fun z => hnn' z (Finset.mem_univ _)) h1 h2
    linarith [mul_neg_of_pos_of_neg hε hch']
  rcases lt_trichotomy (∑ z, c z * h z) 0 with hlt | heq | hgt
  · exact hneg_exists c hsupp hcsum hcbar hlt
  · let c' : S → ℝ := if c z0 < 0 then c else fun z => -c z
    have hs' : ∀ z, w z = 0 → c' z = 0 := by
      intro z hz; dsimp only [c']; split_ifs <;> simp [hsupp z hz]
    have hcs' : ∑ z, c' z = 0 := by
      dsimp only [c']; split_ifs
      · exact hcsum
      · rw [Finset.sum_neg_distrib, hcsum, neg_zero]
    have hcb' : ∑ z, c' z • (z : E) = 0 := by
      dsimp only [c']; split_ifs
      · exact hcbar
      · simp only [neg_smul, Finset.sum_neg_distrib, hcbar, neg_zero]
    have hch' : ∑ z, c' z * h z = 0 := by
      dsimp only [c']; split_ifs
      · exact heq
      · simp only [neg_mul, Finset.sum_neg_distrib, heq, neg_zero]
    have hneg_z0 : c' z0 < 0 := by
      dsimp only [c']; split_ifs with hlt0
      · exact hlt0
      · have hpos0 : 0 < c z0 := lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm hz0)
        linarith
    let N := Finset.univ.filter (fun z : S => c' z < 0)
    have hN_ne : N.Nonempty := ⟨z0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg_z0⟩⟩
    obtain ⟨z_star, hz_star_mem, hz_star_min⟩ :=
      N.exists_min_image (fun z => w z / (-c' z)) hN_ne
    have hcz_neg : c' z_star < 0 := (Finset.mem_filter.mp hz_star_mem).2
    have hwz_pos : 0 < w z_star := by
      refine lt_of_le_of_ne (hnn z_star) ?_
      intro hw0
      have := hs' z_star hw0.symm
      linarith
    let t0 : ℝ := w z_star / (-c' z_star)
    have ht0_pos : 0 < t0 := div_pos hwz_pos (by linarith)
    let w' : S → ℝ := fun z => w z + t0 * c' z
    have hnn' : ∀ z, 0 ≤ w' z := by
      intro z
      dsimp only [w']
      by_cases hcz : c' z < 0
      · have hle := hz_star_min z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcz⟩)
        have hpos : 0 < -c' z := by linarith
        have hmul : t0 * (-c' z) ≤ w z := (le_div_iff₀ hpos).mp hle
        linarith
      · have hge : 0 ≤ c' z := not_lt.mp hcz
        nlinarith [hnn z]
    have h1 : ∑ z, w' z = 1 := by
      simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hcs', mul_zero, add_zero]
    have h2 : ∑ z, w' z • (z : E) = m := by
      have : ∑ z, (w z + t0 * c' z) • (z : E) =
          (∑ z, w z • (z : E)) + t0 • (∑ z, c' z • (z : E)) := by
        simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      rw [this, hbar, hcb', smul_zero, add_zero]
    have h3 : ∑ z, w' z * h z = ∑ z, w z * h z := by
      simp only [w', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hch',
        mul_zero, add_zero]
    have hsub : Finset.univ.filter (fun z => w' z ≠ 0) ⊂
        Finset.univ.filter (fun z => w z ≠ 0) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        intro hw0
        apply hz
        dsimp only [w']
        rw [hw0, hs' z hw0, mul_zero, add_zero]
      · intro heq_set
        have hmem : z_star ∈ Finset.univ.filter (fun z => w z ≠ 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt hwz_pos⟩
        rw [← heq_set] at hmem
        have hne0 : w' z_star ≠ 0 := (Finset.mem_filter.mp hmem).2
        apply hne0
        dsimp only [w', t0]
        have hne : -c' z_star ≠ 0 := by linarith
        have h1 : w z_star / (-c' z_star) * c' z_star = -w z_star := by
          rw [div_mul_eq_mul_div, div_eq_iff hne]; ring
        linarith
    have hlt_card := Finset.card_lt_card hsub
    have hle_card := hcard w' hnn' h1 h2 h3
    omega
  · refine hneg_exists (fun z => -c z) ?_ ?_ ?_ ?_
    · intro z hz; simp [hsupp z hz]
    · rw [Finset.sum_neg_distrib, hcsum, neg_zero]
    · simp only [neg_smul, Finset.sum_neg_distrib, hcbar, neg_zero]
    · simp only [neg_mul, Finset.sum_neg_distrib]; linarith

private lemma exists_nontrivial_relation_four {S : Finset E} {T : Finset S} (hT : 4 ≤ T.card) :
    ∃ c : S → ℝ, (∀ z, z ∉ T → c z = 0) ∧ (∃ z ∈ T, c z ≠ 0) ∧
      (∑ z, c z = 0) ∧ (∑ z, c z • (z : E) = 0) := by
  classical
  let f : (T → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun g i =>
        match i with
        | 0 => ∑ z : T, g z
        | 1 => ∑ z : T, g z * (z.1 : E) 0
        | 2 => ∑ z : T, g z * (z.1 : E) 1
      map_add' := fun g₁ g₂ => by
        ext i; fin_cases i <;> simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun r g => by
        ext i; fin_cases i <;> simp [Finset.mul_sum, mul_assoc] }
  have hrank : Module.finrank ℝ (Fin 3 → ℝ) < Module.finrank ℝ (T → ℝ) := by
    rw [Module.finrank_fin_fun, Module.finrank_pi, Fintype.card_coe]
    omega
  have hnotinj : ¬ Function.Injective f := fun hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
  push Not at hnotinj
  obtain ⟨g, hgker, hgne⟩ := hnotinj
  have hgz : ∃ z : T, g z ≠ 0 := by
    by_contra hall; push Not at hall; exact hgne (funext hall)
  obtain ⟨z0, hz0⟩ := hgz
  let c : S → ℝ := fun z => if hz : z ∈ T then g ⟨z, hz⟩ else 0
  have hker0 : f g 0 = 0 := congrArg (fun v => v 0) hgker
  have hker1 : f g 1 = 0 := congrArg (fun v => v 1) hgker
  have hker2 : f g 2 = 0 := congrArg (fun v => v 2) hgker
  have hsum_eq : ∀ φ : S → ℝ, ∑ z : S, c z * φ z = ∑ z : T, g z * φ z.1 := by
    intro φ
    calc ∑ z : S, c z * φ z
        = ∑ z ∈ T, c z * φ z := by
            rw [← Finset.sum_subset (Finset.subset_univ T)]
            intro z _ hz; simp [c, hz]
      _ = ∑ z : T, c z.1 * φ z.1 := (Finset.sum_coe_sort T (fun z => c z * φ z)).symm
      _ = ∑ z : T, g z * φ z.1 := by
            refine Finset.sum_congr rfl (fun z _ => ?_)
            simp [c, z.2]
  refine ⟨c, fun z hz => dif_neg hz, ⟨z0.1, z0.2, by simpa [c, z0.2] using hz0⟩, ?_, ?_⟩
  · have := hsum_eq (fun _ => 1)
    simp only [mul_one] at this
    rw [this]; exact hker0
  · have hcoord_fin : ∀ (U : Finset S) (i : Fin 2),
        (∑ z ∈ U, c z • (z : E)) i = ∑ z ∈ U, c z * (z : E) i := by
      intro U i
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a U ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, ih]
    apply eq_of_coords_eq
    · rw [hcoord_fin Finset.univ 0, PiLp.zero_apply, hsum_eq (fun z => (z : E) 0)]
      exact hker1
    · rw [hcoord_fin Finset.univ 1, PiLp.zero_apply, hsum_eq (fun z => (z : E) 1)]
      exact hker2

private lemma weak_support_of_min_weights_pair {S : Finset E} {h : S → ℝ} {m : E} {w : S → ℝ}
    {u v : S} (huv : u ≠ v)
    (hnn : ∀ z, 0 ≤ w z) (hsum : ∑ z, w z = 1) (hbar : ∑ z, w z • (z : E) = m)
    (_hsupp : ∀ z, z ≠ u → z ≠ v → w z = 0)
    (hwu : 0 < w u) (hwv : 0 < w v)
    (hmin : ∀ w' : S → ℝ, (∀ z, 0 ≤ w' z) → (∑ z, w' z = 1) → (∑ z, w' z • (z : E) = m) →
      ∑ z, w z * h z ≤ ∑ z, w' z * h z) :
    ∃ (a : E) (b : ℝ),
      inner ℝ a (u : E) + b = h u ∧ inner ℝ a (v : E) + b = h v ∧
      ∀ z : S, inner ℝ a (z : E) + b ≤ h z := by
  classical
  have huvE : (u : E) ≠ (v : E) := fun heq => huv (Subtype.ext heq)
  have hnorm_pos : 0 < ‖(v : E) - u‖ ^ 2 := norm_sq_sub_pos huvE
  let a0 : E := ((h v - h u) / ‖(v : E) - u‖ ^ 2) • ((v : E) - u)
  let b0 : ℝ := h u - inner ℝ a0 (u : E)
  let L0 : E → ℝ := fun p => inner ℝ a0 p + b0
  have hL0u : L0 (u : E) = h u := by simp [L0, b0]
  have hL0v : L0 (v : E) = h v := by
    simp only [L0, b0, a0]
    have : inner ℝ (((h v - h u) / ‖(v : E) - u‖ ^ 2) • ((v : E) - u)) (v : E) +
        (h u - inner ℝ (((h v - h u) / ‖(v : E) - u‖ ^ 2) • ((v : E) - u)) (u : E)) =
        ((h v - h u) / ‖(v : E) - u‖ ^ 2) * inner ℝ ((v : E) - u) ((v : E) - u) + h u := by
      simp only [inner_smul_left, conj_trivial, inner_sub_right]; ring
    rw [this, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (ne_of_gt hnorm_pos)]
    ring
  let d : S → ℝ := fun z => det2 ((v : E) - u) ((z : E) - u)
  have hzero : ∀ z : S, d z = 0 → L0 (z : E) ≤ h z := by
    intro z hdz
    have hcol := collinear_of_det2_zero huvE hdz
    dsimp only at hcol
    set lam := inner ℝ ((z : E) - u) ((v : E) - u) / ‖(v : E) - u‖ ^ 2
    by_contra hlt
    push Not at hlt
    have hL0z : L0 (z : E) = (1 - lam) * h u + lam * h v := by
      have he := affine_eval_pair a0 b0 (x := (u : E)) (y := (v : E)) (t := lam)
      rw [← hcol] at he
      simpa [L0, hL0u, hL0v] using he
    let M : ℝ := |1 - lam| + |lam| + 1
    have hM : 0 < M := by positivity
    let ε : ℝ := min (w u) (w v) / (2 * M)
    have hε : 0 < ε := div_pos (lt_min hwu hwv) (by linarith)
    let c : S → ℝ := fun q =>
      (if q = z then 1 else 0) - (if q = u then 1 - lam else 0) - (if q = v then lam else 0)
    have hc_sum : ∑ q : S, c q = 0 := by
      simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    have hc_bar : ∑ q : S, c q • (q : E) = 0 := by
      simp only [c, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hcol]
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      ring
    have hc_h : ∑ q : S, c q * h q = h z - L0 (z : E) := by
      simp only [c, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hL0z]
      ring
    let w' : S → ℝ := fun q => w q + ε * c q
    have hnn' : ∀ q, 0 ≤ w' q := by
      intro q
      dsimp only [w', c]
      by_cases hqu : q = u
      · rw [hqu]
        have h1 : ε * |1 - lam| ≤ w u / 2 := by
          have : ε ≤ w u / (2 * M) := div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)
          have h2 : |1 - lam| ≤ M := by dsimp only [M]; linarith [abs_nonneg lam]
          have h3 : ε * |1 - lam| ≤ (w u / (2 * M)) * M :=
            mul_le_mul this h2 (abs_nonneg _) (div_nonneg (le_of_lt hwu) (by linarith))
          have h4 : (w u / (2 * M)) * M = w u / 2 := by field_simp [ne_of_gt hM]
          linarith
        have h3 : (if u = z then (1 : ℝ) else 0) ≥ 0 := by split_ifs <;> linarith
        rw [if_neg huv, if_pos rfl]
        have habs : ε * (1 - lam) ≤ ε * |1 - lam| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)
        have hterm : ε * ((if u = z then (1 : ℝ) else 0) - (1 - lam) - 0) =
            ε * (if u = z then (1 : ℝ) else 0) - ε * (1 - lam) := by ring
        rw [hterm]
        linarith [mul_nonneg (le_of_lt hε) h3]
      · by_cases hqv : q = v
        · rw [hqv]
          have h1 : ε * |lam| ≤ w v / 2 := by
            have : ε ≤ w v / (2 * M) := div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)
            have h2 : |lam| ≤ M := by dsimp only [M]; linarith [abs_nonneg (1 - lam)]
            have h3 : ε * |lam| ≤ (w v / (2 * M)) * M :=
              mul_le_mul this h2 (abs_nonneg _) (div_nonneg (le_of_lt hwv) (by linarith))
            have h4 : (w v / (2 * M)) * M = w v / 2 := by field_simp [ne_of_gt hM]
            linarith
          have h3 : (if v = z then (1 : ℝ) else 0) ≥ 0 := by split_ifs <;> linarith
          rw [if_neg huv.symm, if_pos rfl]
          have habs : ε * lam ≤ ε * |lam| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)
          have hterm : ε * ((if v = z then (1 : ℝ) else 0) - 0 - lam) =
              ε * (if v = z then (1 : ℝ) else 0) - ε * lam := by ring
          rw [hterm]
          linarith [mul_nonneg (le_of_lt hε) h3]
        · rw [if_neg hqu, if_neg hqv]
          have h3 : (if q = z then (1 : ℝ) else 0) ≥ 0 := by split_ifs <;> linarith
          have hterm : ε * ((if q = z then (1 : ℝ) else 0) - 0 - 0) =
              ε * (if q = z then (1 : ℝ) else 0) := by ring
          rw [hterm]
          linarith [hnn q, mul_nonneg (le_of_lt hε) h3]
    have h1 : ∑ q, w' q = 1 := by
      simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hc_sum, mul_zero, add_zero]
    have h2 : ∑ q, w' q • (q : E) = m := by
      have : ∑ q, (w q + ε * c q) • (q : E) =
          (∑ q, w q • (q : E)) + ε • (∑ q, c q • (q : E)) := by
        simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      rw [this, hbar, hc_bar, smul_zero, add_zero]
    have h3 : ∑ q, w' q * h q = (∑ q, w q * h q) + ε * (h z - L0 (z : E)) := by
      simp only [w', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hc_h]
    have hle := hmin w' hnn' h1 h2
    have hneg : ε * (h z - L0 (z : E)) < 0 := mul_neg_of_pos_of_neg hε (by linarith)
    linarith
  have hcross : ∀ z₁ z₂ : S, d z₁ < 0 → 0 < d z₂ →
      (h z₁ - L0 (z₁ : E)) / d z₁ ≤ (h z₂ - L0 (z₂ : E)) / d z₂ := by
    intro z₁ z₂ hd1 hd2
    by_contra hgt
    push Not at hgt
    have hdenom : 0 < d z₂ - d z₁ := by linarith
    let α := d z₂ / (d z₂ - d z₁)
    let β := (-d z₁) / (d z₂ - d z₁)
    have hα : 0 < α := div_pos hd2 hdenom
    have hβ : 0 < β := div_pos (by linarith) hdenom
    have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [ne_of_gt hdenom]; ring
    let p : E := α • (z₁ : E) + β • (z₂ : E)
    have hdp : det2 ((v : E) - u) (p - u) = 0 := by
      have hp_sub : p - u = α • ((z₁ : E) - u) + β • ((z₂ : E) - u) := by
        ext i; simp only [p, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have : α + β = 1 := hαβ
        linear_combination ((u : E) i) * this
      rw [hp_sub, det2_add_right, det2_smul_right, det2_smul_right]
      change α * d z₁ + β * d z₂ = 0
      dsimp only [α, β]; field_simp [ne_of_gt hdenom]; ring
    have hcol := collinear_of_det2_zero huvE hdp
    dsimp only at hcol
    set lam := inner ℝ (p - (u : E)) ((v : E) - u) / ‖(v : E) - u‖ ^ 2
    have hL0p : α * L0 (z₁ : E) + β * L0 (z₂ : E) = (1 - lam) * h u + lam * h v := by
      have h1 : L0 p = α * L0 (z₁ : E) + β * L0 (z₂ : E) := by
        have := affine_eval_pair a0 b0 (x := (z₁ : E)) (y := (z₂ : E)) (t := β)
        have h1b : 1 - β = α := by linarith
        rw [h1b] at this
        simpa [L0, p] using this
      have h2 : L0 p = (1 - lam) * h u + lam * h v := by
        have := affine_eval_pair a0 b0 (x := (u : E)) (y := (v : E)) (t := lam)
        rw [← hcol] at this
        simpa [L0, hL0u, hL0v] using this
      linarith
    have hstrict : α * h z₁ + β * h z₂ < (1 - lam) * h u + lam * h v := by
      rw [← hL0p]
      have hmul : (h z₂ - L0 (z₂ : E)) * (-d z₁) < (h z₁ - L0 (z₁ : E)) * (-d z₂) := by
        have h1 : (h z₂ - L0 (z₂ : E)) / d z₂ < (h z₁ - L0 (z₁ : E)) / d z₁ := hgt
        have h2 := mul_lt_mul_of_pos_right h1 (mul_pos hd2 (show 0 < -d z₁ by linarith))
        have hl : ((h z₂ - L0 (z₂ : E)) / d z₂) * (d z₂ * -d z₁) = (h z₂ - L0 (z₂ : E)) * (-d z₁) := by
          field_simp [ne_of_gt hd2]
        have hr : ((h z₁ - L0 (z₁ : E)) / d z₁) * (d z₂ * -d z₁) = (h z₁ - L0 (z₁ : E)) * (-d z₂) := by
          field_simp [ne_of_lt hd1]
        linarith
      have hdiv : α * (h z₁ - L0 (z₁ : E)) + β * (h z₂ - L0 (z₂ : E)) < 0 := by
        dsimp only [α, β]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        exact div_neg_of_neg_of_pos (by linarith) hdenom
      linarith
    let M : ℝ := |1 - lam| + |lam| + 1
    have hM : 0 < M := by positivity
    let ε : ℝ := min (w u) (w v) / (2 * M)
    have hε : 0 < ε := div_pos (lt_min hwu hwv) (by linarith)
    let c : S → ℝ := fun q =>
      (if q = z₁ then α else 0) + (if q = z₂ then β else 0) -
      (if q = u then 1 - lam else 0) - (if q = v then lam else 0)
    have hc_sum : ∑ q : S, c q = 0 := by
      simp only [c, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      linarith
    have hc_bar : ∑ q : S, c q • (q : E) = 0 := by
      simp only [c, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ext i
      have hi := congrArg (fun q : E => q i) hcol
      simp only [p, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
      linarith
    have hc_h : ∑ q : S, c q * h q = α * h z₁ + β * h z₂ - ((1 - lam) * h u + lam * h v) := by
      simp only [c, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      ring
    let w' : S → ℝ := fun q => w q + ε * c q
    have hnn' : ∀ q, 0 ≤ w' q := by
      intro q
      dsimp only [w', c]
      have hpos_add : 0 ≤ (if q = z₁ then α else 0) + (if q = z₂ then β else 0) := by
        have ha1 : 0 ≤ if q = z₁ then α else 0 := by split_ifs <;> linarith
        have hb1 : 0 ≤ if q = z₂ then β else 0 := by split_ifs <;> linarith
        linarith
      by_cases hqu : q = u
      · rw [hqu]
        have h1 : ε * |1 - lam| ≤ w u / 2 := by
          have : ε ≤ w u / (2 * M) := div_le_div_of_nonneg_right (min_le_left _ _) (by linarith)
          have h2 : |1 - lam| ≤ M := by dsimp only [M]; linarith [abs_nonneg lam]
          have h3 : ε * |1 - lam| ≤ (w u / (2 * M)) * M :=
            mul_le_mul this h2 (abs_nonneg _) (div_nonneg (le_of_lt hwu) (by linarith))
          have h4 : (w u / (2 * M)) * M = w u / 2 := by field_simp [ne_of_gt hM]
          linarith
        rw [if_pos rfl, if_neg huv]
        have hpos_u : 0 ≤ (if u = z₁ then α else 0) + (if u = z₂ then β else 0) := by
          rw [← hqu]; exact hpos_add
        have habs : ε * (1 - lam) ≤ ε * |1 - lam| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)
        have hterm : ε * (((if u = z₁ then α else 0) + (if u = z₂ then β else 0)) - (1 - lam) - 0) =
            ε * ((if u = z₁ then α else 0) + (if u = z₂ then β else 0)) - ε * (1 - lam) := by ring
        rw [hterm]
        linarith [mul_nonneg (le_of_lt hε) hpos_u]
      · by_cases hqv : q = v
        · rw [hqv]
          have h1 : ε * |lam| ≤ w v / 2 := by
            have : ε ≤ w v / (2 * M) := div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)
            have h2 : |lam| ≤ M := by dsimp only [M]; linarith [abs_nonneg (1 - lam)]
            have h3 : ε * |lam| ≤ (w v / (2 * M)) * M :=
              mul_le_mul this h2 (abs_nonneg _) (div_nonneg (le_of_lt hwv) (by linarith))
            have h4 : (w v / (2 * M)) * M = w v / 2 := by field_simp [ne_of_gt hM]
            linarith
          rw [if_neg huv.symm, if_pos rfl]
          have hpos_v : 0 ≤ (if v = z₁ then α else 0) + (if v = z₂ then β else 0) := by
            rw [← hqv]; exact hpos_add
          have habs : ε * lam ≤ ε * |lam| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)
          have hterm : ε * (((if v = z₁ then α else 0) + (if v = z₂ then β else 0)) - 0 - lam) =
              ε * ((if v = z₁ then α else 0) + (if v = z₂ then β else 0)) - ε * lam := by ring
          rw [hterm]
          linarith [mul_nonneg (le_of_lt hε) hpos_v]
        · rw [if_neg hqu, if_neg hqv]
          have hterm : ε * (((if q = z₁ then α else 0) + (if q = z₂ then β else 0)) - 0 - 0) =
              ε * ((if q = z₁ then α else 0) + (if q = z₂ then β else 0)) := by ring
          rw [hterm]
          linarith [hnn q, mul_nonneg (le_of_lt hε) hpos_add]
    have h1 : ∑ q, w' q = 1 := by
      simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hc_sum, mul_zero, add_zero]
    have h2 : ∑ q, w' q • (q : E) = m := by
      have : ∑ q, (w q + ε * c q) • (q : E) =
          (∑ q, w q • (q : E)) + ε • (∑ q, c q • (q : E)) := by
        simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
      rw [this, hbar, hc_bar, smul_zero, add_zero]
    have h3 : ∑ q, w' q * h q =
        (∑ q, w q * h q) + ε * (α * h z₁ + β * h z₂ - ((1 - lam) * h u + lam * h v)) := by
      simp only [w', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hc_h]
    have hle := hmin w' hnn' h1 h2
    have hneg : ε * (α * h z₁ + β * h z₂ - ((1 - lam) * h u + lam * h v)) < 0 :=
      mul_neg_of_pos_of_neg hε (by linarith)
    linarith
  let N := Finset.univ.filter (fun z : S => d z < 0)
  let P := Finset.univ.filter (fun z : S => 0 < d z)
  have hs_exists : ∃ s : ℝ, (∀ z ∈ N, (h z - L0 (z : E)) / d z ≤ s) ∧
      (∀ z ∈ P, s ≤ (h z - L0 (z : E)) / d z) := by
    by_cases hN : N.Nonempty
    · obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
        N.exists_max_image (fun z => (h z - L0 (z : E)) / d z) hN
      refine ⟨(h z_max - L0 (z_max : E)) / d z_max, fun z hz => hz_max z hz, fun z hz => ?_⟩
      exact hcross z_max z (Finset.mem_filter.mp hz_max_mem).2 (Finset.mem_filter.mp hz).2
    · by_cases hP : P.Nonempty
      · obtain ⟨z_min, _, hz_min⟩ :=
          P.exists_min_image (fun z => (h z - L0 (z : E)) / d z) hP
        refine ⟨(h z_min - L0 (z_min : E)) / d z_min,
          fun z hz => (hN ⟨z, hz⟩).elim, fun z hz => hz_min z hz⟩
      · exact ⟨0, fun z hz => (hN ⟨z, hz⟩).elim, fun z hz => (hP ⟨z, hz⟩).elim⟩
  obtain ⟨s, hsN, hsP⟩ := hs_exists
  let a : E := a0 + s • rot90 ((v : E) - u)
  let b : ℝ := b0 - s * inner ℝ (rot90 ((v : E) - u)) (u : E)
  have heval : ∀ p : E, inner ℝ a p + b = L0 p + s * det2 ((v : E) - u) (p - u) := by
    intro p
    rw [← inner_rot90_eq_det2]
    simp only [a, b, L0, inner_add_left, inner_smul_left, inner_sub_right, conj_trivial]
    ring
  refine ⟨a, b, ?_, ?_, ?_⟩
  · rw [heval, sub_self, det2, PiLp.zero_apply]; simp [hL0u]
  · rw [heval, det2_self, mul_zero, add_zero, hL0v]
  · intro z
    rw [heval]
    rcases lt_trichotomy (d z) 0 with hdneg | hd0 | hdpos
    · have hle := hsN z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdneg⟩)
      have hmul : s * d z ≤ h z - L0 (z : E) := by
        have := mul_le_mul_of_nonpos_right hle (le_of_lt hdneg)
        rwa [div_mul_cancel₀ _ (ne_of_lt hdneg)] at this
      linarith
    · rw [show det2 ((v : E) - u) ((z : E) - u) = 0 from hd0, mul_zero, add_zero]
      exact hzero z hd0
    · have hle := hsP z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdpos⟩)
      have hmul : s * d z ≤ h z - L0 (z : E) := (le_div_iff₀ hdpos).mp hle
      linarith

private lemma weak_support_of_min_weights_triple {S : Finset E} {h : S → ℝ} {m : E} {w : S → ℝ}
    {u v r : S} (hD : det2 ((v : E) - u) ((r : E) - u) ≠ 0)
    (hnn : ∀ z, 0 ≤ w z) (hsum : ∑ z, w z = 1) (hbar : ∑ z, w z • (z : E) = m)
    (hwu : 0 < w u) (hwv : 0 < w v) (hwr : 0 < w r)
    (hmin : ∀ w' : S → ℝ, (∀ z, 0 ≤ w' z) → (∑ z, w' z = 1) → (∑ z, w' z • (z : E) = m) →
      ∑ z, w z * h z ≤ ∑ z, w' z * h z) :
    ∃ (a : E) (b : ℝ),
      inner ℝ a (u : E) + b = h u ∧ inner ℝ a (v : E) + b = h v ∧ inner ℝ a (r : E) + b = h r ∧
      ∀ z : S, inner ℝ a (z : E) + b ≤ h z := by
  classical
  have huv : u ≠ v := by intro heq; apply hD; rw [heq, sub_self]; simp [det2]
  have hur : u ≠ r := by intro heq; apply hD; rw [heq, sub_self]; simp [det2]
  have hvr : v ≠ r := by intro heq; apply hD; rw [heq]; exact det2_self _
  obtain ⟨a, b, hua, hva, hra⟩ := exists_unique_affine_triple hD (h u) (h v) (h r)
  refine ⟨a, b, hua, hva, hra, fun z => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨hbc_sum, hbc_comb⟩ :=
    bary_coords (u := (u : E)) (v := (v : E)) (w := (r : E)) (p := (z : E)) hD
  set D := det2 ((v : E) - u) ((r : E) - u)
  set cb := det2 ((z : E) - u) ((r : E) - u) / D
  set cc := det2 ((v : E) - u) ((z : E) - u) / D
  set ca := 1 - cb - cc
  have heval : inner ℝ a (z : E) + b = ca * h u + cb * h v + cc * h r := by
    have := affine_eval_combo a b (u := (u : E)) (v := (v : E)) (w := (r : E)) hbc_sum
    rw [hbc_comb, hua, hva, hra] at this
    exact this
  let M : ℝ := |ca| + |cb| + |cc| + 1
  have hM : 0 < M := by positivity
  let ε : ℝ := min (min (w u) (w v)) (w r) / (2 * M)
  have hε : 0 < ε := div_pos (lt_min (lt_min hwu hwv) hwr) (by linarith)
  let c : S → ℝ := fun q =>
    (if q = z then 1 else 0) - (if q = u then ca else 0) -
    (if q = v then cb else 0) - (if q = r then cc else 0)
  have hc_sum : ∑ q : S, c q = 0 := by
    simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linarith
  have hc_bar : ∑ q : S, c q • (q : E) = 0 := by
    simp only [c, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← hbc_comb]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    ring
  have hc_h : ∑ q : S, c q * h q = h z - (inner ℝ a (z : E) + b) := by
    simp only [c, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, heval]
    ring
  let w' : S → ℝ := fun q => w q + ε * c q
  have hnn' : ∀ q, 0 ≤ w' q := by
    intro q
    dsimp only [w', c]
    have hq1 : 0 ≤ (if q = z then (1 : ℝ) else 0) := by split_ifs <;> linarith
    by_cases hqu : q = u
    · rw [hqu]
      have h1 : ε * |ca| ≤ w u / 2 := by
        have hle1 : ε ≤ w u / (2 * M) :=
          div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
        have hle2 : |ca| ≤ M := by dsimp only [M]; linarith [abs_nonneg cb, abs_nonneg cc]
        have h3 := mul_le_mul hle1 hle2 (abs_nonneg _) (div_nonneg (le_of_lt hwu) (by linarith))
        have h4 : (w u / (2 * M)) * M = w u / 2 := by field_simp [ne_of_gt hM]
        linarith
      rw [if_pos rfl, if_neg huv, if_neg hur]
      have hu1 : 0 ≤ (if u = z then (1 : ℝ) else 0) := by rw [← hqu]; exact hq1
      have habs : ε * ca ≤ ε * |ca| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)
      have hterm : ε * ((if u = z then (1 : ℝ) else 0) - ca - 0 - 0) =
          ε * (if u = z then (1 : ℝ) else 0) - ε * ca := by ring
      rw [hterm]
      linarith [mul_nonneg (le_of_lt hε) hu1]
    · by_cases hqv : q = v
      · rw [hqv]
        have h1 : ε * |cb| ≤ w v / 2 := by
          have hle1 : ε ≤ w v / (2 * M) :=
            div_le_div_of_nonneg_right (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
          have hle2 : |cb| ≤ M := by dsimp only [M]; linarith [abs_nonneg ca, abs_nonneg cc]
          have h3 := mul_le_mul hle1 hle2 (abs_nonneg _) (div_nonneg (le_of_lt hwv) (by linarith))
          have h4 : (w v / (2 * M)) * M = w v / 2 := by field_simp [ne_of_gt hM]
          linarith
        rw [if_neg huv.symm, if_pos rfl, if_neg hvr]
        have hv1 : 0 ≤ (if v = z then (1 : ℝ) else 0) := by rw [← hqv]; exact hq1
        have habs : ε * cb ≤ ε * |cb| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)
        have hterm : ε * ((if v = z then (1 : ℝ) else 0) - 0 - cb - 0) =
            ε * (if v = z then (1 : ℝ) else 0) - ε * cb := by ring
        rw [hterm]
        linarith [mul_nonneg (le_of_lt hε) hv1]
      · by_cases hqr : q = r
        · rw [hqr]
          have h1 : ε * |cc| ≤ w r / 2 := by
            have hle1 : ε ≤ w r / (2 * M) :=
              div_le_div_of_nonneg_right (min_le_right _ _) (by linarith)
            have hle2 : |cc| ≤ M := by dsimp only [M]; linarith [abs_nonneg ca, abs_nonneg cb]
            have h3 := mul_le_mul hle1 hle2 (abs_nonneg _) (div_nonneg (le_of_lt hwr) (by linarith))
            have h4 : (w r / (2 * M)) * M = w r / 2 := by field_simp [ne_of_gt hM]
            linarith
          rw [if_neg hur.symm, if_neg hvr.symm, if_pos rfl]
          have hr1 : 0 ≤ (if r = z then (1 : ℝ) else 0) := by rw [← hqr]; exact hq1
          have habs : ε * cc ≤ ε * |cc| := mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε)
          have hterm : ε * ((if r = z then (1 : ℝ) else 0) - 0 - 0 - cc) =
              ε * (if r = z then (1 : ℝ) else 0) - ε * cc := by ring
          rw [hterm]
          linarith [mul_nonneg (le_of_lt hε) hr1]
        · rw [if_neg hqu, if_neg hqv, if_neg hqr]
          have hterm : ε * ((if q = z then (1 : ℝ) else 0) - 0 - 0 - 0) =
              ε * (if q = z then (1 : ℝ) else 0) := by ring
          rw [hterm]
          linarith [hnn q, mul_nonneg (le_of_lt hε) hq1]
  have h1 : ∑ q, w' q = 1 := by
    simp only [w', Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hc_sum, mul_zero, add_zero]
  have h2 : ∑ q, w' q • (q : E) = m := by
    have : ∑ q, (w q + ε * c q) • (q : E) =
        (∑ q, w q • (q : E)) + ε • (∑ q, c q • (q : E)) := by
      simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    rw [this, hbar, hc_bar, smul_zero, add_zero]
  have h3 : ∑ q, w' q * h q = (∑ q, w q * h q) + ε * (h z - (inner ℝ a (z : E) + b)) := by
    simp only [w', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hc_h]
  have hle := hmin w' hnn' h1 h2
  have hneg : ε * (h z - (inner ℝ a (z : E) + b)) < 0 := mul_neg_of_pos_of_neg hε (by linarith)
  linarith

private lemma empty_circle_of_adj {S : Finset E} {h : S → ℝ} (hg : GoodHeight S h)
    {x y : S} (hadj : (LowerHullGraph S h).Adj x y)
    (hC : ∀ z : S, ¬ Sbtw ℝ (x : E) (z : E) (y : E)) :
    ∃ c : Sphere E, (x : E) ∈ c ∧ (y : E) ∈ c ∧ ∀ z : S, c.radius ≤ dist (z : E) c.center := by
  classical
  rcases hadj with ⟨hxy, a, b, hax, hay, halt⟩
  have hle_h : ∀ z : S, inner ℝ a (z : E) + b ≤ h z := by
    intro z
    by_cases hzx : z = x
    · rw [hzx, hax]
    · by_cases hzy : z = y
      · rw [hzy, hay]
      · exact le_of_lt (halt z hzx hzy)
  have hxyE : (x : E) ≠ (y : E) := fun heq => hxy (Subtype.ext heq)
  let L0 : E → ℝ := fun p => inner ℝ ((x : E) + y) p - inner ℝ (x : E) (y : E)
  have hL0_diff : ∀ p : E, ‖p‖ ^ 2 - L0 p = inner ℝ (p - x) (p - y) := by
    intro p
    simp only [L0, norm_sq_eq_coords, inner_eq_coords, PiLp.add_apply, PiLp.sub_apply]
    ring
  have hL0x : L0 (x : E) = ‖(x : E)‖ ^ 2 := by
    have := hL0_diff (x : E); rw [sub_self, inner_zero_left] at this; linarith
  have hL0y : L0 (y : E) = ‖(y : E)‖ ^ 2 := by
    have := hL0_diff (y : E); rw [sub_self, inner_zero_right] at this; linarith
  let d : S → ℝ := fun z => det2 ((y : E) - x) ((z : E) - x)
  have hzero : ∀ z : S, d z = 0 → L0 (z : E) ≤ ‖(z : E)‖ ^ 2 := by
    intro z hdz
    have hcol := collinear_of_det2_zero hxyE hdz
    set t := inner ℝ ((z : E) - x) ((y : E) - x) / ‖(y : E) - x‖ ^ 2
    have hnot : ¬ (0 < t ∧ t < 1) := fun ⟨ht0, ht1⟩ =>
      hC z (sbtw_iff_exists_combo.mpr ⟨hxyE, t, ht0, ht1, hcol⟩)
    have hge : 0 ≤ t * (t - 1) := by
      by_cases ht0 : t ≤ 0
      · nlinarith
      · have ht1 : 1 ≤ t := by
          by_contra hlt; exact hnot ⟨lt_of_not_ge ht0, lt_of_not_ge hlt⟩
        nlinarith
    have hprod : inner ℝ ((z : E) - x) ((z : E) - y) = t * (t - 1) * ‖(y : E) - x‖ ^ 2 := by
      rw [hcol]
      simp only [inner_eq_coords, norm_sq_eq_coords, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]
      ring
    have hdiff := hL0_diff (z : E)
    have hns : 0 ≤ ‖(y : E) - x‖ ^ 2 := sq_nonneg _
    nlinarith
  have hcross : ∀ z₁ z₂ : S, d z₁ < 0 → 0 < d z₂ →
      (‖(z₁ : E)‖ ^ 2 - L0 (z₁ : E)) / d z₁ ≤ (‖(z₂ : E)‖ ^ 2 - L0 (z₂ : E)) / d z₂ := by
    intro z₁ z₂ hd1 hd2
    by_contra hgt
    push Not at hgt
    have hdenom : 0 < d z₂ - d z₁ := by linarith
    let α := d z₂ / (d z₂ - d z₁)
    let β := (-d z₁) / (d z₂ - d z₁)
    have hα : 0 < α := div_pos hd2 hdenom
    have hβ : 0 < β := div_pos (by linarith) hdenom
    have hαβ : α + β = 1 := by dsimp only [α, β]; field_simp [ne_of_gt hdenom]; ring
    let p : E := α • (z₁ : E) + β • (z₂ : E)
    have hdp : det2 ((y : E) - x) (p - x) = 0 := by
      have hp_sub : p - x = α • ((z₁ : E) - x) + β • ((z₂ : E) - x) := by
        ext i; simp only [p, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have : α + β = 1 := hαβ
        linear_combination (x.1 i) * this
      rw [hp_sub, det2_add_right, det2_smul_right, det2_smul_right]
      change α * d z₁ + β * d z₂ = 0
      dsimp only [α, β]; field_simp [ne_of_gt hdenom]; ring
    have hcol := collinear_of_det2_zero hxyE hdp
    set lam := inner ℝ (p - (x : E)) ((y : E) - x) / ‖(y : E) - x‖ ^ 2
    have hL0p : α * L0 (z₁ : E) + β * L0 (z₂ : E) = (1 - lam) * ‖(x : E)‖ ^ 2 + lam * ‖(y : E)‖ ^ 2 := by
      have h1 : L0 p = α * L0 (z₁ : E) + β * L0 (z₂ : E) := by
        have := affine_eval_pair ((x : E) + y) (-inner ℝ (x : E) (y : E))
          (x := (z₁ : E)) (y := (z₂ : E)) (t := β)
        have h1b : 1 - β = α := by linarith
        rw [h1b] at this
        simpa [L0, p, sub_eq_add_neg] using this
      have h2 : L0 p = (1 - lam) * ‖(x : E)‖ ^ 2 + lam * ‖(y : E)‖ ^ 2 := by
        have := affine_eval_pair ((x : E) + y) (-inner ℝ (x : E) (y : E))
          (x := (x : E)) (y := (y : E)) (t := lam)
        rw [← hcol] at this
        have hx' : inner ℝ ((x : E) + y) (x : E) + -inner ℝ (x : E) (y : E) = ‖(x : E)‖ ^ 2 := by
          simpa [L0, sub_eq_add_neg] using hL0x
        have hy' : inner ℝ ((x : E) + y) (y : E) + -inner ℝ (x : E) (y : E) = ‖(y : E)‖ ^ 2 := by
          simpa [L0, sub_eq_add_neg] using hL0y
        rw [hx', hy'] at this
        simpa [L0, sub_eq_add_neg] using this
      linarith
    have hstrict0 : α * ‖(z₁ : E)‖ ^ 2 + β * ‖(z₂ : E)‖ ^ 2 <
        (1 - lam) * ‖(x : E)‖ ^ 2 + lam * ‖(y : E)‖ ^ 2 := by
      rw [← hL0p]
      have hmul : (‖(z₂ : E)‖ ^ 2 - L0 (z₂ : E)) * (-d z₁) <
          (‖(z₁ : E)‖ ^ 2 - L0 (z₁ : E)) * (-d z₂) := by
        have h1 := mul_lt_mul_of_pos_right hgt (mul_pos hd2 (show 0 < -d z₁ by linarith))
        have hl : ((‖(z₂ : E)‖ ^ 2 - L0 (z₂ : E)) / d z₂) * (d z₂ * -d z₁) =
            (‖(z₂ : E)‖ ^ 2 - L0 (z₂ : E)) * (-d z₁) := by field_simp [ne_of_gt hd2]
        have hr : ((‖(z₁ : E)‖ ^ 2 - L0 (z₁ : E)) / d z₁) * (d z₂ * -d z₁) =
            (‖(z₁ : E)‖ ^ 2 - L0 (z₁ : E)) * (-d z₂) := by field_simp [ne_of_lt hd1]
        linarith
      have hdiv : α * (‖(z₁ : E)‖ ^ 2 - L0 (z₁ : E)) + β * (‖(z₂ : E)‖ ^ 2 - L0 (z₂ : E)) < 0 := by
        dsimp only [α, β]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        exact div_neg_of_neg_of_pos (by linarith) hdenom
      linarith
    have hstrict_h := hg.empty_circle_transfer x y z₁ z₂ hxy hd1 hd2 hstrict0
    have hLp1 : inner ℝ a p + b = α * (inner ℝ a (z₁ : E) + b) + β * (inner ℝ a (z₂ : E) + b) := by
      have := affine_eval_pair a b (x := (z₁ : E)) (y := (z₂ : E)) (t := β)
      have h1b : 1 - β = α := by linarith
      rw [h1b] at this
      exact this
    have hLp2 : inner ℝ a p + b = (1 - lam) * h x + lam * h y := by
      have := affine_eval_pair a b (x := (x : E)) (y := (y : E)) (t := lam)
      rw [← hcol, hax, hay] at this
      exact this
    have hle1 := hle_h z₁
    have hle2 := hle_h z₂
    nlinarith
  let N := Finset.univ.filter (fun z : S => d z < 0)
  let P := Finset.univ.filter (fun z : S => 0 < d z)
  have hs_exists : ∃ s : ℝ, (∀ z ∈ N, (‖(z : E)‖ ^ 2 - L0 (z : E)) / d z ≤ s) ∧
      (∀ z ∈ P, s ≤ (‖(z : E)‖ ^ 2 - L0 (z : E)) / d z) := by
    by_cases hN : N.Nonempty
    · obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
        N.exists_max_image (fun z => (‖(z : E)‖ ^ 2 - L0 (z : E)) / d z) hN
      refine ⟨(‖(z_max : E)‖ ^ 2 - L0 (z_max : E)) / d z_max, fun z hz => hz_max z hz, fun z hz => ?_⟩
      exact hcross z_max z (Finset.mem_filter.mp hz_max_mem).2 (Finset.mem_filter.mp hz).2
    · by_cases hP : P.Nonempty
      · obtain ⟨z_min, _, hz_min⟩ :=
          P.exists_min_image (fun z => (‖(z : E)‖ ^ 2 - L0 (z : E)) / d z) hP
        refine ⟨(‖(z_min : E)‖ ^ 2 - L0 (z_min : E)) / d z_min,
          fun z hz => (hN ⟨z, hz⟩).elim, fun z hz => hz_min z hz⟩
      · exact ⟨0, fun z hz => (hN ⟨z, hz⟩).elim, fun z hz => (hP ⟨z, hz⟩).elim⟩
  obtain ⟨s, hsN, hsP⟩ := hs_exists
  have hsupport0 : ∀ z : S, L0 (z : E) + s * d z ≤ ‖(z : E)‖ ^ 2 := by
    intro z
    rcases lt_trichotomy (d z) 0 with hdneg | hd0 | hdpos
    · have hle := hsN z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdneg⟩)
      have hmul : s * d z ≤ ‖(z : E)‖ ^ 2 - L0 (z : E) := by
        have := mul_le_mul_of_nonpos_right hle (le_of_lt hdneg)
        rwa [div_mul_cancel₀ _ (ne_of_lt hdneg)] at this
      linarith
    · rw [hd0, mul_zero, add_zero]
      exact hzero z hd0
    · have hle := hsP z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdpos⟩)
      have hmul : s * d z ≤ ‖(z : E)‖ ^ 2 - L0 (z : E) := (le_div_iff₀ hdpos).mp hle
      linarith
  let center : E := (1 / 2 : ℝ) • ((x : E) + y + s • rot90 ((y : E) - x))
  let c : Sphere E := ⟨center, dist (x : E) center⟩
  have hdist_sq : ∀ p : E,
      dist p center ^ 2 - dist (x : E) center ^ 2 =
        ‖p‖ ^ 2 - (L0 p + s * det2 ((y : E) - x) (p - x)) := by
    intro p
    rw [dist_eq_norm, dist_eq_norm, ← inner_rot90_eq_det2]
    simp only [L0, center, norm_sq_eq_coords, inner_eq_coords, rot90,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    ring
  refine ⟨c, rfl, ?_, ?_⟩
  · change dist (y : E) center = dist (x : E) center
    have hsq : dist (y : E) center ^ 2 = dist (x : E) center ^ 2 := by
      have := hdist_sq (y : E)
      rw [det2_self, mul_zero, add_zero, hL0y, sub_self] at this
      linarith
    nlinarith [dist_nonneg (x := (y : E)) (y := center), dist_nonneg (x := (x : E)) (y := center)]
  · intro z
    change dist (x : E) center ≤ dist (z : E) center
    have hsq : dist (x : E) center ^ 2 ≤ dist (z : E) center ^ 2 := by
      have := hdist_sq (z : E)
      have hz := hsupport0 z
      linarith
    nlinarith [dist_nonneg (x := (z : E)) (y := center), dist_nonneg (x := (x : E)) (y := center)]

private lemma main_proof (S : Finset E) (hS : 2 ≤ S.card) :
    ∃ G : SimpleGraph S,
      let C := fun x y : S => x ≠ y ∧ ∀ z : S, ¬ Sbtw ℝ (x : E) (z : E) (y : E)
      let K := fun x y : S => ∀ ⦃u v : S⦄, G.Adj u v → ∀ ⦃z : E⦄,
        Sbtw ℝ (x : E) z (y : E) → Sbtw ℝ (u : E) z (v : E) → s(x, y) = s(u, v)
      (∀ ⦃x y⦄, G.Adj x y → C x y) ∧
      (∀ ⦃x y⦄, G.Adj x y → K x y) ∧
      (∀ ⦃x y⦄, C x y → K x y → G.Adj x y) ∧
      (∀ ⦃x y⦄, G.Adj x y → ∃ c : Sphere E, (x : E) ∈ c ∧ (y : E) ∈ c ∧
        ∀ z : S, c.radius ≤ dist (z : E) c.center) := by
  classical
  obtain ⟨h, hg⟩ := exists_good_height S
  let G := LowerHullGraph S h
  have h1 : ∀ ⦃x y : S⦄, G.Adj x y → x ≠ y ∧ ∀ z : S, ¬ Sbtw ℝ (x : E) (z : E) (y : E) := by
    rintro x y ⟨hxy, a, b, hax, hay, halt⟩
    refine ⟨hxy, fun z hz => ?_⟩
    rcases sbtw_iff_exists_combo.mp hz with ⟨_, t, ht0, ht1, hcomb⟩
    have hzx : z ≠ x := fun heq => hz.2.1 (congrArg Subtype.val heq)
    have hzy : z ≠ y := fun heq => hz.2.2 (congrArg Subtype.val heq)
    have hlt1 := hg.strict_collinear x z y t hxy ht0 ht1 hcomb
    have hlt2 := halt z hzx hzy
    have he := affine_eval_pair a b (x := (x : E)) (y := (y : E)) (t := t)
    rw [← hcomb, hax, hay] at he
    linarith
  have h2 : ∀ ⦃x y : S⦄, G.Adj x y → ∀ ⦃u v : S⦄, G.Adj u v → ∀ ⦃z : E⦄,
      Sbtw ℝ (x : E) z (y : E) → Sbtw ℝ (u : E) z (v : E) → s(x, y) = s(u, v) := by
    rintro x y ⟨_, a₁, b₁, hx₁, hy₁, hlt₁⟩ u v ⟨_, a₂, b₂, hu₂, hv₂, hlt₂⟩ z hxy_z huv_z
    by_contra hne
    rcases sbtw_iff_exists_combo.mp hxy_z with ⟨_, α, hα0, hα1, hz_xy⟩
    rcases sbtw_iff_exists_combo.mp huv_z with ⟨_, β, hβ0, hβ1, hz_uv⟩
    have hle1 : ∀ q : S, inner ℝ a₁ (q : E) + b₁ ≤ h q := fun q =>
      if hqx : q = x then by rw [hqx, hx₁]
      else if hqy : q = y then by rw [hqy, hy₁]
      else le_of_lt (hlt₁ q hqx hqy)
    have hle2 : ∀ q : S, inner ℝ a₂ (q : E) + b₂ ≤ h q := fun q =>
      if hqu : q = u then by rw [hqu, hu₂]
      else if hqv : q = v then by rw [hqv, hv₂]
      else le_of_lt (hlt₂ q hqu hqv)
    have hnot_both_uv : (u ≠ x ∧ u ≠ y) ∨ (v ≠ x ∧ v ≠ y) := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨h1u, h1v⟩
      by_cases hux : u = x
      · by_cases hvx : v = x
        · have : u = v := hux.trans hvx.symm
          exact (sbtw_iff_exists_combo.mp huv_z).1 (congrArg Subtype.val this)
        · exact hne (by rw [hux, h1v hvx])
      · have huy := h1u hux
        by_cases hvx : v = x
        · exact hne (by rw [huy, hvx, Sym2.eq_swap])
        · have hvy := h1v hvx
          have : u = v := huy.trans hvy.symm
          exact (sbtw_iff_exists_combo.mp huv_z).1 (congrArg Subtype.val this)
    have hnot_both_xy : (x ≠ u ∧ x ≠ v) ∨ (y ≠ u ∧ y ≠ v) := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨h1x, h1y⟩
      by_cases hxu : x = u
      · by_cases hyu : y = u
        · have : x = y := hxu.trans hyu.symm
          exact (sbtw_iff_exists_combo.mp hxy_z).1 (congrArg Subtype.val this)
        · exact hne (by rw [hxu, h1y hyu])
      · have hxv := h1x hxu
        by_cases hyu : y = u
        · exact hne (by rw [hxv, hyu, Sym2.eq_swap])
        · have hyv := h1y hyu
          have : x = y := hxv.trans hyv.symm
          exact (sbtw_iff_exists_combo.mp hxy_z).1 (congrArg Subtype.val this)
    have hL1_lt_L2 : inner ℝ a₁ z + b₁ < inner ℝ a₂ z + b₂ := by
      have he1 := affine_eval_pair a₁ b₁ (x := (u : E)) (y := (v : E)) (t := β)
      have he2 := affine_eval_pair a₂ b₂ (x := (u : E)) (y := (v : E)) (t := β)
      rw [← hz_uv] at he1 he2
      rw [hu₂, hv₂] at he2
      rcases hnot_both_uv with ⟨hux, huy⟩ | ⟨hvx, hvy⟩
      · have := hlt₁ u hux huy
        have := hle1 v
        nlinarith
      · have := hle1 u
        have := hlt₁ v hvx hvy
        nlinarith
    have hL2_lt_L1 : inner ℝ a₂ z + b₂ < inner ℝ a₁ z + b₁ := by
      have he1 := affine_eval_pair a₁ b₁ (x := (x : E)) (y := (y : E)) (t := α)
      have he2 := affine_eval_pair a₂ b₂ (x := (x : E)) (y := (y : E)) (t := α)
      rw [← hz_xy] at he1 he2
      rw [hx₁, hy₁] at he1
      rcases hnot_both_xy with ⟨hxu, hxv⟩ | ⟨hyu, hyv⟩
      · have := hlt₂ x hxu hxv
        have := hle2 y
        nlinarith
      · have := hle2 x
        have := hlt₂ y hyu hyv
        nlinarith
    linarith
  have h3 : ∀ ⦃x y : S⦄, (x ≠ y ∧ ∀ z : S, ¬ Sbtw ℝ (x : E) (z : E) (y : E)) →
      (∀ ⦃u v : S⦄, G.Adj u v → ∀ ⦃z : E⦄,
        Sbtw ℝ (x : E) z (y : E) → Sbtw ℝ (u : E) z (v : E) → s(x, y) = s(u, v)) →
      G.Adj x y := by
    intro x y ⟨hxy, hCx⟩ hKx
    have hxyE : (x : E) ≠ (y : E) := fun heq => hxy (Subtype.ext heq)
    let m : E := (1 / 2 : ℝ) • ((x : E) + (y : E))
    have hm_sbtw : Sbtw ℝ (x : E) m (y : E) := by
      refine sbtw_iff_exists_combo.mpr ⟨hxyE, 1 / 2, by norm_num, by norm_num, ?_⟩
      ext i; simp only [m, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    obtain ⟨w, hnn, hsum, hbar, hmin, hcard⟩ := exists_min_support_weights h hxy
    let T := Finset.univ.filter (fun z : S => w z ≠ 0)
    have hT_le : T.card ≤ 3 := by
      by_contra hgt
      have hge4 : 4 ≤ T.card := by omega
      obtain ⟨c, hcsupp, ⟨z0, hz0T, hcz0⟩, hcsum, hcbar⟩ := exists_nontrivial_relation_four hge4
      have hsupp' : ∀ z, w z = 0 → c z = 0 := fun z hw0 =>
        hcsupp z (fun hmem => (Finset.mem_filter.mp hmem).2 hw0)
      exact hcz0 (min_support_affinely_independent hnn hsum hbar hmin hcard hsupp' hcsum hcbar z0)
    have hT_ne : T.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∑ z : S, w z = 0 := Finset.sum_eq_zero (fun z _ => by
        by_contra hne
        have : z ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this)
      linarith
    have hT_pos : 1 ≤ T.card := Finset.one_le_card.mpr hT_ne
    have hT_cases : T.card = 1 ∨ T.card = 2 ∨ T.card = 3 := by omega
    rcases hT_cases with hT1 | hT2 | hT3
    · obtain ⟨z, hTz⟩ := Finset.card_eq_one.mp hT1
      have hw_other : ∀ q : S, q ≠ z → w q = 0 := by
        intro q hqz; by_contra hne
        have hmem : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hTz, Finset.mem_singleton] at hmem; exact hqz hmem
      have hwz : w z = 1 := by
        rw [← hsum, ← Finset.sum_subset (Finset.subset_univ ({z} : Finset S))]
        · simp
        · intro q _ hq; exact hw_other q (Finset.notMem_singleton.mp hq)
      have hzm : (z : E) = m := by
        have hbar' : ∑ q, w q • (q : E) = m := hbar
        rw [← hbar', ← Finset.sum_subset (Finset.subset_univ ({z} : Finset S))]
        · simp [hwz]
        · intro q _ hq; simp [hw_other q (Finset.notMem_singleton.mp hq)]
      rw [← hzm] at hm_sbtw
      exact (hCx z hm_sbtw).elim
    · obtain ⟨u, v, huv, hTuv⟩ := Finset.card_eq_two.mp hT2
      have hw_other : ∀ q : S, q ≠ u → q ≠ v → w q = 0 := by
        intro q hqu hqv; by_contra hne
        have hmem : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hTuv, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl <;> contradiction
      have hwu : 0 < w u := by
        have hmem : u ∈ T := by rw [hTuv]; exact Finset.mem_insert_self u {v}
        exact lt_of_le_of_ne (hnn u) (Ne.symm (Finset.mem_filter.mp hmem).2)
      have hwv : 0 < w v := by
        have hmem : v ∈ T := by rw [hTuv]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        exact lt_of_le_of_ne (hnn v) (Ne.symm (Finset.mem_filter.mp hmem).2)
      have hsum_uv : w u + w v = 1 := by
        rw [← hsum, ← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset S))]
        · rw [Finset.sum_pair huv]
        · intro q _ hq
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          exact hw_other q hq.1 hq.2
      have hbar_uv : w u • (u : E) + w v • (v : E) = m := by
        have hbar' : ∑ q, w q • (q : E) = m := hbar
        rw [← hbar', ← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset S))]
        · rw [Finset.sum_pair huv]
        · intro q _ hq
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          simp [hw_other q hq.1 hq.2]
      obtain ⟨a, b, hua, hva, hle⟩ :=
        weak_support_of_min_weights_pair huv hnn hsum hbar hw_other hwu hwv hmin
      have hadj_uv : G.Adj u v := tilt_edge_of_weak_support hg huv hua hva hle
      have hm_uv : Sbtw ℝ (u : E) m (v : E) := by
        refine sbtw_iff_exists_combo.mpr ⟨fun heq => huv (Subtype.ext heq), w v, hwv, by linarith, ?_⟩
        rw [← hbar_uv, show 1 - w v = w u by linarith]
      have hpair := hKx hadj_uv hm_sbtw hm_uv
      rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj_uv
      · exact hadj_uv.symm
    · obtain ⟨u, v, r, huv, hur, hvr, hTuvr⟩ := Finset.card_eq_three.mp hT3
      have hw_other : ∀ q : S, q ≠ u → q ≠ v → q ≠ r → w q = 0 := by
        intro q hqu hqv hqr; by_contra hne
        have hmem : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hTuvr] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl <;> contradiction
      have hwu : 0 < w u := by
        have hmem : u ∈ T := by rw [hTuvr]; simp
        exact lt_of_le_of_ne (hnn u) (Ne.symm (Finset.mem_filter.mp hmem).2)
      have hwv : 0 < w v := by
        have hmem : v ∈ T := by rw [hTuvr]; simp
        exact lt_of_le_of_ne (hnn v) (Ne.symm (Finset.mem_filter.mp hmem).2)
      have hwr : 0 < w r := by
        have hmem : r ∈ T := by rw [hTuvr]; simp
        exact lt_of_le_of_ne (hnn r) (Ne.symm (Finset.mem_filter.mp hmem).2)
      have hsum3 : w u + w v + w r = 1 := by
        rw [← hsum, ← Finset.sum_subset (Finset.subset_univ ({u, v, r} : Finset S))]
        · rw [Finset.sum_insert (by simp [huv, hur]), Finset.sum_pair hvr]; ring
        · intro q _ hq
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          exact hw_other q hq.1 hq.2.1 hq.2.2
      have hbar3 : w u • (u : E) + w v • (v : E) + w r • (r : E) = m := by
        have hbar' : ∑ q, w q • (q : E) = m := hbar
        rw [← hbar', ← Finset.sum_subset (Finset.subset_univ ({u, v, r} : Finset S))]
        · rw [Finset.sum_insert (by simp [huv, hur]), Finset.sum_pair hvr, add_assoc]
        · intro q _ hq
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          simp [hw_other q hq.1 hq.2.1 hq.2.2]
      have hD : det2 ((v : E) - u) ((r : E) - u) ≠ 0 := by
        intro hd
        have huvE : (u : E) ≠ (v : E) := fun heq => huv (Subtype.ext heq)
        have hcol := collinear_of_det2_zero huvE hd
        set lam := inner ℝ ((r : E) - u) ((v : E) - u) / ‖(v : E) - u‖ ^ 2
        let c : S → ℝ := fun q =>
          (if q = r then 1 else 0) - (if q = u then 1 - lam else 0) - (if q = v then lam else 0)
        have hsupp' : ∀ q, w q = 0 → c q = 0 := by
          intro q hw0
          have hqu : q ≠ u := fun h => by subst h; linarith
          have hqv : q ≠ v := fun h => by subst h; linarith
          have hqr : q ≠ r := fun h => by subst h; linarith
          simp [c, hqu, hqv, hqr]
        have hcsum : ∑ q : S, c q = 0 := by
          simp only [c, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
        have hcbar : ∑ q : S, c q • (q : E) = 0 := by
          simp only [c, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
          rw [hcol]
          ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
          ring
        have hcr := min_support_affinely_independent hnn hsum hbar hmin hcard hsupp' hcsum hcbar r
        simp [c, hur.symm, hvr.symm] at hcr
      obtain ⟨a, b, hua, hva, hra, hle⟩ :=
        weak_support_of_min_weights_triple hD hnn hsum hbar hwu hwv hwr hmin
      have hadj_uv : G.Adj u v := tilt_edge_of_weak_support hg huv hua hva hle
      have hadj_vr : G.Adj v r := tilt_edge_of_weak_support hg hvr hva hra hle
      have hadj_ru : G.Adj r u := tilt_edge_of_weak_support hg hur.symm hra hua hle
      have hnot_both_in : (x ≠ u ∧ x ≠ v ∧ x ≠ r) ∨ (y ≠ u ∧ y ≠ v ∧ y ≠ r) := by
        by_contra hboth
        push Not at hboth
        have hx_in : x = u ∨ x = v ∨ x = r := by
          by_cases h1 : x = u; · exact Or.inl h1
          by_cases h2 : x = v; · exact Or.inr (Or.inl h2)
          exact Or.inr (Or.inr (hboth.1 h1 h2))
        have hy_in : y = u ∨ y = v ∨ y = r := by
          by_cases h1 : y = u; · exact Or.inl h1
          by_cases h2 : y = v; · exact Or.inr (Or.inl h2)
          exact Or.inr (Or.inr (hboth.2 h1 h2))
        have huniq := bary_coords_unique hD hsum3 hbar3
        rcases hx_in with rfl | rfl | rfl <;> rcases hy_in with rfl | rfl | rfl
        · exact hxy rfl
        · have huniq2 := bary_coords_unique hD (p := m) (a := 1/2) (b := 1/2) (c := 0) (by norm_num)
            (by dsimp only [m]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          linarith [huniq.2.1, huniq2.2.1]
        · have huniq2 := bary_coords_unique hD (p := m) (a := 1/2) (b := 0) (c := 1/2) (by norm_num)
            (by dsimp only [m]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          linarith [huniq.1, huniq2.1]
        · have huniq2 := bary_coords_unique hD (p := m) (a := 1/2) (b := 1/2) (c := 0) (by norm_num)
            (by dsimp only [m]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          linarith [huniq.2.1, huniq2.2.1]
        · exact hxy rfl
        · have huniq2 := bary_coords_unique hD (p := m) (a := 0) (b := 1/2) (c := 1/2) (by norm_num)
            (by dsimp only [m]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          linarith [huniq.2.2, huniq2.2.2, huniq.1, huniq2.1, huniq.2.1, huniq2.2.1]
        · have huniq2 := bary_coords_unique hD (p := m) (a := 1/2) (b := 0) (c := 1/2) (by norm_num)
            (by dsimp only [m]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          linarith [huniq.1, huniq2.1]
        · have huniq2 := bary_coords_unique hD (p := m) (a := 0) (b := 1/2) (c := 1/2) (by norm_num)
            (by dsimp only [m]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          linarith [huniq.2.2, huniq2.2.2, huniq.1, huniq2.1, huniq.2.1, huniq2.2.1]
        · exact hxy rfl
      have hexit_contra : ∀ (p0 p1 : S),
          (p0 = x ∧ p1 = y ∨ p0 = y ∧ p1 = x) →
          p1 ≠ u → p1 ≠ v → p1 ≠ r → False := by
        intro p0 p1 hswap hp1u hp1v hp1r
        have hm_eq : (1 / 2 : ℝ) • ((p0 : E) + (p1 : E)) = m := by
          rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · simp [m, add_comm]
        have hCp : ∀ z : S, ¬ Sbtw ℝ (p0 : E) (z : E) (p1 : E) := by
          rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hCx
          · intro z hz; exact hCx z hz.symm
        have hKp : ∀ ⦃q₁ q₂ : S⦄, G.Adj q₁ q₂ → ∀ ⦃z : E⦄,
            Sbtw ℝ (p0 : E) z (p1 : E) → Sbtw ℝ (q₁ : E) z (q₂ : E) → s(p0, p1) = s(q₁, q₂) := by
          rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hKx
          · intro q₁ q₂ hadj z hz1 hz2
            rw [Sym2.eq_swap]; exact hKx hadj hz1.symm hz2
        have hp01E : (p0 : E) ≠ (p1 : E) := by
          rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hxyE
          · exact hxyE.symm
        obtain ⟨hb_sum, hb_comb⟩ :=
          bary_coords (u := (u : E)) (v := (v : E)) (w := (r : E)) (p := (p1 : E)) hD
        set D := det2 ((v : E) - u) ((r : E) - u)
        set b1 := det2 ((p1 : E) - u) ((r : E) - u) / D
        set b2 := det2 ((v : E) - u) ((p1 : E) - u) / D
        set b0 := 1 - b1 - b2
        have hneg : b0 < 0 ∨ b1 < 0 ∨ b2 < 0 := by
          by_contra hall
          push Not at hall
          have hst := hg.strict_triangle u v r p1 hD hp1u hp1v hp1r hall.1 hall.2.1 hall.2.2
          have he := affine_eval_combo a b (u := (u : E)) (v := (v : E)) (w := (r : E)) hb_sum
          rw [hb_comb, hua, hva, hra] at he
          have := hle p1
          linarith
        let M_coord : Fin 3 → ℝ := fun i => match i with | 0 => w u | 1 => w v | 2 => w r
        let P_coord : Fin 3 → ℝ := fun i => match i with | 0 => b0 | 1 => b1 | 2 => b2
        let J : Finset (Fin 3) := Finset.univ.filter (fun i => P_coord i < 0)
        have hJ_ne : J.Nonempty := by
          rcases hneg with h0 | h1 | h2
          · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
          · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
          · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        obtain ⟨i0, hi0J, hi0_min⟩ :=
          J.exists_min_image (fun i => M_coord i / (M_coord i - P_coord i)) hJ_ne
        have hM_pos : ∀ i : Fin 3, 0 < M_coord i := fun i => by
          fin_cases i <;> simp [M_coord, hwu, hwv, hwr]
        have hi0_neg : P_coord i0 < 0 := (Finset.mem_filter.mp hi0J).2
        let lam : ℝ := M_coord i0 / (M_coord i0 - P_coord i0)
        have hlam0 : 0 < lam := div_pos (hM_pos i0) (by linarith [hM_pos i0])
        have hlam1 : lam < 1 := (div_lt_one (by linarith [hM_pos i0])).mpr (by linarith)
        let B : Fin 3 → ℝ := fun i => (1 - lam) * M_coord i + lam * P_coord i
        have hB_nn : ∀ i : Fin 3, 0 ≤ B i := by
          intro i
          dsimp only [B]
          by_cases hPi : P_coord i < 0
          · have hle_i := hi0_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩)
            have hden : 0 < M_coord i - P_coord i := by linarith [hM_pos i]
            have hmul : lam * (M_coord i - P_coord i) ≤ M_coord i := (le_div_iff₀ hden).mp hle_i
            linarith
          · have hge : 0 ≤ P_coord i := not_lt.mp hPi
            nlinarith [hM_pos i]
        have hBi0 : B i0 = 0 := by
          dsimp only [B, lam]
          have hne : M_coord i0 - P_coord i0 ≠ 0 := by linarith [hM_pos i0]
          field_simp [hne]; ring
        have hB_sum : B 0 + B 1 + B 2 = 1 := by
          change ((1 - lam) * w u + lam * b0) + ((1 - lam) * w v + lam * b1) +
            ((1 - lam) * w r + lam * b2) = 1
          change b0 + b1 + b2 = 1 at hb_sum
          linear_combination (1 - lam) * hsum3 + lam * hb_sum
        let q : E := (1 - lam) • m + lam • (p1 : E)
        have hq_sbtw : Sbtw ℝ (p0 : E) q (p1 : E) := by
          refine sbtw_iff_exists_combo.mpr ⟨hp01E, (1 + lam) / 2, by linarith, by linarith, ?_⟩
          dsimp only [q]; rw [← hm_eq]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hq_bary : q = B 0 • (u : E) + B 1 • (v : E) + B 2 • (r : E) := by
          change b0 • (u : E) + b1 • (v : E) + b2 • (r : E) = (p1 : E) at hb_comb
          change (1 - lam) • m + lam • (p1 : E) =
            ((1 - lam) * w u + lam * b0) • (u : E) + ((1 - lam) * w v + lam * b1) • (v : E) +
            ((1 - lam) * w r + lam * b2) • (r : E)
          rw [← hbar3, ← hb_comb]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        have hcheck_edge : ∀ (v1 v2 v3 : S) (c1 c2 c3 : ℝ),
            G.Adj v2 v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
            p1 ≠ v2 → p1 ≠ v3 →
            c1 = 0 → 0 ≤ c2 → 0 ≤ c3 → c1 + c2 + c3 = 1 →
            q = c1 • (v1 : E) + c2 • (v2 : E) + c3 • (v3 : E) → False := by
          intro v1 v2 v3 c1 c2 c3 hadj23 _ _ hv23 hp12 hp13 hc1 hc2 hc3 hcsum hqc
          by_cases hc2_0 : c2 = 0
          · have hc3_1 : c3 = 1 := by linarith
            rw [hc1, hc2_0, hc3_1, zero_smul, zero_smul, one_smul, zero_add, zero_add] at hqc
            rw [hqc] at hq_sbtw
            exact hCp v3 hq_sbtw
          · by_cases hc3_0 : c3 = 0
            · have hc2_1 : c2 = 1 := by linarith
              rw [hc1, hc2_1, hc3_0, zero_smul, zero_smul, one_smul, zero_add, add_zero] at hqc
              rw [hqc] at hq_sbtw
              exact hCp v2 hq_sbtw
            · have hc2_pos : 0 < c2 := lt_of_le_of_ne hc2 (Ne.symm hc2_0)
              have hc3_pos : 0 < c3 := lt_of_le_of_ne hc3 (Ne.symm hc3_0)
              have hq_23 : Sbtw ℝ (v2 : E) q (v3 : E) := by
                refine sbtw_iff_exists_combo.mpr ⟨fun heq => hv23 (Subtype.ext heq), c3,
                  hc3_pos, by linarith, ?_⟩
                rw [hqc, hc1, zero_smul, zero_add, show 1 - c3 = c2 by linarith]
              have hpair := hKp hadj23 hq_sbtw hq_23
              rcases Sym2.eq_iff.mp hpair with ⟨_, h1⟩ | ⟨_, h1⟩
              · exact hp13 h1
              · exact hp12 h1
        fin_cases i0
        · exact hcheck_edge u v r (B 0) (B 1) (B 2) hadj_vr huv hur hvr hp1v hp1r
            hBi0 (hB_nn 1) (hB_nn 2) hB_sum hq_bary
        · exact hcheck_edge v r u (B 1) (B 2) (B 0) hadj_ru hvr huv.symm hur.symm hp1r hp1u
            hBi0 (hB_nn 2) (hB_nn 0) (by linarith)
            (by rw [hq_bary]; ext i; simp [PiLp.add_apply]; ring)
        · exact hcheck_edge r u v (B 2) (B 0) (B 1) hadj_uv hur.symm hvr.symm huv hp1u hp1v
            hBi0 (hB_nn 0) (hB_nn 1) (by linarith)
            (by rw [hq_bary]; ext i; simp [PiLp.add_apply]; ring)
      rcases hnot_both_in with ⟨hxu, hxv, hxr⟩ | ⟨hyu, hyv, hyr⟩
      · exact (hexit_contra y x (Or.inr ⟨rfl, rfl⟩) hxu hxv hxr).elim
      · exact (hexit_contra x y (Or.inl ⟨rfl, rfl⟩) hyu hyv hyr).elim
  have h4 : ∀ ⦃x y : S⦄, G.Adj x y → ∃ c : Sphere E, (x : E) ∈ c ∧ (y : E) ∈ c ∧
      ∀ z : S, c.radius ≤ dist (z : E) c.center :=
    fun x y hadj => empty_circle_of_adj hg hadj (h1 hadj).2
  exact ⟨G, h1, h2, h3, h4⟩

end SharpPlaneH1

theorem OMA.solution : OMA.R_sharp_plane_spanner_stretch_factor_R1_H2_R1.H1 :=
  SharpPlaneH1.main_proof
