import OMAReductions.R_segment_number_three_nontrivial_knots_R1_H1_R1

open OMA.S_segment_number_three_nontrivial_knots

private noncomputable def mk3 (x y z : ℝ) : Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

@[simp] private lemma mk3_zero (x y z : ℝ) : mk3 x y z 0 = x := rfl
@[simp] private lemma mk3_one (x y z : ℝ) : mk3 x y z 1 = y := rfl
@[simp] private lemma mk3_two (x y z : ℝ) : mk3 x y z 2 = z := rfl

private lemma space_ext {u w : Space} (h0 : u 0 = w 0) (h1 : u 1 = w 1) (h2 : u 2 = w 2) :
    u = w := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private def dot3 (u w : Space) : ℝ :=
  u 0 * w 0 + u 1 * w 1 + u 2 * w 2

private noncomputable def cross (u w : Space) : Space :=
  mk3 (u 1 * w 2 - u 2 * w 1) (u 2 * w 0 - u 0 * w 2) (u 0 * w 1 - u 1 * w 0)

private lemma dot3_comm (u w : Space) : dot3 u w = dot3 w u := by
  simp only [dot3]; ring

private lemma dot3_add_left (u₁ u₂ w : Space) :
    dot3 (u₁ + u₂) w = dot3 u₁ w + dot3 u₂ w := by
  simp only [dot3, PiLp.add_apply]; ring

private lemma dot3_add_right (u w₁ w₂ : Space) :
    dot3 u (w₁ + w₂) = dot3 u w₁ + dot3 u w₂ := by
  simp only [dot3, PiLp.add_apply]; ring

private lemma dot3_sub_left (u₁ u₂ w : Space) :
    dot3 (u₁ - u₂) w = dot3 u₁ w - dot3 u₂ w := by
  simp only [dot3, PiLp.sub_apply]; ring

private lemma dot3_sub_right (u w₁ w₂ : Space) :
    dot3 u (w₁ - w₂) = dot3 u w₁ - dot3 u w₂ := by
  simp only [dot3, PiLp.sub_apply]; ring

private lemma dot3_smul_left (c : ℝ) (u w : Space) :
    dot3 (c • u) w = c * dot3 u w := by
  simp only [dot3, PiLp.smul_apply, smul_eq_mul]; ring

private lemma dot3_smul_right (c : ℝ) (u w : Space) :
    dot3 u (c • w) = c * dot3 u w := by
  simp only [dot3, PiLp.smul_apply, smul_eq_mul]; ring

private lemma dot3_self_pos {u : Space} (hu : u ≠ 0) : 0 < dot3 u u := by
  by_contra h
  push Not at h
  apply hu
  apply space_ext <;> simp only [PiLp.zero_apply]
  · simp only [dot3] at h; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  · simp only [dot3] at h; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  · simp only [dot3] at h; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma dot3_self_eq_zero {u : Space} (h : dot3 u u = 0) : u = 0 := by
  by_contra hu
  linarith [dot3_self_pos hu]

private lemma cross3_self (u : Space) : cross u u = 0 := by
  apply space_ext <;> simp only [cross, mk3_zero, mk3_one, mk3_two, PiLp.zero_apply] <;> ring

private lemma cross_add_left (u₁ u₂ w : Space) :
    cross (u₁ + u₂) w = cross u₁ w + cross u₂ w := by
  apply space_ext <;>
    simp only [cross, mk3_zero, mk3_one, mk3_two, PiLp.add_apply] <;> ring

private lemma cross_sub_left (u₁ u₂ w : Space) :
    cross (u₁ - u₂) w = cross u₁ w - cross u₂ w := by
  apply space_ext <;>
    simp only [cross, mk3_zero, mk3_one, mk3_two, PiLp.sub_apply] <;> ring

private lemma cross_smul_left (c : ℝ) (u w : Space) :
    cross (c • u) w = c • cross u w := by
  apply space_ext <;>
    simp only [cross, mk3_zero, mk3_one, mk3_two, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma cross_smul_right (c : ℝ) (u w : Space) :
    cross u (c • w) = c • cross u w := by
  apply space_ext <;>
    simp only [cross, mk3_zero, mk3_one, mk3_two, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma dot3_cross_self_left (u w : Space) : dot3 (cross u w) u = 0 := by
  simp only [dot3, cross, mk3_zero, mk3_one, mk3_two]; ring

private lemma dot3_cross_self_right (u w : Space) : dot3 (cross u w) w = 0 := by
  simp only [dot3, cross, mk3_zero, mk3_one, mk3_two]; ring

private lemma cross_cross_right (z x y : Space) :
    cross z (cross x y) = (dot3 z y) • x - (dot3 z x) • y := by
  apply space_ext <;>
    simp only [cross, dot3, mk3_zero, mk3_one, mk3_two, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma exists_smul_of_cross_eq_zero {u w : Space} (hu : u ≠ 0) (h : cross u w = 0) :
    ∃ c : ℝ, w = c • u := by
  have h0 : u 1 * w 2 - u 2 * w 1 = 0 := by
    have := congrArg (fun x : Space => x 0) h
    simpa only [cross, mk3_zero, PiLp.zero_apply] using this
  have h1 : u 2 * w 0 - u 0 * w 2 = 0 := by
    have := congrArg (fun x : Space => x 1) h
    simpa only [cross, mk3_one, PiLp.zero_apply] using this
  have h2 : u 0 * w 1 - u 1 * w 0 = 0 := by
    have := congrArg (fun x : Space => x 2) h
    simpa only [cross, mk3_two, PiLp.zero_apply] using this
  by_cases hu0 : u 0 ≠ 0
  · refine ⟨w 0 / u 0, space_ext ?_ ?_ ?_⟩ <;>
      simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hu0] <;> linarith
  · by_cases hu1 : u 1 ≠ 0
    · refine ⟨w 1 / u 1, space_ext ?_ ?_ ?_⟩ <;>
        simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hu1] <;> linarith
    · have hu2 : u 2 ≠ 0 := by
        intro h2z
        apply hu
        exact space_ext (not_not.mp hu0) (not_not.mp hu1) h2z
      refine ⟨w 2 / u 2, space_ext ?_ ?_ ?_⟩ <;>
        simp only [PiLp.smul_apply, smul_eq_mul] <;> field_simp [hu2] <;> linarith

private lemma exists_ortho_one (x : Space) : ∃ n : Space, n ≠ 0 ∧ dot3 n x = 0 := by
  by_cases h0 : x 0 ≠ 0
  · refine ⟨mk3 (-x 1) (x 0) 0, ?_, ?_⟩
    · intro h
      have := congrArg (fun v : Space => v 1) h
      simp only [mk3_one, PiLp.zero_apply] at this
      exact h0 this
    · simp only [dot3, mk3_zero, mk3_one, mk3_two]; ring
  · refine ⟨mk3 1 0 0, ?_, ?_⟩
    · intro h
      have := congrArg (fun v : Space => v 0) h
      simp only [mk3_zero, PiLp.zero_apply] at this
      norm_num at this
    · have hx0 : x 0 = 0 := not_not.mp h0
      simp only [dot3, mk3_zero, mk3_one, mk3_two, hx0]; ring

private lemma exists_ortho_two (u w : Space) :
    ∃ n : Space, n ≠ 0 ∧ dot3 n u = 0 ∧ dot3 n w = 0 := by
  by_cases hc : cross u w ≠ 0
  · exact ⟨cross u w, hc, dot3_cross_self_left u w, dot3_cross_self_right u w⟩
  · push Not at hc
    by_cases hu : u = 0
    · obtain ⟨n, hn, hnw⟩ := exists_ortho_one w
      refine ⟨n, hn, ?_, hnw⟩
      simp only [hu, dot3, PiLp.zero_apply]; ring
    · obtain ⟨c, hw⟩ := exists_smul_of_cross_eq_zero hu hc
      obtain ⟨n, hn, hnu⟩ := exists_ortho_one u
      refine ⟨n, hn, hnu, ?_⟩
      rw [hw, dot3_smul_right, hnu, mul_zero]

private lemma eq_smul_of_ortho {x y : Space} (hy : y ≠ 0)
    (h : ∀ w, dot3 y w = 0 → dot3 x w = 0) : ∃ μ : ℝ, x = μ • y := by
  have hd : dot3 y y ≠ 0 := ne_of_gt (dot3_self_pos hy)
  refine ⟨dot3 x y / dot3 y y, ?_⟩
  set μ := dot3 x y / dot3 y y
  set w := x - μ • y
  have hyw : dot3 y w = 0 := by
    rw [show w = x - μ • y from rfl, dot3_sub_right, dot3_smul_right, dot3_comm y x]
    dsimp only [μ]
    field_simp [hd]
    ring
  have hxw : dot3 x w = 0 := h w hyw
  have hww : dot3 w w = 0 := by
    rw [show w = x - μ • y from rfl, dot3_sub_left, dot3_smul_left, hxw, hyw]
    ring
  exact sub_eq_zero.mp (dot3_self_eq_zero hww)

private lemma eq_zero_of_mul_dot3 {x y : Space} (hy : y ≠ 0)
    (h : ∀ w, dot3 x w * dot3 y w = 0) : x = 0 := by
  have hyy : dot3 y y ≠ 0 := ne_of_gt (dot3_self_pos hy)
  have hxy : dot3 x y = 0 := (mul_eq_zero.mp (h y)).resolve_right hyy
  have hall : ∀ w : Space, dot3 x w = 0 := by
    intro w
    by_cases hyw : dot3 y w = 0
    · have h1 := h (w + y)
      rw [dot3_add_right, dot3_add_right, hyw, zero_add] at h1
      have h2 := (mul_eq_zero.mp h1).resolve_right hyy
      linarith
    · exact (mul_eq_zero.mp (h w)).resolve_right hyw
  exact dot3_self_eq_zero (hall x)

private lemma quad_eq_quad_imp {a b c e : Space} (hb : b ≠ 0) (he : e ≠ 0)
    (h : ∀ w, dot3 a w * dot3 b w = dot3 c w * dot3 e w) :
    (∃ μ : ℝ, a = μ • e ∧ c = μ • b) ∨ (∃ μ : ℝ, a = μ • c ∧ e = μ • b) := by
  by_cases hcase : ∃ w₀ : Space, dot3 e w₀ = 0 ∧ dot3 b w₀ ≠ 0
  · obtain ⟨w₀, he0, hb0⟩ := hcase
    have ha0 : dot3 a w₀ = 0 := by
      have h0 := h w₀
      rw [he0, mul_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hb0
    have ha_ortho : ∀ w, dot3 e w = 0 → dot3 a w = 0 := by
      intro w hew
      by_cases hbw : dot3 b w = 0
      · have h1 := h (w + w₀)
        rw [dot3_add_right, dot3_add_right, dot3_add_right, dot3_add_right,
          hew, he0, zero_add, mul_zero, hbw, zero_add, ha0, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right hb0
      · have h1 := h w
        rw [hew, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right hbw
    obtain ⟨μ, ha⟩ := eq_smul_of_ortho he ha_ortho
    have hc : c = μ • b := by
      have hmul : ∀ w, dot3 (μ • b - c) w * dot3 e w = 0 := by
        intro w
        have hw := h w
        rw [ha, dot3_smul_left] at hw
        rw [dot3_sub_left, dot3_smul_left]
        linarith
      exact (sub_eq_zero.mp (eq_zero_of_mul_dot3 he hmul)).symm
    exact Or.inl ⟨μ, ha, hc⟩
  · push Not at hcase
    obtain ⟨ν, hbe⟩ := eq_smul_of_ortho he hcase
    have hν : ν ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hbe
      exact hb hbe
    refine Or.inr ⟨ν⁻¹, ?_, ?_⟩
    · have hmul : ∀ w, dot3 (a - ν⁻¹ • c) w * dot3 b w = 0 := by
        intro w
        have hw := h w
        rw [hbe, dot3_smul_left] at hw
        rw [dot3_sub_left, dot3_smul_left, hbe, dot3_smul_left]
        have : ν * dot3 e w * (dot3 a w - ν⁻¹ * dot3 c w) =
            dot3 a w * (ν * dot3 e w) - dot3 c w * dot3 e w := by
          field_simp [hν]
        linarith
      exact sub_eq_zero.mp (eq_zero_of_mul_dot3 hb hmul)
    · rw [hbe, smul_smul, inv_mul_cancel₀ hν, one_smul]

private def IsQuad (Q : Space → ℝ) : Prop :=
  ∀ u w : Space, ∃ α β γ : ℝ, ∀ t : ℝ, Q (u + t • w) = α + β * t + γ * t ^ 2

private lemma isQuad_dot3_sq (n : Space) : IsQuad (fun v => (dot3 n v) ^ 2) := by
  intro u w
  refine ⟨(dot3 n u) ^ 2, 2 * dot3 n u * dot3 n w, (dot3 n w) ^ 2, fun t => ?_⟩
  dsimp only
  rw [dot3_add_right, dot3_smul_right]
  ring

private lemma isQuad_det_quad (a b c e : Space) :
    IsQuad (fun v => dot3 a v * dot3 b v - dot3 c v * dot3 e v) := by
  intro u w
  refine ⟨dot3 a u * dot3 b u - dot3 c u * dot3 e u,
    dot3 a u * dot3 b w + dot3 a w * dot3 b u - dot3 c u * dot3 e w - dot3 c w * dot3 e u,
    dot3 a w * dot3 b w - dot3 c w * dot3 e w, fun t => ?_⟩
  dsimp only
  simp only [dot3_add_right, dot3_smul_right]
  ring

private lemma finite_quad_zeros {α β γ : ℝ} (h : ∃ t₀ : ℝ, α + β * t₀ + γ * t₀ ^ 2 ≠ 0) :
    {t : ℝ | α + β * t + γ * t ^ 2 = 0}.Finite := by
  by_cases hγ : γ = 0
  · by_cases hβ : β = 0
    · obtain ⟨t₀, ht₀⟩ := h
      have hα : α ≠ 0 := by simpa [hγ, hβ] using ht₀
      have hempty : {t : ℝ | α + β * t + γ * t ^ 2 = 0} = ∅ := by
        ext t; simp [hγ, hβ, hα]
      rw [hempty]
      exact Set.finite_empty
    · refine (Set.finite_singleton (-α / β)).subset ?_
      intro t ht
      simp only [Set.mem_ofPred_eq, hγ, zero_mul, add_zero] at ht
      simp only [Set.mem_singleton_iff]
      field_simp [hβ]
      linarith
  · by_cases hne : ({t : ℝ | α + β * t + γ * t ^ 2 = 0}).Nonempty
    · obtain ⟨t₁, ht₁⟩ := hne
      simp only [Set.mem_ofPred_eq] at ht₁
      refine (Set.finite_singleton t₁ |>.union (Set.finite_singleton (-β / γ - t₁))).subset ?_
      intro t ht
      simp only [Set.mem_ofPred_eq] at ht
      have hfac : (t - t₁) * (β + γ * (t + t₁)) = 0 := by nlinarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; simp only [Set.mem_singleton_iff]; linarith
      · right; simp only [Set.mem_singleton_iff]; field_simp [hγ]; linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact Set.finite_empty

private lemma exists_forall_ne_zero_list (L : List (Space → ℝ))
    (hq : ∀ Q ∈ L, IsQuad Q) (hne : ∀ Q ∈ L, ∃ w : Space, Q w ≠ 0) :
    ∃ v : Space, ∀ Q ∈ L, Q v ≠ 0 := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons Q₀ L ih =>
    obtain ⟨u, hu⟩ := ih
      (fun Q hQ => hq Q (List.mem_cons_of_mem Q₀ hQ))
      (fun Q hQ => hne Q (List.mem_cons_of_mem Q₀ hQ))
    obtain ⟨w, hw⟩ := hne Q₀ (List.mem_cons_self)
    let Z : (Space → ℝ) → Set ℝ := fun Q => {t : ℝ | Q (u + t • (w - u)) = 0}
    have hfin : ∀ Q ∈ Q₀ :: L, (Z Q).Finite := by
      intro Q hQ
      obtain ⟨α, β, γ, hform⟩ := hq Q hQ u (w - u)
      have hnz : ∃ t₀ : ℝ, α + β * t₀ + γ * t₀ ^ 2 ≠ 0 := by
        rcases List.mem_cons.mp hQ with rfl | hQL
        · refine ⟨1, ?_⟩
          rw [← hform 1]
          simpa only [one_smul, add_sub_cancel] using hw
        · refine ⟨0, ?_⟩
          rw [← hform 0]
          simpa only [zero_smul, add_zero] using hu Q hQL
      have heq : Z Q = {t : ℝ | α + β * t + γ * t ^ 2 = 0} := by
        ext t; simp only [Z, Set.mem_ofPred_eq, hform]
      rw [heq]
      exact finite_quad_zeros hnz
    have hunion_fin : (⋃ Q ∈ (Q₀ :: L : List (Space → ℝ)), Z Q).Finite := by
      have hset : ({Q | Q ∈ Q₀ :: L} : Set (Space → ℝ)).Finite := (Q₀ :: L).finite_toSet
      simpa only [Set.mem_ofPred_eq] using hset.biUnion (fun Q hQ => hfin Q hQ)
    have hnot_univ : (⋃ Q ∈ (Q₀ :: L : List (Space → ℝ)), Z Q) ≠ Set.univ := by
      intro huniv
      exact Set.infinite_univ (huniv ▸ hunion_fin)
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ ⋃ Q ∈ (Q₀ :: L : List (Space → ℝ)), Z Q := by
      by_contra hall
      push Not at hall
      exact hnot_univ (Set.eq_univ_of_forall hall)
    refine ⟨u + t • (w - u), fun Q hQ => ?_⟩
    intro hzero
    apply ht
    exact Set.mem_biUnion hQ hzero

private noncomputable def shear (a b t : ℝ) (x : Space) : Space :=
  mk3 (x 0 + t * a * x 2) (x 1 + t * b * x 2) (x 2)

private lemma shear_zero (a b : ℝ) (x : Space) : shear a b 0 x = x := by
  apply space_ext <;> simp [shear]

private lemma shear_inv (a b t : ℝ) (x : Space) :
    shear (-a) (-b) t (shear a b t x) = x := by
  apply space_ext <;> simp [shear]

private lemma shear_inv' (a b t : ℝ) (x : Space) :
    shear a b t (shear (-a) (-b) t x) = x := by
  apply space_ext <;> simp [shear]

private lemma shear_lineMap (a b t s : ℝ) (x y : Space) :
    shear a b t (AffineMap.lineMap x y s) =
      AffineMap.lineMap (shear a b t x) (shear a b t y) s := by
  apply space_ext <;>
    simp only [shear, mk3_zero, mk3_one, mk3_two, AffineMap.lineMap_apply_module,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma continuous_shear (a b : ℝ) :
    Continuous (fun p : unitInterval × Space => (p.1, shear a b (p.1 : ℝ) p.2)) := by
  refine Continuous.prodMk continuous_fst ?_
  have h0 : Continuous (fun p : unitInterval × Space => p.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_snd
  have h1 : Continuous (fun p : unitInterval × Space => p.2 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd
  have h2 : Continuous (fun p : unitInterval × Space => p.2 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp continuous_snd
  have ht : Continuous (fun p : unitInterval × Space => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hpi : Continuous (fun p : unitInterval × Space =>
      (![p.2 0 + (p.1 : ℝ) * a * p.2 2, p.2 1 + (p.1 : ℝ) * b * p.2 2, p.2 2] : Fin 3 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact h0.add ((ht.mul continuous_const).mul h2)
    · exact h1.add ((ht.mul continuous_const).mul h2)
    · exact h2
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

private lemma polygon_point_eq (K : Polygon) (p : K.Position) :
    K.point p = K.vertex p.1 + (p.2 : ℝ) • K.edge p.1 := by
  apply space_ext <;>
    simp only [Polygon.point, Polygon.edge, AffineMap.lineMap_apply_module,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma polygon_edge_ne_zero (K : Polygon) (i : Fin K.n) : K.edge i ≠ 0 := by
  intro h
  have hv : K.vertex (finRotate K.n i) = K.vertex i := sub_eq_zero.mp h
  let p0 : K.Position := (i, ⟨0, by norm_num⟩)
  let p1 : K.Position := (i, ⟨(1 : ℝ) / 2, by norm_num⟩)
  have heq : K.point p0 = K.point p1 := by
    simp only [Polygon.point, p0, p1, hv, AffineMap.lineMap_same, AffineMap.const_apply]
  have hpos := K.embedded heq
  have hval := congrArg (fun p : K.Position => (p.2 : ℝ)) hpos
  simp only [p0, p1] at hval
  norm_num at hval

private lemma planarDet_shear (a b : ℝ) (u w : Space) :
    planarDet (shear a b 1 u) (shear a b 1 w) = dot3 (cross u w) (mk3 (-a) (-b) 1) := by
  simp only [planarDet, shear, dot3, cross, mk3_zero, mk3_one, mk3_two]
  ring

theorem OMA.solution : OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1.H1 := by
  classical
  intro K
  let n2 : Fin K.n → Fin K.n → Space := fun i j =>
    Classical.choose (exists_ortho_two (K.vertex j - K.vertex i) (K.edge j))
  have hn2_ne : ∀ i j, n2 i j ≠ 0 := fun i j =>
    (Classical.choose_spec (exists_ortho_two (K.vertex j - K.vertex i) (K.edge j))).1
  have hn2_v : ∀ i j, dot3 (n2 i j) (K.vertex j - K.vertex i) = 0 := fun i j =>
    (Classical.choose_spec (exists_ortho_two (K.vertex j - K.vertex i) (K.edge j))).2.1
  have hn2_e : ∀ i j, dot3 (n2 i j) (K.edge j) = 0 := fun i j =>
    (Classical.choose_spec (exists_ortho_two (K.vertex j - K.vertex i) (K.edge j))).2.2
  let Qijk : Fin K.n → Fin K.n → Fin K.n → Space → ℝ := fun i j k v =>
    dot3 (cross (K.vertex j - K.vertex i) (K.edge j)) v *
      dot3 (cross (K.edge i) (K.edge k)) v -
    dot3 (cross (K.vertex k - K.vertex i) (K.edge k)) v *
      dot3 (cross (K.edge i) (K.edge j)) v
  let L0 : List (Space → ℝ) := [fun v => (dot3 (mk3 0 0 1) v) ^ 2]
  let L1 : List (Space → ℝ) :=
    (List.finRange K.n).flatMap fun i =>
      (List.finRange K.n).map fun j => fun v => (dot3 (n2 i j) v) ^ 2
  let L2 : List (Space → ℝ) :=
    (List.finRange K.n).flatMap fun i =>
      (List.finRange K.n).filterMap fun j =>
        if cross (K.edge i) (K.edge j) ≠ 0 then
          some (fun v => (dot3 (cross (K.edge i) (K.edge j)) v) ^ 2)
        else none
  let L3 : List (Space → ℝ) :=
    (List.finRange K.n).flatMap fun i =>
      (List.finRange K.n).flatMap fun j =>
        (List.finRange K.n).filterMap fun k =>
          if ∃ w : Space, Qijk i j k w ≠ 0 then some (Qijk i j k) else none
  let L : List (Space → ℝ) := L0 ++ L1 ++ L2 ++ L3
  have hL_quad : ∀ Q ∈ L, IsQuad Q := by
    intro Q hQ
    simp only [L, List.mem_append] at hQ
    rcases hQ with ((h0 | h1) | h2) | h3
    · simp only [L0, List.mem_singleton] at h0
      rw [h0]
      exact isQuad_dot3_sq (mk3 0 0 1)
    · simp only [L1, List.mem_flatMap, List.mem_map] at h1
      obtain ⟨i, _, j, _, rfl⟩ := h1
      exact isQuad_dot3_sq (n2 i j)
    · simp only [L2, List.mem_flatMap, List.mem_filterMap] at h2
      obtain ⟨i, _, j, _, hsome⟩ := h2
      split_ifs at hsome with hcr
      injection hsome with hQeq
      rw [← hQeq]
      exact isQuad_dot3_sq (cross (K.edge i) (K.edge j))
    · simp only [L3, List.mem_flatMap, List.mem_filterMap] at h3
      obtain ⟨i, _, j, _, k, _, hsome⟩ := h3
      split_ifs at hsome with hex
      injection hsome with hQeq
      rw [← hQeq]
      exact isQuad_det_quad _ _ _ _
  have hL_ne : ∀ Q ∈ L, ∃ w : Space, Q w ≠ 0 := by
    intro Q hQ
    simp only [L, List.mem_append] at hQ
    rcases hQ with ((h0 | h1) | h2) | h3
    · simp only [L0, List.mem_singleton] at h0
      rw [h0]
      refine ⟨mk3 0 0 1, ?_⟩
      simp only [dot3, mk3_zero, mk3_one, mk3_two]
      norm_num
    · simp only [L1, List.mem_flatMap, List.mem_map] at h1
      obtain ⟨i, _, j, _, rfl⟩ := h1
      exact ⟨n2 i j, pow_ne_zero 2 (ne_of_gt (dot3_self_pos (hn2_ne i j)))⟩
    · simp only [L2, List.mem_flatMap, List.mem_filterMap] at h2
      obtain ⟨i, _, j, _, hsome⟩ := h2
      split_ifs at hsome with hcr
      injection hsome with hQeq
      rw [← hQeq]
      exact ⟨cross (K.edge i) (K.edge j), pow_ne_zero 2 (ne_of_gt (dot3_self_pos hcr))⟩
    · simp only [L3, List.mem_flatMap, List.mem_filterMap] at h3
      obtain ⟨i, _, j, _, k, _, hsome⟩ := h3
      split_ifs at hsome with hex
      injection hsome with hQeq
      rw [← hQeq]
      exact hex
  obtain ⟨v0, hv0⟩ := exists_forall_ne_zero_list L hL_quad hL_ne
  have hv0_2 : v0 2 ≠ 0 := by
    have hmem : (fun v => (dot3 (mk3 0 0 1) v) ^ 2) ∈ L := by
      simp [L, L0]
    have h := hv0 _ hmem
    simp only [dot3, mk3_zero, mk3_one, mk3_two, zero_mul, one_mul, zero_add] at h
    exact fun hz => h (by simp [hz])
  let v : Space := (v0 2)⁻¹ • v0
  have hv2 : v 2 = 1 := by
    simp only [v, PiLp.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hv0_2
  have hv_n2 : ∀ i j, dot3 (n2 i j) v ≠ 0 := by
    intro i j
    have hmem : (fun x => (dot3 (n2 i j) x) ^ 2) ∈ L := by
      simp only [L, List.mem_append]
      left; left; right
      simp only [L1, List.mem_flatMap, List.mem_map]
      exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, rfl⟩
    have h := hv0 _ hmem
    have h1 : dot3 (n2 i j) v0 ≠ 0 := fun hz => h (by simp [hz])
    rw [show v = (v0 2)⁻¹ • v0 from rfl, dot3_smul_right]
    exact mul_ne_zero (inv_ne_zero hv0_2) h1
  have hv_cr : ∀ i j, cross (K.edge i) (K.edge j) ≠ 0 →
      dot3 (cross (K.edge i) (K.edge j)) v ≠ 0 := by
    intro i j hcr
    have hmem : (fun x => (dot3 (cross (K.edge i) (K.edge j)) x) ^ 2) ∈ L := by
      simp only [L, List.mem_append]
      left; right
      simp only [L2, List.mem_flatMap, List.mem_filterMap]
      exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, by simp [hcr]⟩
    have h := hv0 _ hmem
    have h1 : dot3 (cross (K.edge i) (K.edge j)) v0 ≠ 0 := fun hz => h (by simp [hz])
    rw [show v = (v0 2)⁻¹ • v0 from rfl, dot3_smul_right]
    exact mul_ne_zero (inv_ne_zero hv0_2) h1
  have hv_Q : ∀ i j k, (∃ w : Space, Qijk i j k w ≠ 0) → Qijk i j k v ≠ 0 := by
    intro i j k hex
    have hmem : Qijk i j k ∈ L := by
      simp only [L, List.mem_append]
      right
      simp only [L3, List.mem_flatMap, List.mem_filterMap]
      exact ⟨i, List.mem_finRange i, j, List.mem_finRange j, k, List.mem_finRange k, by simp [hex]⟩
    have h := hv0 _ hmem
    have hscale : Qijk i j k v = ((v0 2)⁻¹) ^ 2 * Qijk i j k v0 := by
      simp only [Qijk, v, dot3_smul_right]
      ring
    rw [hscale]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hv0_2)) h
  let a : ℝ := -(v 0)
  let b : ℝ := -(v 1)
  have hv_mk3 : mk3 (-a) (-b) 1 = v := by
    apply space_ext <;> simp [a, b, hv2]
  let P : Polygon := {
    n := K.n
    pos := K.pos
    vertex := fun i => shear a b 1 (K.vertex i)
    embedded := by
      intro p q hpq
      dsimp only at hpq
      rw [← shear_lineMap, ← shear_lineMap] at hpq
      have h1 := congrArg (shear (-a) (-b) 1) hpq
      rw [shear_inv, shear_inv] at h1
      exact K.embedded h1
  }
  have hP_point : ∀ p : P.Position, P.point p = shear a b 1 (K.point p) := by
    intro p
    exact (shear_lineMap a b 1 (p.2 : ℝ) (K.vertex p.1) (K.vertex (finRotate K.n p.1))).symm
  have hP_edge : ∀ i : Fin P.n, P.edge i = shear a b 1 (K.edge i) := by
    intro i
    apply space_ext <;>
      simp only [Polygon.edge, P, shear, mk3_zero, mk3_one, mk3_two, PiLp.sub_apply] <;> ring
  refine ⟨P, ?_, ?_⟩
  · let H : (unitInterval × Space) ≃ₜ (unitInterval × Space) := {
      toFun := fun p => (p.1, shear a b (p.1 : ℝ) p.2)
      invFun := fun p => (p.1, shear (-a) (-b) (p.1 : ℝ) p.2)
      left_inv := fun p => Prod.ext rfl (shear_inv a b (p.1 : ℝ) p.2)
      right_inv := fun p => Prod.ext rfl (shear_inv' a b (p.1 : ℝ) p.2)
      continuous_toFun := continuous_shear a b
      continuous_invFun := continuous_shear (-a) (-b)
    }
    have hH1 : ∀ x : Space, (H (1, x)).2 = shear a b 1 x := fun _ => rfl
    refine ⟨H, fun p => rfl, fun x => Prod.ext rfl (shear_zero a b x), ?_⟩
    ext y
    simp only [hH1, Set.mem_image, Polygon.carrier, Set.mem_range]
    constructor
    · rintro ⟨x, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, hP_point p⟩
    · rintro ⟨p, rfl⟩
      exact ⟨K.point p, ⟨p, rfl⟩, (hP_point p).symm⟩
  · have hshadow_diff : ∀ p q : P.Position, P.SameShadow p q →
        K.point q - K.point p = ((K.point q - K.point p) 2) • v := by
      intro p q hsh
      rcases hsh with ⟨h0, h1⟩
      rw [hP_point p, hP_point q] at h0 h1
      simp only [shear, mk3_zero, mk3_one, one_mul] at h0 h1
      apply space_ext <;>
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hv2, mul_one]
      · dsimp only [a] at h0; linarith
      · dsimp only [b] at h1; linarith
    have hdiff_ne : ∀ p q : P.Position, p ≠ q → P.SameShadow p q →
        (K.point q - K.point p) 2 ≠ 0 := by
      intro p q hpq hsh hz
      have hdiff := hshadow_diff p q hsh
      rw [hz, zero_smul] at hdiff
      exact hpq (K.embedded (sub_eq_zero.mp hdiff).symm)
    have hpos_of_shadow : ∀ p q : P.Position, p ≠ q → P.SameShadow p q → 0 < (p.2 : ℝ) := by
      intro p q hpq hsh
      have hle : 0 ≤ (p.2 : ℝ) := p.2.2.1
      rcases lt_or_eq_of_le hle with hlt | heq0
      · exact hlt
      · exfalso
        have hdiff := hshadow_diff p q hsh
        have hα := hdiff_ne p q hpq hsh
        have hexp : K.point q - K.point p =
            (K.vertex q.1 - K.vertex p.1) + (q.2 : ℝ) • K.edge q.1 := by
          rw [polygon_point_eq K q, polygon_point_eq K p, ← heq0, zero_smul, add_zero]
          abel
        have hdot0 : dot3 (n2 p.1 q.1) (K.point q - K.point p) = 0 := by
          rw [hexp, dot3_add_right, dot3_smul_right, hn2_v p.1 q.1, hn2_e p.1 q.1]
          ring
        rw [hdiff, dot3_smul_right] at hdot0
        exact mul_ne_zero hα (hv_n2 p.1 q.1) hdot0
    have hcross_of_shadow : ∀ p q : P.Position, p ≠ q → P.SameShadow p q →
        cross (K.edge p.1) (K.edge q.1) ≠ 0 := by
      intro p q hpq hsh hcr0
      have hdiff := hshadow_diff p q hsh
      have hα := hdiff_ne p q hpq hsh
      have hcr0' : cross (K.edge q.1) (K.edge p.1) = 0 := by
        apply space_ext
        · have := congrArg (fun x : Space => x 0) hcr0
          simp only [cross, mk3_zero, PiLp.zero_apply] at this ⊢; linarith
        · have := congrArg (fun x : Space => x 1) hcr0
          simp only [cross, mk3_one, PiLp.zero_apply] at this ⊢; linarith
        · have := congrArg (fun x : Space => x 2) hcr0
          simp only [cross, mk3_two, PiLp.zero_apply] at this ⊢; linarith
      obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero (polygon_edge_ne_zero K q.1) hcr0'
      have hexp : K.point q - K.point p =
          (K.vertex q.1 - K.vertex p.1) + ((q.2 : ℝ) - (p.2 : ℝ) * c) • K.edge q.1 := by
        rw [polygon_point_eq K q, polygon_point_eq K p, hc]
        apply space_ext <;>
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      have hdot0 : dot3 (n2 p.1 q.1) (K.point q - K.point p) = 0 := by
        rw [hexp, dot3_add_right, dot3_smul_right, hn2_v p.1 q.1, hn2_e p.1 q.1]
        ring
      rw [hdiff, dot3_smul_right] at hdot0
      exact mul_ne_zero hα (hv_n2 p.1 q.1) hdot0
    intro p q hpq hsh
    have hsh_symm : P.SameShadow q p := ⟨hsh.1.symm, hsh.2.symm⟩
    have hp_pos : 0 < (p.2 : ℝ) := hpos_of_shadow p q hpq hsh
    have hq_pos : 0 < (q.2 : ℝ) := hpos_of_shadow q p hpq.symm hsh_symm
    have hcr_pq : cross (K.edge p.1) (K.edge q.1) ≠ 0 := hcross_of_shadow p q hpq hsh
    have hdet : planarDet (P.edge p.1) (P.edge q.1) ≠ 0 := by
      rw [hP_edge p.1, hP_edge q.1, planarDet_shear, hv_mk3]
      exact hv_cr p.1 q.1 hcr_pq
    refine ⟨hp_pos, hq_pos, hdet, ?_⟩
    intro r hrp
    by_contra hne
    push Not at hne
    obtain ⟨hrp_ne, hrq_ne⟩ := hne
    have hpr : P.SameShadow p r := ⟨hrp.1.symm, hrp.2.symm⟩
    have hqr : P.SameShadow q r := ⟨hsh.1.symm.trans hpr.1, hsh.2.symm.trans hpr.2⟩
    have hcr_pr : cross (K.edge p.1) (K.edge r.1) ≠ 0 := hcross_of_shadow p r hrp_ne.symm hpr
    have hcr_qr : cross (K.edge q.1) (K.edge r.1) ≠ 0 := hcross_of_shadow q r hrq_ne.symm hqr
    let va := cross (K.vertex q.1 - K.vertex p.1) (K.edge q.1)
    let vb := cross (K.edge p.1) (K.edge r.1)
    let vc := cross (K.vertex r.1 - K.vertex p.1) (K.edge r.1)
    let ve := cross (K.edge p.1) (K.edge q.1)
    have hdot_ev : dot3 ve v ≠ 0 := hv_cr p.1 q.1 hcr_pq
    have hdot_bv : dot3 vb v ≠ 0 := hv_cr p.1 r.1 hcr_pr
    have hα_pq := hdiff_ne p q hpq hsh
    have hdiff_pq := hshadow_diff p q hsh
    have hdiff_pr := hshadow_diff p r hpr
    have hcross_pq_eq : cross (K.point q - K.point p) (K.edge q.1) =
        va - (p.2 : ℝ) • ve := by
      have hexp : K.point q - K.point p =
          (K.vertex q.1 - K.vertex p.1) + (q.2 : ℝ) • K.edge q.1 - (p.2 : ℝ) • K.edge p.1 := by
        rw [polygon_point_eq K q, polygon_point_eq K p]
        abel
      rw [hexp, cross_sub_left, cross_add_left, cross_smul_left, cross3_self, smul_zero,
        add_zero, cross_smul_left]
    have hdot_av : dot3 va v = (p.2 : ℝ) * dot3 ve v := by
      have h0 : dot3 (cross (K.point q - K.point p) (K.edge q.1)) v = 0 := by
        rw [hdiff_pq, cross_smul_left, dot3_smul_left, dot3_cross_self_left, mul_zero]
      rw [hcross_pq_eq, dot3_sub_left, dot3_smul_left] at h0
      linarith
    have hcross_pr_eq : cross (K.point r - K.point p) (K.edge r.1) =
        vc - (p.2 : ℝ) • vb := by
      have hexp : K.point r - K.point p =
          (K.vertex r.1 - K.vertex p.1) + (r.2 : ℝ) • K.edge r.1 - (p.2 : ℝ) • K.edge p.1 := by
        rw [polygon_point_eq K r, polygon_point_eq K p]
        abel
      rw [hexp, cross_sub_left, cross_add_left, cross_smul_left, cross3_self, smul_zero,
        add_zero, cross_smul_left]
    have hdot_cv : dot3 vc v = (p.2 : ℝ) * dot3 vb v := by
      have h0 : dot3 (cross (K.point r - K.point p) (K.edge r.1)) v = 0 := by
        rw [hdiff_pr, cross_smul_left, dot3_smul_left, dot3_cross_self_left, mul_zero]
      rw [hcross_pr_eq, dot3_sub_left, dot3_smul_left] at h0
      linarith
    have hQv : Qijk p.1 q.1 r.1 v = 0 := by
      change dot3 va v * dot3 vb v - dot3 vc v * dot3 ve v = 0
      rw [hdot_av, hdot_cv]
      ring
    have hQall : ∀ w : Space, dot3 va w * dot3 vb w = dot3 vc w * dot3 ve w := by
      intro w
      by_contra hne_w
      have hex : ∃ w' : Space, Qijk p.1 q.1 r.1 w' ≠ 0 :=
        ⟨w, sub_ne_zero.mpr hne_w⟩
      exact hv_Q p.1 q.1 r.1 hex hQv
    rcases quad_eq_quad_imp hcr_pr hcr_pq hQall with ⟨μ, ha_eq, _⟩ | ⟨μ, ha_eq, he_eq⟩
    · have hμ : μ = (p.2 : ℝ) := by
        have h1 : dot3 va v = μ * dot3 ve v := by rw [ha_eq, dot3_smul_left]
        have h2 : (μ - (p.2 : ℝ)) * dot3 ve v = 0 := by linarith
        linarith [(mul_eq_zero.mp h2).resolve_right hdot_ev]
      have hcr0 : cross (K.point q - K.point p) (K.edge q.1) = 0 := by
        rw [hcross_pq_eq, ha_eq, hμ, sub_self]
      rw [hdiff_pq, cross_smul_left] at hcr0
      have hcr_vq : cross v (K.edge q.1) = 0 := (smul_eq_zero.mp hcr0).resolve_left hα_pq
      have hcr_qv : cross (K.edge q.1) v = 0 := by
        apply space_ext
        · have := congrArg (fun x : Space => x 0) hcr_vq
          simp only [cross, mk3_zero, PiLp.zero_apply] at this ⊢; linarith
        · have := congrArg (fun x : Space => x 1) hcr_vq
          simp only [cross, mk3_one, PiLp.zero_apply] at this ⊢; linarith
        · have := congrArg (fun x : Space => x 2) hcr_vq
          simp only [cross, mk3_two, PiLp.zero_apply] at this ⊢; linarith
      obtain ⟨c, hc⟩ := exists_smul_of_cross_eq_zero (polygon_edge_ne_zero K q.1) hcr_qv
      have h0 : dot3 (n2 q.1 q.1) v = 0 := by
        rw [hc, dot3_smul_right, hn2_e q.1 q.1, mul_zero]
      exact hv_n2 q.1 q.1 h0
    · have h1 : cross ve va = -(dot3 ve (K.vertex q.1 - K.vertex p.1)) • K.edge q.1 := by
        dsimp only [va]
        rw [cross_cross_right, dot3_cross_self_right, zero_smul, zero_sub, neg_smul]
      have hdot_ek : dot3 ve (K.edge r.1) = 0 := by
        dsimp only [ve]
        rw [he_eq, dot3_smul_left, dot3_cross_self_right, mul_zero]
      have h2 : cross ve (μ • vc) =
          -(μ * dot3 ve (K.vertex r.1 - K.vertex p.1)) • K.edge r.1 := by
        rw [cross_smul_right]
        dsimp only [vc]
        rw [cross_cross_right, hdot_ek, zero_smul, zero_sub, smul_neg, neg_smul, smul_smul]
      have h3 : (dot3 ve (K.vertex q.1 - K.vertex p.1)) • K.edge q.1 =
          (μ * dot3 ve (K.vertex r.1 - K.vertex p.1)) • K.edge r.1 := by
        have h12 : cross ve va = cross ve (μ • vc) := congrArg (cross ve) ha_eq
        rw [h1, h2] at h12
        exact neg_inj.mp (by simpa only [neg_smul] using h12)
      have h4 : (dot3 ve (K.vertex q.1 - K.vertex p.1)) • cross (K.edge q.1) (K.edge r.1) = 0 := by
        have := congrArg (fun x => cross x (K.edge r.1)) h3
        rw [cross_smul_left, cross_smul_left, cross3_self, smul_zero] at this
        exact this
      have hdot_evj : dot3 ve (K.vertex q.1 - K.vertex p.1) = 0 :=
        (smul_eq_zero.mp h4).resolve_right hcr_qr
      have hdot_diff : dot3 ve (K.point q - K.point p) = 0 := by
        have hexp : K.point q - K.point p =
            (K.vertex q.1 - K.vertex p.1) + (q.2 : ℝ) • K.edge q.1 - (p.2 : ℝ) • K.edge p.1 := by
          rw [polygon_point_eq K q, polygon_point_eq K p]
          abel
        rw [hexp, dot3_sub_right, dot3_add_right, dot3_smul_right, dot3_smul_right,
          hdot_evj, dot3_cross_self_right, dot3_cross_self_left]
        ring
      rw [hdiff_pq, dot3_smul_right] at hdot_diff
      exact mul_ne_zero hα_pq hdot_ev hdot_diff
