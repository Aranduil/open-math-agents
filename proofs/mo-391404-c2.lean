import OMAStatements.S_mo_391404_c2

namespace OMA.P_mo_391404_c2

open OMA.S_mo_391404_c2 EuclideanGeometry RealInnerProductSpace

private lemma inner_le_one_of_unit {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : OnUnitSphere u) (hv : OnUnitSphere v) : -1 ≤ ⟪u, v⟫ ∧ ⟪u, v⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm u v
  rw [hu, hv, mul_one] at h
  exact abs_le.mp h

private lemma cos_sphDist {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : OnUnitSphere u) (hv : OnUnitSphere v) : Real.cos (sphDist u v) = ⟪u, v⟫ := by
  have ⟨h1, h2⟩ := inner_le_one_of_unit hu hv
  exact Real.cos_arccos h1 h2

private lemma sin_sphDist {u v : EuclideanSpace ℝ (Fin 3)} :
    Real.sin (sphDist u v) = Real.sqrt (1 - ⟪u, v⟫ ^ 2) :=
  Real.sin_arccos ⟪u, v⟫

private lemma sphDist_comm (u v : EuclideanSpace ℝ (Fin 3)) : sphDist u v = sphDist v u := by
  simp only [sphDist, real_inner_comm]

private lemma sphDist_self {u : EuclideanSpace ℝ (Fin 3)} (hu : OnUnitSphere u) :
    sphDist u u = 0 := by
  have h : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  simp only [sphDist, h, Real.arccos_one]

private lemma norm_proj_eq_sin {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : OnUnitSphere u) (hv : OnUnitSphere v) :
    ‖u - ⟪u, v⟫ • v‖ = Real.sin (sphDist u v) := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hsq : ‖u - ⟪u, v⟫ • v‖ ^ 2 = 1 - ⟪u, v⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      huu, hvv, real_inner_comm v u]
    ring
  rw [sin_sphDist, ← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma sph_law_cos {u v w : EuclideanSpace ℝ (Fin 3)}
    (hu : OnUnitSphere u) (hv : OnUnitSphere v) (hw : OnUnitSphere w) :
    Real.cos (sphDist u w) =
      Real.cos (sphDist u v) * Real.cos (sphDist v w) +
      Real.sin (sphDist u v) * Real.sin (sphDist v w) * Real.cos (sphAngle u v w) := by
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  let p := u - ⟪u, v⟫ • v
  let q := w - ⟪w, v⟫ • v
  have hp : ‖p‖ = Real.sin (sphDist u v) := norm_proj_eq_sin hu hv
  have hq : ‖q‖ = Real.sin (sphDist v w) := by
    rw [sphDist_comm v w]; exact norm_proj_eq_sin hw hv
  have hpq_inner : ⟪p, q⟫ = ⟪u, w⟫ - ⟪u, v⟫ * ⟪v, w⟫ := by
    dsimp only [p, q]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hvv, real_inner_comm w v]
    ring
  have hmul : ‖p‖ * ‖q‖ * Real.cos (InnerProductGeometry.angle p q) = ⟪p, q⟫ := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · by_cases hq0 : q = 0
      · simp [hq0]
      · rw [InnerProductGeometry.cos_angle]
        have hnp : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp0
        have hnq : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
        field_simp [hnp, hnq]
  rw [cos_sphDist hu hw, cos_sphDist hu hv, cos_sphDist hv hw, ← hp, ← hq]
  change ⟪u, w⟫ = ⟪u, v⟫ * ⟪v, w⟫ + ‖p‖ * ‖q‖ * Real.cos (InnerProductGeometry.angle p q)
  rw [hmul, hpq_inner]; ring

private lemma sph_quad_identities {A B C D : EuclideanSpace ℝ (Fin 3)}
    (hA : OnUnitSphere A) (hB : OnUnitSphere B) (hC : OnUnitSphere C) (hD : OnUnitSphere D) :
    let a := sphDist A B
    let b := sphDist B C
    let c := sphDist C D
    let d := sphDist D A
    let s := (a + b + c + d) / 2
    let α := sphAngle D A B
    let γ := sphAngle B C D
    (Real.sin a * Real.sin d * Real.sin (α / 2) ^ 2 +
      Real.sin b * Real.sin c * Real.cos (γ / 2) ^ 2 =
        Real.sin (s - a) * Real.sin (s - d)) ∧
    (Real.sin b * Real.sin c * Real.sin (γ / 2) ^ 2 +
      Real.sin a * Real.sin d * Real.cos (α / 2) ^ 2 =
        Real.sin (s - b) * Real.sin (s - c)) := by
  intro a b c d s α γ
  have h1 : Real.cos (sphDist D B) =
      Real.cos d * Real.cos a + Real.sin d * Real.sin a * Real.cos α :=
    sph_law_cos hD hA hB
  have h2 : Real.cos (sphDist D B) =
      Real.cos c * Real.cos b + Real.sin c * Real.sin b * Real.cos γ := by
    rw [sphDist_comm D B]
    have h := sph_law_cos hB hC hD
    linarith
  have hcos_eq :
      Real.cos a * Real.cos d + Real.sin a * Real.sin d * Real.cos α =
      Real.cos b * Real.cos c + Real.sin b * Real.sin c * Real.cos γ := by linarith
  have hsin_sq_α : 2 * Real.sin (α / 2) ^ 2 = 1 - Real.cos α := by
    have := Real.cos_two_mul' (α / 2)
    rw [show 2 * (α / 2) = α by ring] at this
    linarith [Real.sin_sq_add_cos_sq (α / 2)]
  have hcos_sq_α : 2 * Real.cos (α / 2) ^ 2 = 1 + Real.cos α := by
    have := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at this
    linarith
  have hsin_sq_γ : 2 * Real.sin (γ / 2) ^ 2 = 1 - Real.cos γ := by
    have := Real.cos_two_mul' (γ / 2)
    rw [show 2 * (γ / 2) = γ by ring] at this
    linarith [Real.sin_sq_add_cos_sq (γ / 2)]
  have hcos_sq_γ : 2 * Real.cos (γ / 2) ^ 2 = 1 + Real.cos γ := by
    have := Real.cos_two_mul (γ / 2)
    rw [show 2 * (γ / 2) = γ by ring] at this
    linarith
  have hprod1 : 2 * (Real.sin (s - a) * Real.sin (s - d)) =
      Real.cos (a - d) - Real.cos (b + c) := by
    rw [show a - d = (s - d) - (s - a) by dsimp only [s]; ring,
      show b + c = (s - d) + (s - a) by dsimp only [s]; ring,
      Real.cos_sub, Real.cos_add]
    ring
  have hprod2 : 2 * (Real.sin (s - b) * Real.sin (s - c)) =
      Real.cos (b - c) - Real.cos (a + d) := by
    rw [show b - c = (s - c) - (s - b) by dsimp only [s]; ring,
      show a + d = (s - c) + (s - b) by dsimp only [s]; ring,
      Real.cos_sub, Real.cos_add]
    ring
  constructor
  · have h2eq : 2 * (Real.sin a * Real.sin d * Real.sin (α / 2) ^ 2 +
        Real.sin b * Real.sin c * Real.cos (γ / 2) ^ 2) =
        2 * (Real.sin (s - a) * Real.sin (s - d)) := by
      rw [hprod1, Real.cos_sub, Real.cos_add]
      linear_combination Real.sin a * Real.sin d * hsin_sq_α +
        Real.sin b * Real.sin c * hcos_sq_γ - hcos_eq
    linarith
  · have h2eq : 2 * (Real.sin b * Real.sin c * Real.sin (γ / 2) ^ 2 +
        Real.sin a * Real.sin d * Real.cos (α / 2) ^ 2) =
        2 * (Real.sin (s - b) * Real.sin (s - c)) := by
      rw [hprod2, Real.cos_sub, Real.cos_add]
      linear_combination Real.sin b * Real.sin c * hsin_sq_γ +
        Real.sin a * Real.sin d * hcos_sq_α + hcos_eq
    linarith

private lemma planar_quad_identities (A B C D : EuclideanSpace ℝ (Fin 2)) :
    (dist A B * dist D A * Real.sin (∠ D A B / 2) ^ 2 +
      dist B C * dist C D * Real.cos (∠ B C D / 2) ^ 2 =
        ((dist A B + dist B C + dist C D + dist D A) / 2 - dist A B) *
        ((dist A B + dist B C + dist C D + dist D A) / 2 - dist D A)) ∧
    (dist B C * dist C D * Real.sin (∠ B C D / 2) ^ 2 +
      dist A B * dist D A * Real.cos (∠ D A B / 2) ^ 2 =
        ((dist A B + dist B C + dist C D + dist D A) / 2 - dist B C) *
        ((dist A B + dist B C + dist C D + dist D A) / 2 - dist C D)) := by
  have hl1 : dist D B * dist D B =
      dist D A * dist D A + dist A B * dist A B -
      2 * dist D A * dist A B * Real.cos (∠ D A B) :=
    by simpa [dist_comm B A] using EuclideanGeometry.law_cos D A B
  have hl2 : dist B D * dist B D =
      dist B C * dist B C + dist C D * dist C D -
      2 * dist B C * dist C D * Real.cos (∠ B C D) :=
    by simpa [dist_comm D C] using EuclideanGeometry.law_cos B C D
  rw [dist_comm B D] at hl2
  have hcos_eq :
      dist A B ^ 2 + dist D A ^ 2 - 2 * dist A B * dist D A * Real.cos (∠ D A B) =
      dist B C ^ 2 + dist C D ^ 2 - 2 * dist B C * dist C D * Real.cos (∠ B C D) := by
    nlinarith
  have hsin_sq_α : 2 * Real.sin (∠ D A B / 2) ^ 2 = 1 - Real.cos (∠ D A B) := by
    have := Real.cos_two_mul' (∠ D A B / 2)
    rw [show 2 * (∠ D A B / 2) = ∠ D A B by ring] at this
    linarith [Real.sin_sq_add_cos_sq (∠ D A B / 2)]
  have hcos_sq_α : 2 * Real.cos (∠ D A B / 2) ^ 2 = 1 + Real.cos (∠ D A B) := by
    have := Real.cos_two_mul (∠ D A B / 2)
    rw [show 2 * (∠ D A B / 2) = ∠ D A B by ring] at this
    linarith
  have hsin_sq_γ : 2 * Real.sin (∠ B C D / 2) ^ 2 = 1 - Real.cos (∠ B C D) := by
    have := Real.cos_two_mul' (∠ B C D / 2)
    rw [show 2 * (∠ B C D / 2) = ∠ B C D by ring] at this
    linarith [Real.sin_sq_add_cos_sq (∠ B C D / 2)]
  have hcos_sq_γ : 2 * Real.cos (∠ B C D / 2) ^ 2 = 1 + Real.cos (∠ B C D) := by
    have := Real.cos_two_mul (∠ B C D / 2)
    rw [show 2 * (∠ B C D / 2) = ∠ B C D by ring] at this
    linarith
  constructor
  · linear_combination (dist A B * dist D A / 2) * hsin_sq_α +
      (dist B C * dist C D / 2) * hcos_sq_γ + hcos_eq / 4
  · linear_combination (dist B C * dist C D / 2) * hsin_sq_γ +
      (dist A B * dist D A / 2) * hcos_sq_α - hcos_eq / 4

end OMA.P_mo_391404_c2

theorem OMA.solution : type_of% @OMA.S_mo_391404_c2.main := by
  refine ⟨fun A B C D hA hB hC hD => OMA.P_mo_391404_c2.sph_quad_identities hA hB hC hD,
    ?_, ?_, ?_, ?_, OMA.P_mo_391404_c2.planar_quad_identities⟩
  · intro A B C hA hB hC
    have ⟨h1, h2⟩ := OMA.P_mo_391404_c2.sph_quad_identities hA hB hC hA
    dsimp only at h1 h2 ⊢
    rw [OMA.P_mo_391404_c2.sphDist_self hA] at h1 h2
    simp only [Real.sin_zero, mul_zero, zero_mul, zero_add, add_zero, sub_zero] at h1 h2
    exact ⟨by linear_combination h1, h2⟩
  · intro A B C D hA hB hC hD hsum
    have ⟨h1, h2⟩ := OMA.P_mo_391404_c2.sph_quad_identities hA hB hC hD
    dsimp only at h1 h2 ⊢
    have hγ : OMA.S_mo_391404_c2.sphAngle B C D / 2 =
        Real.pi / 2 - OMA.S_mo_391404_c2.sphAngle D A B / 2 := by linarith
    rw [hγ, Real.cos_pi_div_two_sub] at h1
    rw [hγ, Real.sin_pi_div_two_sub] at h2
    constructor <;> linarith
  · intro A B C D hA hB hC hD
    have ⟨h1, h2⟩ := OMA.P_mo_391404_c2.sph_quad_identities hA hB hC hD
    dsimp only at h1 h2 ⊢
    have ha := Real.sin_sq_add_cos_sq (OMA.S_mo_391404_c2.sphAngle D A B / 2)
    have hg := Real.sin_sq_add_cos_sq (OMA.S_mo_391404_c2.sphAngle B C D / 2)
    linear_combination h1 + h2 -
      Real.sin (OMA.S_mo_391404_c2.sphDist A B) * Real.sin (OMA.S_mo_391404_c2.sphDist D A) * ha -
      Real.sin (OMA.S_mo_391404_c2.sphDist B C) * Real.sin (OMA.S_mo_391404_c2.sphDist C D) * hg
  · intro A B C hA hB hC
    have ⟨h1, h2⟩ := OMA.P_mo_391404_c2.sph_quad_identities hA hB hC hA
    dsimp only at h1 h2 ⊢
    rw [OMA.P_mo_391404_c2.sphDist_self hA] at h1 h2
    simp only [Real.sin_zero, mul_zero, zero_mul, zero_add, add_zero, sub_zero] at h1 h2
    set a := OMA.S_mo_391404_c2.sphDist A B
    set b := OMA.S_mo_391404_c2.sphDist B C
    set c := OMA.S_mo_391404_c2.sphDist C A
    set s := (a + b + c) / 2
    set γ := OMA.S_mo_391404_c2.sphAngle B C A
    have hcosγ : Real.cos γ = Real.cos (γ / 2) ^ 2 - Real.sin (γ / 2) ^ 2 := by
      have := Real.cos_two_mul (γ / 2)
      rw [show 2 * (γ / 2) = γ by ring] at this
      linarith [Real.sin_sq_add_cos_sq (γ / 2)]
    have hdiff : 2 * (Real.sin s * Real.sin (s - a) - Real.sin (s - b) * Real.sin (s - c)) =
        2 * (Real.cos a - Real.cos b * Real.cos c) := by
      have hp1 : 2 * (Real.sin s * Real.sin (s - a)) = Real.cos a - Real.cos (b + c) := by
        rw [show a = s - (s - a) by ring, show b + c = s + (s - a) by ring,
          Real.cos_sub, Real.cos_add]; ring
      have hp2 : 2 * (Real.sin (s - b) * Real.sin (s - c)) =
          Real.cos (b - c) - Real.cos a := by
        rw [show b - c = (s - c) - (s - b) by ring, show a = (s - c) + (s - b) by ring,
          Real.cos_sub, Real.cos_add]; ring
      rw [mul_sub, hp1, hp2, Real.cos_sub, Real.cos_add]; ring
    linear_combination -Real.sin b * Real.sin c * hcosγ - h1 + h2 - hdiff / 2
