import OMAStatements.S_mo_391404_c2

open OMA.S_mo_391404_c2 EuclideanGeometry RealInnerProductSpace

private theorem projection_norm (u v : EuclideanSpace ℝ (Fin 3))
    (hu : OnUnitSphere u) (hv : OnUnitSphere v) :
    ‖u - ⟪u, v⟫ • v‖ = Real.sin (sphDist u v) := by
  change ‖u‖ = 1 at hu
  change ‖v‖ = 1 at hv
  have h := abs_real_inner_le_norm u v
  rw [hu, hv, mul_one] at h
  have hc : Real.cos (sphDist u v) = ⟪u, v⟫ :=
    Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2
  have hs : 0 ≤ Real.sin (sphDist u v) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hn := real_inner_self_eq_norm_sq (u - ⟪u, v⟫ • v)
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm v u, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hu, hv] at hn
  have hp := Real.sin_sq_add_cos_sq (sphDist u v)
  rw [hc] at hp
  rw [← real_inner_comm v u] at hn
  apply (sq_eq_sq₀ (norm_nonneg _) hs).mp
  nlinarith only [hn, hp]

private theorem spherical_cosine (u v w : EuclideanSpace ℝ (Fin 3))
    (hu : OnUnitSphere u) (hv : OnUnitSphere v) (hw : OnUnitSphere w) :
    Real.cos (sphDist u w) = Real.cos (sphDist u v) * Real.cos (sphDist v w) +
      Real.sin (sphDist u v) * Real.sin (sphDist v w) * Real.cos (sphAngle u v w) := by
  have hc (x y : EuclideanSpace ℝ (Fin 3)) (hx : OnUnitSphere x) (hy : OnUnitSphere y) :
      Real.cos (sphDist x y) = ⟪x, y⟫ := by
    have h := abs_real_inner_le_norm x y
    change ‖x‖ = 1 at hx
    change ‖y‖ = 1 at hy
    rw [hx, hy, mul_one] at h
    exact Real.cos_arccos (abs_le.mp h).1 (abs_le.mp h).2
  have hd : sphDist w v = sphDist v w := by unfold sphDist; rw [real_inner_comm w v]
  have hv' : ‖v‖ = 1 := hv
  have h : Real.sin (sphDist u v) * Real.sin (sphDist v w) *
      Real.cos (sphAngle u v w) =
        ⟪u - ⟪u, v⟫ • v, w - ⟪w, v⟫ • v⟫ := by
    rw [← projection_norm u v hu hv, ← hd, ← projection_norm w v hw hv]
    unfold sphAngle
    rw [mul_comm _ (Real.cos _)]
    exact InnerProductGeometry.cos_angle_mul_norm_mul_norm _ _ |>.trans (by ring)
  rw [hc u w hu hw, hc u v hu hv, hc v w hv hw, h, inner_sub_left,
    inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hv', real_inner_comm w v]
  ring

private theorem half_angles (a b c d α γ q : ℝ)
    (hα : q = Real.cos a * Real.cos d + Real.sin a * Real.sin d * Real.cos α)
    (hγ : q = Real.cos b * Real.cos c + Real.sin b * Real.sin c * Real.cos γ) :
    let s := (a + b + c + d) / 2
    (Real.sin a * Real.sin d * Real.sin (α / 2) ^ 2 +
      Real.sin b * Real.sin c * Real.cos (γ / 2) ^ 2 =
        Real.sin (s - a) * Real.sin (s - d)) ∧
    (Real.sin b * Real.sin c * Real.sin (γ / 2) ^ 2 +
      Real.sin a * Real.sin d * Real.cos (α / 2) ^ 2 =
        Real.sin (s - b) * Real.sin (s - c)) := by
  dsimp
  have hp (x y : ℝ) : 2 * (Real.sin x * Real.sin y) =
      Real.cos (x - y) - Real.cos (x + y) := by
    rw [Real.cos_sub, Real.cos_add]
    ring
  have hs (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    linarith [Real.sin_sq_add_cos_sq (x / 2)]
  have hc (x : ℝ) : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    simpa only [show 2 * (x / 2) = x by ring] using Real.cos_two_mul (x / 2)
  constructor
  · apply (mul_right_inj' (show (2 : ℝ) ≠ 0 by norm_num)).mp
    rw [hp]
    rw [show (a + b + c + d) / 2 - a - ((a + b + c + d) / 2 - d) = d - a by ring,
      show (a + b + c + d) / 2 - a + ((a + b + c + d) / 2 - d) = b + c by ring,
      Real.cos_sub, Real.cos_add]
    rw [hs α] at hα
    rw [hc γ] at hγ
    linarith [hα, hγ]
  · apply (mul_right_inj' (show (2 : ℝ) ≠ 0 by norm_num)).mp
    rw [hp]
    rw [show (a + b + c + d) / 2 - b - ((a + b + c + d) / 2 - c) = c - b by ring,
      show (a + b + c + d) / 2 - b + ((a + b + c + d) / 2 - c) = a + d by ring,
      Real.cos_sub, Real.cos_add]
    rw [hc α] at hα
    rw [hs γ] at hγ
    linarith [hα, hγ]

private theorem sphere_part (A B C D : EuclideanSpace ℝ (Fin 3))
    (hA : OnUnitSphere A) (hB : OnUnitSphere B) (hC : OnUnitSphere C)
    (hD : OnUnitSphere D) :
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
        Real.sin (s - b) * Real.sin (s - c)) :=
  half_angles (sphDist A B) (sphDist B C) (sphDist C D) (sphDist D A)
    (sphAngle D A B) (sphAngle B C D) (Real.cos (sphDist B D))
    (by
      rw [show sphDist B D = sphDist D B by unfold sphDist; rw [real_inner_comm B D]]
      convert spherical_cosine D A B hD hA hB using 1 <;>
        rw [show sphDist A B = sphDist B A by unfold sphDist; rw [real_inner_comm A B]] <;> ring)
    (spherical_cosine B C D hB hC hD)

theorem OMA.solution : type_of% @OMA.S_mo_391404_c2.main := by
  refine ⟨sphere_part, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B C hA hB hC
    have h : sphDist A A = 0 := by
      unfold sphDist
      rw [real_inner_self_eq_norm_sq, show ‖A‖ = 1 from hA, one_pow, Real.arccos_one]
    simpa [h, mul_comm] using sphere_part A B C A hA hB hC hA
  · intro A B C D hA hB hC hD h
    dsimp
    have h' : sphAngle B C D / 2 = Real.pi / 2 - sphAngle D A B / 2 := by linarith
    obtain ⟨h₁, h₂⟩ := sphere_part A B C D hA hB hC hD
    rw [h', Real.cos_pi_div_two_sub] at h₁
    rw [h', Real.sin_pi_div_two_sub] at h₂
    constructor <;> rw [add_mul] <;> first | exact h₁ | exact h₂ | simpa only [add_comm] using h₂
  · intro A B C D hA hB hC hD
    dsimp
    obtain ⟨h₁, h₂⟩ := sphere_part A B C D hA hB hC hD
    nlinarith [congrArg (fun t => Real.sin (sphDist A B) * Real.sin (sphDist D A) * t)
      (Real.sin_sq_add_cos_sq (sphAngle D A B / 2)),
      congrArg (fun t => Real.sin (sphDist B C) * Real.sin (sphDist C D) * t)
      (Real.sin_sq_add_cos_sq (sphAngle B C D / 2))]
  · intro A B C hA hB hC
    dsimp
    rw [show sphDist A B = sphDist B A by unfold sphDist; rw [real_inner_comm A B]]
    exact spherical_cosine B C A hB hC hA
  · intro A B C D
    have hα := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle D A B
    have hγ := EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle B C D
    rw [dist_comm D B, dist_comm B A] at hα
    rw [dist_comm D C] at hγ
    have hs (x : ℝ) : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    have hc (x : ℝ) : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
      simpa only [show 2 * (x / 2) = x by ring] using Real.cos_two_mul (x / 2)
    constructor
    · rw [hs] at hα
      rw [hc] at hγ
      nlinarith only [hα, hγ]
    · rw [hc] at hα
      rw [hs] at hγ
      nlinarith only [hα, hγ]
