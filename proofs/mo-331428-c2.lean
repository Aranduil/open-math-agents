import OMAStatements.S_mo_331428_c2

namespace OMA.P_mo_331428_c2
open Polynomial OMA.S_mo_331428_c2

/-- Positive resultant (or equal linear coefficients): one substitution diagonalizes both factors. -/
lemma rep_of_res (P : ℝ[X]) (a p₁ q₁ p₂ q₂ : ℝ)
    (hP : P = C a * (X ^ 2 + C p₁ * X + C q₁) * (X ^ 2 + C p₂ * X + C q₂))
    (h : p₂ ≠ p₁ → 0 < (q₂ - q₁) ^ 2 - (p₂ - p₁) * (p₁ * q₂ - p₂ * q₁)) :
    ReducesToEvenForm P := by
  by_cases hp : p₂ = p₁
  · refine ⟨1, -p₂ / 2, 0, a * (q₁ - p₂ ^ 2 / 4), a, q₂ - p₂ ^ 2 / 4, 1, by simp, fun t _ => ?_⟩
    simp [hP, hp]
    ring
  have hA := sub_ne_zero.2 hp
  have hw := Real.sq_sqrt (h hp).le
  have hw0 := Real.sqrt_pos.2 (h hp)
  generalize √_ = w at hw hw0
  obtain ⟨r, hr⟩ : ∃ r, (p₂ - p₁) * r = q₁ - q₂ - w := ⟨_, mul_div_cancel₀ _ hA⟩
  obtain ⟨s, hs⟩ : ∃ s, (p₂ - p₁) * s = q₁ - q₂ + w := ⟨_, mul_div_cancel₀ _ hA⟩
  have h1 : 2 * (r * s) + p₁ * (r + s) + 2 * q₁ = 0 := by grind
  have h2 : 2 * (r * s) + p₂ * (r + s) + 2 * q₂ = 0 := by linear_combination h1 + hr + hs
  refine ⟨s, r, 1, a * (r ^ 2 + p₁ * r + q₁), a * (s ^ 2 + p₁ * s + q₁),
    r ^ 2 + p₂ * r + q₂, s ^ 2 + p₂ * s + q₂, by grind, fun t ht => ?_⟩
  simp [hP] at ht ⊢
  field_simp
  grind

/-- A non-real root of the first factor. -/
lemma rep_of_neg (P : ℝ[X]) (a p₁ q₁ p₂ q₂ : ℝ)
    (hP : P = C a * (X ^ 2 + C p₁ * X + C q₁) * (X ^ 2 + C p₂ * X + C q₂))
    (h : p₁ ^ 2 - 4 * q₁ < 0) : ReducesToEvenForm P :=
  rep_of_res P a p₁ q₁ p₂ q₂ hP fun hp => by
    nlinarith [mul_pos (sq_pos_iff.2 (sub_ne_zero.2 hp)) (sub_pos.2 h),
      sq_nonneg (2 * (q₂ - q₁) - p₁ * (p₂ - p₁))]

lemma rep_real (P : ℝ[X]) (a x₁ x₂ x₃ x₄ : ℝ) (ha : a ≠ 0)
    (hP : P = C a * (X - C x₁) * (X - C x₂) * (X - C x₃) * (X - C x₄))
    (hm : ∀ r : ℝ, P.rootMultiplicity r ≠ 3) : ReducesToEvenForm P := by
  by_contra hn
  have H : ∀ y₁ y₂ y₃ y₄ : ℝ, P = C a * (X - C y₁) * (X - C y₂) * (X - C y₃) * (X - C y₄) →
      (y₁ - y₃) * (y₁ - y₄) * (y₂ - y₃) * (y₂ - y₄) ≤ 0 := fun y₁ y₂ y₃ y₄ h =>
    not_lt.1 fun h' => hn <| rep_of_res P a (-(y₁ + y₂)) (y₁ * y₂) (-(y₃ + y₄)) (y₃ * y₄)
      (by simp [h]; ring) fun _ => by linarith
  have h1 := H _ _ _ _ hP
  have h2 := H x₁ x₃ x₂ x₄ (by rw [hP]; ring)
  have h3 := H x₁ x₄ x₂ x₃ (by rw [hP]; ring)
  have k1 : (x₁ - x₃) * (x₂ - x₄) = 0 :=
    mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _))
  have k2 : (x₁ - x₂) * (x₃ - x₄) = 0 :=
    mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _))
  have m1 := hm x₁
  have m2 := hm x₂
  simp [hP, rootMultiplicity_mul, rootMultiplicity_X_sub_C, ha, X_sub_C_ne_zero] at m1 m2 k1 k2
  obtain ⟨rfl, rfl, rfl⟩ : x₂ = x₁ ∧ x₃ = x₁ ∧ x₄ = x₁ := by grind
  exact hn ⟨1, x₄, 0, 0, a, 0, 1, by simp, fun t _ => by simp [hP]; ring⟩

lemma split_quad (p q : ℝ) (h : 0 ≤ p ^ 2 - 4 * q) :
    ∃ u v : ℝ, X ^ 2 + C p * X + C q = (X - C u) * (X - C v) := by
  refine ⟨(-p + √(p ^ 2 - 4 * q)) / 2, (-p - √(p ^ 2 - 4 * q)) / 2, Polynomial.funext fun x => ?_⟩
  simp
  linear_combination Real.sq_sqrt h / 4

/-- Comparing the odd coefficients of an even quartic with a triple linear factor. -/
lemma odd_part (A B E F γ K L M N : ℝ) (h : A * F - B * E ≠ 0)
    (H : ∀ t : ℝ, γ * t + 1 ≠ 0 →
      (A * t + B) ^ 3 * (E * t + F) = (K + L * t ^ 2) * (M + N * t ^ 2)) : False := by
  have Z : (C γ * X + 1) * ((C A * X + C B) ^ 3 * (C E * X + C F) -
      (C K + C L * X ^ 2) * (C M + C N * X ^ 2)) = 0 := Polynomial.funext fun t => by
    by_cases ht : γ * t + 1 = 0
    · simp [ht]
    · simp [H t ht]
  replace Z := (mul_eq_zero.1 Z).resolve_left fun h => by simpa using congrArg (eval 0) h
  have e := fun t => congrArg (eval t) Z
  simp at e
  have c3 : A ^ 2 * (A * F + 3 * B * E) = 0 := by linarith [e 1, e (-1), e 2, e (-2)]
  have c1 : B ^ 2 * (3 * A * F + B * E) = 0 := by linarith [e 1, e (-1), e 2, e (-2)]
  grind

/-- A root of multiplicity exactly three is an obstruction. -/
lemma no_rep (P : ℝ[X]) (hd : P.natDegree = 4) (r : ℝ) (hr : P.rootMultiplicity r = 3) :
    ¬ ReducesToEvenForm P := by
  rintro ⟨α, β, γ, M₁, N₁, M₂, N₂, hdet, H⟩
  obtain ⟨Q, hQ, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P
    (by rintro rfl; simp at hd) r
  rw [hr] at hQ
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hnd
  simp [hQ, natDegree_mul, X_sub_C_ne_zero, hQ0] at hd
  obtain ⟨c, d, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (p := Q) (by omega)
  simp [dvd_iff_isRoot] at hnd
  refine odd_part (α - r * γ) (β - r) (c * α + d * γ) (c * β + d) γ M₁ N₁ M₂ N₂ ?_ fun t ht => ?_
  · convert mul_ne_zero hdet hnd using 1
    ring
  · have h := H t ht
    rw [hQ, eq_div_iff (pow_ne_zero 4 ht)] at h
    rw [← h]
    simp
    field_simp
    ring

end OMA.P_mo_331428_c2

open Polynomial OMA.S_mo_331428_c2 OMA.P_mo_331428_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_331428_c2.main := by
  intro P a p₁ q₁ p₂ q₂ ha hP
  refine ⟨fun h r hr => no_rep P (by rw [hP]; compute_degree!) r hr h, fun hm => ?_⟩
  by_cases h1 : p₁ ^ 2 - 4 * q₁ < 0
  · exact rep_of_neg P a p₁ q₁ p₂ q₂ hP h1
  by_cases h2 : p₂ ^ 2 - 4 * q₂ < 0
  · exact rep_of_neg P a p₂ q₂ p₁ q₁ (by rw [hP]; ring) h2
  obtain ⟨u, v, huv⟩ := split_quad p₁ q₁ (not_lt.1 h1)
  obtain ⟨u', v', huv'⟩ := split_quad p₂ q₂ (not_lt.1 h2)
  exact rep_real P a u v u' v' ha (by rw [hP, huv, huv']; ring) hm
