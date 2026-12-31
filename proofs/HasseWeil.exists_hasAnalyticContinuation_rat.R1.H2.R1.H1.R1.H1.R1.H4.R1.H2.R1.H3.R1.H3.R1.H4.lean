import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_EllipticCurve_FifteenA1.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_FifteenA1_deltaPairHom.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_FifteenA1_secondDescentInput.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_FifteenA1_selmerBound.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_Affine_Point_addGroup_fg_of_finiteIndex.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_FifteenA1_coords_of_equation.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/af658bc47f21c0f2f713a92847a9f3bccf35f0c9/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/e6524b3a8a7b65f04e19523f27eac589a5af4b4d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H1.R1.H3.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/6e4518cb921b0c4cdef1d97e7f9c66ca1f1d3318/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H2.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/23823dd411f02df519f4264c9035d5069683ada7/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H3.lean
-- Source: https://github.com/drdedge/open-math-agents/blob/a9507475e20f1826c85bc4b96b424154c6ae142d/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H1.R1.H4.R1.H3.R1.H3.R1.H4.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/244c5f674fb8dd409f90f8647a5e5e488ba245c3/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R3.H3.R1.H2.R1.H3.R1.lean#L29-L97
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_card_dvd_card_reduction_of_nsmul_eq_zero.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_exists_addEquiv_point_variableChange.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_fifteenIsogenyJ_of_hauptmodul_memberships.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ModularCurve_psiFifteen_birational_identity.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_modThreeOrFiveIrreducible.lean

-- Adapted from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Licensed under Apache-2.0.

-- Point addition argument adapted from Fermat's Last Theorem in Lean 4,
-- copyright 2026 Anthropic, PBC. Apache-2.0.
-- Specialised to dilations with zero translation and shear.

namespace X15Card

open WeierstrassCurve
open scoped WithZero Classical

namespace NodeScale

section
variable {K : Type} [Field K]

private def model (E : WeierstrassCurve K) (a : K) : WeierstrassCurve K :=
  ⟨a * E.a₁, a ^ 2 * E.a₂, a ^ 3 * E.a₃, a ^ 4 * E.a₄, a ^ 6 * E.a₆⟩

private lemma on_model {E : WeierstrassCurve K} {a x y : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0)
    (h : E.toAffine.Nonsingular x y) :
    (model E a).toAffine.Nonsingular (a ^ 2 * x) (a ^ 3 * y) := by
  have hc : model E a = (⟨(Units.mk0 a ha)⁻¹, 0, 0, 0⟩ : VariableChange K) • E := by
    simp [model, variableChange_def]
  have hd' : (model E a).Δ ≠ 0 := by
    rw [hc, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) hd
  apply (Affine.equation_iff_nonsingular_of_Δ_ne_zero hd').mp
  have he := (Affine.equation_iff x y).mp h.1
  simp only [Affine.equation_iff, model, toAffine]
  linear_combination a ^ 6 * he

private lemma neg_y (E : WeierstrassCurve K) (a x y : K) :
    (model E a).toAffine.negY (a ^ 2 * x) (a ^ 3 * y) = a ^ 3 * E.toAffine.negY x y := by
  simp only [Affine.negY, model, toAffine]
  ring

private lemma ratio {u : K} (hu : u ≠ 0) (a x y : K) :
    u * (a * x) / (u * y) = a * (x / y) := by
  rw [mul_div_mul_left _ _ hu, mul_div_assoc]

variable [DecidableEq K]

private lemma slope (E : WeierstrassCurve K) {a : K} (ha : a ≠ 0) (x z y w : K) :
    (model E a).toAffine.slope (a ^ 2 * x) (a ^ 2 * z) (a ^ 3 * y) (a ^ 3 * w) =
      a * E.toAffine.slope x z y w := by
  simp only [Affine.slope, neg_y, mul_right_inj' (pow_ne_zero 2 ha),
    mul_right_inj' (pow_ne_zero 3 ha)]
  split_ifs
  · rw [mul_zero]
  · rw [← mul_sub, ← ratio (pow_ne_zero 3 ha) a]
    congr 1
    simp only [model, toAffine]
    ring
  · rw [← mul_sub, ← mul_sub, ← ratio (pow_ne_zero 2 ha) a]
    congr 1
    ring

private def liftPoint {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    E.toAffine.Point → (model E a).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ (on_model hd ha h)

private noncomputable def liftHom {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    E.toAffine.Point →+ (model E a).toAffine.Point where
  toFun := liftPoint hd ha
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, w, g⟩)
    · rfl
    · rfl
    · rfl
    · by_cases hxy : x = z ∧ y = E.toAffine.negY z w
      · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [liftPoint, Affine.Point.zero_def]
        exact (Affine.Point.add_of_Y_eq (congrArg (a ^ 2 * ·) hxy.1)
          (by rw [neg_y, hxy.2])).symm
      · have hxy' : ¬(a ^ 2 * x = a ^ 2 * z ∧ a ^ 3 * y =
            (model E a).toAffine.negY (a ^ 2 * z) (a ^ 3 * w)) := by
          simpa only [neg_y, mul_right_inj' (pow_ne_zero 2 ha),
            mul_right_inj' (pow_ne_zero 3 ha)] using hxy
        rw [Affine.Point.add_some hxy]
        simp only [liftPoint]
        rw [Affine.Point.add_some hxy', Affine.Point.some.injEq, slope E ha]
        simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, model, toAffine]
        constructor <;> ring

private lemma injective {E : WeierstrassCurve K} {a : K} (hd : E.Δ ≠ 0) (ha : a ≠ 0) :
    Function.Injective (liftHom hd ha) := by
  change Function.Injective (liftPoint hd ha)
  rintro (_ | ⟨x, y, h⟩) (_ | ⟨z, w, g⟩) he
  · rfl
  · cases he
  · cases he
  · simpa only [liftPoint, Affine.Point.some.injEq, mul_right_inj' (pow_ne_zero 2 ha),
      mul_right_inj' (pow_ne_zero 3 ha)] using he
end

section
variable {K : Type} [Field K]

-- Outside the integral chart the leading monomials must have equal value.
private lemma bounds (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (hl : ∀ t ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v t ≤ 1)
    {x y : K} (h : E.toAffine.Nonsingular x y) :
    (v x ≤ 1 ∧ v y ≤ 1) ∨ (1 < v x ∧ v x < v y ∧ v y ^ 2 = v x ^ 3) := by
  have h₁ : v (E.a₁ * x) ≤ v x := by
    rw [v.map_mul]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₂ : v (E.a₂ * x ^ 2) ≤ v x ^ 2 := by
    rw [v.map_mul, v.map_pow]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₄ : v (E.a₄ * x) ≤ v x := by
    rw [v.map_mul]
    exact mul_le_of_le_one_left zero_le (hl _ (by simp))
  have h₆ : v E.a₆ ≤ 1 := hl _ (by simp)
  let m := E.a₁ * x + E.a₃
  let r := E.a₂ * x ^ 2 + E.a₄ * x + E.a₆
  have he : y ^ 2 + m * y = x ^ 3 + r := by
    unfold m r
    rw [add_mul, ← add_assoc, ← add_assoc (x ^ 3), ← add_assoc (x ^ 3)]
    exact (Affine.equation_iff x y).mp h.1
  have hm : v m ≤ max (v x) 1 :=
    v.map_add_le (h₁.trans (le_max_left _ _)) ((hl E.a₃ (by simp)).trans (le_max_right _ _))
  have hbig (hy : max (v x) 1 < v y) : v (x ^ 3 + r) = v y ^ 2 := by
    have ht : v (m * y) < v (y ^ 2) := by
      rw [v.map_mul, v.map_pow, pow_two]
      exact mul_lt_mul_of_pos_right (hm.trans_lt hy) (lt_of_le_of_lt zero_le hy)
    rw [← he, v.map_add_eq_of_lt_left ht, v.map_pow]
  rcases le_or_gt (v x) 1 with hx | hx
  · left
    refine ⟨hx, le_of_not_gt fun hy => ?_⟩
    have hr : v (x ^ 3 + r) ≤ 1 := by
      refine v.map_add_le ?_ (v.map_add_le
        (v.map_add_le (h₂.trans (pow_le_one₀ zero_le hx)) (h₄.trans hx)) h₆)
      rw [v.map_pow]
      exact pow_le_one₀ zero_le hx
    rw [hbig (by rwa [max_eq_right hx])] at hr
    exact (one_lt_pow₀ hy (by decide : (2 : ℕ) ≠ 0)).not_ge hr
  · have h2 : v x < v x ^ 2 := lt_self_pow₀ hx (by decide)
    have h3 : v x ^ 2 < v x ^ 3 := pow_lt_pow_right₀ hx (by decide)
    have hr : v (x ^ 3 + r) = v x ^ 3 := by
      have ht : v r < v (x ^ 3) := by
        rw [v.map_pow]
        exact v.map_add_lt (v.map_add_lt (h₂.trans_lt h3) (h₄.trans_lt (h2.trans h3)))
          (h₆.trans_lt (hx.trans (h2.trans h3)))
      rw [v.map_add_eq_of_lt_left ht, v.map_pow]
    rw [max_eq_left hx.le] at hm hbig
    have hy : v x < v y := by
      by_contra! hy
      have hw : v (y ^ 2 + m * y) ≤ v x ^ 2 := by
        apply v.map_add_le
        · rw [v.map_pow]
          exact pow_le_pow_left₀ zero_le hy _
        · rw [v.map_mul, pow_two]
          exact mul_le_mul hm hy zero_le zero_le
      rw [he, hr] at hw
      exact h3.not_ge hw
    exact .inr ⟨hx, hy, (hbig hy).symm.trans hr⟩

private def size (v : Valuation K ℤᵐ⁰) {E : Affine K} : E.Point → ℤᵐ⁰
  | .zero => 0
  | .some x _ _ => v x

private lemma small (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (hl : ∀ t ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v t ≤ 1)
    {a : K} (ha : v a < 1) :
    ∀ t ∈ ({(model E a).a₁, (model E a).a₂, (model E a).a₃,
             (model E a).a₄, (model E a).a₆} : Set K), v t < 1 := by
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · simp only [model, v.map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le ha (hl _ (by simp))
  all_goals
    simp only [model, v.map_mul, v.map_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (pow_lt_one₀ zero_le ha (by decide))
      (hl _ (by simp))
end

private theorem scale (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
    (E : WeierstrassCurve K)
    (hl : ∀ x ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v x ≤ 1)
    (hd : E.Δ ≠ 0) (V : Type) [AddCommGroup V] [Finite V]
    (T : V →+ E.toAffine.Point) (ht : Function.Injective T)
    (hb : ¬ ∀ (i : V) (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) :
    ∃ (D : WeierstrassCurve K) (U : V →+ D.toAffine.Point),
      Function.Injective U ∧
      (∀ x ∈ ({D.a₁, D.a₂, D.a₃, D.a₄, D.a₆} : Set K), v x < 1) ∧
      (∀ (i : V) (x y : K) (h : D.toAffine.Nonsingular x y),
        U i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) ∧
      ∃ (i : V) (x y : K) (h : D.toAffine.Nonsingular x y),
        U i = .some x y h ∧ v x = 1 := by
  letI : Fintype V := Fintype.ofFinite V
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => size v (T j)) Finset.univ_nonempty
  have hmax : 1 < size v (T i) := by
    by_contra! hle
    apply hb
    intro j x y h he
    have hx := (hi j (Finset.mem_univ j)).trans hle
    rw [he] at hx
    exact (bounds v E hl h).resolve_right fun hh => hh.1.not_ge hx
  cases he : T i with
  | zero =>
    rw [he] at hmax
    exact False.elim (hmax.not_ge zero_le_one)
  | some x y h =>
    rw [he] at hmax
    change 1 < v x at hmax
    obtain ⟨_, hxy, hy⟩ := (bounds v E hl h).resolve_left fun hh => hmax.not_ge hh.1
    have hx0 := zero_lt_one.trans hmax
    have hy0 := hx0.trans hxy
    let a := x / y
    have ha : a ≠ 0 := div_ne_zero (v.ne_zero_iff.mp hx0.ne') (v.ne_zero_iff.mp hy0.ne')
    have hva : v a < 1 := by
      rw [show a = x / y from rfl, v.map_div]
      exact (div_lt_one₀ hy0).mpr hxy
    have hu : v a ^ 2 * v x = 1 := by
      rw [show a = x / y from rfl, v.map_div, div_pow, hy, div_mul_eq_mul_div₀, ← pow_succ]
      exact div_self_eq_one₀.mpr (pow_ne_zero 3 hx0.ne')
    have hs := small v E hl hva
    refine ⟨model E a, (liftHom hd ha).comp T, (injective hd ha).comp ht, hs, ?_, ?_⟩
    · intro j z w g hj
      apply (bounds v (model E a) (fun t ht' => (hs t ht').le) g).resolve_right
      intro hz
      apply hz.1.not_ge
      change liftPoint hd ha (T j) = .some z w g at hj
      have hj' := hi j (Finset.mem_univ j)
      rw [he] at hj'
      cases hp : T j with
      | zero =>
        rw [hp] at hj
        cases hj
      | some r s f =>
        rw [hp] at hj hj'
        simp only [liftPoint, Affine.Point.some.injEq] at hj
        rw [← hj.1, v.map_mul, v.map_pow]
        exact (mul_le_mul_of_nonneg_left hj' zero_le).trans hu.le
    · refine ⟨i, a ^ 2 * x, a ^ 3 * y, on_model hd ha h, ?_, ?_⟩
      · change liftPoint hd ha (T i) = _
        simp only [he, liftPoint]
      · rw [v.map_mul, v.map_pow, hu]

end NodeScale

namespace NodeCusp

open WeierstrassCurve

private def cusp (k : Type) [Field k] : Affine k := ⟨0, 0, 0, 0, 0⟩

section
variable {k : Type} [Field k]

private lemma parametrise {x y : k} (h : (cusp k).Nonsingular x y) :
    ∃ r : k, r ≠ 0 ∧ x = r ^ 2 ∧ y = r ^ 3 := by
  have he : y ^ 2 = x ^ 3 := by
    simpa [cusp] using (Affine.equation_iff x y).mp h.1
  have hx : x ≠ 0 := by
    rintro rfl
    have hy : y = 0 := by simpa using he
    subst y
    simp [cusp] at h
  have hr : (y / x) ^ 2 = x := by
    rw [div_pow, he, show x ^ 3 = x * x ^ 2 by ring,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)]
  refine ⟨y / x, ?_, hr.symm, ?_⟩
  · intro e
    apply hx
    rw [← hr, e, zero_pow (by decide)]
  · rw [pow_succ, hr, mul_div_cancel₀ y hx]

private lemma power_ratio {r : k} (hr : r ≠ 0) : r ^ 2 / r ^ 3 = 1 / r := by
  rw [div_eq_div_iff (pow_ne_zero 3 hr) hr, one_mul, ← pow_succ]

-- If the line has slope m, its third intersection has parameter m - r - s.
private lemma sum_parameter {r s m : k} (hr : r ≠ 0) (hs : s ≠ 0)
    (hm : m * (r + s) = r ^ 2 + r * s + s ^ 2) :
    (cusp k).addX (r ^ 2) (s ^ 2) m / (cusp k).addY (r ^ 2) (s ^ 2) (r ^ 3) m =
      r ^ 2 / r ^ 3 + s ^ 2 / s ^ 3 := by
  let p := r + s - m
  have hps : p * (r + s) = r * s := by
    unfold p
    linear_combination -hm
  have hp : p ≠ 0 := by
    intro e
    rw [e, zero_mul] at hps
    exact mul_ne_zero hr hs hps.symm
  have hx : (cusp k).addX (r ^ 2) (s ^ 2) m = p ^ 2 := by
    simp only [p, cusp, Affine.addX]
    linear_combination 2 * hm
  have hy : (cusp k).addY (r ^ 2) (s ^ 2) (r ^ 3) m = p ^ 3 := by
    simp only [p, cusp, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX]
    linear_combination (2 * r + s - 3 * m) * hm
  rw [hx, hy, power_ratio hp, power_ratio hr, power_ratio hs, one_div_add_one_div hr hs,
    div_eq_div_iff hp (mul_ne_zero hr hs), one_mul, mul_comm (r + s), hps]

variable [DecidableEq k]

private lemma slope_relation {r s : k} (hr : r ≠ 0)
    (h : ¬ (r ^ 2 = s ^ 2 ∧ r ^ 3 = (cusp k).negY (s ^ 2) (s ^ 3))) :
    (cusp k).slope (r ^ 2) (s ^ 2) (r ^ 3) (s ^ 3) * (r + s) =
      r ^ 2 + r * s + s ^ 2 := by
  by_cases hx : r ^ 2 = s ^ 2
  · have hy : r ^ 3 ≠ (cusp k).negY (s ^ 2) (s ^ 3) := fun e => h ⟨hx, e⟩
    have hrs : r = s := by
      apply (sq_eq_sq_iff_eq_or_eq_neg.mp hx).resolve_right
      intro e
      apply hy
      rw [e]
      simp only [Affine.negY, cusp]
      ring
    subst s
    have ht : (cusp k).slope (r ^ 2) (r ^ 2) (r ^ 3) (r ^ 3) *
        (r ^ 3 - (cusp k).negY (r ^ 2) (r ^ 3)) = 3 * (r ^ 2) ^ 2 := by
      rw [Affine.slope_of_Y_ne rfl hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
      simp [cusp]
    apply mul_left_cancel₀ (pow_ne_zero 2 hr)
    simp only [Affine.negY, cusp] at ht ⊢
    linear_combination ht
  · have hc : (cusp k).slope (r ^ 2) (s ^ 2) (r ^ 3) (s ^ 3) *
        (r ^ 2 - s ^ 2) = r ^ 3 - s ^ 3 := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    have hne : r ≠ s := fun e => hx (congrArg (· ^ 2) e)
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination hc

private def coordinate : (cusp k).Point → k
  | .zero => 0
  | .some x y _ => x / y

end

private noncomputable def chart (k : Type) [Field k] [DecidableEq k] : (cusp k).Point →+ k where
  toFun := coordinate
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x, y, a⟩) (_ | ⟨z, w, b⟩)
    · exact (zero_add (0 : k)).symm
    · exact (zero_add (z / w)).symm
    · exact (add_zero (x / y)).symm
    · by_cases h : x = z ∧ y = (cusp k).negY z w
      · rw [Affine.Point.add_of_Y_eq h.1 h.2]
        change 0 = x / y + z / w
        rw [h.1, h.2]
        simp [cusp, div_neg]
      · obtain ⟨r, hr, rfl, rfl⟩ := parametrise a
        obtain ⟨s, hs, rfl, rfl⟩ := parametrise b
        rw [Affine.Point.add_some h]
        exact sum_parameter hr hs (slope_relation hr h)

private theorem trivial_torsion (k : Type) [Field k] [DecidableEq k] (l : ℕ) (hl : (l : k) ≠ 0) :
    let E : WeierstrassCurve k := ⟨0, 0, 0, 0, 0⟩
    ∀ P : E.toAffine.Point, l • P = 0 → P = 0 := by
  change ∀ P : (cusp k).Point, l • P = 0 → P = 0
  intro P h
  have hm := congrArg (chart k) h
  rw [map_nsmul, map_zero, nsmul_eq_mul] at hm
  have hz := (mul_eq_zero.mp hm).resolve_left hl
  cases P with
  | zero => rfl
  | some x y a =>
    change x / y = 0 at hz
    obtain ⟨r, hr, rfl, rfl⟩ := parametrise a
    exact (div_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 3 hr) hz).elim

end NodeCusp

namespace IntegralSubgroup

open Polynomial WeierstrassCurve

private def Chord {F : Type} [CommRing F] (E : Affine F) (x z y w m : F) : Prop :=
  m * (x - z) = y - w ∧
  m * (y + w + E.a₁ * z + E.a₃) =
    x ^ 2 + x * z + z ^ 2 + E.a₂ * (x + z) + E.a₄ - E.a₁ * y

section Field
variable {F : Type} [Field F] [DecidableEq F] {E : Affine F} {x z y w : F}

private lemma chord_of_slope (a : E.Nonsingular x y) (b : E.Nonsingular z w)
    (h : ¬ (x = z ∧ y = E.negY z w)) : Chord E x z y w (E.slope x z y w) := by
  by_cases hx : x = z
  · have hy : y ≠ E.negY z w := fun e => h ⟨hx,e⟩
    have he := Affine.Y_eq_of_Y_ne a.1 b.1 hx hy
    subst z w
    rw [Affine.slope_of_Y_ne rfl hy]
    refine ⟨by ring, ?_⟩
    rw [show y + y + E.a₁ * x + E.a₃ = y - E.negY x y by rw [Affine.negY]; ring,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
    ring
  · have hm : E.slope x z y w * (x - z) = y - w := by
      rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    refine ⟨hm, mul_left_cancel₀ (sub_ne_zero.mpr hx) ?_⟩
    have ha := (Affine.equation_iff ..).mp a.1
    have hb := (Affine.equation_iff ..).mp b.1
    linear_combination (y + w + E.a₁ * z + E.a₃) * hm + ha - hb

private lemma slope_of_chord (a : E.Nonsingular x y) {m : F} (h : Chord E x z y w m) :
    ¬ (x = z ∧ y = E.negY z w) ∧ E.slope x z y w = m := by
  obtain ⟨h₁,h₂⟩ := h
  by_cases hx : x = z
  · subst z
    rw [sub_self, mul_zero, eq_comm, sub_eq_zero] at h₁
    subst w
    have hy : y ≠ E.negY x y := by
      intro e
      have hx' := ((Affine.nonsingular_iff ..).mp a).2.resolve_right (not_not.mpr e)
      apply hx'
      rw [Affine.negY] at e
      linear_combination h₂ - m * e
    refine ⟨fun k => hy k.2, ?_⟩
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_iff (sub_ne_zero.mpr hy), Affine.negY]
    linear_combination -h₂
  · exact ⟨fun k => hx k.1, by
      rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
      exact h₁.symm⟩

end Field

variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable {R : Subring K} {φ : R →+* L} {W : Affine R}

private lemma chord_specialises {x z y w m : R}
    (h : Chord (W.map R.subtype) x z y w m) :
    Chord (W.map φ) (φ x) (φ z) (φ y) (φ w) (φ m) := by
  have hr : Chord W x z y w m := by
    constructor
    · apply R.subtype_injective
      simp only [map_mul, map_sub]
      exact h.1
    · apply R.subtype_injective
      simp only [map_mul, map_add, map_sub, map_pow]
      exact h.2
  constructor
  · simpa only [map_mul, map_sub] using congrArg φ hr.1
  · have hφ := congrArg φ hr.2
    simp only [map_mul, map_sub, map_add, map_pow] at hφ
    exact hφ

private lemma slope_mem (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (x z : R) (m : K) (hs : (W.map R.subtype).addX x z m ∈ R) : m ∈ R := by
  let b : R := W.a₂ + x + z + ⟨_, hs⟩
  apply hi
  refine ⟨X ^ 2 + C W.a₁ * X - C b, by monicity!, ?_⟩
  change aeval m (X ^ 2 + C W.a₁ * X - C b) = 0
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C]
  change m ^ 2 + (W.a₁ : K) * m - ((W.a₂ : K) + x + z +
    (m ^ 2 + (W.a₁ : K) * m - (W.a₂ : K) - x - z)) = 0
  ring

private def Red (W : Affine R) (φ : R →+* L)
    (P : (W.map R.subtype).Point) (Q : (W.map φ).Point) : Prop :=
  (P = 0 ∧ Q = 0) ∨
    ∃ (x y : R) (a : (W.map R.subtype).Nonsingular x y) (b : (W.map φ).Nonsingular (φ x) (φ y)),
      P = Affine.Point.some _ _ a ∧ Q = Affine.Point.some _ _ b

private lemma red_unique {P : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P Q') : Q = Q' := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩ <;>
    rcases h' with ⟨e,rfl⟩ | ⟨x',y',a',b',e,rfl⟩
  · rfl
  · cases e
  · cases e
  · rw [Affine.Point.some.injEq] at e
    have hx : x = x' := Subtype.ext e.1
    have hy : y = y' := Subtype.ext e.2
    subst x' y'
    rfl

private lemma red_of_values {x y : K} {z w : L}
    {a : (W.map R.subtype).Nonsingular x y} {b : (W.map φ).Nonsingular z w}
    (r s : R) (hx : x = r) (hy : y = s) (hz : z = φ r) (hw : w = φ s) :
    Red W φ (Affine.Point.some _ _ a) (Affine.Point.some _ _ b) := by
  subst x y z w
  exact Or.inr ⟨r,s,a,b,rfl,rfl⟩

set_option maxHeartbeats 380000 in
private lemma red_add (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    {P P' : (W.map R.subtype).Point} {Q Q' : (W.map φ).Point}
    (h : Red W φ P Q) (h' : Red W φ P' Q')
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      P + P' = Affine.Point.some _ _ a → x ∈ R) :
    Red W φ (P + P') (Q + Q') := by
  rcases h with ⟨rfl,rfl⟩ | ⟨x,y,a,b,rfl,rfl⟩
  · simpa only [zero_add] using h'
  rcases h' with ⟨rfl,rfl⟩ | ⟨z,w,c,d,rfl,rfl⟩
  · rw [add_zero, add_zero]
    exact Or.inr ⟨x,y,a,b,rfl,rfl⟩
  by_cases hv : (x : K) = z ∧ (y : K) = (W.map R.subtype).negY z w
  · have hx : x = z := Subtype.ext hv.1
    have hy : y = W.negY z w := by
      apply R.subtype_injective
      rw [← Affine.map_negY]
      exact hv.2
    exact Or.inl ⟨Affine.Point.add_of_Y_eq hv.1 hv.2,
      Affine.Point.add_of_Y_eq (congrArg φ hx) (by rw [hy, Affine.map_negY])⟩
  let m : K := (W.map R.subtype).slope x z y w
  have hm : m ∈ R := slope_mem hi x z m (W := W) (hc _ _ _ (Affine.Point.add_some hv))
  let r : R := ⟨m,hm⟩
  have ht : Chord (W.map R.subtype) x z y w r := chord_of_slope a c hv
  obtain ⟨hv',he⟩ := slope_of_chord b (chord_specialises (φ := φ) (m := r) ht)
  rw [Affine.Point.add_some hv, Affine.Point.add_some hv']
  apply red_of_values (W.addX x z r) (W.addY x z y r)
  · exact Affine.map_addX (W' := W) R.subtype x z r
  · exact Affine.map_addY (W' := W) R.subtype x y z r
  · rw [he, Affine.map_addX]
  · rw [he, Affine.map_addY]

private lemma red_neg {P : (W.map R.subtype).Point} {Q : (W.map φ).Point}
    (h : Red W φ P Q) : Red W φ (-P) (-Q) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, y, a, b, rfl, rfl⟩
  · exact Or.inl ⟨neg_zero, neg_zero⟩
  rw [Affine.Point.neg_some, Affine.Point.neg_some]
  exact red_of_values x (W.negY x y) rfl (Affine.map_negY (W' := W) R.subtype x y)
    rfl (Affine.map_negY (W' := W) φ x y)

private theorem smooth_group {V : Type} [AddCommGroup V]
    (W : Affine R) (φ : R →+* L)
    (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (T : V →+ (W.map R.subtype).Point) (ht : Function.Injective T)
    (hc : ∀ i : V, ∀ x y : K, ∀ a : (W.map R.subtype).Nonsingular x y,
      T i = Affine.Point.some _ _ a → x ∈ R ∧ y ∈ R) :
    ∃ (U : AddSubgroup V) (r : U →+ (W.map φ).Point), Function.Injective r ∧
      ∀ i ∉ U, ∀ (x y : R) (a : (W.map R.subtype).Nonsingular x y),
        T i = Affine.Point.some _ _ a → ¬ (W.map φ).Nonsingular (φ x) (φ y) := by
  have hsum {i j : V} {P Q : (W.map φ).Point}
      (hp : Red W φ (T i) P) (hq : Red W φ (T j) Q) :
      Red W φ (T (i + j)) (P + Q) := by
    rw [map_add]
    refine red_add hi hp hq ?_
    intro x y a he
    exact (hc (i+j) x y a (by rw [map_add, he])).1
  let U : AddSubgroup V :=
    { carrier := {i | ∃ Q, Red W φ (T i) Q}
      zero_mem' := ⟨0,Or.inl ⟨map_zero T,rfl⟩⟩
      add_mem' := by
        rintro i j ⟨P,hp⟩ ⟨Q,hq⟩
        exact ⟨P+Q, hsum hp hq⟩
      neg_mem' := by
        rintro i ⟨P,hp⟩
        exact ⟨-P, by rw [map_neg]; exact red_neg hp⟩ }
  have hred (i : U) : ∃ Q, Red W φ (T i.val) Q := i.property
  choose f hf using hred
  let r : U →+ (W.map φ).Point :=
    { toFun := f
      map_zero' := red_unique (hf 0) (Or.inl ⟨map_zero T,rfl⟩)
      map_add' := fun i j => red_unique (hf (i+j)) (hsum (hf i) (hf j)) }
  refine ⟨U, r, ?_, ?_⟩
  · apply (injective_iff_map_eq_zero r).mpr
    intro i e
    rcases hf i with ⟨h,_⟩ | ⟨_,_,_,_,_,h⟩
    · exact Subtype.ext (ht (h.trans (map_zero T).symm))
    · change f i = 0 at e
      rw [h] at e
      cases e
  · intro i hi x y a he b
    exact hi ⟨Affine.Point.some _ _ b, Or.inr ⟨x,y,a,b,he,rfl⟩⟩

end IntegralSubgroup

open IntegralSubgroup

/-- On the cuspidal equation a singular affine point has zero abscissa. -/
private lemma cusp_zero {k : Type} [Field k] (x y : k)
    (he : (⟨0,0,0,0,0⟩ : WeierstrassCurve k).toAffine.Equation x y)
    (hs : ¬ (⟨0,0,0,0,0⟩ : WeierstrassCurve k).toAffine.Nonsingular x y) :
    x = 0 := by
  have hy : 2*y = 0 := by
    by_contra h
    apply hs
    apply (Affine.nonsingular_iff' ..).mpr
    exact ⟨he, Or.inr (by simpa using h)⟩
  have hx : 3*x^2 = 0 := by
    by_contra h
    apply hs
    apply (Affine.nonsingular_iff' ..).mpr
    exact ⟨he, Or.inl (by simpa using h)⟩
  have h := (Affine.equation_iff ..).mp he
  simp at h
  apply (pow_eq_zero_iff three_ne_zero).mp
  linear_combination x * hx - y * hy + 2 * h

set_option maxHeartbeats 550000 in
private theorem cusp_bound :
    ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (v : Valuation K ℤᵐ⁰)
      (E : WeierstrassCurve K),
    (∀ x ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v x ≤ 1) →
    ∀ l : ℕ, v (l : K) = 1 →
    ∀ (V : Type) [AddCommGroup V], (∀ i : V, l • i = 0) →
    ∀ T : V →+ E.toAffine.Point, Function.Injective T →
    (∀ (i : V) (x y : K) (h : E.toAffine.Nonsingular x y),
      T i = .some x y h → v x ≤ 1 ∧ v y ≤ 1) →
    (∀ x ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v x < 1) →
      ∀ (i : V) (x y : K) (h : E.toAffine.Nonsingular x y),
        T i = .some x y h → v x ≠ 1 := by
  intro K _ _ _ v E hE
  let O := v.valuationSubring
  let R := O.toSubring
  let k := IsLocalRing.ResidueField O
  let φ : R →+* k := IsLocalRing.residue O
  letI : DecidableEq k := Classical.decEq k
  have hz (x : R) : φ x = 0 ↔ v x < 1 :=
    (IsLocalRing.residue_eq_zero_iff (R := O) x).trans (Valuation.mem_maximalIdeal_iff (v := v))
  have hi (t : K) (ht : _root_.IsIntegral R t) : t ∈ R := by
    have h : _root_.IsIntegral O t := ht
    obtain ⟨x, he⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    rw [← he]
    exact x.property
  let W : WeierstrassCurve R :=
    ⟨⟨E.a₁, hE _ (by simp)⟩, ⟨E.a₂, hE _ (by simp)⟩, ⟨E.a₃, hE _ (by simp)⟩,
      ⟨E.a₄, hE _ (by simp)⟩, ⟨E.a₆, hE _ (by simp)⟩⟩
  have e : E = W.map R.subtype := rfl
  rw [e]
  intro l hl V _ hV T ht hc
  have hl' : (l : k) ≠ 0 := by
    rw [← map_natCast φ, ne_eq, hz, Subring.coe_natCast]
    exact hl.not_lt
  let D := W.map φ
  obtain ⟨U,r,hr,ho⟩ := smooth_group W.toAffine φ hi T ht hc
  have eqn (x y : R) (h : (W.map R.subtype).toAffine.Nonsingular x y) :
      D.toAffine.Equation (φ x) (φ y) := by
    have hg : W.toAffine.Equation x y :=
      (W.toAffine.map_equation R.subtype_injective x y).mp h.1
    exact hg.map φ
  intro hsmall i x y h he hx
  have heD : D = (⟨0,0,0,0,0⟩ : WeierstrassCurve k) := by
    ext <;> apply (hz _).mpr <;> apply hsmall <;> simp
  have hnot : i ∉ U := by
    intro hmem
    let j : U := ⟨i,hmem⟩
    have htriv : ∀ P : D.toAffine.Point, l • P = 0 → P = 0 := by
      rw [heD]
      exact NodeCusp.trivial_torsion k l hl'
    have hj' : l • j = 0 := Subtype.ext (hV j.val)
    have hjr : l • r j = 0 := by rw [← map_nsmul, hj', map_zero]
    have hj : j = 0 := hr ((htriv _ hjr).trans (map_zero r).symm)
    have h0 : i = 0 := congrArg Subtype.val hj
    rw [h0, map_zero] at he
    cases he
  obtain ⟨a,b⟩ := hc i x y h he
  let X : R := ⟨x,a⟩
  let Y : R := ⟨y,b⟩
  have hn : ¬ D.toAffine.Nonsingular (φ X) (φ Y) := ho i hnot X Y h he
  have hEq := eqn X Y h
  rw [heD] at hn hEq
  exact hx.not_lt ((hz X).mp (cusp_zero _ _ hEq hn))

-- Only one cyclic subgroup at a time needs to be finite.
set_option maxHeartbeats 380000 in
private theorem integral_torsion {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (v : Valuation K ℤᵐ⁰) (E : WeierstrassCurve K)
    (hc : ∀ t ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set K), v t ≤ 1) (hd : E.Δ ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (hunit : v (n : K) = 1)
    (H : AddSubgroup E.toAffine.Point) (hH : ∀ P ∈ H, n • P = 0)
    (x y : K) (h : E.toAffine.Nonsingular x y) (hp : Affine.Point.some x y h ∈ H) :
    v x ≤ 1 ∧ v y ≤ 1 := by
  let P : E.toAffine.Point := .some x y h
  let S := AddSubgroup.zmultiples P
  have hs : S ≤ H := AddSubgroup.zmultiples_le.mpr hp
  have hf : IsOfFinAddOrder P :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, Nat.pos_of_ne_zero hn, hH P hp⟩
  haveI : Finite S := hf.finite_zmultiples.to_subtype
  have hkill (i : S) : n • i = 0 := Subtype.ext (hH i.val (hs i.property))
  by_contra hbad
  have hnot : ¬ ∀ (i : S) (z w : K) (a : E.toAffine.Nonsingular z w),
      S.subtype i = .some z w a → v z ≤ 1 ∧ v w ≤ 1 := by
    intro hall
    exact hbad (hall ⟨P, AddSubgroup.mem_zmultiples P⟩ x y h rfl)
  have hinj : Function.Injective S.subtype := fun _ _ eq => Subtype.ext eq
  obtain ⟨D,T,ht,hsmall,hint,i,z,w,a,he,hz⟩ :=
    NodeScale.scale K v E hc hd S S.subtype hinj hnot
  exact cusp_bound K v D (fun t h => (hsmall t h).le) n hunit S hkill T ht hint
    hsmall i z w a he hz

set_option maxHeartbeats 500000 in
private theorem reduce_card {K k : Type} [Field K] [DecidableEq K] [Field k] [DecidableEq k]
    (R : Subring K) (φ : R →+* k) (hi : ∀ t : K, _root_.IsIntegral R t → t ∈ R)
    (W : WeierstrassCurve R) (hd : (W.map φ).Δ ≠ 0)
    (H : AddSubgroup (W.map R.subtype).toAffine.Point)
    (hc : ∀ x y : K, ∀ a : (W.map R.subtype).toAffine.Nonsingular x y,
      Affine.Point.some x y a ∈ H → x ∈ R ∧ y ∈ R) :
    Nat.card H ∣ Nat.card (W.map φ).toAffine.Point := by
  have ht : Function.Injective H.subtype := fun _ _ h => Subtype.ext h
  have hcoords (i : H) (x y : K) (a : (W.map R.subtype).toAffine.Nonsingular x y)
      (he : H.subtype i = .some x y a) : x ∈ R ∧ y ∈ R := by
    apply hc x y a
    rw [← he]
    exact i.property
  obtain ⟨U,r,hr,ho⟩ := smooth_group W.toAffine φ hi H.subtype ht hcoords
  have htop : U = ⊤ := by
    apply top_unique
    intro i _
    by_contra hi'
    cases he : H.subtype i with
    | zero =>
      have h0 : i = 0 := ht (he.trans (map_zero H.subtype).symm)
      apply hi'
      rw [h0]
      exact U.zero_mem
    | some x y h =>
      obtain ⟨hx,hy⟩ := hcoords i x y h he
      let X : R := ⟨x,hx⟩
      let Y : R := ⟨y,hy⟩
      have hg : W.toAffine.Equation X Y :=
        (W.toAffine.map_equation R.subtype_injective X Y).mp h.1
      exact ho i hi' X Y h he ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp (hg.map φ))
  have hh := AddSubgroup.card_dvd_of_injective r hr
  rw [htop, AddSubgroup.card_top] at hh
  exact hh

set_option maxHeartbeats 660000 in
private theorem card_integral (W : WeierstrassCurve ℤ) {p n : ℕ} [Fact p.Prime]
    (hd : ¬ (p : ℤ) ∣ W.Δ) (hn : ¬ p ∣ n)
    (H : AddSubgroup (W.map (Int.castRingHom ℚ)).toAffine.Point)
    (hH : ∀ P ∈ H, n • P = 0) :
    Nat.card H ∣ Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  let v := Rat.padicValuation p
  let O := v.valuationSubring
  let R := O.toSubring
  have hden (a : R) : ((a : ℚ).den : ZMod p) ≠ 0 :=
    fun h => (Rat.padicValuation_le_one_iff.mp (show v a ≤ 1 from a.property))
      ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let φ : R →+* ZMod p :=
    { toFun := fun a => ((a : ℚ) : ZMod p)
      map_zero' := Rat.cast_zero
      map_one' := Rat.cast_one
      map_add' := fun a b => Rat.cast_add_of_ne_zero (hden a) (hden b)
      map_mul' := fun a b => Rat.cast_mul_of_ne_zero (hden a) (hden b) }
  have hi (t : ℚ) (ht : _root_.IsIntegral R t) : t ∈ R := by
    have h : _root_.IsIntegral O t := ht
    obtain ⟨x,he⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
    rw [← he]
    exact x.property
  let E := W.map (Int.castRingHom ℚ)
  have hcoeff : ∀ t ∈ ({E.a₁, E.a₂, E.a₃, E.a₄, E.a₆} : Set ℚ), v t ≤ 1 := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact Int.padicValuation_le_one p W.a₁
    · exact Int.padicValuation_le_one p W.a₂
    · exact Int.padicValuation_le_one p W.a₃
    · exact Int.padicValuation_le_one p W.a₄
    · exact Int.padicValuation_le_one p W.a₆
  have hd' : E.Δ ≠ 0 := by
    have hw : W.Δ ≠ 0 := fun h => hd (by rw [h]; exact dvd_zero _)
    unfold E
    rw [map_Δ]
    change (W.Δ : ℚ) ≠ 0
    exact_mod_cast hw
  have hn0 : n ≠ 0 := fun h => hn (by rw [h]; exact dvd_zero _)
  have hunit : v (n : ℚ) = 1 := by
    change Rat.padicValuation p (n : ℚ) = 1
    rw [← Int.cast_natCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff,
      Int.natCast_dvd_natCast]
    exact hn
  have hc := integral_torsion v E hcoeff hd' n hn0 hunit H hH
  let D := W.map (Int.castRingHom R)
  have hD : D.map R.subtype = E := by
    unfold D E
    rw [map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  have hφ : D.map φ = W.map (Int.castRingHom (ZMod p)) := by
    unfold D
    rw [map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  have hgood : (D.map φ).Δ ≠ 0 := by
    rw [hφ, map_Δ]
    exact fun h => hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  rw [← hφ]
  have haux (U : WeierstrassCurve ℚ) (he : D.map R.subtype = U)
      (S : AddSubgroup U.toAffine.Point)
      (hh : ∀ x y (h : U.toAffine.Nonsingular x y),
        Affine.Point.some x y h ∈ S → v x ≤ 1 ∧ v y ≤ 1) :
      Nat.card S ∣ Nat.card (D.map φ).toAffine.Point := by
    subst U
    exact reduce_card R φ hi D hgood S hh
  exact haux E hD H hc

end X15Card

private theorem WeierstrassCurve.card_dvd_card_reduction_of_nsmul_eq_zero
    (W : WeierstrassCurve ℤ) {p : ℕ} (hp : p.Prime) (hΔ : ¬ (p : ℤ) ∣ W.Δ)
    {V : WeierstrassCurve.Affine ℚ} (hV : W.map (Int.castRingHom ℚ) = V)
    {n : ℕ} (hn : ¬ p ∣ n) (H : AddSubgroup V.Point) (hH : ∀ P ∈ H, n • P = 0) :
    Nat.card H ∣ Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  subst V
  haveI : Fact p.Prime := ⟨hp⟩
  exact X15Card.card_integral W hΔ hn H hH

/-!
# The seven affine rational points of the conductor 15 curve

The change of variables (X,Y) = (4x,8y+4x+4) gives a split cubic.
Two-descent writes every rational point as a known torsion point plus a double.
Every point in 4E is therefore divisible in 4E by every power of two.
The diagonal of the addition-and-subtraction map bounds their heights.
Northcott's theorem forces a repetition, and reduction at 7 and 11 bounds the order.
-/

namespace X15

open WeierstrassCurve WeierstrassCurve.Affine

def shortW : WeierstrassCurve.Affine ℚ := ⟨0, 5, 0, -152, -624⟩

@[simp] theorem shortW_a₁ : shortW.a₁ = 0 := rfl
@[simp] theorem shortW_a₂ : shortW.a₂ = 5 := rfl
@[simp] theorem shortW_a₃ : shortW.a₃ = 0 := rfl
@[simp] theorem shortW_a₄ : shortW.a₄ = -152 := rfl
@[simp] theorem shortW_a₆ : shortW.a₆ = -624 := rfl

def IsSqClass (d a : ℚ) : Prop := ∃ c : ℚ, c ≠ 0 ∧ a = d * c ^ 2

def deltaPair : shortW.Point → ℚ × ℚ
  | .zero => (1, 1)
  | .some X _ _ =>
      (if X = 12 then 400 else X - 12, if X = -4 then -144 else X + 4)

@[simp] theorem deltaPair_zero : deltaPair 0 = (1, 1) := rfl

theorem deltaPair_some {X Y : ℚ} (h : shortW.Nonsingular X Y) :
    deltaPair (.some X Y h) =
      (if X = 12 then 400 else X - 12, if X = -4 then -144 else X + 4) := rfl

def V₀ : Finset (ℚ × ℚ) := {(1, 1), (-5, -1), (-1, -1), (5, 1)}

theorem equation_shortW_iff (X Y : ℚ) :
    shortW.Equation X Y ↔ Y ^ 2 = (X - 12) * (X + 4) * (X + 13) := by
  rw [equation_iff]
  simp only [shortW_a₁, shortW_a₂, shortW_a₃, shortW_a₄, shortW_a₆]
  constructor <;> intro h <;> linear_combination h

theorem negY_shortW (X Y : ℚ) : shortW.negY X Y = -Y := by
  simp [WeierstrassCurve.Affine.negY]

theorem nonsingular_genS : shortW.Nonsingular (-8) 20 := by
  rw [nonsingular_iff, equation_iff]
  simp only [shortW_a₁, shortW_a₂, shortW_a₃, shortW_a₄, shortW_a₆]
  norm_num

theorem nonsingular_negGenS : shortW.Nonsingular (-8) (-20) := by
  rw [nonsingular_iff, equation_iff]
  simp only [shortW_a₁, shortW_a₂, shortW_a₃, shortW_a₄, shortW_a₆]
  norm_num

theorem nonsingular_tS : shortW.Nonsingular (-4) 0 := by
  rw [nonsingular_iff, equation_iff]
  simp only [shortW_a₁, shortW_a₂, shortW_a₃, shortW_a₄, shortW_a₆]
  norm_num

theorem nonsingular_twoGenS : shortW.Nonsingular 12 0 := by
  rw [nonsingular_iff, equation_iff]
  simp only [shortW_a₁, shortW_a₂, shortW_a₃, shortW_a₄, shortW_a₆]
  norm_num

theorem nonsingular_thirdTwoTorsion : shortW.Nonsingular (-13) 0 := by
  rw [nonsingular_iff, equation_iff]
  simp only [shortW_a₁, shortW_a₂, shortW_a₃, shortW_a₄, shortW_a₆]
  norm_num

theorem nonsingular_genAddTS : shortW.Nonsingular 32 180 := by
  rw [nonsingular_iff, equation_iff]
  simp only [shortW_a₁, shortW_a₂, shortW_a₃, shortW_a₄, shortW_a₆]
  norm_num

theorem nonsingular_negGenAddTS : shortW.Nonsingular 32 (-180) := by
  rw [nonsingular_iff, equation_iff]
  simp only [shortW_a₁, shortW_a₂, shortW_a₃, shortW_a₄, shortW_a₆]
  norm_num

theorem some_congr {x₁ y₁ x₂ y₂ : ℚ} (h₁ : shortW.Nonsingular x₁ y₁)
    (h₂ : shortW.Nonsingular x₂ y₂) (hx : x₁ = x₂) (hy : y₁ = y₂) :
    Point.some x₁ y₁ h₁ = Point.some x₂ y₂ h₂ := by
  subst hx; subst hy; rfl

def genS : shortW.Point := .some (-8) 20 nonsingular_genS

def tS : shortW.Point := .some (-4) 0 nonsingular_tS

theorem slope_genS_genS : shortW.slope (-8) (-8) 20 20 = -1 := by
  rw [slope_of_Y_ne' (by simp only [shortW_a₁, shortW_a₃]; norm_num)]
  simp only [shortW_a₁, shortW_a₂, shortW_a₃, shortW_a₄]
  norm_num

theorem two_nsmul_genS : 2 • genS = Point.some 12 0 nonsingular_twoGenS := by
  rw [two_nsmul, genS,
    Point.add_self_of_Y_ne (by rw [negY_shortW]; norm_num)]
  refine some_congr _ _ ?_ ?_
  · rw [slope_genS_genS]
    simp only [WeierstrassCurve.Affine.addX, shortW_a₁, shortW_a₂]
    norm_num
  · rw [slope_genS_genS]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortW_a₁, shortW_a₂,
      shortW_a₃]
    norm_num

theorem slope_genS_tS : shortW.slope (-8) (-4) 20 0 = -5 := by
  rw [slope_of_X_ne (by norm_num)]
  norm_num

theorem genS_add_tS : genS + tS = Point.some 32 180 nonsingular_genAddTS := by
  rw [genS, tS, Point.add_of_X_ne (by norm_num)]
  refine some_congr _ _ ?_ ?_
  · rw [slope_genS_tS]
    simp only [WeierstrassCurve.Affine.addX, shortW_a₁, shortW_a₂]
    norm_num
  · rw [slope_genS_tS]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortW_a₁, shortW_a₂,
      shortW_a₃]
    norm_num

theorem slope_twoGenS_tS : shortW.slope 12 (-4) 0 0 = 0 := by
  rw [slope_of_X_ne (by norm_num)]
  norm_num

theorem twoGenS_add_tS :
    Point.some 12 0 nonsingular_twoGenS + tS
      = Point.some (-13) 0 nonsingular_thirdTwoTorsion := by
  rw [tS, Point.add_of_X_ne (by norm_num)]
  refine some_congr _ _ ?_ ?_
  · rw [slope_twoGenS_tS]
    simp only [WeierstrassCurve.Affine.addX, shortW_a₁, shortW_a₂]
    norm_num
  · rw [slope_twoGenS_tS]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, shortW_a₁, shortW_a₂,
      shortW_a₃]
    norm_num

theorem two_nsmul_genS_add_tS :
    2 • genS + tS = Point.some (-13) 0 nonsingular_thirdTwoTorsion := by
  rw [two_nsmul_genS, twoGenS_add_tS]

theorem twoGenS_add_twoGenS :
    Point.some 12 0 nonsingular_twoGenS + Point.some 12 0 nonsingular_twoGenS = 0 :=
  Point.add_of_Y_eq rfl (by rw [negY_shortW]; norm_num)

theorem four_nsmul_genS : 4 • genS = 0 := by
  have h : (4 : ℕ) • genS = 2 • (2 • genS) := by rw [← mul_nsmul']
  rw [h, two_nsmul_genS, two_nsmul]
  exact twoGenS_add_twoGenS

theorem neg_genS : -genS = Point.some (-8) (-20) nonsingular_negGenS := by
  rw [genS, Point.neg_some]
  exact some_congr _ _ rfl (by rw [negY_shortW])

theorem three_nsmul_genS : 3 • genS = Point.some (-8) (-20) nonsingular_negGenS := by
  rw [← neg_genS, eq_neg_iff_add_eq_zero, ← succ_nsmul]
  exact four_nsmul_genS

theorem two_nsmul_tS : 2 • tS = 0 := by
  rw [two_nsmul]
  exact Point.add_of_Y_eq rfl (by rw [negY_shortW]; norm_num)

theorem neg_genS_add_tS : -(genS + tS) = Point.some 32 (-180) nonsingular_negGenAddTS := by
  rw [genS_add_tS, Point.neg_some]
  exact some_congr _ _ rfl (by rw [negY_shortW])

theorem three_nsmul_genS_add_tS :
    3 • genS + tS = Point.some 32 (-180) nonsingular_negGenAddTS := by
  have h3 : 3 • genS = -genS := by rw [three_nsmul_genS, neg_genS]
  have ht : tS = -tS := by rw [eq_neg_iff_add_eq_zero, ← two_nsmul, two_nsmul_tS]
  rw [← neg_genS_add_tS, neg_add, h3, ← ht]

theorem shortW_Δ_ne_zero : shortW.Δ ≠ 0 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, shortW_a₁, shortW_a₂, shortW_a₃, shortW_a₄, shortW_a₆]
  norm_num

theorem nonsingular_of_equation_shortW {X Y : ℚ} (h : shortW.Equation X Y) :
    shortW.Nonsingular X Y :=
  (shortW.equation_iff_nonsingular_of_Δ_ne_zero shortW_Δ_ne_zero).mp h

-- The two square classes are multiplicative under addition.

theorem isSqClass_self (a : ℚ) : IsSqClass a a := ⟨1, one_ne_zero, by ring⟩

theorem isSqClass_symm {d a : ℚ} (_hd : d ≠ 0) (h : IsSqClass d a) : IsSqClass a d := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hc, one_pow, mul_one]

theorem isSqClass_trans {d a b : ℚ} (hab : IsSqClass d a) (hbc : IsSqClass a b) :
    IsSqClass d b := by
  obtain ⟨c₁, hc₁, rfl⟩ := hab
  obtain ⟨c₂, hc₂, rfl⟩ := hbc
  exact ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, by ring⟩

theorem isSqClass_one_mul_self {a : ℚ} (ha : a ≠ 0) : IsSqClass 1 (a * a) :=
  ⟨a, ha, by ring⟩

theorem isSqClass_mul_of_mul₃_eq_sq {a b c s : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * b * c = s ^ 2) : IsSqClass (a * b) c := by
  have hs : s ≠ 0 := by
    rintro rfl
    rw [show (0 : ℚ) ^ 2 = 0 by norm_num] at h
    exact mul_ne_zero (mul_ne_zero ha hb) hc h
  refine ⟨c / s, div_ne_zero hc hs, ?_⟩
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hs)]
  linear_combination -c * h

structure ChordVieta (x₁ x₂ x₃ L M : ℚ) : Prop where
  e₁ : x₁ + x₂ + x₃ = L ^ 2 - 5
  e₂ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -(152 + 2 * L * M)
  e₃ : x₁ * x₂ * x₃ = 624 + M ^ 2

namespace ChordVieta

variable {x₁ x₂ x₃ L M : ℚ}

theorem perm₁ (h : ChordVieta x₁ x₂ x₃ L M) : ChordVieta x₂ x₃ x₁ L M :=
  ⟨by linear_combination h.e₁, by linear_combination h.e₂, by linear_combination h.e₃⟩

theorem perm₂ (h : ChordVieta x₁ x₂ x₃ L M) : ChordVieta x₃ x₁ x₂ L M :=
  h.perm₁.perm₁

theorem prod_sub_twelve (h : ChordVieta x₁ x₂ x₃ L M) :
    (x₁ - 12) * (x₂ - 12) * (x₃ - 12) = (12 * L + M) ^ 2 := by
  linear_combination h.e₃ - 12 * h.e₂ + 144 * h.e₁

theorem prod_add_four (h : ChordVieta x₁ x₂ x₃ L M) :
    (x₁ + 4) * (x₂ + 4) * (x₃ + 4) = (M - 4 * L) ^ 2 := by
  linear_combination h.e₃ + 4 * h.e₂ + 16 * h.e₁

theorem line_vanish_of_twelve (h : ChordVieta x₁ x₂ x₃ L M) (hx₃ : x₃ = 12) :
    12 * L + M = 0 := by
  have h12 := h.prod_sub_twelve
  rw [hx₃] at h12
  exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith [h12])

theorem line_vanish_of_neg_four (h : ChordVieta x₁ x₂ x₃ L M) (hx₃ : x₃ = -4) :
    M - 4 * L = 0 := by
  have h4 := h.prod_add_four
  rw [hx₃] at h4
  exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith [h4])

theorem prod_pair_of_twelve (h : ChordVieta x₁ x₂ x₃ L M) (hx₃ : x₃ = 12) :
    (x₁ - 12) * (x₂ - 12) = 400 := by
  have hLM := h.line_vanish_of_twelve hx₃
  subst hx₃
  linear_combination h.e₂ - 24 * h.e₁ - 2 * L * hLM

theorem prod_pair_of_neg_four (h : ChordVieta x₁ x₂ x₃ L M) (hx₃ : x₃ = -4) :
    (x₁ + 4) * (x₂ + 4) = -144 := by
  have hLM := h.line_vanish_of_neg_four hx₃
  subst hx₃
  linear_combination h.e₂ + 8 * h.e₁ - 2 * L * hLM

end ChordVieta

theorem chordVieta_of_secant {x₁ y₁ x₂ y₂ L M : ℚ} (hE₁ : shortW.Equation x₁ y₁)
    (hE₂ : shortW.Equation x₂ y₂) (hx : x₁ ≠ x₂) (hy₁ : y₁ = L * x₁ + M)
    (hy₂ : y₂ = L * x₂ + M) :
    ChordVieta x₁ x₂ (L ^ 2 - 5 - x₁ - x₂) L M := by
  rw [equation_shortW_iff] at hE₁ hE₂
  subst hy₁; subst hy₂
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  refine ⟨by ring, ?_, ?_⟩
  · refine mul_right_cancel₀ hsub ?_
    linear_combination hE₁ - hE₂
  · refine mul_right_cancel₀ hsub ?_
    linear_combination x₂ * hE₁ - x₁ * hE₂

theorem chordVieta_of_tangent {x₁ y₁ L M : ℚ} (hE₁ : shortW.Equation x₁ y₁)
    (hL : L * (2 * y₁) = 3 * x₁ ^ 2 + 10 * x₁ - 152) (hM : M = y₁ - L * x₁) :
    ChordVieta x₁ x₁ (L ^ 2 - 5 - 2 * x₁) L M := by
  rw [equation_shortW_iff] at hE₁
  subst hM
  exact ⟨by ring, by linear_combination hL, by linear_combination -hE₁ + x₁ * hL⟩

theorem addX_shortW (x₁ x₂ ℓ : ℚ) : shortW.addX x₁ x₂ ℓ = ℓ ^ 2 - 5 - x₁ - x₂ := by
  simp only [addX, shortW_a₁, shortW_a₂]
  ring

theorem slope_tangent_eq {x y : ℚ} (hy : y ≠ shortW.negY x y) :
    shortW.slope x x y y * (2 * y) = 3 * x ^ 2 + 10 * x - 152 := by
  have h2y : y - shortW.negY x y = 2 * y := by rw [negY_shortW]; ring
  have h2y' : (2 : ℚ) * y ≠ 0 := by rw [← h2y]; exact sub_ne_zero.mpr hy
  rw [slope_of_Y_ne rfl hy, h2y, div_mul_cancel₀ _ h2y']
  simp only [shortW_a₁, shortW_a₂, shortW_a₄]
  ring

theorem chordVieta_secant_addX {x₁ y₁ x₂ y₂ : ℚ} (hE₁ : shortW.Equation x₁ y₁)
    (hE₂ : shortW.Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    ChordVieta x₁ x₂ (shortW.addX x₁ x₂ (shortW.slope x₁ x₂ y₁ y₂))
      (shortW.slope x₁ x₂ y₁ y₂) (y₁ - shortW.slope x₁ x₂ y₁ y₂ * x₁) := by
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hy₂ : y₂ = shortW.slope x₁ x₂ y₁ y₂ * x₂ + (y₁ - shortW.slope x₁ x₂ y₁ y₂ * x₁) := by
    rw [slope_of_X_ne hx]
    field_simp
    ring
  rw [addX_shortW]
  exact chordVieta_of_secant hE₁ hE₂ hx (by ring) hy₂

theorem chordVieta_tangent_addX {x₁ y₁ : ℚ} (hE₁ : shortW.Equation x₁ y₁)
    (hy : y₁ ≠ shortW.negY x₁ y₁) :
    ChordVieta x₁ x₁ (shortW.addX x₁ x₁ (shortW.slope x₁ x₁ y₁ y₁))
      (shortW.slope x₁ x₁ y₁ y₁) (y₁ - shortW.slope x₁ x₁ y₁ y₁ * x₁) := by
  rw [addX_shortW, show shortW.slope x₁ x₁ y₁ y₁ ^ 2 - 5 - x₁ - x₁ =
    shortW.slope x₁ x₁ y₁ y₁ ^ 2 - 5 - 2 * x₁ by ring]
  exact chordVieta_of_tangent hE₁ (slope_tangent_eq hy) rfl

theorem chordVieta_of_add {x₁ y₁ x₂ y₂ : ℚ} (h₁ : shortW.Nonsingular x₁ y₁)
    (h₂ : shortW.Nonsingular x₂ y₂) (hxy : ¬(x₁ = x₂ ∧ y₁ = shortW.negY x₂ y₂)) :
    ChordVieta x₁ x₂ (shortW.addX x₁ x₂ (shortW.slope x₁ x₂ y₁ y₂))
      (shortW.slope x₁ x₂ y₁ y₂) (y₁ - shortW.slope x₁ x₂ y₁ y₂ * x₁) := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ shortW.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
    have hy' : y₁ = y₂ := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
    subst hx
    subst hy'
    exact chordVieta_tangent_addX h₁.1 hy
  · exact chordVieta_secant_addX h₁.1 h₂.1 hx

def dFst (X : ℚ) : ℚ := if X = 12 then 400 else X - 12

def dSnd (X : ℚ) : ℚ := if X = -4 then -144 else X + 4

theorem dFst_of_eq {X : ℚ} (h : X = 12) : dFst X = 400 := if_pos h
theorem dFst_of_ne {X : ℚ} (h : X ≠ 12) : dFst X = X - 12 := if_neg h
theorem dSnd_of_eq {X : ℚ} (h : X = -4) : dSnd X = -144 := if_pos h
theorem dSnd_of_ne {X : ℚ} (h : X ≠ -4) : dSnd X = X + 4 := if_neg h

theorem dFst_ne_zero (X : ℚ) : dFst X ≠ 0 := by
  unfold dFst
  split
  · norm_num
  · exact sub_ne_zero.mpr ‹_›

theorem dSnd_ne_zero (X : ℚ) : dSnd X ≠ 0 := by
  unfold dSnd
  split
  · norm_num
  · rename_i hX
    intro h0
    exact hX (by linarith)

theorem deltaPair_some_fst {X Y : ℚ} {h : shortW.Nonsingular X Y} :
    (deltaPair (.some X Y h)).1 = dFst X := rfl

theorem deltaPair_some_snd {X Y : ℚ} {h : shortW.Nonsingular X Y} :
    (deltaPair (.some X Y h)).2 = dSnd X := rfl

theorem deltaPair_zero_fst : (deltaPair (0 : shortW.Point)).1 = 1 := rfl

theorem deltaPair_zero_snd : (deltaPair (0 : shortW.Point)).2 = 1 := rfl

namespace ChordVieta

variable {x₁ x₂ x₃ L M : ℚ}

theorem exists_dFst_prod_eq_sq (h : ChordVieta x₁ x₂ x₃ L M) :
    ∃ s : ℚ, dFst x₁ * dFst x₂ * dFst x₃ = s ^ 2 := by
  by_cases h1 : x₁ = 12 <;> by_cases h2 : x₂ = 12 <;> by_cases h3 : x₃ = 12
  · exact absurd (h.perm₁.prod_pair_of_twelve h1) (by rw [h2]; norm_num)
  · exact absurd (h.perm₁.prod_pair_of_twelve h1) (by rw [h2]; norm_num)
  · exact absurd (h.prod_pair_of_twelve h3) (by rw [h1]; norm_num)
  · rw [dFst_of_eq h1, dFst_of_ne h2, dFst_of_ne h3]
    exact ⟨400, by linear_combination (400 : ℚ) * h.perm₁.prod_pair_of_twelve h1⟩
  · exact absurd (h.prod_pair_of_twelve h3) (by rw [h2]; norm_num)
  · rw [dFst_of_ne h1, dFst_of_eq h2, dFst_of_ne h3]
    exact ⟨400, by linear_combination (400 : ℚ) * h.perm₂.prod_pair_of_twelve h2⟩
  · rw [dFst_of_ne h1, dFst_of_ne h2, dFst_of_eq h3]
    exact ⟨400, by linear_combination (400 : ℚ) * h.prod_pair_of_twelve h3⟩
  · rw [dFst_of_ne h1, dFst_of_ne h2, dFst_of_ne h3]
    exact ⟨12 * L + M, h.prod_sub_twelve⟩

theorem exists_dSnd_prod_eq_sq (h : ChordVieta x₁ x₂ x₃ L M) :
    ∃ s : ℚ, dSnd x₁ * dSnd x₂ * dSnd x₃ = s ^ 2 := by
  by_cases h1 : x₁ = -4 <;> by_cases h2 : x₂ = -4 <;> by_cases h3 : x₃ = -4
  · exact absurd (h.perm₁.prod_pair_of_neg_four h1) (by rw [h2]; norm_num)
  · exact absurd (h.perm₁.prod_pair_of_neg_four h1) (by rw [h2]; norm_num)
  · exact absurd (h.prod_pair_of_neg_four h3) (by rw [h1]; norm_num)
  · rw [dSnd_of_eq h1, dSnd_of_ne h2, dSnd_of_ne h3]
    exact ⟨144, by linear_combination (-144 : ℚ) * h.perm₁.prod_pair_of_neg_four h1⟩
  · exact absurd (h.prod_pair_of_neg_four h3) (by rw [h2]; norm_num)
  · rw [dSnd_of_ne h1, dSnd_of_eq h2, dSnd_of_ne h3]
    exact ⟨144, by linear_combination (-144 : ℚ) * h.perm₂.prod_pair_of_neg_four h2⟩
  · rw [dSnd_of_ne h1, dSnd_of_ne h2, dSnd_of_eq h3]
    exact ⟨144, by linear_combination (-144 : ℚ) * h.prod_pair_of_neg_four h3⟩
  · rw [dSnd_of_ne h1, dSnd_of_ne h2, dSnd_of_ne h3]
    exact ⟨M - 4 * L, h.prod_add_four⟩

theorem isSqClass_dFst (h : ChordVieta x₁ x₂ x₃ L M) :
    IsSqClass (dFst x₁ * dFst x₂) (dFst x₃) := by
  obtain ⟨s, hs⟩ := h.exists_dFst_prod_eq_sq
  exact isSqClass_mul_of_mul₃_eq_sq (dFst_ne_zero x₁) (dFst_ne_zero x₂) (dFst_ne_zero x₃) hs

theorem isSqClass_dSnd (h : ChordVieta x₁ x₂ x₃ L M) :
    IsSqClass (dSnd x₁ * dSnd x₂) (dSnd x₃) := by
  obtain ⟨s, hs⟩ := h.exists_dSnd_prod_eq_sq
  exact isSqClass_mul_of_mul₃_eq_sq (dSnd_ne_zero x₁) (dSnd_ne_zero x₂) (dSnd_ne_zero x₃) hs

end ChordVieta

theorem deltaPairHom (P Q : shortW.Point) :
    IsSqClass ((deltaPair P).1 * (deltaPair Q).1) (deltaPair (P + Q)).1 ∧
      IsSqClass ((deltaPair P).2 * (deltaPair Q).2) (deltaPair (P + Q)).2 := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rw [← Point.zero_def, add_zero]
    rw [deltaPair_zero_fst, deltaPair_zero_snd]
    exact ⟨by rw [one_mul]; exact isSqClass_self _, by rw [one_mul]; exact isSqClass_self _⟩
  · rw [← Point.zero_def, zero_add]
    rw [deltaPair_zero_fst, deltaPair_zero_snd]
    exact ⟨by rw [one_mul]; exact isSqClass_self _, by rw [one_mul]; exact isSqClass_self _⟩
  · rw [← Point.zero_def, add_zero]
    rw [deltaPair_zero_fst, deltaPair_zero_snd]
    exact ⟨by rw [mul_one]; exact isSqClass_self _, by rw [mul_one]; exact isSqClass_self _⟩
  · by_cases hxy : x₁ = x₂ ∧ y₁ = shortW.negY x₂ y₂
    · obtain ⟨rfl, hy⟩ := hxy
      rw [Point.add_of_Y_eq rfl hy]
      rw [deltaPair_zero_fst, deltaPair_zero_snd, deltaPair_some_fst, deltaPair_some_fst,
        deltaPair_some_snd, deltaPair_some_snd]
      exact ⟨isSqClass_symm one_ne_zero (isSqClass_one_mul_self (dFst_ne_zero x₁)),
        isSqClass_symm one_ne_zero (isSqClass_one_mul_self (dSnd_ne_zero x₁))⟩
    · rw [Point.add_some hxy]
      rw [deltaPair_some_fst, deltaPair_some_fst, deltaPair_some_fst,
        deltaPair_some_snd, deltaPair_some_snd, deltaPair_some_snd]
      exact ⟨(chordVieta_of_add h₁ h₂ hxy).isSqClass_dFst,
        (chordVieta_of_add h₁ h₂ hxy).isSqClass_dSnd⟩

-- A point with trivial image in both square classes has a rational half.

theorem factors_ne_zero {X Y : ℚ} (h : shortW.Nonsingular X Y) (hY : Y ≠ 0) :
    X - 12 ≠ 0 ∧ X + 4 ≠ 0 ∧ X + 13 ≠ 0 := by
  have heq : Y ^ 2 = (X - 12) * (X + 4) * (X + 13) := (equation_shortW_iff X Y).mp h.1
  exact ⟨fun h0 => pow_ne_zero 2 hY (by rw [heq, h0]; ring),
    fun h0 => pow_ne_zero 2 hY (by rw [heq, h0]; ring),
    fun h0 => pow_ne_zero 2 hY (by rw [heq, h0]; ring)⟩

theorem two_torsion_abscissa {X : ℚ} (h : shortW.Nonsingular X 0) :
    X = 12 ∨ X = -4 ∨ X = -13 := by
  have heq : (0 : ℚ) ^ 2 = (X - 12) * (X + 4) * (X + 13) := (equation_shortW_iff X 0).mp h.1
  have hzero : (X - 12) * (X + 4) * (X + 13) = 0 := by linear_combination -heq
  rcases mul_eq_zero.mp hzero with h0 | h0
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

theorem not_isSqClass_of_pos_of_neg {d a : ℚ} (hd : 0 < d) (ha : a < 0) : ¬ IsSqClass d a := by
  rintro ⟨c, hc, rfl⟩
  have h2 : (0 : ℚ) < c ^ 2 := by positivity
  nlinarith

section HalfPoint

variable {X u v w : ℚ}

theorem halfPoint_sub_twelve (hu : X - 12 = u ^ 2) :
    X + (u * v + v * w + w * u) - 12 = (u + v) * (u + w) := by
  linear_combination hu

theorem halfPoint_add_four (hv : X + 4 = v ^ 2) :
    X + (u * v + v * w + w * u) + 4 = (v + u) * (v + w) := by
  linear_combination hv

theorem halfPoint_add_thirteen (hw : X + 13 = w ^ 2) :
    X + (u * v + v * w + w * u) + 13 = (w + u) * (w + v) := by
  linear_combination hw

theorem halfPoint_equation (hu : X - 12 = u ^ 2) (hv : X + 4 = v ^ 2) (hw : X + 13 = w ^ 2) :
    shortW.Equation (X + (u * v + v * w + w * u)) ((u + v) * ((v + w) * (w + u))) := by
  rw [equation_shortW_iff, halfPoint_sub_twelve hu, halfPoint_add_four hv,
    halfPoint_add_thirteen hw]
  ring

theorem halfPoint_slope_num (hu : X - 12 = u ^ 2) (hv : X + 4 = v ^ 2) (hw : X + 13 = w ^ 2) :
    3 * (X + (u * v + v * w + w * u)) ^ 2 + 10 * (X + (u * v + v * w + w * u)) - 152 =
      (u + v + w) * (2 * ((u + v) * ((v + w) * (w + u)))) := by
  linear_combination ((v + w) * (2 * u + v + w)) * hu +
    (X + 2 * u * v + 2 * u * w + 2 * v * w + w ^ 2 - 12) * hv +
    (2 * (X + u * v + u * w + v * w - 4)) * hw

theorem halfPoint_addX (hu : X - 12 = u ^ 2) (hv : X + 4 = v ^ 2) (hw : X + 13 = w ^ 2) :
    (u + v + w) ^ 2 - 5 - (X + (u * v + v * w + w * u)) - (X + (u * v + v * w + w * u)) =
      X := by
  linear_combination -hu - hv - hw

theorem halfPoint_Y_ne_zero (hu : X - 12 = u ^ 2) (hv : X + 4 = v ^ 2) (hw : X + 13 = w ^ 2) :
    (u + v) * ((v + w) * (w + u)) ≠ 0 := by
  have h1 : u + v ≠ 0 := fun h0 => by
    have : u ^ 2 = v ^ 2 := by linear_combination (u - v) * h0
    linarith [hu.trans this, hv]
  have h2 : v + w ≠ 0 := fun h0 => by
    have : v ^ 2 = w ^ 2 := by linear_combination (v - w) * h0
    linarith [hv.trans this, hw]
  have h3 : w + u ≠ 0 := fun h0 => by
    have : w ^ 2 = u ^ 2 := by linear_combination (w - u) * h0
    linarith [hw.trans this, hu]
  exact mul_ne_zero h1 (mul_ne_zero h2 h3)

end HalfPoint

theorem exists_two_nsmul_of_sq {X Y u v : ℚ} (h : shortW.Nonsingular X Y)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu : X - 12 = u ^ 2) (hv : X + 4 = v ^ 2) :
    ∃ Q : shortW.Point, Point.some X Y h = 2 • Q := by
  have heq : Y ^ 2 = (X - 12) * (X + 4) * (X + 13) := (equation_shortW_iff X Y).mp h.1
  have huv : u * v ≠ 0 := mul_ne_zero hu0 hv0
  have hw : X + 13 = (Y / (u * v)) ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 huv)]
    linear_combination -heq - ((X + 13) * v ^ 2) * hu - ((X + 13) * (X - 12)) * hv
  set w : ℚ := Y / (u * v) with hw_def
  have hQeq : shortW.Equation (X + (u * v + v * w + w * u))
      ((u + v) * ((v + w) * (w + u))) := halfPoint_equation hu hv hw
  have hQ : shortW.Nonsingular (X + (u * v + v * w + w * u))
      ((u + v) * ((v + w) * (w + u))) := nonsingular_of_equation_shortW hQeq
  have hyQ0 : (u + v) * ((v + w) * (w + u)) ≠ 0 := halfPoint_Y_ne_zero hu hv hw
  have hyne : (u + v) * ((v + w) * (w + u)) ≠
      shortW.negY (X + (u * v + v * w + w * u)) ((u + v) * ((v + w) * (w + u))) := by
    rw [negY_shortW]
    intro hc
    exact hyQ0 (by linarith)
  have h2y : (2 : ℚ) * ((u + v) * ((v + w) * (w + u))) ≠ 0 := mul_ne_zero two_ne_zero hyQ0
  have hslope : shortW.slope (X + (u * v + v * w + w * u)) (X + (u * v + v * w + w * u))
      ((u + v) * ((v + w) * (w + u))) ((u + v) * ((v + w) * (w + u))) = u + v + w :=
    mul_right_cancel₀ h2y ((slope_tangent_eq hyne).trans (halfPoint_slope_num hu hv hw))
  have hXeq : X = shortW.addX (X + (u * v + v * w + w * u)) (X + (u * v + v * w + w * u))
      (shortW.slope (X + (u * v + v * w + w * u)) (X + (u * v + v * w + w * u))
        ((u + v) * ((v + w) * (w + u))) ((u + v) * ((v + w) * (w + u)))) := by
    rw [addX_shortW, hslope, halfPoint_addX hu hv hw]
  have hdup : Point.some _ _ hQ + Point.some _ _ hQ =
      Point.some _ _ (nonsingular_add hQ hQ fun hxy => hyne hxy.right) :=
    Point.add_self_of_Y_ne hyne
  rcases (Point.X_eq_iff (h₁ := h)
      (h₂ := nonsingular_add hQ hQ fun hxy => hyne hxy.right)).mp hXeq with hPQ | hPQ
  · exact ⟨Point.some _ _ hQ, by rw [two_nsmul, hdup]; exact hPQ⟩
  · exact ⟨-Point.some _ _ hQ, by rw [two_nsmul, ← neg_add, hdup]; exact hPQ⟩

theorem secondDescentInput (P : shortW.Point) (h1 : IsSqClass 1 (deltaPair P).1)
    (h2 : IsSqClass 1 (deltaPair P).2) : ∃ Q : shortW.Point, P = 2 • Q := by
  rcases P with _ | ⟨X, Y, h⟩
  · exact ⟨0, by rw [two_nsmul, add_zero]; rfl⟩
  · by_cases hY : Y = 0
    · subst hY
      rcases two_torsion_abscissa h with rfl | rfl | rfl
      · exact ⟨genS, two_nsmul_genS.symm⟩
      · exfalso
        have hd : (deltaPair (Point.some (-4) 0 h)).1 = -16 := by
          rw [deltaPair_some]
          norm_num
        rw [hd] at h1
        exact not_isSqClass_of_pos_of_neg one_pos (by norm_num) h1
      · exfalso
        have hd : (deltaPair (Point.some (-13) 0 h)).1 = -25 := by
          rw [deltaPair_some]
          norm_num
        rw [hd] at h1
        exact not_isSqClass_of_pos_of_neg one_pos (by norm_num) h1
    · obtain ⟨h12, h4, -⟩ := factors_ne_zero h hY
      have hX12 : X ≠ 12 := fun h0 => h12 (by rw [h0]; ring)
      have hX4 : X ≠ -4 := fun h0 => h4 (by rw [h0]; ring)
      have hd1 : (deltaPair (Point.some X Y h)).1 = X - 12 := by
        rw [deltaPair_some, if_neg hX12]
      have hd2 : (deltaPair (Point.some X Y h)).2 = X + 4 := by
        rw [deltaPair_some]
        show (if X = -4 then (-144 : ℚ) else X + 4) = X + 4
        rw [if_neg hX4]
      rw [hd1] at h1
      rw [hd2] at h2
      obtain ⟨u, hu0, hu⟩ := h1
      obtain ⟨v, hv0, hv⟩ := h2
      exact exists_two_nsmul_of_sq h hu0 hv0 (by linear_combination hu)
        (by linear_combination hv)

-- Local obstructions and the finite list of square classes.

theorem isSqClass_third_coordinate {X Y : ℚ} (h : shortW.Nonsingular X Y) (hY : Y ≠ 0) :
    IsSqClass ((X - 12) * (X + 4)) (X + 13) := by
  have heq : Y ^ 2 = (X - 12) * (X + 4) * (X + 13) := (equation_shortW_iff X Y).mp h.1
  obtain ⟨h12, h4, -⟩ := factors_ne_zero h hY
  have hne : (X - 12) * (X + 4) ≠ 0 := mul_ne_zero h12 h4
  refine ⟨Y / ((X - 12) * (X + 4)), div_ne_zero hY hne, ?_⟩
  rw [div_pow, eq_comm, ← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hne)]
  linear_combination (X - 12) * (X + 4) * heq

theorem deltaPair_some_of_ne {X Y : ℚ} (h : shortW.Nonsingular X Y) (hY : Y ≠ 0) :
    deltaPair (.some X Y h) = (X - 12, X + 4) := by
  obtain ⟨h12, h4, _⟩ := factors_ne_zero h hY
  rw [deltaPair_some]
  have hX12 : X ≠ 12 := fun h0 => h12 (by rw [h0]; ring)
  have hX4 : X ≠ -4 := fun h0 => h4 (by rw [h0]; ring)
  rw [if_neg hX12, if_neg hX4]

theorem padicValRat_emod_two_of_isSqClass (p : ℕ) [Fact p.Prime] {d a : ℚ} (hd : d ≠ 0)
    (h : IsSqClass d a) : padicValRat p a % 2 = padicValRat p d % 2 := by
  obtain ⟨c, hc, rfl⟩ := h
  rw [padicValRat.mul hd (pow_ne_zero 2 hc), padicValRat.pow _]
  push_cast
  omega

theorem padicValRat_two_two : padicValRat 2 (2 : ℚ) = 1 := by
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num]
  exact padicValRat.self (by norm_num)

theorem padicValRat_three_three : padicValRat 3 (3 : ℚ) = 1 := by
  rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num]
  exact padicValRat.self (by norm_num)

scoped instance fact_prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩

theorem not_isSqClass_one_two : ¬ IsSqClass 1 2 := by
  intro h
  have h2 := padicValRat_emod_two_of_isSqClass 2 one_ne_zero h
  rw [padicValRat_two_two, padicValRat.one] at h2
  omega

theorem not_isSqClass_one_three : ¬ IsSqClass 1 3 := by
  intro h
  have h2 := padicValRat_emod_two_of_isSqClass 3 one_ne_zero h
  rw [padicValRat_three_three, padicValRat.one] at h2
  omega

theorem not_isSqClass_two_of_isSqClass_one {a : ℚ} (ha : IsSqClass 1 a) : ¬ IsSqClass 2 a :=
  fun h => not_isSqClass_one_two (isSqClass_trans ha (isSqClass_symm (by norm_num) h))

theorem not_isSqClass_three_of_isSqClass_one {a : ℚ} (ha : IsSqClass 1 a) : ¬ IsSqClass 3 a :=
  fun h => not_isSqClass_one_three (isSqClass_trans ha (isSqClass_symm (by norm_num) h))

theorem zmod_nine_key :
    ∀ x y z : ZMod 9, x ^ 2 - 3 * y ^ 2 + 16 * z ^ 2 = 0 →
      3 * x = 0 ∧ 3 * y = 0 ∧ 3 * z = 0 := by
  decide

theorem zmod_five_key₁ :
    ∀ x z w : ZMod 5, 2 * x ^ 2 - 4 * z ^ 2 + 25 * w ^ 2 = 0 → x = 0 ∧ z = 0 := by
  decide

theorem zmod_five_key₂ :
    ∀ x y w : ZMod 5, 50 * x ^ 2 - 2 * y ^ 2 + 16 * w ^ 2 = 0 → y = 0 ∧ w = 0 := by
  decide

theorem zmod_four_key :
    ∀ x y w : ZMod 4, 4 * x ^ 2 - 2 * y ^ 2 - 3 * w ^ 2 = 0 → 2 * y = 0 ∧ 2 * w = 0 := by
  decide

theorem zmod_eight_key :
    ∀ x y w : ZMod 8, x ^ 2 - 2 * y ^ 2 - 3 * w ^ 2 = 0 → 4 * x = 0 := by
  decide

theorem three_dvd_of_zmod_nine {a : ℤ} (h : 3 * (a : ZMod 9) = 0) : (3 : ℤ) ∣ a := by
  have h1 : ((3 * a : ℤ) : ZMod 9) = 0 := by push_cast; linear_combination h
  have h2 : ((9 : ℕ) : ℤ) ∣ 3 * a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mp h1
  have h3 : (3 : ℤ) * 3 ∣ 3 * a := by exact_mod_cast h2
  exact (mul_dvd_mul_iff_left (show (3 : ℤ) ≠ 0 by norm_num)).mp h3

theorem five_dvd_of_zmod_five {a : ℤ} (h : (a : ZMod 5) = 0) : (5 : ℤ) ∣ a := by
  have h2 : ((5 : ℕ) : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h
  exact_mod_cast h2

theorem two_dvd_of_zmod_four {a : ℤ} (h : 2 * (a : ZMod 4) = 0) : (2 : ℤ) ∣ a := by
  have h1 : ((2 * a : ℤ) : ZMod 4) = 0 := by push_cast; linear_combination h
  have h2 : ((4 : ℕ) : ℤ) ∣ 2 * a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h1
  have h3 : (2 : ℤ) * 2 ∣ 2 * a := by exact_mod_cast h2
  exact (mul_dvd_mul_iff_left (show (2 : ℤ) ≠ 0 by norm_num)).mp h3

theorem two_dvd_of_zmod_eight {a : ℤ} (h : 4 * (a : ZMod 8) = 0) : (2 : ℤ) ∣ a := by
  have h1 : ((4 * a : ℤ) : ZMod 8) = 0 := by push_cast; linear_combination h
  have h2 : ((8 : ℕ) : ℤ) ∣ 4 * a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h1
  have h3 : (4 : ℤ) * 2 ∣ 4 * a := by exact_mod_cast h2
  exact (mul_dvd_mul_iff_left (show (4 : ℤ) ≠ 0 by norm_num)).mp h3

theorem hspaceOneThree_int :
    ∀ n : ℕ, ∀ a b c : ℤ, c.natAbs = n → c ≠ 0 → a ^ 2 - 3 * b ^ 2 + 16 * c ^ 2 ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro a b c rfl hc h
    have h9 : (a : ZMod 9) ^ 2 - 3 * (b : ZMod 9) ^ 2 + 16 * (c : ZMod 9) ^ 2 = 0 := by
      have h0 : ((a ^ 2 - 3 * b ^ 2 + 16 * c ^ 2 : ℤ) : ZMod 9) = 0 := by
        rw [h]; norm_num
      push_cast at h0
      linear_combination h0
    obtain ⟨hx, hy, hz⟩ := zmod_nine_key _ _ _ h9
    obtain ⟨a₁, rfl⟩ := three_dvd_of_zmod_nine hx
    obtain ⟨b₁, rfl⟩ := three_dvd_of_zmod_nine hy
    obtain ⟨c₁, rfl⟩ := three_dvd_of_zmod_nine hz
    have h9' : (9 : ℤ) * (a₁ ^ 2 - 3 * b₁ ^ 2 + 16 * c₁ ^ 2) = 0 := by linear_combination h
    have h' : a₁ ^ 2 - 3 * b₁ ^ 2 + 16 * c₁ ^ 2 = 0 :=
      (mul_eq_zero.mp h9').resolve_left (by norm_num)
    have hc₁ : c₁ ≠ 0 := fun h0 => hc (by rw [h0, mul_zero])
    exact ih c₁.natAbs (by omega) a₁ b₁ c₁ rfl hc₁ h'

theorem hspace_one_three_insoluble : ¬ ∃ z₁ z₂ : ℚ, z₁ ^ 2 - 3 * z₂ ^ 2 = -16 := by
  rintro ⟨z₁, z₂, h⟩
  have hd₁ : ((z₁.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z₁.den_nz
  have hd₂ : ((z₂.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z₂.den_nz
  have hn₁ : (z₁.num : ℚ) = z₁ * (z₁.den : ℚ) := (div_eq_iff hd₁).mp (Rat.num_div_den z₁)
  have hn₂ : (z₂.num : ℚ) = z₂ * (z₂.den : ℚ) := (div_eq_iff hd₂).mp (Rat.num_div_den z₂)
  refine hspaceOneThree_int ((z₁.den : ℤ) * (z₂.den : ℤ)).natAbs
    (z₁.num * (z₂.den : ℤ)) (z₂.num * (z₁.den : ℤ)) ((z₁.den : ℤ) * (z₂.den : ℤ)) rfl
    (mul_ne_zero (by exact_mod_cast z₁.den_nz) (by exact_mod_cast z₂.den_nz)) ?_
  have key : (((z₁.num * (z₂.den : ℤ)) ^ 2 - 3 * (z₂.num * (z₁.den : ℤ)) ^ 2
      + 16 * ((z₁.den : ℤ) * (z₂.den : ℤ)) ^ 2 : ℤ) : ℚ) = 0 := by
    push_cast
    rw [hn₁, hn₂]
    linear_combination ((z₁.den : ℚ) * (z₂.den : ℚ)) ^ 2 * h
  exact_mod_cast key

theorem hspaceTwoTwo_int :
    ∀ n : ℕ, ∀ a₁ a₂ a₃ c : ℤ, c.natAbs = n → c ≠ 0 →
      ¬ (2 * a₁ ^ 2 - 2 * a₂ ^ 2 + 16 * c ^ 2 = 0 ∧ 2 * a₁ ^ 2 - 4 * a₃ ^ 2 + 25 * c ^ 2 = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro a₁ a₂ a₃ c rfl hc ⟨h₁, h₂⟩
    have h5A : 2 * (a₁ : ZMod 5) ^ 2 - 4 * (a₃ : ZMod 5) ^ 2 + 25 * (c : ZMod 5) ^ 2 = 0 := by
      have h0 : ((2 * a₁ ^ 2 - 4 * a₃ ^ 2 + 25 * c ^ 2 : ℤ) : ZMod 5) = 0 := by
        rw [h₂]; norm_num
      push_cast at h0
      linear_combination h0
    obtain ⟨hx, hz⟩ := zmod_five_key₁ _ _ _ h5A
    obtain ⟨b₁, rfl⟩ := five_dvd_of_zmod_five hx
    obtain ⟨b₃, rfl⟩ := five_dvd_of_zmod_five hz
    have h5B : 50 * (b₁ : ZMod 5) ^ 2 - 2 * (a₂ : ZMod 5) ^ 2 + 16 * (c : ZMod 5) ^ 2 = 0 := by
      have h0 : ((50 * b₁ ^ 2 - 2 * a₂ ^ 2 + 16 * c ^ 2 : ℤ) : ZMod 5) = 0 := by
        rw [show (50 * b₁ ^ 2 - 2 * a₂ ^ 2 + 16 * c ^ 2 : ℤ)
            = 2 * (5 * b₁) ^ 2 - 2 * a₂ ^ 2 + 16 * c ^ 2 by ring, h₁]
        norm_num
      push_cast at h0
      linear_combination h0
    obtain ⟨hy, hw⟩ := zmod_five_key₂ _ _ _ h5B
    obtain ⟨b₂, rfl⟩ := five_dvd_of_zmod_five hy
    obtain ⟨c₁, rfl⟩ := five_dvd_of_zmod_five hw
    have h₁' : 2 * b₁ ^ 2 - 2 * b₂ ^ 2 + 16 * c₁ ^ 2 = 0 := by
      have h25 : (25 : ℤ) * (2 * b₁ ^ 2 - 2 * b₂ ^ 2 + 16 * c₁ ^ 2) = 0 := by
        linear_combination h₁
      exact (mul_eq_zero.mp h25).resolve_left (by norm_num)
    have h₂' : 2 * b₁ ^ 2 - 4 * b₃ ^ 2 + 25 * c₁ ^ 2 = 0 := by
      have h25 : (25 : ℤ) * (2 * b₁ ^ 2 - 4 * b₃ ^ 2 + 25 * c₁ ^ 2) = 0 := by
        linear_combination h₂
      exact (mul_eq_zero.mp h25).resolve_left (by norm_num)
    have hc₁ : c₁ ≠ 0 := fun h0 => hc (by rw [h0, mul_zero])
    exact ih c₁.natAbs (by omega) b₁ b₂ b₃ c₁ rfl hc₁ ⟨h₁', h₂'⟩

theorem hspace_two_two_insoluble :
    ¬ ∃ z₁ z₂ z₃ : ℚ, 2 * z₁ ^ 2 - 2 * z₂ ^ 2 = -16 ∧ 2 * z₁ ^ 2 - 4 * z₃ ^ 2 = -25 := by
  rintro ⟨z₁, z₂, z₃, h₁, h₂⟩
  have hd₁ : ((z₁.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z₁.den_nz
  have hd₂ : ((z₂.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z₂.den_nz
  have hd₃ : ((z₃.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z₃.den_nz
  have hn₁ : (z₁.num : ℚ) = z₁ * (z₁.den : ℚ) := (div_eq_iff hd₁).mp (Rat.num_div_den z₁)
  have hn₂ : (z₂.num : ℚ) = z₂ * (z₂.den : ℚ) := (div_eq_iff hd₂).mp (Rat.num_div_den z₂)
  have hn₃ : (z₃.num : ℚ) = z₃ * (z₃.den : ℚ) := (div_eq_iff hd₃).mp (Rat.num_div_den z₃)
  set D : ℤ := (z₁.den : ℤ) * (z₂.den : ℤ) * (z₃.den : ℤ) with hD
  have hDne : D ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> exact_mod_cast Rat.den_nz _
  refine hspaceTwoTwo_int D.natAbs
    (z₁.num * ((z₂.den : ℤ) * (z₃.den : ℤ)))
    (z₂.num * ((z₁.den : ℤ) * (z₃.den : ℤ)))
    (z₃.num * ((z₁.den : ℤ) * (z₂.den : ℤ))) D rfl hDne ⟨?_, ?_⟩
  · have key : ((2 * (z₁.num * ((z₂.den : ℤ) * (z₃.den : ℤ))) ^ 2
        - 2 * (z₂.num * ((z₁.den : ℤ) * (z₃.den : ℤ))) ^ 2 + 16 * D ^ 2 : ℤ) : ℚ) = 0 := by
      rw [hD]
      push_cast
      rw [hn₁, hn₂]
      linear_combination ((z₁.den : ℚ) * (z₂.den : ℚ) * (z₃.den : ℚ)) ^ 2 * h₁
    exact_mod_cast key
  · have key : ((2 * (z₁.num * ((z₂.den : ℤ) * (z₃.den : ℤ))) ^ 2
        - 4 * (z₃.num * ((z₁.den : ℤ) * (z₂.den : ℤ))) ^ 2 + 25 * D ^ 2 : ℤ) : ℚ) = 0 := by
      rw [hD]
      push_cast
      rw [hn₁, hn₃]
      linear_combination ((z₁.den : ℚ) * (z₂.den : ℚ) * (z₃.den : ℚ)) ^ 2 * h₂
    exact_mod_cast key

theorem hspaceTwoSix_int :
    ∀ n : ℕ, ∀ a₂ a₃ c : ℤ, c.natAbs = n → c ≠ 0 →
      4 * a₃ ^ 2 - 2 * a₂ ^ 2 - 3 * c ^ 2 ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro a₂ a₃ c rfl hc h
    have h4 : 4 * (a₃ : ZMod 4) ^ 2 - 2 * (a₂ : ZMod 4) ^ 2 - 3 * (c : ZMod 4) ^ 2 = 0 := by
      have h0 : ((4 * a₃ ^ 2 - 2 * a₂ ^ 2 - 3 * c ^ 2 : ℤ) : ZMod 4) = 0 := by
        rw [h]; norm_num
      push_cast at h0
      linear_combination h0
    obtain ⟨hy, hw⟩ := zmod_four_key _ _ _ h4
    obtain ⟨b₂, rfl⟩ := two_dvd_of_zmod_four hy
    obtain ⟨c₁, rfl⟩ := two_dvd_of_zmod_four hw
    have hq : a₃ ^ 2 - 2 * b₂ ^ 2 - 3 * c₁ ^ 2 = 0 := by
      have h4' : (4 : ℤ) * (a₃ ^ 2 - 2 * b₂ ^ 2 - 3 * c₁ ^ 2) = 0 := by linear_combination h
      exact (mul_eq_zero.mp h4').resolve_left (by norm_num)
    have h8 : (a₃ : ZMod 8) ^ 2 - 2 * (b₂ : ZMod 8) ^ 2 - 3 * (c₁ : ZMod 8) ^ 2 = 0 := by
      have h0 : ((a₃ ^ 2 - 2 * b₂ ^ 2 - 3 * c₁ ^ 2 : ℤ) : ZMod 8) = 0 := by
        rw [hq]; norm_num
      push_cast at h0
      linear_combination h0
    obtain ⟨b₃, rfl⟩ := two_dvd_of_zmod_eight (zmod_eight_key _ _ _ h8)
    have h' : 4 * b₃ ^ 2 - 2 * b₂ ^ 2 - 3 * c₁ ^ 2 = 0 := by
      have h4'' : (4 : ℤ) * (4 * b₃ ^ 2 - 2 * b₂ ^ 2 - 3 * c₁ ^ 2) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h4'').resolve_left (by norm_num)
    have hc₁ : c₁ ≠ 0 := fun h0 => hc (by rw [h0, mul_zero])
    exact ih c₁.natAbs (by omega) b₂ b₃ c₁ rfl hc₁ h'

theorem hspace_two_six_insoluble : ¬ ∃ z₂ z₃ : ℚ, 12 * z₃ ^ 2 - 6 * z₂ ^ 2 = 9 := by
  rintro ⟨z₂, z₃, h⟩
  have h3 : 4 * z₃ ^ 2 - 2 * z₂ ^ 2 = 3 := by linarith
  have hd₂ : ((z₂.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z₂.den_nz
  have hd₃ : ((z₃.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z₃.den_nz
  have hn₂ : (z₂.num : ℚ) = z₂ * (z₂.den : ℚ) := (div_eq_iff hd₂).mp (Rat.num_div_den z₂)
  have hn₃ : (z₃.num : ℚ) = z₃ * (z₃.den : ℚ) := (div_eq_iff hd₃).mp (Rat.num_div_den z₃)
  refine hspaceTwoSix_int ((z₂.den : ℤ) * (z₃.den : ℤ)).natAbs
    (z₂.num * (z₃.den : ℤ)) (z₃.num * (z₂.den : ℤ)) ((z₂.den : ℤ) * (z₃.den : ℤ)) rfl
    (mul_ne_zero (by exact_mod_cast z₂.den_nz) (by exact_mod_cast z₃.den_nz)) ?_
  have key : ((4 * (z₃.num * (z₂.den : ℤ)) ^ 2 - 2 * (z₂.num * (z₃.den : ℤ)) ^ 2
      - 3 * ((z₂.den : ℤ) * (z₃.den : ℤ)) ^ 2 : ℤ) : ℚ) = 0 := by
    push_cast
    rw [hn₂, hn₃]
    linear_combination ((z₂.den : ℚ) * (z₃.den : ℚ)) ^ 2 * h3
  exact_mod_cast key

theorem isSqClass_one_fourHundred : IsSqClass 1 (400 : ℚ) := ⟨20, by norm_num, by norm_num⟩

theorem isSqClass_one_sixteen : IsSqClass 1 (16 : ℚ) := ⟨4, by norm_num, by norm_num⟩

theorem exists_witnesses {d₁ d₂ : ℚ} {X Y : ℚ} (h : shortW.Nonsingular X Y) (hY : Y ≠ 0)
    (h₁ : IsSqClass d₁ (X - 12)) (h₂ : IsSqClass d₂ (X + 4)) :
    ∃ z₁ z₂ z₃ : ℚ, X - 12 = d₁ * z₁ ^ 2 ∧ X + 4 = d₂ * z₂ ^ 2 ∧ X + 13 = d₁ * d₂ * z₃ ^ 2 := by
  obtain ⟨z₁, hz₁, e₁⟩ := h₁
  obtain ⟨z₂, hz₂, e₂⟩ := h₂
  have h3 : IsSqClass ((X - 12) * (X + 4)) (X + 13) := isSqClass_third_coordinate h hY
  have h3' : IsSqClass (d₁ * d₂) (X + 13) := by
    refine isSqClass_trans ⟨z₁ * z₂, mul_ne_zero hz₁ hz₂, ?_⟩ h3
    rw [e₁, e₂]; ring
  obtain ⟨z₃, _, e₃⟩ := h3'
  exact ⟨z₁, z₂, z₃, e₁, e₂, e₃⟩

theorem deltaPair_not_isSqClass_one_three (P : shortW.Point) :
    ¬ (IsSqClass 1 (deltaPair P).1 ∧ IsSqClass 3 (deltaPair P).2) := by
  rintro ⟨hP₁, hP₂⟩
  rcases P with _ | ⟨X, Y, h⟩
  · exact not_isSqClass_three_of_isSqClass_one (isSqClass_self 1) hP₂
  · by_cases hY : Y = 0
    · subst hY
      rw [deltaPair_some] at hP₂
      rcases two_torsion_abscissa h with rfl | rfl | rfl
      · norm_num at hP₂
        exact not_isSqClass_three_of_isSqClass_one isSqClass_one_sixteen hP₂
      · norm_num at hP₂
        exact not_isSqClass_of_pos_of_neg (by norm_num) (by norm_num) hP₂
      · norm_num at hP₂
        exact not_isSqClass_of_pos_of_neg (by norm_num) (by norm_num) hP₂
    · rw [deltaPair_some_of_ne h hY] at hP₁ hP₂
      obtain ⟨z₁, z₂, _, e₁, e₂, _⟩ := exists_witnesses h hY hP₁ hP₂
      exact hspace_one_three_insoluble ⟨z₁, z₂, by rw [one_mul] at e₁; nlinarith [e₁, e₂]⟩

theorem deltaPair_not_isSqClass_two_two (P : shortW.Point) :
    ¬ (IsSqClass 2 (deltaPair P).1 ∧ IsSqClass 2 (deltaPair P).2) := by
  rintro ⟨hP₁, hP₂⟩
  rcases P with _ | ⟨X, Y, h⟩
  · exact not_isSqClass_two_of_isSqClass_one (isSqClass_self 1) hP₁
  · by_cases hY : Y = 0
    · subst hY
      rw [deltaPair_some] at hP₁
      rcases two_torsion_abscissa h with rfl | rfl | rfl
      · norm_num at hP₁
        exact not_isSqClass_two_of_isSqClass_one isSqClass_one_fourHundred hP₁
      · norm_num at hP₁
        exact not_isSqClass_of_pos_of_neg (by norm_num) (by norm_num) hP₁
      · norm_num at hP₁
        exact not_isSqClass_of_pos_of_neg (by norm_num) (by norm_num) hP₁
    · rw [deltaPair_some_of_ne h hY] at hP₁ hP₂
      obtain ⟨z₁, z₂, z₃, e₁, e₂, e₃⟩ := exists_witnesses h hY hP₁ hP₂
      exact hspace_two_two_insoluble ⟨z₁, z₂, z₃, by nlinarith [e₁, e₂],
        by rw [show (2 : ℚ) * 2 = 4 by norm_num] at e₃; nlinarith [e₁, e₃]⟩

theorem deltaPair_not_isSqClass_two_six (P : shortW.Point) :
    ¬ (IsSqClass 2 (deltaPair P).1 ∧ IsSqClass 6 (deltaPair P).2) := by
  rintro ⟨hP₁, hP₂⟩
  rcases P with _ | ⟨X, Y, h⟩
  · exact not_isSqClass_two_of_isSqClass_one (isSqClass_self 1) hP₁
  · by_cases hY : Y = 0
    · subst hY
      rw [deltaPair_some] at hP₁
      rcases two_torsion_abscissa h with rfl | rfl | rfl
      · norm_num at hP₁
        exact not_isSqClass_two_of_isSqClass_one isSqClass_one_fourHundred hP₁
      · norm_num at hP₁
        exact not_isSqClass_of_pos_of_neg (by norm_num) (by norm_num) hP₁
      · norm_num at hP₁
        exact not_isSqClass_of_pos_of_neg (by norm_num) (by norm_num) hP₁
    · rw [deltaPair_some_of_ne h hY] at hP₁ hP₂
      obtain ⟨z₁, z₂, z₃, e₁, e₂, e₃⟩ := exists_witnesses h hY hP₁ hP₂
      exact hspace_two_six_insoluble ⟨z₂, z₃,
        by rw [show (2 : ℚ) * 6 = 12 by norm_num] at e₃; nlinarith [e₂, e₃]⟩

def selmerCandidates : Finset (ℤ × ℤ) :=
  {(1, 1), (-1, -1), (5, 1), (-5, -1),
   (1, 3), (-1, -3), (5, 3), (-5, -3),
   (2, 2), (-2, -2), (10, 2), (-10, -2),
   (2, 6), (-2, -6), (10, 6), (-10, -6)}

def torsionClasses : Finset (ℤ × ℤ) := {(1, 1), (-5, -1), (-1, -1), (5, 1)}

def killedReps : Finset (ℤ × ℤ) := {(1, 3), (2, 2), (2, 6)}

theorem selmerCandidates_coset_decomp :
    ∀ v ∈ selmerCandidates, v ∉ torsionClasses →
      ∃ r ∈ killedReps, ∃ w ∈ torsionClasses, v.1 = r.1 * w.1 ∧ v.2 = r.2 * w.2 := by
  decide

theorem deltaPair_not_isSqClass_killed (P : shortW.Point) :
    ∀ r ∈ killedReps, ¬ (IsSqClass ((r.1 : ℤ) : ℚ) (deltaPair P).1 ∧
      IsSqClass ((r.2 : ℤ) : ℚ) (deltaPair P).2) := by
  intro r hr
  simp only [killedReps, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact_mod_cast deltaPair_not_isSqClass_one_three P
  · exact_mod_cast deltaPair_not_isSqClass_two_two P
  · exact_mod_cast deltaPair_not_isSqClass_two_six P

section PadicHelpers

variable {q : ℕ} [hq : Fact q.Prime]

omit hq in
theorem val_natCast_nonneg' (n : ℕ) : 0 ≤ padicValRat q (n : ℚ) :=
  zero_le_padicValRat_of_nat n

omit hq in
theorem val_intCast_nonneg' (n : ℤ) : 0 ≤ padicValRat q (n : ℚ) := by
  rw [padicValRat.of_int]
  exact Int.natCast_nonneg _

omit hq in
theorem val_natCast_eq_zero' {n : ℕ} (hn : ¬ q ∣ n) : padicValRat q (n : ℚ) = 0 := by
  rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hn, Nat.cast_zero]

theorem val_add_nonneg' {a b : ℚ} (ha : 0 ≤ padicValRat q a) (hb : 0 ≤ padicValRat q b) :
    0 ≤ padicValRat q (a + b) := by
  rcases eq_or_ne (a + b) 0 with h | h
  · rw [h, padicValRat.zero]
  · exact le_trans (le_min ha hb) (padicValRat.min_le_padicValRat_add h)

theorem val_add_eq_left' {a b : ℚ} (ha : a ≠ 0)
    (h : padicValRat q a < padicValRat q b) : padicValRat q (a + b) = padicValRat q a := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [add_zero]
  · have hab : a + b ≠ 0 := by
      intro h0
      have hba : b = -a := by linarith
      rw [hba, padicValRat.neg] at h
      exact lt_irrefl _ h
    exact padicValRat.add_eq_of_lt hab ha hb h

end PadicHelpers

theorem nat_sq_of_even_padicValNat :
    ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → Even (padicValNat p n)) → ∃ m : ℕ, n = m ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn h
    rcases eq_or_ne n 1 with rfl | hn1
    · exact ⟨1, by norm_num⟩
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    haveI : Fact p.Prime := ⟨hp⟩
    have hval1 : 1 ≤ padicValNat p n := one_le_padicValNat_of_dvd hn hpn
    have hval2 : 2 ≤ padicValNat p n := by
      obtain ⟨r, hr⟩ := h p hp
      omega
    obtain ⟨k, hk⟩ := (padicValNat_dvd_iff_le hn).mpr hval2
    have hk0 : k ≠ 0 := by rintro rfl; exact hn (by rw [hk, mul_zero])
    have hp0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
    have hklt : k < n := by
      have h4 : 4 * k ≤ p ^ 2 * k :=
        Nat.mul_le_mul (by nlinarith [hp.two_le]) (le_refl k)
      omega
    have hkval : ∀ r : ℕ, r.Prime → Even (padicValNat r k) := by
      intro r hr
      haveI : Fact r.Prime := ⟨hr⟩
      have hsum : padicValNat r n = padicValNat r (p ^ 2) + padicValNat r k := by
        rw [hk]; exact padicValNat.mul hp0 hk0
      rcases eq_or_ne r p with rfl | hrp
      · rw [padicValNat.prime_pow] at hsum
        obtain ⟨s, hs⟩ := h r hr
        exact ⟨s - 1, by omega⟩
      · rw [padicValNat.pow _ 2, padicValNat_primes hrp, mul_zero, zero_add] at hsum
        rw [← hsum]; exact h r hr
    obtain ⟨m, hm⟩ := ih k hklt hk0 hkval
    exact ⟨p * m, by rw [hk, hm]; ring⟩

theorem exists_sq_of_even_padicValRat_of_pos {a : ℚ} (ha : 0 < a)
    (h : ∀ p : ℕ, p.Prime → Even (padicValRat p a)) : ∃ c : ℚ, c ≠ 0 ∧ a = c ^ 2 := by
  have hnum : (0 : ℤ) < a.num := Rat.num_pos.mpr ha
  have hden : a.den ≠ 0 := a.den_nz
  have hnumabs : a.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum.ne'
  have hkey : ∀ p : ℕ, p.Prime →
      Even (padicValNat p a.num.natAbs) ∧ Even (padicValNat p a.den) := by
    intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    have hval : padicValRat p a =
        (padicValNat p a.num.natAbs : ℤ) - (padicValNat p a.den : ℤ) := rfl
    have heven := h p hp
    rw [hval] at heven
    have hcop : ¬ (p ∣ a.num.natAbs ∧ p ∣ a.den) := by
      rintro ⟨h1, h2⟩
      have hgcd : Nat.gcd a.num.natAbs a.den = 1 := a.reduced
      exact hp.ne_one (Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd h1 h2))
    rw [Int.even_sub] at heven
    rcases not_and_or.mp hcop with h1 | h1
    · have hz : padicValNat p a.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd h1
      refine ⟨by rw [hz]; exact Even.zero, ?_⟩
      have : Even ((padicValNat p a.den : ℤ)) := heven.mp (by rw [hz]; exact Even.zero)
      exact_mod_cast this
    · have hz : padicValNat p a.den = 0 := padicValNat.eq_zero_of_not_dvd h1
      refine ⟨?_, by rw [hz]; exact Even.zero⟩
      have : Even ((padicValNat p a.num.natAbs : ℤ)) := heven.mpr (by rw [hz]; exact Even.zero)
      exact_mod_cast this
  obtain ⟨s, hs⟩ := nat_sq_of_even_padicValNat a.num.natAbs hnumabs fun p hp => (hkey p hp).1
  obtain ⟨t, ht⟩ := nat_sq_of_even_padicValNat a.den hden fun p hp => (hkey p hp).2
  have hs0 : (s : ℚ) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]
    rintro rfl
    exact hnumabs (by rw [hs]; norm_num)
  have ht0 : (t : ℚ) ≠ 0 := by
    simp only [ne_eq, Nat.cast_eq_zero]
    rintro rfl
    exact hden (by rw [ht]; norm_num)
  refine ⟨(s : ℚ) / (t : ℚ), div_ne_zero hs0 ht0, ?_⟩
  have hnum' : (a.num : ℚ) = (s : ℚ) ^ 2 := by
    have hcast : (a.num.natAbs : ℤ) = a.num := Int.natAbs_of_nonneg hnum.le
    rw [← hcast, hs]; push_cast; ring
  have hden' : (a.den : ℚ) = (t : ℚ) ^ 2 := by rw [ht]; push_cast; ring
  rw [div_pow, ← hnum', ← hden', Rat.num_div_den]

def sgn (a : ℚ) : ℤ := if 0 < a then 1 else -1

def vparity (q : ℕ) (a : ℚ) : ℕ := (padicValRat q a % 2).toNat

def canonRep (p : ℕ) (a : ℚ) : ℤ := sgn a * 2 ^ vparity 2 a * (p : ℤ) ^ vparity p a

theorem sgn_eq_one_or_neg_one (a : ℚ) : sgn a = 1 ∨ sgn a = -1 := by
  unfold sgn; split <;> simp

theorem vparity_le_one (q : ℕ) (a : ℚ) : vparity q a ≤ 1 := by
  unfold vparity
  omega

theorem sgn_congr {a b : ℚ} (h : 0 < a ↔ 0 < b) : sgn a = sgn b := by
  unfold sgn
  by_cases ha : 0 < a
  · rw [if_pos ha, if_pos (h.mp ha)]
  · rw [if_neg ha, if_neg (fun hb => ha (h.mpr hb))]

theorem vparity_congr {q : ℕ} {a b : ℚ}
    (h : padicValRat q a % 2 = padicValRat q b % 2) : vparity q a = vparity q b := by
  unfold vparity
  rw [h]

theorem canonRep_pos_iff {p : ℕ} (hp : p.Prime) (a : ℚ) :
    canonRep p a ≠ 0 ∧ (0 < canonRep p a ↔ 0 < a) := by
  have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  have hpow : (0 : ℤ) < 2 ^ vparity 2 a * (p : ℤ) ^ vparity p a := by positivity
  unfold canonRep sgn
  split
  · exact ⟨by nlinarith, ⟨fun _ => ‹0 < a›, fun _ => by nlinarith⟩⟩
  · exact ⟨by nlinarith, ⟨fun h' => by nlinarith, fun h' => absurd h' ‹¬ 0 < a›⟩⟩

theorem padicValRat_canonRep {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : ℚ)
    (q : ℕ) (hqq : q.Prime) :
    padicValRat q ((canonRep p a : ℤ) : ℚ) =
      (if q = 2 then (vparity 2 a : ℤ) else 0) + (if q = p then (vparity p a : ℤ) else 0) := by
  haveI : Fact q.Prime := ⟨hqq⟩
  have h2 : ((2 : ℕ) : ℚ) ≠ 0 := by norm_num
  have hpQ : ((p : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcast : ((canonRep p a : ℤ) : ℚ) =
      ((sgn a : ℤ) : ℚ) * ((2 : ℕ) : ℚ) ^ vparity 2 a * ((p : ℕ) : ℚ) ^ vparity p a := by
    unfold canonRep; push_cast; ring
  have hsgn : ((sgn a : ℤ) : ℚ) ≠ 0 := by
    rcases sgn_eq_one_or_neg_one a with h | h <;> rw [h] <;> norm_num
  have hvalsgn : padicValRat q ((sgn a : ℤ) : ℚ) = 0 := by
    rcases sgn_eq_one_or_neg_one a with h | h <;> rw [h]
    · norm_num
    · rw [show (((-1 : ℤ) : ℚ)) = -(1 : ℚ) by norm_num, padicValRat.neg, padicValRat.one]
  have hval2 : padicValRat q (((2 : ℕ) : ℚ) ^ vparity 2 a) =
      (if q = 2 then (vparity 2 a : ℤ) else 0) := by
    rw [padicValRat.pow _]
    by_cases hq2 : q = 2
    · subst hq2
      rw [if_pos rfl, padicValRat.self (by norm_num)]
      ring
    · rw [if_neg hq2, val_natCast_eq_zero'
        (fun hdvd => hq2 ((Nat.prime_dvd_prime_iff_eq hqq (by norm_num)).mp hdvd))]
      ring
  have hvalp : padicValRat q (((p : ℕ) : ℚ) ^ vparity p a) =
      (if q = p then (vparity p a : ℤ) else 0) := by
    rw [padicValRat.pow _]
    by_cases hqp : q = p
    · subst hqp
      rw [if_pos rfl, padicValRat.self hqq.one_lt]
      ring
    · rw [if_neg hqp, val_natCast_eq_zero'
        (fun hdvd => hqp ((Nat.prime_dvd_prime_iff_eq hqq hp).mp hdvd))]
      ring
  rw [hcast, padicValRat.mul (mul_ne_zero hsgn (pow_ne_zero _ h2)) (pow_ne_zero _ hpQ),
    padicValRat.mul hsgn (pow_ne_zero _ h2), hvalsgn, hval2, hvalp, zero_add]

theorem isSqClass_canonRep {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {a : ℚ} (ha : a ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ p → Even (padicValRat q a)) :
    IsSqClass ((canonRep p a : ℤ) : ℚ) a := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hd0', hdsign⟩ := canonRep_pos_iff hp a
  have hd0 : ((canonRep p a : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd0'
  have hquot_pos : 0 < a / ((canonRep p a : ℤ) : ℚ) := by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · refine div_pos_of_neg_of_neg hneg ?_
      have : ¬ (0 < canonRep p a) := fun hcontra => absurd (hdsign.mp hcontra) (by linarith)
      have h1 : canonRep p a < 0 := lt_of_le_of_ne (not_lt.mp this) hd0'
      exact_mod_cast h1
    · refine div_pos hpos ?_
      exact_mod_cast hdsign.mpr hpos
  have hquot_even : ∀ r : ℕ, r.Prime → Even (padicValRat r (a / ((canonRep p a : ℤ) : ℚ))) := by
    intro r hrr
    haveI : Fact r.Prime := ⟨hrr⟩
    rw [padicValRat.div ha hd0, padicValRat_canonRep hp hp2 a r hrr]
    by_cases hr2 : r = 2
    · subst hr2
      rw [if_pos rfl, if_neg (Ne.symm hp2)]
      unfold vparity
      have h01 := Int.emod_two_eq_zero_or_one (padicValRat 2 a)
      rw [Int.even_iff]
      omega
    · by_cases hrp : r = p
      · subst hrp
        rw [if_neg hr2, if_pos rfl]
        unfold vparity
        have h01 := Int.emod_two_eq_zero_or_one (padicValRat r a)
        rw [Int.even_iff]
        omega
      · rw [if_neg hr2, if_neg hrp]
        simpa using h r hrr hr2 hrp
  obtain ⟨c, hc, hc2⟩ := exists_sq_of_even_padicValRat_of_pos hquot_pos hquot_even
  exact ⟨c, hc, by linear_combination (div_eq_iff hd0).mp hc2⟩

theorem support_sixteen {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) : ¬ q ∣ 16 := fun h =>
  h2 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp
    (hq.dvd_of_dvd_pow (n := 4) ((by norm_num : (16 : ℕ) = 2 ^ 4) ▸ h)))

theorem support_twentyfive {q : ℕ} (hq : q.Prime) (h5 : q ≠ 5) : ¬ q ∣ 25 := fun h =>
  h5 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp
    (hq.dvd_of_dvd_pow (n := 2) ((by norm_num : (25 : ℕ) = 5 ^ 2) ▸ h)))

theorem support_nine {q : ℕ} (hq : q.Prime) (h3 : q ≠ 3) : ¬ q ∣ 9 := fun h =>
  h3 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp
    (hq.dvd_of_dvd_pow (n := 2) ((by norm_num : (9 : ℕ) = 3 ^ 2) ▸ h)))

section EvenValuation

variable {q : ℕ} [hq : Fact q.Prime]

theorem val_sum_eq {X Y : ℚ} (h : shortW.Nonsingular X Y) (hY : Y ≠ 0) :
    padicValRat q (X - 12) + padicValRat q (X + 4) + padicValRat q (X + 13) =
      2 * padicValRat q Y := by
  obtain ⟨h12, h4, h13⟩ := factors_ne_zero h hY
  have heq : Y ^ 2 = (X - 12) * (X + 4) * (X + 13) := (equation_shortW_iff X Y).mp h.1
  have hcong := congrArg (padicValRat q) heq
  rw [padicValRat.pow _, padicValRat.mul (mul_ne_zero h12 h4) h13,
    padicValRat.mul h12 h4] at hcong
  push_cast at hcong
  omega

theorem even_val_of_neg {X Y : ℚ} (h : shortW.Nonsingular X Y) (hY : Y ≠ 0)
    (hX : padicValRat q X < 0) :
    Even (padicValRat q (X - 12)) ∧ Even (padicValRat q (X + 4)) ∧
      Even (padicValRat q (X + 13)) := by
  have hX0 : X ≠ 0 := by
    rintro rfl
    rw [padicValRat.zero] at hX
    exact lt_irrefl _ hX
  have hfac : ∀ c : ℚ, c ≠ 0 → 0 ≤ padicValRat q c →
      padicValRat q (X + c) = padicValRat q X := fun c hc hcv =>
    val_add_eq_left' hX0 (lt_of_lt_of_le hX hcv)
  have h12 : padicValRat q (X - 12) = padicValRat q X := by
    rw [show X - (12 : ℚ) = X + (-12 : ℚ) by ring]
    exact hfac (-12) (by norm_num)
      (by rw [show (-12 : ℚ) = -((12 : ℕ) : ℚ) by norm_num, padicValRat.neg]
          exact val_natCast_nonneg' 12)
  have h4 : padicValRat q (X + 4) = padicValRat q X := by
    rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num]
    exact hfac _ (by norm_num) (val_natCast_nonneg' 4)
  have h13 : padicValRat q (X + 13) = padicValRat q X := by
    rw [show (13 : ℚ) = ((13 : ℕ) : ℚ) by norm_num]
    exact hfac _ (by norm_num) (val_natCast_nonneg' 13)
  have hsum := val_sum_eq (q := q) h hY
  rw [h12, h4, h13] at hsum
  have heven : Even (padicValRat q X) := by
    rw [Int.even_iff]
    omega
  exact ⟨h12 ▸ heven, h4 ▸ heven, h13 ▸ heven⟩

theorem even_val_of_nonneg {α c₁ c₂ Y : ℚ}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hvc₁ : padicValRat q c₁ = 0) (hvc₂ : padicValRat q c₂ = 0)
    (hsum : padicValRat q α + padicValRat q (α + c₁) + padicValRat q (α + c₂) =
      2 * padicValRat q Y)
    (hint : 0 ≤ padicValRat q α) :
    Even (padicValRat q α) := by
  rcases eq_or_lt_of_le hint with hz | hpos
  · rw [← hz]; exact Even.zero
  have h1 : padicValRat q (α + c₁) = 0 := by
    rw [add_comm, val_add_eq_left' hc₁ (by rw [hvc₁]; exact hpos)]
    exact hvc₁
  have h2 : padicValRat q (α + c₂) = 0 := by
    rw [add_comm, val_add_eq_left' hc₂ (by rw [hvc₂]; exact hpos)]
    exact hvc₂
  rw [h1, h2] at hsum
  rw [Int.even_iff]
  omega

theorem even_padicValRat_sub_twelve {X Y : ℚ} (h : shortW.Nonsingular X Y) (hY : Y ≠ 0)
    (hq2 : q ≠ 2) (hq5 : q ≠ 5) : Even (padicValRat q (X - 12)) := by
  rcases lt_or_ge (padicValRat q X) 0 with hX | hX
  · exact (even_val_of_neg h hY hX).1
  · have hint : 0 ≤ padicValRat q (X - 12) := by
      rw [show X - (12 : ℚ) = X + ((-12 : ℤ) : ℚ) by push_cast; ring]
      exact val_add_nonneg' hX (val_intCast_nonneg' (-12))
    have hsum := val_sum_eq (q := q) h hY
    refine even_val_of_nonneg (α := X - 12) (c₁ := 16) (c₂ := 25) (Y := Y)
      (by norm_num) (by norm_num) ?_ ?_ ?_ hint
    · rw [show (16 : ℚ) = ((16 : ℕ) : ℚ) by norm_num]
      exact val_natCast_eq_zero' (support_sixteen hq.out hq2)
    · rw [show (25 : ℚ) = ((25 : ℕ) : ℚ) by norm_num]
      exact val_natCast_eq_zero' (support_twentyfive hq.out hq5)
    · rw [show X - 12 + 16 = X + 4 by ring, show X - 12 + 25 = X + 13 by ring]
      exact hsum

theorem even_padicValRat_add_four {X Y : ℚ} (h : shortW.Nonsingular X Y) (hY : Y ≠ 0)
    (hq2 : q ≠ 2) (hq3 : q ≠ 3) : Even (padicValRat q (X + 4)) := by
  rcases lt_or_ge (padicValRat q X) 0 with hX | hX
  · exact (even_val_of_neg h hY hX).2.1
  · have hint : 0 ≤ padicValRat q (X + 4) := by
      rw [show (4 : ℚ) = ((4 : ℤ) : ℚ) by push_cast; ring]
      exact val_add_nonneg' hX (val_intCast_nonneg' 4)
    have hsum := val_sum_eq (q := q) h hY
    refine even_val_of_nonneg (α := X + 4) (c₁ := -16) (c₂ := 9) (Y := Y)
      (by norm_num) (by norm_num) ?_ ?_ ?_ hint
    · rw [show (-16 : ℚ) = -((16 : ℕ) : ℚ) by norm_num, padicValRat.neg]
      exact val_natCast_eq_zero' (support_sixteen hq.out hq2)
    · rw [show (9 : ℚ) = ((9 : ℕ) : ℚ) by norm_num]
      exact val_natCast_eq_zero' (support_nine hq.out hq3)
    · rw [show X + 4 + -16 = X - 12 by ring, show X + 4 + 9 = X + 13 by ring]
      omega

theorem even_padicValRat_add_thirteen {X Y : ℚ} (h : shortW.Nonsingular X Y) (hY : Y ≠ 0)
    (hq3 : q ≠ 3) (hq5 : q ≠ 5) : Even (padicValRat q (X + 13)) := by
  rcases lt_or_ge (padicValRat q X) 0 with hX | hX
  · exact (even_val_of_neg h hY hX).2.2
  · have hint : 0 ≤ padicValRat q (X + 13) := by
      rw [show (13 : ℚ) = ((13 : ℤ) : ℚ) by push_cast; ring]
      exact val_add_nonneg' hX (val_intCast_nonneg' 13)
    have hsum := val_sum_eq (q := q) h hY
    refine even_val_of_nonneg (α := X + 13) (c₁ := -25) (c₂ := -9) (Y := Y)
      (by norm_num) (by norm_num) ?_ ?_ ?_ hint
    · rw [show (-25 : ℚ) = -((25 : ℕ) : ℚ) by norm_num, padicValRat.neg]
      exact val_natCast_eq_zero' (support_twentyfive hq.out hq5)
    · rw [show (-9 : ℚ) = -((9 : ℕ) : ℚ) by norm_num, padicValRat.neg]
      exact val_natCast_eq_zero' (support_nine hq.out hq3)
    · rw [show X + 13 + -25 = X - 12 by ring, show X + 13 + -9 = X + 4 by ring]
      omega

end EvenValuation

theorem sign_constraint {X Y : ℚ} (h : shortW.Nonsingular X Y) (hY : Y ≠ 0) :
    0 < (X - 12) * (X + 4) := by
  obtain ⟨h12, h4, h13⟩ := factors_ne_zero h hY
  have heq : Y ^ 2 = (X - 12) * (X + 4) * (X + 13) := (equation_shortW_iff X Y).mp h.1
  have hY2 : 0 < Y ^ 2 := by positivity
  have h13pos : 0 < X + 13 := by
    rcases lt_or_gt_of_ne h13 with hneg | hpos
    · exfalso
      have ha : (0 : ℚ) < -(X - 12) := by linarith
      have hb : (0 : ℚ) < -(X + 4) := by linarith
      have hc : (0 : ℚ) < -(X + 13) := by linarith
      nlinarith [mul_pos (mul_pos ha hb) hc]
    · exact hpos
  nlinarith [mul_pos hY2 h13pos]

theorem sign_constraint' {X Y : ℚ} (h : shortW.Nonsingular X Y) (hY : Y ≠ 0) :
    (0 < X - 12 ↔ 0 < X + 4) := by
  obtain ⟨h12, h4, _⟩ := factors_ne_zero h hY
  have hprod := sign_constraint h hY
  constructor
  · intro h1
    rcases lt_or_gt_of_ne h4 with h2 | h2
    · nlinarith [mul_pos h1 (show (0 : ℚ) < -(X + 4) by linarith)]
    · exact h2
  · intro h1
    rcases lt_or_gt_of_ne h12 with h2 | h2
    · nlinarith [mul_pos (show (0 : ℚ) < -(X - 12) by linarith) h1]
    · exact h2

theorem parity_constraint {X Y : ℚ} (h : shortW.Nonsingular X Y) (hY : Y ≠ 0) :
    padicValRat 2 (X - 12) % 2 = padicValRat 2 (X + 4) % 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hsum := val_sum_eq (q := 2) h hY
  have h13 : Even (padicValRat 2 (X + 13)) :=
    even_padicValRat_add_thirteen h hY (by norm_num) (by norm_num)
  rw [Int.even_iff] at h13
  omega

theorem canonical_pair_mem (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (j k₁ k₂ : ℕ) (hj : j ≤ 1) (hk₁ : k₁ ≤ 1) (hk₂ : k₂ ≤ 1) :
    (ε * 2 ^ j * (5 : ℤ) ^ k₁, ε * 2 ^ j * (3 : ℤ) ^ k₂) ∈ selmerCandidates := by
  interval_cases j <;> interval_cases k₁ <;> interval_cases k₂ <;>
    rcases hε with rfl | rfl <;> decide

theorem canonRep_mem_selmerCandidates {X Y : ℚ} (h : shortW.Nonsingular X Y) (hY : Y ≠ 0) :
    (canonRep 5 (X - 12), canonRep 3 (X + 4)) ∈ selmerCandidates := by
  unfold canonRep
  rw [sgn_congr (sign_constraint' h hY), vparity_congr (parity_constraint h hY)]
  exact canonical_pair_mem (sgn (X + 4)) (sgn_eq_one_or_neg_one _) (vparity 2 (X + 4))
    (vparity 5 (X - 12)) (vparity 3 (X + 4)) (vparity_le_one _ _) (vparity_le_one _ _)
    (vparity_le_one _ _)

theorem deltaPairImageRefined (P : shortW.Point) :
    ∃ v ∈ selmerCandidates,
      IsSqClass (v.1 : ℚ) (deltaPair P).1 ∧ IsSqClass (v.2 : ℚ) (deltaPair P).2 := by
  rcases P with _ | ⟨X, Y, h⟩
  · refine ⟨(1, 1), by decide, ⟨1, one_ne_zero, ?_⟩, ⟨1, one_ne_zero, ?_⟩⟩ <;>
      norm_num [deltaPair]
  · by_cases hY : Y = 0
    · subst hY
      rcases two_torsion_abscissa h with rfl | rfl | rfl
      · refine ⟨(1, 1), by decide, ?_⟩
        rw [deltaPair_some]
        refine ⟨?_, ?_⟩ <;> norm_num
        · exact ⟨20, by norm_num, by norm_num⟩
        · exact ⟨4, by norm_num, by norm_num⟩
      · refine ⟨(-1, -1), by decide, ?_⟩
        rw [deltaPair_some]
        refine ⟨?_, ?_⟩ <;> norm_num
        · exact ⟨4, by norm_num, by norm_num⟩
        · exact ⟨12, by norm_num, by norm_num⟩
      · refine ⟨(-1, -1), by decide, ?_⟩
        rw [deltaPair_some]
        refine ⟨?_, ?_⟩ <;> norm_num
        · exact ⟨5, by norm_num, by norm_num⟩
        · exact ⟨3, by norm_num, by norm_num⟩
    · obtain ⟨h12, h4, h13⟩ := factors_ne_zero h hY
      refine ⟨(canonRep 5 (X - 12), canonRep 3 (X + 4)),
        canonRep_mem_selmerCandidates h hY, ?_⟩
      rw [deltaPair_some_of_ne h hY]
      exact ⟨isSqClass_canonRep (by norm_num) (by norm_num) h12
          (fun r hr hr2 hr5 => by
            haveI : Fact r.Prime := ⟨hr⟩
            exact even_padicValRat_sub_twelve h hY hr2 hr5),
        isSqClass_canonRep (by norm_num) (by norm_num) h4
          (fun r hr hr2 hr3 => by
            haveI : Fact r.Prime := ⟨hr⟩
            exact even_padicValRat_add_four h hY hr2 hr3)⟩

def gtS : shortW.Point := .some 32 180 nonsingular_genAddTS

theorem isSqClass_deltaPair_genS :
    IsSqClass (-5) (deltaPair genS).1 ∧ IsSqClass (-1) (deltaPair genS).2 := by
  rw [genS, deltaPair_some]
  norm_num
  exact ⟨⟨2, by norm_num, by norm_num⟩, ⟨2, by norm_num, by norm_num⟩⟩

theorem isSqClass_deltaPair_tS :
    IsSqClass (-1) (deltaPair tS).1 ∧ IsSqClass (-1) (deltaPair tS).2 := by
  rw [tS, deltaPair_some]
  norm_num
  exact ⟨⟨4, by norm_num, by norm_num⟩, ⟨12, by norm_num, by norm_num⟩⟩

theorem isSqClass_deltaPair_gtS :
    IsSqClass 5 (deltaPair gtS).1 ∧ IsSqClass 1 (deltaPair gtS).2 := by
  rw [gtS, deltaPair_some]
  norm_num
  exact ⟨⟨2, by norm_num, by norm_num⟩, ⟨6, by norm_num, by norm_num⟩⟩

theorem isSqClass_mul_of_eq_mul {d r w a b : ℚ} (hd : d = r * w) (hw : w ≠ 0)
    (ha : IsSqClass d a) (hb : IsSqClass w b) : IsSqClass r (a * b) := by
  subst hd
  obtain ⟨c₁, hc₁, rfl⟩ := ha
  obtain ⟨c₂, hc₂, rfl⟩ := hb
  exact ⟨w * (c₁ * c₂), mul_ne_zero hw (mul_ne_zero hc₁ hc₂), by ring⟩

theorem isSqClass_deltaPair_add_of_isSqClass {d₁ d₂ r₁ r₂ w₁ w₂ : ℚ} (P t : shortW.Point)
    (hd₁ : d₁ = r₁ * w₁) (hd₂ : d₂ = r₂ * w₂) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (ht₁ : IsSqClass w₁ (deltaPair t).1) (ht₂ : IsSqClass w₂ (deltaPair t).2)
    (hP₁ : IsSqClass d₁ (deltaPair P).1) (hP₂ : IsSqClass d₂ (deltaPair P).2) :
    IsSqClass r₁ (deltaPair (P + t)).1 ∧ IsSqClass r₂ (deltaPair (P + t)).2 :=
  ⟨isSqClass_trans (isSqClass_mul_of_eq_mul hd₁ hw₁ hP₁ ht₁)
      (deltaPairHom P t).1,
    isSqClass_trans (isSqClass_mul_of_eq_mul hd₂ hw₂ hP₂ ht₂)
      (deltaPairHom P t).2⟩

theorem deltaPairCosetTransport (P : shortW.Point) (r w : ℤ × ℤ) (hw : w ∈ torsionClasses)
    (hP : IsSqClass ((r.1 * w.1 : ℤ) : ℚ) (deltaPair P).1 ∧
      IsSqClass ((r.2 * w.2 : ℤ) : ℚ) (deltaPair P).2) :
    ∃ Q : shortW.Point,
      IsSqClass ((r.1 : ℤ) : ℚ) (deltaPair Q).1 ∧ IsSqClass ((r.2 : ℤ) : ℚ) (deltaPair Q).2 := by
  simp only [torsionClasses, Finset.mem_insert, Finset.mem_singleton] at hw
  obtain rfl | rfl | rfl | rfl := hw
  · exact ⟨P, by simpa using hP.1, by simpa using hP.2⟩
  · exact ⟨P + genS, isSqClass_deltaPair_add_of_isSqClass P genS
      (by push_cast; ring) (by push_cast; ring) (by norm_num) (by norm_num)
      isSqClass_deltaPair_genS.1 isSqClass_deltaPair_genS.2 hP.1 hP.2⟩
  · exact ⟨P + tS, isSqClass_deltaPair_add_of_isSqClass P tS
      (by push_cast; ring) (by push_cast; ring) (by norm_num) (by norm_num)
      isSqClass_deltaPair_tS.1 isSqClass_deltaPair_tS.2 hP.1 hP.2⟩
  · exact ⟨P + gtS, isSqClass_deltaPair_add_of_isSqClass P gtS
      (by push_cast; ring) (by push_cast; ring) (by norm_num) (by norm_num)
      isSqClass_deltaPair_gtS.1 isSqClass_deltaPair_gtS.2 hP.1 hP.2⟩

theorem deltaPair_mem_torsionClasses (P : shortW.Point) :
    ∃ v ∈ torsionClasses,
      IsSqClass (v.1 : ℚ) (deltaPair P).1 ∧ IsSqClass (v.2 : ℚ) (deltaPair P).2 := by
  obtain ⟨v, hv, hP⟩ := deltaPairImageRefined P
  by_cases hvt : v ∈ torsionClasses
  · exact ⟨v, hvt, hP⟩
  · exfalso
    obtain ⟨r, hr, w, hw, h1, h2⟩ := selmerCandidates_coset_decomp v hv hvt
    obtain ⟨Q, hQ⟩ := deltaPairCosetTransport P r w hw (by rw [← h1, ← h2]; exact hP)
    exact deltaPair_not_isSqClass_killed Q r hr hQ

theorem selmerBound (P : shortW.Point) :
    ∃ v ∈ V₀, IsSqClass v.1 (deltaPair P).1 ∧ IsSqClass v.2 (deltaPair P).2 := by
  obtain ⟨v, hv, h1, h2⟩ := deltaPair_mem_torsionClasses P
  refine ⟨((v.1 : ℚ), (v.2 : ℚ)), ?_, h1, h2⟩
  simp only [torsionClasses, Finset.mem_insert, Finset.mem_singleton] at hv
  obtain rfl | rfl | rfl | rfl := hv <;> simp [V₀]

-- Representatives modulo doubling.

theorem isSqClass_of_isSqClass_of_isSqClass {r a b : ℚ} (hr : r ≠ 0) (ha : IsSqClass r a)
    (hb : IsSqClass r b) : IsSqClass a b :=
  isSqClass_trans (isSqClass_symm hr ha) hb

theorem isSqClass_one_left_of_isSqClass_mul {a b : ℚ} (hb : b ≠ 0) (h : IsSqClass b (a * b)) :
    IsSqClass 1 a := by
  obtain ⟨c, hc, hab⟩ := h
  refine ⟨c, hc, ?_⟩
  rw [one_mul]
  exact mul_right_cancel₀ hb (hab.trans (mul_comm b (c ^ 2)))

theorem deltaPair_fst_ne_zero (P : shortW.Point) : (deltaPair P).1 ≠ 0 := by
  rcases P with _ | ⟨X, Y, h⟩
  · exact one_ne_zero
  · exact dFst_ne_zero X

theorem deltaPair_snd_ne_zero (P : shortW.Point) : (deltaPair P).2 ≠ 0 := by
  rcases P with _ | ⟨X, Y, h⟩
  · exact one_ne_zero
  · exact dSnd_ne_zero X

theorem isSqClass_deltaPair_zero :
    IsSqClass 1 (deltaPair (0 : shortW.Point)).1 ∧
      IsSqClass 1 (deltaPair (0 : shortW.Point)).2 :=
  ⟨⟨1, one_ne_zero, by norm_num⟩, ⟨1, one_ne_zero, by norm_num⟩⟩

theorem isSqClass_deltaPair_genS_add_tS :
    IsSqClass 5 (deltaPair (genS + tS)).1 ∧ IsSqClass 1 (deltaPair (genS + tS)).2 := by
  rw [genS_add_tS]
  exact isSqClass_deltaPair_gtS

theorem exists_two_nsmul_of_common_class (P T : shortW.Point)
    (h1 : IsSqClass (deltaPair T).1 (deltaPair P).1)
    (h2 : IsSqClass (deltaPair T).2 (deltaPair P).2) :
    ∃ Q : shortW.Point, P = T + 2 • Q := by
  obtain ⟨hh1, hh2⟩ := deltaPairHom (P - T) T
  rw [sub_add_cancel] at hh1 hh2
  have k1 : IsSqClass 1 (deltaPair (P - T)).1 :=
    isSqClass_one_left_of_isSqClass_mul (deltaPair_fst_ne_zero T)
      (isSqClass_trans h1 (isSqClass_symm
        (mul_ne_zero (deltaPair_fst_ne_zero (P - T)) (deltaPair_fst_ne_zero T)) hh1))
  have k2 : IsSqClass 1 (deltaPair (P - T)).2 :=
    isSqClass_one_left_of_isSqClass_mul (deltaPair_snd_ne_zero T)
      (isSqClass_trans h2 (isSqClass_symm
        (mul_ne_zero (deltaPair_snd_ne_zero (P - T)) (deltaPair_snd_ne_zero T)) hh2))
  obtain ⟨Q, hQ⟩ := secondDescentInput (P - T) k1 k2
  exact ⟨Q, by rw [← hQ]; abel⟩

theorem exists_torsion_add_two_nsmul (P : shortW.Point) :
    ∃ T : shortW.Point, (T = 0 ∨ T = genS ∨ T = tS ∨ T = genS + tS) ∧
      ∃ Q : shortW.Point, P = T + 2 • Q := by
  obtain ⟨v, hv, hP1, hP2⟩ := selmerBound P
  simp only [V₀, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨0, Or.inl rfl, exists_two_nsmul_of_common_class P 0
      (isSqClass_of_isSqClass_of_isSqClass one_ne_zero isSqClass_deltaPair_zero.1 hP1)
      (isSqClass_of_isSqClass_of_isSqClass one_ne_zero isSqClass_deltaPair_zero.2 hP2)⟩
  · exact ⟨genS, Or.inr (Or.inl rfl), exists_two_nsmul_of_common_class P genS
      (isSqClass_of_isSqClass_of_isSqClass (by norm_num) isSqClass_deltaPair_genS.1 hP1)
      (isSqClass_of_isSqClass_of_isSqClass (by norm_num) isSqClass_deltaPair_genS.2 hP2)⟩
  · exact ⟨tS, Or.inr (Or.inr (Or.inl rfl)), exists_two_nsmul_of_common_class P tS
      (isSqClass_of_isSqClass_of_isSqClass (by norm_num) isSqClass_deltaPair_tS.1 hP1)
      (isSqClass_of_isSqClass_of_isSqClass (by norm_num) isSqClass_deltaPair_tS.2 hP2)⟩
  · exact ⟨genS + tS, Or.inr (Or.inr (Or.inr rfl)),
      exists_two_nsmul_of_common_class P (genS + tS)
      (isSqClass_of_isSqClass_of_isSqClass (by norm_num)
        isSqClass_deltaPair_genS_add_tS.1 hP1)
      (isSqClass_of_isSqClass_of_isSqClass one_ne_zero
        isSqClass_deltaPair_genS_add_tS.2 hP2)⟩

section Heights

open Height

private def abscissa : shortW.Point → ℚ
  | .zero => 0
  | .some x _ _ => x

private lemma finite_fibre (c : ℚ) : (abscissa ⁻¹' {c}).Finite := by
  by_cases hex : ∃ P ∈ abscissa ⁻¹' {c}, P ≠ Point.zero
  · obtain ⟨Q, hQ, hQ0⟩ := hex
    refine (((Set.finite_singleton (-Q)).insert Q).insert Point.zero).subset fun P hP => ?_
    rcases P with _ | ⟨xP, yP, hP'⟩
    · exact Set.mem_insert _ _
    rcases Q with _ | ⟨xQ, yQ, hQ'⟩
    · exact absurd rfl hQ0
    have hxP : xP = c := hP
    have hxQ : xQ = c := hQ
    rcases (Point.X_eq_iff (h₁ := hP') (h₂ := hQ')).mp (hxP.trans hxQ.symm) with heq | heq
    · rw [heq]
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [heq]
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  · push Not at hex
    exact (Set.finite_singleton Point.zero).subset fun P hP => hex P hP

private noncomputable def pointHeight (P : shortW.Point) : ℝ := logHeight₁ (abscissa P)

private lemma finite_height (B : ℝ) : {P : shortW.Point | pointHeight P ≤ B}.Finite := by
  haveI : Filter.TendstoCofinite abscissa :=
    (Filter.tendstoCofinite_iff_finite_preimage_singleton _).mpr finite_fibre
  haveI : Northcott (logHeight₁ ∘ abscissa) :=
    Northcott.comp_of_finite_fibers abscissa logHeight₁
  exact Northcott.finite_le (h := logHeight₁ ∘ abscissa) B

private theorem symmetric_height (K : Type*) [Field K]
    [AdmissibleAbsValues K] :
    ∃ C : ℝ, ∀ α β : K,
      logHeight₁ α + logHeight₁ β ≤ logHeight ![α * β, α + β, 1] + C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le K
  refine ⟨C, fun α β => ?_⟩
  have hα : (![α, 1] : Fin 2 → K) ≠ 0 := by simp
  have hβ : (![β, 1] : Fin 2 → K) ≠ 0 := by simp
  have key := (abs_le.mp (hC hα hβ)).1
  simp only [mul_one, one_mul] at key
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight]
  linarith

section DuplicationFormula

variable {F : Type*} [Field F] [DecidableEq F] {W : Affine F} {x y : F}

omit [DecidableEq F] in

private lemma sq_sub_negY (h : W.Equation x y) :
    (y - W.negY x y) ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  simp only [negY, b₂, b₄, b₆]
  linear_combination 4 * (W.equation_iff x y).mp h

omit [DecidableEq F] in

private lemma sub_negY_eq_zero_iff (h : W.Equation x y) :
    y = W.negY x y ↔ 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
  rw [← sq_sub_negY h, pow_eq_zero_iff two_ne_zero, sub_eq_zero]

private theorem addX_self_mul (h : W.Equation x y) (hy : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆)
      = x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ := by
  have hD : y - W.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have hN : W.slope x x y y * (y - W.negY x y)
      = 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y := by
    rw [slope_of_Y_ne rfl hy]
    field_simp
  rw [← sq_sub_negY h]
  simp only [addX, negY, b₄, b₆, b₈] at hN ⊢
  linear_combination
    (W.slope x x y y * (y - (-y - W.a₁ * x - W.a₃)) + (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y)
      + W.a₁ * (y - (-y - W.a₁ * x - W.a₃))) * hN
    + (-W.a₁ ^ 2 - 4 * W.a₂ - 8 * x) * ((W.equation_iff x y).mp h)

end DuplicationFormula

-- On the diagonal (P,P) the image is (2P,0), with projective coordinates
-- [x(2P),1,0] whenever 2P is nonzero.
private theorem duplication_bound :
    ∃ C : ℝ, ∀ P : shortW.Point, 2 • P ≠ 0 →
      4 * pointHeight P ≤ pointHeight (2 • P) + C := by
  haveI : shortW.IsElliptic := ⟨isUnit_iff_ne_zero.mpr shortW_Δ_ne_zero⟩
  obtain ⟨A, hA⟩ := symmetric_height ℚ
  obtain ⟨B, hB⟩ := WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le shortW
  refine ⟨2 * A + B, fun P hP => ?_⟩
  rw [two_nsmul] at hP ⊢
  rcases P with _ | ⟨x, y, h⟩
  · exact (hP rfl).elim
  have hy : y ≠ shortW.negY x y := fun he => hP (Point.add_self_of_Y_eq he)
  let d := 4 * x ^ 3 + shortW.b₂ * x ^ 2 + 2 * shortW.b₄ * x + shortW.b₆
  have hd : d ≠ 0 := fun hz => hy ((sub_negY_eq_zero_iff h.1).mpr hz)
  let z := shortW.addX x x (shortW.slope x x y y)
  have heval : (fun i => (shortW.addSubMap i).eval ![x*x, x+x, 1]) = d • ![z, 1, 0] := by
    funext i
    fin_cases i <;> simp [WeierstrassCurve.addSubMap, Pi.smul_apply, smul_eq_mul, d, z]
    · have e := addX_self_mul h.1 hy
      simp [WeierstrassCurve.addSubMap, Pi.smul_apply, smul_eq_mul, d, z] at e
      linear_combination -e
    all_goals ring
  have hh := hB ![x*x, x+x, 1]
  rw [heval, logHeight_smul_eq_logHeight _ hd, logHeight_cons_cons_cons_zero,
    ← logHeight₁_eq_logHeight] at hh
  rw [Point.add_self_of_Y_ne hy]
  change 4 * logHeight₁ x ≤ logHeight₁ z + (2 * A + B)
  linarith only [hA x x, (abs_le.mp hh).1]

end Heights

-- Two good reductions bound the order of every torsion point.

def intModelS : WeierstrassCurve ℤ := ⟨0, 5, 0, -152, -624⟩

theorem intModelS_Δ : intModelS.Δ = 207360000 := by
  simp only [intModelS, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

theorem intModelS_map_rat : intModelS.map (Int.castRingHom ℚ) = shortW := by
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;>
    · show ((_ : ℤ) : ℚ) = _
      norm_num [intModelS, shortW]

theorem not_seven_dvd_Δ : ¬ (((7 : ℕ) : ℤ)) ∣ intModelS.Δ := by
  rw [intModelS_Δ]; decide

theorem not_eleven_dvd_Δ : ¬ (((11 : ℕ) : ℤ)) ∣ intModelS.Δ := by
  rw [intModelS_Δ]; decide

def curveSeven : WeierstrassCurve.Affine (ZMod 7) := ⟨0, 5, 0, 2, 6⟩

def curveEleven : WeierstrassCurve.Affine (ZMod 11) := ⟨0, 5, 0, 2, 3⟩

theorem map_seven_eq : intModelS.map (Int.castRingHom (ZMod 7)) = curveSeven := by
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;> decide

theorem map_eleven_eq : intModelS.map (Int.castRingHom (ZMod 11)) = curveEleven := by
  refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_ <;> decide

section Count

variable {K : Type} [CommRing K] (V : WeierstrassCurve.Affine K)

def pointEquivOption : V.Point ≃ Option {p : K × K // V.Nonsingular p.1 p.2} where
  toFun P :=
    match P with
    | .zero => none
    | .some x y h => Option.some ⟨(x, y), h⟩
  invFun o :=
    match o with
    | none => .zero
    | Option.some p => .some p.1.1 p.1.2 p.2
  left_inv P := by cases P <;> rfl
  right_inv o := by rcases o with _ | ⟨⟨x, y⟩, h⟩ <;> rfl

scoped instance instDecidableEquation [DecidableEq K] (x y : K) : Decidable (V.Equation x y) :=
  decidable_of_iff _ (V.equation_iff x y).symm

scoped instance instDecidableNonsingular [DecidableEq K] (x y : K) : Decidable (V.Nonsingular x y) :=
  decidable_of_iff _ (V.nonsingular_iff x y).symm

theorem card_point_eq [Fintype K] [DecidableEq K] :
    Nat.card V.Point = Fintype.card {p : K × K // V.Nonsingular p.1 p.2} + 1 := by
  rw [Nat.card_congr (pointEquivOption V), Nat.card_eq_fintype_card, Fintype.card_option]

end Count

scoped instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩
scoped instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

theorem card_point_seven : Nat.card curveSeven.Point = 8 := by
  rw [card_point_eq]
  decide

theorem card_point_eleven : Nat.card curveEleven.Point = 16 := by
  rw [card_point_eq]
  decide

private theorem order_dvd_reduction (P : shortW.Point) {p : ℕ} (hp : p.Prime)
    (hΔ : ¬ (p : ℤ) ∣ intModelS.Δ) (hn : ¬ p ∣ addOrderOf P) :
    addOrderOf P ∣ Nat.card (intModelS.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  have hle : AddSubgroup.zmultiples P ≤ AddSubgroup.torsionBy shortW.Point (addOrderOf P) :=
    AddSubgroup.zmultiples_le.mpr (AddSubgroup.torsionBy.nsmul_iff.mpr
      (addOrderOf_nsmul_eq_zero P))
  rw [← Nat.card_zmultiples]
  exact WeierstrassCurve.card_dvd_card_reduction_of_nsmul_eq_zero intModelS hp hΔ
    intModelS_map_rat hn (AddSubgroup.zmultiples P) fun _ hx =>
      AddSubgroup.torsionBy.nsmul_iff.mp (hle hx)

theorem addOrderOf_dvd_eight {P : shortW.Point} (hP : IsOfFinAddOrder P) : addOrderOf P ∣ 8 := by
  by_cases h7 : 7 ∣ addOrderOf P
  · exfalso
    obtain ⟨k, hk⟩ := h7
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hk
      exact hP.addOrderOf_pos.ne' hk
    have hord : addOrderOf (k • P) = 7 := by
      rw [addOrderOf_nsmul_of_dvd hk0 (hk ▸ Dvd.intro_left 7 rfl), hk,
        Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]
    have h16 : (7 : ℕ) ∣ 16 := by
      have h := order_dvd_reduction (k • P) (by norm_num : (11 : ℕ).Prime)
        not_eleven_dvd_Δ (by rw [hord]; norm_num)
      rwa [hord, map_eleven_eq, card_point_eleven] at h
    norm_num at h16
  · have h := order_dvd_reduction P (by norm_num : (7 : ℕ).Prime) not_seven_dvd_Δ h7
    rwa [map_seven_eq, card_point_seven] at h

-- Passing to 4E kills the four representatives found by the descent.
private lemma kill_representative {T : shortW.Point}
    (h : T = 0 ∨ T = genS ∨ T = tS ∨ T = genS + tS) : 4 • T = 0 := by
  have ht : (4 : ℕ) • tS = 0 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, mul_smul, two_nsmul_tS, nsmul_zero]
  rcases h with rfl | rfl | rfl | rfl
  · exact nsmul_zero _
  · exact four_nsmul_genS
  · exact ht
  · rw [nsmul_add, four_nsmul_genS, ht, add_zero]

private lemma halve_four (P : shortW.Point) : ∃ Q : shortW.Point, 4 • P = 2 • (4 • Q) := by
  obtain ⟨T, hT, Q, hQ⟩ := exists_torsion_add_two_nsmul P
  refine ⟨Q, ?_⟩
  rw [hQ, nsmul_add, kill_representative hT, zero_add, smul_comm]

private theorem torsion (P : shortW.Point) : IsOfFinAddOrder P := by
  by_contra hP
  have hinj : Function.Injective (fun n : ℕ => n • P) :=
    injective_nsmul_iff_not_isOfFinAddOrder.mpr hP
  have h4 : (4 : ℕ) • P ≠ 0 := fun h =>
    (by decide : (4 : ℕ) ≠ 0) (hinj (h.trans (zero_nsmul P).symm))
  obtain ⟨C, hC⟩ := duplication_bound
  let B := max (pointHeight (4 • P)) (max C 0)
  have hCB : C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB : 0 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have halves (n : ℕ) : ∃ Q : shortW.Point,
      (2 ^ n : ℕ) • (4 • Q) = 4 • P ∧ pointHeight (4 • Q) ≤ B := by
    induction n with
    | zero => exact ⟨P, by rw [pow_zero, one_smul], le_max_left _ _⟩
    | succ n ih =>
      obtain ⟨Q, hQ, hb⟩ := ih
      obtain ⟨R, hR⟩ := halve_four Q
      have hne : 2 • (4 • R) ≠ 0 := by
        intro hz
        rw [hR, hz, nsmul_zero] at hQ
        exact h4 hQ.symm
      refine ⟨R, ?_, ?_⟩
      · rw [pow_succ, mul_smul, ← hR, hQ]
      · have hh := hC (4 • R) hne
        rw [← hR] at hh
        linarith only [hh, hb, hCB, hB]
  choose Q hQ hb using halves
  obtain ⟨i, j, hij, heq⟩ := (finite_height B).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => (4 : ℕ) • Q n) hb
  have hlt : (2 : ℕ) ^ i * 4 < 2 ^ j * 4 :=
    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) hij) (by decide)
  apply hlt.ne
  apply hinj
  change ((2 : ℕ) ^ i * 4) • P = ((2 : ℕ) ^ j * 4) • P
  rw [mul_smul, mul_smul]
  calc
    (2 ^ i : ℕ) • (4 • P) = (2 ^ i : ℕ) • ((2 ^ j : ℕ) • (4 • Q j)) := by rw [hQ]
    _ = (2 ^ j : ℕ) • ((2 ^ i : ℕ) • (4 • Q i)) := by rw [heq, smul_comm]
    _ = (2 ^ j : ℕ) • (4 • P) := by rw [hQ]

private lemma killed_by_four (P : shortW.Point) : 4 • P = 0 := by
  obtain ⟨Q, hQ⟩ := halve_four P
  rw [hQ, ← mul_smul]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_eight (torsion Q))

-- A second application of the descent now leaves just eight points, including zero.
private theorem explicit_points (P : shortW.Point) :
    P = 0 ∨ P = genS ∨
      P = Point.some 12 0 nonsingular_twoGenS ∨
      P = Point.some (-8) (-20) nonsingular_negGenS ∨
      P = tS ∨
      P = Point.some 32 180 nonsingular_genAddTS ∨
      P = Point.some (-13) 0 nonsingular_thirdTwoTorsion ∨
      P = Point.some 32 (-180) nonsingular_negGenAddTS := by
  obtain ⟨T, hT, Q, hQ⟩ := exists_torsion_add_two_nsmul P
  obtain ⟨U, hU, R, hR⟩ := exists_torsion_add_two_nsmul Q
  have hU' : 2 • U = 0 ∨ 2 • U = 2 • genS := by
    rcases hU with rfl | rfl | rfl | rfl
    · exact Or.inl (nsmul_zero _)
    · exact Or.inr rfl
    · exact Or.inl two_nsmul_tS
    · exact Or.inr (by rw [nsmul_add, two_nsmul_tS, add_zero])
  rw [hQ, hR, nsmul_add, ← mul_smul, show (2 : ℕ) * 2 = 4 by rfl, killed_by_four, add_zero]
  rcases hU' with hu | hu
  · rw [hu, add_zero]
    rcases hT with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl genS_add_tS)))))
  · rw [hu, add_comm]
    rcases hT with rfl | rfl | rfl | rfl
    · rw [add_zero]
      exact Or.inr (Or.inr (Or.inl two_nsmul_genS))
    · rw [← succ_nsmul]
      exact Or.inr (Or.inr (Or.inr (Or.inl three_nsmul_genS)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl two_nsmul_genS_add_tS))))))
    · rw [← add_assoc, ← succ_nsmul]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr three_nsmul_genS_add_tS))))))

theorem coords_of_nonsingular_shortW {X Y : ℚ} (h : shortW.Nonsingular X Y) :
    (X = -8 ∧ Y = 20) ∨ (X = 12 ∧ Y = 0) ∨ (X = -8 ∧ Y = -20) ∨ (X = -4 ∧ Y = 0) ∨
      (X = 32 ∧ Y = 180) ∨ (X = -13 ∧ Y = 0) ∨ (X = 32 ∧ Y = -180) := by
  rcases explicit_points (Point.some X Y h) with
    h0 | he | he | he | he | he | he | he
  · exact absurd h0 (Point.some_ne_zero h)
  · obtain ⟨hx, hy⟩ := Point.some.inj he
    exact Or.inl ⟨hx, hy⟩
  · obtain ⟨hx, hy⟩ := Point.some.inj he
    exact Or.inr (Or.inl ⟨hx, hy⟩)
  · obtain ⟨hx, hy⟩ := Point.some.inj he
    exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
  · obtain ⟨hx, hy⟩ := Point.some.inj he
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩)))
  · obtain ⟨hx, hy⟩ := Point.some.inj he
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))))
  · obtain ⟨hx, hy⟩ := Point.some.inj he
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy⟩)))))
  · obtain ⟨hx, hy⟩ := Point.some.inj he
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy⟩)))))

theorem nonsingular_bridge {x y : ℚ} (h : y ^ 2 + x * y + y = x ^ 3 + x ^ 2 - 10 * x - 10) :
    shortW.Nonsingular (4 * x) (8 * y + 4 * x + 4) := by
  refine (shortW.equation_iff_nonsingular_of_Δ_ne_zero shortW_Δ_ne_zero).mp ?_
  rw [equation_shortW_iff]
  linear_combination 64 * h

end X15

theorem X15.coords (x y : ℚ)
    (h : y ^ 2 + x * y + y = x ^ 3 + x ^ 2 - 10 * x - 10) :
    (x = -2 ∧ y = 3) ∨ (x = 3 ∧ y = -2) ∨ (x = -2 ∧ y = -2) ∨ (x = -1 ∧ y = 0) ∨
      (x = 8 ∧ y = 18) ∨ (x = -13 / 4 ∧ y = 9 / 8) ∨ (x = 8 ∧ y = -27) := by
  rcases X15.coords_of_nonsingular_shortW (X15.nonsingular_bridge h) with
    ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact Or.inl ⟨by linarith only [hX], by linarith only [hX, hY]⟩
  · exact Or.inr (Or.inl ⟨by linarith only [hX], by linarith only [hX, hY]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith only [hX], by linarith only [hX, hY]⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [hX], by linarith only [hX, hY]⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [hX], by linarith only [hX, hY]⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith only [hX], by linarith only [hX, hY]⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith only [hX], by linarith only [hX, hY]⟩)))))

/-!
The rational abscissa, the obstruction modulo seven and the point list are adapted
from Fermat's Last Theorem in Lean 4, copyright 2026 Anthropic, PBC, Apache-2.0.
We eliminate the level-three parameter just once, obtaining a quadratic in the
level-five parameter. Its discriminant supplies the ordinate.
-/

namespace X15

private def obstruction {R : Type*} [CommRing R] (a b : R) : R :=
  (a ^ 2 + 4 * a * b - b ^ 2) * (a ^ 2 + 10 * a * b + 5 * b ^ 2) *
    (2 * a ^ 3 + 7 * a ^ 2 * b + 32 * a * b ^ 2 + 135 * b ^ 3)

set_option maxHeartbeats 800000 in
private theorem obstruction_ne (q : ℚ) : obstruction q 1 ≠ 0 := by
  intro h
  have hnum : q * (q.den : ℚ) = (q.num : ℚ) :=
    (eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)).mp (Rat.num_div_den q).symm
  have hQ : obstruction (q.num : ℚ) (q.den : ℚ) = 0 := by
    rw [← hnum]
    calc
      _ = (q.den : ℚ) ^ 7 * obstruction q 1 := by unfold obstruction; ring
      _ = 0 := by rw [h, mul_zero]
  have hZ : obstruction q.num (q.den : ℤ) = 0 := by
    unfold obstruction at hQ ⊢
    exact_mod_cast hQ
  have h7 : obstruction (q.num : ZMod 7) ((q.den : ℤ) : ZMod 7) = 0 := by
    have hc := congrArg (fun n : ℤ => (n : ZMod 7)) hZ
    unfold obstruction at hc ⊢
    push_cast at hc ⊢
    exact hc
  have check : ∀ a b : ZMod 7, obstruction a b = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨ha, hb⟩ := check _ _ h7
  have ha' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp ha
  have hb' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp hb
  have hn : (7 : ℕ) ∣ q.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr ha'
  have hd : (7 : ℕ) ∣ q.den := by exact_mod_cast hb'
  have hg := Nat.dvd_gcd hn hd
  rw [Nat.Coprime.gcd_eq_one q.reduced] at hg
  exact absurd (Nat.dvd_one.mp hg) (by norm_num)

private def factor (v : ℚ) : ℚ :=
  -27 * (v ^ 2 + 4 * v - 1) ^ 4 * (v ^ 2 + 10 * v + 5) ^ 3 *
    (2 * v ^ 3 + 7 * v ^ 2 + 32 * v + 135)

private theorem factor_ne (v : ℚ) : factor v ≠ 0 := by
  have h := obstruction_ne v
  simp only [obstruction, one_pow, mul_one] at h
  have hab := left_ne_zero_of_mul h
  unfold factor
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (pow_ne_zero 4 (left_ne_zero_of_mul hab)))
    (pow_ne_zero 3 (right_ne_zero_of_mul hab))) (right_ne_zero_of_mul h)

-- Eliminate u between v(u+27)(u+3)³ = tu and au² + bu + c = 0.
-- Using c = -u(au+b) avoids any assumption that a is nonzero.
private def eliminant (v t a b c : ℚ) : ℚ :=
  v ^ 2 * (729 * a - 27 * b + c) * (9 * a - 3 * b + c) ^ 3 -
    v * t * (c * (-b ^ 3 + 3 * a * b * c) + 36 * a * c * (b ^ 2 - 2 * a * c)
      - 270 * a ^ 2 * b * c + 1512 * a ^ 3 * c - 729 * a ^ 3 * b) +
    t ^ 2 * c * a ^ 3

set_option maxHeartbeats 800000 in
private theorem eliminant_zero (u v t a b c : ℚ)
    (hp : (u + 27) * (u + 3) ^ 3 * v - u * t = 0)
    (hg : a * u ^ 2 + b * u + c = 0) : eliminant v t a b c = 0 := by
  have hc : c = -(u * (a * u + b)) := by linear_combination hg
  rw [hc]
  unfold eliminant
  linear_combination
    (v * (a * (27 - u) - b) * (a * (3 - u) - b) ^ 3 + t * a ^ 3 * (a * u + b)) * hp

-- The equation for projective abscissa [x : z] is z times the numerator
-- minus x times the denominator, collected in powers of u.
private def qa (v x z : ℚ) : ℚ := 15 * (x + z) - v * (4 * x + 13 * z)

private def qb (v x z : ℚ) : ℚ :=
  (v ^ 3 + 24 * v ^ 2 + 7 * v + 250) * x + (-8 * v ^ 3 - 12 * v ^ 2 - 146 * v + 250) * z

private def qc (v x z : ℚ) : ℚ :=
  -27 * ((2 * v ^ 3 + 23 * v ^ 2 + 54 * v) * x + (4 * v ^ 3 + 36 * v ^ 2 + 63 * v - 5) * z)

private def plane (u v x z : ℚ) : ℚ :=
  qa v x z * u ^ 2 + qb v x z * u + qc v x z

private def fibre (x z v : ℚ) : ℚ :=
  (x - 8 * z) ^ 3 * (x + 2 * z) * v ^ 2 -
    125 * (x + z) ^ 2 * (13 * x - 14 * z) * z * v - 15625 * (x + z) ^ 3 * z

set_option maxHeartbeats 6400000 in
private theorem eliminant_eq (v x z : ℚ) :
    eliminant v ((v ^ 2 + 10 * v + 5) ^ 3) (qa v x z) (qb v x z) (qc v x z) =
      factor v * fibre x z v := by
  unfold eliminant qa qb qc factor fibre
  ring

private theorem fibre_zero {u v x z : ℚ}
    (hp : (u + 27) * (u + 3) ^ 3 * v - u * (v ^ 2 + 10 * v + 5) ^ 3 = 0)
    (hg : plane u v x z = 0) : fibre x z v = 0 := by
  have h := eliminant_zero u v _ (qa v x z) (qb v x z) (qc v x z) hp hg
  rw [eliminant_eq] at h
  exact (mul_eq_zero.mp h).resolve_left (factor_ne v)

private theorem recover_abscissa {u v : ℚ} (hv : v ≠ 0)
    (hp : (u + 27) * (u + 3) ^ 3 * v - u * (v ^ 2 + 10 * v + 5) ^ 3 = 0) :
    ∃ x : ℚ, plane u v x 1 = 0 ∧ fibre x 1 v = 0 := by
  have hd : plane u v 1 0 ≠ 0 := by
    intro h
    apply pow_ne_zero 2 hv
    simpa [fibre] using fibre_zero hp h
  let x := -plane u v 0 1 / plane u v 1 0
  have he : x * plane u v 1 0 = -plane u v 0 1 := div_mul_cancel₀ _ hd
  have hg : plane u v x 1 = 0 := by
    unfold plane qa qb qc at he ⊢
    linear_combination he
  exact ⟨x, hg, fibre_zero hp hg⟩

-- At x = -10 the double root of the fibre does not lift to rational u.
private theorem exceptional {u v x : ℚ} (hg : plane u v x 1 = 0)
    (hf : fibre x 1 v = 0) : x + 10 ≠ 0 := by
  intro h
  have hx : x = -10 := eq_neg_of_add_eq_zero_left h
  rw [hx] at hg hf
  unfold fibre at hf
  have hs : (8 * v + 125) ^ 2 = 0 := by linear_combination (1 / 729 : ℚ) * hf
  have hv : v = -125 / 8 := by
    have e := eq_zero_of_pow_eq_zero hs
    linear_combination (1 / 8 : ℚ) * e
  rw [hv] at hg
  unfold plane qa qb qc at hg
  have he : (64 * u - 475) ^ 2 + 3968679 = 0 := by
    linear_combination (-32768 / 4455 : ℚ) * hg
  linarith only [sq_nonneg (64 * u - 475), he]

private theorem ordinate {u v x : ℚ} (hn : x + 1 ≠ 0)
    (hg : plane u v x 1 = 0) (hf : fibre x 1 v = 0) :
    ∃ y : ℚ, y ^ 2 + x * y + y = x ^ 3 + x ^ 2 - 10 * x - 10 := by
  let t := 2 * (x - 8) ^ 3 * (x + 2) * v - 125 * (x + 1) ^ 2 * (13 * x - 14)
  let w := 125 * (x + 1) * (x + 10)
  have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hn) (exceptional hg hf)
  have he : t ^ 2 = w ^ 2 * ((x + 1) * (x - 3) * (4 * x + 13)) := by
    unfold fibre at hf
    unfold t w
    linear_combination 4 * (x - 8) ^ 3 * (x + 2) * hf
  have hs : (t / w) ^ 2 = (x + 1) * (x - 3) * (4 * x + 13) := by
    rw [div_pow, he, mul_div_cancel_left₀ _ (pow_ne_zero 2 hw)]
  refine ⟨(t / w - x - 1) / 2, ?_⟩
  linear_combination (1 / 4 : ℚ) * hs

private theorem parameters {x v : ℚ} (hf : fibre x 1 v = 0)
    (hx : x = -13 / 4 ∨ x = 3 ∨ x = 8 ∨ x = -2) :
    v = -10 ∨ v = -40 ∨ v = -25 / 2 ∨ v = -25 / 8 := by
  unfold fibre at hf
  rcases hx with e | e | e | e <;> rw [e] at hf
  · have hs : (v + 10) ^ 2 = 0 := by linear_combination (256 / 455625 : ℚ) * hf
    exact Or.inl (eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hs))
  · have hs : (v + 40) ^ 2 = 0 := by linear_combination (-1 / 625 : ℚ) * hf
    exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hs)))
  · exact Or.inr (Or.inr (Or.inl (by linear_combination (-1 / 911250 : ℚ) * hf)))
  · exact Or.inr (Or.inr (Or.inr (by linear_combination (1 / 5000 : ℚ) * hf)))

theorem four :
    (∀ x y : ℚ, y ^ 2 + x * y + y = x ^ 3 + x ^ 2 - 10 * x - 10 →
      (x = -2 ∧ y = 3) ∨ (x = 3 ∧ y = -2) ∨ (x = -2 ∧ y = -2) ∨ (x = -1 ∧ y = 0) ∨
        (x = 8 ∧ y = 18) ∨ (x = -13 / 4 ∧ y = 9 / 8) ∨ (x = 8 ∧ y = -27)) →
    ∀ D C u v : ℚ, D ≠ 0 → (u + 27) * (u + 3) ^ 3 * D = C * u →
      (v ^ 2 + 10 * v + 5) ^ 3 * D = C * v →
      C = -25 / 2 * D ∨ C = -349938025 / 8 * D ∨ C = -121945 / 32 * D ∨
        C = 46969655 / 32768 * D := by
  intro points D C u v hD h3 h5
  have hv : v ≠ 0 := by
    intro h
    rw [h] at h5
    apply hD
    linear_combination (1 / 125 : ℚ) * h5
  have hp : (u + 27) * (u + 3) ^ 3 * v - u * (v ^ 2 + 10 * v + 5) ^ 3 = 0 := by
    apply mul_right_cancel₀ hD
    linear_combination v * h3 - u * h5
  obtain ⟨x, hg, hf⟩ := recover_abscissa hv hp
  have hn : x + 1 ≠ 0 := by
    intro h
    rw [eq_neg_of_add_eq_zero_left h] at hf
    unfold fibre at hf
    apply pow_ne_zero 2 hv
    linear_combination (-1 / 729 : ℚ) * hf
  obtain ⟨y, hy⟩ := ordinate hn hg hf
  have hx : x = -13 / 4 ∨ x = 3 ∨ x = 8 ∨ x = -2 := by
    rcases points x y hy with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inr e))
    · exact (hn (by rw [e, neg_add_cancel])).elim
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))
  rcases parameters hf hx with rfl | rfl | rfl | rfl
  · exact Or.inl (by linear_combination (1 / 10 : ℚ) * h5)
  · exact Or.inr (Or.inl (by linear_combination (1 / 40 : ℚ) * h5))
  · exact Or.inr (Or.inr (Or.inl (by linear_combination (2 / 25 : ℚ) * h5)))
  · exact Or.inr (Or.inr (Or.inr (by linear_combination (8 / 25 : ℚ) * h5)))

end X15

-- Adapted from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# A five-adic obstruction for the four rational j-invariants
-/

private theorem prime_five : Prime (5 : ℤ) :=
  Int.prime_iff_natAbs_prime.2 Nat.prime_five

private theorem five_dvd_of_dvd_mul_cube {d c : ℤ} (h : (5 : ℤ) ∣ d * c ^ 3) (hd : ¬ (5 : ℤ) ∣ d) :
    (5 : ℤ) ∣ c := by
  rcases prime_five.dvd_or_dvd h with h' | h'
  · exact absurd h' hd
  · exact prime_five.dvd_of_dvd_pow h'

private theorem five_dvd_of_eq_one {c Δ d m : ℤ} (h : d * c ^ 3 = 5 * m * Δ)
    (hd : ¬ (5 : ℤ) ∣ d) (hm : ¬ (5 : ℤ) ∣ m) : (5 : ℤ) ∣ c ∧ (5 : ℤ) ∣ Δ := by
  have hc : (5 : ℤ) ∣ c := five_dvd_of_dvd_mul_cube ⟨m * Δ, by rw [h]; ring⟩ hd
  refine ⟨hc, ?_⟩
  obtain ⟨k, rfl⟩ := hc

  have h' : m * Δ = 5 * (5 * d * k ^ 3) := by
    have h'' : (5 : ℤ) * (m * Δ) = 5 * (5 * (5 * d * k ^ 3)) := by linear_combination -h
    exact mul_left_cancel₀ (by norm_num) h''
  rcases prime_five.dvd_or_dvd (⟨_, h'⟩ : (5 : ℤ) ∣ m * Δ) with h5 | h5
  · exact absurd h5 hm
  · exact h5

private theorem five_dvd_of_eq_two {c Δ d m : ℤ} (h : d * c ^ 3 = 25 * m * Δ)
    (hd : ¬ (5 : ℤ) ∣ d) (hm : ¬ (5 : ℤ) ∣ m) : (5 : ℤ) ∣ c ∧ (5 : ℤ) ∣ Δ := by
  have hc : (5 : ℤ) ∣ c := five_dvd_of_dvd_mul_cube ⟨5 * m * Δ, by rw [h]; ring⟩ hd
  refine ⟨hc, ?_⟩
  obtain ⟨k, rfl⟩ := hc

  have h' : m * Δ = 5 * (d * k ^ 3) := by
    have h'' : (25 : ℤ) * (m * Δ) = 25 * (5 * (d * k ^ 3)) := by linear_combination -h
    exact mul_left_cancel₀ (by norm_num) h''
  rcases prime_five.dvd_or_dvd (⟨_, h'⟩ : (5 : ℤ) ∣ m * Δ) with h5 | h5
  · exact absurd h5 hm
  · exact h5

private theorem coprime_obstruction :
  ∀ c d : ℤ, IsCoprime c d →
    ((c : ℚ)^3 = -25 / 2 * (d : ℚ) ∨ (c : ℚ)^3 = -349938025 / 8 * (d : ℚ) ∨
      (c : ℚ)^3 = -121945 / 32 * (d : ℚ) ∨ (c : ℚ)^3 = 46969655 / 32768 * (d : ℚ)) → False := by
  intro c d hc h
  have no : ¬ ((5 : ℤ) ∣ c ∧ (5 : ℤ) ∣ d) := by
    rintro ⟨h₁,h₂⟩
    obtain ⟨x,y,he⟩ := hc
    have bad := dvd_add (dvd_mul_of_dvd_right h₁ x) (dvd_mul_of_dvd_right h₂ y)
    rw [he] at bad
    exact (by decide : ¬(5 : ℤ) ∣ 1) bad
  rcases h with hj | hj | hj | hj
  · refine no (five_dvd_of_eq_two (d := 2) (m := (-1)) ?_ (by decide) (by decide))
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination 2 * hj
  · refine no (five_dvd_of_eq_two (d := 8) (m := (-13997521)) ?_ (by decide) (by decide))
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination 8 * hj
  · refine no (five_dvd_of_eq_one (d := 32) (m := (-24389)) ?_ (by decide) (by decide))
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination 32 * hj
  · refine no (five_dvd_of_eq_one (d := 32768) (m := (9393931)) ?_ (by decide) (by decide))
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination 32768 * hj

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro c d hd hc u v hu hv
  exact coprime_obstruction c d hc
    (X15.four X15.coords d ((c : ℚ)^3) u v (Int.cast_ne_zero.mpr hd) hu hv)
