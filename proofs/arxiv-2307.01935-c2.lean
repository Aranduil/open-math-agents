import OMAStatements.S_arxiv_2307_01935_c2
import Mathlib

/-!
Proof of the corrected edition of arxiv-2307.01935.

As in the source, only the dumbbell is used: its total gravitational torque about its own centre of
mass is zero. The forces between the two masses of the dumbbell cancel in this torque, and the point
mass `j` contributes

  `(m₁ + m₂)⁻¹ G m₁ m₂ mⱼ t(rⱼ) (1 / |rⱼ - r₂|³ - 1 / |rⱼ - r₁|³)`,

where `t` is the perpendicular coordinate (`key`, from the identity `torque_term`). Since
`|rⱼ - r₁|² - |rⱼ - r₂|² = 2 s(rⱼ)`, this contribution has the sign of `s(rⱼ) t(rⱼ)`: it is positive
in the first open cone, negative in the second, and zero on the axes (`term_sign`). The
contributions add up to zero, so if one is positive another is negative, and conversely. The two
masses of the dumbbell have `t = 0`, so the point mass found belongs to another body.
-/

open OMA.S_arxiv_2307_01935_c2

namespace P230701935

lemma inv_cube_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    1 / Real.sqrt y ^ 3 < 1 / Real.sqrt x ^ 3 :=
  one_div_lt_one_div_of_lt (pow_pos (Real.sqrt_pos.mpr hx) 3)
    (pow_lt_pow_left₀ (Real.sqrt_lt_sqrt hx.le hxy) (Real.sqrt_nonneg _) (by norm_num))

lemma sq_sum_pos {x y u v w : ℝ} (hw : w ≠ 0) (h : x = 0 → y = 0 → w = 0)
    (hu : u = x ^ 2 + y ^ 2) (hv : v = u) : 0 < v := by
  rw [hv, hu]
  by_contra hc
  have h0 : x ^ 2 + y ^ 2 ≤ 0 := not_lt.mp hc
  have ex : x ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg y]) (sq_nonneg x)
  have ey : y ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg x]) (sq_nonneg y)
  exact hw (h (pow_eq_zero_iff (two_ne_zero) |>.mp ex) (pow_eq_zero_iff (two_ne_zero) |>.mp ey))

/-- The sign of one contribution to the torque. -/
lemma term_sign (a0 a1 b0 b1 p0 p1 K s t D1 D2 : ℝ) (hK : 0 < K)
    (hs : s = (p0 - 2⁻¹ * (a0 + b0)) * (b0 - a0) + (p1 - 2⁻¹ * (a1 + b1)) * (b1 - a1))
    (ht : t = (b0 - a0) * (p1 - 2⁻¹ * (a1 + b1)) - (b1 - a1) * (p0 - 2⁻¹ * (a0 + b0)))
    (hD1 : D1 = (p0 - a0) ^ 2 + (p1 - a1) ^ 2) (hD2 : D2 = (p0 - b0) ^ 2 + (p1 - b1) ^ 2) :
    (0 < s * t → 0 < K * t * (1 / Real.sqrt D2 ^ 3 - 1 / Real.sqrt D1 ^ 3)) ∧
    (s * t < 0 → K * t * (1 / Real.sqrt D2 ^ 3 - 1 / Real.sqrt D1 ^ 3) < 0) ∧
    (s * t = 0 → K * t * (1 / Real.sqrt D2 ^ 3 - 1 / Real.sqrt D1 ^ 3) = 0) := by
  have hdiff : D1 - D2 = 2 * s := by rw [hD1, hD2, hs]; ring
  have hD1pos : t ≠ 0 → 0 < D1 := fun h =>
    sq_sum_pos (x := p0 - a0) (y := p1 - a1) h
      (fun e0 e1 => by
        have f0 : p0 = a0 := by linarith
        have f1 : p1 = a1 := by linarith
        rw [ht, f0, f1]; ring) hD1 rfl
  have hD2pos : t ≠ 0 → 0 < D2 := fun h =>
    sq_sum_pos (x := p0 - b0) (y := p1 - b1) h
      (fun e0 e1 => by
        have f0 : p0 = b0 := by linarith
        have f1 : p1 = b1 := by linarith
        rw [ht, f0, f1]; ring) hD2 rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨hs', ht'⟩ | ⟨hs', ht'⟩
    · have := inv_cube_lt (hD2pos ht'.ne') (show D2 < D1 by linarith)
      exact mul_pos (mul_pos hK ht') (sub_pos.mpr this)
    · have := inv_cube_lt (hD1pos ht'.ne) (show D1 < D2 by linarith)
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hK ht') (sub_neg.mpr this)
  · rcases mul_neg_iff.mp h with ⟨hs', ht'⟩ | ⟨hs', ht'⟩
    · have := inv_cube_lt (hD2pos ht'.ne) (show D2 < D1 by linarith)
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hK ht') (sub_pos.mpr this)
    · have := inv_cube_lt (hD1pos ht'.ne') (show D1 < D2 by linarith)
      exact mul_neg_of_pos_of_neg (mul_pos hK ht') (sub_neg.mpr this)
  · rcases mul_eq_zero.mp h with h0 | h0
    · have : D1 = D2 := by linarith
      rw [this, sub_self, mul_zero]
    · rw [h0, mul_zero, zero_mul]

/-- The torque about the centre of mass of the dumbbell of the two forces from one point mass. -/
lemma torque_term (a0 a1 b0 b1 p0 p1 m1 m2 e1 e2 : ℝ) (hM : m1 + m2 ≠ 0) :
    ((a0 - (m1 + m2)⁻¹ * (m1 * a0 + m2 * b0)) * (e1 * (p1 - a1))
        - (a1 - (m1 + m2)⁻¹ * (m1 * a1 + m2 * b1)) * (e1 * (p0 - a0)))
      + ((b0 - (m1 + m2)⁻¹ * (m1 * a0 + m2 * b0)) * (e2 * (p1 - b1))
        - (b1 - (m1 + m2)⁻¹ * (m1 * a1 + m2 * b1)) * (e2 * (p0 - b0)))
      = (m1 + m2)⁻¹ * ((b0 - a0) * (p1 - 2⁻¹ * (a1 + b1)) - (b1 - a1) * (p0 - 2⁻¹ * (a0 + b0)))
          * (m1 * e2 - m2 * e1) := by
  field_simp
  ring

/-- The contribution of the point mass `j` to the torque on the dumbbell. -/
noncomputable def term {ι : Type} (m : ι → ℝ) (r : ι → (Fin 2 → ℝ)) (G : ℝ) (d₁ d₂ j : ι) : ℝ :=
  ((m d₁ + m d₂)⁻¹ * G * m d₁ * m d₂ * m j) * perpCoord (r d₁) (r d₂) (r j)
    * (1 / euclidDist (r j) (r d₂) ^ 3 - 1 / euclidDist (r j) (r d₁) ^ 3)

lemma term_cases {ι : Type} (m : ι → ℝ) (r : ι → (Fin 2 → ℝ)) (G : ℝ) (d₁ d₂ j : ι)
    (hG : 0 < G) (hm : ∀ i, 0 < m i) :
    (0 < axialCoord (r d₁) (r d₂) (r j) * perpCoord (r d₁) (r d₂) (r j) → 0 < term m r G d₁ d₂ j) ∧
    (axialCoord (r d₁) (r d₂) (r j) * perpCoord (r d₁) (r d₂) (r j) < 0 → term m r G d₁ d₂ j < 0) ∧
    (axialCoord (r d₁) (r d₂) (r j) * perpCoord (r d₁) (r d₂) (r j) = 0 → term m r G d₁ d₂ j = 0) := by
  have h1 := hm d₁
  have h2 := hm d₂
  have h3 := hm j
  have hK : 0 < (m d₁ + m d₂)⁻¹ * G * m d₁ * m d₂ * m j := by positivity
  exact term_sign (r d₁ 0) (r d₁ 1) (r d₂ 0) (r d₂ 1) (r j 0) (r j 1) _ _ _ _ _ hK rfl rfl rfl rfl

lemma perp_left (a b : Fin 2 → ℝ) : perpCoord a b a = 0 := by
  simp only [perpCoord, cross2, dumbbellMidpoint, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
  ring

lemma perp_right (a b : Fin 2 → ℝ) : perpCoord a b b = 0 := by
  simp only [perpCoord, cross2, dumbbellMidpoint, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
  ring

end P230701935

open P230701935

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_01935_c2.main := by
  intro n _ ι _ bodyOf m r G d₁ d₂ _ hG hm _ _ h1 h2 hd hall hRE
  classical
  obtain ⟨ω, _, _, hbody⟩ := hRE
  have htor := (hbody 0).2
  have hbm : bodyMasses bodyOf 0 = {d₁, d₂} := by
    ext i
    simp only [bodyMasses, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact hall i
    · rintro (rfl | rfl) <;> assumption
  have hM : m d₁ + m d₂ ≠ 0 := by
    have := hm d₁
    have := hm d₂
    positivity
  have key : ∑ j, term m r G d₁ d₂ j = 0 := by
    rw [← htor, hbm, Finset.sum_pair hd]
    simp only [cross2, gravForce, bodyCenter, bodyMass, hbm, Finset.sum_pair hd, Finset.sum_apply,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [torque_term (r d₁ 0) (r d₁ 1) (r d₂ 0) (r d₂ 1) (r j 0) (r j 1) (m d₁) (m d₂)
      (G * m d₁ * m j / euclidDist (r j) (r d₁) ^ 3) (G * m d₂ * m j / euclidDist (r j) (r d₂) ^ 3) hM]
    simp only [term, perpCoord, cross2, dumbbellMidpoint, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    ring
  have hdumb : ∀ j, bodyOf j = 0 →
      axialCoord (r d₁) (r d₂) (r j) * perpCoord (r d₁) (r d₂) (r j) = 0 := by
    intro j hj
    rcases hall j hj with rfl | rfl
    · rw [perp_left, mul_zero]
    · rw [perp_right, mul_zero]
  constructor
  · rintro ⟨i, _, hi⟩
    by_contra hno
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ term m r G d₁ d₂ j := by
      intro j _
      rcases lt_trichotomy (axialCoord (r d₁) (r d₂) (r j) * perpCoord (r d₁) (r d₂) (r j)) 0
        with h | h | h
      · exfalso
        by_cases hj : bodyOf j = 0
        · rw [hdumb j hj] at h
          exact lt_irrefl _ h
        · exact hno ⟨j, hj, h⟩
      · exact ((term_cases m r G d₁ d₂ j hG hm).2.2 h).ge
      · exact ((term_cases m r G d₁ d₂ j hG hm).1 h).le
    have hpos := (term_cases m r G d₁ d₂ i hG hm).1 hi
    have hle := Finset.single_le_sum hnn (Finset.mem_univ i)
    linarith
  · rintro ⟨i, _, hi⟩
    by_contra hno
    have hnp : ∀ j ∈ Finset.univ, 0 ≤ -term m r G d₁ d₂ j := by
      intro j _
      rcases lt_trichotomy (axialCoord (r d₁) (r d₂) (r j) * perpCoord (r d₁) (r d₂) (r j)) 0
        with h | h | h
      · exact (neg_pos.mpr ((term_cases m r G d₁ d₂ j hG hm).2.1 h)).le
      · rw [(term_cases m r G d₁ d₂ j hG hm).2.2 h, neg_zero]
      · exfalso
        by_cases hj : bodyOf j = 0
        · rw [hdumb j hj] at h
          exact lt_irrefl _ h
        · exact hno ⟨j, hj, h⟩
    have hneg := (term_cases m r G d₁ d₂ i hG hm).2.1 hi
    have hle := Finset.single_le_sum hnp (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib, key] at hle
    linarith
