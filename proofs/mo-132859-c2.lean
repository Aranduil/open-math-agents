import OMAStatements.S_mo_132859_c2

namespace OMA.P_mo_132859_c2

lemma quad (p q : ℝ) : (∀ z : ℂ, z ^ 2 + (p : ℂ) * z + (q : ℂ) = 0 → ‖z‖ < 1) ↔
    |q| < 1 ∧ |p| < 1 + q := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ) ^ 2 / 4 - q) two_pos
    have hq := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _)
      (h (s - p / 2) (by linear_combination hs)) (h (-s - p / 2) (by linear_combination hs)).le
    rw [← norm_mul, show (s - p / 2) * (-s - p / 2) = (q : ℂ) by linear_combination -hs,
      Complex.norm_real] at hq
    have key (p : ℝ) (h : ∀ x : ℝ, x ^ 2 + p * x + q = 0 → x < 1) : 0 < 1 + p + q := by
      by_contra hc
      have hD : (p + 2) ^ 2 ≤ p ^ 2 - 4 * q := by linarith
      have := h ((√(p ^ 2 - 4 * q) - p) / 2)
        (by linear_combination Real.sq_sqrt ((sq_nonneg _).trans hD) / 4)
      linarith [Real.le_sqrt_of_sq_le hD]
    have hr (x : ℝ) (hx : x ^ 2 + p * x + q = 0) : -1 < x ∧ x < 1 :=
      abs_lt.1 (by simpa using h x (by exact_mod_cast hx))
    have g1 := key p fun x hx => (hr x hx).2
    have g2 := key (-p) fun x hx => by linarith [(hr (-x) (by linear_combination hx)).1]
    exact ⟨hq, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨h1, h2⟩ z hz
    rw [abs_lt] at h2
    have e1 := congrArg Complex.re hz
    have e2 := congrArg Complex.im hz
    simp [pow_two] at e1 e2
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    rcases mul_eq_zero.1 (show z.im * (2 * z.re + p) = 0 by linarith) with hy | hy
    · rw [hy] at e1 ⊢
      by_contra hc
      nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc))
        (show 0 ≤ z.re * z.re - q ^ 2 by nlinarith [(sq_lt_one_iff_abs_lt_one q).2 h1]),
        mul_pos (show 0 < z.re * z.re by linarith) (mul_pos (sub_pos.2 h2.1) (sub_pos.2 h2.2)),
        congrArg (· * (z.re * z.re - p * z.re + q)) e1]
    · obtain rfl : p = -2 * z.re := by linarith
      linarith [(abs_lt.1 h1).2]

lemma pos (r p q : ℝ) (r1 : 0 < 1 + r) (r2 : r < 1) (g1 : 0 < 1 + p + q) (g2 : 0 < 1 - p + q)
    (w3 : r * q < 1) (w4 : 0 < 1 + r * q) : 0 < 1 + r * p + r ^ 2 * q := by
  refine pos_of_mul_pos_right (a := 1 + q) ?_ (by linarith)
  linarith [mul_pos g1 (mul_pos r1 w4), mul_pos g2 (mul_pos (sub_pos.2 r2) (sub_pos.2 w3))]

lemma bound (r p q : ℝ) (w3 : r * q < 1) (u : 0 < (1 - r) * (1 + p + q))
    (t : 0 < (1 - q) * (1 + r * p + r ^ 2 * q)) : r < 1 := by
  by_contra hc
  have hq : q < 1 := by nlinarith
  have t1 := pos_of_mul_pos_right t (by linarith)
  have := neg_of_mul_pos_right u (by linarith)
  linarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) (sub_pos.2 w3).le,
    mul_neg_of_pos_of_neg (show 0 < r by linarith) this]

open Polynomial in
lemma real_root (b c d : ℝ) : ∃ r : ℝ, r ^ 3 + b * r ^ 2 + c * r + d = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root
    (C 1 * X ^ 3 + C (b : ℂ) * X ^ 2 + C (c : ℂ) * X + C (d : ℂ))
    (by rw [degree_cubic one_ne_zero]; decide)
  have e1 := congrArg Complex.re hz
  have e2 := congrArg Complex.im hz
  simp [pow_succ] at e1 e2
  by_cases hy : z.im = 0
  · simp [hy] at e1
    exact ⟨z.re, by linear_combination e1⟩
  · refine ⟨-b - 2 * z.re, ?_⟩
    have : z.im ^ 2 = 3 * z.re ^ 2 + 2 * b * z.re + c :=
      mul_left_cancel₀ hy (by linear_combination -e2)
    linear_combination e1 + (3 * z.re + b) * this

lemma cubic (b c d : ℝ) :
    (∀ z : ℂ, z ^ 3 + (b : ℂ) * z ^ 2 + (c : ℂ) * z + (d : ℂ) = 0 → ‖z‖ < 1) ↔
      (|d| < 1 ∧ |b + d| < |1 + c| ∧ |d * b - c| < 1 - d ^ 2) := by
  obtain ⟨r, hr⟩ := real_root b c d
  obtain ⟨p, rfl⟩ : ∃ p, b = p - r := ⟨b + r, by ring⟩
  obtain ⟨q, rfl⟩ : ∃ q, c = q - r * p := ⟨c + r * p, by ring⟩
  obtain rfl : d = -(r * q) := by linear_combination hr
  have fac (z : ℂ) : z ^ 3 + ((p - r : ℝ) : ℂ) * z ^ 2 + ((q - r * p : ℝ) : ℂ) * z +
      ((-(r * q) : ℝ) : ℂ) = (z - r) * (z ^ 2 + p * z + q) := by push_cast; ring
  simp only [fac, mul_eq_zero, sub_eq_zero, or_imp, forall_and, forall_eq, Complex.norm_real]
  rw [quad, Real.norm_eq_abs, abs_neg, neg_sq]
  constructor
  · rintro ⟨hr, hq, hp⟩
    have w : |r * q| < 1 := by
      rw [abs_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) hr hq.le
    refine ⟨w, ?_⟩
    rw [abs_lt] at hr hq hp w
    have r1 : 0 < 1 + r := by linarith
    have g1 : 0 < 1 + p + q := by linarith
    have g2 : 0 < 1 - p + q := by linarith
    have w4 : 0 < 1 + r * q := by linarith
    have t := pos r p q r1 hr.2 g1 g2 w.2 w4
    refine ⟨(abs_lt.2 ⟨?_, ?_⟩).trans_le (le_abs_self _), abs_lt.2 ⟨?_, ?_⟩⟩
    · nlinarith [mul_pos r1 g2]
    · nlinarith [mul_pos (sub_pos.2 hr.2) g1]
    · linarith [mul_pos (sub_pos.2 hq.2) t]
    · linarith [mul_pos g1 (mul_pos (sub_pos.2 hr.2) w4), mul_pos g2 (mul_pos r1 (sub_pos.2 w.2))]
  · rintro ⟨w, h2, h3⟩
    rw [abs_lt] at w h3
    have w4 : 0 < 1 + r * q := by linarith
    have hA : 0 < 1 + (q - r * p) := by
      by_contra hc
      rw [abs_of_nonpos (not_lt.1 hc), abs_lt] at h2
      linarith [h3.2, mul_pos (sub_pos.2 w.2) (sub_pos.2 h2.1), mul_pos w4 (sub_pos.2 h2.2)]
    rw [abs_of_pos hA, abs_lt] at h2
    have u : 0 < (1 - r) * (1 + p + q) := by linarith
    have v : 0 < (1 + r) * (1 - p + q) := by linarith
    have t : 0 < (1 - q) * (1 + r * p + r ^ 2 * q) := by linarith
    have r1 := bound (-r) (-p) q (by linarith) (by linarith) (by linarith)
    have r2 := bound r p q w.2 u t
    have g1 := pos_of_mul_pos_right u (by linarith)
    have g2 := pos_of_mul_pos_right v (by linarith)
    have hq : q < 1 := by
      by_contra hq
      nlinarith [pos r p q (by linarith) r2 g1 g2 w.2 w4]
    exact ⟨abs_lt.2 ⟨by linarith, r2⟩, abs_lt.2 ⟨by linarith, hq⟩,
      abs_lt.2 ⟨by linarith, by linarith⟩⟩

end OMA.P_mo_132859_c2

open OMA.P_mo_132859_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_132859_c2.main := by
  constructor
  · intro a b c ha
    obtain ⟨p, rfl⟩ : ∃ p, b = a * p := ⟨b / a, by field_simp⟩
    obtain ⟨q, rfl⟩ : ∃ q, c = a * q := ⟨c / a, by field_simp⟩
    have e (z : ℂ) : (a : ℂ) * z ^ 2 + ((a * p : ℝ) : ℂ) * z + ((a * q : ℝ) : ℂ) =
        a * (z ^ 2 + p * z + q) := by push_cast; ring
    have h := abs_pos.2 ha
    simp only [e, mul_eq_zero, Complex.ofReal_eq_zero, ha, false_or]
    rw [quad, ← mul_one_add, abs_mul, abs_mul, abs_mul, mul_lt_iff_lt_one_right h,
      mul_lt_mul_iff_right₀ h]
    exact and_congr_right fun w => by rw [abs_of_pos (a := 1 + q) (by linarith [(abs_lt.1 w).1])]
  · intro a b c d ha
    obtain ⟨p, rfl⟩ : ∃ p, b = a * p := ⟨b / a, by field_simp⟩
    obtain ⟨q, rfl⟩ : ∃ q, c = a * q := ⟨c / a, by field_simp⟩
    obtain ⟨s, rfl⟩ : ∃ s, d = a * s := ⟨d / a, by field_simp⟩
    have e (z : ℂ) : (a : ℂ) * z ^ 3 + ((a * p : ℝ) : ℂ) * z ^ 2 + ((a * q : ℝ) : ℂ) * z +
        ((a * s : ℝ) : ℂ) = a * (z ^ 3 + p * z ^ 2 + q * z + s) := by push_cast; ring
    have h := abs_pos.2 ha
    have h2 : 0 < a ^ 2 := by positivity
    simp only [e, mul_eq_zero, Complex.ofReal_eq_zero, ha, false_or]
    rw [cubic, ← mul_add, ← mul_one_add,
      show a * s * (a * p) - a * q * a = a ^ 2 * (s * p - q) by ring,
      show a ^ 2 - (a * s) ^ 2 = a ^ 2 * (1 - s ^ 2) by ring, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos h2, mul_lt_iff_lt_one_right h, mul_lt_mul_iff_right₀ h, mul_lt_mul_iff_right₀ h2]
