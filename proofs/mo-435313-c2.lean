import OMAStatements.S_mo_435313_c2

namespace OMA.P_mo_435313_c2

open OMA.S_mo_435313_c2

private lemma rpow_pow_cancel {t : ℝ} (ht : 0 ≤ t) {p : ℕ} (hp : 2 ≤ p) :
    (t ^ ((p : ℝ) / ((p : ℝ) - 1))) ^ (p - 1) = t ^ p := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht]
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
  rw [hcast, div_mul_cancel₀ _ hp1, Real.rpow_natCast]

private lemma case_p3 (x y : ℝ) :
    (|x| ^ ((3 : ℝ) / 2) + |y| ^ ((3 : ℝ) / 2) = 1 ↔
      |x| ^ 3 + |y| ^ 3 ≤ 1 ∧ 4 * |x| ^ 3 * |y| ^ 3 = (|x| ^ 3 + |y| ^ 3 - 1) ^ 2) ∧
    (|x| ^ ((3 : ℝ) / 2) + |y| ^ ((3 : ℝ) / 2) ≤ 1 ↔
      |x| ^ 3 + |y| ^ 3 ≤ 1 ∧ 4 * |x| ^ 3 * |y| ^ 3 ≤ (|x| ^ 3 + |y| ^ 3 - 1) ^ 2) := by
  set u := |x| ^ ((3 : ℝ) / 2)
  set v := |y| ^ ((3 : ℝ) / 2)
  have hu : 0 ≤ u := Real.rpow_nonneg (abs_nonneg x) _
  have hv : 0 ≤ v := Real.rpow_nonneg (abs_nonneg y) _
  have hu2 : u ^ 2 = |x| ^ 3 := by
    have h := rpow_pow_cancel (abs_nonneg x) (p := 3) (by omega)
    norm_num at h; exact h
  have hv2 : v ^ 2 = |y| ^ 3 := by
    have h := rpow_pow_cancel (abs_nonneg y) (p := 3) (by omega)
    norm_num at h; exact h
  have hfac : u ^ 2 + v ^ 2 + 2 * u * v - 1 = (u + v - 1) * (u + v + 1) := by ring
  constructor
  · constructor
    · intro h
      refine ⟨by nlinarith, ?_⟩
      rw [← hu2, ← hv2]
      have : 2 * u * v = 1 - u ^ 2 - v ^ 2 := by nlinarith
      nlinarith
    · rintro ⟨hle, heq⟩
      rw [← hu2, ← hv2] at hle heq
      have hsq : (2 * u * v) ^ 2 = (1 - u ^ 2 - v ^ 2) ^ 2 := by nlinarith
      have h2uv : 2 * u * v = 1 - u ^ 2 - v ^ 2 := by nlinarith [mul_nonneg hu hv]
      have hprod : (u + v - 1) * (u + v + 1) = 0 := by nlinarith
      exact (mul_eq_zero.mp hprod).elim (fun h => by linarith) (fun h => by linarith)
  · constructor
    · intro h
      refine ⟨by nlinarith, ?_⟩
      rw [← hu2, ← hv2]
      have h2uv : 2 * u * v ≤ 1 - u ^ 2 - v ^ 2 := by nlinarith
      nlinarith [mul_nonneg hu hv]
    · rintro ⟨hle, hq⟩
      rw [← hu2, ← hv2] at hle hq
      have h2uv : 2 * u * v ≤ 1 - u ^ 2 - v ^ 2 := by nlinarith [mul_nonneg hu hv]
      have hprod : (u + v - 1) * (u + v + 1) ≤ 0 := by nlinarith
      nlinarith

private lemma case_p4 (x y : ℝ) :
    (|x| ^ ((4 : ℝ) / 3) + |y| ^ ((4 : ℝ) / 3) = 1 ↔
      |x| ^ 4 + |y| ^ 4 ≤ 1 ∧ 27 * |x| ^ 4 * |y| ^ 4 = (1 - |x| ^ 4 - |y| ^ 4) ^ 3) ∧
    (|x| ^ ((4 : ℝ) / 3) + |y| ^ ((4 : ℝ) / 3) ≤ 1 ↔
      |x| ^ 4 + |y| ^ 4 ≤ 1 ∧ 27 * |x| ^ 4 * |y| ^ 4 ≤ (1 - |x| ^ 4 - |y| ^ 4) ^ 3) := by
  set u := |x| ^ ((4 : ℝ) / 3)
  set v := |y| ^ ((4 : ℝ) / 3)
  have hu : 0 ≤ u := Real.rpow_nonneg (abs_nonneg x) _
  have hv : 0 ≤ v := Real.rpow_nonneg (abs_nonneg y) _
  have hu3 : u ^ 3 = |x| ^ 4 := by
    have h := rpow_pow_cancel (abs_nonneg x) (p := 4) (by omega)
    norm_num at h; exact h
  have hv3 : v ^ 3 = |y| ^ 4 := by
    have h := rpow_pow_cancel (abs_nonneg y) (p := 4) (by omega)
    norm_num at h; exact h
  have hfac : u ^ 3 + v ^ 3 + 3 * u * v - 1 = (u + v - 1) * (u ^ 2 - u * v + v ^ 2 + u + v + 1) := by ring
  have hpos : 0 < u ^ 2 - u * v + v ^ 2 + u + v + 1 := by
    nlinarith [sq_nonneg (u - v)]
  have hcube_eq : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (s ^ 3 = t ^ 3 ↔ s = t) := fun s t hs ht => by
    constructor
    · intro h
      have : (s - t) * (s ^ 2 + s * t + t ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · linarith
      · have hs0 : s = 0 := by nlinarith
        have ht0 : t = 0 := by nlinarith
        linarith
    · rintro rfl; rfl
  have hcube_le : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → (s ^ 3 ≤ t ^ 3 ↔ s ≤ t) := fun s t hs ht => by
    constructor
    · intro h
      by_contra hgt; push Not at hgt
      have : 0 < (s - t) * (s ^ 2 + s * t + t ^ 2) := by
        apply mul_pos (by linarith)
        nlinarith [mul_nonneg hs ht]
      linarith
    · intro h; nlinarith [sq_nonneg s, sq_nonneg t, mul_nonneg hs ht]
  constructor
  · rw [← hu3, ← hv3]
    constructor
    · intro h
      have h3uv : 3 * u * v = 1 - u ^ 3 - v ^ 3 := by nlinarith
      refine ⟨by nlinarith [mul_nonneg hu hv], ?_⟩
      calc 27 * u ^ 3 * v ^ 3 = (3 * u * v) ^ 3 := by ring
        _ = (1 - u ^ 3 - v ^ 3) ^ 3 := by rw [h3uv]
    · rintro ⟨hle, heq⟩
      have h3eq : (3 * u * v) ^ 3 = (1 - u ^ 3 - v ^ 3) ^ 3 := by linarith
      have h3uv : 3 * u * v = 1 - u ^ 3 - v ^ 3 :=
        (hcube_eq _ _ (by positivity) (by linarith)).mp h3eq
      have : (u + v - 1) * (u ^ 2 - u * v + v ^ 2 + u + v + 1) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right hpos.ne'
      linarith
  · rw [← hu3, ← hv3]
    constructor
    · intro h
      have h3uv : 3 * u * v ≤ 1 - u ^ 3 - v ^ 3 := by nlinarith
      refine ⟨by nlinarith [mul_nonneg hu hv], ?_⟩
      have hle' := (hcube_le (3 * u * v) (1 - u ^ 3 - v ^ 3) (by positivity) (by nlinarith [mul_nonneg hu hv])).mpr h3uv
      linarith
    · rintro ⟨hle, hq⟩
      have h3le : (3 * u * v) ^ 3 ≤ (1 - u ^ 3 - v ^ 3) ^ 3 := by linarith
      have h3uv : 3 * u * v ≤ 1 - u ^ 3 - v ^ 3 :=
        (hcube_le _ _ (by positivity) (by linarith)).mp h3le
      have : (u + v - 1) * (u ^ 2 - u * v + v ^ 2 + u + v + 1) ≤ 0 := by linarith
      nlinarith

private lemma g5_mono (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (t₁ t₂ : ℝ)
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    t₁ - Real.sqrt ((t₁ ^ 2 + a + b) / 2) ≤ t₂ - Real.sqrt ((t₂ ^ 2 + a + b) / 2) ↔ t₁ ≤ t₂ := by
  have hlt : ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → u₁ < u₂ →
      u₁ - Real.sqrt ((u₁ ^ 2 + a + b) / 2) < u₂ - Real.sqrt ((u₂ ^ 2 + a + b) / 2) := by
    intro u₁ u₂ hu₁ h12
    have hsq1 : 0 ≤ (u₁ ^ 2 + a + b) / 2 := by positivity
    have hsq2 : 0 ≤ (u₂ ^ 2 + a + b) / 2 := by positivity
    have hpos_sum : 0 < Real.sqrt ((u₂ ^ 2 + a + b) / 2) + Real.sqrt ((u₁ ^ 2 + a + b) / 2) := by
      have : 0 < Real.sqrt ((u₂ ^ 2 + a + b) / 2) := Real.sqrt_pos.mpr (by nlinarith)
      linarith [Real.sqrt_nonneg ((u₁ ^ 2 + a + b) / 2)]
    have hmul : (Real.sqrt ((u₂ ^ 2 + a + b) / 2) - Real.sqrt ((u₁ ^ 2 + a + b) / 2)) *
        (Real.sqrt ((u₂ ^ 2 + a + b) / 2) + Real.sqrt ((u₁ ^ 2 + a + b) / 2)) =
        (u₂ - u₁) * ((u₂ + u₁) / 2) := by
      calc _ = Real.sqrt ((u₂ ^ 2 + a + b) / 2) ^ 2 - Real.sqrt ((u₁ ^ 2 + a + b) / 2) ^ 2 := by ring
        _ = (u₂ ^ 2 + a + b) / 2 - (u₁ ^ 2 + a + b) / 2 := by rw [Real.sq_sqrt hsq2, Real.sq_sqrt hsq1]
        _ = (u₂ - u₁) * ((u₂ + u₁) / 2) := by ring
    have hcmp : (u₂ + u₁) / 2 <
        Real.sqrt ((u₂ ^ 2 + a + b) / 2) + Real.sqrt ((u₁ ^ 2 + a + b) / 2) := by
      have h1 : u₁ / 2 ≤ Real.sqrt ((u₁ ^ 2 + a + b) / 2) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ u₁ / 2)]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have h2 : u₂ / 2 < Real.sqrt ((u₂ ^ 2 + a + b) / 2) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ u₂ / 2)]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      linarith
    have hd : Real.sqrt ((u₂ ^ 2 + a + b) / 2) - Real.sqrt ((u₁ ^ 2 + a + b) / 2) < u₂ - u₁ := by
      nlinarith
    linarith
  constructor
  · intro hle
    by_contra hgt; push Not at hgt
    linarith [hlt t₂ t₁ ht₂ hgt]
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | h12
    · exact le_refl _
    · exact (hlt t₁ t₂ ht₁ h12).le

private lemma case_p5 (x y : ℝ) :
    let a := |x| ^ 5
    let b := |y| ^ 5
    let c := c5 a b
    (|x| ^ ((5 : ℝ) / 4) + |y| ^ ((5 : ℝ) / 4) = 1 ↔
      a + b ≤ 1 ∧ 16 * c * (1 + c) ^ 2 = (1 + 6 * c + c ^ 2 - a * b) ^ 2) ∧
    (|x| ^ ((5 : ℝ) / 4) + |y| ^ ((5 : ℝ) / 4) ≤ 1 ↔
      a + b ≤ 1 ∧ 16 * c * (1 + c) ^ 2 ≤ (1 + 6 * c + c ^ 2 - a * b) ^ 2) := by
  intro a b c
  set u := |x| ^ ((5 : ℝ) / 4)
  set v := |y| ^ ((5 : ℝ) / 4)
  have hu : 0 ≤ u := Real.rpow_nonneg (abs_nonneg x) _
  have hv : 0 ≤ v := Real.rpow_nonneg (abs_nonneg y) _
  have ha : 0 ≤ a := pow_nonneg (abs_nonneg x) 5
  have hb : 0 ≤ b := pow_nonneg (abs_nonneg y) 5
  have hu4 : u ^ 4 = a := by
    have h := rpow_pow_cancel (abs_nonneg x) (p := 5) (by omega)
    norm_num at h; exact h
  have hv4 : v ^ 4 = b := by
    have h := rpow_pow_cancel (abs_nonneg y) (p := 5) (by omega)
    norm_num at h; exact h
  set s := u + v
  set r := u * v
  have hs : 0 ≤ s := by linarith
  have hr : 0 ≤ r := mul_nonneg hu hv
  have hident : 2 * (s ^ 2 - r) ^ 2 = s ^ 4 + a + b := by
    rw [← hu4, ← hv4]; dsimp [s, r]; ring
  have hsr_nn : 0 ≤ s ^ 2 - r := by dsimp [s, r]; nlinarith
  have hsr : s ^ 2 - r = Real.sqrt ((s ^ 4 + a + b) / 2) := by
    have : ((s ^ 4 + a + b) / 2) = (s ^ 2 - r) ^ 2 := by linarith
    rw [this, Real.sqrt_sq hsr_nn]
  have hmono := g5_mono a b ha hb
  have hr_form : r = s ^ 2 - Real.sqrt (((s ^ 2) ^ 2 + a + b) / 2) := by
    have : (s ^ 2) ^ 2 = s ^ 4 := by ring
    rw [this]; linarith
  have hc_def : c = (1 ^ 2 + a + b) / 2 := by dsimp [c, c5]; ring
  have hc_pos : 1 / 2 ≤ c := by dsimp [c, c5]; linarith
  have hsqrt_le : a + b ≤ 1 → 0 ≤ 1 - Real.sqrt c := fun hle => by
    have hc1 : c ≤ 1 := by dsimp [c, c5]; linarith
    have : Real.sqrt c ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hc1
    linarith
  have hquad_pos : a + b ≤ 1 → 0 ≤ 1 + 6 * c + c ^ 2 - a * b := fun hle => by
    have hab : a * b ≤ 1 / 4 := by nlinarith [sq_nonneg (a - b)]
    nlinarith
  have hpow4_eq : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (p ^ 4 = q ^ 4 ↔ p = q) := fun p q hp hq => by
    constructor
    · intro h
      have hsq : (p ^ 2) ^ 2 = (q ^ 2) ^ 2 := by linarith
      have hpq2 : p ^ 2 = q ^ 2 := by nlinarith
      nlinarith
    · rintro rfl; rfl
  have hpow4_le : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → (p ^ 4 ≤ q ^ 4 ↔ p ≤ q) := fun p q hp hq => by
    constructor
    · intro h
      have hpq2 : p ^ 2 ≤ q ^ 2 := by nlinarith [sq_nonneg (p ^ 2 - q ^ 2)]
      nlinarith
    · intro h
      exact pow_le_pow_left₀ hp h 4
  have hexp4 : (1 - Real.sqrt c) ^ 4 = 1 + 6 * c + c ^ 2 - 4 * (1 + c) * Real.sqrt c := by
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt (by linarith)
    calc (1 - Real.sqrt c) ^ 4
        = 1 - 4 * Real.sqrt c + 6 * Real.sqrt c ^ 2 - 4 * (Real.sqrt c ^ 2) * Real.sqrt c +
            (Real.sqrt c ^ 2) ^ 2 := by ring
      _ = 1 + 6 * c + c ^ 2 - 4 * (1 + c) * Real.sqrt c := by rw [hsq]; ring
  have hr4 : r ^ 4 = a * b := by rw [← hu4, ← hv4]; dsimp [r]; ring
  have hsq_r : (4 * (1 + c) * Real.sqrt c) ^ 2 = 16 * c * (1 + c) ^ 2 := by
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt (by linarith)
    calc (4 * (1 + c) * Real.sqrt c) ^ 2 = 16 * (1 + c) ^ 2 * Real.sqrt c ^ 2 := by ring
      _ = 16 * c * (1 + c) ^ 2 := by rw [hsq]; ring
  have hs_le_ab : s ≤ 1 → a + b ≤ 1 := fun h => by
    have h1 : s ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hs h 4
    have h2 : a + b ≤ s ^ 4 := by
      rw [← hu4, ← hv4]; dsimp [s]
      have hterm : 0 ≤ 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 + 4 * u * v ^ 3 := by positivity
      linarith [show (u + v) ^ 4 = u ^ 4 + v ^ 4 + (4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 + 4 * u * v ^ 3) by ring]
    linarith
  constructor
  · constructor
    · intro h
      have hle := hs_le_ab h.le
      refine ⟨hle, ?_⟩
      have hrequal : r = 1 - Real.sqrt c := by
        rw [hr_form, hc_def, show s = 1 from h, one_pow]; norm_num
      have h4 : a * b = 1 + 6 * c + c ^ 2 - 4 * (1 + c) * Real.sqrt c := by
        rw [← hr4, hrequal, hexp4]
      have hlin : 4 * (1 + c) * Real.sqrt c = 1 + 6 * c + c ^ 2 - a * b := by linarith only [h4]
      rw [← hsq_r, hlin]
    · rintro ⟨hle, heq⟩
      have hlin : 4 * (1 + c) * Real.sqrt c = 1 + 6 * c + c ^ 2 - a * b := by
        have hl_nn : 0 ≤ 4 * (1 + c) * Real.sqrt c := by positivity
        have hr_nn : 0 ≤ 1 + 6 * c + c ^ 2 - a * b := hquad_pos hle
        exact (sq_eq_sq₀ hl_nn hr_nn).mp (by rw [hsq_r, heq])
      have h4 : r ^ 4 = (1 - Real.sqrt c) ^ 4 := by rw [hr4, hexp4]; linarith only [hlin]
      have hrequal : r = 1 - Real.sqrt c := (hpow4_eq _ _ hr (hsqrt_le hle)).mp h4
      have h1 : s ^ 2 - Real.sqrt (((s ^ 2) ^ 2 + a + b) / 2) =
          1 - Real.sqrt ((1 ^ 2 + a + b) / 2) := by
        rw [← hr_form, ← hc_def, hrequal]
      have hs2 : s ^ 2 = 1 :=
        le_antisymm ((hmono _ _ (sq_nonneg s) zero_le_one).mp h1.le)
          ((hmono _ _ zero_le_one (sq_nonneg s)).mp h1.ge)
      exact (sq_eq_sq₀ hs zero_le_one).mp (by simpa using hs2)
  · constructor
    · intro h
      have hle := hs_le_ab h
      refine ⟨hle, ?_⟩
      have hms : s ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hs h 2
      have hrle : r ≤ 1 - Real.sqrt c := by
        have := (hmono (s ^ 2) 1 (sq_nonneg s) zero_le_one).mpr hms
        rwa [← hr_form, ← hc_def] at this
      have h4 : a * b ≤ 1 + 6 * c + c ^ 2 - 4 * (1 + c) * Real.sqrt c := by
        rw [← hr4, ← hexp4]
        exact (hpow4_le _ _ hr (hsqrt_le hle)).mpr hrle
      have hlin : 4 * (1 + c) * Real.sqrt c ≤ 1 + 6 * c + c ^ 2 - a * b := by linarith only [h4]
      have hl_nn : 0 ≤ 4 * (1 + c) * Real.sqrt c := by positivity
      rw [← hsq_r]
      exact pow_le_pow_left₀ hl_nn hlin 2
    · rintro ⟨hle, hq⟩
      have hlin : 4 * (1 + c) * Real.sqrt c ≤ 1 + 6 * c + c ^ 2 - a * b := by
        have hl_nn : 0 ≤ 4 * (1 + c) * Real.sqrt c := by positivity
        have hr_nn : 0 ≤ 1 + 6 * c + c ^ 2 - a * b := hquad_pos hle
        exact (sq_le_sq₀ hl_nn hr_nn).mp (by rw [hsq_r]; exact hq)
      have h4 : r ^ 4 ≤ (1 - Real.sqrt c) ^ 4 := by rw [hr4, hexp4]; linarith only [hlin]
      have hrle : r ≤ 1 - Real.sqrt c := (hpow4_le _ _ hr (hsqrt_le hle)).mp h4
      have h1 : s ^ 2 - Real.sqrt (((s ^ 2) ^ 2 + a + b) / 2) ≤
          1 - Real.sqrt ((1 ^ 2 + a + b) / 2) := by
        rw [← hr_form, ← hc_def]; exact hrle
      have hs2 : s ^ 2 ≤ 1 := (hmono (s ^ 2) 1 (sq_nonneg s) zero_le_one).mp h1
      exact (sq_le_sq₀ hs zero_le_one).mp (by simpa using hs2)

private lemma case_p3_poly (x y : ℝ) :
    |x| ^ ((3 : ℝ) / 2) + |y| ^ ((3 : ℝ) / 2) = 1 ↔
      (0 ≤ x ∧ 0 ≤ y ∧ x ^ 3 + y ^ 3 ≤ 1 ∧ 4 * x ^ 3 * y ^ 3 = (x ^ 3 + y ^ 3 - 1) ^ 2) ∨
      (0 ≤ x ∧ y ≤ 0 ∧ x ^ 3 - y ^ 3 ≤ 1 ∧ -4 * x ^ 3 * y ^ 3 = (x ^ 3 - y ^ 3 - 1) ^ 2) ∨
      (x ≤ 0 ∧ 0 ≤ y ∧ -x ^ 3 + y ^ 3 ≤ 1 ∧ -4 * x ^ 3 * y ^ 3 = (-x ^ 3 + y ^ 3 - 1) ^ 2) ∨
      (x ≤ 0 ∧ y ≤ 0 ∧ -x ^ 3 - y ^ 3 ≤ 1 ∧ 4 * x ^ 3 * y ^ 3 = (-x ^ 3 - y ^ 3 - 1) ^ 2) := by
  rw [(case_p3 x y).1]
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    constructor
    · intro h; left; exact ⟨hx, hy, h⟩
    · rintro (⟨_, _, h⟩ | ⟨_, hy0, h⟩ | ⟨hx0, _, h⟩ | ⟨hx0, hy0, h⟩)
      · exact h
      · have hy' : y = 0 := by linarith
        subst hy'; exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · have hx' : x = 0 := by linarith
        subst hx'; exact ⟨by linarith [h.1], by linarith [h.2]⟩
      · have hx' : x = 0 := by linarith
        have hy' : y = 0 := by linarith
        subst hx'; subst hy'; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · push Not at hy
    rw [abs_of_nonneg hx, abs_of_neg hy]
    constructor
    · intro h; right; left; exact ⟨hx, hy.le, by ring_nf at h ⊢; exact h⟩
    · rintro (⟨_, hy0, _⟩ | ⟨_, _, h⟩ | ⟨hx0, _, h⟩ | ⟨hx0, _, h⟩)
      · linarith
      · ring_nf at h ⊢; exact h
      · linarith
      · have hx' : x = 0 := by linarith
        subst hx'; ring_nf at h ⊢; exact h
  · push Not at hx
    rw [abs_of_neg hx, abs_of_nonneg hy]
    constructor
    · intro h; right; right; left; exact ⟨hx.le, hy, by ring_nf at h ⊢; exact h⟩
    · rintro (⟨hx0, _⟩ | ⟨hx0, _⟩ | ⟨_, _, h⟩ | ⟨_, hy0, h⟩)
      · linarith
      · linarith
      · ring_nf at h ⊢; exact h
      · have hy' : y = 0 := by linarith
        subst hy'; ring_nf at h ⊢; exact h
  · push Not at hx hy
    rw [abs_of_neg hx, abs_of_neg hy]
    constructor
    · intro h; right; right; right; exact ⟨hx.le, hy.le, by ring_nf at h ⊢; exact h⟩
    · rintro (⟨hx0, _⟩ | ⟨hx0, _⟩ | ⟨_, hy0, _⟩ | ⟨_, _, h⟩)
      · linarith
      · linarith
      · linarith
      · ring_nf at h ⊢; exact h

private lemma unguarded_fails :
    4 * |(2 : ℝ)| ^ 3 * |(0 : ℝ)| ^ 3 ≤ (|(2 : ℝ)| ^ 3 + |(0 : ℝ)| ^ 3 - 1) ^ 2 ∧
      ¬ (|(2 : ℝ)| ^ ((3 : ℝ) / 2) + |(0 : ℝ)| ^ ((3 : ℝ) / 2) ≤ 1) := by
  constructor
  · norm_num
  · intro h
    have := ((case_p3 2 0).2.mp h).1
    norm_num at this

private lemma parent_equiv (x y : ℝ) :
    |x| ^ ((3 : ℝ) / 2) + |y| ^ ((3 : ℝ) / 2) = 1 ↔
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u ^ 2 = |x| ∧ v ^ 2 = |y| ∧ u ^ 3 + v ^ 3 = 1 := by
  have hsqrt : ∀ t : ℝ, 0 ≤ t → t ^ ((3 : ℝ) / 2) = (Real.sqrt t) ^ 3 := fun t ht => by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  constructor
  · intro h
    refine ⟨Real.sqrt |x|, Real.sqrt |y|, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
      Real.sq_sqrt (abs_nonneg x), Real.sq_sqrt (abs_nonneg y), ?_⟩
    rw [← hsqrt |x| (abs_nonneg x), ← hsqrt |y| (abs_nonneg y), h]
  · rintro ⟨u, v, hu, hv, hu2, hv2, hsum⟩
    have hux : u = Real.sqrt |x| := by rw [← hu2, Real.sqrt_sq hu]
    have hvy : v = Real.sqrt |y| := by rw [← hv2, Real.sqrt_sq hv]
    rw [hsqrt |x| (abs_nonneg x), hsqrt |y| (abs_nonneg y), ← hux, ← hvy, hsum]

end OMA.P_mo_435313_c2

theorem OMA.solution : type_of% @OMA.S_mo_435313_c2.main :=
  ⟨OMA.P_mo_435313_c2.case_p3,
   OMA.P_mo_435313_c2.case_p4,
   OMA.P_mo_435313_c2.case_p5,
   OMA.P_mo_435313_c2.case_p3_poly,
   OMA.P_mo_435313_c2.unguarded_fails,
   OMA.P_mo_435313_c2.parent_equiv⟩
