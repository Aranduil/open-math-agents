import OMAReductions.R_mo_281677_R1
import Mathlib

-- Credit: @Qwert-ly
-- Source: https://mathoverflow.net/questions/281677
-- Credit: @chenyangsu
-- Preserves upstream credits: @chenyangsu (statement), reduction author
-- Hayashida–Nishi and Hoffmann–Reede (arXiv:1909.05541, Cor. 2.25)
-- are the background references in the reduction.

open OMA.S_mo_281677

namespace OMA.MO281677

noncomputable section

private abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R
private abbrev Vec (R : Type) := Fin 2 → R

private def t : ℝ := Real.sqrt 2
private def k : ℝ := Real.sqrt t

private theorem tsq : t ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private theorem ksq : k ^ 2 = t := Real.sq_sqrt (Real.sqrt_nonneg _)
private theorem tp : 0 < t := by unfold t; positivity
private theorem kp : 0 < k := Real.sqrt_pos.2 tp

private theorem coeff {r : ℝ} (hr : Irrational r) (a b : ℤ)
    (h : (a : ℝ) + r * b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hn
    apply hr.ne_rational (-a) b
    apply (eq_div_iff (by exact_mod_cast hn : (b : ℝ) ≠ 0)).2
    push_cast
    linarith
  subst b
  simp at h
  exact ⟨h, rfl⟩

private theorem splitT (a b : ℤ) (h : (a : ℝ) + t * b = 0) :
    a = 0 ∧ b = 0 := coeff irrational_sqrt_two a b h

private theorem aniso (a b : ℤ) (h : a ^ 2 = 3 * b ^ 2) : a = 0 ∧ b = 0 := by
  have hi : Irrational (Real.sqrt 3) := by
    simpa using (show Nat.Prime 3 by decide).irrational_sqrt
  have he : (a : ℝ) ^ 2 = 3 * (b : ℝ) ^ 2 := by exact_mod_cast h
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz : ((a : ℝ) + Real.sqrt 3 * b) * ((a : ℝ) - Real.sqrt 3 * b) = 0 := by
    linear_combination he - (b : ℝ) ^ 2 * hs
  rcases mul_eq_zero.mp hz with h₁ | h₂
  · exact coeff hi a b h₁
  · have hh := coeff hi a (-b) (by push_cast; linarith)
    simpa using hh

private def z (x : ℝ) : ℂ := ⟨0, k * x⟩
private def period (x y u : ℝ) : Mat ℂ := !![z x, z y; z y, z u]
private def τ₁ : Mat ℂ := period 1 t 3
private def τ₂ : Mat ℂ := period (2 + t) (3 + 2 * t) (6 + 3 * t)

private theorem siegel (x y u : ℝ) (hx : 0 < x) (hd : x * u - y ^ 2 = 1) :
    InSiegelUpperHalfSpace (period x y u) := by
  constructor
  · unfold Matrix.IsSymm
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  intro v hv
  have hp : 0 < (x * v 0 + y * v 1) ^ 2 + v 1 ^ 2 := by
    by_cases h : v 1 = 0
    · have h₀ : v 0 ≠ 0 := by
        intro e
        apply hv
        funext i
        fin_cases i <;> simp [e, h]
      simp only [h, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sq_pos_of_ne_zero (mul_ne_zero hx.ne' h₀)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  refine pos_of_mul_pos_right ?_ hx.le
  rw [show x * (∑ i : Fin 2, ∑ j : Fin 2, v i * (period x y u i j).im * v j) =
      k * ((x * v 0 + y * v 1) ^ 2 + v 1 ^ 2) by
    simp [Fin.sum_univ_two, period, z]
    linear_combination k * (v 1) ^ 2 * hd]
  exact mul_pos kp hp

private theorem first_siegel : InSiegelUpperHalfSpace τ₁ :=
  siegel 1 t 3 (by norm_num) (by linarith [tsq])

private theorem second_siegel : InSiegelUpperHalfSpace τ₂ :=
  siegel (2 + t) (3 + 2 * t) (6 + 3 * t) (by linarith [tp]) (by linear_combination -tsq)

-- The imaginary lattice is carried to the second one by W, with no
-- change of the imaginary generators on the right.
private def W : Mat ℂ := !![2, 1; 3, 2]
private def V : Mat ℂ := !![2, -1; -3, 2]

private theorem WV : W * V = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, W, V, Matrix.one_apply]

private theorem VW : V * W = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, W, V, Matrix.one_apply]

private theorem periods : W * τ₁ = τ₂ := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [W, τ₁, τ₂, period, z, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem iso : IsIsomorphicAbelianSurface τ₁ τ₂ := by
  refine ⟨⟨W, V, WV, VW⟩, ?_⟩
  intro v
  change v ∈ periodLattice τ₁ ↔ W.mulVec v ∈ periodLattice τ₂
  constructor
  · rintro ⟨m, n, hv⟩
    refine ⟨m, ![2 * n 0 + n 1, 3 * n 0 + 2 * n 1], ?_⟩
    rw [hv, Matrix.mulVec_add, Matrix.mulVec_mulVec, periods]
    congr 1
    funext i
    fin_cases i <;> simp [W, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  · rintro ⟨m, n, hv⟩
    have hV : V * τ₂ = τ₁ := by rw [← periods, ← mul_assoc, VW, one_mul]
    have he : v = V.mulVec (W.mulVec v) := by
      rw [Matrix.mulVec_mulVec, VW, Matrix.one_mulVec]
    refine ⟨m, ![2 * n 0 - n 1, -3 * n 0 + 2 * n 1], ?_⟩
    rw [he, hv, Matrix.mulVec_add, Matrix.mulVec_mulVec, hV]
    congr 1
    funext i
    fin_cases i <;> simp [V, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
      sub_eq_add_neg]

private def point (m n : Vec ℤ) : Vec ℂ :=
  τ₁.mulVec (fun i => (m i : ℂ)) + fun i => (n i : ℂ)

private theorem point_re (m n : Vec ℤ) (i : Fin 2) :
    (point m n i).re = (n i : ℝ) := by
  fin_cases i <;> simp [point, τ₁, period, z, Matrix.vecHead, Matrix.vecTail,
    Complex.mul_re]

private theorem point_im₀ (m n : Vec ℤ) :
    (point m n 0).im = k * ((m 0 : ℝ) + t * (m 1 : ℝ)) := by
  simp [point, τ₁, period, z, Matrix.vecHead, Matrix.vecTail, Complex.mul_im]
  ring

private theorem point_im₁ (m n : Vec ℤ) :
    (point m n 1).im = k * (t * (m 0 : ℝ) + 3 * (m 1 : ℝ)) := by
  simp [point, τ₁, period, z, Matrix.vecHead, Matrix.vecTail, Complex.mul_im]
  ring

private def minor (m n : Vec ℤ) : ℤ := m 0 * n 1 - m 1 * n 0

private def mixed (m n p q : Vec ℤ) (i j : Fin 2) : ℤ :=
  n i * p j - q i * m j

-- Real part of the complex determinant. The determinant of the imaginary
-- period matrix is irrational, so both integral minors vanish.
private theorem real_minor (m n p q : Vec ℤ)
    (h : point m n 0 * point p q 1 = point m n 1 * point p q 0) :
    minor n q = 0 := by
  have e := congrArg Complex.re h
  simp only [Complex.mul_re, point_re, point_im₀, point_im₁] at e
  have hh : (minor n q : ℝ) - k ^ 2 * (3 - t ^ 2) * (minor m p : ℝ) = 0 := by
    unfold minor
    push_cast
    linear_combination e
  rw [ksq, tsq] at hh
  refine (splitT (minor n q) (-minor m p) ?_).1
  push_cast
  linarith only [hh]

-- The imaginary part puts the mixed minors in a two-dimensional space.
-- The determinant on this space is the norm from the real quadratic field.
private theorem imag_minor (m n p q : Vec ℤ)
    (h : point m n 0 * point p q 1 = point m n 1 * point p q 0) :
    3 * mixed m n p q 0 1 - mixed m n p q 1 0 = 0 ∧
      mixed m n p q 0 0 - mixed m n p q 1 1 = 0 := by
  have e := congrArg Complex.im h
  simp only [Complex.mul_im, point_re, point_im₀, point_im₁] at e
  apply splitT
  apply mul_left_cancel₀ kp.ne'
  unfold mixed
  push_cast
  linear_combination e

private theorem all_mixed (m n p q : Vec ℤ)
    (h : point m n 0 * point p q 1 = point m n 1 * point p q 0) :
    ∀ i j, mixed m n p q i j = 0 := by
  let L := mixed m n p q
  have hd : L 0 0 * L 1 1 - L 0 1 * L 1 0 = minor n q * minor m p := by
    dsimp [L, mixed, minor]
    ring
  rw [real_minor m n p q h, zero_mul] at hd
  obtain ⟨h₁, h₂⟩ := imag_minor m n p q h
  have he : L 1 0 = 3 * L 0 1 := (sub_eq_zero.mp h₁).symm
  have hf : L 1 1 = L 0 0 := (sub_eq_zero.mp h₂).symm
  rw [he, hf] at hd
  obtain ⟨ha, hb⟩ := aniso (L 0 0) (L 0 1) (by linear_combination hd)
  change ∀ i j, L i j = 0
  intro i j
  fin_cases i <;> fin_cases j <;> simp [he, hf, ha, hb]

private theorem coord_zero (m n p q : Vec ℤ)
    (h : point m n 0 * point p q 1 = point m n 1 * point p q 0) (i : Fin 2) :
    (point m n i * starRingEnd ℂ (point p q i)).im = 0 := by
  have e : ∀ k j : Fin 2, (n k : ℝ) * p j - (q k : ℝ) * m j = 0 := by
    intro k j
    have hj := all_mixed m n p q h k j
    unfold mixed at hj
    exact_mod_cast hj
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, point_re]
  fin_cases i
  · have e₀ := e 0 0
    have e₁ := e 0 1
    change (n 0 : ℝ) * -(point p q 0).im + (point m n 0).im * (q 0 : ℝ) = 0
    rw [point_im₀, point_im₀]
    linear_combination -k * e₀ - k * t * e₁
  · have e₀ := e 1 0
    have e₁ := e 1 1
    change (n 1 : ℝ) * -(point p q 1).im + (point m n 1).im * (q 1 : ℝ) = 0
    rw [point_im₁, point_im₁]
    linear_combination -k * t * e₀ - 3 * k * e₁

private theorem simplicity : IsSimpleAbelianSurface τ₁ := by
  rintro ⟨w, hw, a, b, hab, ⟨m, n, ha⟩, ⟨p, q, hb⟩⟩
  change a • w = point m n at ha
  change b • w = point p q at hb
  have h : point m n 0 * point p q 1 = point m n 1 * point p q 0 := by
    rw [← ha, ← hb]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  apply hw
  funext i
  have hz := coord_zero m n p q h i
  rw [← ha, ← hb] at hz
  simp only [Pi.smul_apply, smul_eq_mul] at hz
  have hm : (a * starRingEnd ℂ b).im * Complex.normSq (w i) = 0 := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im] at hz ⊢
    linear_combination hz
  by_contra hn
  exact (mul_ne_zero hab (Complex.normSq_pos.mpr hn).ne') hm

-- Real parts in the block equation give integral entries of minus
-- k² times a polynomial in t. Its irrational coefficient must vanish.
private theorem extractB (u v w c : ℤ)
    (h : k ^ 2 * ((u : ℝ) + t * v + t ^ 2 * w) + c = 0) :
    u + 2 * w = 0 := by
  rw [ksq, tsq] at h
  refine (splitT (2 * v + c) (u + 2 * w) ?_).2
  push_cast
  linear_combination h - (v : ℝ) * tsq

private def liftZ (A : Mat ℤ) : Mat ℂ := A.map (Int.cast : ℤ → ℂ)

private def blocks (A B C D : Mat ℤ) : Prop :=
  (τ₂ * liftZ B + liftZ D) * τ₁ = τ₂ * liftZ A + liftZ C

private theorem vanishB (A B C D : Mat ℤ) (h : blocks A B C D) : B = 0 := by
  unfold blocks at h
  have e₀₀ := congrArg (fun N : Mat ℂ => (N 0 0).re) h
  have e₀₁ := congrArg (fun N : Mat ℂ => (N 0 1).re) h
  have e₁₀ := congrArg (fun N : Mat ℂ => (N 1 0).re) h
  have e₁₁ := congrArg (fun N : Mat ℂ => (N 1 1).re) h
  simp [Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, liftZ,
    Matrix.map_apply, τ₁, τ₂, period, z, Complex.mul_re] at e₀₀ e₀₁ e₁₀ e₁₁
  have h₀₀ := extractB (2 * B 0 0 + 3 * B 1 0)
    (B 0 0 + 2 * B 0 1 + 2 * B 1 0 + 3 * B 1 1)
    (B 0 1 + 2 * B 1 1) (C 0 0) (by push_cast; linarith only [e₀₀])
  have h₀₁ := extractB (6 * B 0 1 + 9 * B 1 1)
    (2 * B 0 0 + 3 * B 0 1 + 3 * B 1 0 + 6 * B 1 1)
    (B 0 0 + 2 * B 1 0) (C 0 1) (by push_cast; linarith only [e₀₁])
  have h₁₀ := extractB (3 * B 0 0 + 6 * B 1 0)
    (2 * B 0 0 + 3 * B 0 1 + 3 * B 1 0 + 6 * B 1 1)
    (2 * B 0 1 + 3 * B 1 1) (C 1 0) (by push_cast; linarith only [e₁₀])
  have h₁₁ := extractB (9 * B 0 1 + 18 * B 1 1)
    (3 * B 0 0 + 6 * B 0 1 + 6 * B 1 0 + 9 * B 1 1)
    (2 * B 0 0 + 3 * B 1 0) (C 1 1) (by push_cast; linarith only [e₁₁])
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.zero_apply] <;>
    linarith only [h₀₀, h₀₁, h₁₀, h₁₁]

private theorem extractD (u v : ℤ) (h : k * ((u : ℝ) + t * v) = 0) : u = 0 :=
  (splitT u v ((mul_eq_zero.mp h).resolve_left kp.ne')).1

-- Only the first column of the imaginary part is needed.
private theorem columnD (A B C D : Mat ℤ) (h : blocks A B C D) :
    D 0 0 = 2 * A 0 0 + 3 * A 1 0 ∧ D 1 0 = 3 * A 0 0 + 6 * A 1 0 := by
  unfold blocks at h
  have e₀ := congrArg (fun N : Mat ℂ => (N 0 0).im) h
  have e₁ := congrArg (fun N : Mat ℂ => (N 1 0).im) h
  simp [Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_two, liftZ,
    Matrix.map_apply, τ₁, τ₂, period, z, Complex.mul_im] at e₀ e₁
  constructor
  · apply sub_eq_zero.mp
    refine extractD _ (D 0 1 - (A 0 0 + 2 * A 1 0)) ?_
    push_cast
    linear_combination e₀
  · apply sub_eq_zero.mp
    refine extractD _ (D 1 1 - (2 * A 0 0 + 3 * A 1 0)) ?_
    push_cast
    linear_combination e₁

private theorem inequivalent : ¬ IsIsomorphicPPAS τ₁ τ₂ := by
  rintro ⟨M, A, B, C, D, _, _, hs, h₁, h₂⟩
  rw [h₂] at h₁
  have h : blocks A B C D := h₁
  obtain ⟨hd, he⟩ := columnD A B C D h
  rw [vanishB A B C D h, mul_zero, sub_zero] at hs
  have e := congrArg (fun N : Mat ℤ => N 0 0) hs
  simp [Matrix.mul_apply, Fin.sum_univ_two, hd, he] at e
  have bad : 2 * (A 0 0 ^ 2 + 3 * A 0 0 * A 1 0 + 3 * A 1 0 ^ 2) = 1 := by
    linear_combination e
  clear * - bad
  omega

end

theorem witness : OMA.R_mo_281677_R1.H1 :=
  ⟨τ₁, τ₂, first_siegel, second_siegel, simplicity, iso, inequivalent⟩

end OMA.MO281677

theorem OMA.solution : OMA.R_mo_281677_R1.H1 := by
  exact OMA.MO281677.witness
