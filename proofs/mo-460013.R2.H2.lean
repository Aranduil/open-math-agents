import OMAReductions.R_mo_460013_R2
import Mathlib

open Matrix Finset Complex
open scoped BigOperators Matrix ComplexConjugate Classical

noncomputable section

namespace OMA.P_mo_460013_R2_H2

open OMA.S_mo_460013

-- ============================================================================
-- MODULE 1: Fourier diagonalization, Cayley transform, and submatrix det
-- ============================================================================

private theorem skew_quadratic_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : Qᵀ = -Q) (x : ι → ℝ) : x ⬝ᵥ (Q *ᵥ x) = 0 := by
  have h := Matrix.dotProduct_transpose_mulVec Q x x
  rw [hQ, neg_mulVec, dotProduct_neg] at h
  linarith

private theorem det_mix_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ)
    (hQ : Qᵀ = -Q) {a b : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix ι ι ℝ) + b • Q).det ≠ 0 := by
  intro hh
  obtain ⟨v, hv, heq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hh
  have hz := congrArg (fun w => v ⬝ᵥ w) heq
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_zero, smul_eq_mul, skew_quadratic_zero Q hQ, mul_zero, add_zero] at hz
  have hvv : 0 < v ⬝ᵥ v := by
    unfold dotProduct
    obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
    exact sum_pos' (fun i _ => mul_self_nonneg (v i)) ⟨k, mem_univ _, mul_self_pos.mpr hk⟩
  exact (mul_pos ha hvv).ne' hz

private theorem det_pos_on_segment {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : 0 < A.det)
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, (((1 - t) • A) + t • B).det ≠ 0) : 0 < B.det := by
  by_contra! hB
  let f (t : ℝ) := (((1 - t) • A) + t • B).det
  have hcont : Continuous f := by unfold f; fun_prop
  have hf0 : f 0 = A.det := by simp [f]
  have hf1 : f 1 = B.det := by simp [f]
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 1) (f 0) from ⟨hf1 ▸ hB, hf0 ▸ hA.le⟩)
  exact hn t ht hzero

private theorem one_plus_skew_det_pos {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℝ) (hQ : Qᵀ = -Q) : 0 < (1 + Q).det := by
  apply det_pos_on_segment 1 _ (by simp)
  intro t ht
  have h : ((1 - t) • (1 : Matrix ι ι ℝ)) + t • (1 + Q) =
      (1 : ℝ) • (1 : Matrix ι ι ℝ) + t • Q := by
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel]
  rw [h]
  exact det_mix_ne_zero Q hQ zero_lt_one

private def E (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * I)

private theorem E_add (x y : ℝ) : E (x + y) = E x * E y := by
  simp [E, add_mul, Complex.exp_add]

private theorem E_star (x : ℝ) : star (E x) = E (-x) := by
  simp [E, ← Complex.exp_conj, mul_comm]

private theorem E_zero : E 0 = 1 := by simp [E]

private theorem E_sin (x : ℝ) : E x - E (-x) = (2 * I) * (Real.sin x : ℂ) := by
  have h (y : ℝ) : E y = (Real.cos y : ℂ) + (Real.sin y : ℂ) * I := Complex.exp_ofReal_mul_I y
  rw [h, h, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private theorem E_int_period (d : ℤ) : E (2 * Real.pi * d) = 1 := by
  unfold E
  push_cast
  have h := Complex.exp_int_mul (2 * (Real.pi : ℂ) * I) d
  rw [Complex.exp_two_pi_mul_I, _root_.one_zpow] at h
  convert h using 2
  ring

private theorem E_int_half (d : ℤ) : E (Real.pi * d) = (-1 : ℂ) ^ d := by
  unfold E
  push_cast
  have h := Complex.exp_int_mul ((Real.pi : ℂ) * I) d
  rw [Complex.exp_pi_mul_I] at h
  convert h using 2
  ring

private theorem phase_telescoping (N : ℕ) (a : ℝ) :
    ∑ k ∈ range N, (E ((2 * (k : ℝ) + 2 - N) * a) - E ((2 * (k : ℝ) - N) * a)) =
      E ((N : ℝ) * a) - E (-(N : ℝ) * a) := by
  have aux (n : ℕ) : ∑ k ∈ range n, (E ((2 * (k : ℝ) + 2 - N) * a) - E ((2 * (k : ℝ) - N) * a)) =
      E ((2 * (n : ℝ) - N) * a) - E (-(N : ℝ) * a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      have hn : (2 * ((n : ℝ) + 1) - N) * a = (2 * (n : ℝ) + 2 - N) * a := by ring
      rw [hn]
      abel
  convert aux N using 3
  ring

private def phase (N : ℕ) (i : Fin N) : ℝ := Real.pi / N * (2 * i.val + 1 - N)

private theorem sine_kernel {N : ℕ} (hN : 0 < N) (t : ℝ) :
    (∑ k : Fin N, E (phase N k * t)) * (Real.sin (Real.pi / N * t) : ℂ) =
      (Real.sin (Real.pi * t) : ℂ) := by
  let a := Real.pi / (N : ℝ) * t
  have hNr : (N : ℝ) ≠ 0 := by positivity
  have ha : (N : ℝ) * a = Real.pi * t := by dsimp [a]; field_simp
  have has : ∑ k : Fin N, E (phase N k * t) * (E a - E (-a)) =
      E ((N : ℝ) * a) - E (-(N : ℝ) * a) := by
    unfold phase
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ => E ((Real.pi / (N : ℝ) * (2 * (k : ℝ) + 1 - N)) * t) * (E a - E (-a))) N]
    calc
      _ = ∑ k ∈ range N, (E ((2 * (k : ℝ) + 2 - N) * a) - E ((2 * (k : ℝ) - N) * a)) := by
        apply sum_congr rfl
        intro k _
        rw [mul_sub, ← E_add, ← E_add]
        congr 2 <;> dsimp [a] <;> ring
      _ = _ := phase_telescoping N a
  rw [← sum_mul, E_sin, neg_mul, E_sin, ha] at has
  apply mul_left_cancel₀ (show (2 * I : ℂ) ≠ 0 by simp)
  linear_combination has

private theorem sin_nonzero_between {x : ℝ} (h₁ : -Real.pi < x) (h₂ : x < Real.pi) (h₃ : x ≠ 0) :
    Real.sin x ≠ 0 := by
  rcases h₃.lt_or_gt with hn | hp
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt hn h₁).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi hp h₂).ne'

private theorem E_sin_ortho {N : ℕ} (hN : 0 < N) {t : ℝ} (h₁ : -(N : ℝ) < t) (h₂ : t < N)
    (h₃ : t ≠ 0) (hs : Real.sin (Real.pi * t) = 0) : ∑ k : Fin N, E (phase N k * t) = 0 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNr
  have hrel : Real.pi / (N : ℝ) * N = Real.pi := div_mul_cancel₀ _ hNr.ne'
  have hA : Real.sin (Real.pi / (N : ℝ) * t) ≠ 0 := by
    apply sin_nonzero_between _ _ (mul_ne_zero hpos.ne' h₃)
    · nth_rw 1 [← hrel]
      rw [← mul_neg]
      exact mul_lt_mul_of_pos_left h₁ hpos
    · nth_rw 2 [← hrel]
      exact mul_lt_mul_of_pos_left h₂ hpos
  have hh := sine_kernel hN t
  rw [hs, Complex.ofReal_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_right (by exact_mod_cast hA)

private def wave (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i k => E ((phase N k + Real.pi) * i.val)

private def symb (N : ℕ) (a : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((N : ℂ)⁻¹) • (wave N * diagonal a * (wave N)ᴴ)

private theorem symb_entry (N : ℕ) (a : Fin N → ℂ) (i j : Fin N) :
    symb N a i j = (N : ℂ)⁻¹ * ∑ k : Fin N,
      E ((phase N k + Real.pi) * ((i.val : ℝ) - j.val)) * a k := by
  unfold symb
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [mul_apply]
  simp only [mul_diagonal, conjTranspose_apply, wave, E_star]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [mul_right_comm, ← E_add]
  congr 2
  ring

private theorem wave_right {N : ℕ} (hN : 0 < N) :
    wave N * (wave N)ᴴ = (N : ℂ) • (1 : Matrix _ _ ℂ) := by
  ext i j
  simp only [mul_apply, conjTranspose_apply, wave, E_star, ← E_add,
    Matrix.smul_apply, smul_eq_mul, one_apply]
  by_cases h : i = j
  · subst j
    simp [E_zero]
  · rw [if_neg h, mul_zero]
    let t : ℝ := (i.val : ℝ) - j.val
    have ht : t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast fun hc => h (Fin.ext hc))
    have hb (k : Fin N) : (phase N k + Real.pi) * i.val + -((phase N k + Real.pi) * j.val) =
        phase N k * t + Real.pi * t := by dsimp [t]; ring
    simp_rw [hb, E_add, ← sum_mul]
    let d : ℤ := (i.val : ℤ) - j.val
    have hd : (d : ℝ) = t := by dsimp [t, d]; push_cast; rfl
    rw [E_sin_ortho hN _ _ ht (by rw [← hd, mul_comm]; exact Real.sin_int_mul_pi d), zero_mul]
    · dsimp [t]
      have hi : (i.val : ℝ) < N := by exact_mod_cast i.isLt
      have hj : (j.val : ℝ) < N := by exact_mod_cast j.isLt
      linarith [show (0 : ℝ) ≤ i.val by positivity]
    · dsimp [t]
      linarith [show (i.val : ℝ) < N by exact_mod_cast i.isLt, show (0 : ℝ) ≤ j.val by positivity]

private def backWave (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := (N : ℂ)⁻¹ • (wave N)ᴴ

private theorem wave_back {N : ℕ} (hN : 0 < N) : wave N * backWave N = 1 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [backWave, Matrix.mul_smul, wave_right hN, smul_smul, inv_mul_cancel₀ hNc, one_smul]

private theorem back_wave {N : ℕ} (hN : 0 < N) : backWave N * wave N = 1 :=
  mul_eq_one_comm.mp (wave_back hN)

private theorem symb_eq (N : ℕ) (a : Fin N → ℂ) : symb N a = wave N * diagonal a * backWave N := by
  rw [backWave, Matrix.mul_smul, symb]

private theorem symb_one {N : ℕ} (hN : 0 < N) : symb N 1 = 1 := by
  rw [symb_eq, show diagonal (1 : Fin N → ℂ) = 1 from diagonal_one, mul_one, wave_back hN]

private theorem symb_mul {N : ℕ} (hN : 0 < N) (a b : Fin N → ℂ) :
    symb N a * symb N b = symb N (a * b) := by
  simp only [symb_eq, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (backWave N), back_wave hN, one_mul,
    ← Matrix.mul_assoc (diagonal a), diagonal_mul_diagonal]
  rfl

private theorem symb_add {N : ℕ} (a b : Fin N → ℂ) :
    symb N (a + b) = symb N a + symb N b := by
  have h : diagonal (a + b) = diagonal a + diagonal b := by
    ext i j; by_cases e : i = j <;> simp [e]
  simp only [symb_eq, h, mul_add, add_mul]

private theorem symb_sub {N : ℕ} (a b : Fin N → ℂ) :
    symb N (a - b) = symb N a - symb N b := by
  have h : diagonal (a - b) = diagonal a - diagonal b := by
    ext i j; by_cases e : i = j <;> simp [e]
  simp only [symb_eq, h, mul_sub, sub_mul]

private theorem phase_bounds {N : ℕ} (k : Fin N) : -Real.pi < phase N k ∧ phase N k < Real.pi := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast k.pos
  have hpos : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hNr
  have hmul : Real.pi / (N : ℝ) * N = Real.pi := div_mul_cancel₀ _ hNr.ne'
  have hk : (k.val : ℝ) + 1 ≤ N := by exact_mod_cast k.isLt
  have hk' : (0 : ℝ) ≤ k.val := by positivity
  unfold phase
  constructor
  · calc -Real.pi = (Real.pi / (N : ℝ)) * (-(N : ℝ)) := by rw [mul_neg, hmul]
      _ < (Real.pi / (N : ℝ)) * (2 * (k.val : ℝ) + 1 - N) :=
        mul_lt_mul_of_pos_left (by linarith) hpos
  · calc _ < (Real.pi / (N : ℝ)) * (N : ℝ) := mul_lt_mul_of_pos_left (by linarith) hpos
      _ = Real.pi := hmul

private def halfSymbol (N : ℕ) (k : Fin N) : ℂ := E (phase N k / 2)
private def cayley (N : ℕ) (k : Fin N) : ℂ := -(Real.tan (phase N k / 4) : ℂ) * I

private theorem scalar_cayley {N : ℕ} (k : Fin N) :
    halfSymbol N k * (1 + cayley N k) = 1 - cayley N k := by
  let x := phase N k / 4
  have hphase := phase_bounds k
  have hcos : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo
    ⟨by dsimp [x]; linarith [hphase.1, Real.pi_pos],
     by dsimp [x]; linarith [hphase.2, Real.pi_pos]⟩).ne'
  change E (phase N k / 2) * (1 + -(Real.tan x : ℂ) * I) = 1 - -(Real.tan x : ℂ) * I
  rw [show phase N k / 2 = x + x by dsimp [x]; ring, E_add]
  simp only [E, Complex.exp_ofReal_mul_I, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
  have hc : (Real.cos x : ℂ) ≠ 0 := by exact_mod_cast hcos
  have hs : (Real.cos x : ℂ)^2 + (Real.sin x : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq x
  have hi : I^2 = -1 := Complex.I_sq
  field_simp [hc]
  linear_combination (Real.cos x + (Real.sin x : ℂ) * I) * hs +
    (-(Real.sin x : ℂ)^2 * (Real.cos x + (Real.sin x : ℂ) * I)) * hi

private theorem coupling_fourier {N : ℕ} (hN : 0 < N) :
    symb N (halfSymbol N) = (coupling N).map Complex.ofReal := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  ext i j
  rw [symb_entry]
  let d : ℤ := (i.val : ℤ) - j.val
  let t : ℝ := (i.val : ℝ) - j.val + 1/2
  have hd : (d : ℝ) = (i.val : ℝ) - j.val := by dsimp [d]; push_cast; rfl
  have hh (k : Fin N) : (phase N k + Real.pi) * ((i.val : ℝ) - j.val) + phase N k / 2 =
      Real.pi * d + phase N k * t := by rw [hd]; dsimp [t]; ring
  simp_rw [halfSymbol, ← E_add, hh, E_add, ← mul_sum]
  have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ i.val := by positivity
  have hj0 : (0 : ℝ) ≤ j.val := by positivity
  have ht0 : t ≠ 0 := by
    intro h
    have h' : (2 * d + 1 : ℤ) = 0 := by
      exact_mod_cast (show 2 * (d : ℝ) + 1 = 0 by rw [hd]; dsimp [t] at h; linarith)
    omega
  have hPi : Real.pi / (N : ℝ) * N = Real.pi := div_mul_cancel₀ _ hNr.ne'
  have hsc : (Real.sin (Real.pi / (N : ℝ) * t) : ℂ) ≠ 0 := by
    exact_mod_cast sin_nonzero_between
      (show -Real.pi < Real.pi / (N : ℝ) * t by
        nth_rw 1 [← hPi]; rw [← mul_neg]
        apply mul_lt_mul_of_pos_left _ (by positivity); dsimp [t]; linarith)
      (show Real.pi / (N : ℝ) * t < Real.pi by
        nth_rw 2 [← hPi]; apply mul_lt_mul_of_pos_left _ (by positivity); dsimp [t]; linarith)
      (mul_ne_zero (by positivity) ht0)
  have hsp : (Real.sin (Real.pi * t) : ℂ) = E (Real.pi * d) := by
    rw [show Real.pi * t = (d : ℝ) * Real.pi + Real.pi / 2 by rw [hd]; dsimp [t]; ring,
      Real.sin_add_pi_div_two, Real.cos_int_mul_pi, E_int_half]
    simp
  have hsq : E (Real.pi * d) * E (Real.pi * d) = 1 := by
    rw [← E_add, show Real.pi * (d : ℝ) + Real.pi * d = 2 * Real.pi * d by ring, E_int_period]
  have h := sine_kernel hN t
  rw [hsp] at h
  have hsum : (∑ k : Fin N, E (phase N k * t)) =
      E (Real.pi * d) / (Real.sin (Real.pi / (N : ℝ) * t) : ℂ) := (eq_div_iff hsc).mpr h
  rw [hsum, ← mul_div_assoc, hsq]
  change _ = ((1 / ((N : ℝ) * Real.sin (Real.pi / (N : ℝ) * t)) : ℝ) : ℂ)
  push_cast
  field_simp

private theorem symb_smul {N : ℕ} (a : Fin N → ℂ) (c : ℂ) :
    c • symb N a = symb N (fun i => c * a i) := by
  have h : diagonal (fun i => c * a i) = c • diagonal a := by
    ext i j; by_cases e : i = j <;> simp [e]
  simp only [symb_eq, h, Matrix.mul_smul, Matrix.smul_mul]

private theorem ct_diag {ι : Type} [DecidableEq ι] (a : ι → ℂ) :
    (diagonal a)ᴴ = diagonal (fun i => star (a i)) := by
  ext i j
  by_cases h : i = j
  · subst j; simp [conjTranspose_apply]
  · simp [h, Ne.symm h, conjTranspose_apply]

private theorem star_nat (N : ℕ) : star (N : ℂ) = (N : ℂ) := by
  change (starRingEnd ℂ) (N : ℂ) = (N : ℂ)
  exact map_natCast _ _

private theorem symb_conjTranspose {N : ℕ} (a : Fin N → ℂ) :
    (symb N a)ᴴ = symb N (fun i => star (a i)) := by
  simp only [symb, conjTranspose_smul, star_inv₀, star_nat, conjTranspose_mul,
    conjTranspose_conjTranspose, ct_diag, Matrix.mul_assoc]

private theorem phase_reverse {N : ℕ} (k : Fin N) : phase N k.rev = -phase N k := by
  have hr : (k.rev.val : ℝ) = N - 1 - k.val := by
    rw [Fin.val_rev]
    push_cast [Nat.cast_sub (show k.val + 1 ≤ N from k.isLt),
      Nat.cast_sub (show 1 ≤ N from k.pos)]
    ring
  unfold phase
  rw [hr]
  ring

private theorem E_reverse {N : ℕ} (k : Fin N) (d : ℤ) :
    E ((phase N k.rev + Real.pi) * d) = star (E ((phase N k + Real.pi) * d)) := by
  rw [phase_reverse, E_star, show (-phase N k + Real.pi) * (d : ℝ) =
      -((phase N k + Real.pi) * d) + 2 * Real.pi * d by ring, E_add, E_int_period, mul_one]

private theorem cayley_star {N : ℕ} (k : Fin N) : star (cayley N k) = -cayley N k := by
  simp only [cayley, star_mul, star_neg, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem cayley_reverse {N : ℕ} (k : Fin N) : cayley N k.rev = star (cayley N k) := by
  rw [cayley_star]
  simp [cayley, phase_reverse, neg_div, Real.tan_neg]

private theorem real_symb {N : ℕ} (i j : Fin N) :
    star (symb N (cayley N) i j) = symb N (cayley N) i j := by
  rw [symb_entry]
  let d : ℤ := (i.val : ℤ) - j.val
  have hd : (i.val : ℝ) - j.val = (d : ℝ) := by dsimp [d]; push_cast; rfl
  rw [hd]
  change (starRingEnd ℂ) ((N : ℂ)⁻¹ * ∑ k : Fin N, E ((phase N k + Real.pi) * d) * cayley N k) = _
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  congr 1
  calc _ = ∑ k : Fin N, E ((phase N k.rev + Real.pi) * d) * cayley N k.rev := by
        apply sum_congr rfl
        intro k _
        change star (E ((phase N k + Real.pi) * d) * cayley N k) = _
        rw [star_mul, E_reverse, cayley_reverse, mul_comm]
    _ = _ := Equiv.sum_comp Fin.revPerm (fun k : Fin N => E ((phase N k + Real.pi) * d) * cayley N k)

private def qReal (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := (symb N (cayley N)).map Complex.re

private theorem qReal_map (N : ℕ) : (qReal N).map Complex.ofReal = symb N (cayley N) := by
  ext i j
  change ((symb N (cayley N) i j).re : ℂ) = _
  apply Complex.ext
  · simp
  · have h := congrArg Complex.im (real_symb i j)
    simp only [Complex.star_def, Complex.conj_im] at h
    simp
    linarith

private theorem qReal_skew (N : ℕ) : (qReal N)ᵀ = -qReal N := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (M i j).re) (symb_conjTranspose (cayley N))
  have he : symb N (fun k => star (cayley N k)) = -symb N (cayley N) := by
    simp_rw [cayley_star, ← neg_one_mul (cayley N _), ← symb_smul, neg_one_smul]
  rw [he] at h
  simpa [qReal, conjTranspose_apply, Complex.star_def] using h

private theorem real_cayley_eq {N : ℕ} (hN : 0 < N) :
    coupling N * (1 + qReal N) = 1 - qReal N := by
  apply Matrix.map_injective Complex.ofReal_injective
  change (coupling N * (1 + qReal N)).map ⇑Complex.ofRealHom =
    (1 - qReal N).map ⇑Complex.ofRealHom
  rw [Matrix.map_mul]
  have hadd : (1 + qReal N).map ⇑Complex.ofRealHom = 1 + (qReal N).map ⇑Complex.ofRealHom := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hsub : (1 - qReal N).map ⇑Complex.ofRealHom = 1 - (qReal N).map ⇑Complex.ofRealHom := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hadd, hsub]
  change (coupling N).map Complex.ofReal * (1 + (qReal N).map Complex.ofReal) =
    1 - (qReal N).map Complex.ofReal
  rw [qReal_map, ← coupling_fourier hN, ← symb_one hN, ← symb_add, symb_mul hN, ← symb_sub]
  congr 1
  funext k
  exact scalar_cayley k

private theorem coupling_det_one {N : ℕ} (hN : 0 < N) : (coupling N).det = 1 := by
  have hcay := real_cayley_eq hN
  have hskew := qReal_skew N
  have hpos := one_plus_skew_det_pos (qReal N) hskew
  have hT : (1 + qReal N)ᵀ = 1 - qReal N := by
    rw [transpose_add, transpose_one, hskew, sub_eq_add_neg]
  have hdet := congrArg Matrix.det hcay
  rw [det_mul, ← hT, det_transpose] at hdet
  exact mul_right_cancel₀ hpos.ne' (by simpa using hdet)

private theorem coupling_ortho {N : ℕ} (hN : 0 < N) :
    (coupling N)ᵀ * coupling N = 1 := by
  let C := coupling N
  let Q := qReal N
  have hcay : C * (1 + Q) = 1 - Q := real_cayley_eq hN
  have hskew : Qᵀ = -Q := qReal_skew N
  have hpos : 0 < (1 + Q).det := one_plus_skew_det_pos Q hskew
  have hT : (1 + Q)ᵀ = 1 - Q := by
    rw [transpose_add, transpose_one, hskew, sub_eq_add_neg]
  have hT' : (1 - Q)ᵀ = 1 + Q := by
    rw [transpose_sub, transpose_one, hskew, sub_neg_eq_add]
  have hcayT : (1 - Q) * Cᵀ = 1 + Q := by
    have := congrArg Matrix.transpose hcay
    rwa [transpose_mul, hT, hT'] at this
  have hcomm : (1 + Q) * (1 - Q) = (1 - Q) * (1 + Q) := by noncomm_ring
  have hmul : (1 - Q) * (Cᵀ * C) * (1 + Q) = (1 - Q) * 1 * (1 + Q) := by
    calc (1 - Q) * (Cᵀ * C) * (1 + Q)
        = ((1 - Q) * Cᵀ) * (C * (1 + Q)) := by simp only [Matrix.mul_assoc]
      _ = (1 + Q) * (1 - Q) := by rw [hcayT, hcay]
      _ = (1 - Q) * (1 + Q) := hcomm
      _ = (1 - Q) * 1 * (1 + Q) := by rw [mul_one]
  have hinv1 : IsUnit (1 + Q).det := isUnit_iff_ne_zero.mpr hpos.ne'
  have hinv2 : IsUnit (1 - Q).det := by rw [← hT, det_transpose]; exact hinv1
  have hu1 : IsUnit (1 + Q) := (isUnit_iff_isUnit_det _).mpr hinv1
  have hu2 : IsUnit (1 - Q) := (isUnit_iff_isUnit_det _).mpr hinv2
  exact hu2.mul_left_cancel (hu1.mul_right_cancel hmul)

private theorem det_one_add_so_eq_two_mul_minor {k : ℕ}
    (U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hortho : Uᵀ * U = 1) (hdet : U.det = 1) :
    (1 + U).det = 2 * ((1 + U).submatrix Fin.castSucc Fin.castSucc).det := by
  let J : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    diagonal (fun i => if i = Fin.last k then (-1 : ℝ) else 1)
  have hJT : Jᵀ = J := diagonal_transpose _
  have hJJ : J * J = 1 := by
    ext i j
    simp only [J, diagonal_mul_diagonal, diagonal_apply, Matrix.one_apply]
    split_ifs <;> norm_num
  have hJdet : J.det = -1 := by
    rw [det_diagonal, Fin.prod_univ_castSucc]
    simp [Fin.castSucc_ne_last]
  let V := J * U
  have hVortho : Vᵀ * V = 1 := by
    dsimp [V]
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Jᵀ, hJT, hJJ, one_mul, hortho]
  have hVdet : V.det = -1 := by
    dsimp [V]
    rw [det_mul, hJdet, hdet, mul_one]
  have h1V : (1 + V).det = 0 := by
    have h : (1 + V).det = -(1 + V).det := calc
      (1 + V).det = (1 + V)ᵀ.det := (det_transpose _).symm
      _ = (1 + Vᵀ).det := by rw [transpose_add, transpose_one]
      _ = (Vᵀ * (V + 1)).det := by rw [mul_add, hVortho, mul_one]
      _ = Vᵀ.det * (V + 1).det := det_mul _ _
      _ = (-1) * (1 + V).det := by rw [det_transpose, hVdet, add_comm V 1]
      _ = -(1 + V).det := by ring
    linarith
  let A := 1 + U
  let B := 1 + V
  have hB_eq : B = A.updateRow (Fin.last k) (B (Fin.last k)) := by
    ext i j
    by_cases hi : i = Fin.last k
    · subst hi; simp [Matrix.updateRow_self]
    · simp [A, B, V, J, Matrix.diagonal_mul, hi]
  have hrow_sum : A (Fin.last k) + B (Fin.last k) =
      (2 : ℝ) • ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (Fin.last k)) := by
    funext j
    simp only [A, B, V, J, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
      Matrix.diagonal_mul, ite_true, smul_eq_mul]
    ring
  let M := A.updateRow (Fin.last k) ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) (Fin.last k))
  have hsum : (2 : ℝ) * M.det = A.det := by
    have h1 : (A.updateRow (Fin.last k) (A (Fin.last k) + B (Fin.last k))).det = A.det + B.det := by
      rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, ← hB_eq]
    rw [hrow_sum, Matrix.det_updateRow_smul, h1V, add_zero] at h1
    exact h1
  let e : Fin k ⊕ Unit ≃ Fin (k + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last k)
      invFun := Fin.lastCases (Sum.inr ()) Sum.inl
      left_inv := by rintro (i | ⟨⟩) <;> simp
      right_inv := by intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp }
  have hblocks : M.submatrix e e =
      Matrix.fromBlocks (A.submatrix Fin.castSucc Fin.castSucc)
        (fun i _ => A i.castSucc (Fin.last k)) 0 1 := by
    ext i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
    · simp [M, e, Matrix.fromBlocks]
    · simp [M, e, Matrix.fromBlocks]
    · simp [M, e, Matrix.fromBlocks, Matrix.updateRow_self, (Fin.castSucc_ne_last j).symm]
    · simp [M, e, Matrix.fromBlocks, Matrix.updateRow_self]
  have hMdet : M.det = (A.submatrix Fin.castSucc Fin.castSucc).det := by
    rw [← Matrix.det_submatrix_equiv_self e M, hblocks]
    exact (Matrix.det_fromBlocks_zero₂₁ _ _ _).trans (by simp)
  rw [← hsum, hMdet]

-- Key block-triangular identity:
-- det(D_κ + C) * det(1 + Q) = 2^N * det(Q_{S-, S-}) (for evenSpin κ)
private theorem partitionDet_mul_one_add_qReal {N : ℕ} (hN : 0 < N)
    (κ : Fin N → Bool) (hκ : evenSpin κ) :
    partitionDet κ * (1 + qReal N).det =
      (2 : ℝ) ^ N *
        ((qReal N).submatrix (fun i : {x : Fin N // κ x = false} => i.1)
                             (fun i : {x : Fin N // κ x = false} => i.1)).det := by
  let D : Matrix (Fin N) (Fin N) ℝ := diagonal (fun i => spin (κ i))
  let Q := qReal N
  have hprod : (D + coupling N) * (1 + Q) = (D + 1) + (D - 1) * Q := by
    rw [add_mul, mul_add, mul_one, real_cayley_eq hN, sub_mul, one_mul]
    abel
  have hdet : partitionDet κ * (1 + Q).det = ((D + 1) + (D - 1) * Q).det := by
    unfold partitionDet
    rw [← det_mul, hprod]
  rw [hdet]
  let e2 : {x : Fin N // κ x = true} ⊕ {x : Fin N // κ x = false} ≃ Fin N :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if h : κ x = true then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, Bool.eq_false_iff.mpr h⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · simp [hx]
      right_inv := by
        intro x
        by_cases h : κ x = true <;> simp [h] }
  let M := (D + 1) + (D - 1) * Q
  have hMentry : ∀ i j : Fin N, M i j =
      (if i = j then spin (κ i) + 1 else 0) + (spin (κ i) - 1) * Q i j := by
    intro i j
    simp only [M, D, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.mul_apply]
    have hsum : ∑ k : Fin N, ((if i = k then spin (κ i) else 0) - if i = k then 1 else 0) * Q k j =
        (spin (κ i) - 1) * Q i j := by
      have hterm : ∀ k : Fin N,
          ((if i = k then spin (κ i) else 0) - if i = k then 1 else 0) * Q k j =
            if k = i then (spin (κ i) - 1) * Q i j else 0 := by
        intro k
        by_cases h : k = i
        · subst h; simp
        · have h' : i ≠ k := Ne.symm h; simp [h, h']
      simp_rw [hterm]
      simp
    rw [hsum]
    split_ifs <;> ring
  have hblocks : M.submatrix e2 e2 =
      Matrix.fromBlocks
        ((2 : ℝ) • (1 : Matrix {x : Fin N // κ x = true} {x : Fin N // κ x = true} ℝ))
        0
        ((-2 : ℝ) • Q.submatrix Subtype.val Subtype.val)
        ((-2 : ℝ) • Q.submatrix Subtype.val Subtype.val) := by
    ext i j
    rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp only [e2, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl, hMentry,
        Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hi, spin]
      by_cases h : i = j
      · subst h; simp; norm_num
      · have h' : (⟨i, hi⟩ : {x : Fin N // κ x = true}) ≠ ⟨j, hj⟩ := fun hc => h (congrArg Subtype.val hc)
        simp [h, h']
    · have hne : i ≠ j := fun h => by subst h; simp [hi] at hj
      simp [e2, hMentry, hi, spin, hne]
    · have hne : i ≠ j := fun h => by subst h; simp [hi] at hj
      simp only [e2, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hMentry,
        Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, hi, spin, hne, ite_false,
        Bool.false_eq_true, zero_add]
      ring
    · simp only [e2, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inr, hMentry,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, hi, spin, Bool.false_eq_true,
        ite_false]
      split_ifs <;> ring
  rw [← Matrix.det_submatrix_equiv_self e2 M, hblocks, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_smul, Matrix.det_one, mul_one, Matrix.det_smul]
  have hcard : Fintype.card {x : Fin N // κ x = true} + Fintype.card {x : Fin N // κ x = false} = N := by
    have := Fintype.card_congr e2
    simpa [Fintype.card_sum, Fintype.card_fin] using this
  have heven : Even (Fintype.card {x : Fin N // κ x = false}) := by
    have hprod_spin : (∏ x : Fin N, spin (κ x)) = (-1 : ℝ) ^ Fintype.card {x : Fin N // κ x = false} := by
      have hsplit : (∏ x : Fin N, spin (κ x)) =
          (∏ x ∈ Finset.univ.filter (fun x : Fin N => κ x = false), spin (κ x)) *
          (∏ x ∈ Finset.univ.filter (fun x : Fin N => ¬ κ x = false), spin (κ x)) := by
        rw [Finset.prod_filter_mul_prod_filter_not]
      rw [hsplit]
      have h1 : (∏ x ∈ Finset.univ.filter (fun x : Fin N => κ x = false), spin (κ x)) =
          (-1 : ℝ) ^ (Finset.univ.filter (fun x : Fin N => κ x = false)).card := by
        rw [← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro x hx
        simp [(Finset.mem_filter.mp hx).2, spin]
      have h2 : (∏ x ∈ Finset.univ.filter (fun x : Fin N => ¬ κ x = false), spin (κ x)) = 1 := by
        apply Finset.prod_eq_one
        intro x hx
        have hx' : κ x = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hx).2
        simp [hx', spin]
      rw [h1, h2, mul_one, Fintype.card_subtype]
    have h1 : (-1 : ℝ) ^ Fintype.card {x : Fin N // κ x = false} = 1 := by
      rw [← hprod_spin]; exact hκ
    rcases Nat.even_or_odd (Fintype.card {x : Fin N // κ x = false}) with he | ho
    · exact he
    · rw [Odd.neg_one_pow ho] at h1; norm_num at h1
  have hneg2 : (-2 : ℝ) ^ Fintype.card {x : Fin N // κ x = false} =
      (2 : ℝ) ^ Fintype.card {x : Fin N // κ x = false} := by
    rw [show (-2 : ℝ) = (-1) * 2 by ring, mul_pow, Even.neg_one_pow heven, one_mul]
  rw [hneg2, ← mul_assoc, ← pow_add, hcard]

-- ============================================================================
-- MODULE 2: Abel summation lower bound qReal N 0 d >= 1 / (4 * d)
-- ============================================================================

private theorem qReal_entry_formula (N : ℕ) (i j : Fin N) :
    qReal N i j = (N : ℝ)⁻¹ * ∑ k : Fin N,
      (-1 : ℝ) ^ ((i.val : ℤ) - j.val) *
        Real.sin (phase N k * ((i.val : ℝ) - j.val)) * Real.tan (phase N k / 4) := by
  unfold qReal
  simp only [Matrix.map_apply, symb_entry, cayley]
  rw [Complex.mul_re]
  have hinv_re : ((N : ℂ)⁻¹).re = (N : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hinv_im : ((N : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  rw [hinv_re, hinv_im, zero_mul, sub_zero, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  let d : ℤ := (i.val : ℤ) - j.val
  have hd : ((i.val : ℝ) - j.val) = (d : ℝ) := by dsimp [d]; push_cast; rfl
  rw [hd, show (phase N k + Real.pi) * (d : ℝ) = phase N k * (d : ℝ) + Real.pi * (d : ℝ) by ring,
    E_add, E_int_half]
  have hpm : ((-1 : ℂ) ^ d) = (((-1 : ℝ) ^ d : ℝ) : ℂ) := by
    cases d with
    | ofNat n => simp
    | negSucc n => simp
  rw [hpm]
  have hE : E (phase N k * (d : ℝ)) =
      ((Real.cos (phase N k * (d : ℝ)) : ℝ) : ℂ) + ((Real.sin (phase N k * (d : ℝ)) : ℝ) : ℂ) * I :=
    Complex.exp_ofReal_mul_I (phase N k * (d : ℝ))
  rw [hE]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem qReal_zero_eq_sum_half (m : ℕ) (d : Fin (side m)) :
    qReal (side m) ⟨0, by unfold side; omega⟩ d =
      (2 / (side m : ℝ)) * ∑ j ∈ range (m + 1),
        Real.sin ((2 * (j : ℝ) + 1) * Real.pi * (d.val : ℝ) / (side m : ℝ)) *
          Real.tan ((Real.pi - (2 * (j : ℝ) + 1) * Real.pi / (side m : ℝ)) / 4) := by
  let N := side m
  have hNr : (N : ℝ) ≠ 0 := by dsimp [N, side]; positivity
  rw [qReal_entry_formula]
  have hterm_eq : ∀ k : Fin N,
      (-1 : ℝ) ^ (((0 : ℕ) : ℤ) - (d.val : ℤ)) *
          Real.sin (phase N k * (((0 : ℕ) : ℝ) - (d.val : ℝ))) * Real.tan (phase N k / 4) =
      (-1 : ℝ) ^ d.val * -Real.sin (phase N k * (d.val : ℝ)) * Real.tan (phase N k / 4) := by
    intro k
    have hd : ((0 : ℕ) : ℤ) - (d.val : ℤ) = -(d.val : ℤ) := by omega
    have hdr : ((0 : ℕ) : ℝ) - (d.val : ℝ) = -(d.val : ℝ) := by ring
    have hpow : (-1 : ℝ) ^ (-(d.val : ℤ)) = (-1 : ℝ) ^ d.val := by
      rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    rw [hd, hdr, hpow, mul_neg, Real.sin_neg]
  change (N : ℝ)⁻¹ * ∑ k : Fin N,
      (-1 : ℝ) ^ (((0 : ℕ) : ℤ) - (d.val : ℤ)) *
        Real.sin (phase N k * (((0 : ℕ) : ℝ) - (d.val : ℝ))) * Real.tan (phase N k / 4) = _
  simp_rw [hterm_eq]
  have hsum_split :
      ∑ k : Fin N, (-1 : ℝ) ^ d.val * -Real.sin (phase N k * (d.val : ℝ)) * Real.tan (phase N k / 4) =
      2 * ∑ j ∈ range (m + 1),
        Real.sin ((2 * (j : ℝ) + 1) * Real.pi * (d.val : ℝ) / (N : ℝ)) *
          Real.tan ((Real.pi - (2 * (j : ℝ) + 1) * Real.pi / (N : ℝ)) / 4) := by
    let g : ℕ → ℝ := fun k =>
      (-1 : ℝ) ^ d.val * -Real.sin ((Real.pi / (N : ℝ) * (2 * (k : ℝ) + 1 - N)) * (d.val : ℝ)) *
        Real.tan ((Real.pi / (N : ℝ) * (2 * (k : ℝ) + 1 - N)) / 4)
    have hrange : ∑ k : Fin N, (-1 : ℝ) ^ d.val * -Real.sin (phase N k * (d.val : ℝ)) *
        Real.tan (phase N k / 4) = ∑ k ∈ range N, g k := by
      unfold phase
      exact Fin.sum_univ_eq_sum_range g N
    rw [hrange]
    have hsplitN : ∑ k ∈ range N, g k = ∑ k ∈ range (m + 1), g k + ∑ k ∈ range (m + 1), g (m + 1 + k) := by
      have hN2 : N = (m + 1) + (m + 1) := by dsimp [N, side]; omega
      conv_lhs => rw [hN2]
      exact Finset.sum_range_add g (m + 1) (m + 1)
    rw [hsplitN]
    have hfirst : ∑ k ∈ range (m + 1), g k =
        ∑ j ∈ range (m + 1),
          Real.sin ((2 * (j : ℝ) + 1) * Real.pi * (d.val : ℝ) / (N : ℝ)) *
            Real.tan ((Real.pi - (2 * (j : ℝ) + 1) * Real.pi / (N : ℝ)) / 4) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp [g]
      have harg1 : (Real.pi / (N : ℝ) * (2 * (j : ℝ) + 1 - N)) * (d.val : ℝ) =
          (2 * (j : ℝ) + 1) * Real.pi * (d.val : ℝ) / (N : ℝ) - (d.val : ℝ) * Real.pi := by
        field_simp [hNr]
      have harg2 : (Real.pi / (N : ℝ) * (2 * (j : ℝ) + 1 - N)) / 4 =
          -((Real.pi - (2 * (j : ℝ) + 1) * Real.pi / (N : ℝ)) / 4) := by
        field_simp [hNr]; ring
      rw [harg1, harg2, Real.tan_neg]
      have hsin_shift : Real.sin ((2 * (j : ℝ) + 1) * Real.pi * (d.val : ℝ) / (N : ℝ) - (d.val : ℝ) * Real.pi) =
          (-1 : ℝ) ^ d.val * Real.sin ((2 * (j : ℝ) + 1) * Real.pi * (d.val : ℝ) / (N : ℝ)) := by
        rw [Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
        ring
      rw [hsin_shift]
      have hsq : (-1 : ℝ) ^ d.val * (-1 : ℝ) ^ d.val = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ d.val * -((-1 : ℝ) ^ d.val * Real.sin _) * -Real.tan _
          = ((-1 : ℝ) ^ d.val * (-1 : ℝ) ^ d.val) * (Real.sin _ * Real.tan _) := by ring
        _ = _ := by rw [hsq, one_mul]
    have hsecond : ∑ k ∈ range (m + 1), g (m + 1 + k) = ∑ k ∈ range (m + 1), g k := by
      rw [← Finset.sum_range_reflect (fun k => g (m + 1 + k)) (m + 1)]
      apply Finset.sum_congr rfl
      intro k hk
      have hlt : k < m + 1 := Finset.mem_range.mp hk
      dsimp [g]
      have hcast : ((m + 1 + (m - k) : ℕ) : ℝ) = 2 * (m : ℝ) + 1 - k := by
        have : m + 1 + (m - k) = 2 * m + 1 - k := by omega
        rw [this, Nat.cast_sub (by omega)]; push_cast; ring
      have hNcast : (N : ℝ) = 2 * ((m : ℝ) + 1) := by dsimp [N, side]; push_cast; ring
      have hneg : Real.pi / (N : ℝ) * (2 * ((m + 1 + (m - k) : ℕ) : ℝ) + 1 - N) =
          -(Real.pi / (N : ℝ) * (2 * (k : ℝ) + 1 - N)) := by
        rw [hcast, hNcast]; ring
      rw [hneg, neg_mul, Real.sin_neg, neg_div, Real.tan_neg]
      ring
    rw [hsecond, hfirst]; ring
  rw [hsum_split]
  ring

private theorem sum_sin_odd_mul (α : ℝ) (hsin : Real.sin α ≠ 0) (r : ℕ) :
    ∑ j ∈ range (r + 1), Real.sin ((2 * (j : ℝ) + 1) * α) =
      (Real.sin (((r : ℝ) + 1) * α)) ^ 2 / Real.sin α := by
  have hmul : 2 * Real.sin α * ∑ j ∈ range (r + 1), Real.sin ((2 * (j : ℝ) + 1) * α) =
      1 - Real.cos (2 * ((r : ℝ) + 1) * α) := by
    rw [Finset.mul_sum]
    have hstep : ∀ j : ℕ, 2 * Real.sin α * Real.sin ((2 * (j : ℝ) + 1) * α) =
        Real.cos (2 * (j : ℝ) * α) - Real.cos (2 * ((j : ℝ) + 1) * α) := by
      intro j
      have h1 := Real.cos_sub (2 * (j : ℝ) * α + α) α
      have h2 := Real.cos_add (2 * (j : ℝ) * α + α) α
      have ha1 : 2 * (j : ℝ) * α + α - α = 2 * (j : ℝ) * α := by ring
      have ha2 : 2 * (j : ℝ) * α + α + α = 2 * ((j : ℝ) + 1) * α := by ring
      have ha3 : 2 * (j : ℝ) * α + α = (2 * (j : ℝ) + 1) * α := by ring
      rw [ha1, ha3] at h1
      rw [ha2, ha3] at h2
      linarith
    simp_rw [hstep]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  have hcos2 : 1 - Real.cos (2 * ((r : ℝ) + 1) * α) = 2 * (Real.sin (((r : ℝ) + 1) * α)) ^ 2 := by
    have h := Real.cos_two_mul (((r : ℝ) + 1) * α)
    have hsq := Real.sin_sq_add_cos_sq (((r : ℝ) + 1) * α)
    rw [show 2 * ((r : ℝ) + 1) * α = 2 * (((r : ℝ) + 1) * α) by ring, h]
    linarith
  rw [hcos2] at hmul
  rw [eq_div_iff hsin]
  linarith

private theorem sum_sin_sq_exact (m d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ m + 1) :
    (1 / 2 : ℝ) * (Real.sin ((m + 1 : ℝ) * (Real.pi * (d : ℝ) / (side m : ℝ)))) ^ 2 +
      ∑ r ∈ range m, (Real.sin (((r : ℝ) + 1) * (Real.pi * (d : ℝ) / (side m : ℝ)))) ^ 2 =
      (side m : ℝ) / 4 := by
  let α := Real.pi * (d : ℝ) / (side m : ℝ)
  have hN : (side m : ℝ) = 2 * ((m : ℝ) + 1) := by unfold side; push_cast; ring
  have hα_pos : 0 < α := by
    dsimp [α]; have : (0 : ℝ) < d := by exact_mod_cast hd1
    have : (0 : ℝ) < side m := by unfold side; positivity
    positivity
  have hα_le : α ≤ Real.pi / 2 := by
    dsimp [α]; rw [hN]
    have hd_le : (d : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hd2
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsinα : Real.sin α ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hα_pos (lt_of_le_of_lt hα_le (by linarith [Real.pi_pos]))).ne'
  have htel : ∀ r : ℕ, 2 * Real.sin α * Real.cos (2 * ((r : ℝ) + 1) * α) =
      Real.sin ((2 * (r : ℝ) + 3) * α) - Real.sin ((2 * (r : ℝ) + 1) * α) := by
    intro r
    have h1 := Real.sin_add (2 * ((r : ℝ) + 1) * α) α
    have h2 := Real.sin_sub (2 * ((r : ℝ) + 1) * α) α
    have ha1 : 2 * ((r : ℝ) + 1) * α + α = (2 * (r : ℝ) + 3) * α := by ring
    have ha2 : 2 * ((r : ℝ) + 1) * α - α = (2 * (r : ℝ) + 1) * α := by ring
    rw [ha1] at h1; rw [ha2] at h2
    linarith
  have hcos_sum_gen : ∀ k : ℕ, 2 * Real.sin α * ∑ r ∈ range k, Real.cos (2 * ((r : ℝ) + 1) * α) =
      Real.sin ((2 * (k : ℝ) + 1) * α) - Real.sin α := by
    intro k
    rw [Finset.mul_sum]
    simp_rw [htel]
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      have : (2 * ((n : ℝ) + 1) + 1) * α = (2 * (n : ℝ) + 3) * α := by ring
      rw [this]; ring
  have hcos_sum := hcos_sum_gen m
  have h2mα : 2 * ((m : ℝ) + 1) * α = (d : ℝ) * Real.pi := by
    dsimp [α]; rw [hN]; field_simp
  have hsin_end : Real.sin ((2 * (m : ℝ) + 1) * α) = -((-1 : ℝ) ^ d) * Real.sin α := by
    rw [show (2 * (m : ℝ) + 1) * α = (d : ℝ) * Real.pi - α by linarith [h2mα],
      Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    ring
  have hcos_end : Real.cos (2 * ((m : ℝ) + 1) * α) = (-1 : ℝ) ^ d := by
    rw [h2mα, Real.cos_nat_mul_pi]
  have hsum_cos_eq : (1 / 2 : ℝ) * Real.cos (2 * ((m : ℝ) + 1) * α) +
      ∑ r ∈ range m, Real.cos (2 * ((r : ℝ) + 1) * α) = -(1 / 2 : ℝ) := by
    apply mul_left_cancel₀ (show (2 * Real.sin α) ≠ 0 by exact mul_ne_zero two_ne_zero hsinα)
    rw [mul_add, hcos_sum, hsin_end, hcos_end]
    ring
  have hsin2 : ∀ x : ℝ, (Real.sin x) ^ 2 = (1 - Real.cos (2 * x)) / 2 := by
    intro x
    have h := Real.cos_two_mul x
    have hsq := Real.sin_sq_add_cos_sq x
    linarith
  simp_rw [hsin2]
  have hsum_split : ∑ r ∈ range m, (1 - Real.cos (2 * (((r : ℝ) + 1) * α))) / 2 =
      (m : ℝ) / 2 - (∑ r ∈ range m, Real.cos (2 * ((r : ℝ) + 1) * α)) / 2 := by
    rw [show (∑ r ∈ range m, (1 - Real.cos (2 * (((r : ℝ) + 1) * α))) / 2) =
      ∑ r ∈ range m, ((1 / 2 : ℝ) - Real.cos (2 * ((r : ℝ) + 1) * α) / 2) by
      apply Finset.sum_congr rfl; intro r _; ring]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div]
    ring
  change (1 / 2 : ℝ) * ((1 - Real.cos (2 * ((m + 1 : ℝ) * α))) / 2) +
      ∑ r ∈ range m, (1 - Real.cos (2 * (((r : ℝ) + 1) * α))) / 2 = (side m : ℝ) / 4
  rw [hsum_split, show 2 * ((m + 1 : ℝ) * α) = 2 * ((m : ℝ) + 1) * α by ring, hN]
  linarith [hsum_cos_eq]

private theorem tan_sub_ge {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx : x < Real.pi / 2) :
    x - y ≤ Real.tan x - Real.tan y := by
  rcases eq_or_lt_of_le hyx with rfl | hlt
  · simp
  · have hdiff : ∀ t ∈ Set.Icc y x, HasDerivAt Real.tan (1 / (Real.cos t) ^ 2) t := by
      intro t ht
      have hcos : Real.cos t ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], lt_of_le_of_lt ht.2 hx⟩).ne'
      simpa [one_div] using Real.hasDerivAt_tan hcos
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope Real.tan (fun t => 1 / (Real.cos t) ^ 2) hlt
      (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht => hdiff t ⟨ht.1.le, ht.2.le⟩)
    have hcos_pos : 0 < (Real.cos c) ^ 2 := by
      have hcos : 0 < Real.cos c :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hc.1, Real.pi_pos], lt_trans hc.2 hx⟩
      positivity
    have hcos_le : (Real.cos c) ^ 2 ≤ 1 := Real.cos_sq_le_one c
    have hge1 : 1 ≤ 1 / (Real.cos c) ^ 2 := (one_le_div hcos_pos).mpr hcos_le
    rw [hmv] at hge1
    have hsub_pos : 0 < x - y := sub_pos.mpr hlt
    have h2 : 1 * (x - y) ≤ Real.tan x - Real.tan y := (le_div_iff₀ hsub_pos).mp hge1
    linarith

private theorem abel_summation {n : ℕ} (a f : ℕ → ℝ) :
    ∑ j ∈ range (n + 1), a j * f j =
      (∑ j ∈ range (n + 1), a j) * f n +
        ∑ r ∈ range n, (∑ j ∈ range (r + 1), a j) * (f r - f (r + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih,
      Finset.sum_range_succ (fun r => (∑ j ∈ range (r + 1), a j) * (f r - f (r + 1))),
      Finset.sum_range_succ a (n + 1)]
    ring

private theorem qReal_zero_ge_inv_four_d (m : ℕ) (d : Fin (side m))
    (hd1 : 1 ≤ d.val) (hd2 : d.val ≤ m + 1) :
    1 / (4 * (d.val : ℝ)) ≤ qReal (side m) ⟨0, by unfold side; omega⟩ d := by
  rw [qReal_zero_eq_sum_half]
  let N := side m
  have hNr : (0 : ℝ) < N := by dsimp [N, side]; positivity
  let α := Real.pi * (d.val : ℝ) / (N : ℝ)
  have hα_pos : 0 < α := by
    dsimp [α]; have : (0 : ℝ) < d.val := by exact_mod_cast hd1
    positivity
  have hα_le : α ≤ Real.pi / 2 := by
    dsimp [α, N, side]
    have hd_le : (d.val : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hd2
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (lt_of_le_of_lt hα_le (by linarith [Real.pi_pos]))
  let a : ℕ → ℝ := fun j => Real.sin ((2 * (j : ℝ) + 1) * α)
  let f : ℕ → ℝ := fun j => Real.tan ((Real.pi - (2 * (j : ℝ) + 1) * Real.pi / (N : ℝ)) / 4)
  have hsum_eq : ∑ j ∈ range (m + 1),
      Real.sin ((2 * (j : ℝ) + 1) * Real.pi * (d.val : ℝ) / (N : ℝ)) *
        Real.tan ((Real.pi - (2 * (j : ℝ) + 1) * Real.pi / (N : ℝ)) / 4) =
      ∑ j ∈ range (m + 1), a j * f j := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [a, f, α]
    congr 2; ring
  rw [hsum_eq, abel_summation]
  have hS : ∀ r : ℕ, ∑ j ∈ range (r + 1), a j =
      (Real.sin (((r : ℝ) + 1) * α)) ^ 2 / Real.sin α :=
    fun r => sum_sin_odd_mul α hsin_pos.ne' r
  have hS_nonneg : ∀ r : ℕ, 0 ≤ ∑ j ∈ range (r + 1), a j := by
    intro r; rw [hS r]; positivity
  have hfm : Real.pi / (4 * (N : ℝ)) ≤ f m := by
    have hN2 : (N : ℝ) = 2 * ((m : ℝ) + 1) := by dsimp [N, side]; push_cast; ring
    have harg : (Real.pi - (2 * (m : ℝ) + 1) * Real.pi / (N : ℝ)) / 4 = Real.pi / (4 * (N : ℝ)) := by
      rw [hN2]; field_simp; ring
    dsimp [f]; rw [harg]
    have h := tan_sub_ge (x := Real.pi / (4 * (N : ℝ))) (y := 0) (le_refl 0) (by positivity) (by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : (2 : ℝ) ≤ (N : ℝ) := by dsimp [N, side]; norm_cast; omega
      nlinarith [Real.pi_pos])
    simpa [Real.tan_zero] using h
  have hstep : ∀ r ∈ range m, Real.pi / (2 * (N : ℝ)) ≤ f r - f (r + 1) := by
    intro r hr
    have hlt : r < m := Finset.mem_range.mp hr
    have hN2 : (N : ℝ) = 2 * ((m : ℝ) + 1) := by dsimp [N, side]; push_cast; ring
    let x := (Real.pi - (2 * (r : ℝ) + 1) * Real.pi / (N : ℝ)) / 4
    let y := (Real.pi - (2 * ((r + 1 : ℕ) : ℝ) + 1) * Real.pi / (N : ℝ)) / 4
    have hy0 : 0 ≤ y := by
      dsimp [y]
      have : 2 * ((r + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
        rw [hN2]; push_cast; have : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        linarith
      have : (2 * ((r + 1 : ℕ) : ℝ) + 1) * Real.pi / (N : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hNr]; nlinarith [Real.pi_pos]
      linarith
    have hyx : y ≤ x := by
      dsimp [x, y]; push_cast
      have : (2 * (r : ℝ) + 1) * Real.pi / (N : ℝ) ≤ (2 * ((r : ℝ) + 1) + 1) * Real.pi / (N : ℝ) := by
        apply div_le_div_of_nonneg_right _ hNr.le
        nlinarith [Real.pi_pos]
      linarith
    have hx : x < Real.pi / 2 := by
      dsimp [x]
      have : 0 < (2 * (r : ℝ) + 1) * Real.pi / (N : ℝ) := by positivity
      linarith [Real.pi_pos]
    have hsub : x - y = Real.pi / (2 * (N : ℝ)) := by
      dsimp [x, y]; push_cast; field_simp [hNr.ne']; ring
    have h := tan_sub_ge hy0 hyx hx
    rw [hsub] at h
    exact h
  have h1 : (∑ j ∈ range (m + 1), a j) * (Real.pi / (4 * (N : ℝ))) +
      ∑ r ∈ range m, (∑ j ∈ range (r + 1), a j) * (Real.pi / (2 * (N : ℝ))) ≤
      (∑ j ∈ range (m + 1), a j) * f m +
        ∑ r ∈ range m, (∑ j ∈ range (r + 1), a j) * (f r - f (r + 1)) := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hfm (hS_nonneg m)
    · apply Finset.sum_le_sum
      intro r hr
      exact mul_le_mul_of_nonneg_left (hstep r hr) (hS_nonneg r)
  have h2 : (2 / (N : ℝ)) *
      ((∑ j ∈ range (m + 1), a j) * (Real.pi / (4 * (N : ℝ))) +
        ∑ r ∈ range m, (∑ j ∈ range (r + 1), a j) * (Real.pi / (2 * (N : ℝ)))) =
      Real.pi / (4 * (N : ℝ) * Real.sin α) := by
    simp_rw [hS]
    have hex : (1 / 2 : ℝ) * (Real.sin (((m : ℝ) + 1) * α)) ^ 2 +
        ∑ r ∈ range m, (Real.sin (((r : ℝ) + 1) * α)) ^ 2 = (N : ℝ) / 4 :=
      sum_sin_sq_exact m d.val hd1 hd2
    have hfac : (2 / (N : ℝ)) *
        ((Real.sin (((m : ℝ) + 1) * α)) ^ 2 / Real.sin α * (Real.pi / (4 * (N : ℝ))) +
          ∑ r ∈ range m, (Real.sin (((r : ℝ) + 1) * α)) ^ 2 / Real.sin α * (Real.pi / (2 * (N : ℝ)))) =
        (Real.pi / ((N : ℝ) ^ 2 * Real.sin α)) *
          ((1 / 2 : ℝ) * (Real.sin (((m : ℝ) + 1) * α)) ^ 2 +
            ∑ r ∈ range m, (Real.sin (((r : ℝ) + 1) * α)) ^ 2) := by
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · field_simp [hNr.ne', hsin_pos.ne']; ring
      · apply Finset.sum_congr rfl
        intro r _
        field_simp [hNr.ne', hsin_pos.ne']
    rw [hfac, hex]
    field_simp [hNr.ne', hsin_pos.ne']
  have h3 : 1 / (4 * (d.val : ℝ)) ≤ Real.pi / (4 * (N : ℝ) * Real.sin α) := by
    have hsin_le : Real.sin α ≤ α := Real.sin_le hα_pos.le
    have hd_pos : (0 : ℝ) < d.val := by exact_mod_cast hd1
    have hden : 4 * (N : ℝ) * Real.sin α ≤ 4 * (N : ℝ) * α :=
      mul_le_mul_of_nonneg_left hsin_le (by positivity)
    have hNα : 4 * (N : ℝ) * α = 4 * (d.val : ℝ) * Real.pi := by
      dsimp [α]; field_simp [hNr.ne']
    rw [hNα] at hden
    have h4 : Real.pi / (4 * (d.val : ℝ) * Real.pi) ≤ Real.pi / (4 * (N : ℝ) * Real.sin α) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden
    have h5 : Real.pi / (4 * (d.val : ℝ) * Real.pi) = 1 / (4 * (d.val : ℝ)) := by
      field_simp [Real.pi_pos.ne', hd_pos.ne']
    linarith
  calc 1 / (4 * (d.val : ℝ))
      ≤ Real.pi / (4 * (N : ℝ) * Real.sin α) := h3
    _ = (2 / (N : ℝ)) * _ := h2.symm
    _ ≤ (2 / (N : ℝ)) * _ := mul_le_mul_of_nonneg_left h1 (by positivity)

private theorem qReal_sub_symm (m : ℕ) (L : ℕ) (hL1 : 1 ≤ L) (hL2 : L < side m) :
    1 / (4 * (L : ℝ)) ≤ |qReal (side m) ⟨L - 1, by omega⟩ ⟨side m - 1, by unfold side; omega⟩| := by
  let N := side m
  have hshift : qReal N ⟨L - 1, by omega⟩ ⟨N - 1, by dsimp [N, side]; omega⟩ =
      qReal N ⟨0, by dsimp [N, side]; omega⟩ ⟨N - L, by omega⟩ := by
    rw [qReal_entry_formula, qReal_entry_formula]
    have h1 : ((L - 1 : ℕ) : ℤ) - ((N - 1 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) - ((N - L : ℕ) : ℤ) := by omega
    have h2 : ((L - 1 : ℕ) : ℝ) - ((N - 1 : ℕ) : ℝ) = ((0 : ℕ) : ℝ) - ((N - L : ℕ) : ℝ) := by
      exact_mod_cast h1
    simp only [h1, h2]
  rw [hshift]
  have hsym : qReal N ⟨0, by dsimp [N, side]; omega⟩ ⟨N - L, by omega⟩ =
      qReal N ⟨0, by dsimp [N, side]; omega⟩ ⟨L, hL2⟩ := by
    rw [qReal_zero_eq_sum_half, qReal_zero_eq_sum_half]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have hNL : ((N - L : ℕ) : ℝ) = (N : ℝ) - (L : ℝ) := Nat.cast_sub (by omega)
    have hNr : (N : ℝ) ≠ 0 := by dsimp [N, side]; positivity
    simp only [hNL]
    have harg : (2 * (j : ℝ) + 1) * Real.pi * ((N : ℝ) - (L : ℝ)) / (N : ℝ) =
        (2 * (j : ℝ) + 1) * Real.pi - (2 * (j : ℝ) + 1) * Real.pi * (L : ℝ) / (N : ℝ) := by
      field_simp [hNr]
    rw [harg, Real.sin_sub]
    have hsin_odd : Real.sin ((2 * (j : ℝ) + 1) * Real.pi) = 0 := by
      rw [show (2 * (j : ℝ) + 1) * Real.pi = ((2 * j + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    have hcos_odd : Real.cos ((2 * (j : ℝ) + 1) * Real.pi) = -1 := by
      rw [show (2 * (j : ℝ) + 1) * Real.pi = ((2 * j + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_nat_mul_pi]
      simp [pow_add]
    rw [hsin_odd, hcos_odd]
    ring
  by_cases hle : L ≤ m + 1
  · rw [hsym]
    have h := qReal_zero_ge_inv_four_d m ⟨L, hL2⟩ hL1 hle
    exact h.trans (le_abs_self _)
  · have hNL1 : 1 ≤ N - L := by omega
    have hNL2 : N - L ≤ m + 1 := by dsimp [N, side]; omega
    have h := qReal_zero_ge_inv_four_d m ⟨N - L, by omega⟩ hNL1 hNL2
    have hmono : 1 / (4 * (L : ℝ)) ≤ 1 / (4 * ((N - L : ℕ) : ℝ)) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : ((N - L : ℕ) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (show N - L ≤ L by dsimp [N, side]; omega)
      linarith
    exact (hmono.trans h).trans (le_abs_self _)

-- ============================================================================
-- MODULE 3: Pfaffian, permutation sign, row expansion, and Pf(A)^2 = det(A)
-- ============================================================================

private def finRemove {n : ℕ} (a x : Fin (n + 1)) (h : x ≠ a) : Fin n :=
  if hx : x.val < a.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ a.val := fun hv => h (Fin.ext hv)
    omega⟩

private theorem succAbove_finRemove {n : ℕ} (a x : Fin (n + 1)) (h : x ≠ a) :
    a.succAbove (finRemove a x h) = x := by
  unfold finRemove
  split_ifs with hx
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hx))]
    exact Fin.ext rfl
  · have hne : x.val ≠ a.val := fun hv => h (Fin.ext hv)
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]
    exact Fin.ext (by simp; omega)

private theorem finRemove_succAbove {n : ℕ} (a : Fin (n + 1)) (p : Fin n) :
    finRemove a (a.succAbove p) (Fin.succAbove_ne a p) = p := by
  apply Fin.succAbove_right_injective (p := a)
  exact succAbove_finRemove a (a.succAbove p) (Fin.succAbove_ne a p)

private def pf : ∀ {k : ℕ}, Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ → ℝ
  | 0, _ => 1
  | k + 1, A =>
    ∑ j : Fin (2 * k + 1),
      ((-1 : ℝ) ^ j.val) * A 0 j.succ *
        pf (A.submatrix (fun i : Fin (2 * k) => (j.succAbove i).succ)
                        (fun i : Fin (2 * k) => (j.succAbove i).succ))

private theorem skew_diag_zero {ι : Type} (A : Matrix ι ι ℝ) (hA : Aᵀ = -A) (i : ι) :
    A i i = 0 := by
  have h := congrFun (congrFun hA i) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  linarith

private theorem skew_swap_entry {ι : Type} (A : Matrix ι ι ℝ) (hA : Aᵀ = -A) (i j : ι) :
    A j i = -A i j := by
  have h := congrFun (congrFun hA i) j
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using h

private theorem submatrix_skew {ι κ : Type} (A : Matrix ι ι ℝ) (hA : Aᵀ = -A) (f : κ → ι) :
    (A.submatrix f f)ᵀ = -(A.submatrix f f) := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.neg_apply]
  exact skew_swap_entry A hA (f i) (f j)

private theorem orderEmb_eq_of_range_eq {m n : ℕ} (f g : Fin m ↪o Fin n)
    (hr : Set.range f = Set.range g) : ∀ i, f i = g i := by
  suffices h : ∀ (t : ℕ) (ht : t < m), f ⟨t, ht⟩ = g ⟨t, ht⟩ from fun i => h i.val i.isLt
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : f ⟨t, ht⟩ ∈ Set.range g := hr ▸ Set.mem_range_self (⟨t, ht⟩ : Fin m)
      obtain ⟨j, hj⟩ := hmem
      have hji : j < ⟨t, ht⟩ := g.lt_iff_lt.mp (hj.symm ▸ hlt)
      have heq := ih j.val hji j.isLt
      exact (f.strictMono hji).ne (heq.trans hj)
    · have hmem : g ⟨t, ht⟩ ∈ Set.range f := hr.symm ▸ Set.mem_range_self (⟨t, ht⟩ : Fin m)
      obtain ⟨j, hj⟩ := hmem
      have hji : j < ⟨t, ht⟩ := f.lt_iff_lt.mp (hj.symm ▸ hgt)
      have heq := ih j.val hji j.isLt
      exact (g.strictMono hji).ne (heq.symm.trans hj)

private theorem pf_swap_zero_one {k : ℕ} (A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ)
    (hA : Aᵀ = -A) :
    pf (A.submatrix (Equiv.swap (0 : Fin (2 * (k + 1))) (1 : Fin (2 * (k + 1))))
                    (Equiv.swap (0 : Fin (2 * (k + 1))) (1 : Fin (2 * (k + 1))))) = -pf A := by
  let τ : Equiv.Perm (Fin (2 * (k + 1))) := Equiv.swap 0 1
  have hτ0 : τ 0 = 1 := Equiv.swap_apply_left _ _
  have hτ1 : τ 1 = 0 := Equiv.swap_apply_right _ _
  have hτ_gt : ∀ x : Fin (2 * k), τ x.succ.succ = x.succ.succ := by
    intro x
    apply Equiv.swap_apply_of_ne_of_ne
    · exact Fin.succ_ne_zero _
    · intro h; have hv := congrArg Fin.val h; simp at hv
  cases k with
  | zero =>
    unfold pf
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, pf, mul_one]
    change A (τ 0) (τ 1) = -A 0 1
    rw [hτ0, hτ1]
    exact skew_swap_entry A hA 0 1
  | succ m =>
    have hsuccAbove_succ : ∀ {n : ℕ} (a : Fin (n + 1)) (b : Fin n),
        a.succ.succAbove b.succ = (a.succAbove b).succ := by
      intro n a b
      by_cases h : b.castSucc < a
      · have h' : b.succ.castSucc < a.succ := Fin.lt_def.mpr (by have : b.val < a.val := h; simp; omega)
        rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ h']
        ext; rfl
      · have hle : a ≤ b.castSucc := le_of_not_gt h
        have hle' : a.succ ≤ b.succ.castSucc := Fin.le_def.mpr (by have : a.val ≤ b.val := hle; simp; omega)
        rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_of_le_castSucc _ _ hle']
    have hsplit : ∀ B : Matrix (Fin (2 * (m + 2))) (Fin (2 * (m + 2))) ℝ,
        pf B = B 0 1 * pf (B.submatrix (fun i : Fin (2 * (m + 1)) => i.succ.succ)
                                       (fun i : Fin (2 * (m + 1)) => i.succ.succ)) +
          ∑ l : Fin (2 * m + 2), ∑ p : Fin (2 * m + 1),
            ((-1 : ℝ) ^ (l.val + 1 + p.val)) * B 0 l.succ.succ *
              B 1 ((l.succAbove p).succ.succ) *
              pf (B.submatrix
                (fun i : Fin (2 * m) => (l.succAbove (p.succAbove i)).succ.succ)
                (fun i : Fin (2 * m) => (l.succAbove (p.succAbove i)).succ.succ)) := by
      intro B
      conv_lhs => unfold pf
      rw [Fin.sum_univ_succ]
      congr 1
      · simp only [Fin.val_zero, pow_zero, one_mul]
        have h01 : (0 : Fin (2 * (m + 1) + 1)).succ = (1 : Fin (2 * (m + 2))) := rfl
        have hsub : (fun i : Fin (2 * (m + 1)) => ((0 : Fin (2 * (m + 1) + 1)).succAbove i).succ) =
            (fun i : Fin (2 * (m + 1)) => i.succ.succ) := by
          funext i; simp
        rw [h01, hsub]
      · apply Finset.sum_congr rfl
        intro l _
        conv_lhs => rhs; unfold pf
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        have h0 : (l.succ.succAbove (0 : Fin (2 * (m + 1)))).succ = (1 : Fin (2 * (m + 2))) := by
          have : l.succ.succAbove (0 : Fin (2 * (m + 1))) = 0 := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp))]; rfl
          rw [this]; rfl
        have hsucc : (l.succ.succAbove p.succ).succ = (l.succAbove p).succ.succ := by
          rw [hsuccAbove_succ]
        have hsub2 : (fun i : Fin (2 * m) => (l.succ.succAbove (p.succAbove i).succ).succ) =
            (fun i : Fin (2 * m) => (l.succAbove (p.succAbove i)).succ.succ) := by
          funext i; rw [hsuccAbove_succ]
        simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def, h0, hsucc]
        have hsub_eq : B.submatrix (fun i : Fin (2 * m) => (l.succ.succAbove (p.succAbove i).succ).succ)
            (fun i : Fin (2 * m) => (l.succ.succAbove (p.succAbove i).succ).succ) =
            B.submatrix (fun i : Fin (2 * m) => (l.succAbove (p.succAbove i)).succ.succ)
              (fun i : Fin (2 * m) => (l.succAbove (p.succAbove i)).succ.succ) := by rw [hsub2]
        rw [hsub_eq, Fin.val_succ, pow_add]
        ring
    rw [hsplit (A.submatrix τ τ), hsplit A]
    have hfirst : (A.submatrix τ τ) 0 1 *
        pf ((A.submatrix τ τ).submatrix (fun i : Fin (2 * (m + 1)) => i.succ.succ)
                                        (fun i : Fin (2 * (m + 1)) => i.succ.succ)) =
        -(A 0 1 * pf (A.submatrix (fun i : Fin (2 * (m + 1)) => i.succ.succ)
                                  (fun i : Fin (2 * (m + 1)) => i.succ.succ))) := by
      simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def, hτ0, hτ1, hτ_gt]
      rw [skew_swap_entry A hA 0 1]; ring
    let invPairFn : Fin (2 * m + 2) × Fin (2 * m + 1) → Fin (2 * m + 2) × Fin (2 * m + 1) :=
      fun lp => (lp.1.succAbove lp.2, finRemove (lp.1.succAbove lp.2) lp.1 (Fin.succAbove_ne lp.1 lp.2).symm)
    have hinv_inv : Function.Involutive invPairFn := by
      rintro ⟨l, p⟩
      dsimp [invPairFn]
      have h1 : (l.succAbove p).succAbove (finRemove (l.succAbove p) l (Fin.succAbove_ne l p).symm) = l :=
        succAbove_finRemove _ _ _
      ext
      · exact congrArg Fin.val h1
      · apply congrArg Fin.val
        have h2 : l.succAbove (finRemove ((l.succAbove p).succAbove
            (finRemove (l.succAbove p) l (Fin.succAbove_ne l p).symm)) (l.succAbove p)
            (Fin.succAbove_ne (l.succAbove p) _).symm) =
            l.succAbove p := by
          have h3 := succAbove_finRemove
            ((l.succAbove p).succAbove (finRemove (l.succAbove p) l (Fin.succAbove_ne l p).symm))
            (l.succAbove p) (Fin.succAbove_ne (l.succAbove p) _).symm
          have h4 : l.succAbove = ((l.succAbove p).succAbove
              (finRemove (l.succAbove p) l (Fin.succAbove_ne l p).symm)).succAbove :=
            congrArg Fin.succAbove h1.symm
          exact (congrFun h4 _).trans h3
        exact Fin.succAbove_right_injective h2
    let invPair : Fin (2 * m + 2) × Fin (2 * m + 1) ≃ Fin (2 * m + 2) × Fin (2 * m + 1) :=
      hinv_inv.toPerm invPairFn
    have hinv_fst : ∀ lp, (invPair lp).1 = lp.1.succAbove lp.2 := fun _ => rfl
    have hinv_snd : ∀ lp, (invPair lp).1.succAbove (invPair lp).2 = lp.1 := by
      rintro ⟨l, p⟩; exact succAbove_finRemove (l.succAbove p) l (Fin.succAbove_ne l p).symm
    have hinv_sign : ∀ lp : Fin (2 * m + 2) × Fin (2 * m + 1),
        ((-1 : ℝ) ^ ((invPair lp).1.val + 1 + (invPair lp).2.val)) =
          -((-1 : ℝ) ^ (lp.1.val + 1 + lp.2.val)) := by
      rintro ⟨l, p⟩
      have h1 : (invPair (l, p)).1.val = (l.succAbove p).val := rfl
      have h2 : (invPair (l, p)).2.val =
          (finRemove (l.succAbove p) l (Fin.succAbove_ne l p).symm).val := rfl
      rw [h1, h2]
      by_cases hlt : p.castSucc < l
      · have hs : (l.succAbove p).val = p.val := by
          rw [Fin.succAbove_of_castSucc_lt l p hlt]; rfl
        have hpv : p.val < l.val := hlt
        have hnotlt : ¬ (l.val < (l.succAbove p).val) := by omega
        have hr : (finRemove (l.succAbove p) l (Fin.succAbove_ne l p).symm).val = l.val - 1 := by
          unfold finRemove; rw [dif_neg hnotlt]
        rw [hs, hr]
        have hsum : p.val + 1 + (l.val - 1) + 1 = l.val + 1 + p.val := by omega
        rw [← hsum, pow_succ]; ring
      · have hle : l ≤ p.castSucc := le_of_not_gt hlt
        have hs : (l.succAbove p).val = p.val + 1 := by
          rw [Fin.succAbove_of_le_castSucc l p hle]; rfl
        have hlev : l.val ≤ p.val := hle
        have hlt2 : l.val < (l.succAbove p).val := by omega
        have hr : (finRemove (l.succAbove p) l (Fin.succAbove_ne l p).symm).val = l.val := by
          unfold finRemove; rw [dif_pos hlt2]
        rw [hs, hr]
        have hsum : p.val + 1 + 1 + l.val = (l.val + 1 + p.val) + 1 := by omega
        rw [hsum, pow_succ]; ring
    have hinv_sub : ∀ lp : Fin (2 * m + 2) × Fin (2 * m + 1),
        (fun i : Fin (2 * m) => ((invPair lp).1.succAbove ((invPair lp).2.succAbove i)).succ.succ) =
        (fun i : Fin (2 * m) => (lp.1.succAbove (lp.2.succAbove i)).succ.succ) := by
      rintro ⟨l, p⟩
      funext i; congr 2
      let f : Fin (2 * m) ↪o Fin (2 * m + 2) :=
        OrderEmbedding.ofStrictMono (fun j => l.succAbove (p.succAbove j))
          ((Fin.strictMono_succAbove l).comp (Fin.strictMono_succAbove p))
      let g : Fin (2 * m) ↪o Fin (2 * m + 2) :=
        OrderEmbedding.ofStrictMono (fun j => (invPair (l, p)).1.succAbove ((invPair (l, p)).2.succAbove j))
          ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _))
      have hrange : Set.range g = Set.range f := by
        ext x
        simp only [Set.mem_range, f, g, OrderEmbedding.coe_ofStrictMono]
        constructor
        · rintro ⟨j, rfl⟩
          have hne1 : (invPair (l, p)).1.succAbove ((invPair (l, p)).2.succAbove j) ≠ (invPair (l, p)).1 :=
            Fin.succAbove_ne _ _
          have hne2 : (invPair (l, p)).1.succAbove ((invPair (l, p)).2.succAbove j) ≠ l := by
            intro heq
            have heq' : (invPair (l, p)).1.succAbove ((invPair (l, p)).2.succAbove j) =
                (invPair (l, p)).1.succAbove (invPair (l, p)).2 := heq.trans (hinv_snd (l, p)).symm
            exact Fin.succAbove_ne _ _ (Fin.succAbove_right_injective heq')
          rw [hinv_fst] at hne1
          obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hne2
          have hyne : y ≠ p := by intro h; subst h; exact hne1 hy.symm
          obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hyne
          exact ⟨k, by rw [hk, hy]⟩
        · rintro ⟨j, rfl⟩
          have hne1 : l.succAbove (p.succAbove j) ≠ l := Fin.succAbove_ne _ _
          have hne2 : l.succAbove (p.succAbove j) ≠ (invPair (l, p)).1 := by
            rw [hinv_fst]; intro heq; exact Fin.succAbove_ne _ _ (Fin.succAbove_right_injective heq)
          obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hne2
          have hyne : y ≠ (invPair (l, p)).2 := by
            intro h; subst h; rw [hinv_snd] at hy; exact hne1 hy.symm
          obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hyne
          exact ⟨k, by rw [hk, hy]⟩
      exact orderEmb_eq_of_range_eq g f hrange i
    have hsecond :
        ∑ l : Fin (2 * m + 2), ∑ p : Fin (2 * m + 1),
          ((-1 : ℝ) ^ (l.val + 1 + p.val)) * (A.submatrix τ τ) 0 l.succ.succ *
            (A.submatrix τ τ) 1 ((l.succAbove p).succ.succ) *
            pf ((A.submatrix τ τ).submatrix
              (fun i : Fin (2 * m) => (l.succAbove (p.succAbove i)).succ.succ)
              (fun i : Fin (2 * m) => (l.succAbove (p.succAbove i)).succ.succ)) =
        -(∑ l : Fin (2 * m + 2), ∑ p : Fin (2 * m + 1),
          ((-1 : ℝ) ^ (l.val + 1 + p.val)) * A 0 l.succ.succ *
            A 1 ((l.succAbove p).succ.succ) *
            pf (A.submatrix
              (fun i : Fin (2 * m) => (l.succAbove (p.succAbove i)).succ.succ)
              (fun i : Fin (2 * m) => (l.succAbove (p.succAbove i)).succ.succ))) := by
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Finset.sum_neg_distrib]
      rw [← Equiv.sum_comp invPair]
      apply Finset.sum_congr rfl
      intro lp _
      simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def, hτ0, hτ1, hτ_gt]
      have hsub_eq : A.submatrix (fun i : Fin (2 * m) => ((invPair lp).1.succAbove ((invPair lp).2.succAbove i)).succ.succ)
          (fun i : Fin (2 * m) => ((invPair lp).1.succAbove ((invPair lp).2.succAbove i)).succ.succ) =
          A.submatrix (fun i : Fin (2 * m) => (lp.1.succAbove (lp.2.succAbove i)).succ.succ)
            (fun i : Fin (2 * m) => (lp.1.succAbove (lp.2.succAbove i)).succ.succ) := by
        rw [hinv_sub lp]
      rw [hinv_sign lp, hsub_eq, hinv_snd lp, hinv_fst lp]; ring
    rw [hfirst, hsecond]; ring

private theorem pf_swap_adj : ∀ {k : ℕ} (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (_ : Aᵀ = -A) (r : Fin (2 * k)) (hr : r.val + 1 < 2 * k),
    let s : Fin (2 * k) := ⟨r.val + 1, hr⟩
    pf (A.submatrix (Equiv.swap r s) (Equiv.swap r s)) = -pf A := by
  intro k
  induction k with
  | zero => intro _ _ r _; exact (Fin.elim0 r)
  | succ k ih =>
    intro A hA r hr s
    by_cases hr0 : r.val = 0
    · have hr_eq : r = 0 := Fin.ext hr0
      have h1v : (1 : Fin (2 * (k + 1))).val = 1 := by
        change 1 % (2 * (k + 1)) = 1
        exact Nat.mod_eq_of_lt (by omega)
      have hs_eq : s = 1 := Fin.ext (by change r.val + 1 = (1 : Fin (2 * (k + 1))).val; rw [h1v]; omega)
      rw [hr_eq, hs_eq]
      exact pf_swap_zero_one A hA
    · have hr_lt : r.val < 2 * k + 2 := r.isLt
      let r' : Fin (2 * k + 1) := ⟨r.val - 1, by omega⟩
      let s' : Fin (2 * k + 1) := ⟨r.val, by omega⟩
      have hr'v : r'.val = r.val - 1 := rfl
      have hs'v : s'.val = r.val := rfl
      have hrs' : s'.val = r'.val + 1 := by omega
      have hr_eq : r = r'.succ := Fin.ext (by simp [hr'v]; omega)
      have hs_eq : s = s'.succ := Fin.ext (by simp [s, hs'v])
      let τ : Equiv.Perm (Fin (2 * k + 1)) := Equiv.swap r' s'
      have hswap_0 : Equiv.swap r s (0 : Fin (2 * (k + 1))) = 0 := by
        rw [hr_eq, hs_eq]
        exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm
      have hswap_succ : ∀ j : Fin (2 * k + 1), Equiv.swap r s j.succ = (τ j).succ := by
        intro j
        rw [hr_eq, hs_eq]
        by_cases hj1 : j = r'
        · subst hj1; simp [τ]
        · by_cases hj2 : j = s'
          · subst hj2; simp [τ]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne hj1 hj2,
              Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne hj1) (Fin.succ_injective _ |>.ne hj2)]
      unfold pf
      rw [← Equiv.sum_comp τ, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def,
        hswap_0, hswap_succ]
      rw [show τ (τ j) = j from Equiv.swap_apply_self _ _ _]
      by_cases hj1 : j = r'
      · subst hj1
        have hτr : τ r' = s' := Equiv.swap_apply_left _ _
        have hval : (τ r').val = r'.val + 1 := by rw [hτr]; exact hrs'
        have hsub : (fun i : Fin (2 * k) => (τ ((τ r').succAbove i)).succ) =
            (fun i : Fin (2 * k) => (r'.succAbove i).succ) := by
          funext i; congr 1
          rw [hτr]
          by_cases hi : i.val < r'.val
          · have hi1 : i.castSucc < r' := Fin.lt_def.mpr (by simpa using hi)
            have hi2 : i.castSucc < s' := Fin.lt_def.mpr (by simp; omega)
            rw [Fin.succAbove_of_castSucc_lt _ _ hi1, Fin.succAbove_of_castSucc_lt _ _ hi2]
            exact Equiv.swap_apply_of_ne_of_ne (ne_of_lt hi1) (ne_of_lt hi2)
          · by_cases hi2 : i.val = r'.val
            · have hi_le : r' ≤ i.castSucc := Fin.le_def.mpr (by simp; omega)
              have hi_lt : i.castSucc < s' := Fin.lt_def.mpr (by simp; omega)
              have heq : i.castSucc = r' := Fin.ext (by simpa using hi2)
              rw [Fin.succAbove_of_castSucc_lt _ _ hi_lt, Fin.succAbove_of_le_castSucc _ _ hi_le,
                heq, Equiv.swap_apply_left]
              exact Fin.ext (by simp; omega)
            · have hi_le1 : r' ≤ i.castSucc := Fin.le_def.mpr (by simp; omega)
              have hi_le2 : s' ≤ i.castSucc := Fin.le_def.mpr (by simp; omega)
              rw [Fin.succAbove_of_le_castSucc _ _ hi_le1, Fin.succAbove_of_le_castSucc _ _ hi_le2]
              exact Equiv.swap_apply_of_ne_of_ne
                (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)
                (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)
        have hsub_eq : A.submatrix (fun i : Fin (2 * k) => (τ ((τ r').succAbove i)).succ)
            (fun i : Fin (2 * k) => (τ ((τ r').succAbove i)).succ) =
            A.submatrix (fun i : Fin (2 * k) => (r'.succAbove i).succ)
              (fun i : Fin (2 * k) => (r'.succAbove i).succ) := by rw [hsub]
        rw [hval, hsub_eq, pow_succ]; ring
      · by_cases hj2 : j = s'
        · subst hj2
          have hτs : τ s' = r' := Equiv.swap_apply_right _ _
          have hval : s'.val = (τ s').val + 1 := by rw [hτs]; exact hrs'
          have hsub : (fun i : Fin (2 * k) => (τ ((τ s').succAbove i)).succ) =
              (fun i : Fin (2 * k) => (s'.succAbove i).succ) := by
            funext i; congr 1
            rw [hτs]
            by_cases hi : i.val < r'.val
            · have hi1 : i.castSucc < r' := Fin.lt_def.mpr (by simpa using hi)
              have hi2 : i.castSucc < s' := Fin.lt_def.mpr (by simp; omega)
              rw [Fin.succAbove_of_castSucc_lt _ _ hi1, Fin.succAbove_of_castSucc_lt _ _ hi2]
              exact Equiv.swap_apply_of_ne_of_ne (ne_of_lt hi1) (ne_of_lt hi2)
            · by_cases hi2 : i.val = r'.val
              · have hi_le : r' ≤ i.castSucc := Fin.le_def.mpr (by simp; omega)
                have hi_lt : i.castSucc < s' := Fin.lt_def.mpr (by simp; omega)
                have heq : i.succ = s' := Fin.ext (by simp; omega)
                rw [Fin.succAbove_of_le_castSucc _ _ hi_le, Fin.succAbove_of_castSucc_lt _ _ hi_lt,
                  heq, Equiv.swap_apply_right]
                exact Fin.ext (by simp; omega)
              · have hi_le1 : r' ≤ i.castSucc := Fin.le_def.mpr (by simp; omega)
                have hi_le2 : s' ≤ i.castSucc := Fin.le_def.mpr (by simp; omega)
                rw [Fin.succAbove_of_le_castSucc _ _ hi_le1, Fin.succAbove_of_le_castSucc _ _ hi_le2]
                exact Equiv.swap_apply_of_ne_of_ne
                  (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)
                  (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)
          have hsub_eq : A.submatrix (fun i : Fin (2 * k) => (τ ((τ s').succAbove i)).succ)
              (fun i : Fin (2 * k) => (τ ((τ s').succAbove i)).succ) =
              A.submatrix (fun i : Fin (2 * k) => (s'.succAbove i).succ)
                (fun i : Fin (2 * k) => (s'.succAbove i).succ) := by rw [hsub]
          rw [hval, hsub_eq, pow_succ]; ring
        · have hτj : τ j = j := Equiv.swap_apply_of_ne_of_ne hj1 hj2
          rw [hτj]
          let B := A.submatrix (fun i : Fin (2 * k) => (j.succAbove i).succ)
                               (fun i : Fin (2 * k) => (j.succAbove i).succ)
          have hB : Bᵀ = -B := submatrix_skew A hA _
          let p0 : Fin (2 * k) := finRemove j r' (Ne.symm hj1)
          let q0 : Fin (2 * k) := finRemove j s' (Ne.symm hj2)
          have hp0 : j.succAbove p0 = r' := succAbove_finRemove j r' (Ne.symm hj1)
          have hq0 : j.succAbove q0 = s' := succAbove_finRemove j s' (Ne.symm hj2)
          have hpq : q0.val = p0.val + 1 := by
            have hne1 : r'.val ≠ j.val := fun hv => hj1 (Fin.ext hv.symm)
            have hne2 : s'.val ≠ j.val := fun hv => hj2 (Fin.ext hv.symm)
            have hp0v : p0.val = if r'.val < j.val then r'.val else r'.val - 1 := by
              dsimp [p0, finRemove]; split_ifs <;> rfl
            have hq0v : q0.val = if s'.val < j.val then s'.val else s'.val - 1 := by
              dsimp [q0, finRemove]; split_ifs <;> rfl
            rw [hp0v, hq0v]
            split_ifs <;> omega
          have hq0_lt : q0.val < 2 * k := q0.isLt
          have hp0_lt : p0.val + 1 < 2 * k := by omega
          have hq0_eq : q0 = ⟨p0.val + 1, hp0_lt⟩ := Fin.ext hpq
          have hconj : (fun i : Fin (2 * k) => (τ (j.succAbove i)).succ) =
              (fun i : Fin (2 * k) => (j.succAbove (Equiv.swap p0 q0 i)).succ) := by
            funext i; congr 1
            by_cases hi1 : i = p0
            · subst hi1; rw [hp0, Equiv.swap_apply_left, Equiv.swap_apply_left, hq0]
            · by_cases hi2 : i = q0
              · subst hi2; rw [hq0, Equiv.swap_apply_right, Equiv.swap_apply_right, hp0]
              · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
                exact Equiv.swap_apply_of_ne_of_ne
                  (fun h => hi1 (Fin.succAbove_right_injective (h.trans hp0.symm)))
                  (fun h => hi2 (Fin.succAbove_right_injective (h.trans hq0.symm)))
          have hmat : A.submatrix (fun i : Fin (2 * k) => (τ (j.succAbove i)).succ)
              (fun i : Fin (2 * k) => (τ (j.succAbove i)).succ) =
              B.submatrix (Equiv.swap p0 ⟨p0.val + 1, hp0_lt⟩)
                          (Equiv.swap p0 ⟨p0.val + 1, hp0_lt⟩) := by
            rw [← hq0_eq]; ext a b; simp [B, hconj]
          rw [hmat, ih B hB p0 hp0_lt]
          ring

private theorem pf_swap {k : ℕ} (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (hA : Aᵀ = -A) {a b : Fin (2 * k)} (hab : a ≠ b) :
    pf (A.submatrix (Equiv.swap a b) (Equiv.swap a b)) = -pf A := by
  suffices h : ∀ d : ℕ, ∀ (B : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ), Bᵀ = -B →
      ∀ (u v : Fin (2 * k)), u.val < v.val → v.val - u.val = d →
        pf (B.submatrix (Equiv.swap u v) (Equiv.swap u v)) = -pf B by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact h (b.val - a.val) A hA a b hlt rfl
    · rw [Equiv.swap_comm]
      exact h (a.val - b.val) A hA b a hgt rfl
  intro d
  induction d with
  | zero => intro _ _ u v hlt h0; omega
  | succ d ih =>
    intro B hB u v hlt hd
    have hv_lt : v.val < 2 * k := v.isLt
    by_cases hd0 : d = 0
    · subst hd0
      have hu1 : u.val + 1 < 2 * k := by omega
      have hv : v = ⟨u.val + 1, hu1⟩ := Fin.ext (by change v.val = u.val + 1; omega)
      rw [hv]
      exact pf_swap_adj B hB u hu1
    · have hu1 : u.val + 1 < 2 * k := by omega
      let u' : Fin (2 * k) := ⟨u.val + 1, hu1⟩
      have hu'v_val : u'.val = u.val + 1 := rfl
      have hu'v : u'.val < v.val := by omega
      have hne1 : u ≠ u' := by
        intro h; have hv := congrArg Fin.val h; rw [hu'v_val] at hv; omega
      have hne2 : u ≠ v := ne_of_lt hlt
      have hne3 : u' ≠ v := ne_of_lt hu'v
      have hcomp : Equiv.swap u v = Equiv.swap u u' * Equiv.swap u' v * Equiv.swap u u' := by
        ext x
        simp only [Equiv.Perm.mul_apply]
        by_cases hx1 : x = u
        · subst hx1
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hne2.symm hne3.symm]
        · by_cases hx2 : x = u'
          · subst hx2
            rw [Equiv.swap_apply_of_ne_of_ne hne1.symm hne3, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_left]
          · by_cases hx3 : x = v
            · subst hx3
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne2.symm hne3.symm,
                Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx3, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
                Equiv.swap_apply_of_ne_of_ne hx2 hx3, Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      have hsub1 : B.submatrix (Equiv.swap u v) (Equiv.swap u v) =
          ((B.submatrix (Equiv.swap u u') (Equiv.swap u u')).submatrix
            (Equiv.swap u' v) (Equiv.swap u' v)).submatrix
            (Equiv.swap u u') (Equiv.swap u u') := by
        ext i j; simp [hcomp]
      rw [hsub1, pf_swap_adj _ (submatrix_skew _ (submatrix_skew B hB _) _) u hu1,
        ih _ (submatrix_skew B hB _) u' v hu'v (by omega),
        pf_swap_adj B hB u hu1]
      ring

private theorem pf_perm {k : ℕ} (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (hA : Aᵀ = -A) (σ : Equiv.Perm (Fin (2 * k))) :
    pf (A.submatrix σ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * pf A := by
  induction σ using Equiv.Perm.swap_induction_on generalizing A with
  | one => simp
  | swap_mul f x y hxy ih =>
    have hmat : A.submatrix (Equiv.swap x y * f) (Equiv.swap x y * f) =
        (A.submatrix (Equiv.swap x y) (Equiv.swap x y)).submatrix f f := by
      ext i j; simp
    rw [hmat, ih _ (submatrix_skew A hA _), pf_swap A hA hxy,
      map_mul, Equiv.Perm.sign_swap hxy]
    push_cast
    ring

private theorem pf_eq_zero_of_eq_rows {k : ℕ} (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (hA : Aᵀ = -A) {p q : Fin (2 * k)} (hpq : p ≠ q) (hrow : ∀ j, A p j = A q j) :
    pf A = 0 := by
  have hcol : ∀ r, A r p = A r q := by
    intro r
    rw [skew_swap_entry A hA p r, skew_swap_entry A hA q r, hrow r]
  have hpq0 : A p q = 0 := by rw [hrow q]; exact skew_diag_zero A hA q
  have hqp0 : A q p = 0 := by rw [skew_swap_entry A hA p q, hpq0, neg_zero]
  have hfix : A.submatrix (Equiv.swap p q) (Equiv.swap p q) = A := by
    ext i j
    simp only [Matrix.submatrix_apply]
    by_cases hi1 : i = p
    · rw [hi1, Equiv.swap_apply_left]
      by_cases hj1 : j = p
      · rw [hj1, Equiv.swap_apply_left, skew_diag_zero A hA, skew_diag_zero A hA]
      · by_cases hj2 : j = q
        · rw [hj2, Equiv.swap_apply_right, hqp0, hpq0]
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2, hrow j]
    · by_cases hi2 : i = q
      · rw [hi2, Equiv.swap_apply_right]
        by_cases hj1 : j = p
        · rw [hj1, Equiv.swap_apply_left, hpq0, hqp0]
        · by_cases hj2 : j = q
          · rw [hj2, Equiv.swap_apply_right, skew_diag_zero A hA, skew_diag_zero A hA]
          · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2, ← hrow j]
      · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
        by_cases hj1 : j = p
        · rw [hj1, Equiv.swap_apply_left, ← hcol i]
        · by_cases hj2 : j = q
          · rw [hj2, Equiv.swap_apply_right, hcol i]
          · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  have h := pf_swap A hA hpq
  rw [hfix] at h
  linarith

private def moveToZeroPerm {n : ℕ} (a : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  { toFun := Fin.cases a a.succAbove
    invFun := fun x => if h : x = a then 0 else (finRemove a x h).succ
    left_inv := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp only [Fin.cases_succ, dif_neg (Fin.succAbove_ne a j), finRemove_succAbove]
    right_inv := by
      intro x
      by_cases h : x = a
      · subst h; simp
      · simp only [dif_neg h, Fin.cases_succ, succAbove_finRemove] }

private theorem sign_moveToZeroPerm {n : ℕ} (a : Fin (n + 1)) :
    ((Equiv.Perm.sign (moveToZeroPerm a) : ℤ) : ℝ) = (-1 : ℝ) ^ a.val := by
  induction a using Fin.induction with
  | zero =>
    have h1 : moveToZeroPerm (0 : Fin (n + 1)) = 1 := by
      apply Equiv.ext; intro i
      refine Fin.cases (by simp [moveToZeroPerm]) (fun j => by simp [moveToZeroPerm]) i
    rw [h1, map_one]; simp
  | succ x ih =>
    have hxlt : x.castSucc < x.succ := Fin.castSucc_lt_succ
    have hrel : moveToZeroPerm x.succ = Equiv.swap x.castSucc x.succ * moveToZeroPerm x.castSucc := by
      apply Equiv.ext; intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [moveToZeroPerm, Equiv.Perm.mul_apply]
      · simp only [moveToZeroPerm, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Fin.cases_succ]
        by_cases hj1 : j.castSucc < x.castSucc
        · have hj2 : j.castSucc < x.succ := lt_trans hj1 hxlt
          rw [Fin.succAbove_of_castSucc_lt _ _ hj1, Fin.succAbove_of_castSucc_lt _ _ hj2]
          exact (Equiv.swap_apply_of_ne_of_ne (ne_of_lt hj1) (ne_of_lt hj2)).symm
        · have hle1 : x.castSucc ≤ j.castSucc := le_of_not_gt hj1
          by_cases hj2 : j.castSucc < x.succ
          · have heq : j = x := Fin.ext (by
              have h1' : x.val ≤ j.val := hle1
              have h2' : j.val < x.val + 1 := hj2
              omega)
            subst heq
            rw [Fin.succAbove_of_castSucc_lt _ _ hxlt,
              Fin.succAbove_of_le_castSucc _ _ (le_refl _), Equiv.swap_apply_right]
          · have hle2 : x.succ ≤ j.castSucc := le_of_not_gt hj2
            rw [Fin.succAbove_of_le_castSucc _ _ hle1, Fin.succAbove_of_le_castSucc _ _ hle2]
            have hne1 : j.succ ≠ x.castSucc := by
              intro h; have hv := congrArg Fin.val h; have h2' : x.val + 1 ≤ j.val := hle2; simp at hv; omega
            have hne2 : j.succ ≠ x.succ := by
              intro h; have hv := congrArg Fin.val h; have h2' : x.val + 1 ≤ j.val := hle2; simp at hv; omega
            exact (Equiv.swap_apply_of_ne_of_ne hne1 hne2).symm
    rw [hrel, map_mul, Equiv.Perm.sign_swap (ne_of_lt hxlt)]
    push_cast
    rw [ih, Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring

private theorem pf_expand_row {k : ℕ} (A : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ)
    (hA : Aᵀ = -A) (a : Fin (2 * (k + 1))) :
    pf A = ∑ j : Fin (2 * k + 1),
      ((-1 : ℝ) ^ (a.val + j.val)) * A a (a.succAbove j) *
        pf (A.submatrix (fun i : Fin (2 * k) => a.succAbove (j.succAbove i))
                        (fun i : Fin (2 * k) => a.succAbove (j.succAbove i))) := by
  let σ : Equiv.Perm (Fin (2 * (k + 1))) := moveToZeroPerm a
  have hp := pf_perm A hA σ
  rw [sign_moveToZeroPerm] at hp
  have hmul : pf A = (-1 : ℝ) ^ a.val * pf (A.submatrix σ σ) := by
    rw [hp, ← mul_assoc, ← mul_pow]; norm_num
  rw [hmul]
  conv_lhs => rhs; unfold pf
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def]
  change (-1 : ℝ) ^ a.val * (((-1 : ℝ) ^ j.val) * A a (a.succAbove j) *
      pf (A.submatrix (fun i : Fin (2 * k) => a.succAbove (j.succAbove i))
                      (fun i : Fin (2 * k) => a.succAbove (j.succAbove i)))) = _
  rw [pow_add]; ring

private theorem pf_transvection {k : ℕ} (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)
    (hA : Aᵀ = -A) {p q : Fin (2 * k)} (hpq : p ≠ q) (c : ℝ) :
    let E : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
      1 + Matrix.of (fun i j => if i = p ∧ j = q then c else 0)
    pf (E * A * Eᵀ) = pf A := by
  intro E
  cases k with
  | zero => exact (Fin.elim0 p)
  | succ k =>
    let σ1 : Equiv.Perm (Fin (2 * (k + 1))) := Equiv.swap 0 p
    let q1 : Fin (2 * (k + 1)) := σ1 q
    have hq1_ne : q1 ≠ 0 := by
      intro h; apply hpq
      have := congrArg σ1 h; simp [q1, σ1] at this; exact this.symm
    let σ2 : Equiv.Perm (Fin (2 * (k + 1))) := Equiv.swap 1 q1
    let σ : Equiv.Perm (Fin (2 * (k + 1))) := σ1 * σ2
    have hσ0 : σ 0 = p := by
      simp only [σ, Equiv.Perm.mul_apply]
      have h0ne1 : (0 : Fin (2 * (k + 1))) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
      rw [Equiv.swap_apply_of_ne_of_ne h0ne1 hq1_ne.symm]
      exact Equiv.swap_apply_left 0 p
    have hσ1 : σ 1 = q := by
      simp only [σ, Equiv.Perm.mul_apply, σ2, Equiv.swap_apply_left, q1, σ1, Equiv.swap_apply_self]
    have hEAE_skew : (E * A * Eᵀ)ᵀ = -(E * A * Eᵀ) := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hA, neg_mul, mul_neg, Matrix.mul_assoc]
    let B := A.submatrix σ σ
    have hB : Bᵀ = -B := submatrix_skew A hA σ
    let E0 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ :=
      1 + Matrix.of (fun i j => if i = 0 ∧ j = 1 then c else 0)
    have hconj : (E * A * Eᵀ).submatrix σ σ = E0 * B * E0ᵀ := by
      ext i j
      have hE_sub : E.submatrix σ σ = E0 := by
        ext a b
        simp only [E, E0, Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
        have ha : σ a = p ↔ a = 0 := by rw [← hσ0]; exact σ.injective.eq_iff
        have hb : σ b = q ↔ b = 1 := by rw [← hσ1]; exact σ.injective.eq_iff
        have hab : σ a = σ b ↔ a = b := σ.injective.eq_iff
        simp [ha, hb, hab]
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, B]
      calc ∑ x, (∑ y, E (σ i) y * A y x) * E (σ j) x
          = ∑ x, (∑ y, E (σ i) (σ y) * A (σ y) (σ x)) * E (σ j) (σ x) := by
            rw [← Equiv.sum_comp σ]
            apply Finset.sum_congr rfl; intro x _; rw [← Equiv.sum_comp σ]
        _ = ∑ x, (∑ y, E0 i y * A (σ y) (σ x)) * E0 j x := by
            apply Finset.sum_congr rfl; intro x _
            congr 1
            · apply Finset.sum_congr rfl; intro y _; rw [← hE_sub]; rfl
            · rw [← hE_sub]; rfl
    have hpf0 : pf (E0 * B * E0ᵀ) = pf B := by
      have hE0_mul : ∀ i j, (E0 * B * E0ᵀ) i j =
          B i j + (if i = 0 then c * B 1 j else 0) + (if j = 0 then c * B i 1 else 0) := by
        intro i j
        have hstep1 : ∀ a b, (E0 * B) a b = B a b + (if a = 0 then c * B 1 b else 0) := by
          intro a b
          simp only [Matrix.mul_apply, E0, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, add_mul]
          rw [Finset.sum_add_distrib]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
          congr 1; by_cases ha : a = 0 <;> simp [ha]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, hstep1, E0, Matrix.add_apply,
          Matrix.one_apply, Matrix.of_apply, mul_add]
        rw [Finset.sum_add_distrib]
        simp only [mul_ite, mul_one, mul_zero]
        by_cases hj : j = 0
        · subst hj
          have hB11 : B 1 1 = 0 := skew_diag_zero B hB 1
          by_cases hi : i = 0
          · subst hi; simp [hB11]; ring
          · simp [hi]; ring
        · simp [hj]
      let C : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ :=
        Matrix.of fun i j =>
          if i = 0 then (if j = 0 then 0 else B 1 j)
          else (if j = 0 then B i 1 else B i j)
      have hC_skew : Cᵀ = -C := by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.neg_apply, C, Matrix.of_apply]
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · subst hi; subst hj; simp
        · subst hi; simp [hj, skew_swap_entry B hB 1 j]
        · subst hj; simp [hi, skew_swap_entry B hB i 1]
        · simp [hi, hj, skew_swap_entry B hB i j]
      have hC_zero : pf C = 0 := by
        apply pf_eq_zero_of_eq_rows C hC_skew (show (0 : Fin (2 * (k + 1))) ≠ 1 by
          intro h; have := congrArg Fin.val h; simp at this)
        intro j
        simp only [C, Matrix.of_apply, ite_true]
        have h10 : (1 : Fin (2 * (k + 1))) ≠ 0 := by intro h; have := congrArg Fin.val h; simp at this
        by_cases hj : j = 0
        · subst hj; simp [h10, skew_diag_zero B hB 1]
        · simp [hj, h10]
      have hpf_split : pf (E0 * B * E0ᵀ) = pf B + c * pf C := by
        unfold pf
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hsub1 : (E0 * B * E0ᵀ).submatrix (fun i : Fin (2 * k) => (j.succAbove i).succ)
            (fun i : Fin (2 * k) => (j.succAbove i).succ) =
            B.submatrix (fun i : Fin (2 * k) => (j.succAbove i).succ)
              (fun i : Fin (2 * k) => (j.succAbove i).succ) := by
          ext a b; simp [hE0_mul, Fin.succ_ne_zero]
        have hsub2 : C.submatrix (fun i : Fin (2 * k) => (j.succAbove i).succ)
            (fun i : Fin (2 * k) => (j.succAbove i).succ) =
            B.submatrix (fun i : Fin (2 * k) => (j.succAbove i).succ)
              (fun i : Fin (2 * k) => (j.succAbove i).succ) := by
          ext a b; simp [C, Fin.succ_ne_zero]
        rw [hsub1, hsub2, hE0_mul]
        simp only [ite_true, Fin.succ_ne_zero, ite_false, add_zero, C, Matrix.of_apply]
        ring
      rw [hpf_split, hC_zero, mul_zero, add_zero]
    have h1 := pf_perm (E * A * Eᵀ) hEAE_skew σ
    have h2 := pf_perm A hA σ
    rw [hconj, hpf0] at h1
    have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    exact mul_left_cancel₀ hsign_ne (h1.symm.trans h2)

private def pfElimStep (k : ℕ) (a : ℝ) :
    ℕ → Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ →
      Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ
  | 0, M => M
  | n + 1, M =>
    if h : n < 2 * k then
      let idx : Fin (2 * (k + 1)) := ⟨n + 2, by omega⟩
      let E1 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ :=
        1 + Matrix.of (fun r c => if r = idx ∧ c = 0 then -(M idx 1 / a) else 0)
      let M1 := E1 * M * E1ᵀ
      let E2 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ :=
        1 + Matrix.of (fun r c => if r = idx ∧ c = 1 then M1 idx 0 / a else 0)
      let M2 := E2 * M1 * E2ᵀ
      pfElimStep k a n M2
    else pfElimStep k a n M

private theorem transvection_det_one {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (c : ℝ) :
    (1 + Matrix.of (fun r s : Fin n => if r = p ∧ s = q then c else 0)).det = 1 := by
  cases n with
  | zero => exact (Fin.elim0 p)
  | succ m =>
    cases m with
    | zero => exact absurd ((Fin.eq_zero p).trans (Fin.eq_zero q).symm) hpq
    | succ m' =>
      let τ : Equiv.Perm (Fin (m' + 2)) := Equiv.swap 0 p
      let q1 : Fin (m' + 2) := τ q
      have hq1_ne : q1 ≠ 0 := by
        intro h; apply hpq; have := congrArg τ h; simp [q1, τ] at this; exact this.symm
      let σp : Equiv.Perm (Fin (m' + 2)) := τ * Equiv.swap 1 q1
      have h0 : σp 0 = p := by
        simp only [σp, Equiv.Perm.mul_apply]
        have h01 : (0 : Fin (m' + 2)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
        rw [Equiv.swap_apply_of_ne_of_ne h01 hq1_ne.symm]; exact Equiv.swap_apply_left 0 p
      have h1 : σp 1 = q := by
        simp only [σp, Equiv.Perm.mul_apply, Equiv.swap_apply_left, q1, τ, Equiv.swap_apply_self]
      rw [← Matrix.det_submatrix_equiv_self σp]
      have htri : ((1 + Matrix.of (fun r s : Fin (m' + 2) => if r = p ∧ s = q then c else 0)).submatrix σp σp).BlockTriangular id := by
        intro i j hij
        simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
        have hne : σp i ≠ σp j := σp.injective.ne (ne_of_gt hij)
        have hnot : ¬ (σp i = p ∧ σp j = q) := by
          rintro ⟨hi, hj⟩
          have hi0 : i = 0 := σp.injective (hi.trans h0.symm)
          have hj1 : j = 1 := σp.injective (hj.trans h1.symm)
          subst hi0; subst hj1
          have : (1 : Fin (m' + 2)).val < (0 : Fin (m' + 2)).val := hij
          simp at this
        simp [hne, hnot]
      rw [Matrix.det_of_isUpperTriangular htri]
      apply Finset.prod_eq_one
      intro i _
      simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, ite_true]
      have : ¬ (σp i = p ∧ σp i = q) := fun ⟨h1', h2'⟩ => hpq (h1'.symm.trans h2')
      simp [this]

private theorem pf_sq_eq_det : ∀ {k : ℕ} (A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ),
    Aᵀ = -A → (pf A) ^ 2 = A.det := by
  intro k
  induction k with
  | zero => intro A _; simp [pf]
  | succ k ih =>
    intro A hA
    by_cases hrow0 : ∀ j : Fin (2 * k + 1), A 0 j.succ = 0
    · have hpf0 : pf A = 0 := by
        unfold pf; apply Finset.sum_eq_zero; intro j _; simp [hrow0 j]
      have hdet0 : A.det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (2 * (k + 1)))
        intro j
        refine Fin.cases ?_ (fun j' => hrow0 j') j
        exact skew_diag_zero A hA 0
      rw [hpf0, hdet0]; ring
    · obtain ⟨j0, hj0⟩ := Classical.not_forall.mp hrow0
      let σ : Equiv.Perm (Fin (2 * (k + 1))) := Equiv.swap 1 j0.succ
      let B := A.submatrix σ σ
      have hB : Bᵀ = -B := submatrix_skew A hA σ
      have hB_pf : (pf B) ^ 2 = (pf A) ^ 2 := by
        rw [pf_perm A hA σ, mul_pow]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hB_det : B.det = A.det := Matrix.det_submatrix_equiv_self σ A
      have hB01 : B 0 1 ≠ 0 := by
        have h0ne1 : (0 : Fin (2 * (k + 1))) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
        have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne h0ne1 (Fin.succ_ne_zero _).symm
        have hσ1 : σ 1 = j0.succ := Equiv.swap_apply_left _ _
        simp only [B, Matrix.submatrix_apply, hσ0, hσ1]
        exact hj0
      let a := B 0 1
      have ha_ne : a ≠ 0 := hB01
      have hstep_inv : ∀ (m : ℕ), m ≤ 2 * k →
          ∀ (M : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ),
          Mᵀ = -M → M 0 1 = a →
          (∀ j : Fin (2 * (k + 1)), m + 2 ≤ j.val → M j 0 = 0 ∧ M j 1 = 0) →
          let R := pfElimStep k a m M
          Rᵀ = -R ∧ pf R = pf M ∧ R.det = M.det ∧ R 0 1 = a ∧
            (∀ j : Fin (2 * (k + 1)), 2 ≤ j.val → R j 0 = 0 ∧ R j 1 = 0) := by
        intro m
        induction m with
        | zero =>
          intro _ M hM hM01 hzero
          exact ⟨hM, rfl, rfl, hM01, fun j hj => hzero j hj⟩
        | succ n ihM =>
          intro hle M hM hM01 hzero
          have hlt : n < 2 * k := by omega
          let idx : Fin (2 * (k + 1)) := ⟨n + 2, by omega⟩
          have hidx0 : idx ≠ 0 := by intro h; have := congrArg Fin.val h; simp [idx] at this
          have hidx1 : idx ≠ 1 := by
            intro h
            have hv := congrArg Fin.val h
            have h1v : (1 : Fin (2 * (k + 1))).val = 1 := by
              change 1 % (2 * (k + 1)) = 1
              exact Nat.mod_eq_of_lt (by omega)
            rw [h1v] at hv
            simp [idx] at hv
          let E1m : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ :=
            1 + Matrix.of (fun r c => if r = idx ∧ c = 0 then -(M idx 1 / a) else 0)
          let M1 := E1m * M * E1mᵀ
          let E2m : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ :=
            1 + Matrix.of (fun r c => if r = idx ∧ c = 1 then M1 idx 0 / a else 0)
          let M2 := E2m * M1 * E2mᵀ
          have hM1_skew : M1ᵀ = -M1 := by
            change (E1m * M * E1mᵀ)ᵀ = -(E1m * M * E1mᵀ)
            rw [transpose_mul, transpose_mul, transpose_transpose, hM, neg_mul, mul_neg, ← Matrix.mul_assoc]
          have hM2_skew : M2ᵀ = -M2 := by
            change (E2m * M1 * E2mᵀ)ᵀ = -(E2m * M1 * E2mᵀ)
            rw [transpose_mul, transpose_mul, transpose_transpose, hM1_skew, neg_mul, mul_neg, ← Matrix.mul_assoc]
          have htrans_entry : ∀ (X : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ),
              Xᵀ = -X → ∀ (p q : Fin (2 * (k + 1))) (t : ℝ) (r c : Fin (2 * (k + 1))),
              (((1 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ) +
                  Matrix.of (fun u v => if u = p ∧ v = q then t else 0)) * X *
                ((1 : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ) +
                  Matrix.of (fun u v => if u = p ∧ v = q then t else 0))ᵀ) r c =
              X r c + (if r = p then t * X q c else 0) + (if c = p then t * X r q else 0) := by
            intro X hX p q t r c
            let E : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ :=
              1 + Matrix.of (fun u v : Fin (2 * (k + 1)) => if u = p ∧ v = q then t else 0)
            have hL : ∀ u v, (E * X) u v = X u v + (if u = p then t * X q v else 0) := by
              intro u v
              simp only [E, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, add_mul]
              rw [Finset.sum_add_distrib]
              simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
              congr 1
              by_cases hu : u = p
              · subst hu; simp
              · simp [hu]
            simp only [Matrix.mul_apply, Matrix.transpose_apply]
            change ∑ x, (E * X) r x * E c x = _
            simp_rw [hL]
            simp only [E, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, mul_add]
            rw [Finset.sum_add_distrib]
            have hs1 : ∑ x, (X r x + if r = p then t * X q x else 0) * (if c = x then 1 else 0) =
                X r c + (if r = p then t * X q c else 0) := by
              simp
            have hs2 : ∑ x, (X r x + if r = p then t * X q x else 0) * (if c = p ∧ x = q then t else 0) =
                if c = p then t * X r q else 0 := by
              by_cases hc : c = p
              · subst hc
                simp only [true_and, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
                by_cases hr : r = c
                · subst hr; simp [skew_diag_zero X hX q]; ring
                · simp [hr]; ring
              · simp [hc]
            rw [hs1, hs2]
          have hM1_entry : ∀ r c, M1 r c =
              M r c + (if r = idx then -(M idx 1 / a) * M 0 c else 0) +
                (if c = idx then -(M idx 1 / a) * M r 0 else 0) :=
            htrans_entry M hM idx 0 _
          have hM2_entry : ∀ r c, M2 r c =
              M1 r c + (if r = idx then (M1 idx 0 / a) * M1 1 c else 0) +
                (if c = idx then (M1 idx 0 / a) * M1 r 1 else 0) :=
            htrans_entry M1 hM1_skew idx 1 _
          have hM1_01 : M1 0 1 = a := by simp [hM1_entry, hidx0.symm, hidx1.symm, hM01]
          have hM1_10 : M1 1 0 = -a := by rw [skew_swap_entry M1 hM1_skew 0 1, hM1_01]
          have hM1_idx1 : M1 idx 1 = 0 := by
            simp only [hM1_entry, ite_true, hidx1.symm, ite_false, add_zero, hM01]
            field_simp [ha_ne]; ring
          have hM2_01 : M2 0 1 = a := by simp [hM2_entry, hidx0.symm, hidx1.symm, hM1_01]
          have hM2_zero : ∀ j : Fin (2 * (k + 1)), n + 2 ≤ j.val → M2 j 0 = 0 ∧ M2 j 1 = 0 := by
            intro j hj
            by_cases hjeq : j = idx
            · subst hjeq
              constructor
              · simp only [hM2_entry, ite_true, hidx0.symm, ite_false, add_zero, hM1_10]
                field_simp [ha_ne]; ring
              · simp only [hM2_entry, ite_true, hidx1.symm, ite_false, add_zero, hM1_idx1,
                  skew_diag_zero M1 hM1_skew 1, mul_zero]
            · have hjgt : n + 1 + 2 ≤ j.val := by
                have : j.val ≠ n + 2 := fun hv => hjeq (Fin.ext hv)
                omega
              have hzj := hzero j hjgt
              have hM1j0 : M1 j 0 = 0 := by simp [hM1_entry, hjeq, hidx0.symm, hzj.1]
              have hM1j1 : M1 j 1 = 0 := by simp [hM1_entry, hjeq, hidx1.symm, hzj.2]
              exact ⟨by simp [hM2_entry, hjeq, hidx0.symm, hM1j0],
                     by simp [hM2_entry, hjeq, hidx1.symm, hM1j1]⟩
          have hpf1 : pf M1 = pf M := pf_transvection M hM hidx0 _
          have hpf2 : pf M2 = pf M1 := pf_transvection M1 hM1_skew hidx1 _
          have hdet1 : M1.det = M.det := by
            dsimp only [M1]; rw [det_mul, det_mul, det_transpose, transvection_det_one idx 0 hidx0 _]; ring
          have hdet2 : M2.det = M1.det := by
            dsimp only [M2]; rw [det_mul, det_mul, det_transpose, transvection_det_one idx 1 hidx1 _]; ring
          have hrec := ihM (by omega) M2 hM2_skew hM2_01 hM2_zero
          have hdef : pfElimStep k a (n + 1) M = pfElimStep k a n M2 := by
            simp [pfElimStep, hlt, M2, M1, E2m, E1m, idx]
          dsimp only
          rw [hdef]
          exact ⟨hrec.1, hrec.2.1.trans (hpf2.trans hpf1), hrec.2.2.1.trans (hdet2.trans hdet1),
            hrec.2.2.2.1, hrec.2.2.2.2⟩
      let R := pfElimStep k a (2 * k) B
      have hRall : Rᵀ = -R ∧ pf R = pf B ∧ R.det = B.det ∧ R 0 1 = a ∧
          (∀ j : Fin (2 * (k + 1)), 2 ≤ j.val → R j 0 = 0 ∧ R j 1 = 0) :=
        hstep_inv (2 * k) (le_refl _) B hB rfl (fun j hj => by have := j.isLt; omega)
      obtain ⟨hRskew, hRpf, hRdet, hR01, hRzero⟩ := hRall
      let C : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
        R.submatrix (fun i : Fin (2 * k) => i.succ.succ) (fun i : Fin (2 * k) => i.succ.succ)
      have hCskew : Cᵀ = -C := submatrix_skew R hRskew _
      have hR0_gt : ∀ j : Fin (2 * k), R 0 j.succ.succ = 0 := by
        intro j
        rw [skew_swap_entry R hRskew j.succ.succ 0, (hRzero j.succ.succ (by simp)).1, neg_zero]
      have hR1_gt : ∀ j : Fin (2 * k), R 1 j.succ.succ = 0 := by
        intro j
        rw [skew_swap_entry R hRskew j.succ.succ 1, (hRzero j.succ.succ (by simp)).2, neg_zero]
      have hpfR : pf R = a * pf C := by
        conv_lhs => unfold pf
        rw [Fin.sum_univ_succ]
        have htail : ∑ j : Fin (2 * k),
            ((-1 : ℝ) ^ j.succ.val) * R 0 j.succ.succ *
              pf (R.submatrix (fun i : Fin (2 * k) => (j.succ.succAbove i).succ)
                              (fun i : Fin (2 * k) => (j.succ.succAbove i).succ)) = 0 := by
          apply Finset.sum_eq_zero; intro j _; simp [hR0_gt j]
        rw [htail, add_zero]
        simp only [Fin.val_zero, pow_zero, one_mul]
        have h01 : (0 : Fin (2 * k + 1)).succ = (1 : Fin (2 * (k + 1))) := rfl
        have hsub : (fun i : Fin (2 * k) => ((0 : Fin (2 * k + 1)).succAbove i).succ) =
            (fun i : Fin (2 * k) => i.succ.succ) := by funext i; simp
        rw [h01, hR01, hsub]
      have hdetR : R.det = a ^ 2 * C.det := by
        let e : Fin 2 ⊕ Fin (2 * k) ≃ Fin (2 * (k + 1)) :=
          { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (fun j => j.succ.succ)
            invFun := fun x => if h : x.val < 2 then Sum.inl ⟨x.val, h⟩ else Sum.inr ⟨x.val - 2, by omega⟩
            left_inv := by
              rintro (i | j)
              · simp [i.isLt]
              · simp
            right_inv := by
              intro x; by_cases h : x.val < 2
              · simp [h]
              · simp only [dif_neg h, Sum.elim_inr]; ext; simp; omega }
        let A2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, a], ![-a, 0]]
        have hblocks : R.submatrix e e = Matrix.fromBlocks A2 0 0 C := by
          ext i j
          rcases i with i | i <;> rcases j with j | j
          · fin_cases i <;> fin_cases j
            · simp [e, A2, skew_diag_zero R hRskew]
            · simp [e, A2]; exact hR01
            · simp [e, A2]; rw [skew_swap_entry R hRskew 0 1, hR01]
            · simp [e, A2, skew_diag_zero R hRskew]
          · fin_cases i
            · simp [e]; exact hR0_gt j
            · simp [e]; exact hR1_gt j
          · fin_cases j
            · simp [e]; exact (hRzero i.succ.succ (by simp)).1
            · simp [e]; exact (hRzero i.succ.succ (by simp)).2
          · simp [e, C]
        rw [← Matrix.det_submatrix_equiv_self e R, hblocks, Matrix.det_fromBlocks_zero₁₂]
        have hA2det : A2.det = a ^ 2 := by
          rw [Matrix.det_fin_two]; simp [A2]; ring
        rw [hA2det]
      calc (pf A) ^ 2 = (pf B) ^ 2 := hB_pf.symm
        _ = (pf R) ^ 2 := by rw [hRpf]
        _ = (a * pf C) ^ 2 := by rw [hpfR]
        _ = a ^ 2 * (pf C) ^ 2 := by ring
        _ = a ^ 2 * C.det := by rw [ih C hCskew]
        _ = R.det := hdetR.symm
        _ = B.det := hRdet
        _ = A.det := hB_det

-- ============================================================================
-- MODULE 4: Jordan-Wigner, Bogoliubov diagonalization, and TFIM ground state
-- ============================================================================

private def flipBit {N : ℕ} (s : Fin N → Bool) (a : Fin N) : Fin N → Bool :=
  Function.update s a (!(s a))

private theorem flipBit_apply_self {N : ℕ} (s : Fin N → Bool) (a : Fin N) :
    flipBit s a a = !(s a) := by
  simp [flipBit]

private theorem flipBit_apply_ne {N : ℕ} (s : Fin N → Bool) {a b : Fin N} (h : b ≠ a) :
    flipBit s a b = s b := by
  simp [flipBit, h]

private theorem flipBit_self {N : ℕ} (s : Fin N → Bool) (a : Fin N) :
    flipBit (flipBit s a) a = s := by
  funext i
  by_cases h : i = a
  · subst h; simp [flipBit]
  · simp [flipBit, h]

private theorem flipBit_comm {N : ℕ} (s : Fin N → Bool) {a b : Fin N} (h : a ≠ b) :
    flipBit (flipBit s a) b = flipBit (flipBit s b) a := by
  funext i
  by_cases hia : i = a
  · subst hia; simp [flipBit, h]
  · by_cases hib : i = b
    · subst hib; simp [flipBit, h.symm]
    · simp [flipBit, hia, hib]

private def occSet {N : ℕ} (s : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N => s i = true)

private def occCount {N : ℕ} (s : Fin N → Bool) : ℕ := (occSet s).card

private theorem occSet_flipBit_true {N : ℕ} (s : Fin N → Bool) {a : Fin N} (ha : s a = true) :
    occSet (flipBit s a) = (occSet s).erase a := by
  ext i
  simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases h : i = a
  · subst h; simp [flipBit, ha]
  · simp [flipBit, h]

private theorem occSet_flipBit_false {N : ℕ} (s : Fin N → Bool) {a : Fin N} (ha : s a = false) :
    occSet (flipBit s a) = insert a (occSet s) := by
  ext i
  simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  by_cases h : i = a
  · subst h; simp [flipBit, ha]
  · simp [flipBit, h]

private theorem occCount_flipBit_true {N : ℕ} (s : Fin N → Bool) {a : Fin N} (ha : s a = true) :
    occCount (flipBit s a) + 1 = occCount s := by
  unfold occCount
  rw [occSet_flipBit_true s ha, Finset.card_erase_add_one]
  simp [occSet, ha]

private theorem occCount_flipBit_false {N : ℕ} (s : Fin N → Bool) {a : Fin N} (ha : s a = false) :
    occCount (flipBit s a) = occCount s + 1 := by
  unfold occCount
  rw [occSet_flipBit_false s ha, Finset.card_insert_of_notMem]
  simp [occSet, ha]

private def jwCount {N : ℕ} (s : Fin N → Bool) (a : Fin N) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => i.val < a.val ∧ s i = true)).card

private def jwSign {N : ℕ} (s : Fin N → Bool) (a : Fin N) : ℂ :=
  (-1 : ℂ) ^ jwCount s a

private theorem jwSign_sq {N : ℕ} (s : Fin N → Bool) (a : Fin N) :
    jwSign s a * jwSign s a = 1 := by
  unfold jwSign
  rw [← mul_pow]
  norm_num

private theorem jwSign_star {N : ℕ} (s : Fin N → Bool) (a : Fin N) :
    star (jwSign s a) = jwSign s a := by
  simp [jwSign]

private theorem jwCount_flipBit_of_ge {N : ℕ} (s : Fin N → Bool) {a b : Fin N}
    (h : a.val ≤ b.val) : jwCount (flipBit s b) a = jwCount s a := by
  unfold jwCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨hlt, hs⟩
  · have hne : i ≠ b := fun heq => by subst heq; omega
    exact ⟨hlt, by rwa [flipBit_apply_ne s hne] at hs⟩
  · have hne : i ≠ b := fun heq => by subst heq; omega
    exact ⟨hlt, by rwa [flipBit_apply_ne s hne]⟩

private theorem jwSign_flipBit_of_ge {N : ℕ} (s : Fin N → Bool) {a b : Fin N}
    (h : a.val ≤ b.val) : jwSign (flipBit s b) a = jwSign s a := by
  simp [jwSign, jwCount_flipBit_of_ge s h]

private theorem jwSign_flipBit_of_lt {N : ℕ} (s : Fin N → Bool) {a b : Fin N}
    (h : b.val < a.val) : jwSign (flipBit s b) a = -jwSign s a := by
  unfold jwSign jwCount
  let S1 := Finset.univ.filter (fun i : Fin N => i.val < a.val ∧ s i = true)
  let S2 := Finset.univ.filter (fun i : Fin N => i.val < a.val ∧ flipBit s b i = true)
  change (-1 : ℂ) ^ S2.card = -((-1 : ℂ) ^ S1.card)
  cases hsb : s b
  · have hS2 : S2 = insert b S1 := by
      ext i
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi : i = b
      · subst hi; simp [flipBit, hsb, h]
      · simp [flipBit, hi]
    have hbnot : b ∉ S1 := by simp [S1, hsb]
    rw [hS2, Finset.card_insert_of_notMem hbnot, pow_succ]
    ring
  · have hS2 : S2 = S1.erase b := by
      ext i
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hi : i = b
      · subst hi; simp [flipBit, hsb]
      · simp [flipBit, hi]
    have hbmem : b ∈ S1 := by
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨h, hsb⟩
    have hcard : S2.card + 1 = S1.card := by rw [hS2, Finset.card_erase_add_one hbmem]
    rw [← hcard, pow_succ]
    ring

private theorem jwSign_swap {N : ℕ} (s : Fin N → Bool) {a b : Fin N} (hab : a ≠ b) :
    jwSign s a * jwSign (flipBit s a) b = -(jwSign s b * jwSign (flipBit s b) a) := by
  rcases lt_or_gt_of_ne (fun hv => hab (Fin.ext hv)) with hlt | hgt
  · rw [jwSign_flipBit_of_lt s hlt, jwSign_flipBit_of_ge s hlt.le]; ring
  · rw [jwSign_flipBit_of_ge s hgt.le, jwSign_flipBit_of_lt s hgt]; ring

private abbrev Fock (N : ℕ) := (Fin N → Bool) → ℂ

private def fockInner {N : ℕ} (f g : Fock N) : ℂ :=
  ∑ s : Fin N → Bool, star (f s) * g s

private def cOp {N : ℕ} (a : Fin N) (f : Fock N) : Fock N :=
  fun s => if s a then 0 else jwSign s a * f (flipBit s a)

private def cdagOp {N : ℕ} (a : Fin N) (f : Fock N) : Fock N :=
  fun s => if s a then jwSign s a * f (flipBit s a) else 0

private theorem cOp_add {N : ℕ} (a : Fin N) (f g : Fock N) :
    cOp a (f + g) = cOp a f + cOp a g := by
  funext s; simp only [cOp, Pi.add_apply]; split_ifs <;> ring

private theorem cOp_sub {N : ℕ} (a : Fin N) (f g : Fock N) :
    cOp a (f - g) = cOp a f - cOp a g := by
  funext s; simp only [cOp, Pi.sub_apply]; split_ifs <;> ring

private theorem cOp_smul {N : ℕ} (a : Fin N) (c : ℂ) (f : Fock N) :
    cOp a (c • f) = c • cOp a f := by
  funext s; simp only [cOp, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private theorem cOp_sum {N : ℕ} {ι : Type} (a : Fin N) (S : Finset ι) (f : ι → Fock N) :
    cOp a (∑ i ∈ S, f i) = ∑ i ∈ S, cOp a (f i) := by
  funext s
  simp only [cOp, Finset.sum_apply]
  split_ifs
  · simp
  · rw [Finset.mul_sum]

private theorem cdagOp_add {N : ℕ} (a : Fin N) (f g : Fock N) :
    cdagOp a (f + g) = cdagOp a f + cdagOp a g := by
  funext s; simp only [cdagOp, Pi.add_apply]; split_ifs <;> ring

private theorem cdagOp_sub {N : ℕ} (a : Fin N) (f g : Fock N) :
    cdagOp a (f - g) = cdagOp a f - cdagOp a g := by
  funext s; simp only [cdagOp, Pi.sub_apply]; split_ifs <;> ring

private theorem cdagOp_smul {N : ℕ} (a : Fin N) (c : ℂ) (f : Fock N) :
    cdagOp a (c • f) = c • cdagOp a f := by
  funext s; simp only [cdagOp, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private theorem cdagOp_sum {N : ℕ} {ι : Type} (a : Fin N) (S : Finset ι) (f : ι → Fock N) :
    cdagOp a (∑ i ∈ S, f i) = ∑ i ∈ S, cdagOp a (f i) := by
  funext s
  simp only [cdagOp, Finset.sum_apply]
  split_ifs
  · rw [Finset.mul_sum]
  · simp

private theorem cOp_anticomm {N : ℕ} (a b : Fin N) (f : Fock N) :
    cOp a (cOp b f) + cOp b (cOp a f) = 0 := by
  funext s
  simp only [Pi.add_apply, Pi.zero_apply, cOp]
  by_cases hab : a = b
  · subst hab
    cases hsa : s a
    · simp [flipBit_apply_self, hsa]
    · simp
  · have hba : b ≠ a := Ne.symm hab
    cases hsa : s a <;> cases hsb : s b
    · simp only [Bool.false_eq_true, ite_false, flipBit_apply_ne s hab, flipBit_apply_ne s hba,
        hsa, hsb, flipBit_comm s hab]
      have hsw := jwSign_swap s hab
      linear_combination f (flipBit (flipBit s b) a) * hsw
    · simp [flipBit_apply_ne s hba, hsb]
    · simp [flipBit_apply_ne s hab, hsa]
    · simp

private theorem cdagOp_anticomm {N : ℕ} (a b : Fin N) (f : Fock N) :
    cdagOp a (cdagOp b f) + cdagOp b (cdagOp a f) = 0 := by
  funext s
  simp only [Pi.add_apply, Pi.zero_apply, cdagOp]
  by_cases hab : a = b
  · subst hab
    cases hsa : s a
    · simp
    · simp [flipBit_apply_self, hsa]
  · have hba : b ≠ a := Ne.symm hab
    cases hsa : s a <;> cases hsb : s b
    · simp
    · simp [flipBit_apply_ne s hab, hsa]
    · simp [flipBit_apply_ne s hba, hsb]
    · simp only [ite_true, flipBit_apply_ne s hab, flipBit_apply_ne s hba,
        hsa, hsb, flipBit_comm s hab]
      have hsw := jwSign_swap s hab
      linear_combination f (flipBit (flipBit s b) a) * hsw

private theorem cOp_cdagOp_anticomm {N : ℕ} (a b : Fin N) (f : Fock N) :
    cOp a (cdagOp b f) + cdagOp b (cOp a f) = if a = b then f else 0 := by
  funext s
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, Pi.add_apply, cOp, cdagOp]
    cases hsa : s a
    · simp only [Bool.false_eq_true, ite_false, flipBit_apply_self, hsa, Bool.not_false,
        ite_true, add_zero, flipBit_self, jwSign_flipBit_of_ge s (le_refl _)]
      rw [← mul_assoc, jwSign_sq, one_mul]
    · simp only [ite_true, flipBit_apply_self, hsa, Bool.not_true, Bool.false_eq_true,
        ite_false, zero_add, flipBit_self, jwSign_flipBit_of_ge s (le_refl _)]
      rw [← mul_assoc, jwSign_sq, one_mul]
  · have hba : b ≠ a := Ne.symm hab
    simp only [hab, ite_false, Pi.add_apply, Pi.zero_apply, cOp, cdagOp]
    cases hsa : s a <;> cases hsb : s b
    · simp [flipBit_apply_ne s hba, hsb]
    · simp only [Bool.false_eq_true, ite_false, ite_true, flipBit_apply_ne s hab,
        flipBit_apply_ne s hba, hsa, hsb, flipBit_comm s hab]
      have hsw := jwSign_swap s hab
      linear_combination f (flipBit (flipBit s b) a) * hsw
    · simp
    · simp [flipBit_apply_ne s hab, hsa]

private theorem fockInner_self_re_nonneg {N : ℕ} (f : Fock N) :
    0 ≤ (fockInner f f).re := by
  unfold fockInner
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro s _
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [mul_self_nonneg (f s).re, mul_self_nonneg (f s).im]

private theorem fockInner_add_left {N : ℕ} (f₁ f₂ g : Fock N) :
    fockInner (f₁ + f₂) g = fockInner f₁ g + fockInner f₂ g := by
  simp only [fockInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

private theorem fockInner_add_right {N : ℕ} (f g₁ g₂ : Fock N) :
    fockInner f (g₁ + g₂) = fockInner f g₁ + fockInner f g₂ := by
  simp only [fockInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem fockInner_sub_right {N : ℕ} (f g₁ g₂ : Fock N) :
    fockInner f (g₁ - g₂) = fockInner f g₁ - fockInner f g₂ := by
  simp only [fockInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem fockInner_smul_left {N : ℕ} (c : ℂ) (f g : Fock N) :
    fockInner (c • f) g = star c * fockInner f g := by
  simp only [fockInner, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _; ring

private theorem fockInner_smul_right {N : ℕ} (c : ℂ) (f g : Fock N) :
    fockInner f (c • g) = c * fockInner f g := by
  simp only [fockInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _; ring

private theorem fockInner_sum_left {N : ℕ} {ι : Type} (S : Finset ι) (f : ι → Fock N) (g : Fock N) :
    fockInner (∑ i ∈ S, f i) g = ∑ i ∈ S, fockInner (f i) g := by
  simp only [fockInner, Finset.sum_apply, star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem fockInner_sum_right {N : ℕ} {ι : Type} (S : Finset ι) (f : Fock N) (g : ι → Fock N) :
    fockInner f (∑ i ∈ S, g i) = ∑ i ∈ S, fockInner f (g i) := by
  simp only [fockInner, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem fockInner_cOp_adj {N : ℕ} (a : Fin N) (f g : Fock N) :
    fockInner (cOp a f) g = fockInner f (cdagOp a g) := by
  unfold fockInner
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun s => flipBit s a
      invFun := fun s => flipBit s a
      left_inv := fun s => flipBit_self s a
      right_inv := fun s => flipBit_self s a }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro s _
  simp only [e, Equiv.coe_fn_mk, cOp, cdagOp, flipBit_apply_self, flipBit_self,
    jwSign_flipBit_of_ge s (le_refl _)]
  cases hsa : s a
  · simp
  · simp [star_mul, jwSign_star]; ring

private theorem fockInner_cdagOp_adj {N : ℕ} (a : Fin N) (f g : Fock N) :
    fockInner (cdagOp a f) g = fockInner f (cOp a g) := by
  unfold fockInner
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun s => flipBit s a
      invFun := fun s => flipBit s a
      left_inv := fun s => flipBit_self s a
      right_inv := fun s => flipBit_self s a }
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro s _
  simp only [e, Equiv.coe_fn_mk, cOp, cdagOp, flipBit_apply_self, flipBit_self,
    jwSign_flipBit_of_ge s (le_refl _)]
  cases hsa : s a
  · simp [star_mul, jwSign_star]; ring
  · simp

private theorem strictMono_eq_of_range_eq {m N : ℕ} (f g : Fin m → Fin N)
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) : f = g := by
  have hval : ∀ n (hn : n < m), f ⟨n, hn⟩ = g ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hfmem : f ⟨n, hn⟩ ∈ Set.range g := hr ▸ ⟨⟨n, hn⟩, rfl⟩
      obtain ⟨j, hj⟩ := hfmem
      have hgle : n ≤ j.val := by
        by_contra hlt
        have hlt' : j.val < n := by omega
        have heq := ih j.val hlt' j.isLt
        have h1 : f ⟨j.val, j.isLt⟩ = f ⟨n, hn⟩ := by rw [heq]; exact hj
        have h2 := hf.injective h1
        have h3 : (⟨j.val, j.isLt⟩ : Fin m).val = (⟨n, hn⟩ : Fin m).val := congrArg Fin.val h2
        dsimp only at h3
        omega
      have hgmem : g ⟨n, hn⟩ ∈ Set.range f := hr.symm ▸ ⟨⟨n, hn⟩, rfl⟩
      obtain ⟨i, hi⟩ := hgmem
      have hfle : n ≤ i.val := by
        by_contra hlt
        have hlt' : i.val < n := by omega
        have heq := ih i.val hlt' i.isLt
        have h1 : g ⟨i.val, i.isLt⟩ = g ⟨n, hn⟩ := by rw [← heq]; exact hi
        have h2 := hg.injective h1
        have h3 : (⟨i.val, i.isLt⟩ : Fin m).val = (⟨n, hn⟩ : Fin m).val := congrArg Fin.val h2
        dsimp only at h3
        omega
      have h1 : g ⟨n, hn⟩ ≤ g j := hg.monotone hgle
      have h2 : f ⟨n, hn⟩ ≤ f i := hf.monotone hfle
      rw [hj] at h1
      rw [hi] at h2
      exact le_antisymm h2 h1
  funext ⟨n, hn⟩
  exact hval n hn

private def pfSub {N : ℕ} (S : Finset (Fin N)) (k : ℕ) (h : S.card = 2 * k) : ℝ :=
  pf ((qReal N).submatrix (S.orderEmbOfFin h) (S.orderEmbOfFin h))

private theorem pfSub_congr {N : ℕ} {S₁ S₂ : Finset (Fin N)} {k₁ k₂ : ℕ}
    (hS : S₁ = S₂) (hk : k₁ = k₂) (h₁ : S₁.card = 2 * k₁) (h₂ : S₂.card = 2 * k₂) :
    pfSub S₁ k₁ h₁ = pfSub S₂ k₂ h₂ := by
  subst hS; subst hk; rfl

private def phiReal (N : ℕ) (s : Fin N → Bool) : ℝ :=
  if h : Even (occCount s) then
    pfSub (occSet s) (occCount s / 2) (by unfold occCount at h ⊢; obtain ⟨k, hk⟩ := h; omega)
  else 0

private def phiVec (N : ℕ) : Fock N := fun s => (phiReal N s : ℂ)

private theorem phiReal_sq_eq_det (N : ℕ) (s : Fin N → Bool) (he : Even (occCount s)) :
    (phiReal N s) ^ 2 =
      ((qReal N).submatrix (Subtype.val : {x : Fin N // s x = true} → Fin N) Subtype.val).det := by
  simp only [phiReal, dif_pos he, pfSub]
  have hcard : (occSet s).card = 2 * (occCount s / 2) := by
    unfold occCount at he ⊢; obtain ⟨k, hk⟩ := he; omega
  have hsub_skew : ((qReal N).submatrix ((occSet s).orderEmbOfFin hcard) ((occSet s).orderEmbOfFin hcard))ᵀ =
      -((qReal N).submatrix ((occSet s).orderEmbOfFin hcard) ((occSet s).orderEmbOfFin hcard)) :=
    submatrix_skew (qReal N) (qReal_skew N) _
  rw [pf_sq_eq_det _ hsub_skew]
  let iso : Fin (2 * (occCount s / 2)) ≃ {x : Fin N // s x = true} :=
    ((occSet s).orderIsoOfFin hcard).toEquiv.trans
      (Equiv.subtypeEquivRight (fun x => by simp [occSet]))
  have hsub : ((qReal N).submatrix (Subtype.val : {x : Fin N // s x = true} → Fin N) Subtype.val).submatrix
      iso iso = (qReal N).submatrix ((occSet s).orderEmbOfFin hcard) ((occSet s).orderEmbOfFin hcard) := by
    ext i j; rfl
  rw [← hsub, Matrix.det_submatrix_equiv_self]

private theorem jwCount_eq_index {N m : ℕ} (s : Fin N → Bool) (h : (occSet s).card = m)
    (j : Fin m) : jwCount s ((occSet s).orderEmbOfFin h j) = j.val := by
  let e := (occSet s).orderEmbOfFin h
  have hset : Finset.univ.filter (fun i : Fin N => i.val < (e j).val ∧ s i = true) =
      (Finset.univ.filter (fun l : Fin m => l.val < j.val)).image (fun l => e l) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hlt, hsi⟩
      have hi : i ∈ occSet s := by simp [occSet, hsi]
      have hrange : Set.range e = (occSet s : Set (Fin N)) := Finset.range_orderEmbOfFin (occSet s) h
      have himem : i ∈ Set.range e := hrange.symm ▸ hi
      obtain ⟨l, hl⟩ := himem
      refine ⟨l, ?_, hl⟩
      have hlt_fin : e l < e j := by rw [hl]; exact hlt
      exact e.strictMono.lt_iff_lt.mp hlt_fin
    · rintro ⟨l, hlt, rfl⟩
      have hmem : e l ∈ occSet s := Finset.orderEmbOfFin_mem (occSet s) h l
      simp only [occSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨e.strictMono hlt, hmem⟩
  unfold jwCount
  change (Finset.univ.filter (fun i : Fin N => i.val < (e j).val ∧ s i = true)).card = j.val
  rw [hset, Finset.card_image_of_injective _ e.injective]
  have hfin : (Finset.univ.filter (fun l : Fin m => l.val < j.val)).card = j.val := by
    have heq : (Finset.univ.filter (fun l : Fin m => l.val < j.val)).image Fin.val = Finset.range j.val := by
      ext n
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨l, hlt, rfl⟩; exact hlt
      · intro hlt; exact ⟨⟨n, lt_trans hlt j.isLt⟩, hlt, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
  exact hfin

private theorem orderEmbOfFin_erase {N m : ℕ} (S : Finset (Fin N)) (h : S.card = m + 1)
    (j : Fin (m + 1)) (h' : (S.erase (S.orderEmbOfFin h j)).card = m) :
    ((S.erase (S.orderEmbOfFin h j)).orderEmbOfFin h' : Fin m → Fin N) =
      fun i => S.orderEmbOfFin h (j.succAbove i) := by
  let e := S.orderEmbOfFin h
  let e' := (S.erase (e j)).orderEmbOfFin h'
  apply strictMono_eq_of_range_eq e' (fun i => e (j.succAbove i)) e'.strictMono
    (e.strictMono.comp (Fin.strictMono_succAbove j))
  rw [Finset.range_orderEmbOfFin]
  ext x
  simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨hxS, hxne⟩
    have hxrange : x ∈ Set.range e := (Finset.range_orderEmbOfFin S h).symm ▸ hxS
    obtain ⟨u, rfl⟩ := hxrange
    have huj : u ≠ j := fun hu => hxne (by rw [hu])
    exact ⟨finRemove j u huj, by rw [succAbove_finRemove]⟩
  · rintro ⟨i, rfl⟩
    refine ⟨Finset.orderEmbOfFin_mem S h _, ?_⟩
    intro heq
    exact Fin.succAbove_ne j i (e.injective heq)

private theorem bcs_eq (N : ℕ) (a : Fin N) :
    cOp a (phiVec N) = ∑ b : Fin N, ((qReal N a b : ℝ) : ℂ) • cdagOp b (phiVec N) := by
  funext s
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rcases Nat.even_or_odd (occCount s) with he | ho
  · have hc0 : cOp a (phiVec N) s = 0 := by
      unfold cOp
      split_ifs with hsa
      · rfl
      · have hfa : s a = false := Bool.eq_false_iff.mpr (by simpa using hsa)
        have hodd : ¬ Even (occCount (flipBit s a)) := by
          rw [occCount_flipBit_false s hfa]
          rintro ⟨m, hm⟩
          obtain ⟨k, hk⟩ := he
          omega
        simp [phiVec, phiReal, hodd]
    rw [hc0]
    symm
    apply Finset.sum_eq_zero
    intro b _
    unfold cdagOp
    split_ifs with hsb
    · have hodd : ¬ Even (occCount (flipBit s b)) := by
        have hcard := occCount_flipBit_true s hsb
        rintro ⟨m, hm⟩
        obtain ⟨k, hk⟩ := he
        omega
      simp [phiVec, phiReal, hodd]
    · simp
  · obtain ⟨k, hk⟩ := ho
    let S := occSet s
    have hScard : S.card = 2 * k + 1 := hk
    let e := S.orderEmbOfFin hScard
    have hrhs_sum : ∑ b : Fin N, (qReal N a b : ℂ) * cdagOp b (phiVec N) s =
        ((∑ j : Fin (2 * k + 1), ((-1 : ℝ) ^ j.val) * qReal N a (e j) *
            pf ((qReal N).submatrix (fun i : Fin (2 * k) => e (j.succAbove i))
                                    (fun i : Fin (2 * k) => e (j.succAbove i))) : ℝ) : ℂ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin N => s b = true)]
      have hzero : ∑ b ∈ Finset.univ.filter (fun b : Fin N => ¬ s b = true),
          (qReal N a b : ℂ) * cdagOp b (phiVec N) s = 0 := by
        apply Finset.sum_eq_zero
        intro b hb
        have hbf : s b ≠ true := (Finset.mem_filter.mp hb).2
        simp [cdagOp, hbf]
      rw [hzero, add_zero]
      change ∑ b ∈ S, (qReal N a b : ℂ) * cdagOp b (phiVec N) s = _
      have hSimg : S = Finset.univ.image (fun j : Fin (2 * k + 1) => e j) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        have hr : Set.range e = (S : Set (Fin N)) := Finset.range_orderEmbOfFin S hScard
        rw [← Finset.mem_coe, ← hr]
        rfl
      conv_lhs => rw [hSimg]
      rw [Finset.sum_image (fun x _ y _ hxy => e.injective hxy)]
      push_cast
      apply Finset.sum_congr rfl
      intro j _
      have hmem : e j ∈ S := Finset.orderEmbOfFin_mem S hScard j
      have hsej : s (e j) = true := (Finset.mem_filter.mp hmem).2
      have hcard_er : (S.erase (e j)).card = 2 * k := by
        rw [Finset.card_erase_of_mem hmem, hScard]; omega
      have hocc_flip : occCount (flipBit s (e j)) = 2 * k := by
        have := occCount_flipBit_true s hsej; omega
      have hev_flip : Even (occCount (flipBit s (e j))) := ⟨k, by omega⟩
      have hphi_flip : phiReal N (flipBit s (e j)) =
          pf ((qReal N).submatrix (fun i : Fin (2 * k) => e (j.succAbove i))
                                  (fun i : Fin (2 * k) => e (j.succAbove i))) := by
        simp only [phiReal, dif_pos hev_flip]
        have hcard_eq : (occSet (flipBit s (e j))).card = 2 * (occCount (flipBit s (e j)) / 2) := by
          unfold occCount at hocc_flip ⊢; omega
        have h1 := pfSub_congr (occSet_flipBit_true s hsej) (show occCount (flipBit s (e j)) / 2 = k by omega)
          hcard_eq hcard_er
        rw [h1]
        unfold pfSub
        have heq := orderEmbOfFin_erase S hScard j hcard_er
        change pf ((qReal N).submatrix ⇑((S.erase (e j)).orderEmbOfFin hcard_er)
            ⇑((S.erase (e j)).orderEmbOfFin hcard_er)) = _
        rw [heq]
      have hjw : jwCount s (e j) = j.val := jwCount_eq_index s hScard j
      simp only [cdagOp, hsej, ite_true, phiVec, hphi_flip, jwSign, hjw]
      ring
    rw [hrhs_sum]
    cases hsa : s a
    · -- s a = false: use pf_expand_row on S' = insert a S
      let S' := occSet (flipBit s a)
      have hS'eq : S' = insert a S := occSet_flipBit_false s hsa
      have hocc' : occCount (flipBit s a) = 2 * (k + 1) := by
        have := occCount_flipBit_false s hsa; omega
      have hS'card : S'.card = 2 * (k + 1) := hocc'
      have hev' : Even (occCount (flipBit s a)) := ⟨k + 1, by omega⟩
      let e' := S'.orderEmbOfFin hS'card
      have haS' : a ∈ S' := by rw [hS'eq]; exact Finset.mem_insert_self a S
      have harange : a ∈ Set.range e' := (Finset.range_orderEmbOfFin S' hS'card).symm ▸ haS'
      obtain ⟨p, hp⟩ := harange
      have hp_jw : jwCount s a = p.val := by
        have h1 := jwCount_eq_index (flipBit s a) hS'card p
        rw [hp, jwCount_flipBit_of_ge s (le_refl a)] at h1
        exact h1
      have hS'er : S'.erase a = S := by
        rw [hS'eq, Finset.erase_insert]
        simp [S, occSet, hsa]
      have he'_succ : (fun j : Fin (2 * k + 1) => e' (p.succAbove j)) = (fun j => e j) := by
        have hcard_er : (S'.erase (e' p)).card = 2 * k + 1 := by rw [hp, hS'er]; exact hScard
        have h1 := orderEmbOfFin_erase S' hS'card p hcard_er
        have hfun : (fun j : Fin (2 * k + 1) => e' (p.succAbove j)) =
            ⇑((S'.erase (e' p)).orderEmbOfFin hcard_er) := h1.symm
        rw [hfun]
        apply strictMono_eq_of_range_eq _ _ (Finset.orderEmbOfFin _ _).strictMono e.strictMono
        rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, hp, hS'er]
      have hM_skew : ((qReal N).submatrix e' e')ᵀ = -((qReal N).submatrix e' e') :=
        submatrix_skew (qReal N) (qReal_skew N) e'
      have hexp := pf_expand_row ((qReal N).submatrix e' e') hM_skew p
      have hphi' : phiReal N (flipBit s a) = pf ((qReal N).submatrix e' e') := by
        simp only [phiReal, dif_pos hev']
        have hcard_eq : (occSet (flipBit s a)).card = 2 * (occCount (flipBit s a) / 2) := by
          unfold occCount at hocc' ⊢; omega
        exact pfSub_congr rfl (show occCount (flipBit s a) / 2 = k + 1 by omega) hcard_eq hS'card
      simp only [cOp, hsa, Bool.false_eq_true, ite_false, phiVec, hphi', jwSign, hp_jw]
      rw [hexp]
      have hreal : ((-1 : ℝ) ^ p.val) *
          (∑ j : Fin (2 * k + 1), ((-1 : ℝ) ^ (p.val + j.val)) * qReal N (e' p) (e' (p.succAbove j)) *
            pf (((qReal N).submatrix e' e').submatrix
                (fun i : Fin (2 * k) => p.succAbove (j.succAbove i))
                (fun i : Fin (2 * k) => p.succAbove (j.succAbove i)))) =
          ∑ j : Fin (2 * k + 1), ((-1 : ℝ) ^ j.val) * qReal N a (e j) *
            pf ((qReal N).submatrix (fun i : Fin (2 * k) => e (j.succAbove i))
                                    (fun i : Fin (2 * k) => e (j.succAbove i))) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hej : e' (p.succAbove j) = e j := congrFun he'_succ j
        have hsub : ((qReal N).submatrix e' e').submatrix
            (fun i : Fin (2 * k) => p.succAbove (j.succAbove i))
            (fun i : Fin (2 * k) => p.succAbove (j.succAbove i)) =
            (qReal N).submatrix (fun i : Fin (2 * k) => e (j.succAbove i))
                                (fun i : Fin (2 * k) => e (j.succAbove i)) := by
          ext u v
          simp only [Matrix.submatrix_apply]
          rw [congrFun he'_succ (j.succAbove u), congrFun he'_succ (j.succAbove v)]
        rw [hp, hej, hsub, pow_add]
        have hsq : ((-1 : ℝ) ^ p.val) * ((-1 : ℝ) ^ p.val) = 1 := by rw [← mul_pow]; norm_num
        linear_combination ((-1 : ℝ) ^ j.val * qReal N a (e j) *
          pf ((qReal N).submatrix (fun i : Fin (2 * k) => e (j.succAbove i))
                                  (fun i : Fin (2 * k) => e (j.succAbove i)))) * hsq
      have hc := congrArg (fun x : ℝ => (x : ℂ)) hreal
      simpa using hc
    · -- s a = true: LHS = 0, RHS = pf of skew matrix with duplicate row = 0
      simp only [cOp, hsa, ite_true]
      let r : Fin (2 * (k + 1)) → Fin N := Fin.cases a (fun j => e j)
      let M : Matrix (Fin (2 * (k + 1))) (Fin (2 * (k + 1))) ℝ := (qReal N).submatrix r r
      have hM_skew : Mᵀ = -M := submatrix_skew (qReal N) (qReal_skew N) r
      have haS : a ∈ S := by simp [S, occSet, hsa]
      obtain ⟨j0, hj0⟩ : a ∈ Set.range e := (Finset.range_orderEmbOfFin S hScard).symm ▸ haS
      have hdup : ∀ y, M 0 y = M j0.succ y := by
        intro y
        simp only [M, Matrix.submatrix_apply, r, Fin.cases_zero, Fin.cases_succ, hj0]
      have hpf0 : pf M = 0 := pf_eq_zero_of_eq_rows M hM_skew (Fin.succ_ne_zero j0).symm hdup
      have hpf_unfold : pf M = ∑ j : Fin (2 * k + 1), ((-1 : ℝ) ^ j.val) * qReal N a (e j) *
          pf ((qReal N).submatrix (fun i : Fin (2 * k) => e (j.succAbove i))
                                  (fun i : Fin (2 * k) => e (j.succAbove i))) := by
        conv_lhs => unfold pf
        apply Finset.sum_congr rfl
        intro j _
        simp only [M, Matrix.submatrix_apply, Matrix.submatrix_submatrix, Function.comp_def, r,
          Fin.cases_zero, Fin.cases_succ]
      rw [← hpf_unfold, hpf0, Complex.ofReal_zero]

private def prevFin {N : ℕ} (hN : 0 < N) (j : Fin N) : Fin N :=
  if h : 0 < j.val then ⟨j.val - 1, by omega⟩ else ⟨N - 1, by omega⟩

private def nextFin {N : ℕ} (hN : 0 < N) (j : Fin N) : Fin N :=
  if h : j.val + 1 < N then ⟨j.val + 1, h⟩ else ⟨0, hN⟩

private theorem prevFin_nextFin {N : ℕ} (hN : 0 < N) (j : Fin N) :
    prevFin hN (nextFin hN j) = j := by
  unfold nextFin prevFin
  by_cases h1 : j.val + 1 < N
  · simp only [dif_pos h1]
    have h2 : 0 < (⟨j.val + 1, h1⟩ : Fin N).val := by dsimp only; omega
    simp only [dif_pos h2]; exact Fin.ext (by dsimp only; omega)
  · simp only [dif_neg h1]
    have h2 : ¬ (0 < (⟨0, hN⟩ : Fin N).val) := by dsimp only; omega
    simp only [dif_neg h2]; exact Fin.ext (by have := j.isLt; dsimp only; omega)

private theorem nextFin_prevFin {N : ℕ} (hN : 0 < N) (j : Fin N) :
    nextFin hN (prevFin hN j) = j := by
  unfold prevFin nextFin
  by_cases h1 : 0 < j.val
  · simp only [dif_pos h1]
    have h2 : (⟨j.val - 1, by omega⟩ : Fin N).val + 1 < N := by have := j.isLt; dsimp only; omega
    simp only [dif_pos h2]; exact Fin.ext (by dsimp only; omega)
  · simp only [dif_neg h1]
    have h2 : ¬ ((⟨N - 1, by omega⟩ : Fin N).val + 1 < N) := by dsimp only; omega
    simp only [dif_neg h2]; exact Fin.ext (by dsimp only; omega)

private theorem prevFin_ne_self {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    prevFin (by omega) j ≠ j := by
  unfold prevFin
  intro h
  have hv := congrArg Fin.val h
  split_ifs at hv <;> (dsimp only at hv; omega)

private theorem nextFin_ne_self {N : ℕ} (hN : 2 ≤ N) (j : Fin N) :
    nextFin (by omega) j ≠ j := by
  unfold nextFin
  intro h
  have hv := congrArg Fin.val h
  split_ifs at hv <;> (dsimp only at hv; omega)

private def bcSign {N : ℕ} (j : Fin N) : ℂ := if j.val = 0 then -1 else 1

private theorem side_pos (m : ℕ) : 0 < side m := by unfold side; omega
private theorem side_ge_two (m : ℕ) : 2 ≤ side m := by unfold side; omega

private theorem E_wave_period (m : ℕ) (k : Fin (side m)) :
    E ((phase (side m) k + Real.pi) * (side m : ℝ)) = -1 := by
  have hNr : (side m : ℝ) ≠ 0 := by unfold side; positivity
  have harg : (phase (side m) k + Real.pi) * (side m : ℝ) =
      Real.pi * ((2 * k.val + 1 : ℤ) : ℝ) := by
    unfold phase
    push_cast
    field_simp [hNr]
    ring
  rw [harg, E_int_half]
  rw [show (2 * (k.val : ℤ) + 1) = (2 * k.val + 1 : ℕ) by push_cast; rfl, zpow_natCast, pow_succ,
    pow_mul]
  norm_num

private theorem wave_shift_pos (m : ℕ) (a b : Fin (side m)) :
    ∑ k : Fin (side m), E (phase (side m) k + Real.pi) * wave (side m) a k * star (wave (side m) b k) =
      if a = prevFin (side_pos m) b then (side m : ℂ) * bcSign b else 0 := by
  let N := side m
  have hN : 0 < N := side_pos m
  have hterm : ∀ k : Fin N,
      E (phase N k + Real.pi) * wave N a k * star (wave N b k) =
        E ((phase N k + Real.pi) * ((a.val : ℝ) + 1 - b.val)) := by
    intro k
    change E (phase N k + Real.pi) * E ((phase N k + Real.pi) * a.val) *
      star (E ((phase N k + Real.pi) * b.val)) = _
    rw [E_star, ← E_add, ← E_add]
    congr 1; ring
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  by_cases hb0 : b.val = 0
  · have hprev : prevFin hN b = ⟨N - 1, by omega⟩ := by simp [prevFin, hb0]
    by_cases ha : a = prevFin hN b
    · rw [if_pos ha, ha, hprev]
      simp only [hb0, bcSign, ite_true, Nat.cast_zero, sub_zero]
      have ha1 : (((N - 1 : ℕ) : ℝ) + 1) = (N : ℝ) := by
        rw [Nat.cast_sub (by omega)]; simp
      dsimp only [N] at ha1 ⊢
      rw [Finset.sum_congr rfl (fun k _ => by rw [ha1, E_wave_period m k])]
      simp
    · rw [if_neg ha]
      have ha_lt : a.val + 1 < N := by
        have hne : a.val ≠ N - 1 := fun hv => ha (by rw [hprev]; exact Fin.ext hv)
        have := a.isLt; omega
      simp only [hb0, Nat.cast_zero, sub_zero]
      let d : ℤ := (a.val : ℤ) + 1
      have hrewrite : ∀ k : Fin N,
          E ((phase N k + Real.pi) * ((a.val : ℝ) + 1)) =
            E (phase N k * (d : ℝ)) * E (Real.pi * (d : ℝ)) := by
        intro k; rw [← E_add]; congr 1; dsimp [d]; push_cast; ring
      simp_rw [hrewrite, ← Finset.sum_mul]
      have hortho := E_sin_ortho hN (t := (d : ℝ))
        (by dsimp [d]; push_cast; linarith)
        (by dsimp [d]; push_cast; exact_mod_cast ha_lt)
        (by dsimp [d]; positivity)
        (by rw [mul_comm]; exact Real.sin_int_mul_pi d)
      rw [hortho, zero_mul]
  · have hbpos : 0 < b.val := by omega
    have hprev : prevFin hN b = ⟨b.val - 1, by omega⟩ := by simp [prevFin, hbpos]
    by_cases ha : a = prevFin hN b
    · rw [if_pos ha, ha, hprev]
      simp only [bcSign, hb0, ite_false, mul_one]
      have hz : ((b.val - 1 : ℕ) : ℝ) + 1 - (b.val : ℝ) = 0 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      simp_rw [hz, mul_zero, E_zero]
      dsimp only [N]; simp
    · rw [if_neg ha]
      have hne : a.val + 1 ≠ b.val := fun hv => ha (by rw [hprev]; exact Fin.ext (by simp; omega))
      let d : ℤ := (a.val : ℤ) + 1 - b.val
      have hd_ne : (d : ℝ) ≠ 0 := by
        intro hz
        have : d = 0 := by exact_mod_cast hz
        dsimp [d] at this; omega
      have hrewrite : ∀ k : Fin N,
          E ((phase N k + Real.pi) * ((a.val : ℝ) + 1 - b.val)) =
            E (phase N k * (d : ℝ)) * E (Real.pi * (d : ℝ)) := by
        intro k; rw [← E_add]; congr 1; dsimp [d]; push_cast; ring
      simp_rw [hrewrite, ← Finset.sum_mul]
      have hortho := E_sin_ortho hN (t := (d : ℝ))
        (by dsimp [d]; push_cast; linarith [show (0 : ℝ) ≤ a.val by positivity,
            show (b.val : ℝ) < N by exact_mod_cast b.isLt])
        (by dsimp [d]; push_cast; have : (a.val : ℝ) + 1 ≤ N := by exact_mod_cast a.isLt
            have : (1 : ℝ) ≤ b.val := by exact_mod_cast hbpos
            linarith)
        hd_ne
        (by rw [mul_comm]; exact Real.sin_int_mul_pi d)
      rw [hortho, zero_mul]

private theorem wave_shift_neg (m : ℕ) (a b : Fin (side m)) :
    ∑ k : Fin (side m), E (-(phase (side m) k + Real.pi)) * wave (side m) a k * star (wave (side m) b k) =
      if b = prevFin (side_pos m) a then (side m : ℂ) * bcSign a else 0 := by
  have h := congrArg star (wave_shift_pos m b a)
  have hstar_lhs : star (∑ k : Fin (side m), E (phase (side m) k + Real.pi) * wave (side m) b k *
      star (wave (side m) a k)) =
      ∑ k : Fin (side m), E (-(phase (side m) k + Real.pi)) * wave (side m) a k *
        star (wave (side m) b k) := by
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [star_mul, star_mul, star_star, E_star]
    ring
  rw [hstar_lhs] at h
  rw [h]
  split_ifs
  · rw [star_mul, star_nat, mul_comm]
    congr 1
    unfold bcSign; split_ifs <;> simp
  · simp

private theorem wave_ortho_sum (m : ℕ) (a b : Fin (side m)) :
    ∑ k : Fin (side m), wave (side m) a k * star (wave (side m) b k) =
      if a = b then (side m : ℂ) else 0 := by
  have h := congrFun (congrFun (wave_right (side_pos m)) a) b
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply] using h

private theorem wave_rev_eq_star (N : ℕ) (a k : Fin N) :
    wave N a k.rev = star (wave N a k) := by
  unfold wave
  have := E_reverse k (a.val : ℤ)
  simpa using this

private theorem sum_cos_phase_zero (m : ℕ) :
    ∑ k : Fin (side m), (Real.cos (phase (side m) k) : ℂ) = 0 := by
  have h1 : ∑ k : Fin (side m), E (phase (side m) k * 1) = 0 := by
    apply E_sin_ortho (side_pos m) (t := 1)
    · have : (2 : ℝ) ≤ side m := by exact_mod_cast side_ge_two m
      linarith
    · have : (2 : ℝ) ≤ side m := by exact_mod_cast side_ge_two m
      linarith
    · norm_num
    · simp [Real.sin_pi]
  have h2 : ∑ k : Fin (side m), E (-(phase (side m) k * 1)) = 0 := by
    have := congrArg star h1
    simpa [star_sum, E_star] using this
  have hadd : ∑ k : Fin (side m), (E (phase (side m) k * 1) + E (-(phase (side m) k * 1))) = 0 := by
    rw [Finset.sum_add_distrib, h1, h2, add_zero]
  have hcos : ∀ k : Fin (side m),
      E (phase (side m) k * 1) + E (-(phase (side m) k * 1)) = 2 * (Real.cos (phase (side m) k) : ℂ) := by
    intro k
    have hE : ∀ x : ℝ, E x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := fun x =>
      Complex.exp_ofReal_mul_I x
    rw [mul_one, hE, hE, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  simp_rw [hcos, ← Finset.mul_sum] at hadd
  exact (mul_eq_zero.mp hadd).resolve_left (by norm_num)

private def ctildeOp (N : ℕ) (k : Fin N) (f : Fock N) : Fock N :=
  ∑ a : Fin N, star (wave N a k) • cOp a f

private def ctildedagOp (N : ℕ) (k : Fin N) (f : Fock N) : Fock N :=
  ∑ a : Fin N, wave N a k • cdagOp a f

private def gammaOp (N : ℕ) (k : Fin N) (f : Fock N) : Fock N :=
  ((Real.cos (phase N k / 4) : ℝ) : ℂ) • ctildeOp N k f +
    (I * ((Real.sin (phase N k / 4) : ℝ) : ℂ)) • ctildedagOp N k.rev f

private def gammadagOp (N : ℕ) (k : Fin N) (f : Fock N) : Fock N :=
  ((Real.cos (phase N k / 4) : ℝ) : ℂ) • ctildedagOp N k f -
    (I * ((Real.sin (phase N k / 4) : ℝ) : ℂ)) • ctildeOp N k.rev f

private theorem fockInner_ctilde_adj (N : ℕ) (k : Fin N) (f g : Fock N) :
    fockInner (ctildeOp N k f) g = fockInner f (ctildedagOp N k g) := by
  unfold ctildeOp ctildedagOp
  rw [fockInner_sum_left, fockInner_sum_right]
  apply Finset.sum_congr rfl
  intro a _
  rw [fockInner_smul_left, star_star, fockInner_smul_right, fockInner_cOp_adj]

private theorem fockInner_ctildedag_adj (N : ℕ) (k : Fin N) (f g : Fock N) :
    fockInner (ctildedagOp N k f) g = fockInner f (ctildeOp N k g) := by
  unfold ctildeOp ctildedagOp
  rw [fockInner_sum_left, fockInner_sum_right]
  apply Finset.sum_congr rfl
  intro a _
  rw [fockInner_smul_left, fockInner_smul_right, fockInner_cdagOp_adj]

private theorem fockInner_gamma_adj (N : ℕ) (k : Fin N) (f g : Fock N) :
    fockInner (gammaOp N k f) g = fockInner f (gammadagOp N k g) := by
  unfold gammaOp gammadagOp
  rw [fockInner_add_left, fockInner_sub_right, fockInner_smul_left, fockInner_smul_left,
    fockInner_smul_right, fockInner_smul_right, fockInner_ctilde_adj, fockInner_ctildedag_adj]
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem gammaOp_phiVec (m : ℕ) (k : Fin (side m)) :
    gammaOp (side m) k (phiVec (side m)) = 0 := by
  let N := side m
  have hN : 0 < N := side_pos m
  have hctilde : ctildeOp N k (phiVec N) = cayley N k • ctildedagOp N k.rev (phiVec N) := by
    funext s
    simp only [ctildeOp, ctildedagOp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      bcs_eq N, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    have hpull : ∑ a : Fin N, star (wave N a k) * ((qReal N a b : ℂ) * cdagOp b (phiVec N) s) =
        (∑ a : Fin N, star (wave N a k) * (qReal N a b : ℂ)) * cdagOp b (phiVec N) s := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
    rw [hpull, ← mul_assoc]
    congr 1
    have hq_entry : ∀ a : Fin N, ((qReal N a b : ℝ) : ℂ) = symb N (cayley N) a b := by
      intro a
      have := congrFun (congrFun (qReal_map N) a) b
      simpa using this
    have hsum : ∑ a : Fin N, star (wave N a k) * ((qReal N a b : ℝ) : ℂ) =
        ((wave N)ᴴ * symb N (cayley N)) k b := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hq_entry]
    rw [hsum]
    have hmul : (wave N)ᴴ * symb N (cayley N) = diagonal (cayley N) * (wave N)ᴴ := by
      have hbw : (wave N)ᴴ * wave N = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        have h1 := back_wave hN
        unfold backWave at h1
        rw [Matrix.smul_mul] at h1
        have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        have := congrArg (fun M => (N : ℂ) • M) h1
        rwa [smul_smul, mul_inv_cancel₀ hNc, one_smul] at this
      unfold symb
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hbw,
        Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, smul_smul]
      have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [inv_mul_cancel₀ hNc, one_smul]
    rw [hmul, diagonal_mul, Matrix.conjTranspose_apply, ← wave_rev_eq_star]
  unfold gammaOp
  rw [hctilde, smul_smul, ← add_smul]
  have hzero : ((Real.cos (phase N k / 4) : ℝ) : ℂ) * cayley N k +
      I * ((Real.sin (phase N k / 4) : ℝ) : ℂ) = 0 := by
    have hphase := phase_bounds k
    have hcos : Real.cos (phase N k / 4) ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hphase.1, Real.pi_pos], by linarith [hphase.2, Real.pi_pos]⟩).ne'
    have hcosc : (Real.cos (phase N k / 4) : ℂ) ≠ 0 := by exact_mod_cast hcos
    unfold cayley
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    field_simp [hcosc]
    ring
  rw [hzero, zero_smul]

private theorem ctilde_ctildedag_anticomm (m : ℕ) (k : Fin (side m)) (f : Fock (side m)) :
    ctildeOp (side m) k (ctildedagOp (side m) k f) +
      ctildedagOp (side m) k (ctildeOp (side m) k f) = (side m : ℂ) • f := by
  let N := side m
  change (∑ a : Fin N, star (wave N a k) • cOp a (∑ b : Fin N, wave N b k • cdagOp b f)) +
      (∑ a : Fin N, wave N a k • cdagOp a (∑ b : Fin N, star (wave N b k) • cOp b f)) = (N : ℂ) • f
  have hL : ∑ a : Fin N, star (wave N a k) • cOp a (∑ b : Fin N, wave N b k • cdagOp b f) =
      ∑ a : Fin N, ∑ b : Fin N, (star (wave N a k) * wave N b k) • cOp a (cdagOp b f) := by
    apply Finset.sum_congr rfl; intro a _
    rw [cOp_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [cOp_smul, smul_smul]
  have hR : ∑ a : Fin N, wave N a k • cdagOp a (∑ b : Fin N, star (wave N b k) • cOp b f) =
      ∑ a : Fin N, ∑ b : Fin N, (wave N a k * star (wave N b k)) • cdagOp a (cOp b f) := by
    apply Finset.sum_congr rfl; intro a _
    rw [cdagOp_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [cdagOp_smul, smul_smul]
  rw [hL, hR]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun a b => (wave N a k * star (wave N b k)) • cdagOp a (cOp b f))]
  rw [← Finset.sum_add_distrib]
  have hinner : ∀ a : Fin N,
      (∑ b : Fin N, (star (wave N a k) * wave N b k) • cOp a (cdagOp b f)) +
        (∑ b : Fin N, (wave N b k * star (wave N a k)) • cdagOp b (cOp a f)) = f := by
    intro a
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ b : Fin N,
        (star (wave N a k) * wave N b k) • cOp a (cdagOp b f) +
          (wave N b k * star (wave N a k)) • cdagOp b (cOp a f) =
          if a = b then f else 0 := by
      intro b
      rw [mul_comm (wave N b k) (star (wave N a k)), ← smul_add, cOp_cdagOp_anticomm]
      by_cases hab : a = b
      · subst hab
        simp only [ite_true]
        have h1 : star (wave N a k) * wave N a k = 1 := by
          change star (E ((phase N k + Real.pi) * a.val)) * E ((phase N k + Real.pi) * a.val) = 1
          rw [E_star, ← E_add, neg_add_cancel, E_zero]
        rw [h1, one_smul]
      · simp [hab]
    simp_rw [hterm]
    simp
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  funext s
  simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]

private def Hfermion (m : ℕ) (f : Fock (side m)) : Fock (side m) :=
  (∑ j : Fin (side m), (f - (2 : ℂ) • cdagOp j (cOp j f))) +
    ∑ j : Fin (side m),
      bcSign j • (cdagOp (prevFin (side_pos m) j) (cdagOp j f + cOp j f) -
                  cOp (prevFin (side_pos m) j) (cdagOp j f + cOp j f))

private def E0 (m : ℕ) : ℝ :=
  ∑ k : Fin (side m), 2 * Real.cos (phase (side m) k / 2)

private theorem E0_pos (m : ℕ) : 0 < E0 m := by
  unfold E0
  apply Finset.sum_pos
  · intro k _
    have hph := phase_bounds k
    have hcos : 0 < Real.cos (phase (side m) k / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hph.1], by linarith [hph.2]⟩
    linarith
  · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, side_pos m⟩⟩

private theorem Hfermion_eq_E0_sub (m : ℕ) (f : Fock (side m)) :
    Hfermion m f = (E0 m : ℂ) • f -
      ((side m : ℂ)⁻¹) • ∑ k : Fin (side m),
        ((4 * Real.cos (phase (side m) k / 2) : ℝ) : ℂ) •
          gammadagOp (side m) k (gammaOp (side m) k f) := by
  let N := side m
  have hN : 0 < N := side_pos m
  have hN2 : 2 ≤ N := side_ge_two m
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let ω (k : Fin N) : ℝ := 4 * Real.cos (phase N k / 2)
  have hω_rev (k : Fin N) : ω k.rev = ω k := by
    simp [ω, phase_reverse, neg_div, Real.cos_neg]
  have hgamma_expand : ∀ k : Fin N,
      gammadagOp N k (gammaOp N k f) =
        ((Real.cos (phase N k / 4) ^ 2 : ℝ) : ℂ) • ctildedagOp N k (ctildeOp N k f) +
        (I * ((Real.cos (phase N k / 4) * Real.sin (phase N k / 4) : ℝ) : ℂ)) •
          ctildedagOp N k (ctildedagOp N k.rev f) -
        (I * ((Real.sin (phase N k / 4) * Real.cos (phase N k / 4) : ℝ) : ℂ)) •
          ctildeOp N k.rev (ctildeOp N k f) +
        ((Real.sin (phase N k / 4) ^ 2 : ℝ) : ℂ) • ctildeOp N k.rev (ctildedagOp N k.rev f) := by
    intro k
    have hct_lin : ∀ (q : Fin N) (c₁ c₂ : ℂ) (g₁ g₂ : Fock N),
        ctildeOp N q (c₁ • g₁ + c₂ • g₂) = c₁ • ctildeOp N q g₁ + c₂ • ctildeOp N q g₂ := by
      intro q c₁ c₂ g₁ g₂
      unfold ctildeOp
      simp_rw [cOp_add, cOp_smul, smul_add, smul_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      congr 1 <;> (apply Finset.sum_congr rfl; intro a _; rw [mul_comm])
    have hcd_lin : ∀ (q : Fin N) (c₁ c₂ : ℂ) (g₁ g₂ : Fock N),
        ctildedagOp N q (c₁ • g₁ + c₂ • g₂) = c₁ • ctildedagOp N q g₁ + c₂ • ctildedagOp N q g₂ := by
      intro q c₁ c₂ g₁ g₂
      unfold ctildedagOp
      simp_rw [cdagOp_add, cdagOp_smul, smul_add, smul_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      congr 1 <;> (apply Finset.sum_congr rfl; intro a _; rw [mul_comm])
    unfold gammadagOp gammaOp
    rw [hcd_lin, hct_lin]
    funext s
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_pow, Complex.ofReal_mul]
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    linear_combination -(Real.sin (phase N k / 4) : ℂ) ^ 2 * ctildeOp N k.rev (ctildedagOp N k.rev f) s * hI2
  have hsum_main : ∑ k : Fin N, (ω k : ℂ) • gammadagOp N k (gammaOp N k f) =
      (((N : ℝ) * (E0 m - N) : ℝ) : ℂ) • f +
      (∑ k : Fin N, ((2 + 2 * Real.cos (phase N k) : ℝ) : ℂ) • ctildedagOp N k (ctildeOp N k f)) +
      (∑ k : Fin N, (I * (Real.sin (phase N k) : ℂ)) •
        (ctildedagOp N k (ctildedagOp N k.rev f) - ctildeOp N k.rev (ctildeOp N k f))) := by
    have hLHS : ∑ k : Fin N, (ω k : ℂ) • gammadagOp N k (gammaOp N k f) =
        ((∑ k : Fin N, ((ω k : ℂ) * ((Real.cos (phase N k / 4) ^ 2 : ℝ) : ℂ)) •
            ctildedagOp N k (ctildeOp N k f)) +
          (∑ k : Fin N, ((ω k : ℂ) * (I * ((Real.cos (phase N k / 4) * Real.sin (phase N k / 4) : ℝ) : ℂ))) •
            ctildedagOp N k (ctildedagOp N k.rev f)) -
          (∑ k : Fin N, ((ω k : ℂ) * (I * ((Real.sin (phase N k / 4) * Real.cos (phase N k / 4) : ℝ) : ℂ))) •
            ctildeOp N k.rev (ctildeOp N k f))) +
        (∑ k : Fin N, ((ω k : ℂ) * ((Real.sin (phase N k / 4) ^ 2 : ℝ) : ℂ)) •
          ctildeOp N k.rev (ctildedagOp N k.rev f)) := by
      simp_rw [hgamma_expand, smul_add, smul_sub, smul_add, smul_smul,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hLHS]
    have hterm4 : ∑ k : Fin N, ((ω k : ℂ) * ((Real.sin (phase N k / 4) ^ 2 : ℝ) : ℂ)) •
          ctildeOp N k.rev (ctildedagOp N k.rev f) =
        (((N : ℝ) * (E0 m - N) : ℝ) : ℂ) • f -
          ∑ k : Fin N, ((ω k : ℂ) * ((Real.sin (phase N k / 4) ^ 2 : ℝ) : ℂ)) •
            ctildedagOp N k (ctildeOp N k f) := by
      have hcar : ∀ k : Fin N,
          ctildeOp N k.rev (ctildedagOp N k.rev f) =
            (N : ℂ) • f - ctildedagOp N k.rev (ctildeOp N k.rev f) := by
        intro k
        have h := ctilde_ctildedag_anticomm m k.rev f
        exact eq_sub_of_add_eq h
      simp_rw [hcar, smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
      congr 1
      · congr 1
        have hscalar : ∀ k : Fin N,
            (ω k : ℂ) * ((Real.sin (phase N k / 4) ^ 2 : ℝ) : ℂ) * (N : ℂ) =
              (N : ℂ) * ((2 * (Real.cos (phase N k / 2) : ℂ)) - 1 - (Real.cos (phase N k) : ℂ)) := by
          intro k
          have h1 : 4 * Real.cos (phase N k / 2) * Real.sin (phase N k / 4) ^ 2 =
              2 * Real.cos (phase N k / 2) - 1 - Real.cos (phase N k) := by
            have hhalf : Real.cos (phase N k / 2) = 1 - 2 * Real.sin (phase N k / 4) ^ 2 := by
              have := Real.cos_two_mul' (phase N k / 4)
              have h2 : 2 * (phase N k / 4) = phase N k / 2 := by ring
              rw [h2] at this
              linarith [Real.cos_sq_add_sin_sq (phase N k / 4)]
            have hfull : Real.cos (phase N k) = 2 * Real.cos (phase N k / 2) ^ 2 - 1 := by
              have := Real.cos_two_mul (phase N k / 2)
              have h2 : 2 * (phase N k / 2) = phase N k := by ring
              rwa [h2] at this
            nlinarith
          have hc := congrArg (fun x : ℝ => (x : ℂ)) h1
          dsimp only [ω]
          simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
            Complex.ofReal_ofNat, Complex.ofReal_one] at hc ⊢
          linear_combination (N : ℂ) * hc
        rw [Finset.sum_congr rfl (fun k _ => hscalar k), ← Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_sub_distrib]
        have hcos0 : ∑ k : Fin N, (Real.cos (phase N k) : ℂ) = 0 := sum_cos_phase_zero m
        rw [hcos0, sub_zero]
        have hE0 : (E0 m : ℂ) = ∑ k : Fin N, 2 * (Real.cos (phase N k / 2) : ℂ) := by
          unfold E0
          rw [Complex.ofReal_sum]
          apply Finset.sum_congr rfl; intro k _
          simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; rfl
        rw [← hE0]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast]
      · rw [← Equiv.sum_comp Fin.revPerm]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Fin.revPerm_apply, Fin.rev_rev, hω_rev, phase_reverse, neg_div, Real.sin_neg,
          neg_sq]
    rw [hterm4]
    have hdiag_comb : (∑ k : Fin N, ((ω k : ℂ) * ((Real.cos (phase N k / 4) ^ 2 : ℝ) : ℂ)) •
          ctildedagOp N k (ctildeOp N k f)) -
        (∑ k : Fin N, ((ω k : ℂ) * ((Real.sin (phase N k / 4) ^ 2 : ℝ) : ℂ)) •
          ctildedagOp N k (ctildeOp N k f)) =
        ∑ k : Fin N, ((2 + 2 * Real.cos (phase N k) : ℝ) : ℂ) • ctildedagOp N k (ctildeOp N k f) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [← sub_smul]
      congr 1
      have h1 : 4 * Real.cos (phase N k / 2) * (Real.cos (phase N k / 4) ^ 2 - Real.sin (phase N k / 4) ^ 2) =
          2 + 2 * Real.cos (phase N k) := by
        have hhalf : Real.cos (phase N k / 4) ^ 2 - Real.sin (phase N k / 4) ^ 2 = Real.cos (phase N k / 2) := by
          have := Real.cos_two_mul' (phase N k / 4)
          have h2 : 2 * (phase N k / 4) = phase N k / 2 := by ring
          rw [h2] at this; exact this.symm
        have hfull : Real.cos (phase N k) = 2 * Real.cos (phase N k / 2) ^ 2 - 1 := by
          have := Real.cos_two_mul (phase N k / 2)
          have h2 : 2 * (phase N k / 2) = phase N k := by ring
          rwa [h2] at this
        nlinarith
      have hc := congrArg (fun x : ℝ => (x : ℂ)) h1
      dsimp only [ω]
      simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_pow,
        Complex.ofReal_ofNat] at hc ⊢
      linear_combination hc
    have hoff_comb :
        (∑ k : Fin N, ((ω k : ℂ) * (I * ((Real.cos (phase N k / 4) * Real.sin (phase N k / 4) : ℝ) : ℂ))) •
          ctildedagOp N k (ctildedagOp N k.rev f)) -
        (∑ k : Fin N, ((ω k : ℂ) * (I * ((Real.sin (phase N k / 4) * Real.cos (phase N k / 4) : ℝ) : ℂ))) •
          ctildeOp N k.rev (ctildeOp N k f)) =
        ∑ k : Fin N, (I * (Real.sin (phase N k) : ℂ)) •
          (ctildedagOp N k (ctildedagOp N k.rev f) - ctildeOp N k.rev (ctildeOp N k f)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      have h1 : 4 * Real.cos (phase N k / 2) * (Real.cos (phase N k / 4) * Real.sin (phase N k / 4)) =
          Real.sin (phase N k) := by
        have hhalf : 2 * Real.sin (phase N k / 4) * Real.cos (phase N k / 4) = Real.sin (phase N k / 2) := by
          have := Real.sin_two_mul (phase N k / 4)
          have h2 : 2 * (phase N k / 4) = phase N k / 2 := by ring
          rw [h2] at this; exact this.symm
        have hfull : 2 * Real.sin (phase N k / 2) * Real.cos (phase N k / 2) = Real.sin (phase N k) := by
          have := Real.sin_two_mul (phase N k / 2)
          have h2 : 2 * (phase N k / 2) = phase N k := by ring
          rw [h2] at this; exact this.symm
        linear_combination 2 * Real.cos (phase N k / 2) * hhalf + hfull
      have hc := congrArg (fun x : ℝ => (x : ℂ)) h1
      dsimp only [ω]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hc ⊢
      have hc1 : (4 * (Real.cos (phase N k / 2) : ℂ)) *
          (I * ((Real.cos (phase N k / 4) : ℂ) * (Real.sin (phase N k / 4) : ℂ))) =
          I * (Real.sin (phase N k) : ℂ) := by linear_combination I * hc
      have hc2 : (4 * (Real.cos (phase N k / 2) : ℂ)) *
          (I * ((Real.sin (phase N k / 4) : ℂ) * (Real.cos (phase N k / 4) : ℂ))) =
          I * (Real.sin (phase N k) : ℂ) := by linear_combination I * hc
      rw [hc1, hc2, smul_sub]
    rw [← hdiag_comb, ← hoff_comb]
    abel
  -- Now evaluate the two real-space sums via Fourier orthogonality (pointwise in s)
  have hsum_diag : ∑ k : Fin N, ((2 + 2 * Real.cos (phase N k) : ℝ) : ℂ) •
        ctildedagOp N k (ctildeOp N k f) =
      (N : ℂ) • (∑ j : Fin N, (2 : ℂ) • cdagOp j (cOp j f)) -
      (N : ℂ) • (∑ j : Fin N, bcSign j •
        (cdagOp (prevFin hN j) (cOp j f) - cOp (prevFin hN j) (cdagOp j f))) := by
    have htrig : ∀ k : Fin N, ((2 + 2 * Real.cos (phase N k) : ℝ) : ℂ) =
        2 - E (phase N k + Real.pi) - E (-(phase N k + Real.pi)) := by
      intro k
      have hEp : E (phase N k + Real.pi) = -E (phase N k) := by
        rw [E_add, show E Real.pi = -1 by simpa using E_int_half 1]; ring
      have hEm : E (-(phase N k + Real.pi)) = -E (-phase N k) := by
        rw [show -(phase N k + Real.pi) = -phase N k + (-Real.pi) by ring, E_add,
          show E (-Real.pi) = -1 by simpa using E_int_half (-1)]; ring
      have hE : ∀ x : ℝ, E x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := fun x =>
        Complex.exp_ofReal_mul_I x
      rw [hEp, hEm, hE, hE, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      push_cast; ring
    have hcoeff : ∀ a b : Fin N,
        ∑ k : Fin N, (2 - E (phase N k + Real.pi) - E (-(phase N k + Real.pi))) *
          wave N a k * star (wave N b k) =
        (if a = b then 2 * (N : ℂ) else 0) -
        (if a = prevFin hN b then (N : ℂ) * bcSign b else 0) -
        (if b = prevFin hN a then (N : ℂ) * bcSign a else 0) := by
      intro a b
      have hsplit : ∀ k : Fin N,
          (2 - E (phase N k + Real.pi) - E (-(phase N k + Real.pi))) * wave N a k * star (wave N b k) =
          2 * (wave N a k * star (wave N b k)) -
          E (phase N k + Real.pi) * wave N a k * star (wave N b k) -
          E (-(phase N k + Real.pi)) * wave N a k * star (wave N b k) := fun k => by ring
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [wave_ortho_sum m a b, wave_shift_pos m a b, wave_shift_neg m a b]
      split_ifs <;> ring
    funext s
    have hcdag_apply : ∀ (k : Fin N),
        ctildedagOp N k (ctildeOp N k f) s =
          ∑ a : Fin N, ∑ b : Fin N, wave N a k * star (wave N b k) * cdagOp a (cOp b f) s := by
      intro k
      unfold ctildedagOp ctildeOp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cdagOp_sum, cdagOp_smul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _; ring
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hcdag_apply, htrig, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∑ a : Fin N, ∑ k : Fin N, ∑ b : Fin N,
          (2 - E (phase N k + Real.pi) - E (-(phase N k + Real.pi))) *
            (wave N a k * star (wave N b k) * cdagOp a (cOp b f) s) =
        ∑ a : Fin N, ∑ b : Fin N,
          (∑ k : Fin N, (2 - E (phase N k + Real.pi) - E (-(phase N k + Real.pi))) *
            wave N a k * star (wave N b k)) * cdagOp a (cOp b f) s := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hswap]
    simp_rw [hcoeff, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ a : Fin N, ∑ b : Fin N, (if a = b then 2 * (N : ℂ) else 0) * cdagOp a (cOp b f) s =
        (N : ℂ) * ∑ j : Fin N, 2 * cdagOp j (cOp j f) s := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring
    have h2 : ∑ a : Fin N, ∑ b : Fin N, (if a = prevFin hN b then (N : ℂ) * bcSign b else 0) *
          cdagOp a (cOp b f) s =
        (N : ℂ) * ∑ j : Fin N, bcSign j * cdagOp (prevFin hN j) (cOp j f) s := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro b _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    have h3 : ∑ a : Fin N, ∑ b : Fin N, (if b = prevFin hN a then (N : ℂ) * bcSign a else 0) *
          cdagOp a (cOp b f) s =
        -((N : ℂ) * ∑ j : Fin N, bcSign j * cOp (prevFin hN j) (cdagOp j f) s) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro a _
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hne : prevFin hN a ≠ a := prevFin_ne_self hN2 a
      have hcar := congrFun (cOp_cdagOp_anticomm (prevFin hN a) a f) s
      simp only [if_neg hne, Pi.add_apply, Pi.zero_apply] at hcar
      linear_combination (N : ℂ) * bcSign a * hcar
    rw [h1, h2, h3]
    have hcomb : ∑ j : Fin N, bcSign j * (cdagOp (prevFin hN j) (cOp j f) s - cOp (prevFin hN j) (cdagOp j f) s) =
        (∑ j : Fin N, bcSign j * cdagOp (prevFin hN j) (cOp j f) s) -
        (∑ j : Fin N, bcSign j * cOp (prevFin hN j) (cdagOp j f) s) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
    simp_rw [← Finset.mul_sum]
    rw [hcomb]; ring
  have hsum_off : ∑ k : Fin N, (I * (Real.sin (phase N k) : ℂ)) •
        (ctildedagOp N k (ctildedagOp N k.rev f) - ctildeOp N k.rev (ctildeOp N k f)) =
      -((N : ℂ) • ∑ j : Fin N, bcSign j •
        (cdagOp (prevFin hN j) (cdagOp j f) - cOp (prevFin hN j) (cOp j f))) := by
    have htrig : ∀ k : Fin N, I * (Real.sin (phase N k) : ℂ) =
        (-(1 / 2 : ℂ)) * (E (phase N k + Real.pi) - E (-(phase N k + Real.pi))) := by
      intro k
      have hEp : E (phase N k + Real.pi) = -E (phase N k) := by
        rw [E_add, show E Real.pi = -1 by simpa using E_int_half 1]; ring
      have hEm : E (-(phase N k + Real.pi)) = -E (-phase N k) := by
        rw [show -(phase N k + Real.pi) = -phase N k + (-Real.pi) by ring, E_add,
          show E (-Real.pi) = -1 by simpa using E_int_half (-1)]; ring
      rw [hEp, hEm]
      have hsin := E_sin (phase N k)
      linear_combination (-(1 / 2 : ℂ)) * hsin
    have hcoeff_off : ∀ a b : Fin N,
        ∑ k : Fin N, (-(1 / 2 : ℂ)) * (E (phase N k + Real.pi) - E (-(phase N k + Real.pi))) *
          (wave N a k * star (wave N b k)) =
        (-(1 / 2 : ℂ)) * ((if a = prevFin hN b then (N : ℂ) * bcSign b else 0) -
          (if b = prevFin hN a then (N : ℂ) * bcSign a else 0)) := by
      intro a b
      have hsplit : ∀ k : Fin N,
          (-(1 / 2 : ℂ)) * (E (phase N k + Real.pi) - E (-(phase N k + Real.pi))) *
            (wave N a k * star (wave N b k)) =
          (-(1 / 2 : ℂ)) * (E (phase N k + Real.pi) * wave N a k * star (wave N b k) -
            E (-(phase N k + Real.pi)) * wave N a k * star (wave N b k)) := fun k => by ring
      simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [wave_shift_pos m a b, wave_shift_neg m a b]
    funext s
    have hcdcd : ∑ k : Fin N, (I * (Real.sin (phase N k) : ℂ)) *
          ctildedagOp N k (ctildedagOp N k.rev f) s =
        -((N : ℂ) * ∑ j : Fin N, bcSign j * cdagOp (prevFin hN j) (cdagOp j f) s) := by
      have hpt : ∀ k : Fin N, ctildedagOp N k (ctildedagOp N k.rev f) s =
          ∑ a : Fin N, ∑ b : Fin N, wave N a k * star (wave N b k) * cdagOp a (cdagOp b f) s := by
        intro k
        unfold ctildedagOp
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cdagOp_sum, cdagOp_smul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        rw [wave_rev_eq_star]; ring
      have hLHS : ∑ k : Fin N, (I * (Real.sin (phase N k) : ℂ)) * ctildedagOp N k (ctildedagOp N k.rev f) s =
          ∑ k : Fin N, ∑ a : Fin N, ∑ b : Fin N,
            (-(1 / 2 : ℂ)) * (E (phase N k + Real.pi) - E (-(phase N k + Real.pi))) *
              (wave N a k * star (wave N b k) * cdagOp a (cdagOp b f) s) := by
        simp_rw [hpt, htrig, Finset.mul_sum]
      rw [hLHS]
      rw [Finset.sum_comm]
      have hswap : ∑ a : Fin N, ∑ k : Fin N, ∑ b : Fin N,
            (-(1 / 2 : ℂ)) * (E (phase N k + Real.pi) - E (-(phase N k + Real.pi))) *
              (wave N a k * star (wave N b k) * cdagOp a (cdagOp b f) s) =
          ∑ a : Fin N, ∑ b : Fin N,
            (∑ k : Fin N, (-(1 / 2 : ℂ)) * (E (phase N k + Real.pi) - E (-(phase N k + Real.pi))) *
              (wave N a k * star (wave N b k))) * cdagOp a (cdagOp b f) s := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hswap]
      simp_rw [hcoeff_off, mul_sub, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ a : Fin N, ∑ b : Fin N,
            (-(1 / 2 : ℂ)) * (if a = prevFin hN b then (N : ℂ) * bcSign b else 0) * cdagOp a (cdagOp b f) s =
          (-(1 / 2 : ℂ)) * ((N : ℂ) * ∑ j : Fin N, bcSign j * cdagOp (prevFin hN j) (cdagOp j f) s) := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      have h2 : ∑ a : Fin N, ∑ b : Fin N,
            (-(1 / 2 : ℂ)) * (if b = prevFin hN a then (N : ℂ) * bcSign a else 0) * cdagOp a (cdagOp b f) s =
          (1 / 2 : ℂ) * ((N : ℂ) * ∑ j : Fin N, bcSign j * cdagOp (prevFin hN j) (cdagOp j f) s) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hcar := congrFun (cdagOp_anticomm (prevFin hN a) a f) s
        simp only [Pi.add_apply, Pi.zero_apply] at hcar
        linear_combination (-(1 / 2 : ℂ)) * (N : ℂ) * bcSign a * hcar
      rw [h1, h2]; ring
    have hcc : ∑ k : Fin N, (I * (Real.sin (phase N k) : ℂ)) *
          ctildeOp N k.rev (ctildeOp N k f) s =
        -((N : ℂ) * ∑ j : Fin N, bcSign j * cOp (prevFin hN j) (cOp j f) s) := by
      have hpt : ∀ k : Fin N, ctildeOp N k.rev (ctildeOp N k f) s =
          ∑ a : Fin N, ∑ b : Fin N, wave N a k * star (wave N b k) * cOp a (cOp b f) s := by
        intro k
        unfold ctildeOp
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cOp_sum, cOp_smul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        rw [wave_rev_eq_star, star_star]; ring
      have hLHS : ∑ k : Fin N, (I * (Real.sin (phase N k) : ℂ)) * ctildeOp N k.rev (ctildeOp N k f) s =
          ∑ k : Fin N, ∑ a : Fin N, ∑ b : Fin N,
            (-(1 / 2 : ℂ)) * (E (phase N k + Real.pi) - E (-(phase N k + Real.pi))) *
              (wave N a k * star (wave N b k) * cOp a (cOp b f) s) := by
        simp_rw [hpt, htrig, Finset.mul_sum]
      rw [hLHS]
      rw [Finset.sum_comm]
      have hswap : ∑ a : Fin N, ∑ k : Fin N, ∑ b : Fin N,
            (-(1 / 2 : ℂ)) * (E (phase N k + Real.pi) - E (-(phase N k + Real.pi))) *
              (wave N a k * star (wave N b k) * cOp a (cOp b f) s) =
          ∑ a : Fin N, ∑ b : Fin N,
            (∑ k : Fin N, (-(1 / 2 : ℂ)) * (E (phase N k + Real.pi) - E (-(phase N k + Real.pi))) *
              (wave N a k * star (wave N b k))) * cOp a (cOp b f) s := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hswap]
      simp_rw [hcoeff_off, mul_sub, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ a : Fin N, ∑ b : Fin N,
            (-(1 / 2 : ℂ)) * (if a = prevFin hN b then (N : ℂ) * bcSign b else 0) * cOp a (cOp b f) s =
          (-(1 / 2 : ℂ)) * ((N : ℂ) * ∑ j : Fin N, bcSign j * cOp (prevFin hN j) (cOp j f) s) := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      have h2 : ∑ a : Fin N, ∑ b : Fin N,
            (-(1 / 2 : ℂ)) * (if b = prevFin hN a then (N : ℂ) * bcSign a else 0) * cOp a (cOp b f) s =
          (1 / 2 : ℂ) * ((N : ℂ) * ∑ j : Fin N, bcSign j * cOp (prevFin hN j) (cOp j f) s) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hcar := congrFun (cOp_anticomm (prevFin hN a) a f) s
        simp only [Pi.add_apply, Pi.zero_apply] at hcar
        linear_combination (-(1 / 2 : ℂ)) * (N : ℂ) * bcSign a * hcar
      rw [h1, h2]; ring
    simp only [Finset.sum_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    rw [hcdcd, hcc]
    ring
  -- Combine everything
  change Hfermion m f = (E0 m : ℂ) • f - ((N : ℂ)⁻¹) • ∑ k : Fin N, (ω k : ℂ) • gammadagOp N k (gammaOp N k f)
  rw [hsum_main, hsum_diag, hsum_off]
  have hcombine :
      (((N : ℝ) * (E0 m - N) : ℝ) : ℂ) • f +
        ((N : ℂ) • ∑ j : Fin N, (2 : ℂ) • cdagOp j (cOp j f) -
          (N : ℂ) • ∑ j : Fin N, bcSign j •
            (cdagOp (prevFin hN j) (cOp j f) - cOp (prevFin hN j) (cdagOp j f))) +
        -((N : ℂ) • ∑ j : Fin N, bcSign j •
          (cdagOp (prevFin hN j) (cdagOp j f) - cOp (prevFin hN j) (cOp j f))) =
      (N : ℂ) • ((E0 m : ℂ) • f - Hfermion m f) := by
    have hH : Hfermion m f = (N : ℂ) • f - (∑ j : Fin N, (2 : ℂ) • cdagOp j (cOp j f)) +
        ∑ j : Fin N, bcSign j •
          ((cdagOp (prevFin hN j) (cOp j f) - cOp (prevFin hN j) (cdagOp j f)) +
           (cdagOp (prevFin hN j) (cdagOp j f) - cOp (prevFin hN j) (cOp j f))) := by
      unfold Hfermion
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [cdagOp_add, cOp_add]
      congr 1
      abel
    rw [hH]
    funext s
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast]
    have hsum_add : ∑ j : Fin N, bcSign j *
          ((cdagOp (prevFin hN j) (cOp j f) s - cOp (prevFin hN j) (cdagOp j f) s) +
           (cdagOp (prevFin hN j) (cdagOp j f) s - cOp (prevFin hN j) (cOp j f) s)) =
        (∑ j : Fin N, bcSign j * (cdagOp (prevFin hN j) (cOp j f) s - cOp (prevFin hN j) (cdagOp j f) s)) +
        (∑ j : Fin N, bcSign j * (cdagOp (prevFin hN j) (cdagOp j f) s - cOp (prevFin hN j) (cOp j f) s)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsum_add]
    ring
  rw [hcombine, smul_smul, inv_mul_cancel₀ hNc, one_smul]
  abel

private theorem Hfermion_phiVec (m : ℕ) :
    Hfermion m (phiVec (side m)) = (E0 m : ℂ) • phiVec (side m) := by
  rw [Hfermion_eq_E0_sub]
  have hz : ∑ k : Fin (side m), ((4 * Real.cos (phase (side m) k / 2) : ℝ) : ℂ) •
      gammadagOp (side m) k (gammaOp (side m) k (phiVec (side m))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [gammaOp_phiVec m k]
    have h0 : gammadagOp (side m) k 0 = 0 := by
      funext s; simp [gammadagOp, ctildeOp, ctildedagOp, cOp, cdagOp]
    rw [h0, smul_zero]
  rw [hz, smul_zero, sub_zero]

private theorem Hfermion_rayleigh_le (m : ℕ) (f : Fock (side m)) :
    (fockInner f (Hfermion m f)).re ≤ E0 m * (fockInner f f).re := by
  rw [Hfermion_eq_E0_sub, fockInner_sub_right, fockInner_smul_right, fockInner_smul_right,
    fockInner_sum_right]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hinv_re : (((side m : ℂ)⁻¹)).re = (side m : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  have hinv_im : (((side m : ℂ)⁻¹)).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  rw [hinv_re, hinv_im, zero_mul, sub_zero, Complex.re_sum]
  have hnonneg : 0 ≤ (side m : ℝ)⁻¹ * ∑ k : Fin (side m),
      (fockInner f (((4 * Real.cos (phase (side m) k / 2) : ℝ) : ℂ) •
        gammadagOp (side m) k (gammaOp (side m) k f))).re := by
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro k _
    rw [fockInner_smul_right, ← fockInner_gamma_adj]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hph := phase_bounds k
    have hcos : 0 < Real.cos (phase (side m) k / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hph.1], by linarith [hph.2]⟩
    exact mul_nonneg (by linarith) (fockInner_self_re_nonneg _)
  linarith

private theorem Hfermion_even_action (m : ℕ) (f : Fock (side m)) (s : Fin (side m) → Bool)
    (he : Even (occCount s)) :
    Hfermion m f s =
      (∑ j : Fin (side m), (if s j then (-1 : ℂ) else 1)) * f s +
        ∑ j : Fin (side m), f (flipBit (flipBit s (prevFin (side_pos m) j)) j) := by
  let N := side m
  have hN : 0 < N := side_pos m
  have hN2 : 2 ≤ N := side_ge_two m
  unfold Hfermion
  simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    unfold cdagOp cOp
    cases hsj : s j
    · simp
    · simp only [ite_true, flipBit_apply_self, hsj, Bool.not_true, Bool.false_eq_true, ite_false,
        flipBit_self, jwSign_flipBit_of_ge s (le_refl _)]
      have hsq := jwSign_sq s j
      linear_combination -2 * f s * hsq
  · apply Finset.sum_congr rfl; intro j _
    have hsum_op : ∀ g : Fock N, ∀ t : Fin N → Bool,
        cdagOp j g t + cOp j g t = jwSign t j * g (flipBit t j) := by
      intro g t; unfold cdagOp cOp; cases t j <;> simp
    have hdiff_op : ∀ g : Fock N, ∀ t : Fin N → Bool,
        cdagOp (prevFin hN j) g t - cOp (prevFin hN j) g t =
          (if t (prevFin hN j) then (1 : ℂ) else -1) *
            jwSign t (prevFin hN j) * g (flipBit t (prevFin hN j)) := by
      intro g t; unfold cdagOp cOp; cases t (prevFin hN j) <;> simp
    rw [hdiff_op]
    simp only [Pi.add_apply]
    rw [hsum_op]
    have hsign_one : bcSign j * (if s (prevFin hN j) then (1 : ℂ) else -1) *
        jwSign s (prevFin hN j) * jwSign (flipBit s (prevFin hN j)) j = 1 := by
      by_cases hj0 : j.val = 0
      · have hprev : prevFin hN j = ⟨N - 1, by omega⟩ := by simp [prevFin, hj0]
        have hjw0 : jwSign (flipBit s (prevFin hN j)) j = 1 := by
          unfold jwSign jwCount
          have : (Finset.univ.filter (fun i : Fin N => i.val < j.val ∧ flipBit s (prevFin hN j) i = true)) = ∅ := by
            ext i; simp [hj0]
          rw [this, Finset.card_empty, pow_zero]
        have hcount_split : jwCount s (prevFin hN j) + (if s (prevFin hN j) then 1 else 0) = occCount s := by
          unfold jwCount occCount occSet
          let A := Finset.univ.filter (fun i : Fin N => i.val < (prevFin hN j).val ∧ s i = true)
          let S := Finset.univ.filter (fun i : Fin N => s i = true)
          change A.card + (if s (prevFin hN j) then 1 else 0) = S.card
          have hA_eq : A = S.erase (prevFin hN j) := by
            ext i
            simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hprev]
            constructor
            · rintro ⟨hlt, hsi⟩
              exact ⟨fun heq => by have := congrArg Fin.val heq; simp at this; omega, hsi⟩
            · rintro ⟨hne, hsi⟩
              have hne' : i.val ≠ N - 1 := fun hv => hne (Fin.ext hv)
              exact ⟨by have := i.isLt; omega, hsi⟩
          rw [hA_eq]
          cases hsp : s (prevFin hN j)
          · have hnot : prevFin hN j ∉ S := by simp [S, hsp]
            rw [Finset.erase_eq_of_notMem hnot]; simp
          · have hmem : prevFin hN j ∈ S := by simp [S, hsp]
            rw [if_pos rfl, Finset.card_erase_add_one hmem]
        simp only [bcSign, hj0, ite_true, hjw0, mul_one]
        unfold jwSign
        obtain ⟨k, hk⟩ := he
        cases hsp : s (prevFin hN j)
        · simp only [hsp, Bool.false_eq_true, ite_false, add_zero] at hcount_split ⊢
          rw [hcount_split, hk, ← two_mul, pow_mul]; norm_num
        · simp only [hsp, ite_true] at hcount_split ⊢
          have hodd : jwCount s (prevFin hN j) = 2 * k - 1 := by omega
          have hkp : 1 ≤ k := by omega
          have hpow : (-1 : ℂ) ^ jwCount s (prevFin hN j) = -1 := by
            have : jwCount s (prevFin hN j) = 2 * (k - 1) + 1 := by omega
            rw [this, pow_succ, pow_mul]; norm_num
          rw [hpow]; ring
      · have hjpos : 0 < j.val := by omega
        have hprev : prevFin hN j = ⟨j.val - 1, by omega⟩ := by simp [prevFin, hjpos]
        have hcount_step : jwCount (flipBit s (prevFin hN j)) j =
            jwCount s (prevFin hN j) + (if s (prevFin hN j) then 0 else 1) := by
          unfold jwCount
          let A := Finset.univ.filter (fun i : Fin N => i.val < (prevFin hN j).val ∧ s i = true)
          let B := Finset.univ.filter (fun i : Fin N => i.val < j.val ∧ flipBit s (prevFin hN j) i = true)
          change B.card = A.card + (if s (prevFin hN j) then 0 else 1)
          cases hsp : s (prevFin hN j)
          · have hBeq : B = insert (prevFin hN j) A := by
              ext i
              simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hi : i = prevFin hN j
              · subst hi; simp only [flipBit_apply_self, hsp, Bool.not_false, and_true, true_or, iff_true]; rw [hprev]; dsimp only; omega
              · rw [flipBit_apply_ne s hi]
                have hlt_iff : i.val < j.val ↔ i.val < (prevFin hN j).val := by
                  have hne : i.val ≠ j.val - 1 := fun hv => hi (by rw [hprev]; exact Fin.ext hv)
                  rw [hprev]; simp; omega
                simp [hi, hlt_iff]
            have hnot : prevFin hN j ∉ A := by simp [A]
            rw [hBeq, Finset.card_insert_of_notMem hnot]; simp
          · have hBeq : B = A := by
              ext i
              simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i = prevFin hN j
              · subst hi; simp [flipBit, hsp]
              · rw [flipBit_apply_ne s hi]
                have hlt_iff : i.val < j.val ↔ i.val < (prevFin hN j).val := by
                  have hne : i.val ≠ j.val - 1 := fun hv => hi (by rw [hprev]; exact Fin.ext hv)
                  rw [hprev]; simp; omega
                simp [hlt_iff]
            rw [hBeq]; simp
        simp only [bcSign, hj0, ite_false, one_mul, jwSign, hcount_step]
        cases hsp : s (prevFin hN j)
        · simp only [Bool.false_eq_true, ite_false, pow_succ]
          have hsq : ((-1 : ℂ) ^ jwCount s (prevFin hN j)) * ((-1 : ℂ) ^ jwCount s (prevFin hN j)) = 1 := by
            rw [← mul_pow]; norm_num
          linear_combination hsq
        · simp only [ite_true, add_zero, one_mul]
          rw [← mul_pow]; norm_num
    linear_combination f (flipBit (flipBit s (prevFin hN j)) j) * hsign_one

-- Spin TFIM Hamiltonian and domain-wall lift

private def dw {N : ℕ} (hN : 0 < N) (σ : Fin N → Bool) : Fin N → Bool :=
  fun i => xor (σ i) (σ (nextFin hN i))

private def bondKappa {N : ℕ} (hN : 0 < N) (σ : Fin N → Bool) : Fin N → Bool :=
  fun i => !(dw hN σ i)

private theorem spin_bondKappa {N : ℕ} (hN : 0 < N) (σ : Fin N → Bool) (i : Fin N) :
    spin (bondKappa hN σ i) = spin (σ i) * spin (σ (nextFin hN i)) := by
  unfold bondKappa dw spin
  cases σ i <;> cases σ (nextFin hN i) <;> norm_num

private theorem dw_neg {N : ℕ} (hN : 0 < N) (σ : Fin N → Bool) :
    dw hN (fun i => !(σ i)) = dw hN σ := by
  funext i
  unfold dw
  dsimp only
  cases σ i <;> cases σ (nextFin hN i) <;> rfl

private theorem dw_even (m : ℕ) (σ : Fin (side m) → Bool) :
    Even (occCount (dw (side_pos m) σ)) := by
  let N := side m
  have hN : 0 < N := side_pos m
  have hprod : (∏ i : Fin N, spin (bondKappa hN σ i)) = 1 := by
    simp_rw [spin_bondKappa hN σ, Finset.prod_mul_distrib]
    let e : Fin N ≃ Fin N :=
      { toFun := nextFin hN
        invFun := prevFin hN
        left_inv := prevFin_nextFin hN
        right_inv := nextFin_prevFin hN }
    change (∏ i : Fin N, spin (σ i)) * (∏ i : Fin N, spin (σ (e i))) = 1
    rw [Equiv.prod_comp e (fun i => spin (σ i)), ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _; unfold spin; cases σ i <;> norm_num
  have hpow : (∏ i : Fin N, spin (bondKappa hN σ i)) = (-1 : ℝ) ^ occCount (dw hN σ) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => dw hN σ i = true)]
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin N => dw hN σ i = true), spin (bondKappa hN σ i)) =
        (-1 : ℝ) ^ occCount (dw hN σ) := by
      unfold occCount occSet
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      simp [bondKappa, spin, (Finset.mem_filter.mp hi).2]
    have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin N => ¬ dw hN σ i = true), spin (bondKappa hN σ i)) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hf : dw hN σ i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
      simp [bondKappa, spin, hf]
    rw [h1, h2, mul_one]
  rw [hpow] at hprod
  rcases Nat.even_or_odd (occCount (dw hN σ)) with he | ho
  · exact he
  · rw [Odd.neg_one_pow ho] at hprod; norm_num at hprod

private theorem dw_flipBit (m : ℕ) (σ : Fin (side m) → Bool) (j : Fin (side m)) :
    dw (side_pos m) (flipBit σ j) =
      flipBit (flipBit (dw (side_pos m) σ) (prevFin (side_pos m) j)) j := by
  let N := side m
  have hN : 0 < N := side_pos m
  have hN2 : 2 ≤ N := side_ge_two m
  funext i
  by_cases hij : i = j
  · subst hij
    have hne : i ≠ prevFin hN i := (prevFin_ne_self hN2 i).symm
    have hnext_ne : nextFin hN i ≠ i := nextFin_ne_self hN2 i
    rw [flipBit_apply_self, flipBit_apply_ne _ hne]
    unfold dw
    rw [flipBit_apply_self, flipBit_apply_ne _ hnext_ne]
    cases σ i <;> cases σ (nextFin hN i) <;> rfl
  · by_cases hip : i = prevFin hN j
    · subst hip
      rw [flipBit_apply_ne _ hij, flipBit_apply_self]
      unfold dw
      rw [flipBit_apply_ne _ hij, nextFin_prevFin hN j, flipBit_apply_self]
      cases σ (prevFin hN j) <;> cases σ j <;> rfl
    · have hnext_ne : nextFin hN i ≠ j := by
        intro h; apply hip; rw [← h, prevFin_nextFin hN i]
      rw [flipBit_apply_ne _ hij, flipBit_apply_ne _ hip]
      unfold dw
      rw [flipBit_apply_ne _ hij, flipBit_apply_ne _ hnext_ne]

private theorem dw_eq_iff {N : ℕ} (hN : 0 < N) (σ τ : Fin N → Bool) :
    dw hN σ = dw hN τ ↔ σ = τ ∨ σ = (fun i => !(τ i)) := by
  constructor
  · intro h
    have hstep : ∀ (n : ℕ) (hn : n < N),
        (σ ⟨0, hN⟩ = τ ⟨0, hN⟩ → σ ⟨n, hn⟩ = τ ⟨n, hn⟩) ∧
        (σ ⟨0, hN⟩ ≠ τ ⟨0, hN⟩ → σ ⟨n, hn⟩ = !(τ ⟨n, hn⟩)) := by
      intro n
      induction n with
      | zero =>
        intro _
        constructor
        · intro h0; exact h0
        · intro h0; cases hσ : σ ⟨0, hN⟩ <;> cases hτ : τ ⟨0, hN⟩ <;> simp_all
      | succ k ih =>
        intro hk
        have hprev := ih (by omega)
        have hdw := congrFun h ⟨k, by omega⟩
        have hnext : nextFin hN ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
          unfold nextFin; simp [hk]
        unfold dw at hdw
        rw [hnext] at hdw
        constructor
        · intro h0
          have hk' := hprev.1 h0
          rw [hk'] at hdw
          cases h1 : τ ⟨k, by omega⟩ <;> cases h2 : σ ⟨k + 1, hk⟩ <;> cases h3 : τ ⟨k + 1, hk⟩ <;>
            simp_all
        · intro h0
          have hk' := hprev.2 h0
          rw [hk'] at hdw
          cases h1 : τ ⟨k, by omega⟩ <;> cases h2 : σ ⟨k + 1, hk⟩ <;> cases h3 : τ ⟨k + 1, hk⟩ <;>
            simp_all
    by_cases h0 : σ ⟨0, hN⟩ = τ ⟨0, hN⟩
    · left; funext ⟨n, hn⟩; exact (hstep n hn).1 h0
    · right; funext ⟨n, hn⟩; exact (hstep n hn).2 h0
  · rintro (rfl | rfl)
    · rfl
    · exact dw_neg hN τ

private theorem evenSpin_bondKappa (m : ℕ) (σ : Fin (side m) → Bool) :
    evenSpin (bondKappa (side_pos m) σ) := by
  let N := side m
  have hN : 0 < N := side_pos m
  unfold evenSpin
  simp_rw [spin_bondKappa hN σ, Finset.prod_mul_distrib]
  let e : Fin N ≃ Fin N :=
    { toFun := nextFin hN, invFun := prevFin hN,
      left_inv := prevFin_nextFin hN, right_inv := nextFin_prevFin hN }
  change (∏ i : Fin N, spin (σ i)) * (∏ i : Fin N, spin (σ (e i))) = 1
  rw [Equiv.prod_comp e (fun i => spin (σ i)), ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _; unfold spin; cases σ i <;> norm_num

private def Hspin (m : ℕ) (u : (Fin (side m) → Bool) → ℝ) : (Fin (side m) → Bool) → ℝ :=
  fun σ => (∑ j : Fin (side m), spin (σ j) * spin (σ (nextFin (side_pos m) j))) * u σ +
    ∑ j : Fin (side m), u (flipBit σ j)

private def spinInner {N : ℕ} (u v : (Fin N → Bool) → ℝ) : ℝ :=
  ∑ σ : Fin N → Bool, u σ * v σ

private theorem spinInner_comm {N : ℕ} (u v : (Fin N → Bool) → ℝ) :
    spinInner u v = spinInner v u := by
  unfold spinInner; apply Finset.sum_congr rfl; intro σ _; ring

private theorem spinInner_self_nonneg {N : ℕ} (u : (Fin N → Bool) → ℝ) :
    0 ≤ spinInner u u :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

private theorem spinInner_add_left {N : ℕ} (u₁ u₂ v : (Fin N → Bool) → ℝ) :
    spinInner (u₁ + u₂) v = spinInner u₁ v + spinInner u₂ v := by
  simp only [spinInner, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem spinInner_add_right {N : ℕ} (u v₁ v₂ : (Fin N → Bool) → ℝ) :
    spinInner u (v₁ + v₂) = spinInner u v₁ + spinInner u v₂ := by
  simp only [spinInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem spinInner_sub_right {N : ℕ} (u v₁ v₂ : (Fin N → Bool) → ℝ) :
    spinInner u (v₁ - v₂) = spinInner u v₁ - spinInner u v₂ := by
  simp only [spinInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem spinInner_smul_left {N : ℕ} (c : ℝ) (u v : (Fin N → Bool) → ℝ) :
    spinInner (c • u) v = c * spinInner u v := by
  simp only [spinInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _; ring

private theorem spinInner_smul_right {N : ℕ} (c : ℝ) (u v : (Fin N → Bool) → ℝ) :
    spinInner u (c • v) = c * spinInner u v := by
  simp only [spinInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro σ _; ring

private theorem Hspin_add (m : ℕ) (u v : (Fin (side m) → Bool) → ℝ) :
    Hspin m (u + v) = Hspin m u + Hspin m v := by
  funext σ; simp only [Hspin, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

private theorem Hspin_smul (m : ℕ) (c : ℝ) (u : (Fin (side m) → Bool) → ℝ) :
    Hspin m (c • u) = c • Hspin m u := by
  funext σ; simp only [Hspin, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

private theorem Hspin_symm (m : ℕ) (u v : (Fin (side m) → Bool) → ℝ) :
    spinInner u (Hspin m v) = spinInner (Hspin m u) v := by
  let N := side m
  unfold spinInner Hspin
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro σ _; ring
  · simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
      { toFun := fun σ => flipBit σ j, invFun := fun σ => flipBit σ j,
        left_inv := fun σ => flipBit_self σ j, right_inv := fun σ => flipBit_self σ j }
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro σ _
    simp only [e, Equiv.coe_fn_mk, flipBit_self]

private def psiSigned (m : ℕ) (σ : Fin (side m) → Bool) : ℝ :=
  phiReal (side m) (dw (side_pos m) σ)

private def psiSpin (m : ℕ) (σ : Fin (side m) → Bool) : ℝ :=
  |psiSigned m σ|

private theorem Hspin_psiSigned (m : ℕ) :
    Hspin m (psiSigned m) = E0 m • psiSigned m := by
  funext σ
  have h1 := congrArg Complex.re (congrFun (Hfermion_phiVec m) (dw (side_pos m) σ))
  rw [Hfermion_even_action m (phiVec (side m)) (dw (side_pos m) σ) (dw_even m σ)] at h1
  have hdiag : (∑ j : Fin (side m), (if dw (side_pos m) σ j then (-1 : ℂ) else 1)) =
      ((∑ j : Fin (side m), spin (σ j) * spin (σ (nextFin (side_pos m) j)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [← spin_bondKappa (side_pos m) σ j]
    unfold bondKappa spin
    cases dw (side_pos m) σ j <;> simp
  rw [hdiag] at h1
  simp only [phiVec, Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum] at h1
  have hflip : ∀ j : Fin (side m),
      phiReal (side m) (flipBit (flipBit (dw (side_pos m) σ) (prevFin (side_pos m) j)) j) =
        psiSigned m (flipBit σ j) := by
    intro j; unfold psiSigned; rw [← dw_flipBit m σ j]
  simp_rw [hflip] at h1
  exact h1

private theorem Hspin_rayleigh_even (m : ℕ) (u : (Fin (side m) → Bool) → ℝ)
    (heven : ∀ σ, u (fun i => !(σ i)) = u σ) :
    spinInner u (Hspin m u) ≤ E0 m * spinInner u u := by
  let N := side m
  have hN : 0 < N := side_pos m
  let f : Fock N := fun s =>
    if h : ∃ σ : Fin N → Bool, dw (side_pos m) σ = s then (u (Classical.choose h) : ℂ) else 0
  have hf_dw : ∀ σ : Fin N → Bool, f (dw (side_pos m) σ) = (u σ : ℂ) := by
    intro σ
    have hex : ∃ τ : Fin N → Bool, dw (side_pos m) τ = dw (side_pos m) σ := ⟨σ, rfl⟩
    simp only [f, dif_pos hex]
    have hch := Classical.choose_spec hex
    rcases (dw_eq_iff (side_pos m) _ _).mp hch with h1 | h2
    · rw [h1]
    · rw [h2, heven σ]
  have hH_dw : ∀ σ : Fin N → Bool, (Hfermion m f (dw (side_pos m) σ)).re = Hspin m u σ := by
    intro σ
    rw [Hfermion_even_action m f (dw (side_pos m) σ) (dw_even m σ), hf_dw]
    have hdiag : (∑ j : Fin N, (if dw (side_pos m) σ j then (-1 : ℂ) else 1)) =
        ((∑ j : Fin N, spin (σ j) * spin (σ (nextFin (side_pos m) j)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [← spin_bondKappa (side_pos m) σ j]; unfold bondKappa spin; cases dw (side_pos m) σ j <;> simp
    rw [hdiag]
    have hflip : ∀ j : Fin N,
        f (flipBit (flipBit (dw (side_pos m) σ) (prevFin (side_pos m) j)) j) = (u (flipBit σ j) : ℂ) := by
      intro j; rw [← dw_flipBit m σ j, hf_dw]
    simp_rw [hflip]
    simp only [Hspin, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.re_sum]
    rfl
  have hsum_two : ∀ g : (Fin N → Bool) → ℝ, (∀ s, (¬ ∃ σ, dw (side_pos m) σ = s) → g s = 0) →
      ∑ σ : Fin N → Bool, g (dw (side_pos m) σ) = 2 * ∑ s : Fin N → Bool, g s := by
    intro g hg0
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := dw (side_pos m))
      (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hex : ∃ σ : Fin N → Bool, dw (side_pos m) σ = s
    · obtain ⟨σ₀, rfl⟩ := hex
      have hfib : Finset.univ.filter (fun σ : Fin N → Bool => dw (side_pos m) σ = dw (side_pos m) σ₀) =
          {σ₀, fun i => !(σ₀ i)} := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, dw_eq_iff (side_pos m)]
        rfl
      have hne : σ₀ ≠ (fun i => !(σ₀ i)) := by
        intro heq
        have := congrFun heq ⟨0, hN⟩
        cases h0 : σ₀ ⟨0, hN⟩ <;> rw [h0] at this <;> simp at this
      rw [hfib, Finset.sum_pair hne, dw_neg]
      ring
    · have hfib : Finset.univ.filter (fun σ : Fin N → Bool => dw (side_pos m) σ = s) = ∅ := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro h; exact hex ⟨σ, h⟩
      rw [hfib, Finset.sum_empty, hg0 s hex, mul_zero]
  have hinner_eq : spinInner u (Hspin m u) = 2 * (fockInner f (Hfermion m f)).re := by
    unfold spinInner fockInner
    rw [Complex.re_sum]
    have h1 := hsum_two (fun s => (star (f s) * Hfermion m f s).re) (by
      intro s hno; have hf0 : f s = 0 := dif_neg hno; rw [hf0, star_zero, zero_mul, Complex.zero_re])
    rw [← h1]
    apply Finset.sum_congr rfl; intro σ _
    rw [hf_dw, Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hH_dw]
  have hnorm_eq : spinInner u u = 2 * (fockInner f f).re := by
    unfold spinInner fockInner
    rw [Complex.re_sum]
    have h1 := hsum_two (fun s => (star (f s) * f s).re) (by
      intro s hno; have hf0 : f s = 0 := dif_neg hno; rw [hf0, star_zero, zero_mul, Complex.zero_re])
    rw [← h1]
    apply Finset.sum_congr rfl; intro σ _
    rw [hf_dw, Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  rw [hinner_eq, hnorm_eq]
  have hr := Hfermion_rayleigh_le m f
  linarith

private theorem Hspin_rayleigh_le (m : ℕ) (u : (Fin (side m) → Bool) → ℝ) :
    spinInner u (Hspin m u) ≤ E0 m * spinInner u u := by
  let N := side m
  have hN : 0 < N := side_pos m
  let neg (σ : Fin N → Bool) : Fin N → Bool := fun i => !(σ i)
  have hneg_neg : ∀ σ, neg (neg σ) = σ := fun σ => by funext i; simp [neg]
  have hneg_flip : ∀ σ j, flipBit (neg σ) j = neg (flipBit σ j) := by
    intro σ j; funext i
    by_cases h : i = j
    · subst h; simp [neg, flipBit]
    · simp [neg, flipBit, h]
  have hneg_diag : ∀ σ,
      ∑ j : Fin N, spin (neg σ j) * spin (neg σ (nextFin hN j)) =
        ∑ j : Fin N, spin (σ j) * spin (σ (nextFin hN j)) := by
    intro σ; apply Finset.sum_congr rfl; intro j _
    unfold neg spin; cases σ j <;> cases σ (nextFin hN j) <;> norm_num
  have hH_neg : ∀ v σ, Hspin m (fun τ => v (neg τ)) σ = Hspin m v (neg σ) := by
    intro v σ
    unfold Hspin
    rw [hneg_diag]
    congr 1; apply Finset.sum_congr rfl; intro j _; rw [hneg_flip]
  let ue : (Fin N → Bool) → ℝ := fun σ => (u σ + u (neg σ)) / 2
  let uo : (Fin N → Bool) → ℝ := fun σ => (u σ - u (neg σ)) / 2
  have hu_split : u = ue + uo := by funext σ; simp [ue, uo]; ring
  have hue_ev : ∀ σ, ue (neg σ) = ue σ := by intro σ; simp [ue, hneg_neg]; ring
  have huo_od : ∀ σ, uo (neg σ) = -uo σ := by intro σ; simp [uo, hneg_neg]; ring
  have hHuo_od : ∀ σ, Hspin m uo (neg σ) = -(Hspin m uo σ) := by
    intro σ
    rw [← hH_neg]
    have : (fun τ => uo (neg τ)) = (-1 : ℝ) • uo := by funext τ; simp [huo_od]
    rw [this, Hspin_smul]; simp
  let eNeg : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := neg, invFun := neg, left_inv := hneg_neg, right_inv := hneg_neg }
  have horth_inner : spinInner ue uo = 0 := by
    have h1 : spinInner ue uo = -spinInner ue uo := by
      unfold spinInner
      conv_lhs => rw [← Equiv.sum_comp eNeg]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro σ _
      simp only [eNeg, Equiv.coe_fn_mk, hue_ev, huo_od]; ring
    linarith
  have horth_H : spinInner ue (Hspin m uo) = 0 := by
    have h1 : spinInner ue (Hspin m uo) = -spinInner ue (Hspin m uo) := by
      unfold spinInner
      conv_lhs => rw [← Equiv.sum_comp eNeg]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro σ _
      simp only [eNeg, Equiv.coe_fn_mk, hue_ev, hHuo_od]; ring
    linarith
  have hue_le : spinInner ue (Hspin m ue) ≤ E0 m * spinInner ue ue := Hspin_rayleigh_even m ue hue_ev
  have huo_abs_ev : ∀ σ, |uo (neg σ)| = |uo σ| := by intro σ; rw [huo_od, abs_neg]
  have huo_le_abs : spinInner uo (Hspin m uo) ≤ spinInner (fun σ => |uo σ|) (Hspin m (fun σ => |uo σ|)) := by
    unfold spinInner Hspin
    apply Finset.sum_le_sum; intro σ _
    rw [mul_add, mul_add]
    apply add_le_add
    · have hsq : uo σ * uo σ = |uo σ| * |uo σ| := by rw [← sq, ← sq, sq_abs]
      dsimp only
      exact le_of_eq (by linear_combination (∑ j : Fin N, spin (σ j) * spin (σ (nextFin hN j))) * hsq)
    · rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      calc uo σ * uo (flipBit σ j) ≤ |uo σ * uo (flipBit σ j)| := le_abs_self _
        _ = |uo σ| * |uo (flipBit σ j)| := abs_mul _ _
  have huo_norm : spinInner (fun σ => |uo σ|) (fun σ => |uo σ|) = spinInner uo uo := by
    unfold spinInner; apply Finset.sum_congr rfl; intro σ _
    rw [← sq, ← sq, sq_abs]
  have huo_le : spinInner uo (Hspin m uo) ≤ E0 m * spinInner uo uo := by
    calc spinInner uo (Hspin m uo)
        ≤ spinInner (fun σ => |uo σ|) (Hspin m (fun σ => |uo σ|)) := huo_le_abs
      _ ≤ E0 m * spinInner (fun σ => |uo σ|) (fun σ => |uo σ|) :=
          Hspin_rayleigh_even m (fun σ => |uo σ|) huo_abs_ev
      _ = E0 m * spinInner uo uo := by rw [huo_norm]
  rw [hu_split, Hspin_add, spinInner_add_left, spinInner_add_right, spinInner_add_right,
    spinInner_add_left, spinInner_add_right, spinInner_add_right]
  rw [Hspin_symm m uo ue, spinInner_comm (Hspin m uo) ue, spinInner_comm uo ue, horth_H, horth_inner]
  linarith

private theorem Hspin_eq_of_rayleigh (m : ℕ) (u : (Fin (side m) → Bool) → ℝ)
    (heq : spinInner u (Hspin m u) = E0 m * spinInner u u) :
    Hspin m u = E0 m • u := by
  let r : (Fin (side m) → Bool) → ℝ := E0 m • u - Hspin m u
  have hQ_nonneg : ∀ v, 0 ≤ E0 m * spinInner v v - spinInner v (Hspin m v) := fun v => by
    linarith [Hspin_rayleigh_le m v]
  have hrr : spinInner r r = 0 := by
    by_contra hne
    have hrpos : 0 < spinInner r r := lt_of_le_of_ne (spinInner_self_nonneg r) (Ne.symm hne)
    let c := E0 m * spinInner r r - spinInner r (Hspin m r)
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * spinInner r r + t ^ 2 * c := by
      intro t
      have h := hQ_nonneg (u + t • r)
      have hlin : spinInner u r = 0 := by
        have h1 : spinInner u r = E0 m * spinInner u u - spinInner u (Hspin m u) := by
          dsimp only [r]; rw [spinInner_sub_right, spinInner_smul_right]
        linarith
      have h1 : spinInner (u + t • r) (u + t • r) =
          spinInner u u + 2 * t * spinInner u r + t ^ 2 * spinInner r r := by
        rw [spinInner_add_left, spinInner_add_right, spinInner_add_right, spinInner_smul_left,
          spinInner_smul_right, spinInner_smul_left, spinInner_smul_right, spinInner_comm r u]
        ring
      have h2 : spinInner (u + t • r) (Hspin m (u + t • r)) =
          spinInner u (Hspin m u) + 2 * t * spinInner r (Hspin m u) + t ^ 2 * spinInner r (Hspin m r) := by
        rw [Hspin_add, Hspin_smul, spinInner_add_left, spinInner_add_right, spinInner_add_right,
          spinInner_smul_left, spinInner_smul_right, spinInner_smul_left, spinInner_smul_right,
          Hspin_symm m u r, spinInner_comm (Hspin m u) r]
        ring
      have hcross : E0 m * spinInner u r - spinInner r (Hspin m u) = spinInner r r := by
        have hr_def : spinInner r r = E0 m * spinInner r u - spinInner r (Hspin m u) := by
          dsimp only [r]; rw [spinInner_sub_right, spinInner_smul_right]
        rw [hr_def, spinInner_comm r u]
      rw [h1, h2] at h
      have hstep : 2 * t * spinInner r r + t ^ 2 * c =
          E0 m * (spinInner u u + 2 * t * spinInner u r + t ^ 2 * spinInner r r) -
            (spinInner u (Hspin m u) + 2 * t * spinInner r (Hspin m u) + t ^ 2 * spinInner r (Hspin m r)) := by
        dsimp only [c]
        linear_combination heq - 2 * t * hcross
      linarith
    have hc_nonneg : 0 ≤ c := hQ_nonneg r
    let t := -(spinInner r r) / (c + 1)
    have hval := hquad t
    have hneg : 2 * t * spinInner r r + t ^ 2 * c < 0 := by
      have hden : 0 < c + 1 := by linarith
      have ht : t * (c + 1) = -spinInner r r := div_mul_cancel₀ _ hden.ne'
      have hmul : (2 * t * spinInner r r + t ^ 2 * c) * (c + 1) ^ 2 =
          -(spinInner r r) ^ 2 * (c + 2) := by
        linear_combination (2 * spinInner r r * (c + 1) + c * (t * (c + 1) - spinInner r r)) * ht
      have hpos_sq : 0 < (c + 1) ^ 2 := sq_pos_of_pos hden
      have hrhs_neg : -(spinInner r r) ^ 2 * (c + 2) < 0 := by nlinarith
      nlinarith
    linarith
  funext σ
  have hterm : r σ * r σ = 0 := by
    by_contra hne
    have hpos : 0 < r σ * r σ := lt_of_le_of_ne (mul_self_nonneg _) (Ne.symm hne)
    have hsum_pos : 0 < spinInner r r :=
      Finset.sum_pos' (fun τ _ => mul_self_nonneg _) ⟨σ, Finset.mem_univ _, hpos⟩
    linarith
  have hr0 : r σ = 0 := mul_self_eq_zero.mp hterm
  simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr0
  exact (sub_eq_zero.mp hr0).symm

private theorem Hspin_psiSpin (m : ℕ) : Hspin m (psiSpin m) = E0 m • psiSpin m := by
  apply Hspin_eq_of_rayleigh
  apply le_antisymm (Hspin_rayleigh_le m (psiSpin m))
  have hge : spinInner (psiSigned m) (Hspin m (psiSigned m)) ≤
      spinInner (psiSpin m) (Hspin m (psiSpin m)) := by
    unfold spinInner Hspin psiSpin
    apply Finset.sum_le_sum; intro σ _
    rw [mul_add, mul_add]
    apply add_le_add
    · have hsq : psiSigned m σ * psiSigned m σ = |psiSigned m σ| * |psiSigned m σ| := by
        rw [← sq, ← sq, sq_abs]
      let D : ℝ := ∑ j : Fin (side m), spin (σ j) * spin (σ (nextFin (side_pos m) j))
      change psiSigned m σ * (D * psiSigned m σ) ≤ |psiSigned m σ| * (D * |psiSigned m σ|)
      exact le_of_eq (by linear_combination D * hsq)
    · rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro j _
      calc psiSigned m σ * psiSigned m (flipBit σ j)
          ≤ |psiSigned m σ * psiSigned m (flipBit σ j)| := le_abs_self _
        _ = |psiSigned m σ| * |psiSigned m (flipBit σ j)| := abs_mul _ _
  have hnorm : spinInner (psiSpin m) (psiSpin m) = spinInner (psiSigned m) (psiSigned m) := by
    unfold spinInner psiSpin; apply Finset.sum_congr rfl; intro σ _; rw [← sq, ← sq, sq_abs]
  rw [hnorm, ← spinInner_smul_right, ← Hspin_psiSigned m]
  exact hge

private theorem psiSpin_all_true (m : ℕ) : psiSpin m (fun _ => true) = 1 := by
  unfold psiSpin psiSigned phiReal
  have hdw : dw (side_pos m) (fun _ => true) = fun _ => false := by
    funext i; simp [dw]
  rw [hdw]
  have hocc : occSet (fun _ : Fin (side m) => false) = ∅ := by ext i; simp [occSet]
  have hcnt : occCount (fun _ : Fin (side m) => false) = 0 := by simp [occCount, hocc]
  have he : Even (occCount (fun _ : Fin (side m) => false)) := by rw [hcnt]; exact Even.zero
  rw [dif_pos he]
  have hpf1 : pfSub (occSet (fun _ : Fin (side m) => false))
      (occCount (fun _ : Fin (side m) => false) / 2)
      (by rw [hocc, hcnt]; norm_num) = 1 := by
    have := pfSub_congr hocc (show occCount (fun _ : Fin (side m) => false) / 2 = 0 by rw [hcnt])
      (by rw [hocc, hcnt]; norm_num) (by simp)
    rw [this]; unfold pfSub; rfl
  rw [hpf1, abs_one]

private theorem psiSpin_pos (m : ℕ) (σ : Fin (side m) → Bool) : 0 < psiSpin m σ := by
  let N := side m
  have hpos_d : ∀ d : ℕ, ∀ τ : Fin N → Bool,
      (Finset.univ.filter (fun i : Fin N => τ i = false)).card = d → 0 < psiSpin m τ := by
    intro d
    induction d with
    | zero =>
      intro τ h0
      have hτ : τ = fun _ => true := by
        funext i
        by_contra h
        have hf : τ i = false := Bool.eq_false_iff.mpr h
        have hmem : i ∈ Finset.univ.filter (fun j : Fin N => τ j = false) := by simp [hf]
        have hcard : 0 < (Finset.univ.filter (fun j : Fin N => τ j = false)).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      rw [hτ, psiSpin_all_true]; norm_num
    | succ d ih =>
      intro τ hd
      have hne : (Finset.univ.filter (fun i : Fin N => τ i = false)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      have hjf : τ j = false := (Finset.mem_filter.mp hj).2
      have hflip_card : (Finset.univ.filter (fun i : Fin N => flipBit τ j i = false)).card = d := by
        have hset : Finset.univ.filter (fun i : Fin N => flipBit τ j i = false) =
            (Finset.univ.filter (fun i : Fin N => τ i = false)).erase j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases h : i = j
          · subst h; simp [flipBit, hjf]
          · simp [flipBit, h]
        rw [hset, Finset.card_erase_of_mem hj, hd]; omega
      have hnext_pos : 0 < psiSpin m (flipBit τ j) := ih (flipBit τ j) hflip_card
      have heig := congrFun (Hspin_psiSpin m) τ
      simp only [Hspin, Pi.smul_apply, smul_eq_mul] at heig
      have hdiag_ge : -(N : ℝ) ≤ ∑ i : Fin N, spin (τ i) * spin (τ (nextFin (side_pos m) i)) := by
        have h1 : ∑ i : Fin N, (-1 : ℝ) ≤ ∑ i : Fin N, spin (τ i) * spin (τ (nextFin (side_pos m) i)) := by
          apply Finset.sum_le_sum; intro i _
          unfold spin; cases τ i <;> cases τ (nextFin (side_pos m) i) <;> norm_num
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h1
      have hsum_pos : 0 < ∑ i : Fin N, psiSpin m (flipBit τ i) :=
        Finset.sum_pos' (fun i _ => abs_nonneg _) ⟨j, Finset.mem_univ _, hnext_pos⟩
      have hE0 : 0 < E0 m := E0_pos m
      have hpsi_nonneg : 0 ≤ psiSpin m τ := abs_nonneg _
      have hmul_pos : 0 < (E0 m + N) * psiSpin m τ := by nlinarith
      have hfactor_pos : 0 < E0 m + (N : ℝ) := by
        have : (0 : ℝ) < N := by exact_mod_cast side_pos m
        linarith
      exact pos_of_mul_pos_right hmul_pos hfactor_pos.le
  exact hpos_d _ σ rfl

private theorem partitionDet_eq_psiSpin_sq (m : ℕ) (σ : Fin (side m) → Bool) :
    partitionDet (bondKappa (side_pos m) σ) * (1 + qReal (side m)).det =
      (2 : ℝ) ^ (side m) * (psiSpin m σ) ^ 2 := by
  let N := side m
  have hN : 0 < N := side_pos m
  have h1 := partitionDet_mul_one_add_qReal hN (bondKappa hN σ) (evenSpin_bondKappa m σ)
  rw [h1]
  congr 1
  rw [psiSpin, sq_abs, psiSigned, phiReal_sq_eq_det N (dw hN σ) (dw_even m σ)]
  let e : {x : Fin N // bondKappa hN σ x = false} ≃ {x : Fin N // dw hN σ x = true} :=
    Equiv.subtypeEquivRight (fun x => by unfold bondKappa; cases dw hN σ x <;> simp)
  have hsub : ((qReal N).submatrix (Subtype.val : {x : Fin N // dw hN σ x = true} → Fin N) Subtype.val).submatrix
      e e = (qReal N).submatrix (Subtype.val : {x : Fin N // bondKappa hN σ x = false} → Fin N) Subtype.val := by
    ext i j; rfl
  rw [← hsub, Matrix.det_submatrix_equiv_self]

-- ============================================================================
-- MODULE 5: Log-supermodularity of psiSpin via Ahlswede-Daykin & Perron-Frobenius
-- ============================================================================

private theorem ad_four {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hxv : x ≤ v) (hyv : y ≤ v) (hxy : x * y ≤ u * v) : x + y ≤ u + v := by
  by_cases hv : v = 0
  · subst hv
    have hx0 : x = 0 := le_antisymm hxv hx
    have hy0 : y = 0 := le_antisymm hyv hy
    linarith
  · have hvpos : 0 < v := lt_of_le_of_ne (hx.trans hxv) (Ne.symm hv)
    have hprod : 0 ≤ (v - x) * (v - y) := mul_nonneg (sub_nonneg.mpr hxv) (sub_nonneg.mpr hyv)
    have hmul : 0 ≤ v * (u + v - x - y) := by nlinarith
    have hnonneg : 0 ≤ u + v - x - y := nonneg_of_mul_nonneg_right hmul hvpos
    linarith

private def boolOr {N : ℕ} (σ τ : Fin N → Bool) : Fin N → Bool := fun i => σ i || τ i
private def boolAnd {N : ℕ} (σ τ : Fin N → Bool) : Fin N → Bool := fun i => σ i && τ i

private theorem boolOr_comm {N : ℕ} (σ τ : Fin N → Bool) : boolOr σ τ = boolOr τ σ := by
  funext i; unfold boolOr; cases σ i <;> cases τ i <;> rfl

private theorem boolAnd_comm {N : ℕ} (σ τ : Fin N → Bool) : boolAnd σ τ = boolAnd τ σ := by
  funext i; unfold boolAnd; cases σ i <;> cases τ i <;> rfl

private def LSM {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  (∀ σ, 0 ≤ f σ) ∧ ∀ σ τ, f σ * f τ ≤ f (boolOr σ τ) * f (boolAnd σ τ)

private theorem LSM_const_one (N : ℕ) : LSM (fun _ : Fin N → Bool => (1 : ℝ)) :=
  ⟨fun _ => zero_le_one, fun _ _ => le_refl _⟩

private theorem LSM_smul {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : LSM f) {c : ℝ} (hc : 0 ≤ c) :
    LSM (c • f) := by
  refine ⟨fun σ => mul_nonneg hc (hf.1 σ), fun σ τ => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  have h := hf.2 σ τ
  nlinarith [mul_nonneg hc hc]

private theorem LSM_sq {N : ℕ} {f : (Fin N → Bool) → ℝ} (hf : LSM f) :
    LSM (fun σ => (f σ) ^ 2) := by
  refine ⟨fun σ => sq_nonneg _, fun σ τ => ?_⟩
  have h := hf.2 σ τ
  have h1 : 0 ≤ f σ * f τ := mul_nonneg (hf.1 σ) (hf.1 τ)
  have h2 : 0 ≤ f (boolOr σ τ) * f (boolAnd σ τ) := mul_nonneg (hf.1 _) (hf.1 _)
  nlinarith

private theorem LSM_tendsto {N : ℕ} {u : ℕ → (Fin N → Bool) → ℝ} {v : (Fin N → Bool) → ℝ}
    (hu : ∀ n, LSM (u n)) (ht : Filter.Tendsto u Filter.atTop (nhds v)) : LSM v := by
  have hpt : ∀ σ, Filter.Tendsto (fun n => u n σ) Filter.atTop (nhds (v σ)) :=
    fun σ => (continuous_apply σ).continuousAt.tendsto.comp ht
  refine ⟨fun σ => ge_of_tendsto (hpt σ) (Filter.Eventually.of_forall (fun n => (hu n).1 σ)),
    fun σ τ => ?_⟩
  exact le_of_tendsto_of_tendsto ((hpt σ).mul (hpt τ))
    ((hpt (boolOr σ τ)).mul (hpt (boolAnd σ τ)))
    (Filter.Eventually.of_forall (fun n => (hu n).2 σ τ))

private def diagEnergy (m : ℕ) (σ : Fin (side m) → Bool) : ℝ :=
  ∑ j : Fin (side m), spin (σ j) * spin (σ (nextFin (side_pos m) j))

private theorem diagEnergy_supermod (m : ℕ) (σ τ : Fin (side m) → Bool) :
    diagEnergy m σ + diagEnergy m τ ≤ diagEnergy m (boolOr σ τ) + diagEnergy m (boolAnd σ τ) := by
  unfold diagEnergy
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro j _
  unfold boolOr boolAnd spin
  cases σ j <;> cases σ (nextFin (side_pos m) j) <;>
    cases τ j <;> cases τ (nextFin (side_pos m) j) <;> norm_num

private def diagExp (m : ℕ) (t : ℝ) (f : (Fin (side m) → Bool) → ℝ) : (Fin (side m) → Bool) → ℝ :=
  fun σ => Real.exp (t * diagEnergy m σ) * f σ

private theorem diagExp_preserves_LSM (m : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {f : (Fin (side m) → Bool) → ℝ} (hf : LSM f) : LSM (diagExp m t f) := by
  refine ⟨fun σ => mul_nonneg (Real.exp_pos _).le (hf.1 σ), fun σ τ => ?_⟩
  unfold diagExp
  have hexp : Real.exp (t * diagEnergy m σ) * Real.exp (t * diagEnergy m τ) ≤
      Real.exp (t * diagEnergy m (boolOr σ τ)) * Real.exp (t * diagEnergy m (boolAnd σ τ)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hsm := diagEnergy_supermod m σ τ
    nlinarith
  have h1 : Real.exp (t * diagEnergy m σ) * f σ * (Real.exp (t * diagEnergy m τ) * f τ) =
      (Real.exp (t * diagEnergy m σ) * Real.exp (t * diagEnergy m τ)) * (f σ * f τ) := by ring
  have h2 : Real.exp (t * diagEnergy m (boolOr σ τ)) * f (boolOr σ τ) *
      (Real.exp (t * diagEnergy m (boolAnd σ τ)) * f (boolAnd σ τ)) =
      (Real.exp (t * diagEnergy m (boolOr σ τ)) * Real.exp (t * diagEnergy m (boolAnd σ τ))) *
        (f (boolOr σ τ) * f (boolAnd σ τ)) := by ring
  rw [h1, h2]
  exact mul_le_mul hexp (hf.2 σ τ) (mul_nonneg (hf.1 σ) (hf.1 τ))
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)

private def stepX {N : ℕ} (ε : ℝ) (i : Fin N) (f : (Fin N → Bool) → ℝ) : (Fin N → Bool) → ℝ :=
  fun σ => f σ + ε * f (flipBit σ i)

private theorem stepX_preserves_LSM {N : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (i : Fin N) {f : (Fin N → Bool) → ℝ} (hf : LSM f) : LSM (stepX ε i f) := by
  refine ⟨fun σ => add_nonneg (hf.1 σ) (mul_nonneg hε0 (hf.1 _)), fun σ τ => ?_⟩
  unfold stepX
  let σ' := flipBit σ i
  let τ' := flipBit τ i
  let u := boolOr σ τ
  let v := boolAnd σ τ
  let u' := flipBit u i
  let v' := flipBit v i
  have hne_or : ∀ a b : Fin N → Bool, ∀ j, j ≠ i →
      (boolOr (flipBit a i) b) j = (boolOr a b) j ∧
      (boolOr a (flipBit b i)) j = (boolOr a b) j ∧
      (boolOr (flipBit a i) (flipBit b i)) j = (boolOr a b) j := by
    intro a b j hj; simp [boolOr, flipBit_apply_ne _ hj]
  have hne_and : ∀ a b : Fin N → Bool, ∀ j, j ≠ i →
      (boolAnd (flipBit a i) b) j = (boolAnd a b) j ∧
      (boolAnd a (flipBit b i)) j = (boolAnd a b) j ∧
      (boolAnd (flipBit a i) (flipBit b i)) j = (boolAnd a b) j := by
    intro a b j hj; simp [boolAnd, flipBit_apply_ne _ hj]
  have h1 := hf.2 σ τ
  cases hσi : σ i <;> cases hτi : τ i
  · -- (false, false)
    have h_s't'_or : boolOr σ' τ' = u' := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', τ', u', u, boolOr, flipBit_apply_self, hσi, hτi]
      · simp [σ', τ', u', u, boolOr, flipBit_apply_ne _ hj]
    have h_s't'_and : boolAnd σ' τ' = v' := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', τ', v', v, boolAnd, flipBit_apply_self, hσi, hτi]
      · simp [σ', τ', v', v, boolAnd, flipBit_apply_ne _ hj]
    have h_st'_or : boolOr σ τ' = u' := by
      funext j; by_cases hj : j = i
      · subst hj; simp [τ', u', u, boolOr, flipBit_apply_self, hσi, hτi]
      · simp [τ', u', u, boolOr, flipBit_apply_ne _ hj]
    have h_st'_and : boolAnd σ τ' = v := by
      funext j; by_cases hj : j = i
      · subst hj; simp [τ', v, boolAnd, flipBit_apply_self, hσi, hτi]
      · simp [τ', v, boolAnd, flipBit_apply_ne _ hj]
    have h_s't_or : boolOr σ' τ = u' := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', u', u, boolOr, flipBit_apply_self, hσi, hτi]
      · simp [σ', u', u, boolOr, flipBit_apply_ne _ hj]
    have h_s't_and : boolAnd σ' τ = v := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', v, boolAnd, flipBit_apply_self, hσi, hτi]
      · simp [σ', v, boolAnd, flipBit_apply_ne _ hj]
    have h2 : f σ' * f τ' ≤ f u' * f v' := by rw [← h_s't'_or, ← h_s't'_and]; exact hf.2 σ' τ'
    have h3 : f σ * f τ' ≤ f u' * f v := by rw [← h_st'_or, ← h_st'_and]; exact hf.2 σ τ'
    have h4 : f σ' * f τ ≤ f u' * f v := by rw [← h_s't_or, ← h_s't_and]; exact hf.2 σ' τ
    have hcross : f σ * f τ' + f σ' * f τ ≤ f u * f v' + f u' * f v := by
      apply ad_four (mul_nonneg (hf.1 _) (hf.1 _)) (mul_nonneg (hf.1 _) (hf.1 _))
        (mul_nonneg (hf.1 _) (hf.1 _)) h3 h4
      have hmul : (f σ * f τ) * (f σ' * f τ') ≤ (f u * f v) * (f u' * f v') :=
        mul_le_mul h1 h2 (mul_nonneg (hf.1 _) (hf.1 _)) (mul_nonneg (hf.1 _) (hf.1 _))
      nlinarith
    nlinarith [mul_nonneg hε0 hε0]
  · -- (false, true)
    have h_s't'_or : boolOr σ' τ' = u := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', τ', u, boolOr, flipBit_apply_self, hσi, hτi]
      · simp [σ', τ', u, boolOr, flipBit_apply_ne _ hj]
    have h_s't'_and : boolAnd σ' τ' = v := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', τ', v, boolAnd, flipBit_apply_self, hσi, hτi]
      · simp [σ', τ', v, boolAnd, flipBit_apply_ne _ hj]
    have h_st'_or : boolOr σ τ' = u' := by
      funext j; by_cases hj : j = i
      · subst hj; simp [τ', u', u, boolOr, flipBit_apply_self, hσi, hτi]
      · simp [τ', u', u, boolOr, flipBit_apply_ne _ hj]
    have h_st'_and : boolAnd σ τ' = v := by
      funext j; by_cases hj : j = i
      · subst hj; simp [τ', v, boolAnd, flipBit_apply_self, hσi, hτi]
      · simp [τ', v, boolAnd, flipBit_apply_ne _ hj]
    have h_s't_or : boolOr σ' τ = u := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', u, boolOr, flipBit_apply_self, hσi, hτi]
      · simp [σ', u, boolOr, flipBit_apply_ne _ hj]
    have h_s't_and : boolAnd σ' τ = v' := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', v', v, boolAnd, flipBit_apply_self, hσi, hτi]
      · simp [σ', v', v, boolAnd, flipBit_apply_ne _ hj]
    have h2 : f σ' * f τ' ≤ f u * f v := by rw [← h_s't'_or, ← h_s't'_and]; exact hf.2 σ' τ'
    have h3 : f σ * f τ' ≤ f u' * f v := by rw [← h_st'_or, ← h_st'_and]; exact hf.2 σ τ'
    have h4 : f σ' * f τ ≤ f u * f v' := by rw [← h_s't_or, ← h_s't_and]; exact hf.2 σ' τ
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have hdiag : f σ * f τ + ε ^ 2 * (f σ' * f τ') ≤ ε ^ 2 * (f u' * f v') + f u * f v := by
      apply ad_four (mul_nonneg (hf.1 _) (hf.1 _))
        (mul_nonneg (sq_nonneg ε) (mul_nonneg (hf.1 _) (hf.1 _)))
        (mul_nonneg (sq_nonneg ε) (mul_nonneg (hf.1 _) (hf.1 _)))
        h1
      · calc ε ^ 2 * (f σ' * f τ') ≤ 1 * (f u * f v) :=
            mul_le_mul hεsq h2 (mul_nonneg (hf.1 _) (hf.1 _)) zero_le_one
          _ = f u * f v := one_mul _
      · have hmul : (f σ * f τ') * (f σ' * f τ) ≤ (f u' * f v) * (f u * f v') :=
          mul_le_mul h3 h4 (mul_nonneg (hf.1 _) (hf.1 _)) (mul_nonneg (hf.1 _) (hf.1 _))
        nlinarith [sq_nonneg ε]
    nlinarith
  · -- (true, false)
    have h_s't'_or : boolOr σ' τ' = u := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', τ', u, boolOr, flipBit_apply_self, hσi, hτi]
      · simp [σ', τ', u, boolOr, flipBit_apply_ne _ hj]
    have h_s't'_and : boolAnd σ' τ' = v := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', τ', v, boolAnd, flipBit_apply_self, hσi, hτi]
      · simp [σ', τ', v, boolAnd, flipBit_apply_ne _ hj]
    have h_st'_or : boolOr σ τ' = u := by
      funext j; by_cases hj : j = i
      · subst hj; simp [τ', u, boolOr, flipBit_apply_self, hσi, hτi]
      · simp [τ', u, boolOr, flipBit_apply_ne _ hj]
    have h_st'_and : boolAnd σ τ' = v' := by
      funext j; by_cases hj : j = i
      · subst hj; simp [τ', v', v, boolAnd, flipBit_apply_self, hσi, hτi]
      · simp [τ', v', v, boolAnd, flipBit_apply_ne _ hj]
    have h_s't_or : boolOr σ' τ = u' := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', u', u, boolOr, flipBit_apply_self, hσi, hτi]
      · simp [σ', u', u, boolOr, flipBit_apply_ne _ hj]
    have h_s't_and : boolAnd σ' τ = v := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', v, boolAnd, flipBit_apply_self, hσi, hτi]
      · simp [σ', v, boolAnd, flipBit_apply_ne _ hj]
    have h2 : f σ' * f τ' ≤ f u * f v := by rw [← h_s't'_or, ← h_s't'_and]; exact hf.2 σ' τ'
    have h3 : f σ * f τ' ≤ f u * f v' := by rw [← h_st'_or, ← h_st'_and]; exact hf.2 σ τ'
    have h4 : f σ' * f τ ≤ f u' * f v := by rw [← h_s't_or, ← h_s't_and]; exact hf.2 σ' τ
    have hεsq : ε ^ 2 ≤ 1 := by nlinarith
    have hdiag : f σ * f τ + ε ^ 2 * (f σ' * f τ') ≤ ε ^ 2 * (f u' * f v') + f u * f v := by
      apply ad_four (mul_nonneg (hf.1 _) (hf.1 _))
        (mul_nonneg (sq_nonneg ε) (mul_nonneg (hf.1 _) (hf.1 _)))
        (mul_nonneg (sq_nonneg ε) (mul_nonneg (hf.1 _) (hf.1 _)))
        h1
      · calc ε ^ 2 * (f σ' * f τ') ≤ 1 * (f u * f v) :=
            mul_le_mul hεsq h2 (mul_nonneg (hf.1 _) (hf.1 _)) zero_le_one
          _ = f u * f v := one_mul _
      · have hmul : (f σ * f τ') * (f σ' * f τ) ≤ (f u * f v') * (f u' * f v) :=
          mul_le_mul h3 h4 (mul_nonneg (hf.1 _) (hf.1 _)) (mul_nonneg (hf.1 _) (hf.1 _))
        nlinarith [sq_nonneg ε]
    nlinarith
  · -- (true, true)
    have h_s't'_or : boolOr σ' τ' = u' := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', τ', u', u, boolOr, flipBit_apply_self, hσi, hτi]
      · simp [σ', τ', u', u, boolOr, flipBit_apply_ne _ hj]
    have h_s't'_and : boolAnd σ' τ' = v' := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', τ', v', v, boolAnd, flipBit_apply_self, hσi, hτi]
      · simp [σ', τ', v', v, boolAnd, flipBit_apply_ne _ hj]
    have h_st'_or : boolOr σ τ' = u := by
      funext j; by_cases hj : j = i
      · subst hj; simp [τ', u, boolOr, flipBit_apply_self, hσi, hτi]
      · simp [τ', u, boolOr, flipBit_apply_ne _ hj]
    have h_st'_and : boolAnd σ τ' = v' := by
      funext j; by_cases hj : j = i
      · subst hj; simp [τ', v', v, boolAnd, flipBit_apply_self, hσi, hτi]
      · simp [τ', v', v, boolAnd, flipBit_apply_ne _ hj]
    have h_s't_or : boolOr σ' τ = u := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', u, boolOr, flipBit_apply_self, hσi, hτi]
      · simp [σ', u, boolOr, flipBit_apply_ne _ hj]
    have h_s't_and : boolAnd σ' τ = v' := by
      funext j; by_cases hj : j = i
      · subst hj; simp [σ', v', v, boolAnd, flipBit_apply_self, hσi, hτi]
      · simp [σ', v', v, boolAnd, flipBit_apply_ne _ hj]
    have h2 : f σ' * f τ' ≤ f u' * f v' := by rw [← h_s't'_or, ← h_s't'_and]; exact hf.2 σ' τ'
    have h3 : f σ * f τ' ≤ f u * f v' := by rw [← h_st'_or, ← h_st'_and]; exact hf.2 σ τ'
    have h4 : f σ' * f τ ≤ f u * f v' := by rw [← h_s't_or, ← h_s't_and]; exact hf.2 σ' τ
    have hcross : f σ * f τ' + f σ' * f τ ≤ f u' * f v + f u * f v' := by
      apply ad_four (mul_nonneg (hf.1 _) (hf.1 _)) (mul_nonneg (hf.1 _) (hf.1 _))
        (mul_nonneg (hf.1 _) (hf.1 _)) h3 h4
      have hmul : (f σ * f τ) * (f σ' * f τ') ≤ (f u * f v) * (f u' * f v') :=
        mul_le_mul h1 h2 (mul_nonneg (hf.1 _) (hf.1 _)) (mul_nonneg (hf.1 _) (hf.1 _))
      nlinarith
    nlinarith [mul_nonneg hε0 hε0]

private def prodStepX {N : ℕ} (ε : ℝ) : (n : ℕ) → n ≤ N → ((Fin N → Bool) → ℝ) → ((Fin N → Bool) → ℝ)
  | 0, _, f => f
  | n + 1, hn, f => stepX ε ⟨n, by omega⟩ (prodStepX ε n (by omega) f)

private theorem prodStepX_preserves_LSM {N : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (n : ℕ) (hn : n ≤ N) {f : (Fin N → Bool) → ℝ} (hf : LSM f) :
    LSM (prodStepX ε n hn f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact stepX_preserves_LSM hε0 hε1 ⟨n, by omega⟩ (ih (by omega))

private def hammingDist {N : ℕ} (σ τ : Fin N → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => σ i ≠ τ i)).card

private theorem hammingDist_symm {N : ℕ} (σ τ : Fin N → Bool) :
    hammingDist σ τ = hammingDist τ σ := by
  unfold hammingDist; congr 1; ext i; simp [ne_comm]

private theorem hammingDist_eq_zero {N : ℕ} (σ τ : Fin N → Bool) :
    hammingDist σ τ = 0 ↔ σ = τ := by
  unfold hammingDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i; by_contra hne; exact h (Finset.mem_univ i) hne
  · intro h i _; subst h; simp

private theorem prodStepX_formula {N : ℕ} (ε : ℝ) (n : ℕ) (hn : n ≤ N)
    (f : (Fin N → Bool) → ℝ) (σ : Fin N → Bool) :
    prodStepX ε n hn f σ =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin N → Bool => ∀ j : Fin N, n ≤ j.val → τ j = σ j),
        ε ^ (Finset.univ.filter (fun j : Fin N => j.val < n ∧ σ j ≠ τ j)).card * f τ := by
  induction n generalizing σ with
  | zero =>
    have hset : Finset.univ.filter (fun τ : Fin N → Bool => ∀ j : Fin N, 0 ≤ j.val → τ j = σ j) = {σ} := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => funext (fun j => h j (Nat.zero_le _)), fun h j _ => h ▸ rfl⟩
    rw [hset, Finset.sum_singleton]
    have hcard : (Finset.univ.filter (fun j : Fin N => j.val < 0 ∧ σ j ≠ σ j)).card = 0 := by simp
    rw [hcard, pow_zero, one_mul]; rfl
  | succ n ih =>
    let idx : Fin N := ⟨n, by omega⟩
    let S := Finset.univ.filter (fun τ : Fin N → Bool => ∀ j : Fin N, n + 1 ≤ j.val → τ j = σ j)
    let S0 := Finset.univ.filter (fun τ : Fin N → Bool => ∀ j : Fin N, n ≤ j.val → τ j = σ j)
    let S1 := Finset.univ.filter (fun τ : Fin N → Bool => ∀ j : Fin N, n ≤ j.val → τ j = flipBit σ idx j)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro τ h0 h1
      have h0' := (Finset.mem_filter.mp h0).2 idx (le_refl _)
      have h1' := (Finset.mem_filter.mp h1).2 idx (le_refl _)
      rw [flipBit_apply_self] at h1'
      rw [h0'] at h1'
      cases h : σ idx <;> rw [h] at h1' <;> simp at h1'
    have hunion : S = S0 ∪ S1 := by
      ext τ
      simp only [S, S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        by_cases hτ : τ idx = σ idx
        · left; intro j hj
          by_cases hjn : j.val = n
          · have hjeq : j = idx := Fin.ext hjn; subst hjeq; exact hτ
          · exact h j (by omega)
        · right; intro j hj
          by_cases hjn : j.val = n
          · have hjeq : j = idx := Fin.ext hjn; subst hjeq
            rw [flipBit_apply_self]; cases h1 : σ idx <;> cases h2 : τ idx <;> rw [h1, h2] at hτ <;> simp at hτ ⊢
          · have hne : j ≠ idx := fun heq => hjn (congrArg Fin.val heq)
            rw [flipBit_apply_ne σ hne]; exact h j (by omega)
      · rintro (h | h) j hj
        · exact h j (by omega)
        · have hne : j ≠ idx := fun heq => by have := congrArg Fin.val heq; simp [idx] at this; omega
          rw [← flipBit_apply_ne σ hne]; exact h j (by omega)
    change stepX ε idx (prodStepX ε n (by omega) f) σ = _
    unfold stepX
    rw [ih (by omega) σ, ih (by omega) (flipBit σ idx)]
    change (∑ τ ∈ S0, _) + ε * (∑ τ ∈ S1, _) = ∑ τ ∈ S, _
    rw [hunion, Finset.sum_union hdisj, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro τ hτ
      have hτidx : τ idx = σ idx := (Finset.mem_filter.mp hτ).2 idx (le_refl _)
      congr 3
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hne⟩; exact ⟨by omega, hne⟩
      · rintro ⟨hlt, hne⟩
        refine ⟨?_, hne⟩
        by_contra hge
        have hjeq : j = idx := Fin.ext (by dsimp only [idx]; omega)
        subst hjeq; exact hne hτidx.symm
    · apply Finset.sum_congr rfl; intro τ hτ
      have hτidx : τ idx = !(σ idx) := by
        have := (Finset.mem_filter.mp hτ).2 idx (le_refl _)
        rwa [flipBit_apply_self] at this
      have hset_eq : Finset.univ.filter (fun j : Fin N => j.val < n + 1 ∧ σ j ≠ τ j) =
          insert idx (Finset.univ.filter (fun j : Fin N => j.val < n ∧ flipBit σ idx j ≠ τ j)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hji : j = idx
        · subst hji; simp [idx, hτidx]
        · have hne : j.val ≠ n := fun hv => hji (Fin.ext hv)
          rw [flipBit_apply_ne σ hji]
          simp only [hji, false_or]
          constructor <;> rintro ⟨hlt, h2⟩ <;> exact ⟨by omega, h2⟩
      have hnot : idx ∉ Finset.univ.filter (fun j : Fin N => j.val < n ∧ flipBit σ idx j ≠ τ j) := by
        simp [idx]
      rw [hset_eq, Finset.card_insert_of_notMem hnot, pow_succ]
      ring

private def Umat (m : ℕ) (ε : ℝ) (σ τ : Fin (side m) → Bool) : ℝ :=
  Real.exp ((ε / 2) * diagEnergy m σ) * ε ^ hammingDist σ τ * Real.exp ((ε / 2) * diagEnergy m τ)

private def Uop (m : ℕ) (ε : ℝ) (f : (Fin (side m) → Bool) → ℝ) : (Fin (side m) → Bool) → ℝ :=
  fun σ => ∑ τ : Fin (side m) → Bool, Umat m ε σ τ * f τ

private theorem Uop_eq_comp (m : ℕ) (ε : ℝ) (f : (Fin (side m) → Bool) → ℝ) :
    Uop m ε f = diagExp m (ε / 2) (prodStepX ε (side m) (le_refl _) (diagExp m (ε / 2) f)) := by
  funext σ
  unfold Uop Umat diagExp
  rw [prodStepX_formula ε (side m) (le_refl _) (fun τ => Real.exp ((ε / 2) * diagEnergy m τ) * f τ) σ]
  have hall : Finset.univ.filter (fun τ : Fin (side m) → Bool => ∀ j : Fin (side m), side m ≤ j.val → τ j = σ j) =
      Finset.univ := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro j hj; exact absurd hj (not_le_of_gt j.isLt)
  rw [hall, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro τ _
  have hd : (Finset.univ.filter (fun j : Fin (side m) => j.val < side m ∧ σ j ≠ τ j)).card = hammingDist σ τ := by
    unfold hammingDist; congr 1; ext j; simp
  rw [hd]; ring

private theorem Uop_preserves_LSM (m : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {f : (Fin (side m) → Bool) → ℝ} (hf : LSM f) : LSM (Uop m ε f) := by
  rw [Uop_eq_comp]
  exact diagExp_preserves_LSM m (by linarith)
    (prodStepX_preserves_LSM hε0 hε1 (side m) (le_refl _) (diagExp_preserves_LSM m (by linarith) hf))

private theorem Umat_symm (m : ℕ) (ε : ℝ) (σ τ : Fin (side m) → Bool) :
    Umat m ε σ τ = Umat m ε τ σ := by
  unfold Umat; rw [hammingDist_symm]; ring

private theorem Umat_pos (m : ℕ) {ε : ℝ} (hε : 0 < ε) (σ τ : Fin (side m) → Bool) :
    0 < Umat m ε σ τ := by
  unfold Umat; positivity

private def Hmat (m : ℕ) (σ τ : Fin (side m) → Bool) : ℝ :=
  if σ = τ then diagEnergy m σ
  else if hammingDist σ τ = 1 then 1 else 0

private theorem Hspin_eq_Hmat (m : ℕ) (u : (Fin (side m) → Bool) → ℝ) (σ : Fin (side m) → Bool) :
    Hspin m u σ = ∑ τ : Fin (side m) → Bool, Hmat m σ τ * u τ := by
  let N := side m
  unfold Hspin
  have hsplit : ∑ τ : Fin N → Bool, Hmat m σ τ * u τ =
      Hmat m σ σ * u σ + ∑ τ ∈ Finset.univ.erase σ, Hmat m σ τ * u τ :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ σ)).symm
  rw [hsplit]
  have hdiag : Hmat m σ σ = ∑ j : Fin N, spin (σ j) * spin (σ (nextFin (side_pos m) j)) := by
    simp [Hmat, diagEnergy]; rfl
  rw [hdiag]
  congr 1
  have h1 : Finset.univ.filter (fun τ : Fin N → Bool => hammingDist σ τ = 1) =
      Finset.univ.image (fun j : Fin N => flipBit σ j) := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h1
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
      refine ⟨j, ?_⟩
      funext i
      by_cases hij : i = j
      · subst hij
        have hmem : i ∈ Finset.univ.filter (fun k : Fin N => σ k ≠ τ k) := by
          rw [hj]; exact Finset.mem_singleton_self i
        have hne : σ i ≠ τ i := (Finset.mem_filter.mp hmem).2
        rw [flipBit_apply_self]
        cases h1' : σ i <;> cases h2' : τ i <;> rw [h1', h2'] at hne <;> simp at hne ⊢
      · rw [flipBit_apply_ne σ hij]
        by_contra hne
        have hmem : i ∈ Finset.univ.filter (fun k : Fin N => σ k ≠ τ k) := by simp [hne]
        rw [hj, Finset.mem_singleton] at hmem
        exact hij hmem
    · rintro ⟨j, rfl⟩
      unfold hammingDist
      have hset : Finset.univ.filter (fun i : Fin N => σ i ≠ flipBit σ j i) = {j} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hij : i = j
        · subst hij; simp [flipBit_apply_self]
        · simp [hij, flipBit_apply_ne σ hij]
      rw [hset, Finset.card_singleton]
  have hinj : Function.Injective (fun j : Fin N => flipBit σ j) := by
    intro j₁ j₂ h
    by_contra hne
    have hval := congrFun h j₁
    dsimp only at hval
    rw [flipBit_apply_self, flipBit_apply_ne σ hne] at hval
    cases h0 : σ j₁ <;> rw [h0] at hval <;> simp at hval
  have hsum_er : ∑ τ ∈ Finset.univ.erase σ, Hmat m σ τ * u τ =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin N → Bool => hammingDist σ τ = 1), u τ := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase σ)
      (fun τ : Fin N → Bool => hammingDist σ τ = 1)]
    have hzero : ∑ τ ∈ (Finset.univ.erase σ).filter (fun τ : Fin N → Bool => ¬ hammingDist σ τ = 1),
        Hmat m σ τ * u τ = 0 := by
      apply Finset.sum_eq_zero; intro τ hτ
      have hne : τ ≠ σ := (Finset.mem_erase.mp (Finset.mem_filter.mp hτ).1).1
      have hd1 : ¬ hammingDist σ τ = 1 := (Finset.mem_filter.mp hτ).2
      simp [Hmat, hne.symm, hd1]
    rw [hzero, add_zero]
    have hfilt : (Finset.univ.erase σ).filter (fun τ : Fin N → Bool => hammingDist σ τ = 1) =
        Finset.univ.filter (fun τ : Fin N → Bool => hammingDist σ τ = 1) := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      constructor
      · exact fun h => h.2
      · intro hd1
        refine ⟨?_, hd1⟩
        intro heq; rw [heq, (hammingDist_eq_zero σ σ).mpr rfl] at hd1; omega
    rw [hfilt]
    apply Finset.sum_congr rfl; intro τ hτ
    have hd1 : hammingDist σ τ = 1 := (Finset.mem_filter.mp hτ).2
    have hne : σ ≠ τ := fun heq => by rw [heq, (hammingDist_eq_zero τ τ).mpr rfl] at hd1; omega
    simp [Hmat, hne, hd1]
  rw [hsum_er, h1, Finset.sum_image (fun x _ y _ hxy => hinj hxy)]

private theorem hasDerivAt_Umat_zero (m : ℕ) (σ τ : Fin (side m) → Bool) :
    HasDerivAt (fun ε => Umat m ε σ τ) (Hmat m σ τ) 0 := by
  unfold Umat Hmat
  by_cases hst : σ = τ
  · subst hst
    simp only [ite_true, (hammingDist_eq_zero σ σ).mpr rfl, pow_zero, mul_one]
    have heq : (fun ε : ℝ => Real.exp ((ε / 2) * diagEnergy m σ) * Real.exp ((ε / 2) * diagEnergy m σ)) =
        (fun ε : ℝ => Real.exp (ε * diagEnergy m σ)) := by
      funext ε; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    have h1 : HasDerivAt (fun ε : ℝ => ε * diagEnergy m σ) (diagEnergy m σ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (diagEnergy m σ)
    simpa using h1.exp
  · rw [if_neg hst]
    have hd_pos : 0 < hammingDist σ τ :=
      Nat.pos_of_ne_zero (fun h => hst ((hammingDist_eq_zero σ τ).mp h))
    have hexp_d : ∀ a : ℝ, HasDerivAt (fun ε : ℝ => Real.exp ((ε / 2) * a)) ((1 / 2) * a) 0 := by
      intro a
      have h1 : HasDerivAt (fun ε : ℝ => (ε / 2) * a) ((1 / 2) * a) 0 :=
        ((hasDerivAt_id (0 : ℝ)).div_const 2).mul_const a
      simpa using h1.exp
    by_cases hd1 : hammingDist σ τ = 1
    · rw [if_pos hd1, hd1]
      simp only [pow_one]
      have ha := hexp_d (diagEnergy m σ)
      have hb := hexp_d (diagEnergy m τ)
      have hprod := (ha.fun_mul (hasDerivAt_id (0 : ℝ))).fun_mul hb
      simpa using hprod
    · rw [if_neg hd1]
      have hd2 : 2 ≤ hammingDist σ τ := by omega
      have ha := hexp_d (diagEnergy m σ)
      have hb := hexp_d (diagEnergy m τ)
      have hpow : HasDerivAt (fun ε : ℝ => ε ^ hammingDist σ τ) 0 0 := by
        have hp := hasDerivAt_pow (hammingDist σ τ) (0 : ℝ)
        have hz : (0 : ℝ) ^ (hammingDist σ τ - 1) = 0 := zero_pow (by omega)
        rw [hz, mul_zero] at hp
        exact hp
      have hprod := (ha.fun_mul hpow).fun_mul hb
      have hz0 : (0 : ℝ) ^ hammingDist σ τ = 0 := zero_pow (by omega)
      simpa [hz0] using hprod

private theorem perron_pos_symm {N : ℕ}
    (M : (Fin N → Bool) → (Fin N → Bool) → ℝ)
    (hMsymm : ∀ σ τ, M σ τ = M τ σ)
    (hMpos : ∀ σ τ, 0 < M σ τ)
    (hMlsm : ∀ f, LSM f → LSM (fun σ => ∑ τ, M σ τ * f τ)) :
    ∃ u : (Fin N → Bool) → ℝ, spinInner u u = 1 ∧ LSM u ∧
      ∀ v : (Fin N → Bool) → ℝ,
        spinInner v (fun σ => ∑ τ, M σ τ * v τ) ≤
          spinInner u (fun σ => ∑ τ, M σ τ * u τ) * spinInner v v := by
  let T : ((Fin N → Bool) → ℝ) → ((Fin N → Bool) → ℝ) := fun f σ => ∑ τ, M σ τ * f τ
  have hT_add : ∀ u v, T (u + v) = T u + T v := by
    intro u v; funext σ; simp [T, mul_add, Finset.sum_add_distrib]
  have hT_smul : ∀ (c : ℝ) u, T (c • u) = c • T u := by
    intro c u; funext σ; simp only [T, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro τ _; ring
  have hT_symm : ∀ u v, spinInner u (T v) = spinInner (T u) v := by
    intro u v
    unfold spinInner T
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro τ _
    apply Finset.sum_congr rfl; intro σ _
    rw [hMsymm σ τ]; ring
  let S : Set ((Fin N → Bool) → ℝ) := {v | spinInner v v = 1}
  have hS_compact : IsCompact S := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    constructor
    · have hcont : Continuous (fun v : (Fin N → Bool) → ℝ => spinInner v v) := by
        unfold spinInner; fun_prop
      exact isClosed_eq hcont continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun v hv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro σ
      have hle : v σ * v σ ≤ spinInner v v :=
        Finset.single_le_sum (fun τ _ => mul_self_nonneg (v τ)) (Finset.mem_univ σ)
      have hv1 : spinInner v v = 1 := hv
      have hsq : |v σ| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (v σ)]
  have hS_ne : S.Nonempty := by
    let e0 : (Fin N → Bool) → ℝ := fun σ => if σ = (fun _ => true) then 1 else 0
    refine ⟨e0, ?_⟩
    change spinInner e0 e0 = 1
    simp [spinInner, e0]
  have hR_cont : Continuous (fun v : (Fin N → Bool) → ℝ => spinInner v (T v)) := by
    unfold spinInner T; fun_prop
  obtain ⟨u0, hu0S, hu0_max⟩ := hS_compact.exists_isMaxOn hS_ne hR_cont.continuousOn
  let μ := spinInner u0 (T u0)
  have hrayleigh : ∀ v, spinInner v (T v) ≤ μ * spinInner v v := by
    intro v
    by_cases hv : spinInner v v = 0
    · have hv0 : v = 0 := by
        funext σ
        by_contra hne
        have hpos : 0 < v σ * v σ := mul_self_pos.mpr hne
        have hsum : 0 < spinInner v v :=
          Finset.sum_pos' (fun τ _ => mul_self_nonneg _) ⟨σ, Finset.mem_univ _, hpos⟩
        linarith
      subst hv0; simp [spinInner, T]
    · have hvpos : 0 < spinInner v v := lt_of_le_of_ne (spinInner_self_nonneg v) (Ne.symm hv)
      let c := (Real.sqrt (spinInner v v))⁻¹
      have hcpos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hvpos)
      have hcvS : c • v ∈ S := by
        change spinInner (c • v) (c • v) = 1
        rw [spinInner_smul_left, spinInner_smul_right]
        dsimp only [c]
        have hsq : Real.sqrt (spinInner v v) * Real.sqrt (spinInner v v) = spinInner v v :=
          Real.mul_self_sqrt hvpos.le
        have hne : Real.sqrt (spinInner v v) ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
        field_simp [hne]; linarith
      have hmax : spinInner (c • v) (T (c • v)) ≤ μ := hu0_max hcvS
      rw [hT_smul, spinInner_smul_left, spinInner_smul_right] at hmax
      have hc2 : c * c * spinInner v v = 1 := by
        dsimp only [c]
        have hsq : Real.sqrt (spinInner v v) * Real.sqrt (spinInner v v) = spinInner v v :=
          Real.mul_self_sqrt hvpos.le
        have hne : Real.sqrt (spinInner v v) ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
        field_simp [hne]; linarith
      have hmul : c * c * spinInner v (T v) ≤ c * c * (μ * spinInner v v) := by
        calc c * c * spinInner v (T v) = c * (c * spinInner v (T v)) := by ring
          _ ≤ μ := hmax
          _ = μ * (c * c * spinInner v v) := by rw [hc2, mul_one]
          _ = c * c * (μ * spinInner v v) := by ring
      exact le_of_mul_le_mul_left hmul (mul_pos hcpos hcpos)
  -- Eigenvalue characterization from Rayleigh maximizer
  have heig_of_eq : ∀ v, spinInner v (T v) = μ * spinInner v v → T v = μ • v := by
    intro v hveq
    let r := μ • v - T v
    have hQ : ∀ w, 0 ≤ μ * spinInner w w - spinInner w (T w) := fun w => by linarith [hrayleigh w]
    have hrr : spinInner r r = 0 := by
      by_contra hne
      have hrpos : 0 < spinInner r r := lt_of_le_of_ne (spinInner_self_nonneg r) (Ne.symm hne)
      let c := μ * spinInner r r - spinInner r (T r)
      have hquad : ∀ t : ℝ, 0 ≤ 2 * t * spinInner r r + t ^ 2 * c := by
        intro t
        have h := hQ (v + t • r)
        have hlin : spinInner v r = 0 := by
          have h1 : spinInner v r = μ * spinInner v v - spinInner v (T v) := by
            dsimp only [r]; rw [spinInner_sub_right, spinInner_smul_right]
          linarith
        have h1 : spinInner (v + t • r) (v + t • r) =
            spinInner v v + 2 * t * spinInner v r + t ^ 2 * spinInner r r := by
          rw [spinInner_add_left, spinInner_add_right, spinInner_add_right, spinInner_smul_left,
            spinInner_smul_right, spinInner_smul_left, spinInner_smul_right, spinInner_comm r v]; ring
        have h2 : spinInner (v + t • r) (T (v + t • r)) =
            spinInner v (T v) + 2 * t * spinInner r (T v) + t ^ 2 * spinInner r (T r) := by
          rw [hT_add, hT_smul, spinInner_add_left, spinInner_add_right, spinInner_add_right,
            spinInner_smul_left, spinInner_smul_right, spinInner_smul_left, spinInner_smul_right,
            hT_symm v r, spinInner_comm (T v) r]; ring
        have hcross : μ * spinInner v r - spinInner r (T v) = spinInner r r := by
          have h1' : spinInner r r = μ * spinInner r v - spinInner r (T v) := by
            dsimp only [r]; rw [spinInner_sub_right, spinInner_smul_right]
          rw [h1', spinInner_comm r v]
        rw [h1, h2] at h
        have hstep : 2 * t * spinInner r r + t ^ 2 * c =
            μ * (spinInner v v + 2 * t * spinInner v r + t ^ 2 * spinInner r r) -
              (spinInner v (T v) + 2 * t * spinInner r (T v) + t ^ 2 * spinInner r (T r)) := by
          dsimp only [c]; linear_combination hveq - 2 * t * hcross
        linarith
      have hc_nonneg : 0 ≤ c := hQ r
      let t := -(spinInner r r) / (c + 1)
      have hval := hquad t
      have hden : 0 < c + 1 := by linarith
      have ht : t * (c + 1) = -spinInner r r := div_mul_cancel₀ _ hden.ne'
      have hmul : (2 * t * spinInner r r + t ^ 2 * c) * (c + 1) ^ 2 =
          -(spinInner r r) ^ 2 * (c + 2) := by
        linear_combination (2 * spinInner r r * (c + 1) + c * (t * (c + 1) - spinInner r r)) * ht
      nlinarith [sq_pos_of_pos hden]
    funext σ
    have hr0 : r σ = 0 := by
      by_contra hne
      have hsum : 0 < spinInner r r :=
        Finset.sum_pos' (fun τ _ => mul_self_nonneg _) ⟨σ, Finset.mem_univ _, mul_self_pos.mpr hne⟩
      linarith
    simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr0
    exact (sub_eq_zero.mp hr0).symm
  -- Take v0 = |u0|: strictly positive Perron eigenvector!
  let v0 : (Fin N → Bool) → ℝ := fun σ => |u0 σ|
  have hv0_norm : spinInner v0 v0 = 1 := by
    have h1 : spinInner v0 v0 = spinInner u0 u0 := by
      unfold spinInner v0; apply Finset.sum_congr rfl; intro σ _; rw [← sq, ← sq, sq_abs]
    rw [h1]; exact hu0S
  have hv0_eig : T v0 = μ • v0 := by
    apply heig_of_eq v0
    apply le_antisymm (hrayleigh v0)
    rw [hv0_norm, mul_one]
    have hge : spinInner u0 (T u0) ≤ spinInner v0 (T v0) := by
      unfold spinInner T v0
      apply Finset.sum_le_sum; intro σ _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_le_sum; intro τ _
      calc u0 σ * (M σ τ * u0 τ) ≤ |u0 σ * (M σ τ * u0 τ)| := le_abs_self _
        _ = |u0 σ| * (|M σ τ| * |u0 τ|) := by rw [abs_mul, abs_mul]
        _ = |u0 σ| * (M σ τ * |u0 τ|) := by rw [abs_of_pos (hMpos σ τ)]
    exact hge
  have hv0_ne : ∃ σ₀, 0 < v0 σ₀ := by
    by_contra h
    have hall : ∀ σ, v0 σ = 0 := fun σ => le_antisymm (not_lt.mp (fun hp => h ⟨σ, hp⟩)) (abs_nonneg _)
    have hz : spinInner v0 v0 = 0 := by unfold spinInner; simp [hall]
    linarith [hv0_norm]
  obtain ⟨σ₀, hσ₀⟩ := hv0_ne
  have hTv0_pos : ∀ σ, 0 < T v0 σ := by
    intro σ
    exact Finset.sum_pos' (fun τ _ => mul_nonneg (hMpos σ τ).le (abs_nonneg _))
      ⟨σ₀, Finset.mem_univ _, mul_pos (hMpos σ σ₀) hσ₀⟩
  have hμ_pos : 0 < μ := by
    have h1 := congrFun hv0_eig σ₀
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have hpos := hTv0_pos σ₀
    rw [h1] at hpos
    exact pos_of_mul_pos_left hpos hσ₀.le
  have hv0_pos : ∀ σ, 0 < v0 σ := by
    intro σ
    have h1 := congrFun hv0_eig σ
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have hpos := hTv0_pos σ
    rw [h1] at hpos
    exact pos_of_mul_pos_right hpos hμ_pos.le
  -- Lagrange identity for T: 2 (μ^2 ‖v‖^2 - ‖T v‖^2) = ∑_{x, y, z} M x y v0 y M x z v0 z (v y/v0 y - v z/v0 z)^2
  have hlagrange : ∀ v : (Fin N → Bool) → ℝ,
      2 * (μ ^ 2 * spinInner v v - spinInner (T v) (T v)) =
        ∑ x, ∑ y, ∑ z, M x y * v0 y * (M x z * v0 z) * (v y / v0 y - v z / v0 z) ^ 2 := by
    intro v
    have hinner : ∀ x,
        ∑ y, ∑ z, M x y * v0 y * (M x z * v0 z) * (v y / v0 y - v z / v0 z) ^ 2 =
          2 * (μ * v0 x * ∑ y, M x y * (v y ^ 2 / v0 y)) - 2 * (T v x) ^ 2 := by
      intro x
      have hexp : ∀ y z,
          M x y * v0 y * (M x z * v0 z) * (v y / v0 y - v z / v0 z) ^ 2 =
            (M x z * v0 z) * (M x y * (v y ^ 2 / v0 y)) +
            (M x y * v0 y) * (M x z * (v z ^ 2 / v0 z)) -
            2 * (M x y * v y) * (M x z * v z) := by
        intro y z
        have hy : v0 y ≠ 0 := (hv0_pos y).ne'
        have hz : v0 z ≠ 0 := (hv0_pos z).ne'
        field_simp [hy, hz]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hTv0x : ∑ y, M x y * v0 y = μ * v0 x := by
        have := congrFun hv0_eig x; simpa [T] using this
      have hs1 : ∑ y, ∑ z, (M x z * v0 z) * (M x y * (v y ^ 2 / v0 y)) =
          (μ * v0 x) * ∑ y, M x y * (v y ^ 2 / v0 y) := by
        simp_rw [← Finset.sum_mul, hTv0x, ← Finset.mul_sum]
      have hs2 : ∑ y, ∑ z, (M x y * v0 y) * (M x z * (v z ^ 2 / v0 z)) =
          (μ * v0 x) * ∑ z, M x z * (v z ^ 2 / v0 z) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hTv0x]
      have hs3 : ∑ y, ∑ z, 2 * (M x y * v y) * (M x z * v z) = 2 * (T v x) ^ 2 := by
        have hpull : ∀ y, ∑ z, 2 * (M x y * v y) * (M x z * v z) =
            2 * (M x y * v y) * ∑ z, M x z * v z := fun y => by rw [Finset.mul_sum]
        simp_rw [hpull, ← Finset.sum_mul, ← Finset.mul_sum]
        unfold T; ring
      rw [hs1, hs2, hs3]; ring
    simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum1 : ∑ x, μ * v0 x * ∑ y, M x y * (v y ^ 2 / v0 y) = μ ^ 2 * spinInner v v := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcol : ∀ y, ∑ x, μ * v0 x * (M x y * (v y ^ 2 / v0 y)) = μ ^ 2 * (v y * v y) := by
        intro y
        have h1 : ∀ x, μ * v0 x * (M x y * (v y ^ 2 / v0 y)) =
            (M y x * v0 x) * (μ * (v y ^ 2 / v0 y)) := fun x => by rw [hMsymm x y]; ring
        simp_rw [h1, ← Finset.sum_mul]
        have hTv0y : ∑ x, M y x * v0 x = μ * v0 y := by
          have := congrFun hv0_eig y; simpa [T] using this
        rw [hTv0y]
        have hy : v0 y ≠ 0 := (hv0_pos y).ne'
        field_simp [hy]
      simp_rw [hcol, ← Finset.mul_sum]; rfl
    have hsum2 : ∑ x, (T v x) ^ 2 = spinInner (T v) (T v) := by
      unfold spinInner; apply Finset.sum_congr rfl; intro x _; ring
    rw [hsum1, hsum2]; ring
  -- Power iteration (T / μ)^n (1) → c • v0 proves v0 ∈ LSM
  have hcontract : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ w : (Fin N → Bool) → ℝ, spinInner w v0 = 0 →
        spinInner (T w) (T w) ≤ ρ * μ ^ 2 * spinInner w w := by
    let K : Set ((Fin N → Bool) → ℝ) := {w | spinInner w w = 1 ∧ spinInner w v0 = 0}
    by_cases hKne : K.Nonempty
    · have hK_compact : IsCompact K := by
        have hclosed : IsClosed {w : (Fin N → Bool) → ℝ | spinInner w v0 = 0} := by
          have hcont : Continuous (fun w : (Fin N → Bool) → ℝ => spinInner w v0) := by
            unfold spinInner; fun_prop
          exact isClosed_eq hcont continuous_const
        exact hS_compact.inter_right hclosed
      have hnorm_cont : Continuous (fun w : (Fin N → Bool) → ℝ => spinInner (T w) (T w)) := by
        unfold spinInner T; fun_prop
      obtain ⟨w0, hw0K, hw0_max⟩ := hK_compact.exists_isMaxOn hKne hnorm_cont.continuousOn
      have hlt : spinInner (T w0) (T w0) < μ ^ 2 := by
        have hlag := hlagrange w0
        rw [hw0K.1, mul_one] at hlag
        have hpos_sum : 0 < ∑ x, ∑ y, ∑ z,
            M x y * v0 y * (M x z * v0 z) * (w0 y / v0 y - w0 z / v0 z) ^ 2 := by
          by_contra hle
          have hnonneg : 0 ≤ ∑ x, ∑ y, ∑ z,
              M x y * v0 y * (M x z * v0 z) * (w0 y / v0 y - w0 z / v0 z) ^ 2 :=
            Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => Finset.sum_nonneg (fun z _ =>
              mul_nonneg (mul_nonneg (mul_nonneg (hMpos x y).le (hv0_pos y).le)
                (mul_nonneg (hMpos x z).le (hv0_pos z).le)) (sq_nonneg _))))
          have hzero := le_antisymm (not_lt.mp hle) hnonneg
          have hterm0 : ∀ y z, w0 y / v0 y = w0 z / v0 z := by
            intro y z
            have h1 := Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
              Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun b _ =>
                mul_nonneg (mul_nonneg (mul_nonneg (hMpos x a).le (hv0_pos a).le)
                  (mul_nonneg (hMpos x b).le (hv0_pos b).le)) (sq_nonneg _)))) |>.mp hzero σ₀ (Finset.mem_univ _)
            have h2 := Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
              Finset.sum_nonneg (fun b _ =>
                mul_nonneg (mul_nonneg (mul_nonneg (hMpos σ₀ a).le (hv0_pos a).le)
                  (mul_nonneg (hMpos σ₀ b).le (hv0_pos b).le)) (sq_nonneg _))) |>.mp h1 y (Finset.mem_univ _)
            have h3 := Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
              mul_nonneg (mul_nonneg (mul_nonneg (hMpos σ₀ y).le (hv0_pos y).le)
                (mul_nonneg (hMpos σ₀ b).le (hv0_pos b).le)) (sq_nonneg _)) |>.mp h2 z (Finset.mem_univ _)
            have hcoeff : 0 < M σ₀ y * v0 y * (M σ₀ z * v0 z) :=
              mul_pos (mul_pos (hMpos σ₀ y) (hv0_pos y)) (mul_pos (hMpos σ₀ z) (hv0_pos z))
            have hsq0 : (w0 y / v0 y - w0 z / v0 z) ^ 2 = 0 :=
              (mul_eq_zero.mp h3).resolve_left hcoeff.ne'
            exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          let c := w0 σ₀ / v0 σ₀
          have hw0_eq : w0 = c • v0 := by
            funext y
            have hy := hterm0 y σ₀
            simp only [Pi.smul_apply, smul_eq_mul, c]
            exact (div_eq_iff (hv0_pos y).ne').mp hy
          have horth := hw0K.2
          rw [hw0_eq, spinInner_smul_left, hv0_norm, mul_one] at horth
          have hnorm := hw0K.1
          rw [hw0_eq, horth, zero_smul, show spinInner (0 : (Fin N → Bool) → ℝ) 0 = 0 by simp [spinInner]] at hnorm
          norm_num at hnorm
        linarith
      refine ⟨spinInner (T w0) (T w0) / μ ^ 2, div_nonneg (spinInner_self_nonneg _) (sq_nonneg μ),
        (div_lt_one (sq_pos_of_pos hμ_pos)).mpr hlt, fun w hw => ?_⟩
      by_cases hw0 : spinInner w w = 0
      · have hweq : w = 0 := by
          funext σ; by_contra hne
          have hsum : 0 < spinInner w w :=
            Finset.sum_pos' (fun τ _ => mul_self_nonneg _) ⟨σ, Finset.mem_univ _, mul_self_pos.mpr hne⟩
          linarith
        subst hweq; simp [spinInner, T]
      · have hwpos : 0 < spinInner w w := lt_of_le_of_ne (spinInner_self_nonneg w) (Ne.symm hw0)
        let c := (Real.sqrt (spinInner w w))⁻¹
        have hcpos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hwpos)
        have hcwK : c • w ∈ K := by
          refine ⟨?_, ?_⟩
          · rw [spinInner_smul_left, spinInner_smul_right]
            dsimp only [c]
            have hsq : Real.sqrt (spinInner w w) * Real.sqrt (spinInner w w) = spinInner w w :=
              Real.mul_self_sqrt hwpos.le
            have hne : Real.sqrt (spinInner w w) ≠ 0 := (Real.sqrt_pos.mpr hwpos).ne'
            field_simp [hne]; linarith
          · rw [spinInner_smul_left, hw, mul_zero]
        have hmax : spinInner (T (c • w)) (T (c • w)) ≤ spinInner (T w0) (T w0) := hw0_max hcwK
        rw [hT_smul, spinInner_smul_left, spinInner_smul_right] at hmax
        have hc2 : c * c * spinInner w w = 1 := by
          dsimp only [c]
          have hsq : Real.sqrt (spinInner w w) * Real.sqrt (spinInner w w) = spinInner w w :=
            Real.mul_self_sqrt hwpos.le
          have hne : Real.sqrt (spinInner w w) ≠ 0 := (Real.sqrt_pos.mpr hwpos).ne'
          field_simp [hne]; linarith
        have hdiv : spinInner (T w0) (T w0) / μ ^ 2 * μ ^ 2 = spinInner (T w0) (T w0) :=
          div_mul_cancel₀ _ (sq_pos_of_pos hμ_pos).ne'
        rw [hdiv]
        have hmul : c * c * spinInner (T w) (T w) ≤ c * c * (spinInner (T w0) (T w0) * spinInner w w) := by
          calc c * c * spinInner (T w) (T w) = c * (c * spinInner (T w) (T w)) := by ring
            _ ≤ spinInner (T w0) (T w0) := hmax
            _ = spinInner (T w0) (T w0) * (c * c * spinInner w w) := by rw [hc2, mul_one]
            _ = c * c * (spinInner (T w0) (T w0) * spinInner w w) := by ring
        exact le_of_mul_le_mul_left hmul (mul_pos hcpos hcpos)
    · refine ⟨0, le_refl 0, zero_lt_one, fun w hw => ?_⟩
      by_cases hw0 : spinInner w w = 0
      · have hweq : w = 0 := by
          funext σ; by_contra hne
          have hsum : 0 < spinInner w w :=
            Finset.sum_pos' (fun τ _ => mul_self_nonneg _) ⟨σ, Finset.mem_univ _, mul_self_pos.mpr hne⟩
          linarith
        subst hweq; simp [spinInner, T]
      · exfalso; apply hKne
        have hwpos : 0 < spinInner w w := lt_of_le_of_ne (spinInner_self_nonneg w) (Ne.symm hw0)
        let c := (Real.sqrt (spinInner w w))⁻¹
        refine ⟨c • w, ?_, by rw [spinInner_smul_left, hw, mul_zero]⟩
        rw [spinInner_smul_left, spinInner_smul_right]
        dsimp only [c]
        have hsq : Real.sqrt (spinInner w w) * Real.sqrt (spinInner w w) = spinInner w w :=
          Real.mul_self_sqrt hwpos.le
        have hne : Real.sqrt (spinInner w w) ≠ 0 := (Real.sqrt_pos.mpr hwpos).ne'
        field_simp [hne]; linarith
  obtain ⟨ρ, hρ0, hρ1, hρ_bound⟩ := hcontract
  let R : ((Fin N → Bool) → ℝ) → ((Fin N → Bool) → ℝ) := fun f => μ⁻¹ • T f
  have hR_lsm : ∀ f, LSM f → LSM (R f) := fun f hf => LSM_smul (hMlsm f hf) (inv_pos.mpr hμ_pos).le
  have hR_v0 : R v0 = v0 := by
    simp only [R, hv0_eig, smul_smul, inv_mul_cancel₀ hμ_pos.ne', one_smul]
  have hR_orth : ∀ w, spinInner w v0 = 0 → spinInner (R w) v0 = 0 := by
    intro w hw
    simp only [R, spinInner_smul_left, ← hT_symm w v0, hv0_eig, spinInner_smul_right, hw, mul_zero]
  have hR_norm : ∀ w, spinInner w v0 = 0 → spinInner (R w) (R w) ≤ ρ * spinInner w w := by
    intro w hw
    simp only [R, spinInner_smul_left, spinInner_smul_right]
    have hb := hρ_bound w hw
    have hμ2 : 0 < μ ^ 2 := sq_pos_of_pos hμ_pos
    have h1 : μ⁻¹ * (μ⁻¹ * spinInner (T w) (T w)) = spinInner (T w) (T w) / μ ^ 2 := by
      field_simp [hμ_pos.ne']
    rw [h1, div_le_iff₀ hμ2]
    linarith
  let oneVec : (Fin N → Bool) → ℝ := fun _ => 1
  let c0 := spinInner oneVec v0
  have hc0_pos : 0 < c0 :=
    Finset.sum_pos' (fun σ _ => by simp [oneVec, (hv0_pos σ).le])
      ⟨σ₀, Finset.mem_univ _, by simp [oneVec, hv0_pos σ₀]⟩
  let wInit := oneVec - c0 • v0
  have hwInit_orth : spinInner wInit v0 = 0 := by
    unfold wInit c0
    rw [spinInner_comm, spinInner_sub_right, spinInner_smul_right, hv0_norm, spinInner_comm]; ring
  let seq : ℕ → (Fin N → Bool) → ℝ := fun n => R^[n] oneVec
  have hseq_lsm : ∀ n, LSM (seq n) := by
    intro n; induction n with
    | zero => exact LSM_const_one N
    | succ n ih =>
      rw [show seq (n + 1) = R (seq n) from Function.iterate_succ_apply' R n oneVec]
      exact hR_lsm _ ih
  have hseq_decomp : ∀ n, seq n = c0 • v0 + R^[n] wInit ∧
      spinInner (R^[n] wInit) v0 = 0 ∧
      spinInner (R^[n] wInit) (R^[n] wInit) ≤ ρ ^ n * spinInner wInit wInit := by
    intro n
    induction n with
    | zero =>
      refine ⟨by funext σ; simp [seq, wInit], hwInit_orth, by simp⟩
    | succ n ih =>
      obtain ⟨hdec, horth, hnorm⟩ := ih
      have hR_add : ∀ a b, R (a + b) = R a + R b := fun a b => by simp [R, hT_add, smul_add]
      have hR_smul : ∀ (a : ℝ) b, R (a • b) = a • R b := fun a b => by dsimp only [R]; rw [hT_smul, smul_comm]
      have hstep : seq (n + 1) = R (seq n) := Function.iterate_succ_apply' R n oneVec
      have hstepW : R^[n + 1] wInit = R (R^[n] wInit) := Function.iterate_succ_apply' R n wInit
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep, hdec, hR_add, hR_smul, hR_v0, hstepW]
      · rw [hstepW]; exact hR_orth _ horth
      · rw [hstepW, pow_succ]
        calc spinInner (R (R^[n] wInit)) (R (R^[n] wInit))
            ≤ ρ * spinInner (R^[n] wInit) (R^[n] wInit) := hR_norm _ horth
          _ ≤ ρ * (ρ ^ n * spinInner wInit wInit) := mul_le_mul_of_nonneg_left hnorm hρ0
          _ = ρ ^ n * ρ * spinInner wInit wInit := by ring
  have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds (c0 • v0)) := by
    rw [tendsto_pi_nhds]
    intro σ
    have hpow : Filter.Tendsto (fun n : ℕ => ρ ^ n * spinInner wInit wInit) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (spinInner wInit wInit)
    have hsq_tendsto : Filter.Tendsto (fun n : ℕ => (seq n σ - (c0 • v0) σ) ^ 2) Filter.atTop (nhds 0) := by
      apply squeeze_zero (fun n => sq_nonneg _) _ hpow
      intro n
      have hdec := (hseq_decomp n).1
      have hdiff : seq n σ - (c0 • v0) σ = (R^[n] wInit) σ := by
        have := congrFun hdec σ; simp only [Pi.add_apply] at this; linarith
      rw [hdiff, sq]
      exact (Finset.single_le_sum (fun τ _ => mul_self_nonneg _) (Finset.mem_univ σ)).trans
        (hseq_decomp n).2.2
    have habs_tendsto : Filter.Tendsto (fun n : ℕ => |seq n σ - (c0 • v0) σ|) Filter.atTop (nhds 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr (fun n => by simp [Real.sqrt_sq_eq_abs])
    rw [Metric.tendsto_atTop] at habs_tendsto ⊢
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := habs_tendsto ε hε
    exact ⟨N₀, fun n hn => by
      have := hN₀ n hn
      simpa [Real.dist_eq, abs_abs] using this⟩
  have hv0_lsm : LSM v0 := by
    have hclsm : LSM (c0 • v0) := LSM_tendsto hseq_lsm hseq_tendsto
    have h1 := LSM_smul hclsm (inv_pos.mpr hc0_pos).le
    rwa [smul_smul, inv_mul_cancel₀ hc0_pos.ne', one_smul] at h1
  refine ⟨v0, hv0_norm, hv0_lsm, fun v => ?_⟩
  have hμ_eq : spinInner v0 (T v0) = μ := by
    rw [hv0_eig, spinInner_smul_right, hv0_norm, mul_one]
  rw [hμ_eq]
  exact hrayleigh v

private theorem Hspin_ground_unique (m : ℕ) (u : (Fin (side m) → Bool) → ℝ)
    (hu_nonneg : ∀ σ, 0 ≤ u σ) (hu_eig : Hspin m u = E0 m • u) :
    ∃ c : ℝ, 0 ≤ c ∧ u = c • psiSpin m := by
  let N := side m
  have hne : (Finset.univ : Finset (Fin N → Bool)).Nonempty :=
    ⟨fun _ => true, Finset.mem_univ _⟩
  obtain ⟨σ₀, _, hσ₀_min⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Fin N → Bool => u σ / psiSpin m σ) hne
  let c := u σ₀ / psiSpin m σ₀
  have hc_nonneg : 0 ≤ c := div_nonneg (hu_nonneg σ₀) (psiSpin_pos m σ₀).le
  let w : (Fin N → Bool) → ℝ := u - c • psiSpin m
  have hw_nonneg : ∀ σ, 0 ≤ w σ := by
    intro σ
    have hle : c ≤ u σ / psiSpin m σ := hσ₀_min σ (Finset.mem_univ _)
    have hmul : c * psiSpin m σ ≤ u σ := (le_div_iff₀ (psiSpin_pos m σ)).mp hle
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hw_zero0 : w σ₀ = 0 := by
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c]
    rw [div_mul_cancel₀ _ (psiSpin_pos m σ₀).ne', sub_self]
  have hw_eig : Hspin m w = E0 m • w := by
    have hw_def : w = u + (-c) • psiSpin m := by
      funext σ; simp [w]; ring
    rw [hw_def, Hspin_add, Hspin_smul, hu_eig, Hspin_psiSpin m]
    funext σ; simp; ring
  have hw_all_zero : ∀ d : ℕ, ∀ τ : Fin N → Bool, hammingDist σ₀ τ = d → w τ = 0 := by
    intro d
    induction d with
    | zero =>
      intro τ h0
      rw [← (hammingDist_eq_zero σ₀ τ).mp h0]; exact hw_zero0
    | succ d ih =>
      intro τ hd
      have hne_diff : (Finset.univ.filter (fun i : Fin N => σ₀ i ≠ τ i)).Nonempty :=
        Finset.card_pos.mp (by unfold hammingDist at hd; omega)
      obtain ⟨j, hj⟩ := hne_diff
      have hjne : σ₀ j ≠ τ j := (Finset.mem_filter.mp hj).2
      have hflip_d : hammingDist σ₀ (flipBit τ j) = d := by
        unfold hammingDist at hd ⊢
        have hset : Finset.univ.filter (fun i : Fin N => σ₀ i ≠ flipBit τ j i) =
            (Finset.univ.filter (fun i : Fin N => σ₀ i ≠ τ i)).erase j := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hij : i = j
          · subst hij; simp only [flipBit_apply_self, ne_eq, not_true_eq_false, false_and, iff_false,
              not_not]
            cases h1 : σ₀ i <;> cases h2 : τ i <;> simp_all
          · simp [hij, flipBit_apply_ne τ hij]
        rw [hset, Finset.card_erase_of_mem hj, hd]; omega
      have hprev_zero : w (flipBit τ j) = 0 := ih (flipBit τ j) hflip_d
      have heig := congrFun hw_eig (flipBit τ j)
      simp only [Hspin, Pi.smul_apply, smul_eq_mul, hprev_zero, mul_zero, zero_add] at heig
      have hterm : w (flipBit (flipBit τ j) j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hw_nonneg _)).mp heig j (Finset.mem_univ _)
      rwa [flipBit_self] at hterm
  refine ⟨c, hc_nonneg, ?_⟩
  funext σ
  have hw0 := hw_all_zero (hammingDist σ₀ σ) σ rfl
  simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hw0
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

private theorem psiSpin_LSM (m : ℕ) : LSM (psiSpin m) := by
  let N := side m
  have hex : ∀ r : ℕ, ∃ u : (Fin N → Bool) → ℝ,
      spinInner u u = 1 ∧ LSM u ∧
      ∀ v, spinInner v (Uop m (1 / (r + 1 : ℝ)) v) ≤
        spinInner u (Uop m (1 / (r + 1 : ℝ)) u) * spinInner v v := by
    intro r
    have hε_pos : 0 < 1 / (r + 1 : ℝ) := by positivity
    have hε_le : 1 / (r + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact perron_pos_symm (Umat m (1 / (r + 1 : ℝ)))
      (Umat_symm m _) (Umat_pos m hε_pos)
      (fun f hf => Uop_preserves_LSM m hε_pos.le hε_le hf)
  choose u hu_norm hu_lsm hu_max using hex
  let S : Set ((Fin N → Bool) → ℝ) := {v | spinInner v v = 1}
  have hS_compact : IsCompact S := by
    rw [Metric.isCompact_iff_isClosed_bounded]
    constructor
    · have hcont : Continuous (fun v : (Fin N → Bool) → ℝ => spinInner v v) := by
        unfold spinInner; fun_prop
      exact isClosed_eq hcont continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun v hv => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro σ
      have hle : v σ * v σ ≤ spinInner v v :=
        Finset.single_le_sum (fun τ _ => mul_self_nonneg (v τ)) (Finset.mem_univ σ)
      have hv1 : spinInner v v = 1 := hv
      have hsq : |v σ| ^ 2 ≤ 1 := by rw [sq_abs]; nlinarith
      rw [Real.norm_eq_abs]
      nlinarith [abs_nonneg (v σ)]
  obtain ⟨uStar, huStarS, φ, hφ_mono, hφ_tendsto⟩ :=
    hS_compact.tendsto_subseq (fun r => hu_norm r)
  have huStar_lsm : LSM uStar := LSM_tendsto (fun k => hu_lsm (φ k)) hφ_tendsto
  have hnorm_psi_pos : 0 < spinInner (psiSpin m) (psiSpin m) :=
    Finset.sum_pos' (fun σ _ => mul_self_nonneg _)
      ⟨fun _ => true, Finset.mem_univ _, mul_self_pos.mpr (psiSpin_pos m _).ne'⟩
  let normPsi := Real.sqrt (spinInner (psiSpin m) (psiSpin m))
  have hnormPsi_pos : 0 < normPsi := Real.sqrt_pos.mpr hnorm_psi_pos
  let ψhat : (Fin N → Bool) → ℝ := normPsi⁻¹ • psiSpin m
  have hψhat_norm : spinInner ψhat ψhat = 1 := by
    simp only [ψhat, spinInner_smul_left, spinInner_smul_right]
    have hsq : normPsi * normPsi = spinInner (psiSpin m) (psiSpin m) :=
      Real.mul_self_sqrt hnorm_psi_pos.le
    field_simp [hnormPsi_pos.ne']; linarith
  have hψhat_E0 : spinInner ψhat (Hspin m ψhat) = E0 m := by
    simp only [ψhat, Hspin_smul, spinInner_smul_left, spinInner_smul_right, Hspin_psiSpin m]
    have hsq : normPsi * normPsi = spinInner (psiSpin m) (psiSpin m) :=
      Real.mul_self_sqrt hnorm_psi_pos.le
    field_simp [hnormPsi_pos.ne']; rw [sq, hsq]; ring
  let εSeq (k : ℕ) : ℝ := 1 / (φ k + 1 : ℝ)
  have hε_pos : ∀ k, 0 < εSeq k := fun k => by dsimp [εSeq]; positivity
  have hε_tendsto : Filter.Tendsto εSeq Filter.atTop (nhds 0) := by
    have hnat : Filter.Tendsto (fun k : ℕ => (φ k : ℝ) + 1) Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun k : ℕ => (φ k : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
      exact h1.atTop_add tendsto_const_nhds
    simpa [εSeq] using tendsto_const_nhds.div_atTop (a := (1 : ℝ)) hnat
  have hslope : ∀ σ τ : Fin N → Bool,
      Filter.Tendsto (fun k : ℕ => (Umat m (εSeq k) σ τ - (if σ = τ then 1 else 0)) / εSeq k)
        Filter.atTop (nhds (Hmat m σ τ)) := by
    intro σ τ
    have hd := (hasDerivAt_Umat_zero m σ τ).tendsto_slope_zero
    have hU0 : Umat m 0 σ τ = if σ = τ then 1 else 0 := by
      unfold Umat
      by_cases h : σ = τ
      · subst h; simp [(hammingDist_eq_zero σ σ).mpr rfl]
      · rw [if_neg h]
        have hd_ne : hammingDist σ τ ≠ 0 := fun hz => h ((hammingDist_eq_zero σ τ).mp hz)
        simp [zero_pow hd_ne]
    have hne : Filter.Tendsto εSeq Filter.atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_tendsto
        (Filter.Eventually.of_forall (fun k => (hε_pos k).ne'))
    have hcomp := hd.comp hne
    refine hcomp.congr (fun k => ?_)
    simp only [Function.comp_apply, smul_eq_mul, zero_add, hU0, div_eq_inv_mul]
  have hquad_tendsto : ∀ (v : ℕ → (Fin N → Bool) → ℝ) (vLim : (Fin N → Bool) → ℝ),
      Filter.Tendsto v Filter.atTop (nhds vLim) →
      Filter.Tendsto
        (fun k => (spinInner (v k) (Uop m (εSeq k) (v k)) - spinInner (v k) (v k)) / εSeq k)
        Filter.atTop (nhds (spinInner vLim (Hspin m vLim))) := by
    intro v vLim hv
    have hv_pt : ∀ σ, Filter.Tendsto (fun k => v k σ) Filter.atTop (nhds (vLim σ)) :=
      fun σ => (continuous_apply σ).continuousAt.tendsto.comp hv
    have hrewrite : ∀ k,
        (spinInner (v k) (Uop m (εSeq k) (v k)) - spinInner (v k) (v k)) / εSeq k =
          ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool,
            v k σ * ((Umat m (εSeq k) σ τ - (if σ = τ then 1 else 0)) / εSeq k) * v k τ := by
      intro k
      unfold spinInner Uop
      have hsub : ∀ σ, v k σ * (∑ τ, Umat m (εSeq k) σ τ * v k τ) - v k σ * v k σ =
          ∑ τ, v k σ * (Umat m (εSeq k) σ τ - (if σ = τ then 1 else 0)) * v k τ := by
        intro σ
        have h1 : v k σ * v k σ = ∑ τ : Fin N → Bool, v k σ * (if σ = τ then 1 else 0) * v k τ := by
          simp [mul_ite, ite_mul]
        rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro τ _; ring
      rw [← Finset.sum_sub_distrib]
      simp_rw [hsub, Finset.sum_div]
      apply Finset.sum_congr rfl; intro σ _
      apply Finset.sum_congr rfl; intro τ _; ring
    have hlim_eq : spinInner vLim (Hspin m vLim) =
        ∑ σ : Fin N → Bool, ∑ τ : Fin N → Bool, vLim σ * Hmat m σ τ * vLim τ := by
      unfold spinInner
      simp_rw [Hspin_eq_Hmat m, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro σ _
      apply Finset.sum_congr rfl; intro τ _; ring
    simp_rw [hrewrite]
    rw [hlim_eq]
    apply tendsto_finsetSum; intro σ _
    apply tendsto_finsetSum; intro τ _
    exact ((hv_pt σ).mul (hslope σ τ)).mul (hv_pt τ)
  have hle_k : ∀ k,
      (spinInner ψhat (Uop m (εSeq k) ψhat) - spinInner ψhat ψhat) / εSeq k ≤
        (spinInner (u (φ k)) (Uop m (εSeq k) (u (φ k))) - spinInner (u (φ k)) (u (φ k))) / εSeq k := by
    intro k
    apply div_le_div_of_nonneg_right _ (hε_pos k).le
    have hm := hu_max (φ k) ψhat
    rw [hψhat_norm, mul_one] at hm
    rw [hψhat_norm, hu_norm (φ k)]
    dsimp only [εSeq]
    exact sub_le_sub_right hm 1
  have hE0_le : E0 m ≤ spinInner uStar (Hspin m uStar) := by
    rw [← hψhat_E0]
    exact le_of_tendsto_of_tendsto
      (hquad_tendsto (fun _ => ψhat) ψhat tendsto_const_nhds)
      (hquad_tendsto (fun k => u (φ k)) uStar hφ_tendsto)
      (Filter.Eventually.of_forall hle_k)
  have huStar_eq : spinInner uStar (Hspin m uStar) = E0 m * spinInner uStar uStar := by
    have hle := Hspin_rayleigh_le m uStar
    have h1 : spinInner uStar uStar = 1 := huStarS
    rw [h1, mul_one] at hle ⊢
    linarith
  have huStar_eig : Hspin m uStar = E0 m • uStar := Hspin_eq_of_rayleigh m uStar huStar_eq
  obtain ⟨c, hc_nonneg, huStar_c⟩ := Hspin_ground_unique m uStar huStar_lsm.1 huStar_eig
  have hc_pos : 0 < c := by
    by_contra h
    have hc0 : c = 0 := le_antisymm (not_lt.mp h) hc_nonneg
    have hu0 : uStar = 0 := by rw [huStar_c, hc0, zero_smul]
    have h1 : spinInner uStar uStar = 1 := huStarS
    rw [hu0, show spinInner (0 : (Fin N → Bool) → ℝ) 0 = 0 by simp [spinInner]] at h1
    norm_num at h1
  have h1 := LSM_smul (huStar_c ▸ huStar_lsm) (inv_pos.mpr hc_pos).le
  rwa [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul] at h1

-- ============================================================================
-- MODULE 6: Rectangle inequality, marginal multilinearity, and H2
-- ============================================================================

private def Pspin (m : ℕ) (σ : Fin (side m) → Bool) : ℝ :=
  partitionDet (bondKappa (side_pos m) σ) / (2 : ℝ) ^ (side m + 1)

private theorem Pspin_pos (m : ℕ) (σ : Fin (side m) → Bool) : 0 < Pspin m σ := by
  unfold Pspin
  have h1 := partitionDet_eq_psiSpin_sq m σ
  have hq : 0 < (1 + qReal (side m)).det := one_plus_skew_det_pos (qReal (side m)) (qReal_skew (side m))
  have hpsi : 0 < (psiSpin m σ) ^ 2 := sq_pos_of_pos (psiSpin_pos m σ)
  have hpd : 0 < partitionDet (bondKappa (side_pos m) σ) := by
    have hprod : 0 < partitionDet (bondKappa (side_pos m) σ) * (1 + qReal (side m)).det := by
      rw [h1]; positivity
    exact pos_of_mul_pos_left hprod hq.le
  positivity

private theorem Pspin_neg (m : ℕ) (σ : Fin (side m) → Bool) :
    Pspin m (fun i => !(σ i)) = Pspin m σ := by
  unfold Pspin bondKappa; rw [dw_neg]

private theorem Pspin_LSM (m : ℕ) : LSM (Pspin m) := by
  have hq : 0 < (1 + qReal (side m)).det := one_plus_skew_det_pos (qReal (side m)) (qReal_skew (side m))
  let c : ℝ := (2 : ℝ) ^ (side m) / ((1 + qReal (side m)).det * (2 : ℝ) ^ (side m + 1))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have heq : Pspin m = c • (fun σ => (psiSpin m σ) ^ 2) := by
    funext σ
    unfold Pspin
    have h1 := partitionDet_eq_psiSpin_sq m σ
    have hpd : partitionDet (bondKappa (side_pos m) σ) =
        (2 : ℝ) ^ (side m) * (psiSpin m σ) ^ 2 / (1 + qReal (side m)).det :=
      eq_div_of_mul_eq hq.ne' h1
    rw [hpd]
    simp only [Pi.smul_apply, smul_eq_mul, c]
    field_simp [hq.ne']
  rw [heq]
  exact LSM_smul (LSM_sq (psiSpin_LSM m)) hc

private theorem det_one_add_diag_coupling_odd_zero (m : ℕ) (κ : Fin (side m) → Bool)
    (hodd : ¬ evenSpin κ) :
    (1 + Matrix.diagonal (fun i => spin (κ i)) * coupling (side m)).det = 0 := by
  let N := side m
  have hN : 0 < N := side_pos m
  let C := coupling N
  let Q := qReal N
  let D := Matrix.diagonal (fun i => spin (κ i))
  have hQskew : Qᵀ = -Q := qReal_skew N
  have hQpos : 0 < (1 + Q).det := one_plus_skew_det_pos Q hQskew
  have hcay : C * (1 + Q) = 1 - Q := real_cayley_eq hN
  have hprod : (1 + D * C) * (1 + Q) = (1 + D) + (1 - D) * Q := by
    rw [add_mul, Matrix.mul_assoc, hcay, one_mul]; noncomm_ring
  -- explicit equiv matching Module 1
  let e : {x : Fin N // κ x = true} ⊕ {x : Fin N // κ x = false} ≃ Fin N :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if h : κ x = true then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, Bool.eq_false_iff.mpr h⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨x, hx⟩)
        · simp [hx]
        · simp [hx]
      right_inv := by
        intro x; by_cases h : κ x = true <;> simp [h] }
  let M := (1 + D) + (1 - D) * Q
  have hMentry : ∀ i j : Fin N, M i j =
      (if i = j then 1 + spin (κ i) else 0) + (1 - spin (κ i)) * Q i j := by
    intro i j
    simp only [M, D, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.mul_apply]
    have hsum : ∑ k : Fin N, ((if i = k then (1 : ℝ) else 0) - if i = k then spin (κ i) else 0) * Q k j =
        (1 - spin (κ i)) * Q i j := by
      have hterm : ∀ k : Fin N,
          ((if i = k then (1 : ℝ) else 0) - if i = k then spin (κ i) else 0) * Q k j =
            if k = i then (1 - spin (κ i)) * Q i j else 0 := by
        intro k; by_cases h : k = i
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hterm]; simp
    rw [hsum]; split_ifs <;> ring
  have hblocks : M.submatrix e e =
      Matrix.fromBlocks
        ((2 : ℝ) • (1 : Matrix {x : Fin N // κ x = true} {x : Fin N // κ x = true} ℝ))
        0
        ((2 : ℝ) • Q.submatrix Subtype.val Subtype.val)
        ((2 : ℝ) • Q.submatrix Subtype.val Subtype.val) := by
    ext i j
    rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp only [e, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl, hMentry,
        Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hi, spin]
      by_cases h : i = j
      · subst h; simp; norm_num
      · have h' : (⟨i, hi⟩ : {x : Fin N // κ x = true}) ≠ ⟨j, hj⟩ := fun hc => h (congrArg Subtype.val hc)
        simp [h, h']
    · have hne : i ≠ j := fun h => by subst h; simp [hi] at hj
      simp [e, hMentry, hi, spin, hne]
    · have hne : i ≠ j := fun h => by subst h; simp [hi] at hj
      simp only [e, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, hMentry,
        Matrix.fromBlocks_apply₂₁, Matrix.smul_apply, smul_eq_mul, hi, spin, hne, ite_false,
        Bool.false_eq_true, zero_add]
      ring
    · simp only [e, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inr, hMentry,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, hi, spin, Bool.false_eq_true,
        ite_false]
      split_ifs <;> ring
  have hMdet : M.det = (2 : ℝ) ^ Fintype.card {x : Fin N // κ x = true} *
      (2 : ℝ) ^ Fintype.card {x : Fin N // κ x = false} *
      (Q.submatrix (Subtype.val : {x : Fin N // κ x = false} → Fin N) Subtype.val).det := by
    rw [← Matrix.det_submatrix_equiv_self e M, hblocks, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_smul, Matrix.det_one, mul_one, Matrix.det_smul, mul_assoc]
  have hodd_card : Odd (Fintype.card {x : Fin N // κ x = false}) := by
    have hprod_spin : (∏ x : Fin N, spin (κ x)) = (-1 : ℝ) ^ Fintype.card {x : Fin N // κ x = false} := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun x : Fin N => κ x = false)]
      have h1 : (∏ x ∈ Finset.univ.filter (fun x : Fin N => κ x = false), spin (κ x)) =
          (-1 : ℝ) ^ (Finset.univ.filter (fun x : Fin N => κ x = false)).card := by
        rw [← Finset.prod_const]
        apply Finset.prod_congr rfl; intro x hx; simp [(Finset.mem_filter.mp hx).2, spin]
      have h2 : (∏ x ∈ Finset.univ.filter (fun x : Fin N => ¬ κ x = false), spin (κ x)) = 1 := by
        apply Finset.prod_eq_one; intro x hx
        have hx' : κ x = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hx).2
        simp [hx', spin]
      rw [h1, h2, mul_one, Fintype.card_subtype]
    rcases Nat.even_or_odd (Fintype.card {x : Fin N // κ x = false}) with he | ho
    · exfalso; apply hodd; unfold evenSpin; rw [hprod_spin, Even.neg_one_pow he]
    · exact ho
  have hsub_det_zero : (Q.submatrix (Subtype.val : {x : Fin N // κ x = false} → Fin N) Subtype.val).det = 0 := by
    let Qs := Q.submatrix (Subtype.val : {x : Fin N // κ x = false} → Fin N)
      (Subtype.val : {x : Fin N // κ x = false} → Fin N)
    have hQs_skew : Qsᵀ = -Qs := submatrix_skew Q hQskew _
    have h1 : Qs.det = (-1 : ℝ) ^ Fintype.card {x : Fin N // κ x = false} * Qs.det := by
      conv_lhs => rw [← Matrix.det_transpose, hQs_skew, Matrix.det_neg]
    rw [Odd.neg_one_pow hodd_card] at h1
    linarith
  have hdet_eq : (1 + D * C).det * (1 + Q).det = M.det := by
    rw [← Matrix.det_mul, hprod]
  rw [hMdet, hsub_det_zero, mul_zero] at hdet_eq
  exact (mul_eq_zero.mp hdet_eq).resolve_right hQpos.ne'

private theorem det_one_add_diag_coupling_even (m : ℕ) (κ : Fin (side m) → Bool)
    (heven : evenSpin κ) :
    (1 + Matrix.diagonal (fun i => spin (κ i)) * coupling (side m)).det = partitionDet κ := by
  let N := side m
  let D := Matrix.diagonal (fun i => spin (κ i))
  have hD2 : D * D = 1 := by
    ext i j; simp only [D, Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp only [ite_true]; unfold spin; cases κ i <;> norm_num
    · simp [h]
  have hfac : 1 + D * coupling N = D * (D + coupling N) := by
    rw [mul_add, hD2]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
  have hev : (∏ i : Fin N, spin (κ i)) = 1 := heven
  rw [hev, one_mul]; rfl

private theorem det_sum_one_coord {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (r : α) (s : α → Bool) :
    (1 + Matrix.diagonal (fun i => spin (Function.update s r true i)) * M).det +
    (1 + Matrix.diagonal (fun i => spin (Function.update s r false i)) * M).det =
    2 * ((1 : Matrix {i : α // i ≠ r} {i : α // i ≠ r} ℝ) +
      Matrix.diagonal (fun i : {i : α // i ≠ r} => spin (s i.val)) *
        M.submatrix Subtype.val Subtype.val).det := by
  let A_t := (1 : Matrix α α ℝ) + Matrix.diagonal (fun i => spin (Function.update s r true i)) * M
  let A_f := (1 : Matrix α α ℝ) + Matrix.diagonal (fun i => spin (Function.update s r false i)) * M
  let row_t : α → ℝ := fun j => (if r = j then 1 else 0) + M r j
  let row_f : α → ℝ := fun j => (if r = j then 1 else 0) - M r j
  have hAt : A_t = A_t.updateRow r row_t := by
    ext i j
    by_cases h : i = r
    · subst h; simp [A_t, row_t, Matrix.updateRow_self, Matrix.one_apply, spin]
    · simp [Matrix.updateRow_ne h]
  have hAf : A_f = A_t.updateRow r row_f := by
    ext i j
    by_cases h : i = r
    · subst h; simp [A_f, row_f, Matrix.updateRow_self, Matrix.one_apply, spin]; ring
    · simp [A_f, A_t, Matrix.updateRow_ne h, Function.update_of_ne h]
  have hsum_det : A_t.det + A_f.det = (A_t.updateRow r (row_t + row_f)).det := by
    conv_lhs => rw [hAt, hAf]
    rw [← Matrix.det_updateRow_add]
  rw [show (1 + Matrix.diagonal (fun i => spin (Function.update s r true i)) * M).det +
      (1 + Matrix.diagonal (fun i => spin (Function.update s r false i)) * M).det =
      A_t.det + A_f.det from rfl, hsum_det]
  let e : Unit ⊕ {i : α // i ≠ r} ≃ α :=
    { toFun := Sum.elim (fun _ => r) Subtype.val
      invFun := fun i => if h : i = r then Sum.inl () else Sum.inr ⟨i, h⟩
      left_inv := by
        rintro (⟨⟩ | ⟨i, hi⟩)
        · simp
        · simp [hi]
      right_inv := by
        intro i; by_cases h : i = r <;> simp [h] }
  let B := (1 : Matrix {i : α // i ≠ r} {i : α // i ≠ r} ℝ) +
    Matrix.diagonal (fun i : {i : α // i ≠ r} => spin (s i.val)) * M.submatrix Subtype.val Subtype.val
  let col21 : Matrix {i : α // i ≠ r} Unit ℝ :=
    Matrix.of fun i _ => spin (s i.val) * M i.val r
  have hblocks : (A_t.updateRow r (row_t + row_f)).submatrix e e =
      Matrix.fromBlocks (Matrix.of fun (_ _ : Unit) => (2 : ℝ)) 0 col21 B := by
    ext i j
    rcases i with ⟨⟩ | ⟨i, hi⟩ <;> rcases j with ⟨⟩ | ⟨j, hj⟩
    · simp [e, row_t, row_f, Matrix.updateRow_self]; ring
    · simp [e, row_t, row_f, Matrix.updateRow_self, hj.symm]
    · simp [e, A_t, col21, hi]
    · simp only [e, B, A_t, Matrix.submatrix_apply, Equiv.coe_fn_mk, Sum.elim_inr,
        Matrix.updateRow_ne hi, Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_mul,
        Matrix.fromBlocks_apply₂₂, Function.update_of_ne hi]
      by_cases hij : i = j
      · subst hij; simp
      · have h' : (⟨i, hi⟩ : {i : α // i ≠ r}) ≠ ⟨j, hj⟩ := fun hc => hij (congrArg Subtype.val hc)
        simp [hij, h']
  rw [← Matrix.det_submatrix_equiv_self e _, hblocks, Matrix.det_fromBlocks_zero₁₂]
  have hunit : (Matrix.of fun (_ _ : Unit) => (2 : ℝ)).det = 2 := by
    simp [Matrix.det_unique]
  rw [hunit]

private theorem det_sum_subset {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (F : Finset (Fin N)) (t₀ : {i : Fin N // i ∈ F} → Bool) :
    ∑ κ ∈ Finset.univ.filter (fun κ : Fin N → Bool => ∀ i : Fin N, (hi : i ∈ F) → κ i = t₀ ⟨i, hi⟩),
      (1 + Matrix.diagonal (fun i => spin (κ i)) * M).det =
    (2 : ℝ) ^ (N - F.card) *
      ((1 : Matrix {i : Fin N // i ∈ F} {i : Fin N // i ∈ F} ℝ) +
        Matrix.diagonal (fun i : {i : Fin N // i ∈ F} => spin (t₀ i)) *
          M.submatrix Subtype.val Subtype.val).det := by
  -- Induction on number of free coordinates k = (Finset.univ \ F).card = N - F.card
  suffices h : ∀ (k : ℕ) (G : Finset (Fin N)) (hk : (Finset.univ \ G).card = k)
      (t : {i : Fin N // i ∈ G} → Bool),
      ∑ κ ∈ Finset.univ.filter (fun κ : Fin N → Bool => ∀ i : Fin N, (hi : i ∈ G) → κ i = t ⟨i, hi⟩),
        (1 + Matrix.diagonal (fun i => spin (κ i)) * M).det =
      (2 : ℝ) ^ k *
        ((1 : Matrix {i : Fin N // i ∈ G} {i : Fin N // i ∈ G} ℝ) +
          Matrix.diagonal (fun i : {i : Fin N // i ∈ G} => spin (t i)) *
            M.submatrix Subtype.val Subtype.val).det by
    have hcard : (Finset.univ \ F).card = N - F.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    exact h (N - F.card) F hcard t₀
  intro k
  induction k with
  | zero =>
    intro G hk t
    have hG : G = Finset.univ := by
      have h0 : Finset.univ \ G = ∅ := Finset.card_eq_zero.mp hk
      ext i; simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have : i ∈ Finset.univ \ G := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩
      rw [h0] at this; exact Finset.notMem_empty i this
    let κ₀ : Fin N → Bool := fun i => t ⟨i, hG ▸ Finset.mem_univ i⟩
    have hfilt : Finset.univ.filter (fun κ : Fin N → Bool => ∀ i : Fin N, (hi : i ∈ G) → κ i = t ⟨i, hi⟩) =
        {κ₀} := by
      ext κ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; funext i; exact h i (hG ▸ Finset.mem_univ i)
      · rintro rfl i hi; rfl
    rw [hfilt, Finset.sum_singleton, pow_zero, one_mul]
    let e : {i : Fin N // i ∈ G} ≃ Fin N :=
      { toFun := Subtype.val
        invFun := fun i => ⟨i, hG ▸ Finset.mem_univ i⟩
        left_inv := fun ⟨i, hi⟩ => rfl
        right_inv := fun i => rfl }
    have hsub : ((1 : Matrix (Fin N) (Fin N) ℝ) + Matrix.diagonal (fun i => spin (κ₀ i)) * M).submatrix e e =
        (1 : Matrix {i : Fin N // i ∈ G} {i : Fin N // i ∈ G} ℝ) +
          Matrix.diagonal (fun i : {i : Fin N // i ∈ G} => spin (t i)) * M.submatrix Subtype.val Subtype.val := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp only [e, κ₀, Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.add_apply, Matrix.one_apply,
        Matrix.diagonal_mul]
      by_cases hij : i = j
      · subst hij; simp
      · have h' : (⟨i, hi⟩ : {i : Fin N // i ∈ G}) ≠ ⟨j, hj⟩ := fun hc => hij (congrArg Subtype.val hc)
        simp [hij, h']
    rw [← Matrix.det_submatrix_equiv_self e _, hsub]
  | succ k ih =>
    intro G hk t
    have hne : (Finset.univ \ G).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r, hr⟩ := hne
    have hrnot : r ∉ G := (Finset.mem_sdiff.mp hr).2
    let G' := insert r G
    have hcard' : (Finset.univ \ G').card = k := by
      have hs : Finset.univ \ G' = (Finset.univ \ G).erase r := by
        ext i; simp only [G', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, not_or]
      rw [hs, Finset.card_erase_of_mem hr, hk]; omega
    let t_true : {i : Fin N // i ∈ G'} → Bool := fun x =>
      if h : x.val = r then true else t ⟨x.val, (Finset.mem_insert.mp x.2).resolve_left h⟩
    let t_false : {i : Fin N // i ∈ G'} → Bool := fun x =>
      if h : x.val = r then false else t ⟨x.val, (Finset.mem_insert.mp x.2).resolve_left h⟩
    let SG := Finset.univ.filter (fun κ : Fin N → Bool => ∀ i : Fin N, (hi : i ∈ G) → κ i = t ⟨i, hi⟩)
    let SGt := Finset.univ.filter (fun κ : Fin N → Bool => ∀ i : Fin N, (hi : i ∈ G') → κ i = t_true ⟨i, hi⟩)
    let SGf := Finset.univ.filter (fun κ : Fin N → Bool => ∀ i : Fin N, (hi : i ∈ G') → κ i = t_false ⟨i, hi⟩)
    have hdisj : Disjoint SGt SGf := by
      rw [Finset.disjoint_left]; intro κ ht' hf'
      have h1 := (Finset.mem_filter.mp ht').2 r (Finset.mem_insert_self r G)
      have h2 := (Finset.mem_filter.mp hf').2 r (Finset.mem_insert_self r G)
      simp [t_true, t_false] at h1 h2; rw [h1] at h2; contradiction
    have hunion : SG = SGt ∪ SGf := by
      ext κ
      simp only [SG, SGt, SGf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        cases hκr : κ r
        · right; intro i hi; by_cases hir : i = r
          · subst hir; simp [t_false, hκr]
          · simp [t_false, hir, h i ((Finset.mem_insert.mp hi).resolve_left hir)]
        · left; intro i hi; by_cases hir : i = r
          · subst hir; simp [t_true, hκr]
          · simp [t_true, hir, h i ((Finset.mem_insert.mp hi).resolve_left hir)]
      · rintro (h | h) i hi
        · have hir : i ≠ r := fun heq => hrnot (heq ▸ hi)
          have := h i (Finset.mem_insert_of_mem hi); simpa [t_true, hir] using this
        · have hir : i ≠ r := fun heq => hrnot (heq ▸ hi)
          have := h i (Finset.mem_insert_of_mem hi); simpa [t_false, hir] using this
    change ∑ κ ∈ SG, _ = _
    rw [hunion, Finset.sum_union hdisj, ih G' hcard' t_true, ih G' hcard' t_false, ← mul_add]
    let r' : {i : Fin N // i ∈ G'} := ⟨r, Finset.mem_insert_self r G⟩
    have hstep := det_sum_one_coord (M.submatrix (Subtype.val : {i : Fin N // i ∈ G'} → Fin N) Subtype.val)
      r' t_true
    have ht_eq : Function.update t_true r' true = t_true := by
      funext ⟨i, hi⟩; by_cases h : i = r
      · subst h; simp [r', t_true]
      · have hne : (⟨i, hi⟩ : {i : Fin N // i ∈ G'}) ≠ r' := fun hc => h (congrArg Subtype.val hc)
        simp [hne]
    have hf_eq : Function.update t_true r' false = t_false := by
      funext ⟨i, hi⟩; by_cases h : i = r
      · subst h; simp [r', t_false]
      · have hne : (⟨i, hi⟩ : {i : Fin N // i ∈ G'}) ≠ r' := fun hc => h (congrArg Subtype.val hc)
        simp [hne, t_true, t_false, h]
    rw [ht_eq, hf_eq] at hstep
    rw [hstep]
    let e' : {x : {i : Fin N // i ∈ G'} // x ≠ r'} ≃ {i : Fin N // i ∈ G} :=
      { toFun := fun ⟨⟨i, hi⟩, hne⟩ => ⟨i, (Finset.mem_insert.mp hi).resolve_left (fun h => hne (Subtype.ext h))⟩
        invFun := fun ⟨i, hi⟩ => ⟨⟨i, Finset.mem_insert_of_mem hi⟩, fun h => by
          have heq : i = r := congrArg Subtype.val h
          exact hrnot (heq ▸ hi)⟩
        left_inv := fun ⟨⟨i, hi⟩, hne⟩ => rfl
        right_inv := fun ⟨i, hi⟩ => rfl }
    have hsub : ((1 : Matrix {i : Fin N // i ∈ G} {i : Fin N // i ∈ G} ℝ) +
        Matrix.diagonal (fun i : {i : Fin N // i ∈ G} => spin (t i)) *
          M.submatrix Subtype.val Subtype.val).submatrix e' e' =
        (1 : Matrix {x : {i : Fin N // i ∈ G'} // x ≠ r'} {x : {i : Fin N // i ∈ G'} // x ≠ r'} ℝ) +
          Matrix.diagonal (fun x : {x : {i : Fin N // i ∈ G'} // x ≠ r'} => spin (t_true x.val)) *
            (M.submatrix Subtype.val Subtype.val).submatrix Subtype.val Subtype.val := by
      ext ⟨⟨i, hi⟩, hni⟩ ⟨⟨j, hj⟩, hnj⟩
      have hir : i ≠ r := fun h => hni (Subtype.ext h)
      simp only [e', Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.add_apply, Matrix.one_apply,
        Matrix.diagonal_mul, t_true, hir, dite_false]
      by_cases hij : i = j
      · subst hij; simp
      · have h1 : (⟨i, (Finset.mem_insert.mp hi).resolve_left hir⟩ : {i : Fin N // i ∈ G}) ≠
            ⟨j, (Finset.mem_insert.mp hj).resolve_left (fun h => hnj (Subtype.ext h))⟩ :=
          fun hc => hij (congrArg Subtype.val hc)
        have h2 : (⟨⟨i, hi⟩, hni⟩ : {x : {i : Fin N // i ∈ G'} // x ≠ r'}) ≠ ⟨⟨j, hj⟩, hnj⟩ :=
          fun hc => hij (congrArg (fun z => z.val.val) hc)
        simp [h1, h2]
    rw [← Matrix.det_submatrix_equiv_self e' _, hsub, pow_succ]
    ring

private theorem sum_Pspin_eq_one (m : ℕ) : ∑ σ : Fin (side m) → Bool, Pspin m σ = 1 := by
  let N := side m
  have hN : 0 < N := side_pos m
  have hpair : ∑ σ : Fin N → Bool, partitionDet (bondKappa hN σ) =
      2 * ∑ κ ∈ Finset.univ.filter (@evenSpin N), partitionDet κ := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.filter (@evenSpin N))
      (g := bondKappa hN) (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, evenSpin_bondKappa m σ⟩)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro κ hκ
    have hev : evenSpin κ := (Finset.mem_filter.mp hκ).2
    -- Construct a canonical spin configuration σ₀ with bondKappa hN σ₀ = κ
    let σ₀ : Fin N → Bool := fun i =>
      (Finset.univ.filter (fun j : Fin N => j.val < i.val ∧ κ j = false)).card % 2 == 0
    have hσ₀ : bondKappa hN σ₀ = κ := by
      funext i
      unfold bondKappa dw
      have hstep : ∀ (a : Fin N) (ha : a.val + 1 < N),
          (!(xor (σ₀ a) (σ₀ ⟨a.val + 1, ha⟩))) = κ a := by
        intro a ha
        let S1 := Finset.univ.filter (fun j : Fin N => j.val < a.val ∧ κ j = false)
        let S2 := Finset.univ.filter (fun j : Fin N => j.val < a.val + 1 ∧ κ j = false)
        cases hκa : κ a
        · have hS2 : S2 = insert a S1 := by
            ext j; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hja : j = a
            · subst hja; simp [hκa]
            · have hne : j.val ≠ a.val := fun hv => hja (Fin.ext hv)
              simp [hja]; omega
          have hnot : a ∉ S1 := by simp [S1]
          have hcard : S2.card = S1.card + 1 := by rw [hS2, Finset.card_insert_of_notMem hnot]
          change (!(xor (S1.card % 2 == 0) (S2.card % 2 == 0))) = false
          rw [hcard]; rcases Nat.mod_two_eq_zero_or_one S1.card with h | h <;> simp [Nat.add_mod, h]
        · have hS2 : S2 = S1 := by
            ext j; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hja : j = a
            · subst hja; simp [hκa]
            · have hne : j.val ≠ a.val := fun hv => hja (Fin.ext hv)
              constructor <;> rintro ⟨hlt, hk⟩ <;> exact ⟨by omega, hk⟩
          change (!(xor (S1.card % 2 == 0) (S2.card % 2 == 0))) = true
          rw [hS2]; cases (S1.card % 2 == 0) <;> rfl
      by_cases hi : i.val + 1 < N
      · have hnext : nextFin hN i = ⟨i.val + 1, hi⟩ := by unfold nextFin; simp [hi]
        rw [hnext]; exact hstep i hi
      · have hi_last : i.val = N - 1 := by have := i.isLt; omega
        have hnext : nextFin hN i = ⟨0, hN⟩ := by unfold nextFin; simp [hi]
        rw [hnext]
        have h0 : σ₀ ⟨0, hN⟩ = true := by
          dsimp only [σ₀]
          have hfilt : Finset.univ.filter (fun j : Fin N => j.val < 0 ∧ κ j = false) = ∅ := by ext j; simp
          rw [hfilt]; simp
        rw [h0]
        -- Use evenSpin κ: total number of false entries is even
        have htot_even : Even (Finset.univ.filter (fun j : Fin N => κ j = false)).card := by
          have hprod : (∏ j : Fin N, spin (κ j)) =
              (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin N => κ j = false)).card := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin N => κ j = false)]
            have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin N => κ j = false), spin (κ j)) =
                (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin N => κ j = false)).card := by
              rw [← Finset.prod_const]; apply Finset.prod_congr rfl; intro j hj; simp [(Finset.mem_filter.mp hj).2, spin]
            have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin N => ¬ κ j = false), spin (κ j)) = 1 := by
              apply Finset.prod_eq_one; intro j hj
              have : κ j = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hj).2
              simp [this, spin]
            rw [h1, h2, mul_one]
          have h1 : (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin N => κ j = false)).card = 1 := by
            rw [← hprod]; exact hev
          rcases Nat.even_or_odd (Finset.univ.filter (fun j : Fin N => κ j = false)).card with he | ho
          · exact he
          · rw [Odd.neg_one_pow ho] at h1; norm_num at h1
        let A := Finset.univ.filter (fun j : Fin N => j.val < i.val ∧ κ j = false)
        let Tot := Finset.univ.filter (fun j : Fin N => κ j = false)
        have hA : A = Tot.erase i := by
          ext j; simp only [A, Tot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro ⟨hlt, hkj⟩; exact ⟨fun heq => by subst heq; omega, hkj⟩
          · rintro ⟨hne, hkj⟩; have : j.val ≠ i.val := fun hv => hne (Fin.ext hv)
            have := j.isLt; exact ⟨by omega, hkj⟩
        change (!(xor (A.card % 2 == 0) true)) = κ i
        obtain ⟨k, hk⟩ := htot_even
        change Tot.card = k + k at hk
        cases hκi : κ i
        · have himem : i ∈ Tot := by simp [Tot, hκi]
          have hc : A.card + 1 = Tot.card := by rw [hA, Finset.card_erase_add_one himem]
          have hmod : A.card % 2 = 1 := by omega
          simp [hmod]
        · have hinot : i ∉ Tot := by simp [Tot, hκi]
          have hc : A.card = Tot.card := by rw [hA, Finset.erase_eq_of_notMem hinot]
          have hmod : A.card % 2 = 0 := by omega
          simp [hmod]
    have hfib : Finset.univ.filter (fun σ : Fin N → Bool => bondKappa hN σ = κ) =
        {σ₀, fun i => !(σ₀ i)} := by
      ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← hσ₀]
      have hiff : bondKappa hN σ = bondKappa hN σ₀ ↔ dw hN σ = dw hN σ₀ := by
        constructor
        · intro h; funext i; have := congrFun h i; unfold bondKappa at this
          cases h1' : dw hN σ i <;> cases h2' : dw hN σ₀ i <;> rw [h1', h2'] at this <;> simp at this ⊢
        · intro h; funext i; unfold bondKappa; rw [h]
      rw [hiff, dw_eq_iff hN]
    have hne : σ₀ ≠ (fun i => !(σ₀ i)) := by
      intro heq; have := congrFun heq ⟨0, hN⟩; cases h0 : σ₀ ⟨0, hN⟩ <;> rw [h0] at this <;> simp at this
    rw [hfib, Finset.sum_pair hne, hσ₀]
    have hneg : bondKappa hN (fun i => !(σ₀ i)) = κ := by
      unfold bondKappa; rw [dw_neg]; exact hσ₀
    rw [hneg]; ring
  have hall_sum : ∑ κ ∈ Finset.univ.filter (@evenSpin N), partitionDet κ = (2 : ℝ) ^ N := by
    have h1 : ∑ κ ∈ Finset.univ.filter (@evenSpin N), partitionDet κ =
        ∑ κ : Fin N → Bool, (1 + Matrix.diagonal (fun i => spin (κ i)) * coupling N).det := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (@evenSpin N)]
      have hz : ∑ κ ∈ Finset.univ.filter (fun κ => ¬ evenSpin κ),
          (1 + Matrix.diagonal (fun i => spin (κ i)) * coupling N).det = 0 := by
        apply Finset.sum_eq_zero; intro κ hκ
        exact det_one_add_diag_coupling_odd_zero m κ (Finset.mem_filter.mp hκ).2
      rw [hz, add_zero]
      apply Finset.sum_congr rfl; intro κ hκ
      exact (det_one_add_diag_coupling_even m κ (Finset.mem_filter.mp hκ).2).symm
    rw [h1]
    have h2 := det_sum_subset (coupling N) (∅ : Finset (Fin N)) (fun x => False.elim (Finset.notMem_empty _ x.2))
    have hfilt : Finset.univ.filter (fun κ : Fin N → Bool => ∀ i : Fin N, (hi : i ∈ (∅ : Finset (Fin N))) → κ i = False.elim (Finset.notMem_empty _ hi)) =
        Finset.univ := by ext κ; simp
    rw [hfilt, Finset.card_empty, Nat.sub_zero] at h2
    have hdet1 : ((1 : Matrix {i : Fin N // i ∈ (∅ : Finset (Fin N))} {i : Fin N // i ∈ (∅ : Finset (Fin N))} ℝ) +
        Matrix.diagonal (fun i : {i : Fin N // i ∈ (∅ : Finset (Fin N))} => spin (False.elim (Finset.notMem_empty _ i.2))) *
          (coupling N).submatrix Subtype.val Subtype.val).det = 1 :=
      Matrix.det_isEmpty
    rw [hdet1, mul_one] at h2
    exact h2
  unfold Pspin
  rw [← Finset.sum_div, hpair, hall_sum, pow_succ]
  dsimp only [N]
  field_simp

private def intervalDet (m k : ℕ) (s : Fin (k - 1) → Bool) : ℝ :=
  (Matrix.of fun i j : Fin (k - 1) =>
    (if i = j then (1 : ℝ) else 0) + spin (s i) /
      ((side m : ℝ) * Real.sin (Real.pi / side m * (((i.val : ℝ) - j.val + 1 / 2)))) :
    Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ).det

private theorem interval_marginal (m a k : ℕ) (hk : 1 ≤ k) (hak : a + k ≤ side m)
    (σI : Fin k → Bool) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin (side m) → Bool => ∀ r : Fin k, σ ⟨a + r.val, by omega⟩ = σI r),
      Pspin m σ =
    intervalDet m k (fun r : Fin (k - 1) => !(xor (σI ⟨r.val, by omega⟩) (σI ⟨r.val + 1, by omega⟩))) /
      (2 : ℝ) ^ k := by
  let N := side m
  have hN : 0 < N := side_pos m
  let F : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => a ≤ i.val ∧ i.val < a + (k - 1))
  let bonds : Fin (k - 1) → Bool :=
    fun r => !(xor (σI ⟨r.val, by omega⟩) (σI ⟨r.val + 1, by omega⟩))
  let t₀ : {i : Fin N // i ∈ F} → Bool :=
    fun x => bonds ⟨x.val.val - a, by have := (Finset.mem_filter.mp x.2).2; omega⟩
  have hFcard : F.card = k - 1 := by
    have himg : F = Finset.univ.image (fun r : Fin (k - 1) => (⟨a + r.val, by omega⟩ : Fin N)) := by
      ext i; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨i.val - a, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro ⟨r, rfl⟩; simp
    rw [himg, Finset.card_image_of_injective]
    · simp
    · intro x y hxy; have := congrArg Fin.val hxy; simp at this; exact Fin.ext (by omega)
  -- Bijection between {σ | σ|_I = σI} and {κ | evenSpin κ ∧ κ|_F = t₀}
  let S_spin := Finset.univ.filter (fun σ : Fin N → Bool => ∀ r : Fin k, σ ⟨a + r.val, by omega⟩ = σI r)
  let S_bond := Finset.univ.filter (fun κ : Fin N → Bool =>
    evenSpin κ ∧ ∀ i : Fin N, (hi : i ∈ F) → κ i = t₀ ⟨i, hi⟩)
  have hbij : ∑ σ ∈ S_spin, partitionDet (bondKappa hN σ) = ∑ κ ∈ S_bond, partitionDet κ := by
    apply Finset.sum_nbij (bondKappa hN)
    · intro σ hσ
      have hσ' := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, evenSpin_bondKappa m σ, fun i hi => ?_⟩
      have hbounds := (Finset.mem_filter.mp hi).2
      have hnext : nextFin hN i = ⟨i.val + 1, by omega⟩ := by unfold nextFin; simp [show i.val + 1 < N by omega]
      unfold bondKappa dw
      rw [hnext]
      have h1 : σ i = σI ⟨i.val - a, by omega⟩ := by
        have := hσ' ⟨i.val - a, by omega⟩
        convert this using 2; ext; simp; omega
      have h2 : σ ⟨i.val + 1, by omega⟩ = σI ⟨i.val - a + 1, by omega⟩ := by
        have := hσ' ⟨i.val - a + 1, by omega⟩
        convert this using 2; ext; simp; omega
      rw [h1, h2]
    · intro σ₁ hσ₁ σ₂ hσ₂ heq
      have h1 := (Finset.mem_filter.mp hσ₁).2 ⟨0, by omega⟩
      have h2 := (Finset.mem_filter.mp hσ₂).2 ⟨0, by omega⟩
      have hdw : dw hN σ₁ = dw hN σ₂ := by
        funext i; have := congrFun heq i; unfold bondKappa at this
        cases h1' : dw hN σ₁ i <;> cases h2' : dw hN σ₂ i <;> rw [h1', h2'] at this <;> simp at this ⊢
      rcases (dw_eq_iff hN σ₁ σ₂).mp hdw with rfl | hneg
      · rfl
      · exfalso
        have hval := congrFun hneg ⟨a + 0, by omega⟩
        rw [h1, h2] at hval
        cases h0 : σI ⟨0, by omega⟩ <;> rw [h0] at hval <;> simp at hval
    · intro κ hκ
      obtain ⟨hev, hκF⟩ := (Finset.mem_filter.mp hκ).2
      -- Build canonical σ₀ with bondKappa σ₀ = κ, then flip if needed to match σI 0 at position a
      let σ₀ : Fin N → Bool := fun i =>
        (Finset.univ.filter (fun j : Fin N => j.val < i.val ∧ κ j = false)).card % 2 == 0
      have hσ₀ : bondKappa hN σ₀ = κ := by
        funext i; unfold bondKappa dw
        have hstep : ∀ (u : Fin N) (hu : u.val + 1 < N),
            (!(xor (σ₀ u) (σ₀ ⟨u.val + 1, hu⟩))) = κ u := by
          intro u hu
          let S1 := Finset.univ.filter (fun j : Fin N => j.val < u.val ∧ κ j = false)
          let S2 := Finset.univ.filter (fun j : Fin N => j.val < u.val + 1 ∧ κ j = false)
          cases hκu : κ u
          · have hS2 : S2 = insert u S1 := by
              ext j; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hju : j = u
              · subst hju; simp [hκu]
              · have hne : j.val ≠ u.val := fun hv => hju (Fin.ext hv); simp [hju]; omega
            have hcard : S2.card = S1.card + 1 := by rw [hS2, Finset.card_insert_of_notMem (by simp [S1])]
            change (!(xor (S1.card % 2 == 0) (S2.card % 2 == 0))) = false
            rw [hcard]; rcases Nat.mod_two_eq_zero_or_one S1.card with h | h <;> simp [Nat.add_mod, h]
          · have hS2 : S2 = S1 := by
              ext j; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hju : j = u
              · subst hju; simp [hκu]
              · have hne : j.val ≠ u.val := fun hv => hju (Fin.ext hv)
                constructor <;> rintro ⟨hlt, hk'⟩ <;> exact ⟨by omega, hk'⟩
            change (!(xor (S1.card % 2 == 0) (S2.card % 2 == 0))) = true
            rw [hS2]; cases (S1.card % 2 == 0) <;> rfl
        by_cases hi : i.val + 1 < N
        · have hnext : nextFin hN i = ⟨i.val + 1, hi⟩ := by unfold nextFin; simp [hi]
          rw [hnext]; exact hstep i hi
        · have hi_last : i.val = N - 1 := by have := i.isLt; omega
          have hnext : nextFin hN i = ⟨0, hN⟩ := by unfold nextFin; simp [hi]
          have h0 : σ₀ ⟨0, hN⟩ = true := by
            dsimp only [σ₀]
            have hfilt : Finset.univ.filter (fun j : Fin N => j.val < 0 ∧ κ j = false) = ∅ := by ext j; simp
            rw [hfilt]; simp
          rw [hnext, h0]
          have htot_even : Even (Finset.univ.filter (fun j : Fin N => κ j = false)).card := by
            have hprod : (∏ j : Fin N, spin (κ j)) =
                (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin N => κ j = false)).card := by
              rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin N => κ j = false)]
              have h1 : (∏ j ∈ Finset.univ.filter (fun j : Fin N => κ j = false), spin (κ j)) =
                  (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin N => κ j = false)).card := by
                rw [← Finset.prod_const]; apply Finset.prod_congr rfl; intro j hj; simp [(Finset.mem_filter.mp hj).2, spin]
              have h2 : (∏ j ∈ Finset.univ.filter (fun j : Fin N => ¬ κ j = false), spin (κ j)) = 1 := by
                apply Finset.prod_eq_one; intro j hj
                have : κ j = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hj).2
                simp [this, spin]
              rw [h1, h2, mul_one]
            have h1 : (-1 : ℝ) ^ (Finset.univ.filter (fun j : Fin N => κ j = false)).card = 1 := by
              rw [← hprod]; exact hev
            rcases Nat.even_or_odd (Finset.univ.filter (fun j : Fin N => κ j = false)).card with he | ho
            · exact he
            · rw [Odd.neg_one_pow ho] at h1; norm_num at h1
          let A := Finset.univ.filter (fun j : Fin N => j.val < i.val ∧ κ j = false)
          let Tot := Finset.univ.filter (fun j : Fin N => κ j = false)
          have hA : A = Tot.erase i := by
            ext j; simp only [A, Tot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · rintro ⟨hlt, hkj⟩; exact ⟨fun heq => by subst heq; omega, hkj⟩
            · rintro ⟨hne, hkj⟩; have : j.val ≠ i.val := fun hv => hne (Fin.ext hv)
              have := j.isLt; exact ⟨by omega, hkj⟩
          change (!(xor (A.card % 2 == 0) true)) = κ i
          obtain ⟨q, hq⟩ := htot_even
          change Tot.card = q + q at hq
          cases hκi : κ i
          · have hc : A.card + 1 = Tot.card := by rw [hA, Finset.card_erase_add_one (by simp [Tot, hκi])]
            have hmod : A.card % 2 = 1 := by omega
            simp [hmod]
          · have hc : A.card = Tot.card := by rw [hA, Finset.erase_eq_of_notMem (by simp [Tot, hκi])]
            have hmod : A.card % 2 = 0 := by omega
            simp [hmod]
      let σ : Fin N → Bool := if σ₀ ⟨a, by omega⟩ = σI ⟨0, by omega⟩ then σ₀ else fun i => !(σ₀ i)
      have hσ_bond : bondKappa hN σ = κ := by
        dsimp only [σ]; split_ifs
        · exact hσ₀
        · unfold bondKappa; rw [dw_neg]; exact hσ₀
      have hσ_agree : ∀ (n : ℕ) (hn : n < k), σ ⟨a + n, by omega⟩ = σI ⟨n, hn⟩ := by
        intro n
        induction n with
        | zero =>
          intro _; dsimp only [σ]; split_ifs with h
          · simpa using h
          · cases h1 : σ₀ ⟨a, by omega⟩ <;> cases h2 : σI ⟨0, by omega⟩ <;> simp_all
        | succ n ih =>
          intro hn
          have hprev := ih (by omega)
          let idx : Fin N := ⟨a + n, by omega⟩
          have hmemF : idx ∈ F := by simp [F, idx]; omega
          have hbk := congrFun hσ_bond idx
          rw [hκF idx hmemF] at hbk
          have hnext : nextFin hN idx = ⟨a + (n + 1), by omega⟩ := by
            unfold nextFin; simp only [idx, show a + n + 1 < N by omega, dite_true]; exact Fin.ext (by dsimp only; omega)
          unfold bondKappa dw at hbk
          rw [hnext, hprev] at hbk
          have ht0_eq : t₀ ⟨idx, hmemF⟩ = !(xor (σI ⟨n, by omega⟩) (σI ⟨n + 1, hn⟩)) := by
            dsimp only [t₀, bonds, idx]
            have : a + n - a = n := by omega
            simp only [this]
          rw [ht0_eq] at hbk
          cases h1 : σI ⟨n, by omega⟩ <;> cases h2 : σ ⟨a + (n + 1), by omega⟩ <;>
            cases h3 : σI ⟨n + 1, hn⟩ <;> simp_all
      refine ⟨σ, ?_, hσ_bond⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => hσ_agree r.val r.isLt⟩
    · intro σ _; rfl
  have hsum_all : ∑ κ ∈ S_bond, partitionDet κ =
      ∑ κ ∈ Finset.univ.filter (fun κ : Fin N → Bool => ∀ i : Fin N, (hi : i ∈ F) → κ i = t₀ ⟨i, hi⟩),
        (1 + Matrix.diagonal (fun i => spin (κ i)) * coupling N).det := by
    let S_all := Finset.univ.filter (fun κ : Fin N → Bool => ∀ i : Fin N, (hi : i ∈ F) → κ i = t₀ ⟨i, hi⟩)
    change ∑ κ ∈ S_bond, _ = ∑ κ ∈ S_all, _
    rw [← Finset.sum_filter_add_sum_filter_not S_all (@evenSpin N)]
    have hz : ∑ κ ∈ S_all.filter (fun κ => ¬ evenSpin κ),
        (1 + Matrix.diagonal (fun i => spin (κ i)) * coupling N).det = 0 := by
      apply Finset.sum_eq_zero; intro κ hκ
      exact det_one_add_diag_coupling_odd_zero m κ (Finset.mem_filter.mp hκ).2
    rw [hz, add_zero]
    have hfeq : S_all.filter (@evenSpin N) = S_bond := by
      ext κ; simp only [S_all, S_bond, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hfeq]
    apply Finset.sum_congr rfl; intro κ hκ
    exact (det_one_add_diag_coupling_even m κ (Finset.mem_filter.mp hκ).2.1).symm
  have hdet_red := det_sum_subset (coupling N) F t₀
  rw [hFcard] at hdet_red
  let eF : Fin (k - 1) ≃ {i : Fin N // i ∈ F} :=
    { toFun := fun r => ⟨⟨a + r.val, by omega⟩, by simp [F]⟩
      invFun := fun x => ⟨x.val.val - a, by have := (Finset.mem_filter.mp x.2).2; omega⟩
      left_inv := fun r => Fin.ext (by simp)
      right_inv := fun ⟨x, hx⟩ => Subtype.ext (Fin.ext (by have := (Finset.mem_filter.mp hx).2; simp; omega)) }
  have hsub_eq : ((1 : Matrix {i : Fin N // i ∈ F} {i : Fin N // i ∈ F} ℝ) +
      Matrix.diagonal (fun i : {i : Fin N // i ∈ F} => spin (t₀ i)) *
        (coupling N).submatrix Subtype.val Subtype.val).submatrix eF eF =
      Matrix.of fun i j : Fin (k - 1) =>
        (if i = j then (1 : ℝ) else 0) + spin (bonds i) /
          ((N : ℝ) * Real.sin (Real.pi / N * (((i.val : ℝ) - j.val + 1 / 2)))) := by
    ext i j
    simp only [eF, t₀, Matrix.submatrix_apply, Equiv.coe_fn_mk, Matrix.add_apply, Matrix.one_apply,
      Matrix.diagonal_mul, coupling, Matrix.of_apply]
    have hidx : (⟨a + i.val - a, by omega⟩ : Fin (k - 1)) = i := Fin.ext (by simp)
    rw [hidx]
    have hdiff : ((a + i.val : ℕ) : ℝ) - ((a + j.val : ℕ) : ℝ) = (i.val : ℝ) - (j.val : ℝ) := by
      push_cast; ring
    rw [hdiff]
    have heq_iff : (⟨⟨a + i.val, by omega⟩, by simp [F]⟩ : {x : Fin N // x ∈ F}) =
        ⟨⟨a + j.val, by omega⟩, by simp [F]⟩ ↔ i = j := by
      constructor
      · intro h; have := congrArg (fun z => z.val.val) h; simp at this; exact Fin.ext this
      · intro h; subst h; rfl
    simp [heq_iff, div_eq_mul_inv]
  have hdet_eq : ((1 : Matrix {i : Fin N // i ∈ F} {i : Fin N // i ∈ F} ℝ) +
      Matrix.diagonal (fun i : {i : Fin N // i ∈ F} => spin (t₀ i)) *
        (coupling N).submatrix Subtype.val Subtype.val).det = intervalDet m k bonds := by
    rw [← Matrix.det_submatrix_equiv_self eF _, hsub_eq]; rfl
  unfold Pspin
  rw [← Finset.sum_div, hbij, hsum_all, hdet_red, hdet_eq]
  have hpow : (2 : ℝ) ^ (N - (k - 1)) / (2 : ℝ) ^ (N + 1) = 1 / (2 : ℝ) ^ k := by
    have hadd : N - (k - 1) + k = N + 1 := by omega
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add, hadd]
  calc (2 : ℝ) ^ (N - (k - 1)) * intervalDet m k bonds / (2 : ℝ) ^ (N + 1)
      = intervalDet m k bonds * ((2 : ℝ) ^ (N - (k - 1)) / (2 : ℝ) ^ (N + 1)) := by ring
    _ = intervalDet m k bonds * (1 / (2 : ℝ) ^ k) := by rw [hpow]
    _ = intervalDet m k bonds / (2 : ℝ) ^ k := by ring

private theorem rectangle_ineq {L R : ℕ} (Q : (Fin L → Bool) → (Fin R → Bool) → ℝ)
    (hQpos : ∀ x y, 0 < Q x y)
    (hQlsm : ∀ x x' y y', Q x y * Q x' y' ≤ Q (boolOr x x') (boolOr y y') * Q (boolAnd x x') (boolAnd y y'))
    (x x' : Fin L → Bool) (y y' : Fin R → Bool) :
    Q x y * Q x' y' * Q (fun _ => false) (fun _ => true) * Q (fun _ => true) (fun _ => false) ≤
      Q x y' * Q x' y * Q (fun _ => true) (fun _ => true) * Q (fun _ => false) (fun _ => false) := by
  let f : (Fin L → Bool) → (Fin R → Bool) → ℝ := fun a b => Real.log (Q a b)
  have hf : ∀ a a' b b', f a b + f a' b' ≤ f (boolOr a a') (boolOr b b') + f (boolAnd a a') (boolAnd b b') := by
    intro a a' b b'
    simp only [f, ← Real.log_mul (hQpos a b).ne' (hQpos a' b').ne',
      ← Real.log_mul (hQpos _ _).ne' (hQpos _ _).ne']
    exact Real.log_le_log (mul_pos (hQpos a b) (hQpos a' b')) (hQlsm a a' b b')
  let zL : Fin L → Bool := fun _ => false
  let oL : Fin L → Bool := fun _ => true
  let zR : Fin R → Bool := fun _ => false
  let oR : Fin R → Bool := fun _ => true
  let v := boolOr y y'
  let w := boolAnd y y'
  have h1 : f x y + f zL v ≤ f x v + f zL y := by
    have h := hf x zL y v
    have hL1 : boolOr x zL = x := by funext i; simp [boolOr, zL]
    have hL2 : boolAnd x zL = zL := by funext i; simp [boolAnd, zL]
    have hR1 : boolOr y v = v := by funext i; unfold v boolOr; cases y i <;> cases y' i <;> rfl
    have hR2 : boolAnd y v = y := by funext i; unfold v boolOr boolAnd; dsimp only; cases y i <;> cases y' i <;> rfl
    rwa [hL1, hL2, hR1, hR2] at h
  have h2 : f x v + f oL y' ≤ f oL v + f x y' := by
    have h := hf x oL v y'
    have hL1 : boolOr x oL = oL := by funext i; simp [boolOr, oL]
    have hL2 : boolAnd x oL = x := by funext i; simp [boolAnd, oL]
    have hR1 : boolOr v y' = v := by funext i; unfold v boolOr; cases y i <;> cases y' i <;> rfl
    have hR2 : boolAnd v y' = y' := by funext i; unfold v boolOr boolAnd; dsimp only; cases y i <;> cases y' i <;> rfl
    rwa [hL1, hL2, hR1, hR2] at h
  have h3 : f x' y' + f oL w ≤ f oL y' + f x' w := by
    have h := hf x' oL y' w
    have hL1 : boolOr x' oL = oL := by funext i; simp [boolOr, oL]
    have hL2 : boolAnd x' oL = x' := by funext i; simp [boolAnd, oL]
    have hR1 : boolOr y' w = y' := by funext i; unfold w boolOr boolAnd; cases y i <;> cases y' i <;> rfl
    have hR2 : boolAnd y' w = w := by funext i; unfold w boolAnd; cases y i <;> cases y' i <;> rfl
    rwa [hL1, hL2, hR1, hR2] at h
  have h4 : f zL y + f x' w ≤ f x' y + f zL w := by
    have h := hf zL x' y w
    have hL1 : boolOr zL x' = x' := by funext i; simp [boolOr, zL]
    have hL2 : boolAnd zL x' = zL := by funext i; simp [boolAnd, zL]
    have hR1 : boolOr y w = y := by funext i; unfold w boolOr boolAnd; cases y i <;> cases y' i <;> rfl
    have hR2 : boolAnd y w = w := by funext i; unfold w boolAnd; cases y i <;> cases y' i <;> rfl
    rwa [hL1, hL2, hR1, hR2] at h
  have h5 : f oL v + f zL oR ≤ f oL oR + f zL v := by
    have h := hf oL zL v oR
    have hL1 : boolOr oL zL = oL := by funext i; simp [boolOr, oL, zL]
    have hL2 : boolAnd oL zL = zL := by funext i; simp [boolAnd, oL, zL]
    have hR1 : boolOr v oR = oR := by funext i; simp [boolOr, oR]
    have hR2 : boolAnd v oR = v := by funext i; simp [boolAnd, oR]
    rwa [hL1, hL2, hR1, hR2] at h
  have h6 : f zL w + f oL zR ≤ f oL w + f zL zR := by
    have h := hf zL oL w zR
    have hL1 : boolOr zL oL = oL := by funext i; simp [boolOr, oL, zL]
    have hL2 : boolAnd zL oL = zL := by funext i; simp [boolAnd, oL, zL]
    have hR1 : boolOr w zR = w := by funext i; simp [boolOr, zR]
    have hR2 : boolAnd w zR = zR := by funext i; simp [boolAnd, zR]
    rwa [hL1, hL2, hR1, hR2] at h
  have hsum : f x y + f x' y' + f zL oR + f oL zR ≤ f x y' + f x' y + f oL oR + f zL zR := by
    linarith
  have hexp := Real.exp_le_exp.mpr hsum
  simp only [Real.exp_add, f, Real.exp_log (hQpos _ _)] at hexp
  exact hexp

private theorem pair_bound_of_ratio {L R : ℕ} (Q : (Fin L → Bool) → (Fin R → Bool) → ℝ)
    (hQpos : ∀ x y, 0 < Q x y)
    (hQlsm : ∀ x x' y y', Q x y * Q x' y' ≤ Q (boolOr x x') (boolOr y y') * Q (boolAnd x x') (boolAnd y y'))
    {C : ℝ}
    (hratio : Q (fun _ => true) (fun _ => true) * Q (fun _ => false) (fun _ => false) ≤
      C * (Q (fun _ => false) (fun _ => true) * Q (fun _ => true) (fun _ => false)))
    (x x' : Fin L → Bool) (y y' : Fin R → Bool) :
    Q x y * Q x' y' ≤ C * (Q x y' * Q x' y) := by
  have hrect := rectangle_ineq Q hQpos hQlsm x x' y y'
  have hpos_01 : 0 < Q (fun _ => false) (fun _ => true) * Q (fun _ => true) (fun _ => false) :=
    mul_pos (hQpos _ _) (hQpos _ _)
  have h1 : (Q x y * Q x' y') * (Q (fun _ => false) (fun _ => true) * Q (fun _ => true) (fun _ => false)) ≤
      (Q x y' * Q x' y) * (Q (fun _ => true) (fun _ => true) * Q (fun _ => false) (fun _ => false)) := by
    linarith
  have h2 : (Q x y' * Q x' y) * (Q (fun _ => true) (fun _ => true) * Q (fun _ => false) (fun _ => false)) ≤
      (Q x y' * Q x' y) * (C * (Q (fun _ => false) (fun _ => true) * Q (fun _ => true) (fun _ => false))) :=
    mul_le_mul_of_nonneg_left hratio (mul_pos (hQpos _ _) (hQpos _ _)).le
  have h3 : (Q x y * Q x' y') * (Q (fun _ => false) (fun _ => true) * Q (fun _ => true) (fun _ => false)) ≤
      (C * (Q x y' * Q x' y)) * (Q (fun _ => false) (fun _ => true) * Q (fun _ => true) (fun _ => false)) := by
    linarith
  exact le_of_mul_le_mul_right h3 hpos_01

private theorem marginal_bounds_of_pair_bound {L R : ℕ}
    (Q : (Fin L → Bool) → (Fin R → Bool) → ℝ) {C : ℝ}
    (hsumQ : ∑ x : Fin L → Bool, ∑ y : Fin R → Bool, Q x y = 1)
    (hpair : ∀ x x' y y', Q x y * Q x' y' ≤ C * (Q x y' * Q x' y))
    (S : Finset (Fin R → Bool)) (x : Fin L → Bool) :
    (∑ y ∈ S, Q x y) ≤ C * ((∑ y : Fin R → Bool, Q x y) * (∑ x' : Fin L → Bool, ∑ y ∈ S, Q x' y)) ∧
    (∑ y : Fin R → Bool, Q x y) * (∑ x' : Fin L → Bool, ∑ y ∈ S, Q x' y) ≤ C * (∑ y ∈ S, Q x y) := by
  have hlhs_eq : ∑ y ∈ S, ∑ x' : Fin L → Bool, ∑ y' : Fin R → Bool, Q x y * Q x' y' =
      ∑ y ∈ S, Q x y := by
    apply Finset.sum_congr rfl; intro y _
    simp_rw [← Finset.mul_sum, hsumQ, mul_one]
  have hcross_eq : ∑ y ∈ S, ∑ x' : Fin L → Bool, ∑ y' : Fin R → Bool, Q x y' * Q x' y =
      (∑ y' : Fin R → Bool, Q x y') * (∑ x' : Fin L → Bool, ∑ y ∈ S, Q x' y) := by
    have h1 : ∀ y, ∑ x' : Fin L → Bool, ∑ y' : Fin R → Bool, Q x y' * Q x' y =
        (∑ y' : Fin R → Bool, Q x y') * ∑ x' : Fin L → Bool, Q x' y := by
      intro y
      have h2 : ∀ x', ∑ y' : Fin R → Bool, Q x y' * Q x' y =
          (∑ y' : Fin R → Bool, Q x y') * Q x' y := fun x' => by rw [← Finset.sum_mul]
      simp_rw [h2, ← Finset.mul_sum]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  have hC : ∀ (f : (Fin R → Bool) → (Fin L → Bool) → (Fin R → Bool) → ℝ),
      ∑ y ∈ S, ∑ x' : Fin L → Bool, ∑ y' : Fin R → Bool, C * f y x' y' =
      C * ∑ y ∈ S, ∑ x' : Fin L → Bool, ∑ y' : Fin R → Bool, f y x' y' := by
    intro f
    calc ∑ y ∈ S, ∑ x' : Fin L → Bool, ∑ y' : Fin R → Bool, C * f y x' y'
        = ∑ y ∈ S, ∑ x' : Fin L → Bool, C * ∑ y' : Fin R → Bool, f y x' y' := by
            congr 1; ext y; congr 1; ext x'; rw [← Finset.mul_sum]
      _ = ∑ y ∈ S, C * ∑ x' : Fin L → Bool, ∑ y' : Fin R → Bool, f y x' y' := by
            congr 1; ext y; rw [← Finset.mul_sum]
      _ = C * ∑ y ∈ S, ∑ x' : Fin L → Bool, ∑ y' : Fin R → Bool, f y x' y' := by
            rw [← Finset.mul_sum]
  constructor
  · have hsum : ∑ y ∈ S, ∑ x' : Fin L → Bool, ∑ y' : Fin R → Bool, Q x y * Q x' y' ≤
        ∑ y ∈ S, ∑ x' : Fin L → Bool, ∑ y' : Fin R → Bool, C * (Q x y' * Q x' y) := by
      apply Finset.sum_le_sum; intro y _
      apply Finset.sum_le_sum; intro x' _
      apply Finset.sum_le_sum; intro y' _
      exact hpair x x' y y'
    rw [hC (fun y x' y' => Q x y' * Q x' y), hlhs_eq, hcross_eq] at hsum
    exact hsum
  · have hsum : ∑ y ∈ S, ∑ x' : Fin L → Bool, ∑ y' : Fin R → Bool, Q x y' * Q x' y ≤
        ∑ y ∈ S, ∑ x' : Fin L → Bool, ∑ y' : Fin R → Bool, C * (Q x y * Q x' y') := by
      apply Finset.sum_le_sum; intro y _
      apply Finset.sum_le_sum; intro x' _
      apply Finset.sum_le_sum; intro y' _
      exact hpair x x' y' y
    rw [hC (fun y x' y' => Q x y * Q x' y'), hcross_eq, hlhs_eq] at hsum
    exact hsum

private def bondsOf {k : ℕ} (σI : Fin k → Bool) : Fin (k - 1) → Bool :=
  fun r => !(xor (σI ⟨r.val, by omega⟩) (σI ⟨r.val + 1, by omega⟩))

private theorem bonds_two_to_one (k : ℕ) (hk : 1 ≤ k) (g : (Fin (k - 1) → Bool) → ℝ) :
    ∑ σI : Fin k → Bool, g (bondsOf σI) = 2 * ∑ s : Fin (k - 1) → Bool, g s := by
  let eB : Bool × (Fin (k - 1) → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun ⟨b0, s⟩ => fun r =>
        xor b0 ((Finset.univ.filter (fun u : Fin (k - 1) => u.val < r.val ∧ s u = false)).card % 2 == 1)
      invFun := fun σI => (σI ⟨0, by omega⟩, bondsOf σI)
      left_inv := by
        rintro ⟨b0, s⟩
        apply Prod.ext
        · dsimp only
          have hfilt : Finset.univ.filter (fun u : Fin (k - 1) => u.val < 0 ∧ s u = false) = ∅ := by ext u; simp
          rw [hfilt]; simp
        · funext r
          unfold bondsOf
          let S1 := Finset.univ.filter (fun u : Fin (k - 1) => u.val < r.val ∧ s u = false)
          let S2 := Finset.univ.filter (fun u : Fin (k - 1) => u.val < r.val + 1 ∧ s u = false)
          cases hsr : s r
          · have hS2 : S2 = insert r S1 := by
              ext u; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hur : u = r
              · subst hur; simp [hsr]
              · have hne : u.val ≠ r.val := fun hv => hur (Fin.ext hv); simp [hur]; omega
            have hcard : S2.card = S1.card + 1 := by rw [hS2, Finset.card_insert_of_notMem (by simp [S1])]
            dsimp only; rw [hsr]
            change (!(xor (xor b0 (S1.card % 2 == 1)) (xor b0 (S2.card % 2 == 1)))) = false
            rw [hcard]; cases b0 <;> rcases Nat.mod_two_eq_zero_or_one S1.card with h | h <;> simp [Nat.add_mod, h]
          · have hS2 : S2 = S1 := by
              ext u; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hur : u = r
              · subst hur; simp [hsr]
              · have hne : u.val ≠ r.val := fun hv => hur (Fin.ext hv)
                constructor <;> rintro ⟨hlt, hs⟩ <;> exact ⟨by omega, hs⟩
            dsimp only; rw [hsr]
            change (!(xor (xor b0 (S1.card % 2 == 1)) (xor b0 (S2.card % 2 == 1)))) = true
            rw [hS2]; cases b0 <;> cases (S1.card % 2 == 1) <;> rfl
      right_inv := by
        intro σI
        have hstep : ∀ (n : ℕ) (hn : n < k),
            xor (σI ⟨0, by omega⟩)
              ((Finset.univ.filter (fun u : Fin (k - 1) => u.val < n ∧ bondsOf σI u = false)).card % 2 == 1) =
              σI ⟨n, hn⟩ := by
          intro n
          induction n with
          | zero =>
            intro _
            have hfilt : Finset.univ.filter (fun u : Fin (k - 1) => u.val < 0 ∧ bondsOf σI u = false) = ∅ := by
              ext u; simp
            rw [hfilt]; simp
          | succ n ih =>
            intro hn
            have hprev := ih (by omega)
            let r : Fin (k - 1) := ⟨n, by omega⟩
            let S1 := Finset.univ.filter (fun u : Fin (k - 1) => u.val < n ∧ bondsOf σI u = false)
            let S2 := Finset.univ.filter (fun u : Fin (k - 1) => u.val < n + 1 ∧ bondsOf σI u = false)
            change xor (σI ⟨0, by omega⟩) (S2.card % 2 == 1) = σI ⟨n + 1, hn⟩
            cases hbr : bondsOf σI r
            · have hS2 : S2 = insert r S1 := by
                ext u; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                by_cases hur : u = r
                · subst hur; simp [r, hbr]
                · have hne : u.val ≠ n := fun hv => hur (Fin.ext hv); simp [hur]; omega
              have hcard : S2.card = S1.card + 1 := by rw [hS2, Finset.card_insert_of_notMem (by simp [S1, r])]
              unfold bondsOf at hbr
              dsimp only [r] at hbr
              rw [hcard]
              rcases Nat.mod_two_eq_zero_or_one S1.card with hm | hm
              · rw [Nat.add_mod, hm]
                change xor (σI ⟨0, by omega⟩) (S1.card % 2 == 1) = σI ⟨n, by omega⟩ at hprev
                rw [hm] at hprev
                cases h1 : σI ⟨0, by omega⟩ <;> cases h2 : σI ⟨n, by omega⟩ <;> cases h3 : σI ⟨n + 1, hn⟩ <;>
                  rw [h2, h3] at hbr <;> rw [h1, h2] at hprev <;> simp at hbr hprev ⊢
              · rw [Nat.add_mod, hm]
                change xor (σI ⟨0, by omega⟩) (S1.card % 2 == 1) = σI ⟨n, by omega⟩ at hprev
                rw [hm] at hprev
                cases h1 : σI ⟨0, by omega⟩ <;> cases h2 : σI ⟨n, by omega⟩ <;> cases h3 : σI ⟨n + 1, hn⟩ <;>
                  rw [h2, h3] at hbr <;> rw [h1, h2] at hprev <;> simp at hbr hprev ⊢
            · have hS2 : S2 = S1 := by
                ext u; simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hur : u = r
                · subst hur; simp [r, hbr]
                · have hne : u.val ≠ n := fun hv => hur (Fin.ext hv)
                  constructor <;> rintro ⟨hlt, hs⟩ <;> exact ⟨by omega, hs⟩
              unfold bondsOf at hbr
              dsimp only [r] at hbr
              rw [hS2]
              change xor (σI ⟨0, by omega⟩) (S1.card % 2 == 1) = σI ⟨n, by omega⟩ at hprev
              cases h1 : σI ⟨0, by omega⟩ <;> cases h2 : σI ⟨n, by omega⟩ <;> cases h3 : σI ⟨n + 1, hn⟩ <;>
                cases h4 : (S1.card % 2 == 1) <;>
                rw [h2, h3] at hbr <;> rw [h1, h2, h4] at hprev <;> simp at hbr hprev ⊢
        funext ⟨n, hn⟩; exact hstep n hn }
  rw [← Equiv.sum_comp eB, Fintype.sum_prod_type]
  have hconst : ∀ b : Bool, ∑ s : Fin (k - 1) → Bool, g (bondsOf (eB (b, s))) = ∑ s : Fin (k - 1) → Bool, g s := by
    intro b; apply Finset.sum_congr rfl; intro s _
    have hinv : bondsOf (eB (b, s)) = s := congrArg Prod.snd (eB.left_inv (b, s))
    rw [hinv]
  simp_rw [hconst]
  simp [two_mul]

private theorem H2_proof : OMA.R_mo_460013_R2.H2 := by
  unfold OMA.R_mo_460013_R2.H2
  intro m
  dsimp only
  intro L j hL hLj
  let N := side m
  have hN : 0 < N := side_pos m
  let B : ℕ → ℝ := fun k => -(∑ s : Fin (k - 1) → Bool, Real.log (intervalDet m k s)) / (4 * 2 ^ (k - 1))
  change |B (L + j) - B L - B j| ≤ Real.log (4 * (L : ℝ))
  have hlog_nonneg : 0 ≤ Real.log (4 * (L : ℝ)) := by
    apply Real.log_nonneg
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  by_cases hj0 : j = 0
  · subst hj0
    have hB0 : B 0 = 0 := by simp [B, intervalDet]
    rw [Nat.add_zero, hB0, sub_self, sub_zero, abs_zero]
    exact hlog_nonneg
  have hj_pos : 1 ≤ j := by omega
  have hL_lt : L < N := by omega
  let joinCfg : (Fin L → Bool) → (Fin (N - L) → Bool) → (Fin N → Bool) :=
    fun x y i => if h : i.val < L then x ⟨i.val, h⟩ else y ⟨i.val - L, by omega⟩
  let eSplit : (Fin L → Bool) × (Fin (N - L) → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun p => joinCfg p.1 p.2
      invFun := fun σ => (fun i => σ ⟨i.val, by omega⟩, fun i => σ ⟨L + i.val, by omega⟩)
      left_inv := by
        rintro ⟨x, y⟩; apply Prod.ext
        · funext i; simp [joinCfg, i.isLt]
        · funext i
          have hnot : ¬ (L + i.val < L) := by omega
          simp [joinCfg, hnot]
      right_inv := by
        intro σ; funext i; by_cases h : i.val < L
        · simp [joinCfg, h]
        · simp only [joinCfg, dif_neg h]
          congr 1; ext; simp; omega }
  let Q : (Fin L → Bool) → (Fin (N - L) → Bool) → ℝ := fun x y => Pspin m (joinCfg x y)
  have hQpos : ∀ x y, 0 < Q x y := fun x y => Pspin_pos m (joinCfg x y)
  have hQlsm : ∀ x x' y y',
      Q x y * Q x' y' ≤ Q (boolOr x x') (boolOr y y') * Q (boolAnd x x') (boolAnd y y') := by
    intro x x' y y'
    have hor : joinCfg (boolOr x x') (boolOr y y') = boolOr (joinCfg x y) (joinCfg x' y') := by
      funext i; by_cases h : i.val < L <;> simp [joinCfg, boolOr, h]
    have hand : joinCfg (boolAnd x x') (boolAnd y y') = boolAnd (joinCfg x y) (joinCfg x' y') := by
      funext i; by_cases h : i.val < L <;> simp [joinCfg, boolAnd, h]
    simp only [Q, hor, hand]
    exact (Pspin_LSM m).2 _ _
  -- Compute exact ratio Q(1, 1) * Q(0, 0) / (Q(0, 1) * Q(1, 0)) <= (4 * L)^4
  have hratio : Q (fun _ => true) (fun _ => true) * Q (fun _ => false) (fun _ => false) ≤
      (4 * (L : ℝ)) ^ 4 * (Q (fun _ => false) (fun _ => true) * Q (fun _ => true) (fun _ => false)) := by
    have h11 : joinCfg (fun _ => true) (fun _ => true) = fun _ => true := by
      funext i; by_cases h : i.val < L <;> simp [joinCfg, h]
    have h00 : joinCfg (fun _ => false) (fun _ => false) = fun _ => false := by
      funext i; by_cases h : i.val < L <;> simp [joinCfg, h]
    have h01_neg : joinCfg (fun _ => false) (fun _ => true) = fun i => !(joinCfg (fun _ => true) (fun _ => false) i) := by
      funext i; by_cases h : i.val < L <;> simp [joinCfg, h]
    have hQ00 : Q (fun _ => false) (fun _ => false) = Q (fun _ => true) (fun _ => true) := by
      simp only [Q, h00, h11]
      have : (fun _ : Fin N => false) = fun i => !((fun _ : Fin N => true) i) := rfl
      rw [this, Pspin_neg]
    have hQ01 : Q (fun _ => false) (fun _ => true) = Q (fun _ => true) (fun _ => false) := by
      simp only [Q, h01_neg]
      exact Pspin_neg m _
    rw [hQ00, hQ01]
    have hq_pos : 0 < (1 + qReal N).det := one_plus_skew_det_pos (qReal N) (qReal_skew N)
    let σ10 := joinCfg (fun _ => true) (fun _ => false)
    have hdet11 : partitionDet (bondKappa hN (fun _ => true)) * (1 + qReal N).det = (2 : ℝ) ^ N := by
      have h1 := partitionDet_eq_psiSpin_sq m (fun _ => true)
      rw [psiSpin_all_true m, one_pow, mul_one] at h1
      exact h1
    let idx1 : Fin N := ⟨L - 1, by omega⟩
    let idx2 : Fin N := ⟨N - 1, by omega⟩
    have hidx_ne : idx1 ≠ idx2 := by
      intro h; have := congrArg Fin.val h; simp [idx1, idx2] at this; omega
    have hS10 : ∀ i : Fin N, bondKappa hN σ10 i = false ↔ i = idx1 ∨ i = idx2 := by
      intro i
      unfold bondKappa dw
      have hσ10_val : ∀ u : Fin N, σ10 u = decide (u.val < L) := by
        intro u; by_cases h : u.val < L <;> simp [σ10, joinCfg, h]
      have hxor : ∀ b1 b2 : Bool, ((!(xor b1 b2)) = false) ↔ b1 ≠ b2 := by
        intro b1 b2; cases b1 <;> cases b2 <;> decide
      by_cases hi : i.val + 1 < N
      · have hnext : nextFin hN i = ⟨i.val + 1, hi⟩ := by unfold nextFin; simp [hi]
        rw [hnext, hσ10_val, hσ10_val, hxor]
        constructor
        · intro hne
          left; ext; dsimp only [idx1]
          by_cases h1 : i.val < L <;> by_cases h2 : i.val + 1 < L
          · exfalso; apply hne; simp [h1, h2]
          · omega
          · omega
          · exfalso; apply hne; simp [h1, h2]
        · rintro (rfl | rfl)
          · simp [idx1, show L - 1 < L by omega, show ¬ (L - 1 + 1 < L) by omega]
          · dsimp only [idx2] at hi; omega
      · have hilast : i = idx2 := Fin.ext (by have := i.isLt; dsimp only [idx2]; omega)
        subst hilast
        have hnext : nextFin hN idx2 = ⟨0, hN⟩ := by
          unfold nextFin; simp only [idx2, show ¬ (N - 1 + 1 < N) by omega, dite_false]
        rw [hnext, hσ10_val, hσ10_val]
        simp [idx2, show ¬ (N - 1 < L) by omega, hL]
    have hdet10 : partitionDet (bondKappa hN σ10) * (1 + qReal N).det =
        (2 : ℝ) ^ N * (qReal N idx1 idx2) ^ 2 := by
      rw [partitionDet_mul_one_add_qReal hN (bondKappa hN σ10) (evenSpin_bondKappa m σ10)]
      congr 1
      let e2 : Fin 2 ≃ {x : Fin N // bondKappa hN σ10 x = false} :=
        { toFun := fun t => if t = 0 then ⟨idx1, (hS10 idx1).mpr (Or.inl rfl)⟩
            else ⟨idx2, (hS10 idx2).mpr (Or.inr rfl)⟩
          invFun := fun ⟨x, hx⟩ => if x = idx1 then 0 else 1
          left_inv := fun t => by fin_cases t <;> simp [hidx_ne.symm]
          right_inv := fun ⟨x, hx⟩ => by
            rcases (hS10 x).mp hx with rfl | rfl
            · simp
            · simp [hidx_ne.symm] }
      rw [← Matrix.det_submatrix_equiv_self e2 _]
      rw [Matrix.det_fin_two]
      have h00 : qReal N idx1 idx1 = 0 := skew_diag_zero (qReal N) (qReal_skew N) idx1
      have h11 : qReal N idx2 idx2 = 0 := skew_diag_zero (qReal N) (qReal_skew N) idx2
      have h21 : qReal N idx2 idx1 = -qReal N idx1 idx2 := skew_swap_entry (qReal N) (qReal_skew N) idx1 idx2
      simp only [Matrix.submatrix_apply, e2, Equiv.coe_fn_mk, ite_true, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ite_false, h00, h11, h21]
      ring
    have hq_lb : 1 / (4 * (L : ℝ)) ≤ |qReal N idx1 idx2| := qReal_sub_symm m L hL hL_lt
    have hq_sq : 1 ≤ (4 * (L : ℝ)) ^ 2 * (qReal N idx1 idx2) ^ 2 := by
      have h4L : 0 < 4 * (L : ℝ) := by positivity
      have h1 : 1 ≤ 4 * (L : ℝ) * |qReal N idx1 idx2| := by
        have := (div_le_iff₀ h4L).mp hq_lb; linarith
      have h2 : 1 ^ 2 ≤ (4 * (L : ℝ) * |qReal N idx1 idx2|) ^ 2 :=
        pow_le_pow_left₀ zero_le_one h1 2
      rw [mul_pow, sq_abs] at h2; linarith
    have hQ11_eq : Q (fun _ => true) (fun _ => true) =
        (2 : ℝ) ^ N / ((1 + qReal N).det * (2 : ℝ) ^ (N + 1)) := by
      simp only [Q, h11, Pspin]
      have hpd := eq_div_of_mul_eq hq_pos.ne' hdet11
      rw [hpd, div_div]
    have hQ10_eq : Q (fun _ => true) (fun _ => false) =
        (2 : ℝ) ^ N * (qReal N idx1 idx2) ^ 2 / ((1 + qReal N).det * (2 : ℝ) ^ (N + 1)) := by
      simp only [Q, Pspin]
      change partitionDet (bondKappa hN σ10) / (2 : ℝ) ^ (N + 1) = _
      have hpd := eq_div_of_mul_eq hq_pos.ne' hdet10
      rw [hpd, div_div]
    rw [hQ11_eq, hQ10_eq]
    have hbase : 0 ≤ (2 : ℝ) ^ N / ((1 + qReal N).det * (2 : ℝ) ^ (N + 1)) := by positivity
    have hsq_bound : 1 ≤ (4 * (L : ℝ)) ^ 4 * ((qReal N idx1 idx2) ^ 2 * (qReal N idx1 idx2) ^ 2) := by
      have h2 := mul_le_mul hq_sq hq_sq zero_le_one (by positivity)
      linarith
    have hfactor : ((2 : ℝ) ^ N / ((1 + qReal N).det * (2 : ℝ) ^ (N + 1))) *
        ((2 : ℝ) ^ N / ((1 + qReal N).det * (2 : ℝ) ^ (N + 1))) ≤
        (4 * (L : ℝ)) ^ 4 * (((2 : ℝ) ^ N * (qReal N idx1 idx2) ^ 2 / ((1 + qReal N).det * (2 : ℝ) ^ (N + 1))) *
          ((2 : ℝ) ^ N * (qReal N idx1 idx2) ^ 2 / ((1 + qReal N).det * (2 : ℝ) ^ (N + 1)))) := by
      have hrew : (4 * (L : ℝ)) ^ 4 *
          (((2 : ℝ) ^ N * (qReal N idx1 idx2) ^ 2 / ((1 + qReal N).det * (2 : ℝ) ^ (N + 1))) *
            ((2 : ℝ) ^ N * (qReal N idx1 idx2) ^ 2 / ((1 + qReal N).det * (2 : ℝ) ^ (N + 1)))) =
          ((4 * (L : ℝ)) ^ 4 * ((qReal N idx1 idx2) ^ 2 * (qReal N idx1 idx2) ^ 2)) *
            (((2 : ℝ) ^ N / ((1 + qReal N).det * (2 : ℝ) ^ (N + 1))) *
              ((2 : ℝ) ^ N / ((1 + qReal N).det * (2 : ℝ) ^ (N + 1)))) := by ring
      rw [hrew]
      nlinarith [mul_nonneg hbase hbase]
    exact hfactor
  -- Pairwise bound Q x y * Q x' y' <= (4 * L)^4 * Q x y' * Q x' y
  have hpair_bound : ∀ x x' y y', Q x y * Q x' y' ≤ (4 * (L : ℝ)) ^ 4 * (Q x y' * Q x' y) :=
    pair_bound_of_ratio Q hQpos hQlsm hratio
  have hsumQ : ∑ x : Fin L → Bool, ∑ y : Fin (N - L) → Bool, Q x y = 1 := by
    rw [← Fintype.sum_prod_type']
    have h1 := Equiv.sum_comp eSplit (Pspin m)
    rw [sum_Pspin_eq_one m] at h1
    exact h1
  -- Marginalize to A = [0, L), B_set = [L, L+j)
  let S_z (z : Fin j → Bool) : Finset (Fin (N - L) → Bool) :=
    Finset.univ.filter (fun y : Fin (N - L) → Bool => ∀ r : Fin j, y ⟨r.val, by omega⟩ = z r)
  let P_AB (x : Fin L → Bool) (z : Fin j → Bool) : ℝ := ∑ y ∈ S_z z, Q x y
  let P_A (x : Fin L → Bool) : ℝ := ∑ y : Fin (N - L) → Bool, Q x y
  let P_B (z : Fin j → Bool) : ℝ := ∑ x : Fin L → Bool, ∑ y ∈ S_z z, Q x y
  have hS_z_ne : ∀ z : Fin j → Bool, (S_z z).Nonempty := by
    intro z
    refine ⟨fun i => if h : i.val < j then z ⟨i.val, h⟩ else false, ?_⟩
    simp [S_z]
  have hPAB_pos : ∀ x z, 0 < P_AB x z := fun x z =>
    Finset.sum_pos (fun y _ => hQpos x y) (hS_z_ne z)
  have hPA_pos : ∀ x, 0 < P_A x := fun x =>
    Finset.sum_pos (fun y _ => hQpos x y) ⟨fun _ => false, Finset.mem_univ _⟩
  have hPB_pos : ∀ z, 0 < P_B z := fun z =>
    Finset.sum_pos (fun x _ => hPAB_pos x z) ⟨fun _ => false, Finset.mem_univ _⟩
  have hm_upper : ∀ x z, P_AB x z ≤ (4 * (L : ℝ)) ^ 4 * (P_A x * P_B z) := fun x z =>
    (marginal_bounds_of_pair_bound Q hsumQ hpair_bound (S_z z) x).1
  have hm_lower : ∀ x z, P_A x * P_B z ≤ (4 * (L : ℝ)) ^ 4 * P_AB x z := fun x z =>
    (marginal_bounds_of_pair_bound Q hsumQ hpair_bound (S_z z) x).2
  -- Connect P_AB, P_A, P_B to intervalDet via interval_marginal
  let joinXZ (x : Fin L → Bool) (z : Fin j → Bool) : Fin (L + j) → Bool :=
    fun r => if h : r.val < L then x ⟨r.val, h⟩ else z ⟨r.val - L, by omega⟩
  have hPAB_eq : ∀ x z, P_AB x z = intervalDet m (L + j) (bondsOf (joinXZ x z)) / (2 : ℝ) ^ (L + j) := by
    intro x z
    have hmarg := interval_marginal m 0 (L + j) (by omega) (by omega) (joinXZ x z)
    unfold bondsOf
    rw [← hmarg]
    unfold P_AB Q
    apply Finset.sum_nbij (fun y => joinCfg x y)
    · intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
      by_cases hr : r.val < L
      · simp [joinCfg, joinXZ, hr]
      · simp only [joinCfg, joinXZ, Nat.zero_add, dif_neg hr]
        exact hy' ⟨r.val - L, by omega⟩
    · intro y₁ _ y₂ _ heq
      funext i
      have := congrFun heq ⟨L + i.val, by omega⟩
      have hnot : ¬ (L + i.val < L) := by omega
      simpa [joinCfg, hnot] using this
    · intro σ hσ
      have hσ' := (Finset.mem_filter.mp hσ).2
      refine ⟨fun i => σ ⟨L + i.val, by omega⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
        have := hσ' ⟨L + r.val, by omega⟩
        have hnot : ¬ (L + r.val < L) := by omega
        simpa [joinXZ, hnot] using this
      · funext i
        by_cases hi : i.val < L
        · simp only [joinCfg, dif_pos hi]
          have := hσ' ⟨i.val, by omega⟩
          simpa [joinXZ, hi] using this.symm
        · simp only [joinCfg, dif_neg hi]
          congr 1; ext; simp; omega
    · intro y _; rfl
  have hPA_eq : ∀ x, P_A x = intervalDet m L (bondsOf x) / (2 : ℝ) ^ L := by
    intro x
    have hmarg := interval_marginal m 0 L hL (by omega) x
    unfold bondsOf
    rw [← hmarg]
    unfold P_A Q
    apply Finset.sum_nbij (fun y => joinCfg x y)
    · intro y _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
      simp [joinCfg, r.isLt]
    · intro y₁ _ y₂ _ heq
      funext i
      have := congrFun heq ⟨L + i.val, by omega⟩
      have hnot : ¬ (L + i.val < L) := by omega
      simpa [joinCfg, hnot] using this
    · intro σ hσ
      have hσ' := (Finset.mem_filter.mp hσ).2
      refine ⟨fun i => σ ⟨L + i.val, by omega⟩, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hi : i.val < L
      · simp only [joinCfg, dif_pos hi]
        simpa using (hσ' ⟨i.val, hi⟩).symm
      · simp only [joinCfg, dif_neg hi]; congr 1; ext; simp; omega
    · intro y _; rfl
  have hPB_eq : ∀ z, P_B z = intervalDet m j (bondsOf z) / (2 : ℝ) ^ j := by
    intro z
    have hmarg := interval_marginal m L j hj_pos hLj z
    unfold bondsOf
    rw [← hmarg]
    unfold P_B Q
    rw [← Finset.sum_product']
    apply Finset.sum_nbij (fun p : (Fin L → Bool) × (Fin (N - L) → Bool) => joinCfg p.1 p.2)
    · rintro ⟨x, y⟩ hp
      have hy' := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩
      have hnot : ¬ (L + r.val < L) := by omega
      simpa [joinCfg, hnot] using hy' r
    · rintro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      exact eSplit.injective heq
    · intro σ hσ
      have hσ' := (Finset.mem_filter.mp hσ).2
      refine ⟨eSplit.symm σ, ?_, eSplit.apply_symm_apply σ⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r => ?_⟩⟩
      simpa [eSplit] using hσ' r
    · rintro ⟨x, y⟩ _; rfl
  -- Pointwise log bound
  have hlog_pt : ∀ x z,
      |Real.log (intervalDet m (L + j) (bondsOf (joinXZ x z))) -
        Real.log (intervalDet m L (bondsOf x)) -
        Real.log (intervalDet m j (bondsOf z))| ≤ 4 * Real.log (4 * (L : ℝ)) := by
    intro x z
    have hAB_pos : 0 < intervalDet m (L + j) (bondsOf (joinXZ x z)) := by
      have hp := hPAB_pos x z; rw [hPAB_eq] at hp
      exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ (L + j))).mp hp
    have hA_pos : 0 < intervalDet m L (bondsOf x) := by
      have hp := hPA_pos x; rw [hPA_eq] at hp
      exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)).mp hp
    have hB_pos : 0 < intervalDet m j (bondsOf z) := by
      have hp := hPB_pos z; rw [hPB_eq] at hp
      exact (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)).mp hp
    have hdiff_eq : Real.log (intervalDet m (L + j) (bondsOf (joinXZ x z))) -
        Real.log (intervalDet m L (bondsOf x)) - Real.log (intervalDet m j (bondsOf z)) =
        Real.log (P_AB x z) - Real.log (P_A x) - Real.log (P_B z) := by
      rw [hPAB_eq, hPA_eq, hPB_eq,
        Real.log_div hAB_pos.ne' (by positivity),
        Real.log_div hA_pos.ne' (by positivity),
        Real.log_div hB_pos.ne' (by positivity),
        pow_add, Real.log_mul (by positivity) (by positivity)]
      ring
    rw [hdiff_eq, abs_le]
    have h4L : 0 < 4 * (L : ℝ) := by positivity
    have hup := Real.log_le_log (hPAB_pos x z) (hm_upper x z)
    rw [Real.log_mul (by positivity) (mul_pos (hPA_pos x) (hPB_pos z)).ne',
      Real.log_pow, Real.log_mul (hPA_pos x).ne' (hPB_pos z).ne'] at hup
    have hlo := Real.log_le_log (mul_pos (hPA_pos x) (hPB_pos z)) (hm_lower x z)
    rw [Real.log_mul (hPA_pos x).ne' (hPB_pos z).ne',
      Real.log_mul (by positivity) (hPAB_pos x z).ne', Real.log_pow] at hlo
    push_cast at hup hlo
    constructor <;> linarith
  -- Average over all (x, z) using 2-to-1 property of bondsOf
  let eXZ : (Fin L → Bool) × (Fin j → Bool) ≃ (Fin (L + j) → Bool) :=
    { toFun := fun p => joinXZ p.1 p.2
      invFun := fun σ => (fun i => σ ⟨i.val, by omega⟩, fun i => σ ⟨L + i.val, by omega⟩)
      left_inv := by
        rintro ⟨x, z⟩; apply Prod.ext
        · funext i; simp [joinXZ, i.isLt]
        · funext i
          have hnot : ¬ (L + i.val < L) := by omega
          simp [joinXZ, hnot]
      right_inv := by
        intro σ; funext i; by_cases h : i.val < L
        · simp [joinXZ, h]
        · simp only [joinXZ, dif_neg h]; congr 1; ext; simp; omega }
  have hsum_AB : ∑ x : Fin L → Bool, ∑ z : Fin j → Bool,
      Real.log (intervalDet m (L + j) (bondsOf (joinXZ x z))) =
      2 * ∑ s : Fin (L + j - 1) → Bool, Real.log (intervalDet m (L + j) s) := by
    rw [← Fintype.sum_prod_type']
    have h1 := Equiv.sum_comp eXZ (fun σ => Real.log (intervalDet m (L + j) (bondsOf σ)))
    have h2 := bonds_two_to_one (L + j) (by omega) (fun s => Real.log (intervalDet m (L + j) s))
    rw [h2] at h1
    exact h1
  have hsum_A : ∑ x : Fin L → Bool, ∑ _z : Fin j → Bool,
      Real.log (intervalDet m L (bondsOf x)) =
      (2 : ℝ) ^ j * (2 * ∑ s : Fin (L - 1) → Bool, Real.log (intervalDet m L s)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
    exact congrArg ((2 : ℝ) ^ j * ·) (bonds_two_to_one L hL (fun s => Real.log (intervalDet m L s)))
  have hsum_B : ∑ _x : Fin L → Bool, ∑ z : Fin j → Bool,
      Real.log (intervalDet m j (bondsOf z)) =
      (2 : ℝ) ^ L * (2 * ∑ s : Fin (j - 1) → Bool, Real.log (intervalDet m j s)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact congrArg ((2 : ℝ) ^ L * ·) (bonds_two_to_one j hj_pos (fun s => Real.log (intervalDet m j s)))
  have hB_diff : B (L + j) - B L - B j =
      -(∑ x : Fin L → Bool, ∑ z : Fin j → Bool,
        (Real.log (intervalDet m (L + j) (bondsOf (joinXZ x z))) -
          Real.log (intervalDet m L (bondsOf x)) -
          Real.log (intervalDet m j (bondsOf z)))) / (4 * (2 : ℝ) ^ (L + j)) := by
    simp_rw [Finset.sum_sub_distrib, hsum_AB, hsum_A, hsum_B]
    have hpow_AB : (2 : ℝ) ^ (L + j) = 2 * (2 : ℝ) ^ (L + j - 1) := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    have hpow_L : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    have hpow_j : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      rw [mul_comm, ← pow_succ]; congr 1; omega
    have h1 : (2 : ℝ) ^ (L + j - 1) ≠ 0 := by positivity
    have h2 : (2 : ℝ) ^ (L - 1) ≠ 0 := by positivity
    have h3 : (2 : ℝ) ^ (j - 1) ≠ 0 := by positivity
    have h4 : (2 : ℝ) ^ L ≠ 0 := by positivity
    have h5 : (2 : ℝ) ^ j ≠ 0 := by positivity
    have ht1 : (2 * ∑ s : Fin (L + j - 1) → Bool, Real.log (intervalDet m (L + j) s)) /
        (4 * (2 : ℝ) ^ (L + j)) =
        (∑ s : Fin (L + j - 1) → Bool, Real.log (intervalDet m (L + j) s)) /
        (4 * (2 : ℝ) ^ (L + j - 1)) := by
      rw [hpow_AB]; field_simp [h1]
    have ht2 : ((2 : ℝ) ^ j * (2 * ∑ s : Fin (L - 1) → Bool, Real.log (intervalDet m L s))) /
        (4 * (2 : ℝ) ^ (L + j)) =
        (∑ s : Fin (L - 1) → Bool, Real.log (intervalDet m L s)) /
        (4 * (2 : ℝ) ^ (L - 1)) := by
      rw [pow_add, hpow_L]; field_simp [h2, h5]
    have ht3 : ((2 : ℝ) ^ L * (2 * ∑ s : Fin (j - 1) → Bool, Real.log (intervalDet m j s))) /
        (4 * (2 : ℝ) ^ (L + j)) =
        (∑ s : Fin (j - 1) → Bool, Real.log (intervalDet m j s)) /
        (4 * (2 : ℝ) ^ (j - 1)) := by
      rw [pow_add, hpow_j]; field_simp [h3, h4]
    unfold B
    rw [neg_div, neg_div, neg_div, ← ht1, ← ht2, ← ht3]
    ring
  rw [hB_diff, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * (2 : ℝ) ^ (L + j))]
  rw [div_le_iff₀ (by positivity)]
  calc |∑ x : Fin L → Bool, ∑ z : Fin j → Bool,
          (Real.log (intervalDet m (L + j) (bondsOf (joinXZ x z))) -
            Real.log (intervalDet m L (bondsOf x)) -
            Real.log (intervalDet m j (bondsOf z)))|
      ≤ ∑ x : Fin L → Bool, |∑ z : Fin j → Bool,
          (Real.log (intervalDet m (L + j) (bondsOf (joinXZ x z))) -
            Real.log (intervalDet m L (bondsOf x)) -
            Real.log (intervalDet m j (bondsOf z)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin L → Bool, ∑ z : Fin j → Bool,
          |Real.log (intervalDet m (L + j) (bondsOf (joinXZ x z))) -
            Real.log (intervalDet m L (bondsOf x)) -
            Real.log (intervalDet m j (bondsOf z))| := by
        apply Finset.sum_le_sum; intro x _; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Fin L → Bool, ∑ _z : Fin j → Bool, (4 * Real.log (4 * (L : ℝ))) := by
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro z _
        exact hlog_pt x z
    _ = Real.log (4 * (L : ℝ)) * (4 * (2 : ℝ) ^ (L + j)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        rw [pow_add]; ring

end OMA.P_mo_460013_R2_H2

theorem OMA.solution : OMA.R_mo_460013_R2.H2 := OMA.P_mo_460013_R2_H2.H2_proof
