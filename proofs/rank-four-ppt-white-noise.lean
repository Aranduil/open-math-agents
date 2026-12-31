import OMAStatements.S_rank_four_ppt_white_noise
import Mathlib

-- Problem: rank-four-ppt-white-noise
-- Upstream: 
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Dis
open OMA.S_rank_four_ppt_white_noise
open scoped Matrix ComplexOrder

def sg (i : Qubit3) : ℤ := (-1) ^ ((i 0).val + (i 1).val + (i 2).val)

/-- 24 times the counterexample: `3 + 2 XXX + 2 YYY + ZZZ`. -/
def Rz : Matrix Qubit3 Qubit3 GaussianInt := Matrix.of fun i j =>
  if i = j then ⟨3 + sg i, 0⟩
  else if i 0 ≠ j 0 ∧ i 1 ≠ j 1 ∧ i 2 ≠ j 2 then ⟨2, 2 * sg i⟩ else 0

def ptz (r : Fin 3) (A : Matrix Qubit3 Qubit3 GaussianInt) : Matrix Qubit3 Qubit3 GaussianInt :=
  Matrix.of fun i j => A (Function.update i r (j r)) (Function.update j r (i r))

theorem sq0 : ∀ i j, (∑ k, star (Rz k i) * Rz k j) = 6 * Rz i j := by decide +kernel
theorem sqr : ∀ r i j, (∑ k, star (ptz r Rz k i) * ptz r Rz k j) = 6 * ptz r Rz i j := by
  decide +kernel
theorem sqn : ∀ i j, (∑ k, Rz i k * Rz k j) = 6 * Rz i j := by decide +kernel
theorem trz : ∑ i, Rz i i = 24 := by decide +kernel

noncomputable def toC (A : Matrix Qubit3 Qubit3 GaussianInt) : Matrix Qubit3 Qubit3 ℂ :=
  Matrix.of fun i j => (1 / 24 : ℂ) * GaussianInt.toComplex (A i j)

theorem psd (A : Matrix Qubit3 Qubit3 GaussianInt)
    (h : ∀ i j, (∑ k, star (A k i) * A k j) = 6 * A i j) : (toC A).PosSemidef := by
  have e : toC A = (4 : ℝ) • ((toC A)ᴴ * toC A) := by
    ext i j
    have h1 := congrArg GaussianInt.toComplex (h i j)
    simp only [map_sum, map_mul, GaussianInt.toComplex_star, map_ofNat] at h1
    have h2 : ((toC A)ᴴ * toC A) i j = (1 / 576 : ℂ) *
        ∑ k, (starRingEnd ℂ) (GaussianInt.toComplex (A k i)) * GaussianInt.toComplex (A k j) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [toC, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', RCLike.star_def,
        map_div₀, map_one, map_ofNat]
      ring
    rw [Matrix.smul_apply, h2, h1, Complex.real_smul]
    simp only [toC, Matrix.of_apply]
    push_cast
    ring
  rw [e]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (by norm_num)

theorem tr1 : (toC Rz).trace = 1 := by
  have h1 := congrArg GaussianInt.toComplex trz
  simp only [map_sum, map_ofNat] at h1
  simp only [Matrix.trace, Matrix.diag, toC, Matrix.of_apply, ← Finset.mul_sum, h1]
  norm_num

theorem rk : (toC Rz).rank = 4 := by
  have hi : IsIdempotentElem ((4 : ℂ) • toC Rz) := by
    ext i j
    have h1 := congrArg GaussianInt.toComplex (sqn i j)
    simp only [map_sum, map_mul, map_ofNat] at h1
    have h2 : (((4 : ℂ) • toC Rz) * ((4 : ℂ) • toC Rz)) i j = (1 / 36 : ℂ) *
        ∑ k, GaussianInt.toComplex (Rz i k) * GaussianInt.toComplex (Rz k j) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [toC, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      ring
    rw [h2, h1]
    simp only [toC, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    ring
  have hr : (toC Rz).rank = ((4 : ℂ) • toC Rz).rank := by
    apply le_antisymm
    · have : toC Rz = ((4 : ℂ) • toC Rz) * ((1 / 4 : ℂ) • (1 : Matrix Qubit3 Qubit3 ℂ)) := by
        rw [Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num
      conv_lhs => rw [this]
      exact Matrix.rank_mul_le_left _ _
    · have : (4 : ℂ) • toC Rz = toC Rz * ((4 : ℂ) • (1 : Matrix Qubit3 Qubit3 ℂ)) := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      rw [this]
      exact Matrix.rank_mul_le_left _ _
  rw [hr]
  have hl : IsIdempotentElem (Matrix.toLin' ((4 : ℂ) • toC Rz)) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hi]
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ hl).trace
  rw [Matrix.trace_toLin'_eq, Matrix.trace_smul, tr1] at ht
  have : ((4 : ℂ) • toC Rz).rank = Module.finrank ℂ (LinearMap.range (Matrix.toLin' ((4 : ℂ) • toC Rz))) := rfl
  rw [this]
  have h4 : ((Module.finrank ℂ (LinearMap.range (Matrix.toLin' ((4 : ℂ) • toC Rz))) : ℕ) : ℂ) = (4 : ℕ) := by
    rw [← ht]; norm_num
  exact_mod_cast h4

/-- Real part of the trace against `XXX + YYY + ZZZ`. -/
def f (N : Matrix Qubit3 Qubit3 ℂ) : ℝ :=
  (N ![0,0,0] ![0,0,0]).re - (N ![0,0,1] ![0,0,1]).re - (N ![0,1,0] ![0,1,0]).re
  + (N ![0,1,1] ![0,1,1]).re - (N ![1,0,0] ![1,0,0]).re + (N ![1,0,1] ![1,0,1]).re
  + (N ![1,1,0] ![1,1,0]).re - (N ![1,1,1] ![1,1,1]).re
  + (N ![0,0,0] ![1,1,1]).re + (N ![0,0,1] ![1,1,0]).re + (N ![0,1,0] ![1,0,1]).re
  + (N ![0,1,1] ![1,0,0]).re + (N ![1,0,0] ![0,1,1]).re + (N ![1,0,1] ![0,1,0]).re
  + (N ![1,1,0] ![0,0,1]).re + (N ![1,1,1] ![0,0,0]).re
  + (N ![0,0,0] ![1,1,1]).im - (N ![0,0,1] ![1,1,0]).im - (N ![0,1,0] ![1,0,1]).im
  + (N ![0,1,1] ![1,0,0]).im - (N ![1,0,0] ![0,1,1]).im + (N ![1,0,1] ![0,1,0]).im
  + (N ![1,1,0] ![0,0,1]).im - (N ![1,1,1] ![0,0,0]).im

theorem bloch (p q r s : ℝ) (h : p ^ 2 + q ^ 2 + (r ^ 2 + s ^ 2) = 1) :
    (2 * (p * r + q * s)) ^ 2 + (2 * (p * s - q * r)) ^ 2
      + (p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) ^ 2 = 1 := by
  have : (2 * (p * r + q * s)) ^ 2 + (2 * (p * s - q * r)) ^ 2
      + (p ^ 2 + q ^ 2 - r ^ 2 - s ^ 2) ^ 2 = (p ^ 2 + q ^ 2 + (r ^ 2 + s ^ 2)) ^ 2 := by ring
  rw [this, h]; norm_num

theorem tri (x y z : ℝ) (hz : z ^ 2 ≤ 1) : x * y * z ≤ (x ^ 2 + y ^ 2) / 2 := by
  have h1 : (x * z) ^ 2 ≤ x ^ 2 := by nlinarith [sq_nonneg x]
  nlinarith [sq_nonneg (x * z - y)]

theorem unit2 (a : Fin 2 → ℂ) (h : IsUnitVec2 a) :
    (a 0).re ^ 2 + (a 0).im ^ 2 + ((a 1).re ^ 2 + (a 1).im ^ 2) = 1 := by
  unfold IsUnitVec2 at h
  rw [Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply] at h
  linarith

theorem fprod (a b c : Fin 2 → ℂ) (ha : IsUnitVec2 a) (hb : IsUnitVec2 b) (hc : IsUnitVec2 c) :
    f (productProjector a b c) ≤ 1 := by
  have A := bloch _ _ _ _ (unit2 a ha)
  have B := bloch _ _ _ _ (unit2 b hb)
  have C := bloch _ _ _ _ (unit2 c hc)
  have key : f (productProjector a b c) =
      (2 * ((a 0).re * (a 1).re + (a 0).im * (a 1).im))
        * (2 * ((b 0).re * (b 1).re + (b 0).im * (b 1).im))
        * (2 * ((c 0).re * (c 1).re + (c 0).im * (c 1).im))
      + (2 * ((a 0).re * (a 1).im - (a 0).im * (a 1).re))
        * (2 * ((b 0).re * (b 1).im - (b 0).im * (b 1).re))
        * (2 * ((c 0).re * (c 1).im - (c 0).im * (c 1).re))
      + ((a 0).re ^ 2 + (a 0).im ^ 2 - (a 1).re ^ 2 - (a 1).im ^ 2)
        * ((b 0).re ^ 2 + (b 0).im ^ 2 - (b 1).re ^ 2 - (b 1).im ^ 2)
        * ((c 0).re ^ 2 + (c 0).im ^ 2 - (c 1).re ^ 2 - (c 1).im ^ 2) := by
    simp only [f, productProjector, productVec, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, RCLike.star_def, map_mul, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [key]
  generalize 2 * ((a 0).re * (a 1).re + (a 0).im * (a 1).im) = x1 at *
  generalize 2 * ((b 0).re * (b 1).re + (b 0).im * (b 1).im) = x2 at *
  generalize 2 * ((c 0).re * (c 1).re + (c 0).im * (c 1).im) = x3 at *
  generalize 2 * ((a 0).re * (a 1).im - (a 0).im * (a 1).re) = y1 at *
  generalize 2 * ((b 0).re * (b 1).im - (b 0).im * (b 1).re) = y2 at *
  generalize 2 * ((c 0).re * (c 1).im - (c 0).im * (c 1).re) = y3 at *
  generalize (a 0).re ^ 2 + (a 0).im ^ 2 - (a 1).re ^ 2 - (a 1).im ^ 2 = z1 at *
  generalize (b 0).re ^ 2 + (b 0).im ^ 2 - (b 1).re ^ 2 - (b 1).im ^ 2 = z2 at *
  generalize (c 0).re ^ 2 + (c 0).im ^ 2 - (c 1).re ^ 2 - (c 1).im ^ 2 = z3 at *
  have h1 := tri x1 x2 x3 (by nlinarith [sq_nonneg y3, sq_nonneg z3])
  have h2 := tri y1 y2 y3 (by nlinarith [sq_nonneg x3, sq_nonneg z3])
  have h3 := tri z1 z2 z3 (by nlinarith [sq_nonneg x3, sq_nonneg y3])
  linarith

theorem fsep (N : Matrix Qubit3 Qubit3 ℂ) (h : IsFullySeparable N) : f N ≤ 1 := by
  have hc : Convex ℝ {N : Matrix Qubit3 Qubit3 ℂ | f N ≤ 1} := by
    refine convex_halfSpace_le (f := f) ⟨?_, ?_⟩ 1
    · intro x y
      simp only [f, Matrix.add_apply, Complex.add_re, Complex.add_im]; ring
    · intro c x
      simp only [f, Matrix.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring
  refine convexHull_min ?_ hc h
  rintro P ⟨a, b, c, ha, hb, hc, rfl⟩
  exact fprod a b c ha hb hc

theorem fmix (l : ℝ) : f (whiteNoiseMix l (toC Rz)) = (1 - l) * (5 / 3) := by
  have e : ∀ i j, whiteNoiseMix l (toC Rz) i j =
      (((1 - l) / 24 : ℝ) : ℂ) * GaussianInt.toComplex (Rz i j)
        + ((l / 8 : ℝ) : ℂ) * (if i = j then 1 else 0) := by
    intro i j
    simp only [whiteNoiseMix, toC, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply, smul_eq_mul]
    push_cast; ring
  simp only [f, e, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  simp [Rz, sg]
  ring

end OMA.Dis

theorem OMA.disproof : ¬ (type_of% @OMA.S_rank_four_ppt_white_noise.main) := by
  intro h
  have hp : OMA.S_rank_four_ppt_white_noise.IsPPTDensityMatrix (OMA.Dis.toC OMA.Dis.Rz) :=
    ⟨OMA.Dis.psd _ OMA.Dis.sq0, OMA.Dis.tr1, fun r => OMA.Dis.psd (OMA.Dis.ptz r OMA.Dis.Rz) (OMA.Dis.sqr r)⟩
  have h1 := OMA.Dis.fsep _ (h _ hp OMA.Dis.rk)
  rw [OMA.Dis.fmix, OMA.S_rank_four_ppt_white_noise.lambda0] at h1
  have h2 : (Real.sqrt 2)⁻¹ ≤ 3 / 5 := by linarith
  have h3 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h4 : Real.sqrt 2 * (Real.sqrt 2)⁻¹ = 1 := mul_inv_cancel₀ h3.ne'
  have h5 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith
