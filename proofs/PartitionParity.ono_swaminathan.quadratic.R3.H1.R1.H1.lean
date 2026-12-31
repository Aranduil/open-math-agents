import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1
import Mathlib

/-!
水平六的行列式对应、CM 轨道与分拆数级数部分改编自
AxiomMath/NewmanParity (bf2d976)，由 AxiomProver 完成的
Prescribing the parity of partition numbers 形式化项目。
这里直接配对正负迹，再由 Euler 五边形数递推辨认模二首项。
-/
section P0
open UpperHalfPlane
namespace NewmanParity
abbrev newSL (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det = 1) : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨A,h⟩
noncomputable def levelThreeAnalyticT (z : ℍ) : ℂ :=
  (ModularForm.eta (z : ℂ) / ModularForm.eta (3 * (z : ℂ))) ^ 12
noncomputable def lvlSixAnalyticU (z : ℍ) : ℂ :=
  (ModularForm.eta (z : ℂ) * ModularForm.eta (2 * (z : ℂ)) /
    (ModularForm.eta (3 * (z : ℂ)) * ModularForm.eta (6 * (z : ℂ)))) ^ 4
noncomputable def lvlSixAnalyticJ (z : ℍ) : ℂ :=
  lvlSixAnalyticU z + 4 + 81 / lvlSixAnalyticU z
theorem eta_pos_scale_ne_zero (z : ℍ) (r : ℝ) (hr : 0 < r) :
    ModularForm.eta ((r : ℂ) * (z : ℂ)) ≠ 0 := by
  apply ModularForm.eta_ne_zero
  change 0 < (((r : ℂ) * (z : ℂ))).im
  simpa [Complex.mul_im] using mul_pos hr z.coe_im_pos
theorem lvlSixAnalyticU_ne_zero (z : ℍ) : lvlSixAnalyticU z ≠ 0 := by
  have h₁ : ModularForm.eta (z : ℂ) ≠ 0 := ModularForm.eta_ne_zero z.coe_im_pos
  have h₂ : ModularForm.eta (2 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 2 (by norm_num)
  have h₃ : ModularForm.eta (3 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 3 (by norm_num)
  have h₆ : ModularForm.eta (6 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 6 (by norm_num)
  exact pow_ne_zero _ (div_ne_zero (mul_ne_zero h₁ h₂) (mul_ne_zero h₃ h₆))
theorem levelThreeAnalyticT_mul_double (z : ℍ) :
    levelThreeAnalyticT z *
        (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12 =
      lvlSixAnalyticU z ^ 3 := by
  rw [levelThreeAnalyticT, lvlSixAnalyticU, ← pow_mul, ← mul_pow, div_mul_div_comm]
noncomputable def etaProductAnalytic (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))
theorem qParam_nat_mul (k : ℕ) (z : ℂ) :
    Function.Periodic.qParam 1 ((k : ℂ) * z) = (Function.Periodic.qParam 1 z) ^ k := by
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  ring
noncomputable def etaRatioAnalytic (k : ℕ) (q : ℂ) : ℂ :=
  etaProductAnalytic (q ^ k) / etaProductAnalytic (q ^ (3 * k))
theorem qParam_pow_mul_etaRatioAnalytic (k : ℕ) (z : ℍ) :
    let q := Function.Periodic.qParam 1 (z : ℂ)
    q ^ k * (ModularForm.eta ((k : ℂ) * (z : ℂ)) /
      ModularForm.eta (((3 * k : ℕ) : ℂ) * (z : ℂ))) ^ 12 = etaRatioAnalytic k q ^ 12 := by
  dsimp only
  let q := Function.Periodic.qParam 1 (z : ℂ)
  let a (j : ℕ) := Function.Periodic.qParam 24 ((j : ℂ) * (z : ℂ))
  have heta (j : ℕ) : ModularForm.eta ((j : ℂ) * (z : ℂ)) = a j * etaProductAnalytic (q ^ j) := by
    unfold ModularForm.eta ModularForm.eta_q etaProductAnalytic
    rw [show Function.Periodic.qParam 1 ((j : ℂ) * (z : ℂ)) = q ^ j from qParam_nat_mul j z]
  have hmono : q ^ k * (a k / a (3 * k)) ^ 12 = 1 := by
    dsimp only [a, q, Function.Periodic.qParam]
    simp only [← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_nat_mul]
    convert Complex.exp_zero using 1
    push_cast
    ring_nf
  change q ^ k * (ModularForm.eta ((k : ℂ) * (z : ℂ)) /
    ModularForm.eta (((3 * k : ℕ) : ℂ) * (z : ℂ))) ^ 12 = _
  rw [heta, heta, etaRatioAnalytic, mul_div_mul_comm, mul_pow, ← mul_assoc, hmono, one_mul]
theorem qParam_mul_levelThreeAnalyticT (z : ℍ) :
    let q := Function.Periodic.qParam 1 (z : ℂ)
    q * levelThreeAnalyticT z = etaRatioAnalytic 1 q ^ 12 := by
  simpa [levelThreeAnalyticT] using qParam_pow_mul_etaRatioAnalytic 1 z
theorem qParam_sq_mul_doubleLevelThreeAnalyticT (z : ℍ) :
    let q := Function.Periodic.qParam 1 (z : ℂ)
    q ^ 2 * (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12 =
      etaRatioAnalytic 2 q ^ 12 := by
  simpa using qParam_pow_mul_etaRatioAnalytic 2 z
noncomputable def lvlSixRegularAnalyticU (q : ℂ) : ℂ :=
  (etaProductAnalytic q * etaProductAnalytic (q ^ 2) /
    (etaProductAnalytic (q ^ 3) * etaProductAnalytic (q ^ 6))) ^ 4
theorem qParam_mul_lvlSixAnalyticU (z : ℍ) :
    let q := Function.Periodic.qParam 1 (z : ℂ)
    q * lvlSixAnalyticU z = lvlSixRegularAnalyticU q := by
  let q := Function.Periodic.qParam 1 (z : ℂ)
  let a (k : ℕ) := Function.Periodic.qParam 24 ((k : ℂ) * (z : ℂ))
  have heta (k : ℕ) : ModularForm.eta ((k : ℂ) * (z : ℂ)) = a k * etaProductAnalytic (q ^ k) := by
    unfold ModularForm.eta ModularForm.eta_q etaProductAnalytic
    rw [show Function.Periodic.qParam 1 ((k : ℂ) * (z : ℂ)) = q ^ k from qParam_nat_mul k z]
  have hmono : q * (a 1 * a 2 / (a 3 * a 6)) ^ 4 = 1 := by
    dsimp only [a, q, Function.Periodic.qParam]
    simp only [← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_nat_mul]
    convert Complex.exp_zero using 1
    push_cast
    ring_nf
  have h1 := heta 1
  norm_num only [Nat.cast_one, one_mul, pow_one] at h1
  have h2 := heta 2
  have h3 := heta 3
  have h6 := heta 6
  push_cast at h2 h3 h6
  change q * lvlSixAnalyticU z = lvlSixRegularAnalyticU q
  rw [lvlSixAnalyticU, lvlSixRegularAnalyticU, h1, h2, h3, h6]
  rw [mul_mul_mul_comm (a 1), mul_mul_mul_comm (a 3), mul_div_mul_comm, mul_pow,
    ← mul_assoc, hmono, one_mul]
theorem qParam_mul_lvlSixAnalyticJ (z : ℍ) :
    let q := Function.Periodic.qParam 1 (z : ℂ)
    let A := lvlSixRegularAnalyticU q
    q * lvlSixAnalyticJ z = A + 4 * q + 81 * q ^ 2 / A := by
  dsimp only
  rw [← qParam_mul_lvlSixAnalyticU z, lvlSixAnalyticJ]
  have hU := lvlSixAnalyticU_ne_zero z
  have hq := Function.Periodic.qParam_ne_zero (h := 1) (z := (z : ℂ))
  field_simp
end NewmanParity
end P0

section P1
open Complex UpperHalfPlane ModularForm ModularGroup SlashInvariantForm
open scoped MatrixGroups ModularForm Real
namespace NewmanParity
def etaSignExponent (a b c d : ZMod 2) : ZMod 2 :=
  if a + d = 0 ∧ ¬(a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) then 1 else 0
def quaternionResidue (a b c d : ZMod 3) : Prop :=
  a + d = 0 ∨ (b = 0 ∧ c = 0 ∧ a = d)
instance (a b c d : ZMod 3) : Decidable (quaternionResidue a b c d) := by
  unfold quaternionResidue
  infer_instance
def etaCubeExponent (a b c d : ZMod 3) : ZMod 3 :=
  if quaternionResidue a b c d then 0
  else if quaternionResidue (a - c) (b - d) c d then 1 else 2
theorem etaSignExponent_S : ∀ a b c d : ZMod 2, a * d - b * c = 1 →
    etaSignExponent (-c) (-d) a b = etaSignExponent a b c d + 1 := by decide
theorem etaSignExponent_T : ∀ a b c d : ZMod 2, a * d - b * c = 1 →
    etaSignExponent (a + c) (b + d) c d = etaSignExponent a b c d + 1 := by decide
theorem etaCubeExponent_S : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    etaCubeExponent (-c) (-d) a b = etaCubeExponent a b c d := by decide
theorem etaCubeExponent_T : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    etaCubeExponent (a + c) (b + d) c d = etaCubeExponent a b c d + 1 := by decide
theorem etaCubeExponent_conj : ∀ a b c d : ZMod 3, a * d - b * c = 1 →
    etaCubeExponent a (2 * b) (2 * c) d = -etaCubeExponent a b c d := by decide
noncomputable def etaCubeRoot : ℂ := exp (-(2 * π * Complex.I) / 3)
theorem etaCubeRoot_pow_three : etaCubeRoot ^ 3 = 1 := by
  rw [etaCubeRoot, ← exp_nat_mul,
    show ((3 : ℕ) : ℂ) * (-(2 * π * Complex.I) / 3) = -(2 * π * Complex.I) by push_cast; ring,
    exp_neg, exp_two_pi_mul_I, inv_one]
theorem pow_val_add_of_pow_eq_one {n : ℕ} [NeZero n] (x : ℂ)
    (hx : x ^ n = 1) (a b : ZMod n) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  have h := congrArg (fun k : ℕ ↦ x ^ k) (Nat.mod_add_div (a.val + b.val) n)
  rwa [pow_add, pow_mul, hx, one_pow, mul_one] at h
def etaSign (γ : SL(2, ℤ)) : ZMod 2 :=
  etaSignExponent (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)
def etaCube (γ : SL(2, ℤ)) : ZMod 3 :=
  etaCubeExponent (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)
noncomputable def etaFourthMultiplier (γ : SL(2, ℤ)) : ℂ :=
  (-1) ^ (etaSign γ).val * etaCubeRoot ^ (etaCube γ).val
@[simp] theorem etaFourthMultiplier_S : etaFourthMultiplier S = -1 := by
  rw [etaFourthMultiplier, show etaSign S = 1 by decide, show etaCube S = 0 by decide]
  simp [show (1 : ZMod 2).val = 1 by decide]
theorem det_residue (n : ℕ) (γ : SL(2, ℤ)) :
    (γ 0 0 : ZMod n) * (γ 1 1 : ZMod n) - (γ 0 1 : ZMod n) * (γ 1 0 : ZMod n) = 1 := by
  have h : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using γ.det_coe
  simpa using congrArg (Int.castRingHom (ZMod n)) h
theorem etaFourthMultiplier_one : etaFourthMultiplier 1 = 1 := by
  have hs : etaSign 1 = 0 := by decide
  have hc : etaCube 1 = 0 := by decide
  rw [etaFourthMultiplier, hs, hc, ZMod.val_zero, ZMod.val_zero, pow_zero, pow_zero, one_mul]
theorem etaFourthMultiplier_mul_S (γ : SL(2, ℤ)) :
    etaFourthMultiplier (S * γ) = -etaFourthMultiplier γ := by
  have hs : etaSign (S * γ) = etaSign γ + 1 := by
    simpa [etaSign, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaSignExponent_S _ _ _ _ (det_residue 2 γ)
  have hc : etaCube (S * γ) = etaCube γ := by
    simpa [etaCube, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaCubeExponent_S _ _ _ _ (det_residue 3 γ)
  unfold etaFourthMultiplier
  rw [hs, hc,
    pow_val_add_of_pow_eq_one _ (by norm_num : (-1 : ℂ) ^ 2 = 1)]
  simp only [ZMod.val_one, pow_one, mul_neg, mul_one, neg_mul]
theorem etaFourthMultiplier_mul_T (γ : SL(2, ℤ)) :
    etaFourthMultiplier (T * γ) = (-etaCubeRoot) * etaFourthMultiplier γ := by
  have hs : etaSign (T * γ) = etaSign γ + 1 := by
    simpa [etaSign, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaSignExponent_T _ _ _ _ (det_residue 2 γ)
  have hc : etaCube (T * γ) = etaCube γ + 1 := by
    simpa [etaCube, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaCubeExponent_T _ _ _ _ (det_residue 3 γ)
  unfold etaFourthMultiplier
  rw [hs, hc,
    pow_val_add_of_pow_eq_one _ (by norm_num : (-1 : ℂ) ^ 2 = 1),
    pow_val_add_of_pow_eq_one _ etaCubeRoot_pow_three]
  simp only [ZMod.val_one, pow_one, mul_neg, neg_mul]
  ring
noncomputable def etaFourth (z : ℍ) : ℂ := η z ^ 4
theorem csqrt_pow_four {z : ℂ} (hz : z ≠ 0) : sqrt z ^ 4 = z ^ 2 := by
  rw [sqrt_eq_exp hz, ← exp_nat_mul,
    show ((4 : ℕ) : ℂ) * (log z / 2) = (2 : ℕ) * log z by push_cast; ring,
    exp_nat_mul, exp_log hz]
theorem etaFourth_slash_S : etaFourth ∣[(2 : ℤ)] S = (-1 : ℂ) • etaFourth := by
  funext z
  have he : η (-(z : ℂ)⁻¹) = (sqrt Complex.I)⁻¹ * (sqrt z * η z) := by
    simpa [neg_div] using eta_comp_eq_csqrt_I_inv z.coe_im_pos
  rw [SL_slash_apply, ModularGroup.denom_S, UpperHalfPlane.modular_S_smul]
  simp only [etaFourth, inv_neg, he, mul_pow, inv_pow,
    csqrt_pow_four I_ne_zero, csqrt_pow_four z.ne_zero, I_sq, inv_neg, inv_one, zpow_neg,
    zpow_ofNat, Pi.smul_apply, smul_eq_mul]
  field_simp [z.ne_zero]
theorem eta_translate_one (z : ℂ) :
    η (z + 1) = exp (2 * π * Complex.I / 24) * η z := by
  have hq1 : Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
    unfold Function.Periodic.qParam
    push_cast
    rw [show 2 * π * Complex.I * (z + 1) / (1 : ℂ) = 2 * π * Complex.I * z / (1 : ℂ) + 2 * π * Complex.I by ring,
      exp_add, exp_two_pi_mul_I, mul_one]
  have hq24 : Function.Periodic.qParam 24 (z + 1) =
      exp (2 * π * Complex.I / 24) * Function.Periodic.qParam 24 z := by
    unfold Function.Periodic.qParam
    push_cast
    rw [show 2 * π * Complex.I * (z + 1) / (24 : ℂ) = 2 * π * Complex.I / 24 + 2 * π * Complex.I * z / 24 by ring,
      exp_add]
  simp only [ModularForm.eta, hq24, eta_q, hq1, mul_assoc]
theorem etaFourth_slash_T : etaFourth ∣[(2 : ℤ)] T = (-etaCubeRoot) • etaFourth := by
  have hroot : exp (2 * π * Complex.I / 24) ^ 4 = -etaCubeRoot := by
    rw [← exp_nat_mul, etaCubeRoot,
      show ((4 : ℕ) : ℂ) * (2 * π * Complex.I / 24) = π * Complex.I + -(2 * π * Complex.I) / 3 by push_cast; ring,
      exp_add, exp_pi_mul_I, neg_one_mul]
  funext z
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
  have hd : denom T z = 1 := by simp [ModularGroup.denom_apply]
  simp [hd, etaFourth, UpperHalfPlane.coe_vadd, add_comm (1 : ℂ), eta_translate_one, mul_pow, hroot]
theorem etaFourth_slash (γ : SL(2, ℤ)) :
    etaFourth ∣[(2 : ℤ)] γ = etaFourthMultiplier γ • etaFourth := by
  induction γ using (FixedDetMatrices.induction_on one_ne_zero) with
  | h0 A ha hc _ hd =>
    rw [FixedDetMatrices.reps_one_id A ha hc hd, SlashAction.slash_one,
      etaFourthMultiplier_one, one_smul]
  | hS B hb =>
    let γ : SL(2, ℤ) := B
    change etaFourth ∣[(2 : ℤ)] γ = etaFourthMultiplier γ • etaFourth at hb
    change etaFourth ∣[(2 : ℤ)] (S * γ) = etaFourthMultiplier (S * γ) • etaFourth
    rw [SlashAction.slash_mul, etaFourth_slash_S, SL_smul_slash, hb,
      etaFourthMultiplier_mul_S, smul_smul, neg_one_mul]
  | hT B hb =>
    let γ : SL(2, ℤ) := B
    change etaFourth ∣[(2 : ℤ)] γ = etaFourthMultiplier γ • etaFourth at hb
    change etaFourth ∣[(2 : ℤ)] (T * γ) = etaFourthMultiplier (T * γ) • etaFourth
    rw [SlashAction.slash_mul, etaFourth_slash_T, SL_smul_slash, hb,
      etaFourthMultiplier_mul_T, smul_smul]
theorem eta_fourth_transform (γ : SL(2, ℤ)) (z : ℍ) :
    η (γ • z : ℍ) ^ 4 = etaFourthMultiplier γ * denom γ z ^ (2 : ℕ) * η z ^ 4 := by
  have h := congrFun (etaFourth_slash γ) z
  rw [SL_slash_apply] at h
  simp only [etaFourth, Pi.smul_apply, smul_eq_mul, zpow_neg, zpow_ofNat] at h
  calc
    _ = (etaFourthMultiplier γ * η z ^ 4) * denom γ z ^ (2 : ℕ) :=
      (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (denom_ne_zero γ z))).mp h
    _ = _ := by ac_rfl
theorem pow_pow_comm (x : ℂ) (m n : ℕ) : (x ^ m) ^ n = (x ^ n) ^ m := by
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]
theorem etaFourthMultiplier_pow_three (γ : SL(2, ℤ)) :
    etaFourthMultiplier γ ^ 3 = (-1 : ℂ) ^ (etaSign γ).val := by
  rw [etaFourthMultiplier, mul_pow, pow_pow_comm (-1 : ℂ), pow_pow_comm etaCubeRoot,
    etaCubeRoot_pow_three, one_pow, mul_one]
  norm_num
theorem eta_twelfth_transform (γ : SL(2, ℤ)) (z : ℍ) :
    η (γ • z : ℍ) ^ 12 = (-1 : ℂ) ^ (etaSign γ).val * denom γ z ^ (6 : ℕ) * η z ^ 12 := by
  have h := congrArg (fun x : ℂ ↦ x ^ (3 : ℕ)) (eta_fourth_transform γ z)
  simpa only [mul_pow, etaFourthMultiplier_pow_three, ← pow_mul] using h
def scalePoint (n : ℕ) (hn : 0 < n) (z : ℍ) : ℍ :=
  ⟨(n : ℂ) * z, by
    have hr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    simpa [Complex.mul_im] using mul_pos hr z.coe_im_pos⟩
@[simp] theorem coe_scalePoint (n : ℕ) (hn : 0 < n) (z : ℍ) :
    (scalePoint n hn z : ℂ) = (n : ℂ) * z := rfl
def rescaledMatrix (γ : SL(2, ℤ)) (n : ℕ) (k : ℤ)
    (hk : (n : ℤ) * k = γ 1 0) : SL(2, ℤ) :=
  NewmanParity.newSL !![γ 0 0, (n : ℤ) * γ 0 1; k, γ 1 1] (by
    rw [Matrix.det_fin_two_of]
    calc
      _ = γ 0 0 * γ 1 1 - γ 0 1 * ((n : ℤ) * k) := by ring
      _ = 1 := by rw [hk]; simpa only [Matrix.det_fin_two] using γ.det_coe)
theorem rescaledMatrix_one (γ : SL(2, ℤ)) :
    rescaledMatrix γ 1 (γ 1 0) (by simp) = γ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rescaledMatrix]
theorem rescaledMatrix_denom (γ : SL(2, ℤ)) (n : ℕ) (hn : 0 < n) (k : ℤ)
    (hk : (n : ℤ) * k = γ 1 0) (z : ℍ) :
    denom (rescaledMatrix γ n k hk) (scalePoint n hn z) = denom γ z := by
  have hc : (n : ℂ) * (k : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast hk
  simp only [ModularGroup.denom_apply, coe_scalePoint]
  change (k : ℂ) * ((n : ℂ) * z) + (γ 1 1 : ℂ) = _
  rw [← mul_assoc, mul_comm (k : ℂ), hc]
theorem rescaledMatrix_smul (γ : SL(2, ℤ)) (n : ℕ) (hn : 0 < n) (k : ℤ)
    (hk : (n : ℤ) * k = γ 1 0) (z : ℍ) :
    rescaledMatrix γ n k hk • scalePoint n hn z = scalePoint n hn (γ • z) := by
  have hc : (n : ℂ) * (k : ℂ) = (γ 1 0 : ℂ) := by exact_mod_cast hk
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply, coe_scalePoint, coe_scalePoint,
    coe_specialLinearGroup_apply]
  change ((γ 0 0 : ℂ) * ((n : ℂ) * z) + (((n : ℤ) * γ 0 1 : ℤ) : ℂ)) /
      ((k : ℂ) * ((n : ℂ) * z) + (γ 1 1 : ℂ)) =
    (n : ℂ) * (((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)))
  push_cast
  rw [← mul_assoc (k : ℂ), mul_comm (k : ℂ), hc, ← mul_div_assoc]
  congr 1
  ring
theorem etaSign_rescaledMatrix_eq (γ : SL(2, ℤ)) {m n : ℕ} {k l : ℤ}
    (hk : (m : ℤ) * k = γ 1 0) (hl : (n : ℤ) * l = γ 1 0)
    (hn : (m : ZMod 2) = n) (hc : (k : ZMod 2) = l) :
    etaSign (rescaledMatrix γ m k hk) = etaSign (rescaledMatrix γ n l hl) := by
  simp [etaSign, rescaledMatrix, hn, hc]
theorem etaCube_rescaledMatrix_neg (γ : SL(2, ℤ)) {m n : ℕ} {k l : ℤ}
    (hk : (m : ℤ) * k = γ 1 0) (hl : (n : ℤ) * l = γ 1 0)
    (hn : (m : ZMod 3) = 2 * (n : ZMod 3)) (hc : (k : ZMod 3) = 2 * (l : ZMod 3)) :
    etaCube (rescaledMatrix γ m k hk) = -etaCube (rescaledMatrix γ n l hl) := by
  simpa [etaCube, rescaledMatrix, hn, hc, mul_assoc] using
    etaCubeExponent_conj _ _ _ _ (det_residue 3 (rescaledMatrix γ n l hl))
theorem etaFourthMultiplier_mul_of_etaCube_neg {γ δ : SL(2, ℤ)}
    (hc : etaCube δ = -etaCube γ) :
    etaFourthMultiplier γ * etaFourthMultiplier δ =
      (-1 : ℂ) ^ (etaSign γ).val * (-1 : ℂ) ^ (etaSign δ).val := by
  unfold etaFourthMultiplier
  rw [mul_mul_mul_comm, hc, ← pow_val_add_of_pow_eq_one _ etaCubeRoot_pow_three,
    add_neg_cancel, ZMod.val_zero, pow_zero, mul_one]
theorem eta_fourth_scaled_transform (γ : SL(2, ℤ)) (n : ℕ) (hn : 0 < n) (k : ℤ)
    (hk : (n : ℤ) * k = γ 1 0) (z : ℍ) :
    η ((n : ℂ) * (γ • z : ℍ)) ^ 4 =
      etaFourthMultiplier (rescaledMatrix γ n k hk) * denom γ z ^ (2 : ℕ) *
        η ((n : ℂ) * z) ^ 4 := by
  have h := eta_fourth_transform (rescaledMatrix γ n k hk) (scalePoint n hn z)
  rw [rescaledMatrix_denom] at h
  simpa only [rescaledMatrix_smul, coe_scalePoint] using h
theorem etaFourthMultiplier_ne_zero (γ : SL(2, ℤ)) : etaFourthMultiplier γ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (exp_ne_zero _))
theorem levelThreeAnalyticT_smul (γ : SL(2, ℤ)) (hγ : (3 : ℤ) ∣ γ 1 0) (z : ℍ) :
    levelThreeAnalyticT (γ • z) = levelThreeAnalyticT z := by
  obtain ⟨k, hk⟩ := hγ
  have h3 : ((3 : ℕ) : ℤ) * k = γ 1 0 := hk.symm
  let γ₃ := rescaledMatrix γ 3 k h3
  have hs : etaSign γ₃ = etaSign γ := by
    conv_rhs => rw [← rescaledMatrix_one γ]
    refine etaSign_rescaledMatrix_eq γ h3 (by simp) (by decide) ?_
    rw [hk]
    push_cast
    simp [show (3 : ZMod 2) = 1 by decide]
  have hu := eta_twelfth_transform γ z
  have hv := eta_twelfth_transform γ₃ (scalePoint 3 (by decide) z)
  dsimp only [γ₃] at hv
  rw [rescaledMatrix_denom] at hv
  simp only [rescaledMatrix_smul, coe_scalePoint, Nat.cast_ofNat] at hv
  change etaSign (rescaledMatrix γ 3 k h3) = etaSign γ at hs
  rw [hs] at hv
  simp only [levelThreeAnalyticT, div_pow, hu, hv]
  exact mul_div_mul_left _ _
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (denom_ne_zero γ z)))
theorem lvlSixAnalyticU_smul (γ : SL(2, ℤ)) (hγ : (6 : ℤ) ∣ γ 1 0) (z : ℍ) :
    lvlSixAnalyticU (γ • z) = lvlSixAnalyticU z := by
  obtain ⟨k, hk⟩ := hγ
  have h2 : ((2 : ℕ) : ℤ) * (3 * k) = γ 1 0 := by rw [hk]; ring
  have h3 : ((3 : ℕ) : ℤ) * (2 * k) = γ 1 0 := by rw [hk]; ring
  have h6 : ((6 : ℕ) : ℤ) * k = γ 1 0 := hk.symm
  let γ₂ := rescaledMatrix γ 2 (3 * k) h2
  let γ₃ := rescaledMatrix γ 3 (2 * k) h3
  let γ₆ := rescaledMatrix γ 6 k h6
  have hs₃ : etaSign γ₃ = etaSign γ := by
    conv_rhs => rw [← rescaledMatrix_one γ]
    refine etaSign_rescaledMatrix_eq γ h3 (by simp) (by decide) ?_
    rw [hk]
    push_cast
    simp [show (2 : ZMod 2) = 0 by decide, show (6 : ZMod 2) = 0 by decide]
  have hs₆ : etaSign γ₆ = etaSign γ₂ := by
    refine etaSign_rescaledMatrix_eq γ h6 h2 (by decide) ?_
    push_cast
    simp [show (3 : ZMod 2) = 1 by decide]
  have hc₂ : etaCube γ₂ = -etaCube γ := by
    conv_rhs => rw [← rescaledMatrix_one γ]
    refine etaCube_rescaledMatrix_neg γ h2 (by simp) (by decide) ?_
    rw [hk]
    push_cast
    simp [show (3 : ZMod 3) = 0 by decide, show (6 : ZMod 3) = 0 by decide]
  have hc₆ : etaCube γ₆ = -etaCube γ₃ := by
    refine etaCube_rescaledMatrix_neg γ h6 h3 (by decide) ?_
    push_cast
    rw [← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul]
  have hm : etaFourthMultiplier γ * etaFourthMultiplier γ₂ =
      etaFourthMultiplier γ₃ * etaFourthMultiplier γ₆ := by
    rw [etaFourthMultiplier_mul_of_etaCube_neg hc₂, etaFourthMultiplier_mul_of_etaCube_neg hc₆,
      hs₃, hs₆]
  have he₁ := eta_fourth_transform γ z
  have he₂ := eta_fourth_scaled_transform γ 2 (by decide) (3 * k) h2 z
  have he₃ := eta_fourth_scaled_transform γ 3 (by decide) (2 * k) h3 z
  have he₆ := eta_fourth_scaled_transform γ 6 (by decide) k h6 z
  simp only [Nat.cast_ofNat] at he₂ he₃ he₆
  let C := etaFourthMultiplier γ * etaFourthMultiplier γ₂ * (denom γ z ^ (2 : ℕ)) ^ 2
  have hC : C ≠ 0 :=
    mul_ne_zero (mul_ne_zero (etaFourthMultiplier_ne_zero γ) (etaFourthMultiplier_ne_zero γ₂))
      (pow_ne_zero _ (pow_ne_zero _ (denom_ne_zero γ z)))
  simp only [lvlSixAnalyticU, div_pow, mul_pow, he₁, he₂, he₃, he₆]
  calc
    _ = (C * (η z ^ 4 * η (2 * (z : ℂ)) ^ 4)) /
        (C * (η (3 * (z : ℂ)) ^ 4 * η (6 * (z : ℂ)) ^ 4)) := by
      unfold C
      congr 1
      · simp only [pow_two, γ₂]
        ac_rfl
      · rw [hm]
        simp only [pow_two, γ₃, γ₆]
        ac_rfl
    _ = _ := mul_div_mul_left _ _ hC
theorem lvlSixAnalyticJ_smul (γ : SL(2, ℤ)) (hγ : (6 : ℤ) ∣ γ 1 0) (z : ℍ) :
    lvlSixAnalyticJ (γ • z) = lvlSixAnalyticJ z := by
  simp only [lvlSixAnalyticJ, lvlSixAnalyticU_smul γ hγ z]
def etaSL2 (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  NewmanParity.newSL !![a, b; c, d] (by simpa [Matrix.det_fin_two_of] using h)
theorem coe_etaSL2_smul (a b c d : ℤ) (h : a * d - b * c = 1) (z : ℍ) :
    ((etaSL2 a b c d h • z : ℍ) : ℂ) =
      ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ)) := by
  rw [coe_specialLinearGroup_apply]
  rfl
theorem denom_etaSL2 (a b c d : ℤ) (h : a * d - b * c = 1) (z : ℍ) :
    denom (etaSL2 a b c d h) z = (c : ℂ) * z + (d : ℂ) := rfl
def atkinTwoMatrix (i : Fin 4) : SL(2, ℤ) :=
  ![etaSL2 1 (-1) 3 (-2) (by decide), etaSL2 2 (-1) 3 (-1) (by decide),
    etaSL2 1 (-3) 1 (-2) (by decide), etaSL2 2 (-3) 1 (-1) (by decide)] i
def atkinThreeMatrix (i : Fin 4) : SL(2, ℤ) :=
  ![etaSL2 1 (-2) 2 (-3) (by decide), etaSL2 1 (-4) 1 (-3) (by decide),
    etaSL2 3 (-2) 2 (-1) (by decide), etaSL2 3 (-4) 1 (-1) (by decide)] i
noncomputable def lvlSixAtkinLehnerTwo (z : ℍ) : ℍ :=
  atkinTwoMatrix 0 • scalePoint 2 (by decide) z
noncomputable def lvlSixAtkinLehnerThree (z : ℍ) : ℍ :=
  atkinThreeMatrix 0 • scalePoint 3 (by decide) z
@[simp] theorem coe_lvlSixAtkinLehnerTwo (z : ℍ) :
    (lvlSixAtkinLehnerTwo z : ℂ) = (2 * (z : ℂ) - 1) / (6 * (z : ℂ) - 2) := by
  simp only [lvlSixAtkinLehnerTwo, atkinTwoMatrix, Matrix.cons_val_zero, coe_etaSL2_smul,
    coe_scalePoint]
  push_cast
  ring
@[simp] theorem coe_lvlSixAtkinLehnerThree (z : ℍ) :
    (lvlSixAtkinLehnerThree z : ℂ) = (3 * (z : ℂ) - 2) / (6 * (z : ℂ) - 3) := by
  simp only [lvlSixAtkinLehnerThree, atkinThreeMatrix, Matrix.cons_val_zero, coe_etaSL2_smul,
    coe_scalePoint]
  push_cast
  ring
theorem atkinTwoDenom_ne_zero (z : ℍ) : 3 * (z : ℂ) - 1 ≠ 0 := by
  simpa [atkinTwoMatrix, denom_etaSL2, sub_eq_add_neg] using
    denom_ne_zero (atkinTwoMatrix 1) z
theorem atkinThreeDenom_ne_zero (z : ℍ) : 2 * (z : ℂ) - 1 ≠ 0 := by
  simpa [atkinThreeMatrix, denom_etaSL2, sub_eq_add_neg] using
    denom_ne_zero (atkinThreeMatrix 2) z
def etaScale : Fin 4 → ℕ := ![1, 2, 3, 6]
def atkinTwoScale : Fin 4 → ℕ := ![2, 1, 6, 3]
def atkinThreeScale : Fin 4 → ℕ := ![3, 6, 1, 2]
def atkinTwoDenomFactor : Fin 4 → ℂ := ![2, 1, 2, 1]
def atkinThreeDenomFactor : Fin 4 → ℂ := ![3, 3, 1, 1]
theorem atkinTwoScale_pos (i : Fin 4) : 0 < atkinTwoScale i := by
  fin_cases i <;> decide
theorem atkinThreeScale_pos (i : Fin 4) : 0 < atkinThreeScale i := by
  fin_cases i <;> decide
theorem atkinTwo_argument (i : Fin 4) (z : ℍ) :
    ((atkinTwoMatrix i • scalePoint (atkinTwoScale i) (atkinTwoScale_pos i) z : ℍ) : ℂ) =
      (etaScale i : ℂ) * (lvlSixAtkinLehnerTwo z : ℂ) := by
  have hd := atkinTwoDenom_ne_zero z
  have hD : 6 * (z : ℂ) - 2 ≠ 0 := by
    rw [show 6 * (z : ℂ) - 2 = 2 * (3 * (z : ℂ) - 1) by ring]
    exact mul_ne_zero (by norm_num) hd
  fin_cases i <;>
    norm_num only [atkinTwoMatrix, atkinTwoScale, etaScale, Matrix.cons_val_zero',
      Matrix.cons_val_succ', coe_etaSL2_smul, coe_scalePoint, coe_lvlSixAtkinLehnerTwo,
      Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat, Int.cast_one, Int.cast_neg, one_mul]
  all_goals ring_nf at hd hD ⊢
  all_goals field_simp [hd, hD]
  all_goals ring
theorem atkinThree_argument (i : Fin 4) (z : ℍ) :
    ((atkinThreeMatrix i • scalePoint (atkinThreeScale i) (atkinThreeScale_pos i) z : ℍ) : ℂ) =
      (etaScale i : ℂ) * (lvlSixAtkinLehnerThree z : ℂ) := by
  have hd := atkinThreeDenom_ne_zero z
  have hD : 6 * (z : ℂ) - 3 ≠ 0 := by
    rw [show 6 * (z : ℂ) - 3 = 3 * (2 * (z : ℂ) - 1) by ring]
    exact mul_ne_zero (by norm_num) hd
  fin_cases i <;>
    norm_num only [atkinThreeMatrix, atkinThreeScale, etaScale, Matrix.cons_val_zero',
      Matrix.cons_val_succ', coe_etaSL2_smul, coe_scalePoint, coe_lvlSixAtkinLehnerThree,
      Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat, Int.cast_one, Int.cast_neg, one_mul]
  all_goals ring_nf at hd hD ⊢
  all_goals field_simp [hd, hD]
  all_goals ring
theorem atkinTwo_denom (i : Fin 4) (z : ℍ) :
    denom (atkinTwoMatrix i) (scalePoint (atkinTwoScale i) (atkinTwoScale_pos i) z) =
      atkinTwoDenomFactor i * (3 * (z : ℂ) - 1) := by
  fin_cases i <;>
    simp only [atkinTwoMatrix, atkinTwoScale, atkinTwoDenomFactor, Matrix.cons_val_zero',
      Matrix.cons_val_succ'] <;>
    rw [denom_etaSL2, coe_scalePoint] <;>
    push_cast <;> ring
theorem atkinThree_denom (i : Fin 4) (z : ℍ) :
    denom (atkinThreeMatrix i) (scalePoint (atkinThreeScale i) (atkinThreeScale_pos i) z) =
      atkinThreeDenomFactor i * (2 * (z : ℂ) - 1) := by
  fin_cases i <;>
    simp only [atkinThreeMatrix, atkinThreeScale, atkinThreeDenomFactor, Matrix.cons_val_zero',
      Matrix.cons_val_succ'] <;>
    rw [denom_etaSL2, coe_scalePoint] <;>
    push_cast <;> ring
theorem eta_fourth_atkinTwo (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (lvlSixAtkinLehnerTwo z : ℂ)) ^ 4 =
      etaFourthMultiplier (atkinTwoMatrix i) *
        (atkinTwoDenomFactor i * (3 * (z : ℂ) - 1)) ^ (2 : ℕ) *
        η ((atkinTwoScale i : ℂ) * z) ^ 4 := by
  have h := eta_fourth_transform (atkinTwoMatrix i)
    (scalePoint (atkinTwoScale i) (atkinTwoScale_pos i) z)
  rw [atkinTwo_argument, atkinTwo_denom, coe_scalePoint] at h
  exact h
theorem eta_fourth_atkinThree (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (lvlSixAtkinLehnerThree z : ℂ)) ^ 4 =
      etaFourthMultiplier (atkinThreeMatrix i) *
        (atkinThreeDenomFactor i * (2 * (z : ℂ) - 1)) ^ (2 : ℕ) *
        η ((atkinThreeScale i : ℂ) * z) ^ 4 := by
  have h := eta_fourth_transform (atkinThreeMatrix i)
    (scalePoint (atkinThreeScale i) (atkinThreeScale_pos i) z)
  rw [atkinThree_argument, atkinThree_denom, coe_scalePoint] at h
  exact h
theorem etaFourthMultiplier_eq_of_residues {g h : SL(2, ℤ)}
    (hs : etaSign g = etaSign h) (hc : etaCube g = etaCube h) :
    etaFourthMultiplier g = etaFourthMultiplier h := by
  simp only [etaFourthMultiplier, hs, hc]
theorem eta_twelfth_atkinTwo (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (lvlSixAtkinLehnerTwo z : ℂ)) ^ 12 =
      (atkinTwoDenomFactor i * (3 * (z : ℂ) - 1)) ^ (6 : ℕ) *
        η ((atkinTwoScale i : ℂ) * z) ^ 12 := by
  have hs : etaSign (atkinTwoMatrix i) = 0 := by fin_cases i <;> decide
  have h := congrArg (fun x : ℂ ↦ x ^ (3 : ℕ)) (eta_fourth_atkinTwo i z)
  simpa only [mul_pow, etaFourthMultiplier_pow_three, hs, ZMod.val_zero, pow_zero,
    one_mul, ← pow_mul] using h
theorem eta_twelfth_atkinThree (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (lvlSixAtkinLehnerThree z : ℂ)) ^ 12 =
      (-1 : ℂ) ^ (etaSign (atkinThreeMatrix i)).val *
        (atkinThreeDenomFactor i * (2 * (z : ℂ) - 1)) ^ (6 : ℕ) *
        η ((atkinThreeScale i : ℂ) * z) ^ 12 := by
  have h := congrArg (fun x : ℂ ↦ x ^ (3 : ℕ)) (eta_fourth_atkinThree i z)
  simpa only [mul_pow, etaFourthMultiplier_pow_three, ← pow_mul] using h
theorem levelThreeAnalyticT_atkinLehnerTwo (z : ℍ) :
    levelThreeAnalyticT (lvlSixAtkinLehnerTwo z) =
      (η (2 * (z : ℂ)) / η (6 * (z : ℂ))) ^ 12 := by
  have h₀ := eta_twelfth_atkinTwo 0 z
  have h₂ := eta_twelfth_atkinTwo 2 z
  norm_num only [etaScale, atkinTwoScale, atkinTwoDenomFactor, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ,
    Nat.cast_ofNat, Nat.cast_one,
    one_mul] at h₀ h₂
  simp only [levelThreeAnalyticT, div_pow, h₀, h₂]
  exact mul_div_mul_left _ _
    (pow_ne_zero 6 (mul_ne_zero (by norm_num) (atkinTwoDenom_ne_zero z)))
theorem levelThreeAnalyticT_atkinLehnerThree (z : ℍ) :
    levelThreeAnalyticT (lvlSixAtkinLehnerThree z) = 3 ^ (6 : ℕ) / levelThreeAnalyticT z := by
  have h₀ := eta_twelfth_atkinThree 0 z
  have h₂ := eta_twelfth_atkinThree 2 z
  have hs₀ : etaSign (atkinThreeMatrix 0) = 0 := by decide
  have hs₂ : etaSign (atkinThreeMatrix 2) = 0 := by decide
  norm_num only [etaScale, atkinThreeScale, atkinThreeDenomFactor, Matrix.cons_val_zero,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ,
    Nat.cast_ofNat, Nat.cast_one,
    hs₀, hs₂, ZMod.val_zero, pow_zero, one_mul] at h₀ h₂
  simp only [levelThreeAnalyticT, div_pow, h₀, h₂, mul_pow, mul_assoc]
  rw [mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero 6 (atkinThreeDenom_ne_zero z)),
    div_div_eq_mul_div, mul_div_assoc]
theorem lvlSixAnalyticU_atkinLehnerTwo (z : ℍ) :
    lvlSixAnalyticU (lvlSixAtkinLehnerTwo z) = lvlSixAnalyticU z := by
  have h₀ := eta_fourth_atkinTwo 0 z
  have h₁ := eta_fourth_atkinTwo 1 z
  have h₂ := eta_fourth_atkinTwo 2 z
  have h₃ := eta_fourth_atkinTwo 3 z
  norm_num only [etaScale, atkinTwoScale, atkinTwoDenomFactor, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Nat.cast_ofNat, Nat.cast_one,
    one_mul] at h₀ h₁ h₂ h₃
  have hm₂ : etaFourthMultiplier (atkinTwoMatrix 2) = etaFourthMultiplier (atkinTwoMatrix 0) :=
    etaFourthMultiplier_eq_of_residues (by decide) (by decide)
  have hm₃ : etaFourthMultiplier (atkinTwoMatrix 3) = etaFourthMultiplier (atkinTwoMatrix 1) :=
    etaFourthMultiplier_eq_of_residues (by decide) (by decide)
  rw [hm₂] at h₂
  rw [hm₃] at h₃
  let C := (etaFourthMultiplier (atkinTwoMatrix 0) * (2 * (3 * (z : ℂ) - 1)) ^ 2) *
    (etaFourthMultiplier (atkinTwoMatrix 1) * (3 * (z : ℂ) - 1) ^ 2)
  have hD := atkinTwoDenom_ne_zero z
  have hC : C ≠ 0 := mul_ne_zero
    (mul_ne_zero (etaFourthMultiplier_ne_zero _) (pow_ne_zero _ (mul_ne_zero (by norm_num) hD)))
    (mul_ne_zero (etaFourthMultiplier_ne_zero _) (pow_ne_zero _ hD))
  simp only [lvlSixAnalyticU, div_pow, mul_pow]
  rw [h₀, h₁, h₂, h₃]
  calc
    _ = (C * (η z ^ 4 * η (2 * (z : ℂ)) ^ 4)) /
        (C * (η (3 * (z : ℂ)) ^ 4 * η (6 * (z : ℂ)) ^ 4)) := by
      unfold C
      congr 1 <;> ac_rfl
    _ = _ := mul_div_mul_left _ _ hC
theorem lvlSixAnalyticU_atkinLehnerThree (z : ℍ) :
    lvlSixAnalyticU (lvlSixAtkinLehnerThree z) = 81 / lvlSixAnalyticU z := by
  have h₀ := eta_fourth_atkinThree 0 z
  have h₁ := eta_fourth_atkinThree 1 z
  have h₂ := eta_fourth_atkinThree 2 z
  have h₃ := eta_fourth_atkinThree 3 z
  norm_num only [etaScale, atkinThreeScale, atkinThreeDenomFactor, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Nat.cast_ofNat, Nat.cast_one,
    one_mul] at h₀ h₁ h₂ h₃
  let C₀ := etaFourthMultiplier (atkinThreeMatrix 0) * etaFourthMultiplier (atkinThreeMatrix 1)
  let C₂ := etaFourthMultiplier (atkinThreeMatrix 2) * etaFourthMultiplier (atkinThreeMatrix 3)
  have hm : C₀ = C₂ := by
    unfold C₀ C₂
    rw [etaFourthMultiplier_mul_of_etaCube_neg (by decide :
        etaCube (atkinThreeMatrix 1) = -etaCube (atkinThreeMatrix 0)),
      etaFourthMultiplier_mul_of_etaCube_neg (by decide :
        etaCube (atkinThreeMatrix 3) = -etaCube (atkinThreeMatrix 2)),
      show etaSign (atkinThreeMatrix 0) = etaSign (atkinThreeMatrix 2) by decide,
      show etaSign (atkinThreeMatrix 1) = etaSign (atkinThreeMatrix 3) by decide]
  let C := C₂ * ((2 * (z : ℂ) - 1) ^ 2) ^ 2
  have hC : C ≠ 0 := mul_ne_zero
    (mul_ne_zero (etaFourthMultiplier_ne_zero _) (etaFourthMultiplier_ne_zero _))
    (pow_ne_zero _ (pow_ne_zero _ (atkinThreeDenom_ne_zero z)))
  simp only [lvlSixAnalyticU, div_pow, mul_pow]
  rw [h₀, h₁, h₂, h₃]
  calc
    _ = ((81 * C) * (η (3 * (z : ℂ)) ^ 4 * η (6 * (z : ℂ)) ^ 4)) /
        (C * (η z ^ 4 * η (2 * (z : ℂ)) ^ 4)) := by
      have hprod : C₀ * ((3 * (2 * (z : ℂ) - 1)) ^ 2) ^ 2 = 81 * C := by
        rw [hm]
        unfold C
        ring
      congr 1
      · rw [← hprod]
        unfold C₀
        simp only [pow_two]
        ac_rfl
      · unfold C C₂
        simp only [pow_two]
        ac_rfl
    _ = 81 * ((η (3 * (z : ℂ)) ^ 4 * η (6 * (z : ℂ)) ^ 4) /
        (η z ^ 4 * η (2 * (z : ℂ)) ^ 4)) := by
      rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ hC]
    _ = _ := by rw [div_div_eq_mul_div, ← mul_div_assoc]
theorem lvlSixAnalyticJ_atkinLehnerTwo (z : ℍ) :
    lvlSixAnalyticJ (lvlSixAtkinLehnerTwo z) = lvlSixAnalyticJ z := by
  simp only [lvlSixAnalyticJ, lvlSixAnalyticU_atkinLehnerTwo]
theorem lvlSixAnalyticJ_atkinLehnerThree (z : ℍ) :
    lvlSixAnalyticJ (lvlSixAtkinLehnerThree z) = lvlSixAnalyticJ z := by
  rw [lvlSixAnalyticJ, lvlSixAnalyticJ, lvlSixAnalyticU_atkinLehnerThree]
  have hU := lvlSixAnalyticU_ne_zero z
  field_simp [hU]
  ring
theorem analyticT_mul_double_ne_zero (z : ℍ) : levelThreeAnalyticT z *
    (η (2 * (z : ℂ)) / η (6 * (z : ℂ))) ^ 12 ≠ 0 := by
  rw [levelThreeAnalyticT_mul_double]
  exact pow_ne_zero _ (lvlSixAnalyticU_ne_zero z)
theorem levelThreeAnalyticT_ne_zero (z : ℍ) : levelThreeAnalyticT z ≠ 0 :=
  (mul_ne_zero_iff.mp (analyticT_mul_double_ne_zero z)).1
theorem analyticT_double_ne_zero (z : ℍ) :
    (η (2 * (z : ℂ)) / η (6 * (z : ℂ))) ^ 12 ≠ 0 :=
  (mul_ne_zero_iff.mp (analyticT_mul_double_ne_zero z)).2
theorem levelThreeAnalyticT_double_smul (γ : SL(2, ℤ)) (hγ : (6 : ℤ) ∣ γ 1 0) (z : ℍ) :
    (η (2 * ((γ • z : ℍ) : ℂ)) / η (6 * ((γ • z : ℍ) : ℂ))) ^ 12 =
      (η (2 * (z : ℂ)) / η (6 * (z : ℂ))) ^ 12 := by
  apply mul_left_cancel₀ (levelThreeAnalyticT_ne_zero z)
  have h := levelThreeAnalyticT_mul_double (γ • z)
  rwa [levelThreeAnalyticT_smul γ ((by decide : (3 : ℤ) ∣ 6).trans hγ),
    lvlSixAnalyticU_smul γ hγ, ← levelThreeAnalyticT_mul_double z] at h
theorem levelThreeAnalyticT_double_atkinLehnerTwo (z : ℍ) :
    (η (2 * (lvlSixAtkinLehnerTwo z : ℂ)) / η (6 * (lvlSixAtkinLehnerTwo z : ℂ))) ^ 12 =
      levelThreeAnalyticT z := by
  apply mul_left_cancel₀ (analyticT_double_ne_zero z)
  have h := levelThreeAnalyticT_mul_double (lvlSixAtkinLehnerTwo z)
  rwa [lvlSixAnalyticU_atkinLehnerTwo, levelThreeAnalyticT_atkinLehnerTwo,
    ← levelThreeAnalyticT_mul_double z, mul_comm (levelThreeAnalyticT z)] at h
theorem levelThreeAnalyticT_double_atkinLehnerThree (z : ℍ) :
    (η (2 * (lvlSixAtkinLehnerThree z : ℂ)) / η (6 * (lvlSixAtkinLehnerThree z : ℂ))) ^ 12 =
      3 ^ (6 : ℕ) / (η (2 * (z : ℂ)) / η (6 * (z : ℂ))) ^ 12 := by
  have h := levelThreeAnalyticT_mul_double (lvlSixAtkinLehnerThree z)
  rw [lvlSixAnalyticU_atkinLehnerThree, levelThreeAnalyticT_atkinLehnerThree,
    div_pow (81 : ℂ), ← levelThreeAnalyticT_mul_double z] at h
  apply mul_left_cancel₀ (div_ne_zero (by norm_num : (3 : ℂ) ^ 6 ≠ 0)
    (levelThreeAnalyticT_ne_zero z))
  rw [h]
  rw [div_mul_div_comm]
  congr 1
  norm_num
noncomputable def levelThreeFricke (z : ℍ) : ℍ := S • scalePoint 3 (by decide) z
noncomputable def lvlSixFricke (z : ℍ) : ℍ := S • scalePoint 6 (by decide) z
@[simp] theorem coe_lvlSixFricke (z : ℍ) :
    (lvlSixFricke z : ℂ) = -((6 : ℂ) * z)⁻¹ := by
  rw [lvlSixFricke, modular_S_smul]
  simp only [inv_neg]
  rfl
theorem lvlSixFricke_eq_atkinLehner_comp (z : ℍ) :
    lvlSixFricke z = lvlSixAtkinLehnerTwo (lvlSixAtkinLehnerThree (T • z)) := by
  apply UpperHalfPlane.ext
  simp only [coe_lvlSixFricke, coe_lvlSixAtkinLehnerTwo, coe_lvlSixAtkinLehnerThree,
    modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  have h := atkinThreeDenom_ne_zero ((1 : ℝ) +ᵥ z)
  simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one] at h
  have hD : (6 : ℂ) * (1 + (z : ℂ)) - 3 ≠ 0 := by
    rw [show (6 : ℂ) * (1 + (z : ℂ)) - 3 = 3 * (2 * (1 + (z : ℂ)) - 1) by ring]
    exact mul_ne_zero (by norm_num) h
  have hN : 2 * ((3 * (1 + (z : ℂ)) - 2) / (6 * (1 + (z : ℂ)) - 3)) - 1 =
      -1 / (6 * (1 + (z : ℂ)) - 3) := by
    ring_nf at hD ⊢
    field_simp [hD]
    ring
  have hB : 6 * ((3 * (1 + (z : ℂ)) - 2) / (6 * (1 + (z : ℂ)) - 3)) - 2 =
      6 * (z : ℂ) / (6 * (1 + (z : ℂ)) - 3) := by field_simp [hD]; ring
  rw [hN, hB]
  field_simp [hD, z.ne_zero]
end NewmanParity
end P1

section P2
open scoped LaurentSeries
open PowerSeries
namespace NewmanParity
noncomputable def etaProduct (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.pentagonalSeries R
theorem coeff_etaProduct_eventually_eq (R : Type*) [CommRing R] (n : ℕ) :
    ∀ᶠ s in Filter.atTop, (∏ k ∈ s, (1 - (X : PowerSeries R) ^ (k + 1))).coeff n =
      (etaProduct R).coeff n :=
  PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq R n
@[simp] theorem constantCoeff_etaProduct (R : Type*) [CommRing R] :
    (etaProduct R).constantCoeff = 1 := by
  have h := PowerSeries.coeff_pentagonalSeries_pentagonal R (0 : ℤ)
  rw [show pentagonal 0 = 0 by rw [pentagonal_def]; decide] at h
  simpa [etaProduct] using h
noncomputable def etaRatio (R : Type*) [CommRing R] : PowerSeries R :=
  etaProduct R * ((etaProduct R).expand 3 (by decide)).invOfUnit 1
noncomputable def etaRatioInv (R : Type*) [CommRing R] : PowerSeries R :=
  (etaProduct R).expand 3 (by decide) * (etaProduct R).invOfUnit 1
@[simp] theorem constantCoeff_etaRatio (R : Type*) [CommRing R] :
    (etaRatio R).constantCoeff = 1 := by
  simp [etaRatio, PowerSeries.constantCoeff_invOfUnit]
@[simp] theorem etaRatio_mul_etaRatioInv (R : Type*) [CommRing R] :
    etaRatio R * etaRatioInv R = 1 := by
  let a := etaProduct R
  let b := a.expand 3 (by decide)
  change (a * b.invOfUnit 1) * (b * a.invOfUnit 1) = 1
  calc
    _ = (a * a.invOfUnit 1) * (b.invOfUnit 1 * b) := by ac_rfl
    _ = 1 := by
      rw [PowerSeries.invOfUnit_mul b 1 (by simp [b, a]),
        PowerSeries.mul_invOfUnit a 1 (by simp [a]), one_mul]
noncomputable def levelThreeT (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single (-1) 1 * ((etaRatio R ^ 12 : PowerSeries R) : LaurentSeries R)
noncomputable def lvlSixU (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single (-1) 1 *
    ((etaRatio R ^ 4 * ((etaRatio R).expand 2 (by decide)) ^ 4 : PowerSeries R) : LaurentSeries R)
noncomputable def levelThreeT2 (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single (-2) 1 *
    (((etaRatio R).expand 2 (by decide) ^ 12 : PowerSeries R) : LaurentSeries R)
noncomputable def lvlSixUInv (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single 1 1 *
    ((etaRatioInv R ^ 4 * ((etaRatioInv R).expand 2 (by decide)) ^ 4 : PowerSeries R) :
      LaurentSeries R)
noncomputable def lvlSixJ (R : Type*) [CommRing R] : LaurentSeries R :=
  lvlSixU R + 4 + 81 * lvlSixUInv R
section CoefficientMaps
variable {R S : Type*} [CommRing R] [CommRing S]
@[simp] theorem map_etaProduct (f : R →+* S) :
    PowerSeries.map f (etaProduct R) = etaProduct S := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp [etaProduct, -Int.coe_negOnePow]
  · rw [etaProduct, etaProduct, PowerSeries.coeff_pentagonalSeries_eq_zero R hn,
      PowerSeries.coeff_pentagonalSeries_eq_zero S hn, map_zero]
theorem map_invOfUnit_one (f : R →+* S) (g : PowerSeries R)
    (h : g.constantCoeff = 1) :
    PowerSeries.map f (g.invOfUnit 1) = (PowerSeries.map f g).invOfUnit 1 := by
  let F := PowerSeries.map f
  let a := F (g.invOfUnit 1)
  let b := F g
  let c := b.invOfUnit 1
  have hab : a * b = 1 := by
    change F (g.invOfUnit 1) * F g = 1
    rw [← map_mul, PowerSeries.invOfUnit_mul g 1 (by simpa using h), map_one]
  have hb : b.constantCoeff = 1 := by
    simp only [b, F, ← congrFun PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]
    rw [congrFun PowerSeries.coeff_zero_eq_constantCoeff g, h, map_one]
  have hbc : b * c = 1 := PowerSeries.mul_invOfUnit b 1 (by simpa using hb)
  change a = c
  calc
    a = a * (b * c) := by rw [hbc, mul_one]
    _ = c := by rw [← mul_assoc, hab, one_mul]
@[simp] theorem map_etaRatio (f : R →+* S) :
    PowerSeries.map f (etaRatio R) = etaRatio S := by
  unfold etaRatio
  rw [map_mul, map_etaProduct, map_invOfUnit_one f _ (by simp),
    PowerSeries.map_expand, map_etaProduct]
@[simp] theorem map_etaRatioInv (f : R →+* S) :
    PowerSeries.map f (etaRatioInv R) = etaRatioInv S := by
  unfold etaRatioInv
  rw [map_mul, map_invOfUnit_one f _ (constantCoeff_etaProduct R),
    PowerSeries.map_expand, map_etaProduct]
noncomputable def mapLaurent (f : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun g := g.map f
  map_one' := HahnSeries.map_one f.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul f.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero f.toZeroHom
  map_add' _ _ := HahnSeries.map_add f.toAddMonoidHom
@[simp] theorem coeff_mapLaurent (f : R →+* S) (g : LaurentSeries R) (n : ℤ) :
    (mapLaurent f g).coeff n = f (g.coeff n) := by
  rw [mapLaurent]
  exact HahnSeries.map_coeff g f n
@[simp] theorem mapLaurent_coe (f : R →+* S) (g : PowerSeries R) :
    mapLaurent f (g : LaurentSeries R) = (PowerSeries.map f g : LaurentSeries S) := by
  ext n
  simp [PowerSeries.coeff_coe, PowerSeries.coeff_map, apply_ite f]
@[simp] theorem mapLaurent_single (f : R →+* S) (n : ℤ) (r : R) :
    mapLaurent f (HahnSeries.single n r) = HahnSeries.single n (f r) :=
  HahnSeries.map_single f.toZeroHom
@[simp] theorem map_levelThreeT (f : R →+* S) :
    mapLaurent f (levelThreeT R) = levelThreeT S := by
  simp [levelThreeT]
@[simp] theorem map_lvlSixU (f : R →+* S) :
    mapLaurent f (lvlSixU R) = lvlSixU S := by
  simp [lvlSixU, PowerSeries.map_expand]
@[simp] theorem map_lvlSixUInv (f : R →+* S) :
    mapLaurent f (lvlSixUInv R) = lvlSixUInv S := by
  simp [lvlSixUInv, PowerSeries.map_expand]
@[simp] theorem map_lvlSixJ (f : R →+* S) :
    mapLaurent f (lvlSixJ R) = lvlSixJ S := by
  simp only [lvlSixJ, map_add, map_mul, map_ofNat, map_lvlSixU, map_lvlSixUInv]
end CoefficientMaps
@[simp] theorem coeff_neg_one_levelThreeT (R : Type*) [CommRing R] :
    (levelThreeT R).coeff (-1) = 1 := by
  rw [levelThreeT, HahnSeries.coeff_single_mul, one_mul]
  change (((etaRatio R ^ 12 : PowerSeries R) : LaurentSeries R).coeff (↑(0 : ℕ) : ℤ)) = 1
  rw [LaurentSeries.coeff_coe_powerSeries]
  simp
noncomputable def eulerTheta (R : Type*) [CommRing R] (f : LaurentSeries R) : LaurentSeries R :=
  HahnSeries.single 1 1 * LaurentSeries.derivative R f
@[simp] theorem coeff_eulerTheta (R : Type*) [CommRing R] (f : LaurentSeries R) (n : ℤ) :
    (eulerTheta R f).coeff n = (n : R) * f.coeff n := by
  rw [eulerTheta, HahnSeries.coeff_single_mul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff, Nat.cast_one, sub_add_cancel, Ring.choose_one_right]
  simp [zsmul_eq_mul]
end NewmanParity
end P2

section P3
namespace NewmanParity
open PowerSeries
section CommRing
variable {R S : Type*} [CommRing R] [CommRing S]
noncomputable def faberFactor (A : PowerSeries R) (x : R) : PowerSeries R :=
  A - C x * X
@[simp] theorem constantCoeff_faberFactor (A : PowerSeries R) (x : R) :
    (faberFactor A x).constantCoeff = A.constantCoeff := by
  simp [faberFactor]
noncomputable def faberSeries (A : PowerSeries R) (x : R) : PowerSeries R :=
  (A - X * d⁄dX _ A) * (faberFactor A x).invOfUnit 1
noncomputable def faberPolynomial (A : PowerSeries R) (n : ℕ) : Polynomial R :=
  (faberSeries (PowerSeries.map Polynomial.C A) Polynomial.X).coeff n
theorem constantCoeff_map_series (f : R →+* S) (A : PowerSeries R) :
    (PowerSeries.map f A).constantCoeff = f A.constantCoeff := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
@[simp] theorem faberPolynomial_zero (A : PowerSeries R) (hA : A.constantCoeff = 1) :
    faberPolynomial A 0 = 1 := by
  rw [faberPolynomial, coeff_zero_eq_constantCoeff_apply]
  simp [faberSeries, constantCoeff_map_series, hA]
noncomputable def regularLogDerivative (A : PowerSeries R) : PowerSeries R :=
  X * d⁄dX _ A * A.invOfUnit 1
open scoped LaurentSeries
noncomputable def shiftedSeries (A : PowerSeries R) (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => A.coeff (n + k)
noncomputable def dividedDifference (A : PowerSeries R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun n => if n = 0 then 1 else - X * shiftedSeries A (n + 1)
noncomputable abbrev poleMonomial : LaurentSeries R := HahnSeries.single (-1) 1
end CommRing
end NewmanParity
end P3

section P4
open PowerSeries
open scoped LaurentSeries
namespace NewmanParity
noncomputable def lvlSixRegular (R : Type*) [CommRing R] : PowerSeries R :=
  etaRatio R ^ 4 * ((etaRatio R).expand 2 (by decide)) ^ 4 + 4 * X +
    81 * X ^ 2 * (etaRatioInv R ^ 4 * ((etaRatioInv R).expand 2 (by decide)) ^ 4)
@[simp] theorem constantCoeff_lvlSixRegular (R : Type*) [CommRing R] :
    (lvlSixRegular R).constantCoeff = 1 := by
  simp [lvlSixRegular]
@[simp] theorem map_lvlSixRegular {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (lvlSixRegular R) = lvlSixRegular S := by
  simp only [lvlSixRegular, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
    PowerSeries.map_expand, map_etaRatio, map_etaRatioInv]
theorem coeff_one_etaProduct (R : Type*) [CommRing R] :
    (etaProduct R).coeff 1 = -1 := by
  have h' := PowerSeries.coeff_pentagonalSeries_pentagonal R (1 : ℤ)
  rw [show pentagonal 1 = 1 by norm_num [pentagonal_def] <;> rfl] at h'
  simpa [etaProduct] using h'
theorem coeff_one_etaRatio (R : Type*) [CommRing R] : (etaRatio R).coeff 1 = -1 := by
  let B := (etaProduct R).expand 3 (by decide)
  have hB : B.constantCoeff = 1 := by simp [B]
  have h1 : B.coeff 1 = 0 := by simp [B, coeff_expand]
  have h := congrArg (PowerSeries.coeff 1) (PowerSeries.invOfUnit_mul B 1 hB)
  rw [coeff_one_mul] at h
  simp [hB, h1] at h
  simp [etaRatio, ← show B = (etaProduct R).expand 3 (by decide) from rfl, coeff_one_mul,
    coeff_one_etaProduct, h, constantCoeff_invOfUnit]
@[simp] theorem coeff_one_lvlSixRegular (R : Type*) [CommRing R] :
    (lvlSixRegular R).coeff 1 = 0 := by
  have h₂ : ((etaRatio R).expand 2 (by decide)).coeff 1 = 0 := by
    simp [coeff_expand]
  have hlast (B : PowerSeries R) : (81 * X ^ 2 * B).coeff 1 = 0 := by
    rw [mul_assoc, coeff_one_mul, coeff_one_mul (X ^ 2), coeff_one_pow]
    simp
  simp [lvlSixRegular, coeff_one_mul, coeff_one_pow, h₂,
    coeff_one_etaRatio, hlast, map_ofNat]
noncomputable def lvlSixFaber (R : Type*) [CommRing R] (n : ℕ) : Polynomial R :=
  faberPolynomial (lvlSixRegular R) n
end NewmanParity
end P4

section P5
open Filter Topology
open scoped BigOperators
namespace NewmanParity
noncomputable def complexTaylor (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial
@[simp] theorem coeff_complexTaylor (f : ℂ → ℂ) (n : ℕ) :
    (complexTaylor f).coeff n = iteratedDeriv n f 0 / n.factorial := by
  simp [complexTaylor]
theorem iteratedDeriv_eval (p : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun x ↦ p.eval x) = fun x ↦ ((Polynomial.derivative :
      Polynomial ℂ → Polynomial ℂ)^[n] p).eval x := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ']
    funext x
    exact (Polynomial.hasDerivAt _ _).deriv
@[simp] theorem complexTaylor_eval (p : Polynomial ℂ) :
    complexTaylor (fun x ↦ p.eval x) = (p : PowerSeries ℂ) := by
  ext n
  rw [coeff_complexTaylor, iteratedDeriv_eval]
  dsimp only
  rw [← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, Polynomial.coeff_coe, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)
theorem locallyUniform_iteratedDeriv {ι : Type*} {l : Filter ι}
    {p : ι → Polynomial ℂ} {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (h : TendstoLocallyUniformlyOn (fun i x ↦ (p i).eval x) f l V) (n : ℕ) :
    TendstoLocallyUniformlyOn (fun i ↦ iteratedDeriv n (fun x ↦ (p i).eval x))
      (iteratedDeriv n f) l V := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (Eventually.of_forall fun i ↦ by
      rw [iteratedDeriv_eval]
      exact (Polynomial.differentiable _).differentiableOn) hV
theorem etaProductAnalytic_locallyUniform :
    TendstoLocallyUniformlyOn (fun s : Finset ℕ ↦ fun q : ℂ ↦ ∏ n ∈ s, (1 - q ^ (n + 1)))
      etaProductAnalytic atTop (Metric.ball 0 1) :=
  hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
theorem complexTaylor_etaProductAnalytic_pow (k : ℕ) (hk : k ≠ 0) :
    complexTaylor (fun q ↦ etaProductAnalytic (q ^ k)) = (etaProduct ℂ).expand k hk := by
  let p (s : Finset ℕ) : Polynomial ℂ := ∏ j ∈ s, (1 - Polynomial.X ^ (j + 1))
  let V := Metric.ball (0 : ℂ) 1
  have hpow : Set.MapsTo (fun q : ℂ ↦ q ^ k) V V := by
    intro q hq
    simp only [V, Metric.mem_ball, dist_zero_right, norm_pow] at hq ⊢
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  let P (s : Finset ℕ) : Polynomial ℂ := Polynomial.expand ℂ k (p s)
  have heval (s : Finset ℕ) (q : ℂ) : (P s).eval q = ∏ n ∈ s, (1 - (q ^ k) ^ (n + 1)) := by
    change (Polynomial.evalRingHom q) ((Polynomial.expand ℂ k) (p s)) = _
    simp [p, map_prod, Polynomial.expand_X]
  have hlim : TendstoLocallyUniformlyOn (fun s q ↦ (P s).eval q)
      (fun q ↦ etaProductAnalytic (q ^ k)) atTop V := by
    simp only [heval]
    exact etaProductAnalytic_locallyUniform.comp (fun q ↦ q ^ k) hpow (by fun_prop)
  have hcoe (s : Finset ℕ) : (P s : PowerSeries ℂ) =
      PowerSeries.expand k hk (∏ j ∈ s, (1 - PowerSeries.X ^ (j + 1))) := by
    change Polynomial.coeToPowerSeries.ringHom ((Polynomial.expand ℂ k) (p s)) = _
    simp [p, map_prod, Polynomial.expand_X, PowerSeries.expand_X]
  ext n
  let f : ℂ → ℂ := fun q ↦ etaProductAnalytic (q ^ k)
  have h₀ : (0 : ℂ) ∈ V := by simp [V]
  have hd := ((locallyUniform_iteratedDeriv Metric.isOpen_ball hlim n).tendsto_at h₀).div_const
    (n.factorial : ℂ)
  have hd' : Tendsto (fun s ↦ (P s : PowerSeries ℂ).coeff n) atTop
      (𝓝 ((complexTaylor f).coeff n)) := by
    rw [coeff_complexTaylor]
    have hevalTaylor (s : Finset ℕ) : (P s : PowerSeries ℂ).coeff n =
        iteratedDeriv n (fun x ↦ (P s).eval x) 0 / n.factorial := by
      rw [← complexTaylor_eval, coeff_complexTaylor]
    simp only [hevalTaylor]
    exact hd
  have he : ∀ᶠ s in atTop, (P s : PowerSeries ℂ).coeff n =
      ((etaProduct ℂ).expand k hk).coeff n := by
    filter_upwards [coeff_etaProduct_eventually_eq ℂ (n / k)] with s hs
    simp only [hcoe, PowerSeries.coeff_expand, hs]
  exact tendsto_nhds_unique hd' (tendsto_const_nhds.congr' (by
    filter_upwards [he] with s hs
    exact hs.symm))
theorem complexTaylor_eq_of_eventuallyEq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    complexTaylor f = complexTaylor g := by
  ext n
  rw [coeff_complexTaylor, coeff_complexTaylor, h.iteratedDeriv_eq n]
theorem complexTaylor_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    complexTaylor (fun q ↦ f q * g q) = complexTaylor f * complexTaylor g := by
  ext n
  change (complexTaylor (f * g)).coeff n = _
  rw [coeff_complexTaylor, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have h : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have hn (j : ℕ) : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  simp only [coeff_complexTaylor]
  field_simp [hn]
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0) * h
theorem complexTaylor_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    complexTaylor (fun q ↦ f q + g q) = complexTaylor f + complexTaylor g := by
  ext n
  change (complexTaylor (f + g)).coeff n = _
  rw [coeff_complexTaylor, iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div, map_add,
    coeff_complexTaylor, coeff_complexTaylor]
theorem complexTaylor_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    complexTaylor (fun q ↦ f q ^ n) = complexTaylor f ^ n := by
  induction n with
  | zero => simpa using complexTaylor_eval (1 : Polynomial ℂ)
  | succ n ih =>
    simp only [pow_succ, complexTaylor_mul (hf.fun_pow n) hf, ih]
theorem complexTaylor_inv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 1) :
    complexTaylor (fun q ↦ (f q)⁻¹) = (complexTaylor f).invOfUnit 1 := by
  have hn : f 0 ≠ 0 := by rw [h0]; exact one_ne_zero
  have hloc : ∀ᶠ q in 𝓝 (0 : ℂ), f q ≠ 0 :=
    hf.continuousAt.eventually_ne hn
  have heq : (fun q ↦ f q * (f q)⁻¹) =ᶠ[𝓝 (0 : ℂ)] (fun _ ↦ 1) :=
    hloc.mono fun _ hq ↦ mul_inv_cancel₀ hq
  have h1 : complexTaylor f * complexTaylor (fun q ↦ (f q)⁻¹) = 1 := by
    rw [← complexTaylor_mul hf (hf.fun_inv hn), complexTaylor_eq_of_eventuallyEq heq]
    simpa using complexTaylor_eval (1 : Polynomial ℂ)
  have hconst : (complexTaylor f).constantCoeff = 1 := by
    rw [← congrFun PowerSeries.coeff_zero_eq_constantCoeff, coeff_complexTaylor]
    simpa using h0
  apply mul_left_cancel₀ (a := complexTaylor f)
  · intro hz
    rw [hz, map_zero] at hconst
    exact zero_ne_one hconst
  · rw [h1, PowerSeries.mul_invOfUnit _ 1 (by simpa using hconst)]
theorem etaProductAnalytic_zero : etaProductAnalytic 0 = 1 := by
  simp [etaProductAnalytic]
theorem differentiableOn_etaProductAnalytic :
    DifferentiableOn ℂ etaProductAnalytic (Metric.ball 0 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow
theorem analyticAt_etaProductAnalytic_pow (k : ℕ) (hk : k ≠ 0) :
    AnalyticAt ℂ (fun q ↦ etaProductAnalytic (q ^ k)) 0 := by
  have ha : AnalyticAt ℂ etaProductAnalytic 0 :=
    differentiableOn_etaProductAnalytic.analyticAt (Metric.isOpen_ball.mem_nhds (by simp))
  have h₀ : (0 : ℂ) ^ k = 0 := zero_pow hk
  have ha' : AnalyticAt ℂ etaProductAnalytic ((0 : ℂ) ^ k) := by rwa [h₀]
  have hpow : AnalyticAt ℂ (fun q : ℂ ↦ q ^ k) 0 := analyticAt_id.fun_pow k
  exact AnalyticAt.comp (f := fun q : ℂ ↦ q ^ k) (x := 0) ha' hpow
theorem analyticAt_etaRatioAnalytic (k : ℕ) (hk : k ≠ 0) :
    AnalyticAt ℂ (etaRatioAnalytic k) 0 := by
  have hk' : 3 * k ≠ 0 := mul_ne_zero (by decide) hk
  exact (analyticAt_etaProductAnalytic_pow k hk).fun_div
    (analyticAt_etaProductAnalytic_pow _ hk') (by simp [hk', etaProductAnalytic_zero])
theorem complexTaylor_etaRatioAnalytic (k : ℕ) (hk : k ≠ 0) :
    complexTaylor (etaRatioAnalytic k) = (etaRatio ℂ).expand k hk := by
  have hk' : 3 * k ≠ 0 := mul_ne_zero (by decide) hk
  have h0 : etaProductAnalytic ((0 : ℂ) ^ (3 * k)) = 1 := by
    simp [hk', etaProductAnalytic_zero]
  unfold etaRatioAnalytic etaRatio
  simp only [div_eq_mul_inv]
  rw [complexTaylor_mul (analyticAt_etaProductAnalytic_pow k hk)
    ((analyticAt_etaProductAnalytic_pow _ hk').fun_inv (by simp [h0])),
    complexTaylor_inv (analyticAt_etaProductAnalytic_pow _ hk') h0,
    complexTaylor_etaProductAnalytic_pow k hk, complexTaylor_etaProductAnalytic_pow _ hk',
    map_mul]
  have heq : (etaProduct ℂ).expand (3 * k) hk' =
      PowerSeries.expand k hk ((etaProduct ℂ).expand 3 (by decide)) := by
    simp only [Nat.mul_comm 3 k, PowerSeries.expand_mul k hk 3 (by decide)]
  rw [heq]
  congr 1
  let a := (etaProduct ℂ).expand 3 (by decide)
  let e := PowerSeries.expand (R := ℂ) k hk
  have ha : a.constantCoeff = 1 := by simp [a]
  have hea : (e a).constantCoeff = 1 := by simp [e, a]
  apply mul_left_cancel₀ (a := e a)
  · intro hz
    rw [hz, map_zero] at hea
    exact zero_ne_one hea
  · rw [PowerSeries.mul_invOfUnit _ 1 (by simpa using hea), ← map_mul,
      PowerSeries.mul_invOfUnit _ 1 (by simpa using ha), map_one]
theorem lvlSixRegularAnalyticU_eq : lvlSixRegularAnalyticU = fun q ↦
    etaRatioAnalytic 1 q ^ 4 * etaRatioAnalytic 2 q ^ 4 := by
  funext q
  simp only [lvlSixRegularAnalyticU, etaRatioAnalytic, pow_one, Nat.mul_one]
  rw [← div_mul_div_comm, mul_pow]
theorem analyticAt_lvlSixRegularAnalyticU :
    AnalyticAt ℂ lvlSixRegularAnalyticU 0 := by
  rw [lvlSixRegularAnalyticU_eq]
  exact ((analyticAt_etaRatioAnalytic 1 one_ne_zero).fun_pow 4).fun_mul
    ((analyticAt_etaRatioAnalytic 2 (by decide)).fun_pow 4)
theorem lvlSixRegularAnalyticU_zero : lvlSixRegularAnalyticU 0 = 1 := by
  simp [lvlSixRegularAnalyticU, etaProductAnalytic_zero]
theorem complexTaylor_lvlSixRegularAnalyticU :
    complexTaylor lvlSixRegularAnalyticU =
      etaRatio ℂ ^ 4 * ((etaRatio ℂ).expand 2 (by decide)) ^ 4 := by
  rw [lvlSixRegularAnalyticU_eq, complexTaylor_mul
    ((analyticAt_etaRatioAnalytic 1 one_ne_zero).fun_pow 4)
    ((analyticAt_etaRatioAnalytic 2 (by decide)).fun_pow 4),
    complexTaylor_pow (analyticAt_etaRatioAnalytic 1 one_ne_zero),
    complexTaylor_pow (analyticAt_etaRatioAnalytic 2 (by decide)),
    complexTaylor_etaRatioAnalytic 1 one_ne_zero, complexTaylor_etaRatioAnalytic 2 (by decide),
    PowerSeries.expand_one_apply]
noncomputable def lvlSixRegularAnalyticJ (q : ℂ) : ℂ :=
  lvlSixRegularAnalyticU q + 4 * q + 81 * q ^ 2 / lvlSixRegularAnalyticU q
@[simp] theorem lvlSixRegularAnalyticJ_zero : lvlSixRegularAnalyticJ 0 = 1 := by
  simp [lvlSixRegularAnalyticJ, lvlSixRegularAnalyticU_zero]
theorem analyticAt_lvlSixRegularAnalyticJ : AnalyticAt ℂ lvlSixRegularAnalyticJ 0 := by
  unfold lvlSixRegularAnalyticJ
  have hA := analyticAt_lvlSixRegularAnalyticU
  exact (hA.fun_add (analyticAt_const.fun_mul analyticAt_id)).fun_add
    ((analyticAt_const.fun_mul (analyticAt_id.fun_pow 2)).fun_div hA
      (by rw [lvlSixRegularAnalyticU_zero]; exact one_ne_zero))
theorem invOfUnit_lvlSixRegularU :
    (etaRatio ℂ ^ 4 * ((etaRatio ℂ).expand 2 (by decide)) ^ 4).invOfUnit 1 =
      etaRatioInv ℂ ^ 4 * ((etaRatioInv ℂ).expand 2 (by decide)) ^ 4 := by
  let A := etaRatio ℂ
  let B := etaRatioInv ℂ
  let e := PowerSeries.expand (R := ℂ) 2 (by decide)
  have hAB : A * B = 1 := etaRatio_mul_etaRatioInv ℂ
  have heAB : e A * e B = 1 := by rw [← map_mul, hAB, map_one]
  have hp : (A ^ 4 * (e A) ^ 4) * (B ^ 4 * (e B) ^ 4) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, hAB, heAB, one_pow, one_mul]
  have hconst : (A ^ 4 * (e A) ^ 4).constantCoeff = 1 := by simp [A, e]
  apply mul_left_cancel₀ (a := A ^ 4 * (e A) ^ 4)
  · intro hz
    rw [hz, map_zero] at hconst
    exact zero_ne_one hconst
  · rw [PowerSeries.mul_invOfUnit _ 1 (by simpa using hconst), hp]
theorem complexTaylor_lvlSixRegularAnalyticJ :
    complexTaylor lvlSixRegularAnalyticJ = lvlSixRegular ℂ := by
  have hA := analyticAt_lvlSixRegularAnalyticU
  have hA0 : lvlSixRegularAnalyticU 0 ≠ 0 := by
    rw [lvlSixRegularAnalyticU_zero]; exact one_ne_zero
  have hmonomial (a n : ℕ) : complexTaylor (fun q : ℂ ↦ (a : ℂ) * q ^ n) =
      (a : PowerSeries ℂ) * PowerSeries.X ^ n := by
    have h := complexTaylor_eval ((a : Polynomial ℂ) * Polynomial.X ^ n)
    change complexTaylor (fun q ↦ Polynomial.evalRingHom q ((a : Polynomial ℂ) *
      Polynomial.X ^ n)) = Polynomial.coeToPowerSeries.ringHom
        ((a : Polynomial ℂ) * Polynomial.X ^ n) at h
    simpa only [map_mul, map_pow, map_natCast, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] using h
  have h4 : complexTaylor (fun q : ℂ ↦ 4 * q) = 4 * PowerSeries.X := by
    simpa only [pow_one, Nat.cast_ofNat] using hmonomial 4 1
  have h81 : complexTaylor (fun q : ℂ ↦ 81 * q ^ 2) = 81 * PowerSeries.X ^ 2 :=
    by simpa only [Nat.cast_ofNat] using hmonomial 81 2
  have h4a : AnalyticAt ℂ (fun q : ℂ ↦ 4 * q) 0 :=
    analyticAt_const.fun_mul analyticAt_id
  have h81a : AnalyticAt ℂ (fun q : ℂ ↦ 81 * q ^ 2) 0 :=
    analyticAt_const.fun_mul (analyticAt_id.fun_pow 2)
  unfold lvlSixRegularAnalyticJ lvlSixRegular
  simp only [div_eq_mul_inv]
  rw [complexTaylor_add (hA.fun_add h4a) (h81a.fun_mul (hA.fun_inv hA0)),
    complexTaylor_add hA h4a, complexTaylor_mul h81a (hA.fun_inv hA0), h4, h81,
    complexTaylor_inv hA lvlSixRegularAnalyticU_zero,
    complexTaylor_lvlSixRegularAnalyticU, invOfUnit_lvlSixRegularU]
end NewmanParity
end P5

section P6
open UpperHalfPlane PowerSeries Filter Topology
namespace NewmanParity
theorem coeff_two_mul_complex (f g : PowerSeries ℂ) :
    (f * g).coeff 2 = f.constantCoeff * g.coeff 2 + f.coeff 1 * g.coeff 1 +
      f.coeff 2 * g.constantCoeff := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, show (2 : ℕ) - 1 = 1 by decide, Nat.sub_self,
    coeff_zero_eq_constantCoeff]
theorem coeff_two_etaRatio_complex : (etaRatio ℂ).coeff 2 = -1 := by
  let f := etaProduct ℂ
  let g := f.expand 3 (by decide)
  have h0 : g.constantCoeff = 1 := by simp [g, f]
  have h1 : g.coeff 1 = 0 := by simp [g, coeff_expand]
  have h2 : g.coeff 2 = 0 := by norm_num [g, coeff_expand]
  have h := congrArg (PowerSeries.coeff 2) (PowerSeries.mul_invOfUnit g 1 (by simpa using h0))
  rw [coeff_two_mul_complex, h0, h1, h2] at h
  have hi : (g.invOfUnit 1).coeff 1 = 0 := by
    have h' := congrArg (PowerSeries.coeff 1) (PowerSeries.mul_invOfUnit g 1 (by simpa using h0))
    rw [coeff_one_mul, h0, h1] at h'
    simpa using h'
  have hf : f.coeff 2 = -1 := by
    have h' := PowerSeries.coeff_pentagonalSeries_pentagonal ℂ (-1 : ℤ)
    rw [show pentagonal (-1) = 2 by norm_num [pentagonal_def] <;> rfl] at h'
    simpa [f, etaProduct] using h'
  change (f * g.invOfUnit 1).coeff 2 = -1
  rw [coeff_two_mul_complex, hi, hf]
  have hj : (g.invOfUnit 1).coeff 2 = 0 := by simpa using h
  simp [hj, PowerSeries.constantCoeff_invOfUnit]
theorem coeff_low_cusp_difference (n : ℕ) (hn : n < 3) :
    let R := etaRatio ℂ
    let e := PowerSeries.expand (R := ℂ) 2 (by decide)
    let A := R ^ 4 * (e R) ^ 4
    (X * R ^ 12 + (e R) ^ 12 - A ^ 2 - 9 * X * A).coeff n = 0 := by
  let R := etaRatio ℂ
  let e := PowerSeries.expand (R := ℂ) 2 (by decide)
  let A := R ^ 4 * (e R) ^ 4
  change (X * R ^ 12 + (e R) ^ 12 - A ^ 2 - 9 * X * A).coeff n = 0
  have hR0 : R.constantCoeff = 1 := constantCoeff_etaRatio ℂ
  have hR1 : R.coeff 1 = -1 := coeff_one_etaRatio ℂ
  have hR2 : R.coeff 2 = -1 := coeff_two_etaRatio_complex
  have he0 : ∀ f : PowerSeries ℂ, (e f).constantCoeff = f.constantCoeff := by
    intro f; simp [e]
  have he1 : ∀ f : PowerSeries ℂ, (e f).coeff 1 = 0 := by
    intro f; simp [e, coeff_expand]
  have he2 : ∀ f : PowerSeries ℂ, (e f).coeff 2 = f.coeff 1 := by
    intro f; simp [e, coeff_expand]
  have hA0 : A.constantCoeff = 1 := by simp [A, he0, hR0]
  have hpow1 (k : ℕ) : (R ^ k).coeff 1 = -(k : ℂ) := by
    simp [coeff_one_pow, hR0, hR1]
  have hpow2 : (R ^ 8).coeff 2 = 20 := by
    have hs (k : ℕ) : (R ^ (k + k)).coeff 2 =
        (R ^ k).coeff 2 + (k : ℂ) ^ 2 + (R ^ k).coeff 2 := by
      rw [pow_add, coeff_two_mul_complex, hpow1]
      simp [hR0, pow_two]
    rw [show (8 : ℕ) = 4 + 4 by decide, hs, show (4 : ℕ) = 2 + 2 by decide, hs,
      show (2 : ℕ) = 1 + 1 by decide, hs]
    norm_num [hR2]
  have hA1 : A.coeff 1 = -4 := by
    rw [show A = R ^ 4 * e (R ^ 4) by simp [A], coeff_one_mul, he0, he1, hpow1]
    simp [hR0]
  have hA22 : (A ^ 2).coeff 2 = 12 := by
    rw [show A ^ 2 = R ^ 8 * e (R ^ 8) by
      dsimp only [A]
      rw [mul_pow, ← pow_mul, ← pow_mul, map_pow],
      coeff_two_mul_complex, he2, he0, he1, hpow1, hpow2]
    norm_num [hR0]
  have h9 : (9 : PowerSeries ℂ) = PowerSeries.C 9 := (map_ofNat PowerSeries.C 9).symm
  rw [h9]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · simp [coeff_zero_eq_constantCoeff, hR0, he0, hA0]
  · simp only [map_sub, map_add, coeff_one_mul, coeff_one_pow, map_pow, hR0,
      hA0, hA1, constantCoeff_X, constantCoeff_C, coeff_one_X, he0, he1]
    norm_num
  · rw [map_sub, map_sub, map_add, coeff_two_mul_complex, coeff_two_mul_complex (C 9 * X),
      ← map_pow, he2, hpow1, hA22, hA1, hA0, coeff_two_mul_complex (C 9) X,
      coeff_one_mul (C 9) X, map_mul]
    norm_num [hR0, PowerSeries.coeff_X, PowerSeries.coeff_C]
theorem complexTaylor_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    complexTaylor (fun q ↦ f q - g q) = complexTaylor f - complexTaylor g := by
  ext n
  rw [coeff_complexTaylor, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div, map_sub,
    coeff_complexTaylor, coeff_complexTaylor]
theorem complexTaylor_linear (a : ℂ) :
    complexTaylor (fun q ↦ a * q) = PowerSeries.C a * X := by
  have h := complexTaylor_eval (Polynomial.C a * Polynomial.X)
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X] using h
theorem tendsto_levelThreeAnalyticT_sum_sub_lvlSixAnalyticU :
    Tendsto (fun z : ℍ ↦ levelThreeAnalyticT z +
      (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ (12 : ℕ) -
      lvlSixAnalyticU z ^ 2 - 9 * lvlSixAnalyticU z) atImInfty (𝓝 0) := by
  let q : ℍ → ℂ := fun z ↦ Function.Periodic.qParam 1 (z : ℂ)
  let U := lvlSixRegularAnalyticU
  let T := etaRatioAnalytic 1
  let T₂ := etaRatioAnalytic 2
  let H : ℂ → ℂ := fun r ↦ r * T r ^ 12 + T₂ r ^ 12 - U r ^ 2 - 9 * r * U r
  have hT : AnalyticAt ℂ T 0 := analyticAt_etaRatioAnalytic 1 one_ne_zero
  have hT₂ : AnalyticAt ℂ T₂ 0 := analyticAt_etaRatioAnalytic 2 (by decide)
  have hU : AnalyticAt ℂ U 0 := analyticAt_lvlSixRegularAnalyticU
  have hId : AnalyticAt ℂ (fun r : ℂ ↦ r) 0 := analyticAt_id
  have hleft := (hId.fun_mul (hT.fun_pow 12)).fun_add (hT₂.fun_pow 12)
  have hright : AnalyticAt ℂ (fun r : ℂ ↦ 9 * r) 0 := analyticAt_const.fun_mul analyticAt_id
  have hH : AnalyticAt ℂ H 0 := (hleft.fun_sub (hU.fun_pow 2)).fun_sub (hright.fun_mul hU)
  have hcoef (n : ℕ) (hn : n < 3) : (complexTaylor H).coeff n = 0 := by
    have hid : complexTaylor (fun r : ℂ ↦ r) = (X : PowerSeries ℂ) := by
      simpa only [Polynomial.eval_X, Polynomial.coe_X] using
        complexTaylor_eval (Polynomial.X : Polynomial ℂ)
    unfold H
    rw [complexTaylor_sub (hleft.fun_sub (hU.fun_pow 2)) (hright.fun_mul hU),
      complexTaylor_sub hleft (hU.fun_pow 2),
      complexTaylor_add (hId.fun_mul (hT.fun_pow 12)) (hT₂.fun_pow 12),
      complexTaylor_mul hId (hT.fun_pow 12), complexTaylor_mul hright hU,
      complexTaylor_linear, hid, complexTaylor_pow hT, complexTaylor_pow hT₂, complexTaylor_pow hU,
      show complexTaylor T = etaRatio ℂ by
        change complexTaylor (etaRatioAnalytic 1) = _
        rw [complexTaylor_etaRatioAnalytic 1 one_ne_zero, expand_one_apply],
      show complexTaylor T₂ = (etaRatio ℂ).expand 2 (by decide) from
        complexTaylor_etaRatioAnalytic 2 (by decide),
      show complexTaylor U = _ from complexTaylor_lvlSixRegularAnalyticU,
      map_ofNat C 9]
    exact coeff_low_cusp_difference n hn
  obtain ⟨G, hG, hGid⟩ := hH.exists_eventuallyEq_sum_add_pow_mul 3
  have hfactor : ∀ᶠ r : ℂ in 𝓝 0, H r = r ^ 3 * G r := by
    filter_upwards [hGid] with r hr
    rw [hr, Finset.sum_eq_zero]
    · simp
    · intro i hi
      have hz := hcoef i (Finset.mem_range.mp hi)
      rw [coeff_complexTaylor, div_eq_zero_iff] at hz
      have hn : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
      rw [hz.resolve_right hn, smul_zero]
  have hq : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty zero_lt_one
  have hlim : Tendsto (fun z ↦ q z * G (q z)) atImInfty (𝓝 0) := by
    simpa using hq.mul (hG.continuousAt.tendsto.comp hq)
  refine hlim.congr' ?_
  filter_upwards [hq.eventually hfactor] with z hz
  have hz0 : q z ≠ 0 := Function.Periodic.qParam_ne_zero _
  have h₁ : q z * levelThreeAnalyticT z = T (q z) ^ 12 := qParam_mul_levelThreeAnalyticT z
  have h₂ : q z ^ 2 * (ModularForm.eta (2 * (z : ℂ)) /
      ModularForm.eta (6 * (z : ℂ))) ^ 12 = T₂ (q z) ^ 12 :=
    qParam_sq_mul_doubleLevelThreeAnalyticT z
  have h₃ : q z * lvlSixAnalyticU z = U (q z) := qParam_mul_lvlSixAnalyticU z
  apply mul_left_cancel₀ (pow_ne_zero 2 hz0)
  rw [show q z ^ 2 * (q z * G (q z)) = H (q z) by rw [hz]; ring]
  dsimp only [H]
  rw [← h₁, ← h₂, ← h₃]
  ring
end NewmanParity
end P6

section P7
open Complex Filter UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold Topology UpperHalfPlane
namespace NewmanParity
def cuspMatrix (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  NewmanParity.newSL !![a, b; c, d] (by simpa [Matrix.det_fin_two_of] using h)
def cuspTwoMatrix : SL(2, ℤ) := cuspMatrix 1 (-1) 3 (-2) (by decide)
def cuspThreeMatrix : SL(2, ℤ) := cuspMatrix 1 (-2) 2 (-3) (by decide)
def cuspRepresentative (i : Fin 4) : SL(2, ℤ) :=
  ![1, S, cuspTwoMatrix, cuspThreeMatrix] i
def cuspBottomLeft (i : Fin 4) : ℤ := ![0, 1, 3, 2] i
def cuspBottomRight (i : Fin 4) : ℤ := ![1, 0, -2, -3] i
theorem cuspRepresentative_apply₁₀ (i : Fin 4) :
    cuspRepresentative i 1 0 = cuspBottomLeft i := by decide +revert
theorem cuspRepresentative_apply₁₁ (i : Fin 4) :
    cuspRepresentative i 1 1 = cuspBottomRight i := by decide +revert
theorem cuspResidues : ∀ c d : ZMod 6, ∃ (i : Fin 4) (j : Fin 6),
    c * ((cuspBottomRight i : ZMod 6) + (cuspBottomLeft i : ZMod 6) * j.val) -
      d * (cuspBottomLeft i : ZMod 6) = 0 := by decide
theorem mul_inv_cusp_translate_apply₁₀ (g r : SL(2, ℤ)) (j : ℤ) :
    (g * (r * T ^ j)⁻¹) 1 0 = g 1 0 * (r 1 1 + r 1 0 * j) - g 1 1 * r 1 0 := by
  rw [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    ← zpow_neg, ModularGroup.coe_T_zpow, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  <;> ring
theorem cusp_decomposition (g : SL(2, ℤ)) :
    ∃ (γ : SL(2, ℤ)) (i : Fin 4) (j : ℤ), (6 : ℤ) ∣ γ 1 0 ∧
      g = γ * cuspRepresentative i * T ^ j := by
  obtain ⟨i, j, h⟩ := cuspResidues (g 1 0) (g 1 1)
  let r := cuspRepresentative i
  let γ := g * (r * T ^ (j.val : ℤ))⁻¹
  refine ⟨γ, i, j.val, ?_, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 6).mp
    dsimp only [γ, r]
    rw [mul_inv_cusp_translate_apply₁₀, cuspRepresentative_apply₁₀,
      cuspRepresentative_apply₁₁]
    push_cast
    exact h
  · simp [γ, r, mul_assoc]
theorem tendsto_T_zpow_atImInfty (j : ℤ) :
    Tendsto (fun z : ℍ ↦ T ^ j • z) atImInfty atImInfty := by
  change Tendsto _ atImInfty (comap UpperHalfPlane.im atTop)
  rw [tendsto_comap_iff]
  simpa only [Function.comp_def, modular_T_zpow_smul, vadd_im, atImInfty]
    using (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop)
theorem bounded_cusp_of_representatives {f : ℍ → ℂ}
    (hΓ : ∀ g : SL(2, ℤ), (6 : ℤ) ∣ g 1 0 → ∀ z : ℍ, f (g • z) = f z)
    (hrep : ∀ i : Fin 4, IsBoundedAtImInfty (fun z ↦ f (cuspRepresentative i • z)))
    (g : SL(2, ℤ)) : IsBoundedAtImInfty (fun z ↦ f (g • z)) := by
  obtain ⟨γ, i, j, hγ, rfl⟩ := cusp_decomposition g
  simpa only [IsBoundedAtImInfty, BoundedAtFilter, Function.comp_def, mul_smul,
    Pi.one_def, hΓ γ hγ] using
    (hrep i).comp_tendsto (tendsto_T_zpow_atImInfty j)
theorem slash_zero_apply (f : ℍ → ℂ) (g : SL(2, ℤ)) :
    f ∣[(0 : ℤ)] g = fun z ↦ f (g • z) := by
  funext z
  simp [ModularForm.SL_slash_apply]
theorem constant_of_lvlSix_cusps (f : ℍ → ℂ) (hf : MDiff f)
    (hΓ : ∀ g : SL(2, ℤ), (6 : ℤ) ∣ g 1 0 → ∀ z : ℍ, f (g • z) = f z)
    (hrep : ∀ i : Fin 4, IsBoundedAtImInfty (fun z ↦ f (cuspRepresentative i • z))) :
    ∃ c : ℂ, f = Function.const ℍ c := by
  let Γ := (CongruenceSubgroup.Gamma0 6).map (mapGL ℝ)
  let mf : ModularForm Γ 0 := {
    toFun := f
    slash_action_eq' := by
      intro g hg
      obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.mp hg
      change f ∣[(0 : ℤ)] (γ : GL (Fin 2) ℝ) = f
      rw [← ModularForm.SL_slash, slash_zero_apply]
      exact funext (hΓ γ ((ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 6).mp
        (CongruenceSubgroup.Gamma0_mem.mp hγ)))
    holo' := hf
    bdd_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff'] at hc
      obtain ⟨g, rfl⟩ := hc
      rw [OnePoint.IsBoundedAt.smul_iff, OnePoint.isBoundedAt_infty_iff]
      change IsBoundedAtImInfty (f ∣[(0 : ℤ)] (g : GL (Fin 2) ℝ))
      rw [← ModularForm.SL_slash, slash_zero_apply]
      exact bounded_cusp_of_representatives hΓ hrep g }
  exact ModularForm.eq_const_of_weight_zero mf
noncomputable def etaSymmetricDifference (z : ℍ) : ℂ :=
  levelThreeAnalyticT z + (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12 -
    lvlSixAnalyticU z ^ 2 - 9 * lvlSixAnalyticU z
theorem eta_mul_differentiable {z : ℂ} (hz : z ∈ upperHalfPlaneSet) {a : ℝ} (ha : 0 < a) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta ((a : ℂ) * w)) z := by
  have h : (a : ℂ) * z ∈ upperHalfPlaneSet := by
    change 0 < ((a : ℂ) * z).im
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      using mul_pos ha hz
  exact (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet h).comp z
    (show DifferentiableAt ℂ (fun w : ℂ ↦ (a : ℂ) * w) z by fun_prop)
theorem etaSymmetricDifference_mdifferentiable : MDiff etaSymmetricDifference := by
  rw [mdifferentiable_iff]
  let f (z : ℂ) :=
    let t₁ := (ModularForm.eta z / ModularForm.eta (3 * z)) ^ (12 : ℕ)
    let t₂ := (ModularForm.eta (2 * z) / ModularForm.eta (6 * z)) ^ (12 : ℕ)
    let U := ((ModularForm.eta z * ModularForm.eta (2 * z)) /
      (ModularForm.eta (3 * z) * ModularForm.eta (6 * z))) ^ (4 : ℕ)
    t₁ + t₂ - U ^ 2 - 9 * U
  refine DifferentiableOn.congr (f := f) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · apply DifferentiableAt.differentiableWithinAt
    have h₁ := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
    have h₂ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (2 * w)) z := by
      simpa only [Complex.ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 2)
    have h₃ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (3 * w)) z := by
      simpa only [Complex.ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 3)
    have h₆ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (6 * w)) z := by
      simpa only [Complex.ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 6)
    have h₃' : ModularForm.eta (3 * z) ≠ 0 := ModularForm.eta_ne_zero (by
      change 0 < ((3 : ℂ) * z).im
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) hz)
    have h₆' : ModularForm.eta (6 * z) ≠ 0 := ModularForm.eta_ne_zero (by
      change 0 < ((6 : ℂ) * z).im
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 6) hz)
    have hU := ((h₁.mul h₂).div (h₃.mul h₆) (mul_ne_zero h₃' h₆')).pow 4
    have hC : DifferentiableAt ℂ (fun _ : ℂ ↦ (9 : ℂ)) z := by fun_prop
    exact ((((h₁.div h₃ h₃').pow 12).add ((h₂.div h₆ h₆').pow 12)).sub (hU.pow 2)).sub
      (hC.mul hU)
  · simp [f, etaSymmetricDifference, levelThreeAnalyticT, lvlSixAnalyticU,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz]
theorem etaSymmetricDifference_smul (g : SL(2, ℤ)) (hg : (6 : ℤ) ∣ g 1 0) (z : ℍ) :
    etaSymmetricDifference (g • z) = etaSymmetricDifference z := by
  have h3 : (3 : ℤ) ∣ g 1 0 := (by decide : (3 : ℤ) ∣ 6).trans hg
  simp only [etaSymmetricDifference, levelThreeAnalyticT_smul g h3,
    levelThreeAnalyticT_double_smul g hg, lvlSixAnalyticU_smul g hg]
theorem etaSymmetricDifference_atkinLehnerTwo (z : ℍ) :
    etaSymmetricDifference (lvlSixAtkinLehnerTwo z) = etaSymmetricDifference z := by
  simp only [etaSymmetricDifference, levelThreeAnalyticT_atkinLehnerTwo,
    levelThreeAnalyticT_double_atkinLehnerTwo, lvlSixAnalyticU_atkinLehnerTwo, add_comm]
theorem tendsto_pos_real_smul_atImInfty (a : {x : ℝ // 0 < x}) :
    Tendsto (fun z : ℍ ↦ a • z) atImInfty atImInfty := by
  change Tendsto _ atImInfty (comap UpperHalfPlane.im atTop)
  rw [tendsto_comap_iff]
  simpa only [Function.comp_def, pos_real_im, atImInfty] using
    (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop a.property
noncomputable def halfScale : {x : ℝ // 0 < x} := ⟨1 / 2, by norm_num⟩
noncomputable def thirdScale : {x : ℝ // 0 < x} := ⟨1 / 3, by norm_num⟩
noncomputable def sixthScale : {x : ℝ // 0 < x} := ⟨1 / 6, by norm_num⟩
theorem cuspTwoMatrix_smul (z : ℍ) :
    cuspTwoMatrix • z = lvlSixAtkinLehnerTwo (halfScale • z) := by
  apply UpperHalfPlane.ext
  rw [coe_lvlSixAtkinLehnerTwo, coe_specialLinearGroup_apply, coe_pos_real_smul]
  norm_num [cuspTwoMatrix, cuspMatrix, halfScale, Complex.real_smul,
    Matrix.SpecialLinearGroup.coe_mk]
  congr 1 <;> ring
theorem cuspThreeMatrix_smul (z : ℍ) :
    cuspThreeMatrix • z = lvlSixAtkinLehnerThree (thirdScale • z) := by
  apply UpperHalfPlane.ext
  rw [coe_lvlSixAtkinLehnerThree, coe_specialLinearGroup_apply, coe_pos_real_smul]
  norm_num [cuspThreeMatrix, cuspMatrix, thirdScale, Complex.real_smul,
    Matrix.SpecialLinearGroup.coe_mk]
  congr 1 <;> ring
theorem cuspS_smul (z : ℍ) : S • z = lvlSixFricke (sixthScale • z) := by
  apply UpperHalfPlane.ext
  rw [coe_lvlSixFricke, coe_pos_real_smul, modular_S_smul, Complex.real_smul]
  change (-(z : ℂ))⁻¹ = -(6 * (((1 / 6 : ℝ) : ℂ) * z))⁻¹
  rw [inv_neg]
  push_cast
  congr 2
  ring
theorem qParam_tendsto_zero :
    Tendsto (fun z : ℍ ↦ Function.Periodic.qParam 1 (z : ℂ)) atImInfty (𝓝 0) :=
  UpperHalfPlane.qParam_tendsto_atImInfty (by norm_num : (0 : ℝ) < 1)
theorem tendsto_inv_of_normalized {f g : ℍ → ℂ}
    (hf : ∀ z, f z ≠ 0) (hg : ∀ z, g z ≠ 0) (hg₀ : Tendsto g atImInfty (𝓝 0))
    (hR : Tendsto (fun z ↦ g z * f z) atImInfty (𝓝 1)) :
    Tendsto (fun z ↦ (f z)⁻¹) atImInfty (𝓝 0) := by
  have he : (fun z ↦ g z / (g z * f z)) = fun z ↦ (f z)⁻¹ := by
    funext z
    field_simp [hg z, hf z]
  simpa only [Pi.div_def, he, zero_div] using hg₀.div hR one_ne_zero
theorem etaRatioAnalytic_tendsto (k : ℕ) (hk : k ≠ 0) :
    Tendsto (fun z : ℍ ↦ etaRatioAnalytic k (Function.Periodic.qParam 1 (z : ℂ)) ^ (12 : ℕ))
      atImInfty (𝓝 1) := by
  have hz : etaProductAnalytic 0 = 1 := by simp [etaProductAnalytic]
  have h₀ : etaRatioAnalytic k 0 = 1 := by
    simp [etaRatioAnalytic, hk, hz]
  have h := (analyticAt_etaRatioAnalytic k hk).continuousAt.tendsto.comp qParam_tendsto_zero
  simpa only [Function.comp_def, h₀, one_pow] using h.pow 12
theorem levelThreeAnalyticT_inv_tendsto :
    Tendsto (fun z : ℍ ↦ (levelThreeAnalyticT z)⁻¹) atImInfty (𝓝 0) := by
  apply tendsto_inv_of_normalized (g := fun z ↦ Function.Periodic.qParam 1 (z : ℂ))
    levelThreeAnalyticT_ne_zero (fun _ ↦ Complex.exp_ne_zero _) qParam_tendsto_zero
  simpa only [qParam_mul_levelThreeAnalyticT] using etaRatioAnalytic_tendsto 1 one_ne_zero
theorem levelThreeAnalyticT_double_inv_tendsto :
    Tendsto (fun z : ℍ ↦
      ((ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ (12 : ℕ))⁻¹)
      atImInfty (𝓝 0) := by
  have hne (z : ℍ) :
      (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ (12 : ℕ) ≠ 0 := by
    have h := pow_ne_zero 3 (lvlSixAnalyticU_ne_zero z)
    rw [← levelThreeAnalyticT_mul_double] at h
    exact (mul_ne_zero_iff.mp h).2
  apply tendsto_inv_of_normalized (g := fun z ↦ Function.Periodic.qParam 1 (z : ℂ) ^ (2 : ℕ))
    hne (fun _ ↦ pow_ne_zero 2 (Complex.exp_ne_zero _))
  · simpa only [zero_pow (Nat.succ_ne_zero 1)] using qParam_tendsto_zero.pow 2
  · simpa only [qParam_sq_mul_doubleLevelThreeAnalyticT] using
      etaRatioAnalytic_tendsto 2 (by decide)
theorem lvlSixAnalyticU_inv_tendsto :
    Tendsto (fun z : ℍ ↦ (lvlSixAnalyticU z)⁻¹) atImInfty (𝓝 0) := by
  have hz : etaProductAnalytic 0 = 1 := by simp [etaProductAnalytic]
  have h₀ : lvlSixRegularAnalyticU 0 = 1 := by simp [lvlSixRegularAnalyticU, hz]
  apply tendsto_inv_of_normalized (g := fun z ↦ Function.Periodic.qParam 1 (z : ℂ))
    lvlSixAnalyticU_ne_zero (fun _ ↦ Complex.exp_ne_zero _) qParam_tendsto_zero
  have h := analyticAt_lvlSixRegularAnalyticU.continuousAt.tendsto.comp qParam_tendsto_zero
  simpa only [Function.comp_def, h₀, qParam_mul_lvlSixAnalyticU] using h
theorem etaSymmetricDifference_tendsto_atkinLehnerThree :
    Tendsto (fun z ↦ etaSymmetricDifference (lvlSixAtkinLehnerThree z)) atImInfty (𝓝 0) := by
  have h₁ := levelThreeAnalyticT_inv_tendsto.const_mul (3 ^ (6 : ℕ))
  have h₂ := levelThreeAnalyticT_double_inv_tendsto.const_mul (3 ^ (6 : ℕ))
  have hU := lvlSixAnalyticU_inv_tendsto.const_mul 81
  have ht := (((h₁.add h₂).sub (hU.pow 2)).sub (hU.const_mul 9))
  simp only [etaSymmetricDifference, levelThreeAnalyticT_atkinLehnerThree,
    levelThreeAnalyticT_double_atkinLehnerThree, lvlSixAnalyticU_atkinLehnerThree]
  simpa only [div_eq_mul_inv, mul_zero, add_zero, sub_zero, zero_pow (Nat.succ_ne_zero 1)] using ht
theorem etaSymmetricDifference_cusps
    (h₀ : Tendsto etaSymmetricDifference atImInfty (𝓝 0))
    (h₃ : Tendsto (fun z ↦ etaSymmetricDifference (lvlSixAtkinLehnerThree z))
      atImInfty (𝓝 0)) :
    ∀ i : Fin 4, IsBoundedAtImInfty (fun z ↦ etaSymmetricDifference (cuspRepresentative i • z)) :=
  fun i ↦ by
  apply IsZeroAtImInfty.isBoundedAtImInfty
  change Tendsto (fun z ↦ etaSymmetricDifference (cuspRepresentative i • z)) atImInfty (𝓝 0)
  fin_cases i
  · change Tendsto (fun z : ℍ ↦ etaSymmetricDifference ((1 : SL(2, ℤ)) • z)) _ _
    simpa only [one_smul] using h₀
  · change Tendsto (fun z : ℍ ↦ etaSymmetricDifference (S • z)) _ _
    have ht := h₃.comp ((tendsto_T_zpow_atImInfty 1).comp
      (tendsto_pos_real_smul_atImInfty sixthScale))
    simpa only [cuspS_smul, lvlSixFricke_eq_atkinLehner_comp,
      etaSymmetricDifference_atkinLehnerTwo, Function.comp_def, zpow_one] using ht
  · change Tendsto (fun z : ℍ ↦ etaSymmetricDifference (cuspTwoMatrix • z)) _ _
    simpa only [cuspTwoMatrix_smul, etaSymmetricDifference_atkinLehnerTwo, Function.comp_def] using
      h₀.comp (tendsto_pos_real_smul_atImInfty halfScale)
  · change Tendsto (fun z : ℍ ↦ etaSymmetricDifference (cuspThreeMatrix • z)) _ _
    simpa only [cuspThreeMatrix_smul, Function.comp_def] using
      h₃.comp (tendsto_pos_real_smul_atImInfty thirdScale)
theorem levelThreeAnalyticT_sum_double (z : ℍ) :
    levelThreeAnalyticT z + (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12 =
      lvlSixAnalyticU z ^ 2 + 9 * lvlSixAnalyticU z := by
  have h₀ : Tendsto etaSymmetricDifference atImInfty (𝓝 0) :=
    tendsto_levelThreeAnalyticT_sum_sub_lvlSixAnalyticU
  obtain ⟨c, hc⟩ := constant_of_lvlSix_cusps etaSymmetricDifference
    etaSymmetricDifference_mdifferentiable etaSymmetricDifference_smul
    (etaSymmetricDifference_cusps h₀ etaSymmetricDifference_tendsto_atkinLehnerThree)
  rw [hc] at h₀
  have hz : c = 0 := tendsto_nhds_unique tendsto_const_nhds h₀
  have h := congrFun hc z
  rw [Function.const_apply, hz, etaSymmetricDifference, sub_sub] at h
  exact sub_eq_zero.mp h
end NewmanParity
end P7

section P8
open Complex Filter UpperHalfPlane ModularGroup
open scoped MatrixGroups ModularForm Manifold Topology UpperHalfPlane
namespace NewmanParity
noncomputable def inverseCuspWidth (w : ℕ) (hw : 0 < w) : {a : ℝ // 0 < a} :=
  ⟨(w : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hw)⟩
theorem lvlSixAnalyticJ_fricke (z : ℍ) : lvlSixAnalyticJ (lvlSixFricke z) =
    lvlSixAnalyticJ z := by
  rw [lvlSixFricke_eq_atkinLehner_comp, lvlSixAnalyticJ_atkinLehnerTwo,
    lvlSixAnalyticJ_atkinLehnerThree]
  exact lvlSixAnalyticJ_smul T (by simp) z
def lvlSixCuspWidth (i : Fin 4) : ℕ := ![1, 6, 2, 3] i
theorem lvlSixCuspWidth_pos (i : Fin 4) : 0 < lvlSixCuspWidth i := by
  decide +revert
theorem lvlSixCuspWidth_dvd (i : Fin 4) : lvlSixCuspWidth i ∣ 6 := by
  decide +revert
theorem lvlSixAnalyticJ_cuspRepresentative_width (i : Fin 4) (z : ℍ) :
    lvlSixAnalyticJ (cuspRepresentative i • z) =
      lvlSixAnalyticJ (inverseCuspWidth (lvlSixCuspWidth i)
        (lvlSixCuspWidth_pos i) • z) := by
  fin_cases i
  · change lvlSixAnalyticJ ((1 : SL(2, ℤ)) • z) =
      lvlSixAnalyticJ (inverseCuspWidth 1 (by decide) • z)
    have hz : inverseCuspWidth 1 (by decide) • z = z := by
      apply UpperHalfPlane.ext
      simp [coe_pos_real_smul, inverseCuspWidth]
    rw [one_smul, hz]
  · change lvlSixAnalyticJ (S • z) =
      lvlSixAnalyticJ (inverseCuspWidth 6 (by decide) • z)
    rw [cuspS_smul, lvlSixAnalyticJ_fricke]
    simp [sixthScale, inverseCuspWidth, one_div]
  · change lvlSixAnalyticJ (cuspTwoMatrix • z) =
      lvlSixAnalyticJ (inverseCuspWidth 2 (by decide) • z)
    rw [cuspTwoMatrix_smul, lvlSixAnalyticJ_atkinLehnerTwo]
    simp [halfScale, inverseCuspWidth, one_div]
  · change lvlSixAnalyticJ (cuspThreeMatrix • z) =
      lvlSixAnalyticJ (inverseCuspWidth 3 (by decide) • z)
    rw [cuspThreeMatrix_smul, lvlSixAnalyticJ_atkinLehnerThree]
    simp [thirdScale, inverseCuspWidth, one_div]
theorem lvlSixAnalyticJ_cuspRepresentative (i : Fin 4) :
    ∃ w : ℕ, ∃ hw : 0 < w, w ∣ 6 ∧ ∀ z : ℍ,
      lvlSixAnalyticJ (cuspRepresentative i • z) =
        lvlSixAnalyticJ (inverseCuspWidth w hw • z) :=
  ⟨lvlSixCuspWidth i, lvlSixCuspWidth_pos i, lvlSixCuspWidth_dvd i,
    lvlSixAnalyticJ_cuspRepresentative_width i⟩
theorem mdifferentiable_lvlSixAnalyticJ : MDiff lvlSixAnalyticJ := by
  have hU : MDiff lvlSixAnalyticU := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    let U (z : ℂ) := (ModularForm.eta z * ModularForm.eta (2 * z) /
      (ModularForm.eta (3 * z) * ModularForm.eta (6 * z))) ^ (4 : ℕ)
    apply DifferentiableOn.congr (f := U)
    · intro z hz
      have h₁ := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz
      have h₂ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (2 * w)) z := by
        simpa only [ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 2)
      have h₃ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (3 * w)) z := by
        simpa only [ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 3)
      have h₆ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (6 * w)) z := by
        simpa only [ofReal_ofNat] using eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 6)
      let τ : ℍ := ⟨z, hz⟩
      have h₃' : ModularForm.eta (3 * z) ≠ 0 := by
        simpa only [ofReal_ofNat] using eta_pos_scale_ne_zero τ 3 (by norm_num)
      have h₆' : ModularForm.eta (6 * z) ≠ 0 := by
        simpa only [ofReal_ofNat] using eta_pos_scale_ne_zero τ 6 (by norm_num)
      exact ((((h₁.mul h₂).div (h₃.mul h₆) (mul_ne_zero h₃' h₆')).pow 4).differentiableWithinAt)
    · intro z hz
      simp only [Function.comp_apply, lvlSixAnalyticU, ofComplex_apply_of_im_pos hz, U]
  exact (hU.add mdifferentiable_const).add (mdifferentiable_const.div hU lvlSixAnalyticU_ne_zero)
theorem tendsto_qParam_mul_lvlSixAnalyticJ_sub (c : ℂ) :
    Tendsto (fun z : ℍ ↦ Function.Periodic.qParam 1 (z : ℂ) * (lvlSixAnalyticJ z - c))
      atImInfty (𝓝 1) := by
  let q (z : ℍ) := Function.Periodic.qParam 1 (z : ℂ)
  let A (z : ℍ) := lvlSixRegularAnalyticU (q z)
  have hq : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have hA₀ : lvlSixRegularAnalyticU 0 = 1 := by
    simp [lvlSixRegularAnalyticU, etaProductAnalytic]
  have hA : Tendsto A atImInfty (𝓝 1) := by
    simpa only [A, Function.comp_def, hA₀] using
      analyticAt_lvlSixRegularAnalyticU.continuousAt.tendsto.comp hq
  have h := ((hA.add (hq.const_mul (4 : ℂ))).add
      (((hq.pow 2).const_mul (81 : ℂ)).div hA one_ne_zero)).sub (hq.mul_const c)
  have hlim : Tendsto (fun z ↦ A z + 4 * q z + 81 * q z ^ (2 : ℕ) / A z - q z * c)
      atImInfty (𝓝 1) := by simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div,
        add_zero, zero_mul, sub_zero, Pi.div_apply] using h
  apply hlim.congr'
  filter_upwards with z
  rw [mul_sub, qParam_mul_lvlSixAnalyticJ]
theorem qParam_inverseCuspWidth_translate (w : ℕ) (hw : 0 < w) (j : ℤ) (z : ℍ) :
    Function.Periodic.qParam 1 ((inverseCuspWidth w hw • (T ^ j • z) : ℍ) : ℂ) =
      Function.Periodic.qParam w ((z : ℂ) + (j : ℂ)) := by
  simp only [coe_pos_real_smul, inverseCuspWidth, Complex.real_smul, ofReal_inv, ofReal_natCast,
    modular_T_zpow_smul, coe_vadd, ofReal_intCast, Function.Periodic.qParam, ofReal_one, div_one]
  congr 1
  simp only [div_eq_mul_inv]
  ring
theorem lvlSixAnalyticJ_cusp_leading_one (γ : SL(2, ℤ)) :
    ∃ w : ℕ, 0 < w ∧ w ∣ 6 ∧ ∃ j : ℤ, ∀ c : ℂ,
      Tendsto (fun z : ℍ ↦ Function.Periodic.qParam w ((z : ℂ) + (j : ℂ)) *
        (lvlSixAnalyticJ (γ • z) - c)) atImInfty (𝓝 1) := by
  obtain ⟨g, i, j, hg, rfl⟩ := cusp_decomposition γ
  obtain ⟨w, hw, hd, he⟩ := lvlSixAnalyticJ_cuspRepresentative i
  refine ⟨w, hw, hd, j, fun c ↦ ?_⟩
  let R (z : ℍ) := inverseCuspWidth w hw • (T ^ j • z)
  have hR : Tendsto R atImInfty atImInfty :=
    (tendsto_pos_real_smul_atImInfty (inverseCuspWidth w hw)).comp
      (tendsto_T_zpow_atImInfty j)
  have h := (tendsto_qParam_mul_lvlSixAnalyticJ_sub c).comp hR
  apply h.congr'
  filter_upwards with z
  change Function.Periodic.qParam 1 (R z : ℂ) * (lvlSixAnalyticJ (R z) - c) = _
  rw [mul_smul, mul_smul, lvlSixAnalyticJ_smul g hg, he, ← qParam_inverseCuspWidth_translate w hw]
theorem tendsto_norm_lvlSixAnalyticJ_cusp (γ : SL(2, ℤ)) :
    Tendsto (fun z : ℍ ↦ ‖lvlSixAnalyticJ (γ • z)‖) atImInfty atTop := by
  obtain ⟨w, hw, _, j, hγ⟩ := lvlSixAnalyticJ_cusp_leading_one γ
  let q (z : ℍ) := Function.Periodic.qParam w ((z : ℂ) + (j : ℂ))
  have he : q = (fun z : ℍ ↦ Function.Periodic.qParam w ((T ^ j • z : ℍ) : ℂ)) := by
    funext z
    simp only [q, modular_T_zpow_smul, coe_vadd, Complex.ofReal_intCast, add_comm]
  have hq : Tendsto q atImInfty (𝓝 0) := by
    rw [he]
    exact (qParam_tendsto_atImInfty (by exact_mod_cast hw)).comp (tendsto_T_zpow_atImInfty j)
  have hnorm : Tendsto (fun z : ℍ ↦ ‖q z * lvlSixAnalyticJ (γ • z)‖) atImInfty (𝓝 1) := by
    simpa only [q, sub_zero, norm_one] using (hγ 0).norm
  apply tendsto_atTop.2
  intro b
  let M : ℝ := max b 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right b 1)
  have hsmall : ∀ᶠ z : ℍ in atImInfty, ‖q z‖ < 1 / (2 * M) := by
    have hh := hq.norm.eventually_lt tendsto_const_nhds (by
      rw [norm_zero]; positivity : ‖(0 : ℂ)‖ < 1 / (2 * M))
    exact hh
  have hlarge : ∀ᶠ z : ℍ in atImInfty, (1 / 2 : ℝ) < ‖q z * lvlSixAnalyticJ (γ • z)‖ :=
    tendsto_const_nhds.eventually_lt hnorm (by norm_num)
  filter_upwards [hsmall, hlarge] with z hs hl
  apply (le_max_left b 1).trans
  by_contra! hn
  have hp : ‖q z‖ * ‖lvlSixAnalyticJ (γ • z)‖ ≤ 1 / (2 * M) * M :=
    mul_le_mul hs.le hn.le (norm_nonneg _) (by positivity)
  rw [norm_mul] at hl
  have heq : 1 / (2 * M) * M = (1 / 2 : ℝ) := by field_simp [hM.ne']
  exact hl.not_ge (hp.trans_eq heq)
end NewmanParity
end P8

section P9
open UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
structure PositiveCMForm (d : ℕ) where
  a : ℤ
  b : ℤ
  c : ℤ
  a_pos : 0 < a
  disc : b ^ 2 - 4 * a * c = -(d : ℤ)
theorem PositiveCMForm.ext {d : ℕ} {x y : PositiveCMForm d} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp_all
noncomputable def PositiveCMForm.point {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d) : ℍ :=
  ⟨((-(Q.b : ℝ) / (2 * Q.a) : ℝ) : ℂ) +
    ((Real.sqrt d / (2 * Q.a) : ℝ) : ℂ) * Complex.I, by
    have hpos : (0 : ℝ) < Q.a := by exact_mod_cast Q.a_pos
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    exact div_pos (Real.sqrt_pos.mpr hd') (mul_pos zero_lt_two hpos)⟩
theorem PositiveCMForm.point_quadratic {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d) :
    let z : ℂ := Q.point hd
    (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) = 0 := by
  let z : ℂ := Q.point hd
  have hQ : (Q.a : ℂ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
  have hs : ((Real.sqrt d : ℝ) : ℂ) ^ 2 = (d : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d : 0 ≤ (d : ℝ))
  have hx : 2 * (Q.a : ℂ) * z + (Q.b : ℂ) = ((Real.sqrt d : ℝ) : ℂ) * Complex.I := by
    dsimp only [z, point]
    push_cast
    field_simp [hQ]
    ring
  have hsq := congrArg (fun x : ℂ ↦ x ^ (2 : ℕ)) hx
  rw [mul_pow, hs, Complex.I_sq, mul_neg_one] at hsq
  have hdisc : (Q.b : ℂ) ^ 2 - 4 * (Q.a : ℂ) * (Q.c : ℂ) = -(d : ℂ) := by
    exact_mod_cast Q.disc
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hQ)
  linear_combination hsq - hdisc
theorem PositiveCMForm.point_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (PositiveCMForm.point hd) := by
  intro Q R he
  have hQ : (Q.a : ℝ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
  have hR : (R.a : ℝ) ≠ 0 := by exact_mod_cast R.a_pos.ne'
  have hs : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hd)).ne'
  have hi := congrArg (fun z : ℍ ↦ (z : ℂ).im) he
  have hr := congrArg (fun z : ℍ ↦ (z : ℂ).re) he
  simp only [PositiveCMForm.point, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re, zero_add] at hi
  simp only [PositiveCMForm.point, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero] at hr
  have ha : Q.a = R.a := by
    have hi' := (div_eq_div_iff (mul_ne_zero two_ne_zero hQ) (mul_ne_zero two_ne_zero hR)).mp hi
    exact_mod_cast (mul_left_cancel₀ two_ne_zero (mul_left_cancel₀ hs hi')).symm
  have hb : Q.b = R.b := by
    rw [ha] at hr
    have hr' := (div_left_inj' (mul_ne_zero two_ne_zero hR)).mp hr
    exact_mod_cast neg_injective hr'
  have hc : Q.c = R.c := by
    have hdif := Q.disc.trans R.disc.symm
    rw [ha, hb, sub_right_inj, mul_right_inj' (mul_ne_zero (by decide : (4 : ℤ) ≠ 0)
      R.a_pos.ne')] at hdif
    exact hdif
  exact PositiveCMForm.ext ha hb hc
theorem PositiveCMForm.point_re {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d) :
    (Q.point hd).re = -(Q.b : ℝ) / (2 * Q.a) := by
  simp only [point, UpperHalfPlane.re, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero]
theorem PositiveCMForm.point_im {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d) :
    (Q.point hd).im = Real.sqrt d / (2 * Q.a) := by
  simp only [point, UpperHalfPlane.im, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
    Complex.ofReal_re, zero_add]
theorem PositiveCMForm.eq_point_of_quadratic {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d)
    (z : ℍ) (hz : (Q.a : ℂ) * (z : ℂ) ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) = 0) :
    z = Q.point hd := by
  have hQ : (0 : ℝ) < Q.a := by exact_mod_cast Q.a_pos
  have hdisc : (Q.b : ℂ) ^ 2 - 4 * (Q.a : ℂ) * (Q.c : ℂ) = -(d : ℂ) := by
    exact_mod_cast Q.disc
  have hs : (2 * (Q.a : ℂ) * z + Q.b) ^ 2 = -(d : ℂ) := by
    linear_combination 4 * (Q.a : ℂ) * hz + hdisc
  rw [show -(d : ℂ) = (((Real.sqrt d : ℝ) : ℂ) * Complex.I) ^ 2 by
    rw [mul_pow, Complex.I_sq, mul_neg_one]
    congr 1
    exact_mod_cast (Real.sq_sqrt (Nat.cast_nonneg d : 0 ≤ (d : ℝ))).symm,
    sq_eq_sq_iff_eq_or_eq_neg] at hs
  have him (w : ℍ) : (2 * (Q.a : ℂ) * w + Q.b).im = 2 * (Q.a : ℝ) * w.im := by
    simp [Complex.mul_im, add_comm]
  have hpos : 0 < (Real.sqrt (d : ℝ)) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hp : 2 * (Q.a : ℂ) * (Q.point hd : ℂ) + Q.b = ((Real.sqrt d : ℝ) : ℂ) * Complex.I := by
    have ha : (Q.a : ℂ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
    dsimp only [point]
    push_cast
    field_simp [ha]
    ring
  rcases hs with h | h
  · apply UpperHalfPlane.ext
    have ha : (Q.a : ℂ) ≠ 0 := by exact_mod_cast Q.a_pos.ne'
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero ha)
    linear_combination h - hp
  · have hn := congrArg Complex.im h
    rw [him] at hn
    simp only [Complex.neg_im, Complex.mul_I_im, Complex.ofReal_re] at hn
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hQ) z.im_pos]
theorem PositiveCMForm.eval_pos {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d)
    {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < Q.a * x ^ 2 + Q.b * x * y + Q.c * y ^ 2 := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have he : 4 * Q.a * (Q.a * x ^ 2 + Q.b * x * y + Q.c * y ^ 2) =
      (2 * Q.a * x + Q.b * y) ^ 2 + (d : ℤ) * y ^ 2 := by
    linear_combination -y ^ 2 * Q.disc
  by_cases hy : y = 0
  · have hx := hxy.resolve_right (not_not_intro hy)
    simpa [hy] using mul_pos Q.a_pos (sq_pos_of_ne_zero hx)
  · have hp : 0 < 4 * Q.a * (Q.a * x ^ 2 + Q.b * x * y + Q.c * y ^ 2) := by
      rw [he]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd' (sq_pos_of_ne_zero hy))
    exact pos_of_mul_pos_right hp (mul_nonneg (by norm_num) Q.a_pos.le)
theorem det_sl₂ (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property
def PositiveCMForm.slTransform {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d)
    (g : SL(2, ℤ)) : PositiveCMForm d where
  a := Q.a * (g 1 1) ^ 2 + Q.b * (g 1 1) * (-g 1 0) + Q.c * (g 1 0) ^ 2
  b := -(2 * Q.a * (g 1 1) * (g 0 1)) + Q.b * (g 0 0 * g 1 1 + g 0 1 * g 1 0) -
    2 * Q.c * (g 1 0) * (g 0 0)
  c := Q.a * (g 0 1) ^ 2 + Q.b * (-g 0 1) * (g 0 0) + Q.c * (g 0 0) ^ 2
  a_pos := by
    have hn : g 1 1 ≠ 0 ∨ (-g 1 0 : ℤ) ≠ 0 := by
      by_contra! hn
      exact (zero_ne_one : (0 : ℤ) ≠ 1) (by simpa [hn.1, neg_eq_zero.mp hn.2] using det_sl₂ g)
    simpa only [neg_sq] using Q.eval_pos hd hn
  disc := by
    calc
      _ = (Q.b ^ 2 - 4 * Q.a * Q.c) * (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 := by ring
      _ = _ := by rw [det_sl₂, one_pow, mul_one, Q.disc]
theorem PositiveCMForm.slTransform_a {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d)
    (g : SL(2, ℤ)) : (Q.slTransform hd g).a =
      Q.a * (g 1 1) ^ 2 + Q.b * (g 1 1) * (-g 1 0) + Q.c * (g 1 0) ^ 2 := by
  unfold slTransform
  rfl
theorem PositiveCMForm.slTransform_b {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d)
    (g : SL(2, ℤ)) : (Q.slTransform hd g).b =
      -(2 * Q.a * (g 1 1) * (g 0 1)) + Q.b * (g 0 0 * g 1 1 + g 0 1 * g 1 0) -
        2 * Q.c * (g 1 0) * (g 0 0) := by
  unfold slTransform
  rfl
theorem PositiveCMForm.point_slTransform {d : ℕ} (hd : 0 < d) (Q : PositiveCMForm d)
    (g : SL(2, ℤ)) : (Q.slTransform hd g).point hd = g • Q.point hd := by
  symm
  apply (Q.slTransform hd g).eq_point_of_quadratic hd
  let z : ℂ := Q.point hd
  let x : ℂ := (g 0 0 : ℤ)
  let y : ℂ := (g 0 1 : ℤ)
  let u : ℂ := (g 1 0 : ℤ)
  let v : ℂ := (g 1 1 : ℤ)
  have he : (↑(g • Q.point hd) : ℂ) = (x * z + y) / (u * z + v) := by
    simpa [x, y, u, v, z] using coe_specialLinearGroup_apply g (Q.point hd)
  have hv : u * z + v ≠ 0 := denom_ne_zero (g : GL (Fin 2) ℝ) (Q.point hd)
  have hq : (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + Q.c = 0 := Q.point_quadratic hd
  rw [he]
  simp only [slTransform, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat]
  change ((Q.a : ℂ) * v ^ 2 + Q.b * v * -u + Q.c * u ^ 2) * ((x * z + y) / (u * z + v)) ^ 2 +
    (-(2 * (Q.a : ℂ) * v * y) + Q.b * (x * v + y * u) - 2 * Q.c * u * x) *
      ((x * z + y) / (u * z + v)) + ((Q.a : ℂ) * y ^ 2 + Q.b * -y * x + Q.c * x ^ 2) = 0
  field_simp [hv]
  linear_combination (x * v - y * u) ^ 2 * hq
theorem finite_reducedPositiveCMForms {d : ℕ} (hd : 0 < d) :
    Finite { Q : PositiveCMForm d // Q.point hd ∈ ModularGroup.fd } := by
  let M : ℤ := (d : ℤ) ^ 2 + d
  let S := Set.Icc (-M) M
  have : Finite S := (Set.finite_Icc _ _).to_subtype
  have bounds (Q : { Q : PositiveCMForm d // Q.point hd ∈ ModularGroup.fd }) :
      Q.val.a ∈ S ∧ Q.val.b ∈ S ∧ Q.val.c ∈ S := by
    obtain ⟨Q, hQ⟩ := Q
    dsimp only
    have ha : (0 : ℝ) < Q.a := by exact_mod_cast Q.a_pos
    have ha1' : 1 ≤ Q.a := by have := Q.a_pos; omega
    have ha1 : (1 : ℝ) ≤ Q.a := by exact_mod_cast ha1'
    have hD := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hQ
    rw [Q.point_im, div_pow, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_ne_zero (by positivity)),
      Real.sq_sqrt (Nat.cast_nonneg _)] at hD
    have haD : Q.a ≤ (d : ℤ) := by
      exact_mod_cast (show (Q.a : ℝ) ≤ d by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha1)])
    have hb : |Q.b| ≤ Q.a := by
      have hr : |(Q.point hd).re| ≤ (1 : ℝ) / 2 := hQ.2
      rw [Q.point_re, abs_div, abs_neg, abs_of_pos (mul_pos zero_lt_two ha),
        div_le_iff₀ (mul_pos zero_lt_two ha)] at hr
      exact_mod_cast (show |(Q.b : ℝ)| ≤ Q.a by linarith)
    have hc : 0 < Q.c := by simpa using Q.eval_pos hd (x := 0) (y := 1) (Or.inr one_ne_zero)
    have hbD := hb.trans haD
    have hMd : (d : ℤ) ≤ M := by dsimp [M]; nlinarith
    have hcM : Q.c ≤ M := by
      have hbsq : Q.b ^ 2 ≤ (d : ℤ) ^ 2 := by
        apply sq_le_sq.mpr
        simpa only [abs_of_nonneg (Nat.cast_nonneg d : (0 : ℤ) ≤ d)] using hbD
      have hacc : Q.c ≤ Q.a * Q.c := le_mul_of_one_le_left hc.le ha1'
      dsimp [M]
      linarith [Q.disc]
    have ha0 := Q.a_pos
    have hM : 0 ≤ M := (Nat.cast_nonneg d).trans hMd
    exact ⟨⟨by omega, haD.trans hMd⟩, ⟨by have := neg_abs_le Q.b; omega,
      (le_abs_self _).trans (hbD.trans hMd)⟩, ⟨by omega, hcM⟩⟩
  let f (Q : { Q : PositiveCMForm d // Q.point hd ∈ ModularGroup.fd }) : S × S × S :=
    (⟨Q.val.a, (bounds Q).1⟩, ⟨Q.val.b, (bounds Q).2.1⟩, ⟨Q.val.c, (bounds Q).2.2⟩)
  apply Finite.of_injective f
  intro Q R h
  apply Subtype.ext
  exact PositiveCMForm.ext (congrArg (fun x : S × S × S ↦ x.1.val) h)
    (congrArg (fun x : S × S × S ↦ x.2.1.val) h)
    (congrArg (fun x : S × S × S ↦ x.2.2.val) h)
end NewmanParity
end P9

section P10
open UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
structure LvlSixCMForm (d : ℕ) extends PositiveCMForm d where
  level : (6 : ℤ) ∣ a
theorem LvlSixCMForm.ext {d : ℕ} {x y : LvlSixCMForm d} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  rcases x with ⟨⟨_, _, _, _, _⟩, _⟩; rcases y with ⟨⟨_, _, _, _, _⟩, _⟩; simp_all
noncomputable def LvlSixCMForm.point {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d) : ℍ :=
  Q.toPositiveCMForm.point hd
theorem LvlSixCMForm.point_toPositiveCMForm {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d) :
    Q.point hd = Q.toPositiveCMForm.point hd := by
  unfold point
  rfl
theorem LvlSixCMForm.point_quadratic {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d) :
    let z : ℂ := Q.point hd
    (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) = 0 :=
  Q.toPositiveCMForm.point_quadratic hd
theorem LvlSixCMForm.point_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (LvlSixCMForm.point hd) := by
  intro Q R h
  have he : Q.toPositiveCMForm = R.toPositiveCMForm := PositiveCMForm.point_injective hd h
  cases Q
  cases R
  cases he
  rfl
noncomputable def lvlSixW₂Matrix : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, -1; 6, -2] (by
    norm_num [Matrix.det_fin_two_of])
noncomputable def lvlSixW₃Matrix : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![3, -2; 6, -3] (by
    norm_num [Matrix.det_fin_two_of])
theorem lvlSixW₂Matrix_smul (z : ℍ) :
    lvlSixW₂Matrix • z = lvlSixAtkinLehnerTwo z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos, coe_lvlSixAtkinLehnerTwo]
  · simp [UpperHalfPlane.num, UpperHalfPlane.denom, lvlSixW₂Matrix, sub_eq_add_neg]
  · change 0 < Matrix.det (!![2, -1; 6, -2] : Matrix (Fin 2) (Fin 2) ℝ)
    norm_num [Matrix.det_fin_two_of]
theorem lvlSixW₃Matrix_smul (z : ℍ) :
    lvlSixW₃Matrix • z = lvlSixAtkinLehnerThree z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos, coe_lvlSixAtkinLehnerThree]
  · simp [UpperHalfPlane.num, UpperHalfPlane.denom, lvlSixW₃Matrix, sub_eq_add_neg]
  · change 0 < Matrix.det (!![3, -2; 6, -3] : Matrix (Fin 2) (Fin 2) ℝ)
    norm_num [Matrix.det_fin_two_of]
noncomputable def lvlSixProjectiveGroup : Subgroup (Equiv.Perm ℍ) :=
  Subgroup.closure
    (Set.range (fun γ : CongruenceSubgroup.Gamma0 6 ↦ MulAction.toPerm (γ : SL(2, ℤ))) ∪
      {MulAction.toPerm lvlSixW₂Matrix, MulAction.toPerm lvlSixW₃Matrix})
theorem lvlSixAnalyticJ_invariant {g : Equiv.Perm ℍ} (hg : g ∈ lvlSixProjectiveGroup)
    (z : ℍ) : lvlSixAnalyticJ (g z) = lvlSixAnalyticJ z := by
  let K : Subgroup (Equiv.Perm ℍ) :=
    { carrier := {f | ∀ w : ℍ, lvlSixAnalyticJ (f w) = lvlSixAnalyticJ w}
      one_mem' := fun _ ↦ rfl
      mul_mem' := by intro f h hf hh w; exact (hf (h w)).trans (hh w)
      inv_mem' := by intro f hf w; simpa using (hf (f⁻¹ w)).symm }
  have h : lvlSixProjectiveGroup ≤ K := by
    refine (Subgroup.closure_le K).mpr ?_
    rintro f (hf | hf)
    · obtain ⟨γ, rfl⟩ := hf
      intro w
      exact lvlSixAnalyticJ_smul γ
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property)) w
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · intro w
        exact (congrArg lvlSixAnalyticJ (lvlSixW₂Matrix_smul w)).trans
          (lvlSixAnalyticJ_atkinLehnerTwo w)
      · intro w
        exact (congrArg lvlSixAnalyticJ (lvlSixW₃Matrix_smul w)).trans
          (lvlSixAnalyticJ_atkinLehnerThree w)
  exact h hg z
noncomputable def lvlSixCMOrbitRel {d : ℕ} (hd : 0 < d) : Setoid (LvlSixCMForm d) :=
  Setoid.comap (LvlSixCMForm.point hd) (MulAction.orbitRel lvlSixProjectiveGroup ℍ)
def LvlSixCMOrbit {d : ℕ} (hd : 0 < d) := Quotient (lvlSixCMOrbitRel hd)
theorem lvlSixCMOrbitRel_iff {d : ℕ} (hd : 0 < d) (Q R : LvlSixCMForm d) :
    lvlSixCMOrbitRel hd Q R ↔
      ∃ g : lvlSixProjectiveGroup, g.val (R.point hd) = Q.point hd := by
  constructor <;> intro h <;> exact h
noncomputable def lvlSixCMOrbitJ {d : ℕ} (hd : 0 < d) : LvlSixCMOrbit hd → ℂ :=
  Quotient.lift (fun Q ↦ lvlSixAnalyticJ (Q.point hd)) (by
    intro Q R h
    obtain ⟨g, hg⟩ := h
    exact (congrArg lvlSixAnalyticJ hg).symm.trans
      (lvlSixAnalyticJ_invariant g.property (R.point hd)))
theorem lvlSixCMOrbitJ_mk {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d) :
    lvlSixCMOrbitJ hd (Quotient.mk (lvlSixCMOrbitRel hd) Q) =
      lvlSixAnalyticJ (Q.point hd) := by
  unfold lvlSixCMOrbitJ
  rfl
noncomputable def lvlSixCMStabilizer {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d) :
    Subgroup lvlSixProjectiveGroup := MulAction.stabilizer lvlSixProjectiveGroup (Q.point hd)
theorem mem_lvlSixCMStabilizer_iff {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d)
    (g : lvlSixProjectiveGroup) : g ∈ lvlSixCMStabilizer hd Q ↔
      g.val (Q.point hd) = Q.point hd := by
  rw [lvlSixCMStabilizer, MulAction.mem_stabilizer_iff]
  rfl
theorem card_lvlSixCMStabilizer_eq {d : ℕ} (hd : 0 < d) {Q R : LvlSixCMForm d}
    (h : (lvlSixCMOrbitRel hd) Q R) :
    Nat.card (lvlSixCMStabilizer hd Q) = Nat.card (lvlSixCMStabilizer hd R) := by
  obtain ⟨g, hg⟩ := h
  unfold lvlSixCMStabilizer
  rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  let H := MulAction.stabilizer lvlSixProjectiveGroup (R.point hd)
  let e := H.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  exact (Nat.card_congr e.toEquiv).symm
theorem gamma0_toPerm_mem (g : CongruenceSubgroup.Gamma0 6) :
    MulAction.toPerm (g : SL(2, ℤ)) ∈ lvlSixProjectiveGroup :=
  Subgroup.subset_closure (Or.inl ⟨g, rfl⟩)
theorem finite_cmPointOrbits_of_contains {d : ℕ} {α : Type*} (hd : 0 < d)
    (q : α → PositiveCMForm d) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (G : Subgroup (Equiv.Perm ℍ)) (hΓ : ∀ g : Γ, MulAction.toPerm (g : SL(2, ℤ)) ∈ G) :
    Finite (Quotient (Setoid.comap (fun a ↦ (q a).point hd) (MulAction.orbitRel G ℍ))) := by
  classical
  let S := Setoid.comap (fun a ↦ (q a).point hd) (MulAction.orbitRel G ℍ)
  have := finite_reducedPositiveCMForms hd
  let rep (r : Quotient S) := q (Quotient.out r)
  let g (r : Quotient S) : SL(2, ℤ) :=
    (ModularGroup.exists_smul_mem_fd ((rep r).point hd)).choose
  let f (r : Quotient S) : (SL(2, ℤ) ⧸ Γ) ×
      {Q : PositiveCMForm d // Q.point hd ∈ ModularGroup.fd} :=
    (QuotientGroup.mk (g r), ⟨(rep r).slTransform hd (g r), by
      rw [PositiveCMForm.point_slTransform]
      exact (ModularGroup.exists_smul_mem_fd ((rep r).point hd)).choose_spec⟩)
  apply Finite.of_injective f
  intro r s he
  have hg : (g r)⁻¹ * g s ∈ Γ := QuotientGroup.eq.mp (congrArg Prod.fst he)
  have hout : g r • (rep r).point hd = g s • (rep s).point hd := by
    have h := congrArg (fun z ↦ (z.2.val : PositiveCMForm d).point hd) he
    simpa only [f, PositiveCMForm.point_slTransform] using h
  have hr : S (Quotient.out r) (Quotient.out s) := by
    let A : Γ := ⟨(g r)⁻¹ * g s, hg⟩
    refine ⟨⟨MulAction.toPerm (A : SL(2, ℤ)), hΓ A⟩, ?_⟩
    change ((g r)⁻¹ * g s) • (rep s).point hd = (rep r).point hd
    rw [mul_smul, ← hout, inv_smul_smul]
  exact (Quotient.out_eq r).symm.trans ((Quotient.sound hr).trans (Quotient.out_eq s))
theorem finite_lvlSixCMOrbit {d : ℕ} (hd : 0 < d) : Finite (LvlSixCMOrbit hd) := by
  have := CongruenceSubgroup.instFiniteIndexGamma0 6
  exact finite_cmPointOrbits_of_contains hd LvlSixCMForm.toPositiveCMForm
    (CongruenceSubgroup.Gamma0 6) lvlSixProjectiveGroup gamma0_toPerm_mem
noncomputable def atkinLehnerMatrix (atThree : Bool) : GL (Fin 2) ℝ :=
  if atThree then lvlSixW₃Matrix else lvlSixW₂Matrix
noncomputable def lvlSixAtkinPerm (atThree : Bool) : Equiv.Perm ℍ :=
  MulAction.toPerm (atkinLehnerMatrix atThree)
noncomputable def lvlSixGammaPerm : CongruenceSubgroup.Gamma0 6 →* Equiv.Perm ℍ :=
  (MulAction.toPermHom SL(2, ℤ) ℍ).comp (CongruenceSubgroup.Gamma0 6).subtype
theorem lvlSixAtkinPerm_sq (p : Bool) : lvlSixAtkinPerm p * lvlSixAtkinPerm p = 1 := by
  apply Equiv.ext
  intro z
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, lvlSixAtkinPerm,
    MulAction.toPerm_apply, ← mul_smul]
  have hW (p : Bool) : 0 < (atkinLehnerMatrix p).det.val := by
    cases p <;> change 0 < Matrix.det (_ : Matrix (Fin 2) (Fin 2) ℝ) <;>
      norm_num [atkinLehnerMatrix, lvlSixW₂Matrix, lvlSixW₃Matrix, Matrix.det_fin_two_of]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simpa using mul_pos (hW p) (hW p))]
  cases p <;>
    norm_num [UpperHalfPlane.num, UpperHalfPlane.denom, atkinLehnerMatrix, lvlSixW₂Matrix,
      lvlSixW₃Matrix, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
theorem lvlSixAtkinPerm_inv (p : Bool) : (lvlSixAtkinPerm p)⁻¹ = lvlSixAtkinPerm p :=
  inv_eq_of_mul_eq_one_right (lvlSixAtkinPerm_sq p)
theorem lvlSixAtkinPerm_mul_gamma0 (p : Bool) (g : CongruenceSubgroup.Gamma0 6) :
    ∃ h : CongruenceSubgroup.Gamma0 6,
      lvlSixAtkinPerm p * lvlSixGammaPerm g = lvlSixGammaPerm h * lvlSixAtkinPerm p := by
  let A : SL(2, ℤ) := g.val
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)
  change A 1 0 = 6 * k at hk
  let a := A 0 0
  let b := A 0 1
  let d := A 1 1
  have he := A.property
  rw [Matrix.det_fin_two, hk] at he
  change a * d - b * (6 * k) = 1 at he
  let t := if p then -a - 2 * b + d + 3 * k else -a - 3 * b + d + 2 * k
  let B : Matrix (Fin 2) (Fin 2) ℤ :=
    if p then !![-3*a - 6*b + 4*d + 12*k, 2*a + 3*b - 2*d - 8*k;
      6*t, 4*a + 6*b - 3*d - 12*k]
    else !![-2*a - 6*b + 3*d + 6*k, a + 2*b - d - 3*k;
      6*t, 3*a + 6*b - 2*d - 6*k]
  have hdet : B.det = 1 := by
    cases p <;> simp only [B, t, Bool.false_eq_true, ↓reduceIte, Matrix.det_fin_two_of] <;>
      linear_combination he
  let h : CongruenceSubgroup.Gamma0 6 := ⟨⟨B, hdet⟩, CongruenceSubgroup.Gamma0_mem.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨t, by cases p <;> rfl⟩)⟩
  refine ⟨h, ?_⟩
  have hh : atkinLehnerMatrix p * (A : GL (Fin 2) ℝ) =
      ((h : SL(2, ℤ)) : GL (Fin 2) ℝ) * atkinLehnerMatrix p := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have hA (i j : Fin 2) : ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
        (A i j : ℝ) := rfl
    have hB (i j : Fin 2) :
        (((h : SL(2, ℤ)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = (B i j : ℝ) := rfl
    simp only [hA, hB]
    cases p <;> fin_cases i <;> fin_cases j <;>
      simp [atkinLehnerMatrix, lvlSixW₂Matrix, lvlSixW₃Matrix, B, t, hk, a, b, d] <;> ring
  apply Equiv.ext
  intro z
  simp only [Equiv.Perm.mul_apply, lvlSixAtkinPerm, lvlSixGammaPerm, MonoidHom.comp_apply,
    Subgroup.subtype_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply,
    ModularGroup.sl_moeb, ← mul_smul]
  exact congrArg (fun M : GL (Fin 2) ℝ ↦ M • z) hh
theorem lvlSixAtkinPerm_false_apply (z : ℍ) :
    lvlSixAtkinPerm false z = lvlSixAtkinLehnerTwo z := by
  exact lvlSixW₂Matrix_smul z
theorem lvlSixAtkinPerm_true_apply (z : ℍ) :
    lvlSixAtkinPerm true z = lvlSixAtkinLehnerThree z := by
  exact lvlSixW₃Matrix_smul z
theorem lvlSixGammaPerm_apply (g : CongruenceSubgroup.Gamma0 6) (z : ℍ) :
    lvlSixGammaPerm g z = (g : SL(2, ℤ)) • z := by
  rfl
theorem lvlSixGammaPerm_eq_toPerm (g : CongruenceSubgroup.Gamma0 6) :
    lvlSixGammaPerm g = MulAction.toPerm (g : SL(2, ℤ)) := by
  unfold lvlSixGammaPerm
  rfl
theorem lvlSixGammaPerm_mem (g : CongruenceSubgroup.Gamma0 6) :
    lvlSixGammaPerm g ∈ lvlSixProjectiveGroup := by
  exact gamma0_toPerm_mem g
theorem lvlSixAtkinPerm_mem (p : Bool) : lvlSixAtkinPerm p ∈ lvlSixProjectiveGroup := by
  apply Subgroup.subset_closure
  right
  cases p <;> simp [lvlSixAtkinPerm, atkinLehnerMatrix]
theorem lvlSixProjectiveGroup_le_iff (K : Subgroup (Equiv.Perm ℍ)) :
    lvlSixProjectiveGroup ≤ K ↔ (∀ g, lvlSixGammaPerm g ∈ K) ∧
      (∀ p, lvlSixAtkinPerm p ∈ K) := by
  constructor
  · intro h
    exact ⟨fun g ↦ h (lvlSixGammaPerm_mem g), fun p ↦ h (lvlSixAtkinPerm_mem p)⟩
  · rintro ⟨hg, hw⟩
    apply (Subgroup.closure_le K).mpr
    rintro f (⟨g, rfl⟩ | hf)
    · exact hg g
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · exact hw false
      · exact hw true
theorem lvlSixAtkinPerm_comm_mod_gamma0 :
    ∃ g : CongruenceSubgroup.Gamma0 6,
      lvlSixAtkinPerm true * lvlSixAtkinPerm false =
        lvlSixGammaPerm g * (lvlSixAtkinPerm false * lvlSixAtkinPerm true) := by
  let A : SL(2, ℤ) := NewmanParity.newSL !![5, -1; 6, -1] (by decide)
  let g : CongruenceSubgroup.Gamma0 6 := ⟨A, CongruenceSubgroup.Gamma0_mem.mpr (by decide)⟩
  refine ⟨g, ?_⟩
  have hg : lvlSixW₃Matrix * lvlSixW₂Matrix =
      (A : GL (Fin 2) ℝ) * (lvlSixW₂Matrix * lvlSixW₃Matrix) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        lvlSixW₂Matrix, lvlSixW₃Matrix, A]
  apply Equiv.ext
  intro z
  simp only [Equiv.Perm.mul_apply, lvlSixAtkinPerm, lvlSixGammaPerm, MonoidHom.comp_apply,
    Subgroup.subtype_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply,
    ModularGroup.sl_moeb]
  simpa only [atkinLehnerMatrix, ↓reduceIte, Bool.false_eq_true, mul_smul] using
    congrArg (fun M : GL (Fin 2) ℝ ↦ M • z) hg
end NewmanParity
end P10

section P11
open Complex Filter ModularGroup UpperHalfPlane
open scoped MatrixGroups Modular Manifold Topology
namespace NewmanParity
def cuspTranslate (p : Fin 4 × Fin 6) : SL(2, ℤ) :=
  cuspRepresentative p.1 * T ^ (p.2.val : ℤ)
def gammaSixOfDvd (g : SL(2, ℤ)) (hg : (6 : ℤ) ∣ g 1 0) :
    CongruenceSubgroup.Gamma0 6 :=
  ⟨g, CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg)⟩
theorem cusp_decomposition_finite (g : SL(2, ℤ)) :
    ∃ (p : Fin 4 × Fin 6) (γ : CongruenceSubgroup.Gamma0 6),
      g = (γ : SL(2, ℤ)) * cuspTranslate p := by
  obtain ⟨i, j, h⟩ := cuspResidues (g 1 0) (g 1 1)
  let δ := cuspTranslate (i, j)
  have hγ : (6 : ℤ) ∣ (g * δ⁻¹) 1 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    dsimp only [δ, cuspTranslate]
    rw [mul_inv_cusp_translate_apply₁₀, cuspRepresentative_apply₁₀,
      cuspRepresentative_apply₁₁]
    push_cast
    exact h
  refine ⟨(i, j), gammaSixOfDvd (g * δ⁻¹) hγ, ?_⟩
  change g = (g * δ⁻¹) * δ
  simp [mul_assoc]
noncomputable def gammaSixProjective (γ : CongruenceSubgroup.Gamma0 6) :
    lvlSixProjectiveGroup := ⟨lvlSixGammaPerm γ, lvlSixGammaPerm_mem γ⟩
noncomputable def lvlSixAtkinProjective (b : Bool) : lvlSixProjectiveGroup :=
  ⟨lvlSixAtkinPerm b, lvlSixAtkinPerm_mem b⟩
theorem inverse_smul_cuspTranslate (z : ℍ) :
    ∃ (τ : ℍ) (p : Fin 4 × Fin 6) (g : lvlSixProjectiveGroup),
      τ ∈ 𝒟 ∧ z = g.val (cuspTranslate p • τ) := by
  obtain ⟨h, hτ⟩ := exists_smul_mem_fd z
  obtain ⟨p, γ, hγ⟩ := cusp_decomposition_finite h⁻¹
  refine ⟨h • z, p, gammaSixProjective γ, hτ, ?_⟩
  change z = lvlSixGammaPerm γ (cuspTranslate p • (h • z))
  rw [lvlSixGammaPerm_apply, ← mul_smul, ← hγ, inv_smul_smul]
noncomputable def lvlSixTruncatedReps (H : (Fin 4 × Fin 6) → ℝ) : Set ℍ :=
  ⋃ p, (fun τ : ℍ ↦ cuspTranslate p • τ) '' truncatedFundamentalDomain (H p)
theorem isCompact_lvlSixTruncatedReps (H : (Fin 4 × Fin 6) → ℝ) :
    IsCompact (lvlSixTruncatedReps H) := by
  apply isCompact_iUnion
  intro p
  apply (isCompact_truncatedFundamentalDomain (H p)).image
  change Continuous (fun τ : ℍ ↦ (cuspTranslate p : SL(2, ℝ)) • τ)
  exact continuous_const_smul _
theorem exists_isCompact_lvlSix_representatives_of_norm_le (R : ℝ) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ‖lvlSixAnalyticJ z‖ ≤ R →
      ∃ g : lvlSixProjectiveGroup, g.val z ∈ K := by
  classical
  have h (p : Fin 4 × Fin 6) : ∃ H : ℝ, ∀ τ : ℍ, H ≤ τ.im →
      R < ‖lvlSixAnalyticJ (cuspTranslate p • τ)‖ := by
    have ht : ∀ᶠ τ : ℍ in atImInfty, R + 1 ≤ ‖lvlSixAnalyticJ (cuspTranslate p • τ)‖ :=
      tendsto_atTop.mp (tendsto_norm_lvlSixAnalyticJ_cusp (cuspTranslate p)) (R + 1)
    rw [atImInfty, eventually_comap, eventually_atTop] at ht
    obtain ⟨H, hH⟩ := ht
    exact ⟨H, fun τ hτ ↦ (by linarith : R < R + 1).trans_le (hH τ.im hτ τ rfl)⟩
  choose H hH using h
  refine ⟨lvlSixTruncatedReps H, isCompact_lvlSixTruncatedReps H, fun z hz ↦ ?_⟩
  obtain ⟨τ, p, g, hτ, hzg⟩ := inverse_smul_cuspTranslate z
  refine ⟨g⁻¹, ?_⟩
  have he : (g⁻¹).val z = cuspTranslate p • τ := by
    rw [hzg]
    exact g.val.symm_apply_apply _
  have hbound : τ.im ≤ H p := by
    by_contra! hlarge
    rw [hzg, lvlSixAnalyticJ_invariant g.property] at hz
    exact (hH p τ hlarge.le).not_ge hz
  rw [he]
  exact Set.mem_iUnion.mpr ⟨p, τ, ⟨hτ, hbound⟩, rfl⟩
theorem cuspRepresentative_extended (i : Fin 4) :
    ∃ (w : ℕ) (hw : 0 < w) (g : lvlSixProjectiveGroup), w ≤ 6 ∧ ∀ τ : ℍ,
      cuspRepresentative i • τ = g.val (inverseCuspWidth w hw • τ) := by
  fin_cases i
  · refine ⟨1, by decide, 1, by decide, fun τ ↦ ?_⟩
    change (1 : SL(2, ℤ)) • τ = inverseCuspWidth 1 (by decide) • τ
    apply UpperHalfPlane.ext
    simp [coe_pos_real_smul, inverseCuspWidth]
  · let t := gammaSixProjective (gammaSixOfDvd T (by simp))
    refine ⟨6, by decide, lvlSixAtkinProjective false * lvlSixAtkinProjective true * t,
      by decide, fun τ ↦ ?_⟩
    change S • τ = (lvlSixAtkinPerm false * lvlSixAtkinPerm true * t.val)
      (inverseCuspWidth 6 (by decide) • τ)
    simp only [Equiv.Perm.mul_apply, t, gammaSixProjective, lvlSixGammaPerm_apply,
      gammaSixOfDvd, lvlSixAtkinPerm_false_apply, lvlSixAtkinPerm_true_apply]
    rw [← lvlSixFricke_eq_atkinLehner_comp, cuspS_smul]
    simp [inverseCuspWidth, sixthScale, one_div]
  · refine ⟨2, by decide, lvlSixAtkinProjective false, by decide, fun τ ↦ ?_⟩
    change cuspTwoMatrix • τ = lvlSixAtkinPerm false (inverseCuspWidth 2 (by decide) • τ)
    rw [lvlSixAtkinPerm_false_apply, cuspTwoMatrix_smul]
    simp [inverseCuspWidth, halfScale, one_div]
  · refine ⟨3, by decide, lvlSixAtkinProjective true, by decide, fun τ ↦ ?_⟩
    change cuspThreeMatrix • τ = lvlSixAtkinPerm true (inverseCuspWidth 3 (by decide) • τ)
    rw [lvlSixAtkinPerm_true_apply, cuspThreeMatrix_smul]
    simp [inverseCuspWidth, thirdScale, one_div]
theorem exists_lvlSix_representative_high_of_norm_gt (Y : ℝ) :
    ∃ R : ℝ, ∀ z : ℍ, R < ‖lvlSixAnalyticJ z‖ →
      ∃ g : lvlSixProjectiveGroup, Y < (g.val z).im := by
  let H := fun _ : Fin 4 × Fin 6 ↦ 6 * max Y 0
  obtain ⟨R, hR⟩ := (isCompact_lvlSixTruncatedReps H).exists_bound_of_continuousOn
    mdifferentiable_lvlSixAnalyticJ.continuous.continuousOn
  refine ⟨R, fun z hz ↦ ?_⟩
  obtain ⟨τ, p, g, hτ, hzg⟩ := inverse_smul_cuspTranslate z
  have him : H p < τ.im := by
    by_contra! hsmall
    have hm : cuspTranslate p • τ ∈ lvlSixTruncatedReps H :=
      Set.mem_iUnion.mpr ⟨p, τ, ⟨hτ, hsmall⟩, rfl⟩
    rw [hzg, lvlSixAnalyticJ_invariant g.property] at hz
    exact hz.not_ge (hR _ hm)
  obtain ⟨w, hw, k, hw₆, hk⟩ := cuspRepresentative_extended p.1
  let x := T ^ (p.2.val : ℤ) • τ
  have he : z = (g * k).val (inverseCuspWidth w hw • x) := by
    rw [hzg]
    change g.val (cuspTranslate p • τ) = g.val (k.val (inverseCuspWidth w hw • x))
    rw [cuspTranslate, mul_smul, hk]
  refine ⟨(g * k)⁻¹, ?_⟩
  have hz' : ((g * k)⁻¹).val z = inverseCuspWidth w hw • x := by
    rw [he]
    exact (g * k).val.symm_apply_apply _
  rw [hz', pos_real_im]
  change Y < (w : ℝ)⁻¹ * x.im
  rw [inv_mul_eq_div, lt_div_iff₀ (by exact_mod_cast hw)]
  unfold x
  rw [im_T_zpow_smul]
  have hw₆' : (w : ℝ) ≤ 6 := by exact_mod_cast hw₆
  have hY : Y * (w : ℝ) ≤ H p := by
    change Y * (w : ℝ) ≤ 6 * max Y 0
    rw [mul_comm (6 : ℝ)]
    exact mul_le_mul (le_max_left _ _) hw₆' (by positivity) (le_max_right _ _)
  exact hY.trans_lt him
end NewmanParity
end P11

section P12
open Matrix ModularGroup
open scoped MatrixGroups
namespace NewmanParity
abbrev LvlSixCuspIndex := {p : Fin 4 × Fin 6 // p.2.val < lvlSixCuspWidth p.1}
def LvlSixCuspIndex.width (p : LvlSixCuspIndex) : ℕ := lvlSixCuspWidth p.val.1
def LvlSixCuspIndex.matrix (p : LvlSixCuspIndex) : SL(2, ℤ) := cuspTranslate p.val
theorem cuspTranslate_apply₁₀ (p : Fin 4 × Fin 6) :
    cuspTranslate p 1 0 = cuspBottomLeft p.1 := by
  simp only [cuspTranslate, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
    Matrix.mul_apply, Fin.sum_univ_two, cuspRepresentative_apply₁₀]
  simp
theorem cuspTranslate_apply₁₁ (p : Fin 4 × Fin 6) :
    cuspTranslate p 1 1 = cuspBottomRight p.1 + cuspBottomLeft p.1 * p.2.val := by
  simp only [cuspTranslate, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow,
    Matrix.mul_apply, Fin.sum_univ_two, cuspRepresentative_apply₁₀, cuspRepresentative_apply₁₁]
  simp [add_comm]
theorem cuspResidues_of_width : ∀ c d : ZMod 6, ∃ (i : Fin 4) (j : Fin 6),
    j.val < lvlSixCuspWidth i ∧
      c * ((cuspBottomRight i : ZMod 6) + (cuspBottomLeft i : ZMod 6) * j.val) -
      d * (cuspBottomLeft i : ZMod 6) = 0 := by decide
theorem cuspResidues_width_injective : ∀ (i k : Fin 4) (j l : Fin 6),
    j.val < lvlSixCuspWidth i → l.val < lvlSixCuspWidth k →
    (cuspBottomLeft i : ZMod 6) *
        ((cuspBottomRight k : ZMod 6) + (cuspBottomLeft k : ZMod 6) * l.val) -
      ((cuspBottomRight i : ZMod 6) + (cuspBottomLeft i : ZMod 6) * j.val) *
        (cuspBottomLeft k : ZMod 6) = 0 → i = k ∧ j = l := by decide
theorem exists_LvlSixCuspIndex (g : SL(2, ℤ)) :
    ∃ (p : LvlSixCuspIndex) (γ : CongruenceSubgroup.Gamma0 6),
      g = (γ : SL(2, ℤ)) * p.matrix := by
  obtain ⟨i, j, hwidth, hcross⟩ := cuspResidues_of_width (g 1 0) (g 1 1)
  let p : LvlSixCuspIndex := ⟨(i, j), hwidth⟩
  let γ := g * p.matrix⁻¹
  have hγ : (6 : ℤ) ∣ γ 1 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 6).mp
    dsimp only [γ, p, LvlSixCuspIndex.matrix, cuspTranslate]
    rw [mul_inv_cusp_translate_apply₁₀, cuspRepresentative_apply₁₀,
      cuspRepresentative_apply₁₁]
    push_cast
    exact hcross
  refine ⟨p, gammaSixOfDvd γ hγ, ?_⟩
  change g = (g * p.matrix⁻¹) * p.matrix
  simp [mul_assoc]
theorem LvlSixCuspIndex.eq_of_mul_inv_mem (p q : LvlSixCuspIndex)
    (h : (6 : ℤ) ∣ (p.matrix * q.matrix⁻¹) 1 0) : p = q := by
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mpr h
  change ((p.matrix * (cuspRepresentative q.val.1 * T ^ (q.val.2.val : ℤ))⁻¹) 1 0 :
      ZMod 6) = 0 at he
  rw [mul_inv_cusp_translate_apply₁₀, cuspRepresentative_apply₁₀,
    cuspRepresentative_apply₁₁] at he
  have hm₀ : p.matrix 1 0 = cuspBottomLeft p.val.1 := cuspTranslate_apply₁₀ p.val
  have hm₁ : p.matrix 1 1 = cuspBottomRight p.val.1 + cuspBottomLeft p.val.1 * p.val.2.val :=
    cuspTranslate_apply₁₁ p.val
  rw [hm₀, hm₁] at he
  push_cast at he
  obtain ⟨hi, hj⟩ := cuspResidues_width_injective p.val.1 q.val.1 p.val.2 q.val.2
    p.property q.property he
  exact Subtype.ext (Prod.ext hi hj)
theorem LvlSixCuspIndex.dvd_lowerLeft_mul_iff (p : LvlSixCuspIndex) (a : ℤ) :
    (6 : ℤ) ∣ p.matrix 1 0 * a ↔ (p.width : ℤ) ∣ a := by
  change (6 : ℤ) ∣ cuspTranslate p.val 1 0 * a ↔ (lvlSixCuspWidth p.val.1 : ℤ) ∣ a
  rw [cuspTranslate_apply₁₀]
  generalize p.val.1 = i
  fin_cases i
  · change (6 : ℤ) ∣ 0 * a ↔ (1 : ℤ) ∣ a
    simp
  · change (6 : ℤ) ∣ 1 * a ↔ (6 : ℤ) ∣ a
    simp
  · change (6 : ℤ) ∣ 3 * a ↔ (2 : ℤ) ∣ a
    omega
  · change (6 : ℤ) ∣ 2 * a ↔ (3 : ℤ) ∣ a
    omega
end NewmanParity
end P12

section P13
open UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
def LvlSixCMForm.orientation {d : ℕ} (Q : LvlSixCMForm d) : ZMod 12 := Q.b
theorem LvlSixCMForm.square_middleCoeff {d : ℕ} (Q : LvlSixCMForm d) :
    (Q.b : ZMod 24) ^ 2 = -(d : ZMod 24) := by
  obtain ⟨k, hk⟩ := Q.level
  have h : Q.b ^ 2 - -(d : ℤ) = 24 * (k * Q.c) := by
    linear_combination Q.disc + 4 * Q.c * hk
  have h' := congrArg (Int.castRingHom (ZMod 24)) h
  apply sub_eq_zero.mp
  simpa [show (24 : ZMod 24) = 0 by decide] using h'
theorem reduce_square_one_orientation (b : ZMod 24) (h : b ^ 2 = 1) :
    ZMod.castHom (show 12 ∣ 24 by decide) (ZMod 12) b = 1 ∨
      ZMod.castHom (show 12 ∣ 24 by decide) (ZMod 12) b = 5 ∨
      ZMod.castHom (show 12 ∣ 24 by decide) (ZMod 12) b = 7 ∨
      ZMod.castHom (show 12 ∣ 24 by decide) (ZMod 12) b = 11 := by
  revert b
  decide
theorem LvlSixCMForm.orientation_cases {d : ℕ} (hd : d ≡ 23 [MOD 24])
    (Q : LvlSixCMForm d) : Q.orientation = 1 ∨ Q.orientation = 5 ∨
      Q.orientation = 7 ∨ Q.orientation = 11 := by
  have hd' : (d : ZMod 24) = 23 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd
  have h : (Q.b : ZMod 24) ^ 2 = 1 := by rw [Q.square_middleCoeff, hd']; decide
  simpa only [LvlSixCMForm.orientation, map_intCast] using
    reduce_square_one_orientation (Q.b : ZMod 24) h
theorem lvlSix_split_mul_sq {d m : ℕ} (hd : d ≡ 23 [MOD 24]) (hm : m.Coprime 6) :
    d * m ^ 2 ≡ 23 [MOD 24] := by
  have hmod := (Nat.mod_modEq m 24).of_dvd (show 6 ∣ 24 by decide)
  have hcop : (m % 24).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, hmod.gcd_eq]
    exact hm
  have hsq : ∀ x : ZMod 24, x.val.Coprime 6 → x ^ 2 = 1 := by decide
  have h := hsq (m : ZMod 24) (by simpa only [ZMod.val_natCast] using hcop)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, Nat.cast_pow, h, mul_one]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd
def LvlSixCMForm.gammaTransform {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d)
    (g : CongruenceSubgroup.Gamma0 6) : LvlSixCMForm d where
  toPositiveCMForm := Q.toPositiveCMForm.slTransform hd g
  level := by
    obtain ⟨k, hk⟩ := Q.level
    obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (CongruenceSubgroup.Gamma0_mem.mp g.property)
    simp only [PositiveCMForm.slTransform_a]
    use k * ((g : SL(2, ℤ)) 1 1) ^ 2 - Q.b * ((g : SL(2, ℤ)) 1 1) * l + 6 * Q.c * l ^ 2
    rw [hk, hl]
    ring
theorem LvlSixCMForm.point_gammaTransform {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d)
    (g : CongruenceSubgroup.Gamma0 6) :
    (Q.gammaTransform hd g).point hd = (g : SL(2, ℤ)) • Q.point hd := by
  simpa only [LvlSixCMForm.point_toPositiveCMForm, gammaTransform] using
    Q.toPositiveCMForm.point_slTransform hd g
theorem LvlSixCMForm.orientation_gammaTransform {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d)
    (g : CongruenceSubgroup.Gamma0 6) : (Q.gammaTransform hd g).orientation = Q.orientation := by
  let A : SL(2, ℤ) := g
  obtain ⟨k, hk⟩ := Q.level
  obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have h₁ : A 0 0 * A 1 1 + A 0 1 * A 1 0 = 1 + 2 * A 0 1 * A 1 0 := by
    linear_combination hdet
  simp only [LvlSixCMForm.orientation, gammaTransform, PositiveCMForm.slTransform_b]
  change ((-(2 * Q.a * A 1 1 * A 0 1) + Q.b * (A 0 0 * A 1 1 + A 0 1 * A 1 0) -
      2 * Q.c * A 1 0 * A 0 0 : ℤ) : ZMod 12) = (Q.b : ZMod 12)
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  refine ⟨k * A 1 1 * A 0 1 - Q.b * A 0 1 * l + Q.c * l * A 0 0, ?_⟩
  change A 1 0 = 6 * l at hl
  rw [h₁, hk, hl]
  ring
def lvlSixCMLeadingQuotient {d : ℕ} (Q : LvlSixCMForm d) : ℤ := Q.a / 6
theorem lvlSixCMLeadingQuotient_spec {d : ℕ} (Q : LvlSixCMForm d) :
    Q.a = 6 * lvlSixCMLeadingQuotient Q := by
  obtain ⟨k, hk⟩ := Q.level
  unfold lvlSixCMLeadingQuotient
  rw [hk]
  omega
def LvlSixCMForm.atkinLehnerTwo {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d) :
    LvlSixCMForm d where
  a := 2 * Q.a + 6 * Q.b + 18 * Q.c
  b := -2 * Q.a - 5 * Q.b - 12 * Q.c
  c := 3 * lvlSixCMLeadingQuotient Q + Q.b + 2 * Q.c
  a_pos := by
    have h := Q.toPositiveCMForm.eval_pos hd (x := 2) (y := 6) (Or.inl (by decide))
    norm_num at h
    linarith
  disc := by
    let k := lvlSixCMLeadingQuotient Q
    change (-2 * Q.a - 5 * Q.b - 12 * Q.c) ^ 2 -
      4 * (2 * Q.a + 6 * Q.b + 18 * Q.c) * (3 * k + Q.b + 2 * Q.c) = -(d : ℤ)
    have hk : Q.a = 6 * k := lvlSixCMLeadingQuotient_spec Q
    linear_combination Q.disc + (4 * Q.a + 12 * Q.b + 36 * Q.c) * hk
  level := by
    let k := lvlSixCMLeadingQuotient Q
    have hk : Q.a = 6 * k := lvlSixCMLeadingQuotient_spec Q
    refine ⟨2 * k + Q.b + 3 * Q.c, ?_⟩
    linear_combination 2 * hk
def LvlSixCMForm.atkinLehnerThree {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d) :
    LvlSixCMForm d where
  a := 3 * Q.a + 6 * Q.b + 12 * Q.c
  b := -4 * Q.a - 7 * Q.b - 12 * Q.c
  c := 8 * lvlSixCMLeadingQuotient Q + 2 * Q.b + 3 * Q.c
  a_pos := by
    have h := Q.toPositiveCMForm.eval_pos hd (x := 3) (y := 6) (Or.inl (by decide))
    norm_num at h
    linarith
  disc := by
    let k := lvlSixCMLeadingQuotient Q
    change (-4 * Q.a - 7 * Q.b - 12 * Q.c) ^ 2 -
      4 * (3 * Q.a + 6 * Q.b + 12 * Q.c) * (8 * k + 2 * Q.b + 3 * Q.c) = -(d : ℤ)
    have hk : Q.a = 6 * k := lvlSixCMLeadingQuotient_spec Q
    linear_combination Q.disc + (16 * Q.a + 32 * Q.b + 64 * Q.c) * hk
  level := by
    let k := lvlSixCMLeadingQuotient Q
    have hk : Q.a = 6 * k := lvlSixCMLeadingQuotient_spec Q
    refine ⟨3 * k + Q.b + 2 * Q.c, ?_⟩
    linear_combination 3 * hk
theorem six_mul_coe_sub_ne_zero (z : ℍ) (r : ℝ) :
    6 * (z : ℂ) - (r : ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [Complex.sub_im, Complex.mul_im] at hi
  linarith [z.im_pos]
theorem LvlSixCMForm.point_atkinLehnerTwo {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d) :
    (Q.atkinLehnerTwo hd).point hd = lvlSixAtkinLehnerTwo (Q.point hd) := by
  symm
  simp only [LvlSixCMForm.point_toPositiveCMForm]
  apply (Q.atkinLehnerTwo hd).toPositiveCMForm.eq_point_of_quadratic hd
  let z : ℍ := Q.toPositiveCMForm.point hd
  let k := lvlSixCMLeadingQuotient Q
  have hq := Q.toPositiveCMForm.point_quadratic hd
  change (Q.a : ℂ) * (z : ℂ) ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) = 0 at hq
  have hk : (Q.a : ℂ) = 6 * (k : ℂ) := by exact_mod_cast lvlSixCMLeadingQuotient_spec Q
  have hden : (6 : ℂ) * z - 2 ≠ 0 := by exact_mod_cast six_mul_coe_sub_ne_zero z 2
  change _ * (lvlSixAtkinLehnerTwo z : ℂ) ^ 2 + _ * (lvlSixAtkinLehnerTwo z : ℂ) + _ = 0
  rw [coe_lvlSixAtkinLehnerTwo]
  simp only [atkinLehnerTwo, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
  change (2 * (Q.a : ℂ) + 6 * Q.b + 18 * Q.c) * ((2 * (z : ℂ) - 1) / (6 * z - 2)) ^ 2 +
    (-2 * (Q.a : ℂ) - 5 * Q.b - 12 * Q.c) * ((2 * (z : ℂ) - 1) / (6 * z - 2)) +
      (3 * (k : ℂ) + Q.b + 2 * Q.c) = 0
  field_simp [hden]
  linear_combination 2 * hq - (18 * (z : ℂ) ^ 2 - 12 * z + 2) * hk
theorem LvlSixCMForm.point_atkinLehnerThree {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d) :
    (Q.atkinLehnerThree hd).point hd = lvlSixAtkinLehnerThree (Q.point hd) := by
  symm
  simp only [LvlSixCMForm.point_toPositiveCMForm]
  apply (Q.atkinLehnerThree hd).toPositiveCMForm.eq_point_of_quadratic hd
  let z : ℍ := Q.toPositiveCMForm.point hd
  let k := lvlSixCMLeadingQuotient Q
  have hq := Q.toPositiveCMForm.point_quadratic hd
  change (Q.a : ℂ) * (z : ℂ) ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) = 0 at hq
  have hk : (Q.a : ℂ) = 6 * (k : ℂ) := by exact_mod_cast lvlSixCMLeadingQuotient_spec Q
  have hden : (6 : ℂ) * z - 3 ≠ 0 := by exact_mod_cast six_mul_coe_sub_ne_zero z 3
  change _ * (lvlSixAtkinLehnerThree z : ℂ) ^ 2 + _ * (lvlSixAtkinLehnerThree z : ℂ) + _ = 0
  rw [coe_lvlSixAtkinLehnerThree]
  simp only [atkinLehnerThree, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul,
    Int.cast_ofNat]
  change (3 * (Q.a : ℂ) + 6 * Q.b + 12 * Q.c) * ((3 * (z : ℂ) - 2) / (6 * z - 3)) ^ 2 +
    (-4 * (Q.a : ℂ) - 7 * Q.b - 12 * Q.c) * ((3 * (z : ℂ) - 2) / (6 * z - 3)) +
      (8 * (k : ℂ) + 2 * Q.b + 3 * Q.c) = 0
  field_simp [hden]
  linear_combination 3 * hq - (48 * (z : ℂ) ^ 2 - 48 * z + 12) * hk
theorem LvlSixCMForm.orientation_atkinLehnerTwo {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d) :
    (Q.atkinLehnerTwo hd).orientation = 7 * Q.orientation := by
  obtain ⟨k, hk⟩ := Q.level
  have hb : (7 * Q.b : ℤ) - (-2 * Q.a - 5 * Q.b - 12 * Q.c) = 12 * (k + Q.b + Q.c) := by
    linear_combination 2 * hk
  change ((-2 * Q.a - 5 * Q.b - 12 * Q.c : ℤ) : ZMod 12) = 7 * (Q.b : ZMod 12)
  rw [← Int.cast_ofNat (R := ZMod 12) (n := 7), ← Int.cast_mul]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨_, hb⟩
theorem LvlSixCMForm.orientation_atkinLehnerThree {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d) :
    (Q.atkinLehnerThree hd).orientation = 5 * Q.orientation := by
  obtain ⟨k, hk⟩ := Q.level
  have hb : (5 * Q.b : ℤ) - (-4 * Q.a - 7 * Q.b - 12 * Q.c) = 12 * (2 * k + Q.b + Q.c) := by
    linear_combination 4 * hk
  change ((-4 * Q.a - 7 * Q.b - 12 * Q.c : ℤ) : ZMod 12) = 5 * (Q.b : ZMod 12)
  rw [← Int.cast_ofNat (R := ZMod 12) (n := 5), ← Int.cast_mul]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨_, hb⟩
end NewmanParity
end P13

section P14
open UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
noncomputable def optionalAtkin (atThree useIt : Bool) : Equiv.Perm ℍ :=
  if useIt then lvlSixAtkinPerm atThree else 1
noncomputable def lvlSixAtkinRepresentative (atTwo atThree : Bool) : Equiv.Perm ℍ :=
  optionalAtkin false atTwo * optionalAtkin true atThree
theorem optionalAtkin_gamma (p b : Bool) (g : CongruenceSubgroup.Gamma0 6) :
    ∃ h : CongruenceSubgroup.Gamma0 6, optionalAtkin p b * lvlSixGammaPerm g =
      lvlSixGammaPerm h * optionalAtkin p b := by
  cases b
  · exact ⟨g, by simp [optionalAtkin]⟩
  · exact lvlSixAtkinPerm_mul_gamma0 p g
def HasNormalForm (f : Equiv.Perm ℍ) : Prop :=
  ∃ (g : CongruenceSubgroup.Gamma0 6) (b c : Bool),
    f = lvlSixGammaPerm g * lvlSixAtkinRepresentative b c
theorem hasNormalForm_one : HasNormalForm 1 := by
  exact ⟨1, false, false, by simp [lvlSixAtkinRepresentative, optionalAtkin]⟩
theorem hasNormalForm_mul_gamma {f : Equiv.Perm ℍ} (hf : HasNormalForm f)
    (g : CongruenceSubgroup.Gamma0 6) : HasNormalForm (f * lvlSixGammaPerm g) := by
  obtain ⟨h, b, c, rfl⟩ := hf
  obtain ⟨g₃, hg₃⟩ := optionalAtkin_gamma true c g
  obtain ⟨g₂, hg₂⟩ := optionalAtkin_gamma false b g₃
  refine ⟨h * g₂, b, c, ?_⟩
  simp only [lvlSixAtkinRepresentative, map_mul]
  calc
    _ = lvlSixGammaPerm h * (optionalAtkin false b *
        (optionalAtkin true c * lvlSixGammaPerm g)) := by group
    _ = lvlSixGammaPerm h * ((optionalAtkin false b * lvlSixGammaPerm g₃) *
        optionalAtkin true c) := by rw [hg₃, mul_assoc]
    _ = _ := by rw [hg₂]; group
theorem hasNormalForm_mul_three {f : Equiv.Perm ℍ} (hf : HasNormalForm f) :
    HasNormalForm (f * lvlSixAtkinPerm true) := by
  obtain ⟨g, b, c, rfl⟩ := hf
  refine ⟨g, b, !c, ?_⟩
  cases c <;> simp [lvlSixAtkinRepresentative, optionalAtkin, mul_assoc, lvlSixAtkinPerm_sq]
theorem hasNormalForm_mul_two {f : Equiv.Perm ℍ} (hf : HasNormalForm f) :
    HasNormalForm (f * lvlSixAtkinPerm false) := by
  obtain ⟨g, b, c, rfl⟩ := hf
  obtain ⟨g', hg'⟩ := lvlSixAtkinPerm_comm_mod_gamma0
  obtain ⟨h, hh⟩ := lvlSixAtkinPerm_mul_gamma0 false g'
  cases c
  · refine ⟨g, !b, false, ?_⟩
    cases b <;> simp [lvlSixAtkinRepresentative, optionalAtkin, mul_assoc, lvlSixAtkinPerm_sq]
  · cases b
    · refine ⟨g * g', true, true, ?_⟩
      simp only [lvlSixAtkinRepresentative, optionalAtkin, Bool.false_eq_true, ↓reduceIte,
        one_mul, mul_assoc, map_mul]
      rw [hg']
    · refine ⟨g * h, false, true, ?_⟩
      simp only [lvlSixAtkinRepresentative, optionalAtkin, Bool.false_eq_true, ↓reduceIte,
        one_mul, mul_assoc, map_mul]
      rw [hg', ← mul_assoc (lvlSixAtkinPerm false) (lvlSixGammaPerm g'), hh]
      simp only [mul_assoc, lvlSixAtkinPerm_sq, ← mul_assoc (lvlSixAtkinPerm false), one_mul]
theorem hasNormalForm_mul_atkin {f : Equiv.Perm ℍ} (hf : HasNormalForm f) (p : Bool) :
    HasNormalForm (f * lvlSixAtkinPerm p) := by
  cases p
  · exact hasNormalForm_mul_two hf
  · exact hasNormalForm_mul_three hf
theorem lvlSixProjectiveGroup_normalForm {f : Equiv.Perm ℍ}
    (hf : f ∈ lvlSixProjectiveGroup) :
    ∃ (g : CongruenceSubgroup.Gamma0 6) (b c : Bool),
      f = lvlSixGammaPerm g * lvlSixAtkinRepresentative b c := by
  let K : Subgroup (Equiv.Perm ℍ) :=
    { carrier := { k | (∀ f, HasNormalForm f → HasNormalForm (f * k)) ∧
        (∀ f, HasNormalForm f → HasNormalForm (f * k⁻¹)) }
      one_mem' := ⟨fun f hf ↦ by simpa using hf, fun f hf ↦ by simpa using hf⟩
      mul_mem' := by
        intro a b ha hb
        exact ⟨fun f hf ↦ by rw [← mul_assoc]; exact hb.1 _ (ha.1 _ hf),
          fun f hf ↦ by rw [mul_inv_rev, ← mul_assoc]; exact ha.2 _ (hb.2 _ hf)⟩
      inv_mem' := by
        intro k hk
        exact ⟨hk.2, fun f hf ↦ by simpa only [inv_inv] using hk.1 f hf⟩ }
  have hK : lvlSixProjectiveGroup ≤ K := by
    apply (lvlSixProjectiveGroup_le_iff K).mpr
    refine ⟨fun g ↦ ⟨fun _ h ↦ hasNormalForm_mul_gamma h g, ?_⟩,
      fun p ↦ ⟨fun _ h ↦ hasNormalForm_mul_atkin h p, ?_⟩⟩
    · intro k hk
      rw [← map_inv]
      exact hasNormalForm_mul_gamma hk g⁻¹
    · intro k hk
      rw [lvlSixAtkinPerm_inv]
      exact hasNormalForm_mul_atkin hk p
  have h : HasNormalForm (1 * f) := (hK hf).1 _ hasNormalForm_one
  simpa only [HasNormalForm, one_mul] using h
theorem lvlSixAtkinRepresentative_mem (b c : Bool) :
    lvlSixAtkinRepresentative b c ∈ lvlSixProjectiveGroup := by
  exact lvlSixProjectiveGroup.mul_mem
    (by cases b <;> simp [optionalAtkin, lvlSixAtkinPerm_mem])
    (by cases c <;> simp [optionalAtkin, lvlSixAtkinPerm_mem])
theorem lvlSixAtkinRepresentative_zero : lvlSixAtkinRepresentative false false = 1 := by
  simp [lvlSixAtkinRepresentative, optionalAtkin]
theorem lvlSixAtkinRepresentative_two :
    lvlSixAtkinRepresentative true false = lvlSixAtkinPerm false := by
  simp [lvlSixAtkinRepresentative, optionalAtkin]
def LvlSixCMForm.atkinRepresentative {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d)
    (b c : Bool) : LvlSixCMForm d :=
  let R := if c then Q.atkinLehnerThree hd else Q
  if b then R.atkinLehnerTwo hd else R
theorem LvlSixCMForm.point_atkinRepresentative {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d)
    (b c : Bool) : (Q.atkinRepresentative hd b c).point hd =
      lvlSixAtkinRepresentative b c (Q.point hd) := by
  cases b <;> cases c <;>
    simp [atkinRepresentative, lvlSixAtkinRepresentative, optionalAtkin,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply, point_atkinLehnerTwo, point_atkinLehnerThree,
      lvlSixAtkinPerm_false_apply, lvlSixAtkinPerm_true_apply]
def atkinOrientationMultiplier (b c : Bool) : ZMod 12 :=
  (if b then 7 else 1) * (if c then 5 else 1)
theorem LvlSixCMForm.orientation_atkinRepresentative {d : ℕ} (hd : 0 < d)
    (Q : LvlSixCMForm d) (b c : Bool) : (Q.atkinRepresentative hd b c).orientation =
      atkinOrientationMultiplier b c * Q.orientation := by
  cases b <;> cases c <;>
    simp [atkinRepresentative, atkinOrientationMultiplier, orientation_atkinLehnerTwo,
      orientation_atkinLehnerThree, mul_assoc]
theorem exists_orientation_multiplier : ∀ r s : ZMod 12,
    (r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) → (s = 1 ∨ s = 5 ∨ s = 7 ∨ s = 11) →
    ∃ b c : Bool, atkinOrientationMultiplier b c * r = s := by decide
theorem orientation_multiplier_eq_self : ∀ (r : ZMod 12) (b c : Bool),
    r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11 →
    atkinOrientationMultiplier b c * r = r → b = false ∧ c = false := by decide
theorem LvlSixCMForm.exists_lvlSixCMOrbitRel_of_orientation {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (Q : LvlSixCMForm d) (β : ZMod 12)
    (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) :
    ∃ R : LvlSixCMForm d, R.orientation = β ∧ lvlSixCMOrbitRel hd R Q := by
  obtain ⟨b, c, hb⟩ := exists_orientation_multiplier _ _ (Q.orientation_cases hD) hβ
  let R := Q.atkinRepresentative hd b c
  refine ⟨R, (Q.orientation_atkinRepresentative hd b c).trans hb,
    (lvlSixCMOrbitRel_iff hd R Q).mpr ?_⟩
  exact ⟨⟨lvlSixAtkinRepresentative b c, lvlSixAtkinRepresentative_mem b c⟩,
    (Q.point_atkinRepresentative hd b c).symm⟩
theorem lvlSixProjective_is_gamma_of_same_orientation {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (Q R : LvlSixCMForm d) (g : lvlSixProjectiveGroup)
    (hg : g.val (R.point hd) = Q.point hd) (hQR : Q.orientation = R.orientation) :
    ∃ γ : CongruenceSubgroup.Gamma0 6, g.val = lvlSixGammaPerm γ := by
  obtain ⟨γ, b, c, he⟩ := lvlSixProjectiveGroup_normalForm g.property
  have ht : (R.atkinRepresentative hd b c).gammaTransform hd γ = Q := by
    apply LvlSixCMForm.point_injective hd
    rw [LvlSixCMForm.point_gammaTransform, LvlSixCMForm.point_atkinRepresentative,
      ← lvlSixGammaPerm_apply, ← Equiv.Perm.mul_apply, ← he]
    exact hg
  have hϕ := congrArg LvlSixCMForm.orientation ht
  rw [LvlSixCMForm.orientation_gammaTransform, LvlSixCMForm.orientation_atkinRepresentative,
    hQR] at hϕ
  obtain ⟨rfl, rfl⟩ := orientation_multiplier_eq_self _ _ _ (R.orientation_cases hD) hϕ
  exact ⟨γ, by simpa only [lvlSixAtkinRepresentative_zero, mul_one] using he⟩
end NewmanParity
end P14

section P15
open UpperHalfPlane
open scoped BigOperators MatrixGroups
namespace NewmanParity
noncomputable def lvlSixOrdinaryProjectiveGroup : Subgroup (Equiv.Perm ℍ) :=
  lvlSixGammaPerm.range
theorem lvlSixGammaPerm_mem_ordinary (g : CongruenceSubgroup.Gamma0 6) :
    lvlSixGammaPerm g ∈ lvlSixOrdinaryProjectiveGroup := by
  exact ⟨g, rfl⟩
theorem mem_lvlSixOrdinaryProjectiveGroup_iff (f : Equiv.Perm ℍ) :
    f ∈ lvlSixOrdinaryProjectiveGroup ↔
      ∃ g : CongruenceSubgroup.Gamma0 6, lvlSixGammaPerm g = f := by
  constructor <;> intro h <;> exact h
theorem lvlSixOrdinaryProjectiveGroup_le :
    lvlSixOrdinaryProjectiveGroup ≤ lvlSixProjectiveGroup := by
  rintro _ ⟨g, rfl⟩
  exact lvlSixGammaPerm_mem g
noncomputable def lvlSixOrdinaryCMStabilizer {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d) :
    Subgroup lvlSixOrdinaryProjectiveGroup :=
  MulAction.stabilizer lvlSixOrdinaryProjectiveGroup (Q.point hd)
theorem mem_lvlSixOrdinaryCMStabilizer_iff {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d)
    (g : lvlSixOrdinaryProjectiveGroup) : g ∈ lvlSixOrdinaryCMStabilizer hd Q ↔
      g.val (Q.point hd) = Q.point hd := by
  rw [lvlSixOrdinaryCMStabilizer, MulAction.mem_stabilizer_iff]
  rfl
def lvlSixOrdinaryCMStabilizer_inclusion {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d)
    (g : lvlSixOrdinaryCMStabilizer hd Q) : lvlSixCMStabilizer hd Q :=
  ⟨⟨g.val.val, lvlSixOrdinaryProjectiveGroup_le g.val.property⟩,
    (mem_lvlSixCMStabilizer_iff hd Q _).mpr
      ((mem_lvlSixOrdinaryCMStabilizer_iff hd Q _).mp g.property)⟩
theorem lvlSixOrdinaryCMStabilizer_inclusion_injective {d : ℕ} (hd : 0 < d)
    (Q : LvlSixCMForm d) : Function.Injective (lvlSixOrdinaryCMStabilizer_inclusion hd Q) := by
  intro g h he
  exact Subtype.ext (Subtype.ext (congrArg (fun f : lvlSixCMStabilizer hd Q ↦ f.val.val) he))
theorem card_lvlSixOrdinaryCMStabilizer_eq_extended {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (Q : LvlSixCMForm d) :
    Nat.card (lvlSixOrdinaryCMStabilizer hd Q) = Nat.card (lvlSixCMStabilizer hd Q) := by
  apply Nat.card_congr (Equiv.ofBijective (lvlSixOrdinaryCMStabilizer_inclusion hd Q) ⟨
    lvlSixOrdinaryCMStabilizer_inclusion_injective hd Q, ?_⟩)
  intro g
  have hg := (mem_lvlSixCMStabilizer_iff hd Q _).mp g.property
  obtain ⟨γ, hγ⟩ := lvlSixProjective_is_gamma_of_same_orientation hd hD Q Q g.val hg rfl
  have hΓ : g.val.val ∈ lvlSixOrdinaryProjectiveGroup := hγ ▸ lvlSixGammaPerm_mem_ordinary γ
  refine ⟨⟨⟨g.val.val, hΓ⟩, (mem_lvlSixOrdinaryCMStabilizer_iff hd Q _).mpr hg⟩, ?_⟩
  exact Subtype.ext (Subtype.ext rfl)
def LvlSixOrientedCMForm (d : ℕ) (β : ZMod 12) :=
  { Q : LvlSixCMForm d // Q.orientation = β }
noncomputable def lvlSixOrientedCMOrbitRel {d : ℕ} (hd : 0 < d) (β : ZMod 12) :
    Setoid (LvlSixOrientedCMForm d β) :=
  Setoid.comap (fun Q ↦ Q.val.point hd) (MulAction.orbitRel lvlSixOrdinaryProjectiveGroup ℍ)
def LvlSixOrientedCMOrbit {d : ℕ} (hd : 0 < d) (β : ZMod 12) :=
  Quotient (lvlSixOrientedCMOrbitRel hd β)
theorem lvlSixOrientedCMOrbitRel_iff {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (Q R : LvlSixOrientedCMForm d β) :
    lvlSixOrientedCMOrbitRel hd β Q R ↔
      ∃ g : lvlSixOrdinaryProjectiveGroup, g.val (R.val.point hd) = Q.val.point hd := by
  constructor <;> intro h <;> exact h
noncomputable def lvlSixOrientedCMOrbit_toExtended {d : ℕ} (hd : 0 < d) (β : ZMod 12) :
    LvlSixOrientedCMOrbit hd β → LvlSixCMOrbit hd :=
  Quotient.map Subtype.val fun {Q R} h ↦ by
    obtain ⟨g, hg⟩ := h
    exact (lvlSixCMOrbitRel_iff hd Q.val R.val).mpr
      ⟨⟨g.val, lvlSixOrdinaryProjectiveGroup_le g.property⟩, hg⟩
theorem finite_lvlSixOrientedCMOrbit {d : ℕ} (hd : 0 < d) (β : ZMod 12) :
    Finite (LvlSixOrientedCMOrbit hd β) := by
  have := CongruenceSubgroup.instFiniteIndexGamma0 6
  unfold LvlSixOrientedCMOrbit lvlSixOrientedCMOrbitRel
  simp only [LvlSixCMForm.point_toPositiveCMForm]
  exact finite_cmPointOrbits_of_contains hd (fun Q : LvlSixOrientedCMForm d β ↦
    Q.val.toPositiveCMForm) (CongruenceSubgroup.Gamma0 6) lvlSixOrdinaryProjectiveGroup
    (fun g ↦ lvlSixGammaPerm_eq_toPerm g ▸ lvlSixGammaPerm_mem_ordinary g)
theorem lvlSixOrientedCMOrbit_toExtended_bijective {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) :
    Function.Bijective (lvlSixOrientedCMOrbit_toExtended hd β) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro Q R h
    have hQR : lvlSixCMOrbitRel hd Q.val R.val := Quotient.exact h
    obtain ⟨g, hg⟩ := (lvlSixCMOrbitRel_iff hd Q.val R.val).mp hQR
    obtain ⟨γ, hγ⟩ := lvlSixProjective_is_gamma_of_same_orientation hd hD Q.val R.val g hg
      (Q.property.trans R.property.symm)
    have hΓ : g.val ∈ lvlSixOrdinaryProjectiveGroup := hγ ▸ lvlSixGammaPerm_mem_ordinary γ
    exact Quotient.sound ⟨⟨g.val, hΓ⟩, hg⟩
  · intro q
    refine Quotient.inductionOn q ?_
    intro Q
    obtain ⟨R, hR, hQR⟩ := Q.exists_lvlSixCMOrbitRel_of_orientation hd hD β hβ
    refine ⟨Quotient.mk _ ⟨R, hR⟩, ?_⟩
    exact Quotient.sound hQR
noncomputable def lvlSixCMOrbitStabilizerCard {d : ℕ} (hd : 0 < d) : LvlSixCMOrbit hd → ℕ :=
  Quotient.lift (fun Q ↦ Nat.card (lvlSixCMStabilizer hd Q)) fun _ _ h ↦
    card_lvlSixCMStabilizer_eq hd h
theorem lvlSixOrdinaryCMStabilizer_card_eq_of_rel {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    {Q R : LvlSixOrientedCMForm d β} (h : lvlSixOrientedCMOrbitRel hd β Q R) :
    Nat.card (lvlSixOrdinaryCMStabilizer hd Q.val) =
      Nat.card (lvlSixOrdinaryCMStabilizer hd R.val) := by
  obtain ⟨g, hg⟩ := h
  unfold lvlSixOrdinaryCMStabilizer
  change g • R.val.point hd = Q.val.point hd at hg
  rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact (Nat.card_congr ((lvlSixOrdinaryCMStabilizer hd R.val).equivMapOfInjective
    (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toEquiv).symm
noncomputable def lvlSixOrientedCMOrbitStabilizerCard {d : ℕ} (hd : 0 < d) (β : ZMod 12) :
    LvlSixOrientedCMOrbit hd β → ℕ :=
  Quotient.lift (fun Q ↦ Nat.card (lvlSixOrdinaryCMStabilizer hd Q.val)) fun _ _ h ↦
    lvlSixOrdinaryCMStabilizer_card_eq_of_rel hd β h
noncomputable def lvlSixWeightedTrace {d : ℕ} (hd : 0 < d) (f : ℂ → ℂ) : ℂ :=
  letI : Finite (LvlSixCMOrbit hd) := finite_lvlSixCMOrbit hd
  letI := Fintype.ofFinite (LvlSixCMOrbit hd)
  ∑ Q : LvlSixCMOrbit hd, f (lvlSixCMOrbitJ hd Q) / lvlSixCMOrbitStabilizerCard hd Q
noncomputable def lvlSixOrientedWeightedTrace {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (f : ℂ → ℂ) : ℂ :=
  letI : Finite (LvlSixOrientedCMOrbit hd β) := finite_lvlSixOrientedCMOrbit hd β
  letI := Fintype.ofFinite (LvlSixOrientedCMOrbit hd β)
  ∑ Q : LvlSixOrientedCMOrbit hd β,
    f (lvlSixCMOrbitJ hd (lvlSixOrientedCMOrbit_toExtended hd β Q)) /
      lvlSixOrientedCMOrbitStabilizerCard hd β Q
theorem lvlSixOrientedWeightedTrace_eq_extended {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) (f : ℂ → ℂ) :
    lvlSixOrientedWeightedTrace hd β f = lvlSixWeightedTrace hd f := by
  have := finite_lvlSixCMOrbit hd
  have := finite_lvlSixOrientedCMOrbit hd β
  let : Fintype (LvlSixCMOrbit hd) := Fintype.ofFinite (LvlSixCMOrbit hd)
  let : Fintype (LvlSixOrientedCMOrbit hd β) := Fintype.ofFinite (LvlSixOrientedCMOrbit hd β)
  unfold lvlSixOrientedWeightedTrace lvlSixWeightedTrace
  apply Fintype.sum_equiv
    (Equiv.ofBijective _ (lvlSixOrientedCMOrbit_toExtended_bijective hd hD β hβ))
  intro q
  refine Quotient.inductionOn q ?_
  intro Q
  change f (lvlSixCMOrbitJ hd (Quotient.mk (lvlSixCMOrbitRel hd) Q.val)) /
      (Nat.card (lvlSixOrdinaryCMStabilizer hd Q.val) : ℂ) =
    f (lvlSixCMOrbitJ hd (Quotient.mk (lvlSixCMOrbitRel hd) Q.val)) /
      (Nat.card (lvlSixCMStabilizer hd Q.val) : ℂ)
  rw [card_lvlSixOrdinaryCMStabilizer_eq_extended hd hD]
end NewmanParity
end P15

section P16
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
structure LvlSixEllipticMatrix (n : ℕ) (r : ℤ) (β : ZMod 12) where
  matrix : Matrix (Fin 2) (Fin 2) ℤ
  determinant : matrix.det = n
  trace : matrix 0 0 + matrix 1 1 = r
  lowerLeft_pos : 0 < matrix 1 0
  level : (6 : ℤ) ∣ matrix 1 0
  orientation : ((matrix 1 1 - matrix 0 0 : ℤ) : ZMod 12) = β
theorem LvlSixEllipticMatrix.ext {n : ℕ} {r : ℤ} {β : ZMod 12} {x y : LvlSixEllipticMatrix n r β} (hmatrix : x.matrix = y.matrix) : x = y := by
  cases x; cases y; simp_all
def LvlSixEllipticMatrix.toOrientedForm {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) (M : LvlSixEllipticMatrix n r β) :
    LvlSixOrientedCMForm d β := by
  refine ⟨⟨⟨M.matrix 1 0, M.matrix 1 1 - M.matrix 0 0, -M.matrix 0 1,
    M.lowerLeft_pos, ?_⟩, M.level⟩, M.orientation⟩
  have hdet := M.determinant
  rw [Matrix.det_fin_two] at hdet
  have htrace := congrArg (fun t : ℤ ↦ t ^ 2) M.trace
  linear_combination -4 * hdet + htrace + hD
theorem matrix_of_orientedForm_parity {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) (Q : LvlSixOrientedCMForm d β) :
    (r : ZMod 2) = (Q.val.b : ZMod 2) := by
  have h : Q.val.b ^ 2 - 4 * Q.val.a * Q.val.c = -(4 * (n : ℤ) - r ^ 2) :=
    Q.val.disc.trans (congrArg Neg.neg hD)
  have h₂ := congrArg (Int.castRingHom (ZMod 2)) h
  have hs : ∀ x : ZMod 2, x ^ 2 = x := by decide
  simpa [hs, show (4 : ZMod 2) = 0 by decide, eq_comm] using h₂
theorem matrix_of_orientedForm_entries {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) (Q : LvlSixOrientedCMForm d β) :
    2 * ((r - Q.val.b) / 2) = r - Q.val.b ∧
      2 * ((r + Q.val.b) / 2) = r + Q.val.b := by
  have h := matrix_of_orientedForm_parity hD Q
  have hsub : (2 : ℤ) ∣ r - Q.val.b :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
  have hadd : (2 : ℤ) ∣ r + Q.val.b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_add, h, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  exact ⟨Int.mul_ediv_cancel' hsub, Int.mul_ediv_cancel' hadd⟩
def LvlSixEllipticMatrix.ofOrientedForm {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) (Q : LvlSixOrientedCMForm d β) :
    LvlSixEllipticMatrix n r β := by
  let a := (r - Q.val.b) / 2
  let e := (r + Q.val.b) / 2
  have ha := (matrix_of_orientedForm_entries hD Q).1
  have he := (matrix_of_orientedForm_entries hD Q).2
  change 2 * a = r - Q.val.b at ha
  change 2 * e = r + Q.val.b at he
  refine ⟨!![a, -Q.val.c; Q.val.a, e], ?_, ?_, Q.val.a_pos, Q.val.level, ?_⟩
  · rw [Matrix.det_fin_two_of]
    have hprod : 4 * (a * e) = r ^ 2 - Q.val.b ^ 2 := by
      calc
        _ = (2 * a) * (2 * e) := by ring
        _ = _ := by rw [ha, he]; ring
    apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    linear_combination hprod - Q.val.disc + hD
  · change a + e = r
    omega
  · change ((e - a : ℤ) : ZMod 12) = β
    have hb : e - a = Q.val.b := by omega
    rw [hb]
    exact Q.property
def lvlSixEllipticMatrixEquiv {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) :
    LvlSixEllipticMatrix n r β ≃ LvlSixOrientedCMForm d β where
  toFun := LvlSixEllipticMatrix.toOrientedForm hD
  invFun := LvlSixEllipticMatrix.ofOrientedForm hD
  left_inv M := by
    have ht := M.trace
    have h₁ : (r - (M.matrix 1 1 - M.matrix 0 0)) / 2 = M.matrix 0 0 := by omega
    have h₂ : (r + (M.matrix 1 1 - M.matrix 0 0)) / 2 = M.matrix 1 1 := by omega
    apply LvlSixEllipticMatrix.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LvlSixEllipticMatrix.ofOrientedForm, LvlSixEllipticMatrix.toOrientedForm, h₁, h₂]
  right_inv Q := by
    obtain ⟨ha, he⟩ := matrix_of_orientedForm_entries hD Q
    apply Subtype.ext
    apply LvlSixCMForm.ext
    · rfl
    · change (r + Q.val.b) / 2 - (r - Q.val.b) / 2 = Q.val.b
      omega
    · exact neg_neg _
noncomputable def LvlSixEllipticMatrix.realMatrix {n : ℕ} {r : ℤ} {β : ZMod 12}
    (hn : 0 < n) (M : LvlSixEllipticMatrix n r β) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℝ).mapMatrix M.matrix) (by
    rw [← RingHom.map_det, M.determinant]
    change (((n : ℤ) : ℝ)) ≠ 0
    exact_mod_cast hn.ne')
theorem LvlSixEllipticMatrix.realMatrix_det_pos {n : ℕ} {r : ℤ} {β : ZMod 12}
    (hn : 0 < n) (M : LvlSixEllipticMatrix n r β) :
    0 < (M.realMatrix hn).det.val := by
  change 0 < ((Int.castRingHom ℝ).mapMatrix M.matrix).det
  rw [← RingHom.map_det, M.determinant]
  change 0 < (((n : ℤ) : ℝ))
  exact_mod_cast hn
theorem LvlSixEllipticMatrix.realMatrix_smul_eq_self_iff {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hd : 0 < d) (hD : (d : ℤ) = 4 * n - r ^ 2) (hn : 0 < n)
    (M : LvlSixEllipticMatrix n r β) (z : ℍ) :
    M.realMatrix hn • z = z ↔ z = (M.toOrientedForm hD).val.point hd := by
  let Q : LvlSixCMForm d := (M.toOrientedForm hD).val
  rw [← UpperHalfPlane.coe_inj, coe_smul_of_det_pos (M.realMatrix_det_pos hn),
    div_eq_iff (UpperHalfPlane.denom_ne_zero _ _)]
  change ((M.matrix 0 0 : ℂ) * (z : ℂ) + (M.matrix 0 1 : ℂ) =
    (z : ℂ) * ((M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ))) ↔ z = Q.point hd
  constructor
  · intro hz
    rw [LvlSixCMForm.point_toPositiveCMForm]
    apply Q.toPositiveCMForm.eq_point_of_quadratic hd
    change (M.matrix 1 0 : ℂ) * (z : ℂ) ^ 2 +
      ((M.matrix 1 1 - M.matrix 0 0 : ℤ) : ℂ) * (z : ℂ) + ((-M.matrix 0 1 : ℤ) : ℂ) = 0
    push_cast
    linear_combination -hz
  · rintro rfl
    have hz := Q.point_quadratic hd
    change (M.matrix 1 0 : ℂ) * (Q.point hd : ℂ) ^ 2 +
      ((M.matrix 1 1 - M.matrix 0 0 : ℤ) : ℂ) * (Q.point hd : ℂ) +
      ((-M.matrix 0 1 : ℤ) : ℂ) = 0 at hz
    push_cast at hz
    linear_combination -hz
end NewmanParity
end P16

section P17
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
structure LvlSixDeterminantMatrix (n : ℕ) where
  matrix : Matrix (Fin 2) (Fin 2) ℤ
  determinant : matrix.det = n
  level : (6 : ℤ) ∣ matrix 1 0
theorem LvlSixDeterminantMatrix.ext {n : ℕ} {x y : LvlSixDeterminantMatrix n} (hmatrix : x.matrix = y.matrix) : x = y := by
  cases x; cases y; simp_all
def LvlSixDeterminantMatrix.leftMultiply {n : ℕ}
    (γ : CongruenceSubgroup.Gamma0 6) (M : LvlSixDeterminantMatrix n) :
    LvlSixDeterminantMatrix n := by
  let G : SL(2, ℤ) := γ
  refine ⟨(G : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix, ?_, ?_⟩
  · rw [Matrix.det_mul, G.det_coe, one_mul, M.determinant]
  · have hG : (6 : ℤ) ∣ G 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (CongruenceSubgroup.Gamma0_mem.mp γ.property)
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left hG _) (dvd_mul_of_dvd_right M.level _)
instance (n : ℕ) :
    MulAction (CongruenceSubgroup.Gamma0 6) (LvlSixDeterminantMatrix n) where
  smul := LvlSixDeterminantMatrix.leftMultiply
  one_smul M := by
    apply LvlSixDeterminantMatrix.ext
    exact Matrix.one_mul _
  mul_smul γ δ M := by
    apply LvlSixDeterminantMatrix.ext
    change ((↑((γ * δ).val) : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix) =
      (↑γ.val : Matrix (Fin 2) (Fin 2) ℤ) * ((↑δ.val : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix)
    rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
theorem LvlSixDeterminantMatrix.smul_matrix {n : ℕ} (γ : CongruenceSubgroup.Gamma0 6)
    (M : LvlSixDeterminantMatrix n) : (γ • M).matrix =
      (γ.val : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix := rfl
abbrev LvlSixDeterminantCoset (n : ℕ) :=
  Quotient (MulAction.orbitRel (CongruenceSubgroup.Gamma0 6) (LvlSixDeterminantMatrix n))
def LvlSixDeterminantMatrix.residues {n : ℕ} (M : LvlSixDeterminantMatrix n) :
    Matrix (Fin 2) (Fin 2) (ZMod (6 * n)) := fun i j ↦ (M.matrix i j : ZMod (6 * n))
theorem LvlSixDeterminantMatrix.exists_smul_eq_of_residues_eq {n : ℕ} (hn : 0 < n)
    (A B : LvlSixDeterminantMatrix n)
    (h : ∀ i j, (A.matrix i j : ZMod (6 * n)) = (B.matrix i j : ZMod (6 * n))) :
    ∃ g : CongruenceSubgroup.Gamma0 6, g • A = B := by
  classical
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm (i j : Fin 2) : ∃ c : ℤ,
      B.matrix i j - A.matrix i j = (6 * (n : ℤ)) * c := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h i j)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hd
    exact hd
  choose C hC using hm
  let D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of C
  let G : Matrix (Fin 2) (Fin 2) ℤ := 1 + (6 : ℤ) • (D * A.matrix.adjugate)
  have hB : B.matrix = A.matrix + (6 * (n : ℤ)) • D := by
    ext i j
    have := hC i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change B.matrix i j = A.matrix i j + (6 * (n : ℤ)) * C i j
    omega
  have hGA : G * A.matrix = B.matrix := by
    dsimp only [G]
    rw [add_mul, one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.adjugate_mul, A.determinant]
    rw [Matrix.mul_smul, mul_one, smul_smul, ← hB]
  have hGdet : G.det = 1 := by
    have hd := congrArg Matrix.det hGA
    rw [Matrix.det_mul, A.determinant, B.determinant] at hd
    exact mul_right_cancel₀ hn' (hd.trans (one_mul _).symm)
  have hGentry : (6 : ℤ) ∣ G 1 0 := by
    have he : G 1 0 = (6 : ℤ) * (D * A.matrix.adjugate) 1 0 := by
      change (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 +
        (6 : ℤ) * (D * A.matrix.adjugate) 1 0 = _
      simp
    exact ⟨_, he⟩
  let Γ : SL(2, ℤ) := ⟨G, hGdet⟩
  have hΓ : Γ ∈ CongruenceSubgroup.Gamma0 6 :=
    CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hGentry)
  exact ⟨⟨Γ, hΓ⟩, LvlSixDeterminantMatrix.ext hGA⟩
theorem finite_lvlSixDeterminantCoset {n : ℕ} (hn : 0 < n) :
    Finite (LvlSixDeterminantCoset n) := by
  classical
  let : NeZero (6 * n) := ⟨Nat.mul_ne_zero (by decide) hn.ne'⟩
  let f : LvlSixDeterminantCoset n → Matrix (Fin 2) (Fin 2) (ZMod (6 * n)) :=
    fun x ↦ LvlSixDeterminantMatrix.residues (Quotient.out x)
  apply Finite.of_injective f
  intro x y hxy
  obtain ⟨g, hg⟩ := LvlSixDeterminantMatrix.exists_smul_eq_of_residues_eq hn
    (Quotient.out y) (Quotient.out x) (fun i j ↦ congrFun (congrFun hxy.symm i) j)
  rw [← Quotient.out_eq x, ← Quotient.out_eq y]
  exact Quotient.sound ⟨g, hg⟩
noncomputable def LvlSixDeterminantMatrix.realMatrix {n : ℕ} (hn : 0 < n)
    (M : LvlSixDeterminantMatrix n) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℝ).mapMatrix M.matrix) (by
    rw [← RingHom.map_det, M.determinant]
    change (((n : ℤ) : ℝ)) ≠ 0
    exact_mod_cast hn.ne')
theorem LvlSixDeterminantMatrix.realMatrix_det {n : ℕ} (hn : 0 < n)
    (M : LvlSixDeterminantMatrix n) : (M.realMatrix hn).det.val = (n : ℝ) := by
  change ((Int.castRingHom ℝ).mapMatrix M.matrix).det = (n : ℝ)
  rw [← RingHom.map_det, M.determinant]
  exact Int.cast_natCast _
theorem LvlSixDeterminantMatrix.realMatrix_smul_smul {n : ℕ} (hn : 0 < n)
    (M : LvlSixDeterminantMatrix n) (g : CongruenceSubgroup.Gamma0 6) (z : ℍ) :
    (g • M).realMatrix hn • z = (g : SL(2, ℤ)) • (M.realMatrix hn • z) := by
  let G : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ g.val
  change (g • M).realMatrix hn • z = G • (M.realMatrix hn • z)
  rw [← mul_smul]
  congr 1
  apply Units.ext
  change (Int.castRingHom ℝ).mapMatrix (g • M).matrix =
    (Int.castRingHom ℝ).mapMatrix (g.val : Matrix (Fin 2) (Fin 2) ℤ) *
      (Int.castRingHom ℝ).mapMatrix M.matrix
  rw [M.smul_matrix, map_mul]
def LvlSixEllipticMatrix.toDeterminantMatrix {n : ℕ} {r : ℤ} {β : ZMod 12}
    (M : LvlSixEllipticMatrix n r β) : LvlSixDeterminantMatrix n :=
  ⟨M.matrix, M.determinant, M.level⟩
theorem LvlSixEllipticMatrix.toDeterminantMatrix_realMatrix {n : ℕ} {r : ℤ} {β : ZMod 12}
    (hn : 0 < n) (M : LvlSixEllipticMatrix n r β) :
    M.toDeterminantMatrix.realMatrix hn = M.realMatrix hn := by
  apply Units.ext
  rfl
end NewmanParity
end P17

section P18
open Complex Filter Set Topology
open scoped Real
namespace NewmanParity
theorem exists_analytic_power_coordinate {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hnc : ¬ ∀ᶠ w in 𝓝 z, f w = f z) :
    ∃ (n : ℕ) (C : ℂ) (u : ℂ → ℂ), 0 < n ∧ C ≠ 0 ∧ u z = 0 ∧
      AnalyticAt ℂ u z ∧ HasDerivAt u 1 z ∧
      analyticOrderAt (fun w ↦ f w - f z) z = n ∧
      ∀ᶠ w in 𝓝 z, f w - f z = C * u w ^ n := by
  let F (w : ℂ) := f w - f z
  have hF : AnalyticAt ℂ F z := hf.sub analyticAt_const
  have hFn : ¬ ∀ᶠ w in 𝓝 z, F w = 0 := by simp [F, sub_eq_zero, hnc]
  obtain ⟨n, g, hg, hg₀, he⟩ := hF.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hFn
  have hn : 0 < n := by
    by_contra! hn
    have h := he.self_of_nhds
    simp [F, Nat.eq_zero_of_le_zero hn] at h
    exact hg₀ h.symm
  have horder : analyticOrderAt F z = n :=
    hF.analyticOrderAt_eq_natCast.mpr ⟨g, hg, hg₀, he⟩
  let C := g z
  let a (w : ℂ) := g w / C
  let r (w : ℂ) := exp (log (a w) / (n : ℂ))
  let u (w : ℂ) := (w - z) * r w
  have ha₁ : a z = 1 := div_self hg₀
  have ha : AnalyticAt ℂ a z := hg.div_const
  have hlog : AnalyticAt ℂ log (a z) := by rw [ha₁]; exact analyticAt_clog one_mem_slitPlane
  have hr : AnalyticAt ℂ r z := analyticAt_cexp.comp (hlog.comp ha).div_const
  have hr₁ : r z = 1 := by simp [r, ha₁, log_one]
  have hu : AnalyticAt ℂ u z := (analyticAt_id.sub analyticAt_const).mul hr
  have hu₀ : u z = 0 := by simp [u]
  have hD := ((hasDerivAt_id z).sub_const z).mul hr.differentiableAt.hasDerivAt
  change HasDerivAt u _ z at hD
  have hu' : HasDerivAt u 1 z := by simpa [hr₁] using hD
  refine ⟨n, C, u, hn, hg₀, hu₀, hu, hu', horder, ?_⟩
  have ha₀ : ∀ᶠ w in 𝓝 z, a w ≠ 0 := ha.continuousAt.eventually_ne (by simp [ha₁])
  filter_upwards [he, ha₀] with w hF' ha'
  have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hrp : r w ^ n = a w := by
    change exp (log (a w) / (n : ℂ)) ^ n = a w
    rw [← exp_nat_mul, ← mul_div_assoc, mul_div_cancel_left₀ (log (a w)) hn₀, exp_log ha']
  change F w = C * ((w - z) * r w) ^ n
  rw [hF', smul_eq_mul, mul_pow, hrp]
  change _ = C * ((w - z) ^ n * (g w / C))
  field_simp [show C ≠ 0 from hg₀]
theorem deriv_ne_zero_of_locally_injOn {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) {V : Set ℂ} (hV : V ∈ 𝓝 z) (hinj : Set.InjOn f V) :
    deriv f z ≠ 0 := by
  have hnc : ¬ ∀ᶠ w in 𝓝 z, f w = f z := by
    intro h
    have hV' : ∀ᶠ w in 𝓝 z, w ∈ V := hV
    have h₀ : ∀ᶠ w in 𝓝[≠] z, w ≠ z := self_mem_nhdsWithin
    obtain ⟨w, hwV, hwf, hwne⟩ :=
      ((hV'.filter_mono nhdsWithin_le_nhds).and ((h.filter_mono nhdsWithin_le_nhds).and h₀)).exists
    exact hwne (hinj hwV hV'.self_of_nhds hwf)
  obtain ⟨n, C, u, hn, _, hu₀, hu, hu', horder, heq⟩ := exists_analytic_power_coordinate hf hnc
  suffices n = 1 by
    intro h
    have horder' := hf.analyticOrderAt_deriv_add_one
    rw [horder, this, Nat.cast_one] at horder'
    have hzero : analyticOrderAt (deriv f) z = 0 := by simpa using horder'
    exact (hf.deriv.analyticOrderAt_eq_zero.mp hzero) h
  by_contra hn₁
  let ω := exp (2 * π * Complex.I / (n : ℂ))
  have hω : IsPrimitiveRoot ω n := isPrimitiveRoot_exp n hn.ne'
  have hωne : ω ≠ 1 := by
    intro h
    have hdvd := hω.dvd_of_pow_eq_one (l := 1) (by simp [h])
    exact hn₁ (Nat.dvd_one.mp hdvd)
  have huS : HasStrictDerivAt u 1 z := hu'.deriv ▸ hu.hasStrictDerivAt
  have huE := huS.hasStrictFDerivAt_equiv one_ne_zero
  let W := V ∩ {w | f w - f z = C * u w ^ n}
  have hW : W ∈ 𝓝 z := inter_mem hV heq
  have hU : u '' W ∈ 𝓝 (0 : ℂ) := by
    rw [← hu₀, ← huE.map_nhds_eq_of_equiv]
    exact image_mem_map hW
  have hW₁ : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ∈ u '' W :=
    (show ∀ᶠ y in 𝓝 (0 : ℂ), y ∈ u '' W from hU).filter_mono nhdsWithin_le_nhds
  have hW₂ : ∀ᶠ y in 𝓝[≠] (0 : ℂ), ω * y ∈ u '' W := by
    have ht : Tendsto (ω * · : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (ω * · : ℂ → ℂ) := continuous_const.mul continuous_id
      simpa only [mul_zero] using hcont.tendsto (0 : ℂ)
    exact (show ∀ᶠ y in 𝓝 (0 : ℂ), ω * y ∈ u '' W from ht hU).filter_mono nhdsWithin_le_nhds
  have h₀ : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y ≠ 0 := self_mem_nhdsWithin
  obtain ⟨y, ⟨w, hw, huw⟩, ⟨t, ht, hut⟩, hy⟩ := (hW₁.and (hW₂.and h₀)).exists
  have hp : (ω * y) ^ n = y ^ n := by rw [mul_pow, hω.pow_eq_one, one_mul]
  have hsub : f w - f z = f t - f z := by
    exact hw.2.trans ((congrArg (C * ·) (by rw [huw, hut, hp])).trans ht.2.symm)
  have hw_t := hinj hw.1 ht.1 (sub_left_inj.mp hsub)
  have he : ω * y = 1 * y := by rw [← hut, ← huw, hw_t, one_mul]
  exact hωne (mul_right_cancel₀ hy he)
end NewmanParity
end P18

section P19
open UpperHalfPlane Set Topology
open scoped MatrixGroups
namespace NewmanParity
theorem sl₂z_properlyDiscontinuous : ProperlyDiscontinuousSMul SL(2, ℤ) ℍ := by
  let f := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)
  have hf : IsClosedEmbedding f := Int.isClosedEmbedding_coe_real.specialLinearGroup_map
  let : ProperSMul SL(2, ℤ) ℍ := properSMul_of_isClosedEmbedding f hf (fun _ _ ↦ rfl)
  exact properlyDiscontinuousSMul_iff_properSMul.mpr inferInstance
theorem continuous_lvlSixAtkinRepresentative (b c : Bool) :
    Continuous (lvlSixAtkinRepresentative b c : ℍ → ℍ) := by
  have h (p e : Bool) : Continuous (optionalAtkin p e : ℍ → ℍ) := by
    cases e
    · exact continuous_id
    · change Continuous (fun z : ℍ ↦ atkinLehnerMatrix p • z)
      exact continuous_const_smul _
  exact (h false b).comp (h true c)
instance lvlSix_continuousConstSMul : ContinuousConstSMul lvlSixProjectiveGroup ℍ where
  continuous_const_smul g := by
    change Continuous (g.val : ℍ → ℍ)
    obtain ⟨γ, b, c, hγ⟩ := lvlSixProjectiveGroup_normalForm g.property
    rw [hγ]
    simp only [Equiv.Perm.coe_mul]
    have h : Continuous (fun z : ℍ ↦ (γ : SL(2, ℤ)) • z) := by
      change Continuous (fun z : ℍ ↦ ((γ : SL(2, ℤ)) : SL(2, ℝ)) • z)
      exact continuous_const_smul _
    exact h.comp (continuous_lvlSixAtkinRepresentative b c)
instance lvlSix_properlyDiscontinuous : ProperlyDiscontinuousSMul lvlSixProjectiveGroup ℍ where
  finite_disjoint_inter_image := by
    intro K L hK hL
    let := sl₂z_properlyDiscontinuous
    let W (p : Bool × Bool) := lvlSixAtkinRepresentative p.1 p.2
    let S (p : Bool × Bool) : Set SL(2, ℤ) :=
      {g | ((g • ·) '' (W p '' K) ∩ L).Nonempty}
    let f (p : Bool × Bool) (g : SL(2, ℤ)) : Equiv.Perm ℍ := MulAction.toPerm g * W p
    have hS (p : Bool × Bool) : (S p).Finite :=
      finite_disjoint_inter_image (hK.image (continuous_lvlSixAtkinRepresentative p.1 p.2)) hL
    have hU : (⋃ p, f p '' S p).Finite := Set.finite_iUnion fun p ↦ (hS p).image (f p)
    refine (hU.preimage Subtype.val_injective.injOn).subset ?_
    intro g hg
    obtain ⟨γ, b, c, hγ⟩ := lvlSixProjectiveGroup_normalForm g.property
    change g.val ∈ ⋃ p, f p '' S p
    refine mem_iUnion.mpr ⟨(b, c), (γ : SL(2, ℤ)), ?_, ?_⟩
    · obtain ⟨_, ⟨z, hz, rfl⟩, hgz⟩ := hg
      change g.val z ∈ L at hgz
      rw [hγ, Equiv.Perm.mul_apply, lvlSixGammaPerm_apply] at hgz
      exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hgz⟩
    · exact (congrArg (· * W (b, c)) (lvlSixGammaPerm_eq_toPerm γ).symm).trans hγ.symm
abbrev LvlSixAnOrbit := Quotient (MulAction.orbitRel lvlSixProjectiveGroup ℍ)
end NewmanParity
end P19

section P20
open Complex Filter ModularGroup UpperHalfPlane
open scoped MatrixGroups Topology
namespace NewmanParity
theorem analyticAt_local_injOn {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hd : deriv f z ≠ 0) : ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ Set.InjOn f U := by
  have h := hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hd
  let e := h.toOpenPartialHomeomorph f
  exact ⟨e.source, e.open_source, h.mem_toOpenPartialHomeomorph_source, e.injOn⟩
noncomputable def normalizedCuspJ (q : ℂ) : ℂ :=
  lvlSixRegularAnalyticU q + 4 * q + 81 * q ^ 2 / lvlSixRegularAnalyticU q
noncomputable def reciprocalCuspJ (q : ℂ) : ℂ := q / normalizedCuspJ q
theorem normalizedCuspJ_zero : normalizedCuspJ 0 = 1 := by
  simp [normalizedCuspJ, lvlSixRegularAnalyticU, etaProductAnalytic]
theorem analyticAt_normalizedCuspJ : AnalyticAt ℂ normalizedCuspJ 0 := by
  have hA := analyticAt_lvlSixRegularAnalyticU
  have hA₀ : lvlSixRegularAnalyticU 0 ≠ 0 := by
    simp [lvlSixRegularAnalyticU, etaProductAnalytic]
  exact (hA.add (analyticAt_const.mul analyticAt_id)).add
    ((analyticAt_const.mul (analyticAt_id.pow 2)).div hA hA₀)
theorem analyticAt_reciprocalCuspJ : AnalyticAt ℂ reciprocalCuspJ 0 :=
  analyticAt_id.div analyticAt_normalizedCuspJ (by simp [normalizedCuspJ_zero])
theorem deriv_reciprocalCuspJ_zero : deriv reciprocalCuspJ 0 = 1 := by
  have hd := (hasDerivAt_id (0 : ℂ)).div analyticAt_normalizedCuspJ.differentiableAt.hasDerivAt
    (by simp [normalizedCuspJ_zero])
  change HasDerivAt reciprocalCuspJ _ 0 at hd
  simpa [normalizedCuspJ_zero] using hd.deriv
theorem reciprocalCuspJ_qParam (z : ℍ) :
    reciprocalCuspJ (Function.Periodic.qParam 1 (z : ℂ)) = (lvlSixAnalyticJ z)⁻¹ := by
  let q := Function.Periodic.qParam 1 (z : ℂ)
  have h : q * lvlSixAnalyticJ z = normalizedCuspJ q := qParam_mul_lvlSixAnalyticJ z
  change q / normalizedCuspJ q = _
  rw [← h, div_mul_eq_div_div, div_self (Function.Periodic.qParam_ne_zero (h := 1) _), one_div]
theorem exists_T_zpow_smul_of_qParam_eq {z w : ℍ}
    (h : Function.Periodic.qParam 1 (z : ℂ) = Function.Periodic.qParam 1 (w : ℂ)) :
    ∃ m : ℤ, T ^ m • z = w := by
  obtain ⟨a, ha⟩ := Function.Periodic.qParam_left_inv_mod_period one_ne_zero (z : ℂ)
  obtain ⟨b, hb⟩ := Function.Periodic.qParam_left_inv_mod_period one_ne_zero (w : ℂ)
  rw [h, hb, ofReal_one, mul_one, mul_one] at ha
  refine ⟨a - b, ?_⟩
  apply UpperHalfPlane.ext
  rw [coe_T_zpow_smul_eq, Int.cast_sub]
  linear_combination -ha
theorem lvlSixAnalyticJ_eq_of_high_mem_translation_orbit :
    ∃ Y : ℝ, ∀ {z w : ℍ}, Y < z.im → Y < w.im →
      lvlSixAnalyticJ z = lvlSixAnalyticJ w → ∃ m : ℤ, T ^ m • z = w := by
  obtain ⟨U, hU, h₀, hinj⟩ := analyticAt_local_injOn analyticAt_reciprocalCuspJ
    (by rw [deriv_reciprocalCuspJ_zero]; exact one_ne_zero)
  let q (z : ℍ) := Function.Periodic.qParam 1 (z : ℂ)
  have hq : ∀ᶠ z : ℍ in atImInfty, q z ∈ U :=
    qParam_tendsto_atImInfty one_pos (hU.mem_nhds h₀)
  rw [atImInfty, eventually_comap, eventually_atTop] at hq
  obtain ⟨Y, hY⟩ := hq
  refine ⟨Y, fun {z w} hz hw he ↦ exists_T_zpow_smul_of_qParam_eq ?_⟩
  apply hinj (hY z.im hz.le z rfl) (hY w.im hw.le w rfl)
  rw [reciprocalCuspJ_qParam, reciprocalCuspJ_qParam, he]
theorem lvlSixAnalyticJ_large_fiber_single_orbit :
    ∃ R : ℝ, ∀ {z w : ℍ}, R < ‖lvlSixAnalyticJ z‖ →
      lvlSixAnalyticJ z = lvlSixAnalyticJ w →
        ∃ g : lvlSixProjectiveGroup, g.val z = w := by
  obtain ⟨Y, hY⟩ := lvlSixAnalyticJ_eq_of_high_mem_translation_orbit
  obtain ⟨R, hR⟩ := exists_lvlSix_representative_high_of_norm_gt Y
  refine ⟨R, fun {z w} hz he ↦ ?_⟩
  obtain ⟨g, hg⟩ := hR z hz
  obtain ⟨k, hk⟩ := hR w (he ▸ hz)
  obtain ⟨m, hm⟩ := hY hg hk (by rw [lvlSixAnalyticJ_invariant g.property,
    lvlSixAnalyticJ_invariant k.property, he])
  let t := gammaSixProjective (gammaSixOfDvd T (by simp))
  have ht : (t ^ m).val = lvlSixGammaPerm (gammaSixOfDvd T (by simp) ^ m) := by
    change (_ : Equiv.Perm ℍ) ^ m = _
    rw [map_zpow]
    rfl
  refine ⟨k⁻¹ * t ^ m * g, ?_⟩
  change (k.val⁻¹ * (t ^ m).val * g.val) z = w
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht, lvlSixGammaPerm_apply]
  rw [show ((↑(gammaSixOfDvd T (by simp) ^ m) : SL(2, ℤ))) = T ^ m from rfl, hm]
  exact k.val.symm_apply_apply w
end NewmanParity
end P20

section P21
open Complex Filter ModularGroup UpperHalfPlane Set Topology
open scoped MatrixGroups Manifold
namespace NewmanParity
noncomputable abbrev lvlSixAnOrbitMk : ℍ → LvlSixAnOrbit :=
  Quotient.mk (MulAction.orbitRel lvlSixProjectiveGroup ℍ)
noncomputable def lvlSixAnOrbitJ : LvlSixAnOrbit → ℂ :=
  Quotient.lift lvlSixAnalyticJ (by
    intro z w h
    obtain ⟨g, hg⟩ := h
    change g.val w = z at hg
    rw [← hg, lvlSixAnalyticJ_invariant g.property])
@[simp] theorem lvlSixAnOrbitJ_mk (z : ℍ) :
    lvlSixAnOrbitJ (lvlSixAnOrbitMk z) = lvlSixAnalyticJ z := by rfl
theorem isOpenQuotientMap_lvlSixAnOrbitMk :
    IsOpenQuotientMap lvlSixAnOrbitMk :=
  MulAction.isOpenQuotientMap_quotientMk
theorem continuous_lvlSixAnOrbitJ : Continuous lvlSixAnOrbitJ := by
  apply isOpenQuotientMap_lvlSixAnOrbitMk.isQuotientMap.continuous_iff.mpr
  exact mdifferentiable_lvlSixAnalyticJ.continuous
theorem analyticOnNhd_lvlSixAnalyticJ :
    AnalyticOnNhd ℂ (lvlSixAnalyticJ ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_lvlSixAnalyticJ).analyticOnNhd
    isOpen_upperHalfPlaneSet
theorem lvlSixAnalyticJ_not_const : ¬ ∃ c : ℂ, ∀ z : ℍ, lvlSixAnalyticJ z = c := by
  rintro ⟨c, hc⟩
  have h := tendsto_norm_lvlSixAnalyticJ_cusp (1 : SL(2, ℤ))
  simp only [one_smul, hc] at h
  obtain ⟨z, hz⟩ := (tendsto_atTop.mp h (‖c‖ + 1)).exists
  linarith
theorem lvlSixAnalyticJ_chart_not_const :
    ¬ ∃ c : ℂ, ∀ w ∈ upperHalfPlaneSet, (lvlSixAnalyticJ ∘ ofComplex) w = c := by
  rintro ⟨c, hc⟩
  apply lvlSixAnalyticJ_not_const
  refine ⟨c, fun z ↦ ?_⟩
  simpa only [Function.comp_apply, ofComplex_apply] using hc (z : ℂ) z.coe_im_pos
theorem isOpenMap_lvlSixAnalyticJ : IsOpenMap lvlSixAnalyticJ := by
  have hpre : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
  have h := (analyticOnNhd_lvlSixAnalyticJ.is_constant_or_isOpen hpre).resolve_left
    lvlSixAnalyticJ_chart_not_const
  intro V hV
  have hV' := h (((↑) : ℍ → ℂ) '' V) (by rintro _ ⟨z, _, rfl⟩; exact z.coe_im_pos)
    (isOpenEmbedding_coe.isOpenMap V hV)
  simpa [image_image, Function.comp_def, ofComplex_apply] using hV'
theorem isOpenMap_lvlSixAnOrbitJ : IsOpenMap lvlSixAnOrbitJ := by
  intro V hV
  have h := isOpenMap_lvlSixAnalyticJ (lvlSixAnOrbitMk ⁻¹' V)
    (hV.preimage isOpenQuotientMap_lvlSixAnOrbitMk.continuous)
  have he : lvlSixAnalyticJ '' (lvlSixAnOrbitMk ⁻¹' V) = lvlSixAnOrbitJ '' V := by
    ext c
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨lvlSixAnOrbitMk z, hz, lvlSixAnOrbitJ_mk z⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := isOpenQuotientMap_lvlSixAnOrbitMk.surjective x
      exact ⟨z, hx, (lvlSixAnOrbitJ_mk z).symm⟩
  rwa [he] at h
theorem isProperMap_lvlSixAnOrbitJ : IsProperMap lvlSixAnOrbitJ := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_lvlSixAnOrbitJ, ?_⟩
  intro C hC
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn
    (continuous_id : Continuous (id : ℂ → ℂ)).continuousOn
  obtain ⟨K, hK, hrep⟩ := exists_isCompact_lvlSix_representatives_of_norm_le R
  apply (hK.image isOpenQuotientMap_lvlSixAnOrbitMk.continuous).of_isClosed_subset
    (hC.isClosed.preimage continuous_lvlSixAnOrbitJ)
  rintro ⟨z⟩ hz
  change lvlSixAnalyticJ z ∈ C at hz
  obtain ⟨g, hg⟩ := hrep z (hR _ hz)
  exact ⟨g.val z, hg, Quotient.sound (show MulAction.orbitRel lvlSixProjectiveGroup ℍ
    (g.val z) z from ⟨g, rfl⟩)⟩
noncomputable def lvlSixCriticalValues : Set ℂ :=
  lvlSixAnalyticJ '' {z : ℍ | deriv (lvlSixAnalyticJ ∘ ofComplex) (z : ℂ) = 0}
theorem not_chart_deriv_eqOn_zero :
    ¬ EqOn (deriv (lvlSixAnalyticJ ∘ ofComplex)) 0 upperHalfPlaneSet := by
  intro h
  exact lvlSixAnalyticJ_chart_not_const
    (isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected analyticOnNhd_lvlSixAnalyticJ.differentiableOn h)
theorem countable_lvlSixCriticalValues : lvlSixCriticalValues.Countable := by
  let f := deriv (lvlSixAnalyticJ ∘ ofComplex)
  let A : Set ℂ := {w | w ∈ upperHalfPlaneSet ∧ f w = 0}
  let B : Set ℂ := {w | f w = 0}
  have hf : AnalyticOnNhd ℂ f upperHalfPlaneSet :=
    fun w hw ↦ (analyticOnNhd_lvlSixAnalyticJ w hw).deriv
  have hB : Bᶜ ∈ codiscreteWithin upperHalfPlaneSet :=
    (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected (convex_halfSpace_im_gt 0).isPreconnected)
      |>.resolve_left not_chart_deriv_eqOn_zero
  have hA : IsDiscrete A := by
    simpa only [show A = upperHalfPlaneSet ∩ B from rfl, inter_comm] using
      isDiscrete_of_codiscreteWithin hB
  have hc : A.Countable := (HereditarilyLindelofSpace.isLindelof A).countable_of_isDiscrete hA
  have hp : (((↑) : ℍ → ℂ) ⁻¹' A).Countable := hc.preimage UpperHalfPlane.coe_injective
  have hi : {z : ℍ | f (z : ℂ) = 0}.Countable :=
    hp.mono fun z hz ↦ (show (z : ℂ) ∈ A from ⟨z.coe_im_pos, hz⟩)
  exact hi.image lvlSixAnalyticJ
theorem exists_lvlSixAnOrbitJ_injOn_of_not_critical (x : LvlSixAnOrbit)
    (hx : lvlSixAnOrbitJ x ∉ lvlSixCriticalValues) :
    ∃ U : Set LvlSixAnOrbit, IsOpen U ∧ x ∈ U ∧ Set.InjOn lvlSixAnOrbitJ U := by
  induction x using Quotient.inductionOn with
  | _ z =>
    have hz : deriv (lvlSixAnalyticJ ∘ ofComplex) (z : ℂ) ≠ 0 :=
      fun h ↦ hx ⟨z, h, rfl⟩
    obtain ⟨V, hV, hzV, hinj⟩ := analyticAt_local_injOn
      (analyticOnNhd_lvlSixAnalyticJ (z : ℂ) z.coe_im_pos) hz
    let W := ((↑) : ℍ → ℂ) ⁻¹' V
    refine ⟨lvlSixAnOrbitMk '' W,
      isOpenQuotientMap_lvlSixAnOrbitMk.isOpenMap _ (hV.preimage continuous_coe),
      mem_image_of_mem lvlSixAnOrbitMk (show z ∈ W from hzV), ?_⟩
    rintro _ ⟨w, hw, rfl⟩ _ ⟨t, ht, rfl⟩ he
    change lvlSixAnalyticJ w = lvlSixAnalyticJ t at he
    apply congrArg lvlSixAnOrbitMk
    apply UpperHalfPlane.coe_injective
    apply hinj hw ht
    simpa only [Function.comp_apply, ofComplex_apply] using he
end NewmanParity
end P21

section P22
open Complex Filter UpperHalfPlane Set Topology
open scoped MatrixGroups
namespace NewmanParity
def multipleOrbitValues : Set ℂ :=
  {c | ∃ x y : LvlSixAnOrbit, x ≠ y ∧
    lvlSixAnOrbitJ x = c ∧ lvlSixAnOrbitJ y = c}
theorem isOpen_multipleOrbitValues : IsOpen multipleOrbitValues := by
  apply isOpen_iff_mem_nhds.mpr
  intro c hc
  obtain ⟨x, y, hxy, hx, hy⟩ := hc
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hxy
  let W := (lvlSixAnOrbitJ '' U) ∩ (lvlSixAnOrbitJ '' V)
  have hW : IsOpen W := (isOpenMap_lvlSixAnOrbitJ _ hU).inter
    (isOpenMap_lvlSixAnOrbitJ _ hV)
  have hcW : c ∈ W := ⟨⟨x, hxU, hx⟩, ⟨y, hyV, hy⟩⟩
  apply mem_of_superset (hW.mem_nhds hcW)
  rintro w ⟨⟨x', hx', hfx'⟩, ⟨y', hy', hfy'⟩⟩
  exact ⟨x', y', fun h ↦ (Set.disjoint_left.mp hdisj hx') (h ▸ hy'), hfx', hfy'⟩
theorem mem_interior_singleOrbitValues {c : ℂ} (hc : c ∉ lvlSixCriticalValues)
    (h : c ∉ multipleOrbitValues) : c ∈ interior multipleOrbitValuesᶜ := by
  have hclosed := isProperMap_lvlSixAnOrbitJ.isClosedMap
  suffices ∃ U : Set LvlSixAnOrbit, IsOpen U ∧
      lvlSixAnOrbitJ ⁻¹' {c} ⊆ U ∧ Set.InjOn lvlSixAnOrbitJ U by
    obtain ⟨U, hU, hsub, hinj⟩ := this
    let V := (lvlSixAnOrbitJ '' Uᶜ)ᶜ
    have hV : IsOpen V := (hclosed _ hU.isClosed_compl).isOpen_compl
    have hcV : c ∈ V := by
      rintro ⟨x, hx, rfl⟩
      exact hx (hsub rfl)
    apply mem_interior.mpr ⟨V, ?_, hV, hcV⟩
    rintro d hd ⟨x, y, hxy, hx, hy⟩
    have hxU : x ∈ U := by
      by_contra hxU
      exact hd ⟨x, hxU, hx⟩
    have hyU : y ∈ U := by
      by_contra hyU
      exact hd ⟨y, hyU, hy⟩
    exact hxy (hinj hxU hyU (hx.trans hy.symm))
  by_cases hr : ∃ x, lvlSixAnOrbitJ x = c
  · obtain ⟨x, hx⟩ := hr
    have hx' : lvlSixAnOrbitJ x ∉ lvlSixCriticalValues := hx.symm ▸ hc
    obtain ⟨U, hU, hm, hi⟩ := exists_lvlSixAnOrbitJ_injOn_of_not_critical x hx'
    refine ⟨U, hU, fun y hy ↦ ?_, hi⟩
    have hxy : x = y := Classical.not_not.mp (fun hxy ↦ h ⟨x, y, hxy, hx, hy⟩)
    exact hxy ▸ hm
  · exact ⟨∅, isOpen_empty, fun x hx ↦ (hr ⟨x, hx⟩).elim, Set.injOn_empty _⟩
theorem singleOrbit_of_large_value : ∃ R : ℝ, ∀ c, R < ‖c‖ → c ∉ multipleOrbitValues := by
  obtain ⟨R, hR⟩ := lvlSixAnalyticJ_large_fiber_single_orbit
  refine ⟨R, fun c hc ↦ ?_⟩
  rintro ⟨⟨z⟩, ⟨w⟩, hne, hz, hw⟩
  change lvlSixAnOrbitJ (lvlSixAnOrbitMk z) = c at hz
  change lvlSixAnOrbitJ (lvlSixAnOrbitMk w) = c at hw
  rw [lvlSixAnOrbitJ_mk] at hz hw
  obtain ⟨g, hg⟩ := hR (hz.symm ▸ hc) (hz.trans hw.symm)
  exact hne (Quotient.sound (show MulAction.orbitRel lvlSixProjectiveGroup ℍ w z
    from ⟨g, hg⟩)).symm
theorem one_lt_complex_rank : 1 < Module.rank ℝ ℂ := by
  rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
  norm_num
theorem isEmpty_multipleOrbitValues : multipleOrbitValues = ∅ := by
  let D := lvlSixCriticalValuesᶜ
  have hPath : IsPathConnected D :=
    countable_lvlSixCriticalValues.isPathConnected_compl_of_one_lt_rank one_lt_complex_rank
  have hD : IsPreconnected D := hPath.isConnected.isPreconnected
  have hDense : Dense D := countable_lvlSixCriticalValues.dense_compl ℝ
  obtain ⟨R, hR⟩ := singleOrbit_of_large_value
  let V := {c : ℂ | R < ‖c‖}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_norm
  have hVne : V.Nonempty := by
    refine ⟨(↑(max R 0 + 1) : ℂ), ?_⟩
    change R < ‖(↑(max R 0 + 1) : ℂ)‖
    rw [norm_real, Real.norm_of_nonneg (by positivity)]
    exact (le_max_left _ _).trans_lt (by linarith)
  obtain ⟨c, hcV, hcD⟩ := hDense.inter_open_nonempty V hV hVne
  let U := interior multipleOrbitValuesᶜ
  have hcover : D ⊆ multipleOrbitValues ∪ U := by
    intro d hd
    by_cases hm : d ∈ multipleOrbitValues
    · exact Or.inl hm
    · exact Or.inr (mem_interior_singleOrbitValues hd hm)
  have hdisj : Disjoint multipleOrbitValues U :=
    disjoint_compl_right.mono_right interior_subset
  have hsub : D ⊆ U := hD.subset_right_of_subset_union isOpen_multipleOrbitValues
    isOpen_interior hdisj hcover ⟨c, hcD, mem_interior_singleOrbitValues hcD (hR _ hcV)⟩
  rw [eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨e, he, heD⟩ := hDense.inter_open_nonempty multipleOrbitValues isOpen_multipleOrbitValues
    ⟨d, hd⟩
  exact (Set.disjoint_left.mp hdisj he) (hsub heD)
theorem injective_lvlSixAnOrbitJ : Function.Injective lvlSixAnOrbitJ := by
  intro x y h
  by_contra hne
  have hm : lvlSixAnOrbitJ x ∈ multipleOrbitValues := ⟨x, y, hne, rfl, h.symm⟩
  rwa [isEmpty_multipleOrbitValues] at hm
theorem lvlSixAnalyticJ_eq_iff_projective (z w : ℍ) :
    lvlSixAnalyticJ z = lvlSixAnalyticJ w ↔
      ∃ g : lvlSixProjectiveGroup, g.val z = w := by
  constructor
  · intro h
    have h' : lvlSixAnOrbitMk w = lvlSixAnOrbitMk z :=
      injective_lvlSixAnOrbitJ (by simpa only [lvlSixAnOrbitJ_mk] using h.symm)
    exact Quotient.exact h'
  · rintro ⟨g, hg⟩
    rw [← hg, lvlSixAnalyticJ_invariant g.property]
end NewmanParity
end P22

section P23
namespace NewmanParity
open UpperHalfPlane
def lvlSixFormEight : LvlSixCMForm 8 :=
  ⟨⟨6, -4, 1, by decide, by decide⟩, by decide⟩
end NewmanParity
end P23

section P24
open UpperHalfPlane ModularGroup
open scoped MatrixGroups
namespace NewmanParity
theorem zmod_two_trace_obstruction : ∀ (a d : ZMod 2),
    a * d = 1 → a + d = 0 := by decide
theorem zmod_three_trace_obstruction : ∀ (a d : ZMod 3),
    a * d = 1 → a + d ≠ 0 := by decide
theorem lvlSixGammaVal_eq_one_or_neg_of_fix (g : CongruenceSubgroup.Gamma0 6) (z : ℍ)
    (hg : lvlSixGammaPerm g z = z) : (g : SL(2, ℤ)) = 1 ∨ (g : SL(2, ℤ)) = -1 := by
  rw [lvlSixGammaPerm_apply] at hg
  let A : SL(2, ℤ) := g
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  have hdet : a * d - b * c = 1 := by simpa only [Matrix.det_fin_two] using A.det_coe
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)
  change c = 6 * k at hk
  have hfix := congrArg (fun w : ℍ ↦ (w : ℂ)) hg
  rw [coe_specialLinearGroup_apply] at hfix
  have hfix' : ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) = z := by
    simpa [a, b, c, d, A] using hfix
  have hden : (c : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := denom_ne_zero A z
  have hq : (c : ℂ) * (z : ℂ) ^ 2 + ((d : ℂ) - (a : ℂ)) * (z : ℂ) - (b : ℂ) = 0 := by
    linear_combination -(div_eq_iff hden).mp hfix'
  have hi : (2 * (c : ℝ) * z.re + (d : ℝ) - (a : ℝ)) * z.im = 0 := by
    have h := congrArg Complex.im hq
    simp [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.sub_im] at h
    linear_combination h
  have hi' := (mul_eq_zero.mp hi).resolve_right z.im_pos.ne'
  have hr : (c : ℝ) * (z.re ^ 2 - z.im ^ 2) + ((d : ℝ) - (a : ℝ)) * z.re - (b : ℝ) = 0 := by
    have h := congrArg Complex.re hq
    simp [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.sub_re] at h
    linear_combination h
  by_cases hc : c = 0
  · have hdaR : (d : ℝ) = (a : ℝ) := by simp [hc] at hi'; linarith
    have hda : d = a := by exact_mod_cast hdaR
    have hbR : (b : ℝ) = 0 := by simpa [hc, hda] using hr
    have hb : b = 0 := by exact_mod_cast hbR
    have ha : a ^ 2 = 1 := by simpa [hc, hda, pow_two] using hdet
    have hm : (A : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    change A = 1 ∨ A = -1
    rcases sq_eq_one_iff.mp ha with h | h
    · left
      apply Subtype.ext
      rw [hm, hda, h, hb, hc]
      decide
    · right
      apply Subtype.ext
      rw [hm, hda, h, hb, hc]
      decide
  · exfalso
    have hdetR : (a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ) = 1 := by exact_mod_cast hdet
    have hdisc : ((a : ℝ) + (d : ℝ)) ^ 2 - 4 = -4 * (c : ℝ) ^ 2 * z.im ^ 2 := by
      linear_combination -4 * (c : ℝ) * hr + 4 * hdetR +
        (2 * (c : ℝ) * z.re + (d : ℝ) - (a : ℝ)) * hi'
    have hneg : 0 < (c : ℝ) ^ 2 * z.im ^ 2 :=
      mul_pos (sq_pos_of_ne_zero (by exact_mod_cast hc)) (sq_pos_of_ne_zero z.im_pos.ne')
    have hsmallR : ((a : ℝ) + (d : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by linarith
    have hsmallZ : (a + d) ^ 2 < (2 : ℤ) ^ 2 := by exact_mod_cast hsmallR
    have hsmall := sq_lt_sq.mp hsmallZ
    rw [abs_of_nonneg (by decide : (0 : ℤ) ≤ 2), abs_lt] at hsmall
    have h₂ : (c : ZMod 2) = 0 := by
      rw [hk, Int.cast_mul, show ((6 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
    have h₃ : (c : ZMod 3) = 0 := by
      rw [hk, Int.cast_mul, show ((6 : ℤ) : ZMod 3) = 0 by decide, zero_mul]
    have hdet₂ : (a : ZMod 2) * (d : ZMod 2) = 1 := by
      simpa [h₂] using congrArg (Int.castRingHom (ZMod 2)) hdet
    have hdet₃ : (a : ZMod 3) * (d : ZMod 3) = 1 := by
      simpa [h₃] using congrArg (Int.castRingHom (ZMod 3)) hdet
    have ht₂ : ((a + d : ℤ) : ZMod 2) = 0 := by
      push_cast
      exact zmod_two_trace_obstruction _ _ hdet₂
    have ht₃ : ((a + d : ℤ) : ZMod 3) ≠ 0 := by
      push_cast
      exact zmod_three_trace_obstruction _ _ hdet₃
    rcases (show a + d = -1 ∨ a + d = 0 ∨ a + d = 1 by omega) with h | h | h
    · rw [h] at ht₂
      exact (by decide : ((-1 : ℤ) : ZMod 2) ≠ 0) ht₂
    · exact ht₃ (by rw [h]; norm_num)
    · rw [h] at ht₂
      exact (by decide : ((1 : ℤ) : ZMod 2) ≠ 0) ht₂
theorem lvlSixGammaPerm_eq_one_of_fix (g : CongruenceSubgroup.Gamma0 6) (z : ℍ)
    (hg : lvlSixGammaPerm g z = z) : lvlSixGammaPerm g = 1 := by
  apply Equiv.ext
  intro w
  rw [lvlSixGammaPerm_apply, Equiv.Perm.one_apply]
  rcases lvlSixGammaVal_eq_one_or_neg_of_fix g z hg with h | h <;> simp [h]
theorem card_lvlSixOrdinaryCMStabilizer {d : ℕ} (hd : 0 < d) (Q : LvlSixCMForm d) :
    Nat.card (lvlSixOrdinaryCMStabilizer hd Q) = 1 := by
  have hone (g : lvlSixOrdinaryCMStabilizer hd Q) : g = 1 := by
    obtain ⟨γ, hγ⟩ := (mem_lvlSixOrdinaryProjectiveGroup_iff _).mp g.val.property
    have hfix := (mem_lvlSixOrdinaryCMStabilizer_iff hd Q g.val).mp g.property
    rw [← hγ] at hfix
    exact Subtype.ext (Subtype.ext (hγ.symm.trans (lvlSixGammaPerm_eq_one_of_fix γ _ hfix)))
  have : Subsingleton (lvlSixOrdinaryCMStabilizer hd Q) :=
    ⟨fun g h ↦ (hone g).trans (hone h).symm⟩
  exact Nat.card_unique
theorem card_lvlSixCMStabilizer_split {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (Q : LvlSixCMForm d) : Nat.card (lvlSixCMStabilizer hd Q) = 1 := by
  rw [← card_lvlSixOrdinaryCMStabilizer_eq_extended hd hD, card_lvlSixOrdinaryCMStabilizer]
def reduceTwelve : ZMod 24 →+* ZMod 12 :=
  ZMod.castHom (show 12 ∣ 24 by decide) (ZMod 12)
end NewmanParity
end P24

section P25
open Complex UpperHalfPlane Filter
open scoped MatrixGroups Topology Manifold
namespace NewmanParity
variable {n : ℕ} {r : ℤ} {β : ZMod 12}
noncomputable def LvlSixEllipticMatrix.complexMobius
    (M : LvlSixEllipticMatrix n r β) (z : ℂ) : ℂ :=
  ((M.matrix 0 0 : ℂ) * z + (M.matrix 0 1 : ℂ)) /
    ((M.matrix 1 0 : ℂ) * z + (M.matrix 1 1 : ℂ))
theorem matrix_denom_im (M : LvlSixEllipticMatrix n r β) (z : ℍ) :
    0 < (((M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ))).im := by
  have hc : (0 : ℝ) < M.matrix 1 0 := by exact_mod_cast M.lowerLeft_pos
  simpa only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero]
    using mul_pos hc z.coe_im_pos
theorem LvlSixEllipticMatrix.complexMobius_eq_smul (hn : 0 < n)
    (M : LvlSixEllipticMatrix n r β) (z : ℍ) :
    M.complexMobius (z : ℂ) = (M.realMatrix hn • z : ℍ) := by
  rw [coe_smul_of_det_pos (M.realMatrix_det_pos hn)]
  change ((M.matrix 0 0 : ℂ) * (z : ℂ) + (M.matrix 0 1 : ℂ)) /
      ((M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ)) =
    (((M.matrix 0 0 : ℝ) : ℂ) * (z : ℂ) + ((M.matrix 0 1 : ℝ) : ℂ)) /
      (((M.matrix 1 0 : ℝ) : ℂ) * (z : ℂ) + ((M.matrix 1 1 : ℝ) : ℂ))
  push_cast
  rfl
theorem LvlSixEllipticMatrix.hasDerivAt_complexMobius (M : LvlSixEllipticMatrix n r β)
    (z : ℍ) : HasDerivAt M.complexMobius
      ((n : ℂ) / ((M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ)) ^ 2) (z : ℂ) := by
  let a : ℂ := M.matrix 0 0
  let b : ℂ := M.matrix 0 1
  let c : ℂ := M.matrix 1 0
  let d : ℂ := M.matrix 1 1
  let w : ℂ := z
  have hD : c * w + d ≠ 0 := by
    intro h
    have hIm := congrArg Complex.im h
    rw [zero_im] at hIm
    exact (matrix_denom_im M z).ne' hIm
  have ha := ((hasDerivAt_id w).const_mul a).add_const b
  have hc := ((hasDerivAt_id w).const_mul c).add_const d
  have h := ha.div hc hD
  have hdet : a * d - b * c = (n : ℂ) := by
    have hdet := M.determinant
    rw [Matrix.det_fin_two] at hdet
    dsimp only [a, b, c, d]
    exact_mod_cast hdet
  have heq : (a * 1 * (c * w + d) - (a * w + b) * (c * 1)) / (c * w + d) ^ 2 =
      (n : ℂ) / (c * w + d) ^ 2 := by
    congr 1
    linear_combination hdet
  change HasDerivAt M.complexMobius _ w at h
  simp only [id_eq] at h
  rw [heq] at h
  exact h
theorem LvlSixEllipticMatrix.mobius_deriv_ne_one (hn : 0 < n)
    (M : LvlSixEllipticMatrix n r β) (z : ℍ) :
    (n : ℂ) / ((M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ)) ^ 2 ≠ 1 := by
  let D := (M.matrix 1 0 : ℂ) * (z : ℂ) + (M.matrix 1 1 : ℂ)
  have hIm : 0 < D.im := matrix_denom_im M z
  have hD : D ≠ 0 := fun h ↦ hIm.ne' (by rw [h]; exact zero_im)
  intro h
  change (n : ℂ) / D ^ 2 = 1 at h
  have hsq : (n : ℂ) = D ^ 2 := by
    simpa only [one_mul] using (div_eq_iff (pow_ne_zero _ hD)).mp h
  have him := congrArg Complex.im hsq
  simp only [natCast_im, pow_two, mul_im] at him
  have hre : D.re = 0 := by nlinarith only [him, hIm]
  have hr := congrArg Complex.re hsq
  simp only [natCast_re, pow_two, mul_re, hre, zero_mul, zero_sub] at hr
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith only [hr, hn', sq_nonneg D.im]
end NewmanParity
end P25

section P26
open Complex Filter UpperHalfPlane Set Topology
open scoped MatrixGroups
namespace NewmanParity
end NewmanParity
end P26

section P27
open Matrix UpperHalfPlane
open scoped MatrixGroups BigOperators
namespace NewmanParity
noncomputable def lvlSixDeterminantDiagonalFactor {n : ℕ} (hn : 0 < n)
    (c : LvlSixDeterminantCoset n) (z : ℍ) : ℂ :=
  Quotient.liftOn c (fun M : LvlSixDeterminantMatrix n ↦
    lvlSixAnalyticJ z - lvlSixAnalyticJ (M.realMatrix hn • z)) (by
    rintro M N ⟨g, hg⟩
    change g • N = M at hg
    rw [← hg, N.realMatrix_smul_smul hn g z, ← lvlSixGammaPerm_apply,
      lvlSixAnalyticJ_invariant (lvlSixGammaPerm_mem g)])
@[simp] theorem lvlSixDeterminantDiagonalFactor_mk {n : ℕ} (hn : 0 < n)
    (M : LvlSixDeterminantMatrix n) (z : ℍ) :
    lvlSixDeterminantDiagonalFactor hn (Quotient.mk _ M) z =
      lvlSixAnalyticJ z - lvlSixAnalyticJ (M.realMatrix hn • z) := rfl
theorem lvlSixDeterminantDiagonalFactor_out {n : ℕ} (hn : 0 < n)
    (c : LvlSixDeterminantCoset n) (z : ℍ) :
    lvlSixDeterminantDiagonalFactor hn c z = lvlSixAnalyticJ z -
      lvlSixAnalyticJ ((Quotient.out c).realMatrix hn • z) := by
  conv_lhs => rw [← Quotient.out_eq c]
  rfl
abbrev LvlSixMovingDeterminantCoset {n : ℕ} (hn : 0 < n) :=
  {c : LvlSixDeterminantCoset n // lvlSixDeterminantDiagonalFactor hn c ≠ 0}
noncomputable def lvlSixDeterminantDiagonalProduct {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ := by
  classical
  let : Finite (LvlSixDeterminantCoset n) := finite_lvlSixDeterminantCoset hn
  let : Fintype (LvlSixMovingDeterminantCoset hn) := Fintype.ofFinite _
  exact ∏ c : LvlSixMovingDeterminantCoset hn, lvlSixDeterminantDiagonalFactor hn c.val z
abbrev LvlSixDiagonalFixedWitness {n : ℕ} (hn : 0 < n)
    (M : LvlSixDeterminantMatrix n) (z : ℍ) :=
  {g : lvlSixProjectiveGroup // g.val (M.realMatrix hn • z) = z}
theorem lvlSixDeterminantDiagonalFactor_mk_eq_zero_iff {n : ℕ} (hn : 0 < n)
    (M : LvlSixDeterminantMatrix n) (z : ℍ) :
    lvlSixDeterminantDiagonalFactor hn (Quotient.mk _ M) z = 0 ↔
      Nonempty (LvlSixDiagonalFixedWitness hn M z) := by
  rw [lvlSixDeterminantDiagonalFactor_mk, sub_eq_zero, eq_comm,
    lvlSixAnalyticJ_eq_iff_projective]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨⟨g, hg⟩⟩, fun ⟨⟨g, hg⟩⟩ ↦ ⟨g, hg⟩⟩
noncomputable def lvlSixDiagonalFixedWitnessEquivStabilizer {n : ℕ} (hn : 0 < n)
    (M : LvlSixDeterminantMatrix n) (z : ℍ) (g₀ : LvlSixDiagonalFixedWitness hn M z) :
    LvlSixDiagonalFixedWitness hn M z ≃ MulAction.stabilizer lvlSixProjectiveGroup z where
  toFun g := ⟨g.val * g₀.val⁻¹, by
    change (g.val * g₀.val⁻¹).val z = z
    calc
      _ = ((g.val * g₀.val⁻¹) * g₀.val).val (M.realMatrix hn • z) :=
        congrArg (g.val * g₀.val⁻¹).val g₀.property.symm
      _ = z := by rw [inv_mul_cancel_right]; exact g.property⟩
  invFun h := ⟨h.val * g₀.val, by
    change h.val.val (g₀.val.val (M.realMatrix hn • z)) = z
    rw [g₀.property]
    exact h.property⟩
  left_inv g := Subtype.ext (inv_mul_cancel_right ..)
  right_inv h := Subtype.ext (mul_inv_cancel_right ..)
theorem finite_lvlSixDiagonalFixedWitness {n : ℕ} (hn : 0 < n)
    (M : LvlSixDeterminantMatrix n) (z : ℍ) : Finite (LvlSixDiagonalFixedWitness hn M z) := by
  classical
  by_cases h : Nonempty (LvlSixDiagonalFixedWitness hn M z)
  · obtain ⟨g⟩ := h
    have hs : Set.Finite {γ : lvlSixProjectiveGroup | (γ • ·) '' {z} ∩ {z} |>.Nonempty} :=
      finite_disjoint_inter_image (isCompact_singleton (x := z)) (isCompact_singleton (x := z))
    let : Finite {γ : lvlSixProjectiveGroup // ((γ • ·) '' {z} ∩ {z}).Nonempty} := hs
    let f (k : MulAction.stabilizer lvlSixProjectiveGroup z) :
        {γ : lvlSixProjectiveGroup // ((γ • ·) '' {z} ∩ {z}).Nonempty} :=
      ⟨k.val, ⟨z, ⟨z, Set.mem_singleton z, k.property⟩, Set.mem_singleton z⟩⟩
    have : Finite (MulAction.stabilizer lvlSixProjectiveGroup z) :=
      Finite.of_injective f (fun _ _ he ↦ Subtype.ext (congrArg (fun x ↦ x.val) he))
    exact Finite.of_injective _ (lvlSixDiagonalFixedWitnessEquivStabilizer hn M z g).injective
  · have := not_nonempty_iff.mp h
    infer_instance
end NewmanParity
end P27

section P28
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
def LvlSixDeterminantMatrix.mul {n m : ℕ}
    (A : LvlSixDeterminantMatrix n) (B : LvlSixDeterminantMatrix m) :
    LvlSixDeterminantMatrix (n * m) := by
  refine ⟨A.matrix * B.matrix, ?_, ?_⟩
  · rw [Matrix.det_mul, A.determinant, B.determinant, Nat.cast_mul]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left A.level _) (dvd_mul_of_dvd_right B.level _)
theorem LvlSixDeterminantMatrix.realMatrix_mul_smul {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : LvlSixDeterminantMatrix n) (B : LvlSixDeterminantMatrix m) (z : ℍ) :
    (A.mul B).realMatrix (Nat.mul_pos hn hm) • z = A.realMatrix hn • (B.realMatrix hm • z) := by
  rw [← mul_smul]
  congr 1
  apply Units.ext
  change (Int.castRingHom ℝ).mapMatrix (A.matrix * B.matrix) =
    (Int.castRingHom ℝ).mapMatrix A.matrix * (Int.castRingHom ℝ).mapMatrix B.matrix
  exact map_mul _ _ _
def lvlSixAtkinDegree (atTwo atThree : Bool) : ℕ :=
  (if atTwo then 2 else 1) * (if atThree then 3 else 1)
theorem lvlSixAtkinDegree_pos (b c : Bool) : 0 < lvlSixAtkinDegree b c := by
  cases b <;> cases c <;> decide
theorem lvlSixAtkinDegree_dvd_six (b c : Bool) : (lvlSixAtkinDegree b c : ℤ) ∣ 6 := by
  cases b <;> cases c <;> decide
def lvlSixAtkinIntegral (b c : Bool) :
    LvlSixDeterminantMatrix (lvlSixAtkinDegree b c) := by
  cases b <;> cases c
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨!![3, -2; 6, -3], by decide, by decide⟩
  · exact ⟨!![2, -1; 6, -2], by decide, by decide⟩
  · exact ⟨!![0, -1; 6, -6], by decide, by decide⟩
theorem lvlSixAtkinIntegral_diag_dvd (b c : Bool) (i : Fin 2) :
    (lvlSixAtkinDegree b c : ℤ) ∣ (lvlSixAtkinIntegral b c).matrix i i := by
  cases b <;> cases c <;> fin_cases i <;> decide
theorem degreeTwo_realMatrix :
    (lvlSixAtkinIntegral true false).realMatrix (lvlSixAtkinDegree_pos true false) =
      lvlSixW₂Matrix := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [lvlSixAtkinIntegral,
    LvlSixDeterminantMatrix.realMatrix, lvlSixW₂Matrix]
theorem degreeThree_realMatrix :
    (lvlSixAtkinIntegral false true).realMatrix (lvlSixAtkinDegree_pos false true) =
      lvlSixW₃Matrix := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [lvlSixAtkinIntegral,
    LvlSixDeterminantMatrix.realMatrix, lvlSixW₃Matrix]
theorem lvlSixAtkinIntegral_realMatrix_smul (b c : Bool) (z : ℍ) :
    (lvlSixAtkinIntegral b c).realMatrix (lvlSixAtkinDegree_pos b c) • z =
      lvlSixAtkinRepresentative b c z := by
  cases b <;> cases c
  · rw [lvlSixAtkinRepresentative_zero, Equiv.Perm.one_apply]
    have h : (lvlSixAtkinIntegral false false).realMatrix
        (lvlSixAtkinDegree_pos false false) = 1 := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [LvlSixDeterminantMatrix.realMatrix,
        lvlSixAtkinIntegral, Matrix.one_apply]
    rw [h, one_smul]
  · rw [degreeThree_realMatrix]
    rfl
  · rw [degreeTwo_realMatrix]
    rfl
  · have h : (lvlSixAtkinIntegral true true).realMatrix
        (lvlSixAtkinDegree_pos true true) = lvlSixW₂Matrix * lvlSixW₃Matrix := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [LvlSixDeterminantMatrix.realMatrix,
        lvlSixAtkinIntegral, lvlSixW₂Matrix, lvlSixW₃Matrix,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h, mul_smul]
    rfl
theorem lvlSixAtkinTwist_diag_dvd {n : ℕ} (M : LvlSixDeterminantMatrix n)
    (g : CongruenceSubgroup.Gamma0 6) (b c : Bool) (i : Fin 2) :
    (lvlSixAtkinDegree b c : ℤ) ∣ (g • ((lvlSixAtkinIntegral b c).mul M)).matrix i i := by
  let W := lvlSixAtkinIntegral b c
  let e := (lvlSixAtkinDegree b c : ℤ)
  have hG : e ∣ (g : SL(2, ℤ)) 1 0 := (lvlSixAtkinDegree_dvd_six b c).trans
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp g.property))
  have hM : e ∣ M.matrix 1 0 := (lvlSixAtkinDegree_dvd_six b c).trans M.level
  have hW : e ∣ W.matrix 1 0 := (lvlSixAtkinDegree_dvd_six b c).trans W.level
  have h₀ : e ∣ W.matrix 0 0 := lvlSixAtkinIntegral_diag_dvd b c 0
  have h₁ : e ∣ W.matrix 1 1 := lvlSixAtkinIntegral_diag_dvd b c 1
  rw [LvlSixDeterminantMatrix.smul_matrix]
  change e ∣ ((g.val : Matrix (Fin 2) (Fin 2) ℤ) * (W.matrix * M.matrix)) i i
  fin_cases i <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
  · exact dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_left h₀ _)
      (dvd_mul_of_dvd_right hM _)) _) (dvd_mul_of_dvd_right
        (dvd_add (dvd_mul_of_dvd_left hW _) (dvd_mul_of_dvd_right hM _)) _)
  · exact dvd_add (dvd_mul_of_dvd_left hG _) (dvd_mul_of_dvd_right
      (dvd_add (dvd_mul_of_dvd_left hW _) (dvd_mul_of_dvd_left h₁ _)) _)
theorem lvlSixAtkinIntegral_exists_mul {n : ℕ} (b c : Bool)
    (A : LvlSixDeterminantMatrix (lvlSixAtkinDegree b c * n))
    (hA : ∀ i : Fin 2, (lvlSixAtkinDegree b c : ℤ) ∣ A.matrix i i) :
    ∃ M : LvlSixDeterminantMatrix n, (lvlSixAtkinIntegral b c).mul M = A := by
  classical
  let W := lvlSixAtkinIntegral b c
  let e : ℤ := (lvlSixAtkinDegree b c : ℤ)
  have he : e ≠ 0 := by
    change ((lvlSixAtkinDegree b c : ℕ) : ℤ) ≠ 0
    exact_mod_cast (lvlSixAtkinDegree_pos b c).ne'
  have ha₀ : e ∣ A.matrix 0 0 := hA 0
  have ha₁ : e ∣ A.matrix 1 1 := hA 1
  have ha₂ : e ∣ A.matrix 1 0 := (lvlSixAtkinDegree_dvd_six b c).trans A.level
  have hw₀ : e ∣ W.matrix 0 0 := lvlSixAtkinIntegral_diag_dvd b c 0
  have hw₁ : e ∣ W.matrix 1 1 := lvlSixAtkinIntegral_diag_dvd b c 1
  have hw₂ : e ∣ W.matrix 1 0 := (lvlSixAtkinDegree_dvd_six b c).trans W.level
  have hm (i j : Fin 2) : e ∣ (W.matrix.adjugate * A.matrix) i j := by
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
    · exact dvd_add (dvd_mul_of_dvd_left hw₁ _) (dvd_mul_of_dvd_right ha₂ _)
    · exact dvd_add (dvd_mul_of_dvd_left hw₁ _) (dvd_mul_of_dvd_right ha₁ _)
    · exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr hw₂) _) (dvd_mul_of_dvd_left hw₀ _)
    · exact dvd_add (dvd_mul_of_dvd_left (dvd_neg.mpr hw₂) _) (dvd_mul_of_dvd_left hw₀ _)
  choose C hC using hm
  let D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of C
  have hD : W.matrix.adjugate * A.matrix = e • D := by
    ext i j
    exact hC i j
  have hWD : W.matrix * D = A.matrix := by
    have hh : e • (W.matrix * D) = e • A.matrix := by
      rw [← Matrix.mul_smul, ← hD, ← Matrix.mul_assoc, Matrix.mul_adjugate,
        W.determinant, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    exact mul_left_cancel₀ he (congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X i j) hh)
  have hd : D.det = n := by
    have h := congrArg Matrix.det hWD
    rw [Matrix.det_mul, W.determinant, A.determinant, Nat.cast_mul] at h
    exact mul_left_cancel₀ he h
  have hl : (6 : ℤ) ∣ D 1 0 := by
    have hk : e * 6 ∣ (W.matrix.adjugate * A.matrix) 1 0 := by
      obtain ⟨a, ha⟩ := ha₀
      obtain ⟨v, hv⟩ := W.level
      obtain ⟨w, hw⟩ := hw₀
      obtain ⟨u, hu⟩ := A.level
      use -v * a + w * u
      rw [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      change -W.matrix 1 0 * A.matrix 0 0 + W.matrix 0 0 * A.matrix 1 0 = _
      rw [ha, hv, hw, hu]
      ring
    obtain ⟨k, hk⟩ := hk
    rw [hD] at hk
    change e * D 1 0 = e * 6 * k at hk
    exact ⟨k, mul_left_cancel₀ he (by simpa only [mul_assoc] using hk)⟩
  exact ⟨⟨D, hd, hl⟩, LvlSixDeterminantMatrix.ext hWD⟩
end NewmanParity
end P28

section P29
open Matrix UpperHalfPlane
open scoped MatrixGroups BigOperators
namespace NewmanParity
def gammaDeterminantOne (g : CongruenceSubgroup.Gamma0 6) :
    LvlSixDeterminantMatrix 1 :=
  ⟨g.val, g.val.det_coe, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)⟩
def determinantOneGamma (A : LvlSixDeterminantMatrix 1) : CongruenceSubgroup.Gamma0 6 :=
  ⟨⟨A.matrix, A.determinant⟩, CongruenceSubgroup.Gamma0_mem.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr A.level)⟩
def gammaRightMultiply {n : ℕ} (g : CongruenceSubgroup.Gamma0 6)
    (M : LvlSixDeterminantMatrix n) : LvlSixDeterminantMatrix n :=
  ⟨(M.mul (gammaDeterminantOne g)).matrix,
    by simpa only [mul_one] using (M.mul (gammaDeterminantOne g)).determinant,
    (M.mul (gammaDeterminantOne g)).level⟩
theorem gammaRightMultiply_smul {n : ℕ} (g h : CongruenceSubgroup.Gamma0 6)
    (M : LvlSixDeterminantMatrix n) :
    gammaRightMultiply g (h • M) = h • gammaRightMultiply g M := by
  apply LvlSixDeterminantMatrix.ext
  simp only [gammaRightMultiply, LvlSixDeterminantMatrix.smul_matrix,
    LvlSixDeterminantMatrix.mul, gammaDeterminantOne]
  exact Matrix.mul_assoc _ _ _
theorem gammaRightMultiply_inverse {n : ℕ} (g : CongruenceSubgroup.Gamma0 6)
    (M : LvlSixDeterminantMatrix n) : gammaRightMultiply g⁻¹ (gammaRightMultiply g M) = M := by
  apply LvlSixDeterminantMatrix.ext
  change M.matrix * (g.val : Matrix (Fin 2) (Fin 2) ℤ) *
    ((g.val⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = M.matrix
  rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
def gammaCosetRightEquiv {n : ℕ} (g : CongruenceSubgroup.Gamma0 6) :
    LvlSixDeterminantCoset n ≃ LvlSixDeterminantCoset n := by
  let f (g : CongruenceSubgroup.Gamma0 6) : LvlSixDeterminantCoset n →
      LvlSixDeterminantCoset n :=
    Quotient.map (gammaRightMultiply g) (by
      rintro M N ⟨h, hMN⟩
      change h • N = M at hMN
      refine ⟨h, ?_⟩
      change h • gammaRightMultiply g N = gammaRightMultiply g M
      rw [← gammaRightMultiply_smul, hMN])
  refine ⟨f g, f g⁻¹, ?_, ?_⟩
  · intro C
    refine Quotient.inductionOn C fun M ↦ ?_
    change Quotient.mk _ (gammaRightMultiply g⁻¹ (gammaRightMultiply g M)) = Quotient.mk _ M
    rw [gammaRightMultiply_inverse]
  · intro C
    refine Quotient.inductionOn C fun M ↦ ?_
    change Quotient.mk _ (gammaRightMultiply g (gammaRightMultiply g⁻¹ M)) = Quotient.mk _ M
    have h := gammaRightMultiply_inverse g⁻¹ M
    simp only [inv_inv] at h
    rw [h]
theorem gammaRightMultiply_realMatrix_smul {n : ℕ} (hn : 0 < n)
    (g : CongruenceSubgroup.Gamma0 6) (M : LvlSixDeterminantMatrix n) (z : ℍ) :
    (gammaRightMultiply g M).realMatrix hn • z = M.realMatrix hn • (g : SL(2, ℤ)) • z := by
  change _ = M.realMatrix hn • (Matrix.SpecialLinearGroup.mapGL ℝ g.val • z)
  rw [← mul_smul]
  congr 1
  apply Units.ext
  change (Int.castRingHom ℝ).mapMatrix (M.matrix * (g.val : Matrix (Fin 2) (Fin 2) ℤ)) = _
  rw [map_mul]
  rfl
abbrev genDegree (p : Bool) := lvlSixAtkinDegree (!p) p
abbrev genMatrix (p : Bool) := lvlSixAtkinIntegral (!p) p
theorem genDegree_pos (p : Bool) : 0 < genDegree p := lvlSixAtkinDegree_pos (!p) p
theorem genMatrix_sq (p : Bool) :
    (genMatrix p).matrix * (genMatrix p).matrix = -(genDegree p : ℤ) • 1 := by
  cases p
  · change (!![2, -1; 6, -2] : Matrix (Fin 2) (Fin 2) ℤ) * !![2, -1; 6, -2] = (-2 : ℤ) • 1
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · change (!![3, -2; 6, -3] : Matrix (Fin 2) (Fin 2) ℤ) * !![3, -2; 6, -3] = (-3 : ℤ) • 1
    ext i j
    fin_cases i <;> fin_cases j <;> decide
theorem genMatrix_act (p : Bool) (z : ℍ) :
    (genMatrix p).realMatrix (genDegree_pos p) • z = lvlSixAtkinPerm p z := by
  rw [lvlSixAtkinIntegral_realMatrix_smul]
  cases p <;> simp [lvlSixAtkinRepresentative, optionalAtkin]
def atkinRightProduct {n : ℕ} (p : Bool) (M : LvlSixDeterminantMatrix n) :
    LvlSixDeterminantMatrix (genDegree p * n) :=
  ⟨(M.mul (genMatrix p)).matrix, by
    rw [LvlSixDeterminantMatrix.mul, Matrix.det_mul, M.determinant, (genMatrix p).determinant,
      Nat.cast_mul, mul_comm], (M.mul (genMatrix p)).level⟩
theorem atkinRightProduct_diag {n : ℕ} (p : Bool) (M : LvlSixDeterminantMatrix n)
    (i : Fin 2) : (genDegree p : ℤ) ∣ (atkinRightProduct p M).matrix i i := by
  have hW := (lvlSixAtkinDegree_dvd_six (!p) p).trans (genMatrix p).level
  have hM := (lvlSixAtkinDegree_dvd_six (!p) p).trans M.level
  change (genDegree p : ℤ) ∣ (M.matrix * (genMatrix p).matrix) i i
  fin_cases i <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
  · exact dvd_add (dvd_mul_of_dvd_right (lvlSixAtkinIntegral_diag_dvd (!p) p 0) _)
      (dvd_mul_of_dvd_right hW _)
  · exact dvd_add (dvd_mul_of_dvd_left hM _)
      (dvd_mul_of_dvd_right (lvlSixAtkinIntegral_diag_dvd (!p) p 1) _)
noncomputable def LvlSixDeterminantMatrix.atkinConj {n : ℕ} (p : Bool)
    (M : LvlSixDeterminantMatrix n) : LvlSixDeterminantMatrix n :=
  Classical.choose (lvlSixAtkinIntegral_exists_mul (!p) p (atkinRightProduct p M)
    (atkinRightProduct_diag p M))
theorem atkinConj_spec {n : ℕ} (p : Bool) (M : LvlSixDeterminantMatrix n) :
    (genMatrix p).matrix * (M.atkinConj p).matrix = M.matrix * (genMatrix p).matrix :=
  congrArg LvlSixDeterminantMatrix.matrix (Classical.choose_spec
    (lvlSixAtkinIntegral_exists_mul (!p) p (atkinRightProduct p M) (atkinRightProduct_diag p M)))
theorem atkinLeftMatrix_mul_injective (p : Bool) :
    Function.Injective (fun A : Matrix (Fin 2) (Fin 2) ℤ ↦ (genMatrix p).matrix * A) := by
  intro A B h
  have he : (genDegree p : ℤ) ≠ 0 := by
    exact_mod_cast (genDegree_pos p).ne'
  let W := (genMatrix p).matrix
  have hw : W.det = (genDegree p : ℤ) := (genMatrix p).determinant
  have hh := congrArg (W.adjugate * ·) h
  change W.adjugate * (W * A) = W.adjugate * (W * B) at hh
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, hw, Matrix.smul_mul, Matrix.one_mul] at hh
  ext i j
  exact mul_left_cancel₀ he (congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X i j) hh)
theorem atkinConj_involutive {n : ℕ} (p : Bool) (M : LvlSixDeterminantMatrix n) :
    (M.atkinConj p).atkinConj p = M := by
  apply LvlSixDeterminantMatrix.ext
  apply atkinLeftMatrix_mul_injective p
  apply atkinLeftMatrix_mul_injective p
  let W := (genMatrix p).matrix
  change W * (W * ((M.atkinConj p).atkinConj p).matrix) = W * (W * M.matrix)
  have h₁ : W * (M.atkinConj p).matrix = M.matrix * W := atkinConj_spec p M
  have h₂ : W * ((M.atkinConj p).atkinConj p).matrix = (M.atkinConj p).matrix * W :=
    atkinConj_spec p (M.atkinConj p)
  have hW : W * W = -(genDegree p : ℤ) • 1 := genMatrix_sq p
  calc
    _ = W * ((M.atkinConj p).matrix * W) := congrArg (W * ·) h₂
    _ = (W * (M.atkinConj p).matrix) * W := (Matrix.mul_assoc ..).symm
    _ = (M.matrix * W) * W := congrArg (· * W) h₁
    _ = M.matrix * (W * W) := Matrix.mul_assoc ..
    _ = (W * W) * M.matrix := by
      rw [hW, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    _ = W * (W * M.matrix) := Matrix.mul_assoc ..
theorem atkinConj_smul {n : ℕ} (p : Bool) (g : CongruenceSubgroup.Gamma0 6)
    (M : LvlSixDeterminantMatrix n) : ∃ h : CongruenceSubgroup.Gamma0 6,
      (g • M).atkinConj p = h • M.atkinConj p := by
  let G := gammaDeterminantOne g
  refine ⟨determinantOneGamma (G.atkinConj p), LvlSixDeterminantMatrix.ext ?_⟩
  apply atkinLeftMatrix_mul_injective p
  change (genMatrix p).matrix * ((g • M).atkinConj p).matrix =
    (genMatrix p).matrix * ((G.atkinConj p).matrix * (M.atkinConj p).matrix)
  rw [atkinConj_spec, ← Matrix.mul_assoc, atkinConj_spec, Matrix.mul_assoc, atkinConj_spec,
    ← Matrix.mul_assoc, LvlSixDeterminantMatrix.smul_matrix]
  rfl
noncomputable def atkinCosetEquiv {n : ℕ} (p : Bool) :
    LvlSixDeterminantCoset n ≃ LvlSixDeterminantCoset n := by
  let f : LvlSixDeterminantCoset n → LvlSixDeterminantCoset n :=
    Quotient.map (LvlSixDeterminantMatrix.atkinConj p) (by
      rintro M N ⟨g, hg⟩
      obtain ⟨h, hh⟩ := atkinConj_smul p g N
      change g • N = M at hg
      refine ⟨h, ?_⟩
      change h • N.atkinConj p = M.atkinConj p
      rw [← hh, hg])
  have hi : Function.Involutive f := by
    intro C
    refine Quotient.inductionOn C fun M ↦ ?_
    change Quotient.mk _ ((M.atkinConj p).atkinConj p) = Quotient.mk _ M
    rw [atkinConj_involutive]
  exact ⟨f, f, hi, hi⟩
theorem atkinConj_act {n : ℕ} (hn : 0 < n) (p : Bool)
    (M : LvlSixDeterminantMatrix n) (z : ℍ) :
    M.realMatrix hn • lvlSixAtkinPerm p z =
      lvlSixAtkinPerm p ((M.atkinConj p).realMatrix hn • z) := by
  rw [← genMatrix_act, ← genMatrix_act, ← LvlSixDeterminantMatrix.realMatrix_mul_smul hn
    (genDegree_pos p), ← LvlSixDeterminantMatrix.realMatrix_mul_smul (genDegree_pos p) hn]
  congr 1
  apply Units.ext
  exact congrArg ((Int.castRingHom ℝ).mapMatrix) (atkinConj_spec p M).symm
end NewmanParity
end P29

section P30
open Filter Matrix UpperHalfPlane ModularGroup
open scoped MatrixGroups
namespace NewmanParity
theorem fixedDetMatrix_factor_Hermite {n : ℤ} (hn : 0 < n)
    (A : FixedDetMatrix (Fin 2) ℤ n) :
    ∃ (δ : SL(2, ℤ)) (a b d : ℤ), 0 < a ∧ 0 < d ∧ 0 ≤ b ∧ b < d ∧ a * d = n ∧
      A.val = (δ : Matrix (Fin 2) (Fin 2) ℤ) * !![a, b; 0, d] := by
  induction A using FixedDetMatrices.induction_on hn.ne' with
  | h0 R hc ha hb hbd =>
    have hd : R.val 0 0 * R.val 1 1 = n := by
      simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using R.property
    have hp : 0 < R.val 1 1 := by nlinarith
    rw [abs_of_nonneg hb, abs_of_pos hp] at hbd
    refine ⟨1, R.val 0 0, R.val 0 1, R.val 1 1, ha, hp, hb, hbd, hd, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc]
  | hS B hB =>
    obtain ⟨δ, a, b, d, ha, hd, hb, hbd, hn', h_eq⟩ := hB
    refine ⟨S * δ, a, b, d, ha, hd, hb, hbd, hn', ?_⟩
    rw [FixedDetMatrices.smul_coe, h_eq, Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
  | hT B hB =>
    obtain ⟨δ, a, b, d, ha, hd, hb, hbd, hn', h_eq⟩ := hB
    refine ⟨T * δ, a, b, d, ha, hd, hb, hbd, hn', ?_⟩
    rw [FixedDetMatrices.smul_coe, h_eq, Matrix.SpecialLinearGroup.coe_mul, mul_assoc]
noncomputable def positiveAffine (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) (z : ℍ) : ℍ :=
  ⟨((a / d : ℝ) : ℂ) * z + ((b / d : ℝ) : ℂ), by
    simpa [Complex.mul_im] using mul_pos (div_pos (by exact_mod_cast ha) (by exact_mod_cast hd))
      z.im_pos⟩
theorem positiveAffine_coe (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) (z : ℍ) :
    (positiveAffine a b d ha hd z : ℂ) = ((a : ℂ) * z + (b : ℂ)) / (d : ℂ) := by
  simp only [positiveAffine, Complex.ofReal_div, Complex.ofReal_intCast]
  ring
theorem positiveAffine_tendsto (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) :
    Tendsto (positiveAffine a b d ha hd) atImInfty atImInfty := by
  have hp : 0 < (a / d : ℝ) := div_pos (by exact_mod_cast ha) (by exact_mod_cast hd)
  rw [atImInfty, tendsto_comap_iff]
  simpa [Function.comp_def, positiveAffine, Complex.mul_im] using!
    (tendsto_comap.const_mul_atTop hp : Tendsto (fun z : ℍ ↦ (a / d : ℝ) * z.im)
      (comap UpperHalfPlane.im atTop) atTop)
end NewmanParity
end P30

section P31
open Matrix UpperHalfPlane ModularGroup
open scoped MatrixGroups
namespace NewmanParity
theorem LvlSixDeterminantMatrix.exists_triangular_reduction {n : ℕ} (hn : 0 < n)
    (A : LvlSixDeterminantMatrix n) :
    ∃ (g : SL(2, ℤ)) (a b d : ℤ), 0 < a ∧ 0 < d ∧ 0 ≤ b ∧ b < d ∧ a * d = n ∧
      A.matrix = (g : Matrix (Fin 2) (Fin 2) ℤ) * !![a, b; 0, d] := by
  exact fixedDetMatrix_factor_Hermite (n := (n : ℤ)) (by exact_mod_cast hn)
    ⟨A.matrix, A.determinant⟩
end NewmanParity
end P31

section P32
open Matrix ModularGroup UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
structure LvlSixDetCuspData (n : ℕ) where
  cusp : LvlSixCuspIndex
  a : ℕ
  b : ℕ
  d : ℕ
  a_pos : 0 < a
  b_lt_d : b < d
  det_eq : a * d = n
  width_dvd_a : cusp.width ∣ a
theorem LvlSixDetCuspData.ext {n : ℕ} {x y : LvlSixDetCuspData n} (hcusp : x.cusp = y.cusp) (ha : x.a = y.a) (hb : x.b = y.b) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all
def hermiteRepresentative (a b d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; 0, d]
theorem lowerLeft_mul_hermite (g : SL(2, ℤ)) (a b d : ℤ) :
    ((g : Matrix (Fin 2) (Fin 2) ℤ) * hermiteRepresentative a b d) 1 0 = g 1 0 * a := by
  simp [hermiteRepresentative, Matrix.mul_apply, Fin.sum_univ_two]
theorem hermite_unique {a b d A B D : ℤ} (g : SL(2, ℤ))
    (ha : 0 < a) (hd : 0 < d) (hb : 0 ≤ b) (hbd : b < d)
    (hA : 0 < A) (hB : 0 ≤ B) (hBD : B < D)
    (h : (g : Matrix (Fin 2) (Fin 2) ℤ) * hermiteRepresentative a b d =
      hermiteRepresentative A B D) : g = 1 ∧ a = A ∧ b = B ∧ d = D := by
  have h₁₀ : g 1 0 * a = 0 := by
    rw [← lowerLeft_mul_hermite g a b d, h]
    rfl
  have hz : g 1 0 = 0 := (mul_eq_zero.mp h₁₀).resolve_right ha.ne'
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, hz, mul_zero, sub_zero] at hdet
  have h₀₀ : g 0 0 * a = A := by
    simpa [hermiteRepresentative, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
  have hgp : 0 < g 0 0 := pos_of_mul_pos_left (h₀₀.symm ▸ hA) ha.le
  have h₀₀' : g 0 0 = 1 := by
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with hl | hr
    · exact hl.1
    · omega
  have h₁₁' : g 1 1 = 1 := by simpa only [h₀₀', one_mul] using hdet
  have hD : d = D := by
    simpa [hermiteRepresentative, Matrix.mul_apply, Fin.sum_univ_two, hz, h₁₁'] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 1 1) h
  have h₀₁ : b + g 0 1 * d = B := by
    simpa [hermiteRepresentative, Matrix.mul_apply, Fin.sum_univ_two, h₀₀'] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 1) h
  have h₀₁' : g 0 1 = 0 := by
    rcases lt_trichotomy (g 0 1) 0 with hm | he | hp
    · have hs : g 0 1 ≤ -1 := by omega
      have hl := mul_le_mul_of_nonneg_right hs hd.le
      simp only [neg_one_mul] at hl
      omega
    · exact he
    · have hs : 1 ≤ g 0 1 := by omega
      have hl := mul_le_mul_of_nonneg_right hs hd.le
      simp only [one_mul] at hl
      omega
  refine ⟨?_, by simpa only [h₀₀', one_mul] using h₀₀,
    by simpa only [h₀₁', zero_mul, add_zero] using h₀₁, hD⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₀₀', h₀₁', hz, h₁₁']
def LvlSixDetCuspData.representative {n : ℕ}
    (x : LvlSixDetCuspData n) : LvlSixDeterminantMatrix n where
  matrix := (x.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) * !![(x.a : ℤ), x.b; 0, x.d]
  determinant := by
    rw [Matrix.det_mul, x.cusp.matrix.det_coe, one_mul, Matrix.det_fin_two_of, mul_zero, sub_zero]
    exact_mod_cast x.det_eq
  level := by
    change (6 : ℤ) ∣ ((x.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) *
      hermiteRepresentative x.a x.b x.d) 1 0
    rw [lowerLeft_mul_hermite, x.cusp.dvd_lowerLeft_mul_iff]
    exact_mod_cast x.width_dvd_a
def LvlSixDetCuspData.coset {n : ℕ} (x : LvlSixDetCuspData n) :
    LvlSixDeterminantCoset n := Quotient.mk _ x.representative
theorem cuspData_injective {n : ℕ} :
    Function.Injective (LvlSixDetCuspData.coset (n := n)) := by
  intro x y h
  obtain ⟨γ, hg⟩ := Quotient.exact h
  have hm : (γ.val : Matrix (Fin 2) (Fin 2) ℤ) * y.representative.matrix =
      x.representative.matrix := congrArg LvlSixDeterminantMatrix.matrix hg
  let g := x.cusp.matrix⁻¹ * γ.val * y.cusp.matrix
  have he : (g : Matrix (Fin 2) (Fin 2) ℤ) * hermiteRepresentative y.a y.b y.d =
      hermiteRepresentative x.a x.b x.d := by
    have hr := congrArg ((x.cusp.matrix⁻¹ : SL(2, ℤ)).val * ·) hm
    change ((x.cusp.matrix⁻¹ : SL(2, ℤ)).val : Matrix (Fin 2) (Fin 2) ℤ) *
      ((γ.val : Matrix (Fin 2) (Fin 2) ℤ) *
        ((y.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) * hermiteRepresentative y.a y.b y.d)) =
      (x.cusp.matrix⁻¹ : SL(2, ℤ)).val *
        ((x.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) * hermiteRepresentative x.a x.b x.d) at hr
    have h1 : (x.cusp.matrix⁻¹ : SL(2, ℤ)).val * x.cusp.matrix.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    simpa only [g, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
      (x.cusp.matrix⁻¹ : SL(2, ℤ)).val x.cusp.matrix.val, h1, Matrix.one_mul] using hr
  obtain ⟨h₁, ha, hb, hd⟩ := hermite_unique g (by exact_mod_cast y.a_pos)
    (by exact_mod_cast (Nat.zero_lt_of_lt y.b_lt_d)) (by positivity)
    (by exact_mod_cast y.b_lt_d) (by exact_mod_cast x.a_pos) (by positivity)
    (by exact_mod_cast x.b_lt_d) he
  have hγ : x.cusp.matrix * y.cusp.matrix⁻¹ = γ.val := by
    have h' := congrArg (fun δ : SL(2, ℤ) ↦ x.cusp.matrix * δ * y.cusp.matrix⁻¹) h₁
    simpa [g, ← mul_assoc] using h'.symm
  have hcp := x.cusp.eq_of_mul_inv_mem y.cusp (by
    rw [hγ]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (CongruenceSubgroup.Gamma0_mem.mp γ.property))
  exact LvlSixDetCuspData.ext hcp (by exact_mod_cast ha.symm)
    (by exact_mod_cast hb.symm) (by exact_mod_cast hd.symm)
theorem cuspData_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (LvlSixDetCuspData.coset (n := n)) := by
  intro C
  obtain ⟨A⟩ := C
  obtain ⟨g, a, b, d, ha, hd, hb, hbd, had, hmat⟩ := A.exists_triangular_reduction hn
  obtain ⟨p, γ, hg⟩ := exists_LvlSixCuspIndex g
  lift a to ℕ using ha.le
  lift b to ℕ using hb
  lift d to ℕ using hd.le
  have hpD : (6 : ℤ) ∣ p.matrix 1 0 * a := by
    have hh := A.level
    have hdiv : (6 : ℤ) ∣ γ.val 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (CongruenceSubgroup.Gamma0_mem.mp γ.property)
    have h₀ : g 1 0 = γ.val 1 0 * p.matrix 0 0 + γ.val 1 1 * p.matrix 1 0 := by
      simpa [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun Q : SL(2, ℤ) ↦ Q 1 0) hg
    have h₁ : (6 : ℤ) ∣ γ.val 1 1 * (p.matrix 1 0 * a) := by
      rw [hmat] at hh
      change (6 : ℤ) ∣ ((g : Matrix (Fin 2) (Fin 2) ℤ) * hermiteRepresentative a b d) 1 0 at hh
      rw [lowerLeft_mul_hermite, h₀, add_mul] at hh
      have hfirst : (6 : ℤ) ∣ γ.val 1 0 * p.matrix 0 0 * a :=
        (dvd_mul_of_dvd_left hdiv _).mul_right _
      simpa only [add_sub_cancel_left, mul_assoc] using dvd_sub hh hfirst
    have hdet := γ.val.det_coe
    rw [Matrix.det_fin_two] at hdet
    have hmul : (6 : ℤ) ∣ (γ.val 0 0 * γ.val 1 1 - γ.val 0 1 * γ.val 1 0) * (p.matrix 1 0 * a) := by
      rw [sub_mul, mul_assoc, mul_assoc]
      exact dvd_sub (dvd_mul_of_dvd_right h₁ _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdiv _) _)
    simpa only [hdet, one_mul] using hmul
  let x : LvlSixDetCuspData n := ⟨p, a, b, d, by exact_mod_cast ha,
    by exact_mod_cast hbd, by exact_mod_cast had, by
      exact_mod_cast (p.dvd_lowerLeft_mul_iff a).mp hpD⟩
  refine ⟨x, Quotient.sound ⟨γ⁻¹, ?_⟩⟩
  have hAx : γ • x.representative = A := by
    apply LvlSixDeterminantMatrix.ext
    rw [x.representative.smul_matrix, hmat, hg, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    rfl
  simp only [← hAx, inv_smul_smul]
noncomputable def lvlSixDetCuspDataEquiv {n : ℕ} (hn : 0 < n) :
    LvlSixDetCuspData n ≃ LvlSixDeterminantCoset n :=
  Equiv.ofBijective _ ⟨cuspData_injective, cuspData_surjective hn⟩
@[simp] theorem lvlSixDetCuspDataEquiv_apply {n : ℕ} (hn : 0 < n)
    (x : LvlSixDetCuspData n) : lvlSixDetCuspDataEquiv hn x = x.coset := by
  rfl
end NewmanParity
end P32

section P33
open Complex Filter ModularGroup UpperHalfPlane
open scoped BigOperators MatrixGroups
namespace NewmanParity
structure LvlSixDetCuspBlock (n : ℕ) where
  i : Fin 4
  a : ℕ
  d : ℕ
  a_pos : 0 < a
  d_pos : 0 < d
  det_eq : a * d = n
  width_dvd_a : lvlSixCuspWidth i ∣ a
theorem LvlSixDetCuspBlock.ext {n : ℕ} {x y : LvlSixDetCuspBlock n} (hi : x.i = y.i) (ha : x.a = y.a) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all
def LvlSixDetCuspBlock.den {n : ℕ} (B : LvlSixDetCuspBlock n) : ℕ :=
  B.d * lvlSixCuspWidth B.i
theorem LvlSixDetCuspBlock.den_pos {n : ℕ} (B : LvlSixDetCuspBlock n) :
    0 < B.den := Nat.mul_pos B.d_pos (lvlSixCuspWidth_pos B.i)
def LvlSixDetCuspData.toBlock {n : ℕ} (x : LvlSixDetCuspData n) :
    LvlSixDetCuspBlock n :=
  ⟨x.cusp.val.1, x.a, x.d, x.a_pos, Nat.zero_lt_of_lt x.b_lt_d, x.det_eq, x.width_dvd_a⟩
def LvlSixDetCuspData.toBlockShift {n : ℕ} (x : LvlSixDetCuspData n) :
    Fin x.toBlock.den := ⟨x.b + x.d * x.cusp.val.2.val, by
  change x.b + x.d * x.cusp.val.2.val < x.d * lvlSixCuspWidth x.cusp.val.1
  calc
    _ < x.d + x.d * x.cusp.val.2.val := Nat.add_lt_add_right x.b_lt_d _
    _ = x.d * (x.cusp.val.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left x.d (Nat.succ_le_of_lt x.cusp.property)⟩
def LvlSixDetCuspBlock.toCuspData {n : ℕ} (B : LvlSixDetCuspBlock n)
    (k : Fin B.den) : LvlSixDetCuspData n := by
  have hk : k.val / B.d < lvlSixCuspWidth B.i := by
    apply (Nat.div_lt_iff_lt_mul B.d_pos).mpr
    simpa only [LvlSixDetCuspBlock.den, Nat.mul_comm] using k.isLt
  have hwidth : lvlSixCuspWidth B.i ≤ 6 := Nat.le_of_dvd (by decide)
    (lvlSixCuspWidth_dvd B.i)
  exact ⟨⟨(B.i, ⟨k.val / B.d, hk.trans_le hwidth⟩), hk⟩,
    B.a, k.val % B.d, B.d, B.a_pos, Nat.mod_lt _ B.d_pos, B.det_eq, B.width_dvd_a⟩
def lvlSixDetCuspBlockEquiv (n : ℕ) :
    LvlSixDetCuspData n ≃ (Σ B : LvlSixDetCuspBlock n, Fin B.den) where
  toFun x := ⟨x.toBlock, x.toBlockShift⟩
  invFun x := x.1.toCuspData x.2
  left_inv x := by
    apply LvlSixDetCuspData.ext
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Fin.ext
        change (x.b + x.d * x.cusp.val.2.val) / x.d = x.cusp.val.2.val
        rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt x.b_lt_d),
          Nat.div_eq_of_lt x.b_lt_d, zero_add]
    · rfl
    · change (x.b + x.d * x.cusp.val.2.val) % x.d = x.b
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.b_lt_d]
    · rfl
  right_inv := by
    rintro ⟨B, k⟩
    change (⟨B, ⟨k.val % B.d + B.d * (k.val / B.d), _⟩⟩ :
      Σ B : LvlSixDetCuspBlock n, Fin B.den) = ⟨B, k⟩
    congr 1
    exact Fin.ext (Nat.mod_add_div k.val B.d)
noncomputable def LvlSixDetCuspBlock.point {n : ℕ} (B : LvlSixDetCuspBlock n)
    (k : Fin B.den) (z : ℍ) : ℍ :=
  positiveAffine B.a k.val B.den (by exact_mod_cast B.a_pos) (by exact_mod_cast B.den_pos) z
theorem LvlSixDetCuspBlock.point_coe {n : ℕ} (B : LvlSixDetCuspBlock n)
    (k : Fin B.den) (z : ℍ) : (B.point k z : ℂ) = ((B.a : ℂ) * (z : ℂ) + k.val) / B.den := by
  rw [LvlSixDetCuspBlock.point]
  simpa only [Int.cast_natCast] using positiveAffine_coe B.a k.val B.den
    (by exact_mod_cast B.a_pos) (by exact_mod_cast B.den_pos) z
theorem LvlSixDetCuspBlock.tendsto_point {n : ℕ}
    (B : LvlSixDetCuspBlock n) (k : Fin B.den) :
    Tendsto (B.point k) atImInfty atImInfty :=
  positiveAffine_tendsto B.a k.val B.den (by exact_mod_cast B.a_pos) (by exact_mod_cast B.den_pos)
noncomputable def lvlSixDiagonalBlockIndexEquiv {n : ℕ} (hn : 0 < n) :
    (Σ B : LvlSixDetCuspBlock n, Fin B.den) ≃ LvlSixDeterminantCoset n :=
  (lvlSixDetCuspBlockEquiv n).symm.trans (lvlSixDetCuspDataEquiv hn)
theorem finite_lvlSixDetCuspBlock {n : ℕ} (hn : 0 < n) :
    Finite (LvlSixDetCuspBlock n) := by
  let : Finite (LvlSixDeterminantCoset n) := finite_lvlSixDeterminantCoset hn
  let e := lvlSixDiagonalBlockIndexEquiv hn
  refine Finite.of_injective (fun B : LvlSixDetCuspBlock n ↦ e ⟨B, ⟨0, B.den_pos⟩⟩)
    (fun _ _ h ↦ congrArg Sigma.fst (e.injective h))
noncomputable def lvlSixDiagonalCuspBlockProduct {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ := by
  classical
  let : Finite (LvlSixDetCuspBlock n) := finite_lvlSixDetCuspBlock hn
  let : Fintype (LvlSixDetCuspBlock n) := Fintype.ofFinite _
  exact ∏ B : LvlSixDetCuspBlock n, ∏ k : Fin B.den,
    if ¬ (B.a = B.den ∧ k.val = 0) then lvlSixAnalyticJ z - lvlSixAnalyticJ (B.point k z) else 1
end NewmanParity
end P33

section P34
open Complex Filter Function.Periodic Topology UpperHalfPlane
open scoped BigOperators
namespace NewmanParity
theorem exists_analyticAt_eventuallyEq_mul {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) : ∃ g, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝 0] fun t ↦ t * g t := by
  have hn : analyticOrderAt f 0 ≠ 0 := fun h' ↦ (h.analyticOrderAt_eq_zero.mp h') h0
  have hle : (↑(1 : ℕ) : ℕ∞) ≤ analyticOrderAt f 0 := by
    by_cases ht : analyticOrderAt f 0 = ⊤
    · simp [ht]
    · obtain ⟨n, hr⟩ := ENat.ne_top_iff_exists.mp ht
      rw [← hr, ENat.natCast_le_natCast]
      cases n with
      | zero => exact (hn (by simpa using hr.symm)).elim
      | succ n => omega
  obtain ⟨g, hg, he⟩ := (natCast_le_analyticOrderAt h).mp hle
  exact ⟨g, hg, he.mono (fun t ht ↦ by simpa using ht)⟩
theorem lvlSixRegularAnalyticJ_eventually_eq_one_add_sq :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      lvlSixRegularAnalyticJ =ᶠ[𝓝 0] fun t ↦ 1 + t ^ 2 * H t := by
  have hA := analyticAt_lvlSixRegularAnalyticJ
  have h0 : lvlSixRegularAnalyticJ 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) complexTaylor_lvlSixRegularAnalyticJ
    simpa using h
  have h1 : deriv lvlSixRegularAnalyticJ 0 = 0 := by
    have h := congrArg (PowerSeries.coeff 1) complexTaylor_lvlSixRegularAnalyticJ
    simpa [iteratedDeriv_one] using h
  let f : ℂ → ℂ := fun t ↦ lvlSixRegularAnalyticJ t - 1
  have hf : AnalyticAt ℂ f 0 := hA.fun_sub analyticAt_const
  obtain ⟨g, hg, he⟩ := exists_analyticAt_eventuallyEq_mul hf (by simp [f, h0])
  have hfd : deriv f 0 = 0 := by
    dsimp only [f]
    rw [deriv_sub_const, h1]
  have hgd := he.deriv_eq
  have hp := (hasDerivAt_id (0 : ℂ)).mul hg.differentiableAt.hasDerivAt
  change HasDerivAt (fun t ↦ t * g t) (1 * g 0 + 0 * deriv g 0) 0 at hp
  rw [hfd, hp.deriv, zero_mul, one_mul, add_zero] at hgd
  obtain ⟨H, hH, hgH⟩ := exists_analyticAt_eventuallyEq_mul hg hgd.symm
  refine ⟨H, hH, ?_⟩
  filter_upwards [he, hgH] with t ht ht'
  change lvlSixRegularAnalyticJ t - 1 = _ at ht
  rw [ht'] at ht
  linear_combination ht
theorem qParam_natCast_pow (D : ℕ) (hD : D ≠ 0) (z : ℍ) :
    qParam (D : ℝ) (z : ℂ) ^ D = qParam 1 (z : ℂ) := by
  rw [qParam, qParam, ← Complex.exp_nat_mul, ofReal_natCast, ofReal_one, div_one]
  congr 1
  field_simp [show (D : ℂ) ≠ 0 by exact_mod_cast hD]
noncomputable def LvlSixDetCuspBlock.phase {n : ℕ}
    (B : LvlSixDetCuspBlock n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / B.den)
theorem LvlSixDetCuspBlock.isPrimitiveRoot_phase {n : ℕ}
    (B : LvlSixDetCuspBlock n) : IsPrimitiveRoot B.phase B.den :=
  Complex.isPrimitiveRoot_exp B.den B.den_pos.ne'
theorem LvlSixDetCuspBlock.qParam_point {n : ℕ} (B : LvlSixDetCuspBlock n)
    (k : Fin B.den) (z : ℍ) :
    qParam 1 (B.point k z : ℂ) = B.phase ^ k.val * qParam (B.den : ℝ) (z : ℂ) ^ B.a := by
  rw [LvlSixDetCuspBlock.phase, qParam, qParam, B.point_coe, ofReal_one, ofReal_natCast,
    div_one, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring
theorem IsPrimitiveRoot.prod_fin_sub_mul {D : ℕ} {u : ℂ} (h : IsPrimitiveRoot u D)
    (hD : 0 < D) (x y : ℂ) :
    (∏ k : Fin D, (x - u ^ k.val * y)) = x ^ D - y ^ D := by
  classical
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ x - u ^ k * y),
    h.pow_sub_pow_eq_prod_sub_mul x y hD]
  have hi := h.injOn_pow
  have he : (Finset.range D).image (fun k ↦ u ^ k) = Polynomial.nthRootsFinset D 1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
      exact (Polynomial.mem_nthRootsFinset hD _).mpr (by rw [← pow_mul, Nat.mul_comm, pow_mul,
        h.pow_eq_one, one_pow])
    · rw [h.card_nthRootsFinset, Finset.card_image_of_injOn hi, Finset.card_range]
  rw [← he, Finset.prod_image hi]
theorem IsPrimitiveRoot.prod_fin_sub_nonzero {D : ℕ} {u : ℂ}
    (h : IsPrimitiveRoot u D) (hD : 0 < D) :
    (∏ k : Fin D, if k.val = 0 then 1 else 1 - u ^ k.val) = (D : ℂ) := by
  cases D with
  | zero => cases hD
  | succ d =>
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, ite_true, one_mul, Fin.val_succ, Nat.succ_ne_zero, ite_false]
    rw [Fin.prod_univ_eq_prod_range (fun k ↦ 1 - u ^ (k + 1))]
    simpa [Nat.cast_succ] using h.prod_one_sub_pow_eq_order
theorem analyticAt_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    AnalyticAt ℂ (fun t ↦ ∏ i ∈ s, f i t) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using analyticAt_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).fun_mul
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
theorem event_prod_add_pow_mul {ι : Type*} (s : Finset ι)
    {F G : ι → ℂ → ℂ} (hf : ∀ i ∈ s, AnalyticAt ℂ (F i) 0)
    (hg : ∀ i ∈ s, AnalyticAt ℂ (G i) 0) (N : ℕ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      (fun t ↦ ∏ i ∈ s, (F i t + t ^ N * G i t)) =ᶠ[𝓝 0]
        fun t ↦ (∏ i ∈ s, F i t) + t ^ N * H t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, analyticAt_const, Filter.Eventually.of_forall (by simp)⟩
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self i s)
    have hgi := hg i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, AnalyticAt ℂ (F j) 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    obtain ⟨H, hH, he⟩ := ih hfs (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    refine ⟨fun t ↦ F i t * H t + G i t * (∏ j ∈ s, F j t) + t ^ N * G i t * H t,
      ((hfi.fun_mul hH).fun_add (hgi.fun_mul (analyticAt_prod s hfs))).fun_add
        (((analyticAt_id.fun_pow N).fun_mul hgi).fun_mul hH), ?_⟩
    filter_upwards [he] with t ht
    simp only [Finset.prod_insert hi]
    rw [ht]
    ring
namespace LvlSixDetCuspBlock
variable {n : ℕ} (B : LvlSixDetCuspBlock n)
def poleOrder : ℕ := if B.a = B.den then B.den - 1 else max B.a B.den
noncomputable def reducedProduct (z : ℍ) : ℂ :=
  ∏ k : Fin B.den,
    if ¬ (B.a = B.den ∧ k.val = 0) then lvlSixAnalyticJ z - lvlSixAnalyticJ (B.point k z) else 1
noncomputable def cuspModel (q : ℂ) : ℂ :=
  if B.a < B.den then 1 - q ^ (B.den - B.a)
  else if B.den < B.a then q ^ (B.a - B.den) - 1
  else B.den
noncomputable def factorModel (k : Fin B.den) : ℂ → ℂ :=
  if B.a = B.den ∧ k.val = 0 then fun _ ↦ 1 else fun t ↦
    t ^ (max B.a B.den - B.den) - (B.phase⁻¹) ^ k.val * t ^ (max B.a B.den - B.a)
theorem analyticAt_factorModel (k : Fin B.den) :
    AnalyticAt ℂ (B.factorModel k) 0 := by
  by_cases hk : B.a = B.den ∧ k.val = 0
  · unfold factorModel
    rw [if_pos hk]
    exact analyticAt_const
  · unfold factorModel
    rw [if_neg hk]
    exact (analyticAt_id.fun_pow _).fun_sub (analyticAt_const.fun_mul (analyticAt_id.fun_pow _))
theorem prod_factorModel (t : ℂ) :
    (∏ k : Fin B.den, B.factorModel k t) = B.cuspModel (t ^ B.den) := by
  have h := B.isPrimitiveRoot_phase.inv
  rcases lt_trichotomy B.a B.den with ha | ha | ha
  · simp only [factorModel, cuspModel, ha, ite_true, ha.ne, false_and, ite_false,
      max_eq_right ha.le, Nat.sub_self, pow_zero]
    rw [IsPrimitiveRoot.prod_fin_sub_mul h B.den_pos, one_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  · simp only [factorModel, cuspModel, ha, lt_irrefl, ite_false, true_and, max_self, Nat.sub_self,
      pow_zero, mul_one]
    rw [← IsPrimitiveRoot.prod_fin_sub_nonzero h B.den_pos]
    refine Finset.prod_congr rfl (fun k _ ↦ ?_)
    by_cases hk : k.val = 0 <;> simp [hk]
  · simp only [factorModel, cuspModel, ha, ite_true, not_lt_of_ge ha.le, ha.ne', false_and,
      ite_false, max_eq_left ha.le, Nat.sub_self, pow_zero]
    rw [IsPrimitiveRoot.prod_fin_sub_mul h B.den_pos, one_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
theorem norm_factor {u t : ℂ} {a D : ℕ} (ht : t ≠ 0) (hu : u ≠ 0)
    (x y : ℂ) :
    t ^ max a D * (x / t ^ D - y / (u * t ^ a)) =
      t ^ (max a D - D) * x - u⁻¹ * t ^ (max a D - a) * y := by
  rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc]
  congr 1
  · apply (div_eq_iff (pow_ne_zero _ ht)).mpr
    calc
      _ = (t ^ (max a D - D) * t ^ D) * x := by
        rw [← pow_add, Nat.sub_add_cancel (le_max_right _ _)]
      _ = _ := by ring
  · apply (div_eq_iff (mul_ne_zero hu (pow_ne_zero _ ht))).mpr
    calc
      _ = (u⁻¹ * u) * (t ^ (max a D - a) * t ^ a) * y := by
        rw [inv_mul_cancel₀ hu, one_mul, ← pow_add, Nat.sub_add_cancel (le_max_left _ _)]
      _ = _ := by ring
theorem j_eq_regular_div (z : ℍ) :
    lvlSixAnalyticJ z = lvlSixRegularAnalyticJ (qParam 1 (z : ℂ)) / qParam 1 (z : ℂ) :=
  (eq_div_iff (qParam_ne_zero _)).mpr (by
    simpa only [mul_comm (lvlSixAnalyticJ z), lvlSixRegularAnalyticJ] using
      qParam_mul_lvlSixAnalyticJ z)
def factorPole (k : Fin B.den) : ℕ :=
  if B.a = B.den ∧ k.val = 0 then 0 else max B.a B.den
theorem sum_factorPole : (∑ k : Fin B.den, B.factorPole k) = B.den * B.poleOrder := by
  by_cases ha : B.a = B.den
  · have hp : 0 < B.den := B.den_pos
    simp only [factorPole, poleOrder, ha, true_and, max_self, ite_true]
    generalize B.den = D at hp ⊢
    cases D with
    | zero => cases hp
    | succ D =>
      rw [Fin.sum_univ_succ]
      simp [Nat.mul_comm]
  · simp [factorPole, poleOrder, ha]
theorem normalizedFactor_eventually {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    (he : lvlSixRegularAnalyticJ =ᶠ[𝓝 0] fun t ↦ 1 + t ^ 2 * H t) (k : Fin B.den) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧
      ∀ᶠ z : ℍ in atImInfty, let t := qParam (B.den : ℝ) (z : ℂ)
        t ^ B.factorPole k *
          (if ¬ (B.a = B.den ∧ k.val = 0) then lvlSixAnalyticJ z -
            lvlSixAnalyticJ (B.point k z) else 1) =
          B.factorModel k t + t ^ (B.den + 1) * G t := by
  by_cases hk : B.a = B.den ∧ k.val = 0
  · refine ⟨fun _ ↦ 0, analyticAt_const, .of_forall (fun z ↦ ?_)⟩
    simp [factorPole, factorModel, hk]
  let u := B.phase ^ k.val
  let M := max B.a B.den
  let V : ℂ → ℂ := fun t ↦ u * t ^ B.a
  let W : ℂ → ℂ := fun t ↦ t ^ B.den
  have hV : AnalyticAt ℂ V 0 := analyticAt_const.fun_mul (analyticAt_id.fun_pow _)
  have hW : AnalyticAt ℂ W 0 := analyticAt_id.fun_pow _
  have hV0 : V 0 = 0 := by simp [V, B.a_pos.ne']
  have hW0 : W 0 = 0 := by simp [W, B.den_pos.ne']
  have hAV : AnalyticAt ℂ (H ∘ V) 0 := (show AnalyticAt ℂ H (V 0) by rwa [hV0]).comp hV
  have hAW : AnalyticAt ℂ (H ∘ W) 0 := (show AnalyticAt ℂ H (W 0) by rwa [hW0]).comp hW
  refine ⟨fun t ↦ t ^ (M - 1) * H (W t) -
      (u⁻¹ * u ^ 2) * t ^ (M + B.a - B.den - 1) * H (V t),
    ((analyticAt_id.fun_pow _).fun_mul hAW).fun_sub
      ((analyticAt_const.fun_mul (analyticAt_id.fun_pow _)).fun_mul hAV), ?_⟩
  let T : ℍ → ℂ := fun z ↦ qParam (B.den : ℝ) (z : ℂ)
  have hT : Tendsto T atImInfty (𝓝 0) := qParam_tendsto_atImInfty (by exact_mod_cast B.den_pos)
  have hTV : Tendsto (V ∘ T) atImInfty (𝓝 0) := hV0 ▸ hV.continuousAt.tendsto.comp hT
  have hTW : Tendsto (W ∘ T) atImInfty (𝓝 0) := hW0 ▸ hW.continuousAt.tendsto.comp hT
  have hL : M - B.den + B.den * 2 = (B.den + 1) + (M - 1) := by
    have := B.den_pos
    have := le_max_right B.a B.den
    dsimp only [M]
    omega
  have hR : M - B.a + B.a * 2 = (B.den + 1) + (M + B.a - B.den - 1) := by
    have := B.a_pos
    have := le_max_left B.a B.den
    have := le_max_right B.a B.den
    dsimp only [M]
    omega
  filter_upwards [he.comp_tendsto hTW, he.comp_tendsto hTV] with z hz hw
  change lvlSixRegularAnalyticJ (W (T z)) = _ at hz
  change lvlSixRegularAnalyticJ (V (T z)) = _ at hw
  dsimp only [Function.comp_apply] at hz hw
  change T z ^ B.factorPole k * (if ¬ _ then _ else _) = B.factorModel k (T z) + _
  simp only [factorPole, factorModel, hk, not_false_eq_true, ite_true, ite_false]
  rw [j_eq_regular_div z, j_eq_regular_div (B.point k z),
    ← qParam_natCast_pow _ B.den_pos.ne' z, B.qParam_point k z]
  change T z ^ M * (lvlSixRegularAnalyticJ (W (T z)) / W (T z) -
    lvlSixRegularAnalyticJ (V (T z)) / V (T z)) = _
  rw [hz, hw]
  have ht : T z ≠ 0 := qParam_ne_zero _
  have hu : u ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hN := norm_factor ht hu (a := B.a) (D := B.den)
    (1 + W (T z) ^ 2 * H (W (T z))) (1 + V (T z) ^ 2 * H (V (T z)))
  change _ = _ at hN
  rw [hN, ← inv_pow]
  have hl : T z ^ (M - B.den) * W (T z) ^ 2 = T z ^ (B.den + 1) * T z ^ (M - 1) := by
    dsimp only [W]
    rw [← pow_mul, ← pow_add, hL, pow_add]
  have hr : T z ^ (M - B.a) * V (T z) ^ 2 =
      u ^ 2 * (T z ^ (B.den + 1) * T z ^ (M + B.a - B.den - 1)) := by
    dsimp only [V]
    rw [mul_pow, mul_left_comm]
    congr 1
    rw [← pow_mul, ← pow_add, hR, pow_add]
  linear_combination H (W (T z)) * hl - u⁻¹ * H (V (T z)) * hr
theorem normalizedProduct_eventually_eq_cuspModel :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ ∀ᶠ z : ℍ in atImInfty,
      let q := qParam 1 (z : ℂ)
      let t := qParam (B.den : ℝ) (z : ℂ)
      q ^ B.poleOrder * B.reducedProduct z = B.cuspModel q + t ^ (B.den + 1) * H t := by
  classical
  obtain ⟨A, hA, he⟩ := lvlSixRegularAnalyticJ_eventually_eq_one_add_sq
  choose G hG hG' using fun k : Fin B.den ↦ B.normalizedFactor_eventually hA he k
  obtain ⟨H, hH, hH'⟩ := event_prod_add_pow_mul Finset.univ
    (fun k _ ↦ B.analyticAt_factorModel k) (fun k _ ↦ hG k) (B.den + 1)
  let T : ℍ → ℂ := fun z ↦ qParam (B.den : ℝ) (z : ℂ)
  have ht : Tendsto T atImInfty (𝓝 0) := qParam_tendsto_atImInfty (by exact_mod_cast B.den_pos)
  have hG'' := eventually_all.mpr hG'
  refine ⟨H, hH, ?_⟩
  filter_upwards [hG'', hH'.comp_tendsto ht] with z hZ hW
  change _ = _ at hW
  change qParam 1 (z : ℂ) ^ B.poleOrder * B.reducedProduct z =
    B.cuspModel (qParam 1 (z : ℂ)) + T z ^ (B.den + 1) * H (T z)
  rw [← qParam_natCast_pow _ B.den_pos.ne' z, ← pow_mul, ← B.sum_factorPole,
    ← Finset.prod_pow_eq_pow_sum, reducedProduct, ← Finset.prod_mul_distrib]
  simp_rw [hZ]
  exact hW.trans (congrArg (· + T z ^ (B.den + 1) * H (T z)) (B.prod_factorModel (T z)))
noncomputable def cuspLeading : ℂ :=
  if B.a < B.den then 1 else if B.den < B.a then -1 else B.den
noncomputable def cuspLinear : ℂ :=
  if B.a + 1 = B.den then -1 else if B.den + 1 = B.a then 1 else 0
theorem cuspLeading_ne_zero : B.cuspLeading ≠ 0 := by
  unfold cuspLeading
  split_ifs <;> simp [show B.den ≠ 0 from B.den_pos.ne']
theorem pow_div_eq_pow_pred {q : ℂ} (hq : q ≠ 0) {m : ℕ} (hm : 0 < m) :
    q ^ m / q = q ^ (m - 1) := by
  apply (div_eq_iff hq).mpr
  rw [← pow_succ, Nat.sub_add_cancel hm]
theorem tendsto_cuspModel_sub_leading_div :
    Tendsto (fun q : ℂ ↦ (B.cuspModel q - B.cuspLeading) / q) (𝓝[≠] 0)
      (𝓝 B.cuspLinear) := by
  have hQ : Tendsto (fun q : ℂ ↦ q) (𝓝[≠] (0 : ℂ)) (𝓝 0) := nhdsWithin_le_nhds
  rcases lt_trichotomy B.a B.den with h | h | h
  · have h' : B.den + 1 ≠ B.a := by omega
    simp only [cuspModel, cuspLeading, cuspLinear, h, h', ite_true, ite_false]
    have he : (fun q : ℂ ↦ (1 - q ^ (B.den - B.a) - 1) / q) =ᶠ[𝓝[≠] 0]
        fun q ↦ -q ^ (B.den - B.a - 1) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      change q ≠ 0 at hq
      rw [sub_right_comm, sub_self, zero_sub, neg_div, pow_div_eq_pow_pred hq (by omega)]
    apply Tendsto.congr' he.symm
    convert (hQ.pow (B.den - B.a - 1)).neg using 1
    by_cases hh : B.a + 1 = B.den
    · simp [hh, show B.den - B.a - 1 = 0 by omega]
    · simp [hh, show B.den - B.a - 1 ≠ 0 by omega]
  · simp [cuspModel, cuspLeading, cuspLinear, h]
  · have h' : B.a + 1 ≠ B.den := by omega
    simp only [cuspModel, cuspLeading, cuspLinear, h, h', not_lt_of_ge h.le, ite_true, ite_false]
    have he : (fun q : ℂ ↦ (q ^ (B.a - B.den) - 1 - -1) / q) =ᶠ[𝓝[≠] 0]
        fun q ↦ q ^ (B.a - B.den - 1) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      change q ≠ 0 at hq
      rw [sub_neg_eq_add, sub_add_cancel, pow_div_eq_pow_pred hq (by omega)]
    apply Tendsto.congr' he.symm
    convert (hQ.pow (B.a - B.den - 1)) using 1
    by_cases hh : B.den + 1 = B.a
    · simp [hh, show B.a - B.den - 1 = 0 by omega]
    · simp [hh, show B.a - B.den - 1 ≠ 0 by omega]
theorem tendsto_normalizedProduct_sub_leading_div :
    Tendsto (fun z : ℍ ↦ (qParam 1 (z : ℂ) ^ B.poleOrder * B.reducedProduct z -
      B.cuspLeading) / qParam 1 (z : ℂ)) atImInfty (𝓝 B.cuspLinear) := by
  obtain ⟨H, hH, he⟩ := B.normalizedProduct_eventually_eq_cuspModel
  let T : ℍ → ℂ := fun z ↦ qParam (B.den : ℝ) (z : ℂ)
  let Q : ℍ → ℂ := fun z ↦ qParam 1 (z : ℂ)
  have hT : Tendsto T atImInfty (𝓝 0) := qParam_tendsto_atImInfty (by exact_mod_cast B.den_pos)
  have hQ : Tendsto Q atImInfty (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨qParam_tendsto_atImInfty zero_lt_one,
      .of_forall (fun z ↦ qParam_ne_zero (z : ℂ))⟩
  have hE := hT.mul (hH.continuousAt.tendsto.comp hT)
  have h := (B.tendsto_cuspModel_sub_leading_div.comp hQ).add hE
  simp only [zero_mul, add_zero] at h
  apply Tendsto.congr' _ h
  filter_upwards [he] with z hz
  change (B.cuspModel (Q z) - B.cuspLeading) / Q z + T z * H (T z) =
    (Q z ^ B.poleOrder * B.reducedProduct z - B.cuspLeading) / Q z
  change Q z ^ B.poleOrder * B.reducedProduct z =
    B.cuspModel (Q z) + T z ^ (B.den + 1) * H (T z) at hz
  rw [hz]
  have he' : T z ^ (B.den + 1) = T z * Q z := by
    rw [pow_succ', qParam_natCast_pow _ B.den_pos.ne' z]
  rw [he']
  apply (eq_div_iff (qParam_ne_zero _)).mpr
  rw [add_mul, div_mul_cancel₀ _ (qParam_ne_zero _)]
  ring
end LvlSixDetCuspBlock
end NewmanParity
end P34

section P35
open Complex Filter Function.Periodic Matrix Topology UpperHalfPlane
open scoped MatrixGroups Manifold
namespace NewmanParity
noncomputable def levelThreeAnalyticTDouble (z : ℍ) : ℂ :=
  (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12
noncomputable def lvlSixOrdinaryEta (z : ℍ) : ℂ :=
  levelThreeAnalyticTDouble z / lvlSixAnalyticU z
noncomputable def ordinaryEtaTwo (z : ℍ) : ℂ :=
  levelThreeAnalyticT z / lvlSixAnalyticU z
theorem lvlSixOrdinaryEta_eq_etaRatio (z : ℍ) :
    lvlSixOrdinaryEta z = (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 8 *
      (ModularForm.eta (3 * (z : ℂ)) / ModularForm.eta (z : ℂ)) ^ 4 := by
  have h₁ := ModularForm.eta_ne_zero z.coe_im_pos
  have h₂ : ModularForm.eta (2 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 2 (by norm_num)
  have h₃ : ModularForm.eta (3 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 3 (by norm_num)
  have h₆ : ModularForm.eta (6 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 6 (by norm_num)
  unfold lvlSixOrdinaryEta levelThreeAnalyticTDouble lvlSixAnalyticU
  field_simp [h₁, h₂, h₃, h₆]
theorem lvlSixOrdinaryEta_smul (γ : SL(2, ℤ)) (hγ : (6 : ℤ) ∣ γ 1 0) (z : ℍ) :
    lvlSixOrdinaryEta (γ • z) = lvlSixOrdinaryEta z := by
  simp only [lvlSixOrdinaryEta, levelThreeAnalyticTDouble, levelThreeAnalyticT_double_smul γ hγ,
    lvlSixAnalyticU_smul γ hγ]
theorem ordinaryEta_mul_two (z : ℍ) :
    lvlSixOrdinaryEta z * ordinaryEtaTwo z = lvlSixAnalyticU z := by
  have hU := lvlSixAnalyticU_ne_zero z
  unfold lvlSixOrdinaryEta ordinaryEtaTwo
  have hp : levelThreeAnalyticT z * levelThreeAnalyticTDouble z = lvlSixAnalyticU z ^ 3 :=
    levelThreeAnalyticT_mul_double z
  rw [div_mul_div_comm, mul_comm (levelThreeAnalyticTDouble z), hp]
  field_simp
theorem ordinaryEta_add_two (z : ℍ) :
    lvlSixOrdinaryEta z + ordinaryEtaTwo z = lvlSixAnalyticU z + 9 := by
  have hU := lvlSixAnalyticU_ne_zero z
  unfold lvlSixOrdinaryEta ordinaryEtaTwo
  have hs : levelThreeAnalyticT z + levelThreeAnalyticTDouble z =
      lvlSixAnalyticU z ^ 2 + 9 * lvlSixAnalyticU z := levelThreeAnalyticT_sum_double z
  rw [← add_div, add_comm (levelThreeAnalyticTDouble z), hs]
  field_simp
theorem lvlSixOrdinaryEta_ne_zero (z : ℍ) : lvlSixOrdinaryEta z ≠ 0 :=
  div_ne_zero (analyticT_double_ne_zero z) (lvlSixAnalyticU_ne_zero z)
theorem ordinaryEtaTwo_ne_zero (z : ℍ) : ordinaryEtaTwo z ≠ 0 :=
  div_ne_zero (levelThreeAnalyticT_ne_zero z) (lvlSixAnalyticU_ne_zero z)
theorem lvlSixOrdinaryEta_ne_one (z : ℍ) : lvlSixOrdinaryEta z ≠ 1 := by
  intro h
  have hm := ordinaryEta_mul_two z
  have hs := ordinaryEta_add_two z
  rw [h, one_mul] at hm
  rw [h, hm] at hs
  have he : (1 : ℂ) = 9 := by linear_combination hs
  norm_num at he
theorem ordinaryEtaTwo_eq_ratio (z : ℍ) :
    ordinaryEtaTwo z = (lvlSixOrdinaryEta z - 9) / (lvlSixOrdinaryEta z - 1) := by
  apply (eq_div_iff (sub_ne_zero.mpr (lvlSixOrdinaryEta_ne_one z))).mpr
  linear_combination ordinaryEta_mul_two z - ordinaryEta_add_two z
theorem lvlSixAnalyticU_eq_ordinaryEta (z : ℍ) :
    lvlSixAnalyticU z = lvlSixOrdinaryEta z * (lvlSixOrdinaryEta z - 9) /
      (lvlSixOrdinaryEta z - 1) := by
  rw [← ordinaryEta_mul_two z, ordinaryEtaTwo_eq_ratio z, mul_div_assoc]
theorem ordinaryEta_atkinTwo (z : ℍ) :
    lvlSixOrdinaryEta (lvlSixAtkinLehnerTwo z) = ordinaryEtaTwo z := by
  simp only [lvlSixOrdinaryEta, ordinaryEtaTwo, levelThreeAnalyticTDouble,
    levelThreeAnalyticT_double_atkinLehnerTwo, lvlSixAnalyticU_atkinLehnerTwo]
theorem ordinaryEta_atkinThree (z : ℍ) :
    lvlSixOrdinaryEta (lvlSixAtkinLehnerThree z) = 9 / lvlSixOrdinaryEta z := by
  have hU := lvlSixAnalyticU_ne_zero z
  have hT : levelThreeAnalyticTDouble z ≠ 0 := analyticT_double_ne_zero z
  have hd : levelThreeAnalyticTDouble (lvlSixAtkinLehnerThree z) =
      3 ^ (6 : ℕ) / levelThreeAnalyticTDouble z := levelThreeAnalyticT_double_atkinLehnerThree z
  rw [lvlSixOrdinaryEta, hd, lvlSixAnalyticU_atkinLehnerThree, lvlSixOrdinaryEta]
  field_simp [hU, hT]
  ring
theorem lvlSixOrdinaryEta_atkinTwo (z : ℍ) :
    lvlSixOrdinaryEta (lvlSixAtkinLehnerTwo z) =
      (lvlSixOrdinaryEta z - 9) / (lvlSixOrdinaryEta z - 1) :=
  (ordinaryEta_atkinTwo z).trans (ordinaryEtaTwo_eq_ratio z)
theorem lvlSixOrdinaryEta_atkinThree (z : ℍ) :
    lvlSixOrdinaryEta (lvlSixAtkinLehnerThree z) = 9 / lvlSixOrdinaryEta z :=
  ordinaryEta_atkinThree z
theorem ordinaryEta_fricke (z : ℍ) :
    lvlSixOrdinaryEta (lvlSixFricke z) = 9 / ordinaryEtaTwo z := by
  have hU := lvlSixAnalyticU_ne_zero z
  have hT := levelThreeAnalyticT_ne_zero z
  rw [lvlSixFricke_eq_atkinLehner_comp, ordinaryEta_atkinTwo]
  simp only [ordinaryEtaTwo, levelThreeAnalyticT_atkinLehnerThree,
    lvlSixAnalyticU_atkinLehnerThree]
  rw [levelThreeAnalyticT_smul _ (by simp) z, lvlSixAnalyticU_smul _ (by simp) z]
  field_simp [hU, hT]
  ring
theorem lvlSixOrdinaryEta_fricke (z : ℍ) :
    lvlSixOrdinaryEta (lvlSixFricke z) =
      9 * (lvlSixOrdinaryEta z - 1) / (lvlSixOrdinaryEta z - 9) := by
  rw [ordinaryEta_fricke, ordinaryEtaTwo_eq_ratio, div_div_eq_mul_div]
noncomputable def lvlSixOrdinaryX (z : ℍ) : ℂ :=
  lvlSixOrdinaryEta z - 7 / 2
theorem lvlSixOrdinaryX_trace (z : ℍ) :
    lvlSixOrdinaryX z + lvlSixOrdinaryX (lvlSixAtkinLehnerTwo z) +
      lvlSixOrdinaryX (lvlSixAtkinLehnerThree z) + lvlSixOrdinaryX (lvlSixFricke z) =
      lvlSixAnalyticJ z := by
  rw [lvlSixOrdinaryX, lvlSixOrdinaryX, lvlSixOrdinaryX, lvlSixOrdinaryX,
    ordinaryEta_atkinTwo, ordinaryEta_atkinThree, ordinaryEta_fricke, lvlSixAnalyticJ]
  have hi : 9 / lvlSixOrdinaryEta z + 9 / ordinaryEtaTwo z =
      9 + 81 / lvlSixAnalyticU z := by
    rw [div_add_div _ _ (lvlSixOrdinaryEta_ne_zero z) (ordinaryEtaTwo_ne_zero z),
      ordinaryEta_mul_two z, mul_comm (lvlSixOrdinaryEta z) 9, ← mul_add,
      add_comm (ordinaryEtaTwo z), ordinaryEta_add_two z]
    field_simp [lvlSixAnalyticU_ne_zero z]
    ring
  linear_combination ordinaryEta_add_two z + hi
noncomputable def lvlSixOrdinaryRegularEta (t : ℂ) : ℂ :=
  etaRatioAnalytic 2 t ^ 12 / lvlSixRegularAnalyticU t
theorem regularU_zero : lvlSixRegularAnalyticU 0 = 1 := by
  simp [lvlSixRegularAnalyticU, etaProductAnalytic]
theorem qParam_mul_lvlSixOrdinaryEta (z : ℍ) :
    qParam 1 (z : ℂ) * lvlSixOrdinaryEta z = lvlSixOrdinaryRegularEta (qParam 1 (z : ℂ)) := by
  rw [lvlSixOrdinaryEta, lvlSixOrdinaryRegularEta,
    ← qParam_sq_mul_doubleLevelThreeAnalyticT z, ← qParam_mul_lvlSixAnalyticU z]
  change _ = (qParam 1 (z : ℂ) ^ 2 * levelThreeAnalyticTDouble z) /
    (qParam 1 (z : ℂ) * lvlSixAnalyticU z)
  field_simp [qParam_ne_zero _, lvlSixAnalyticU_ne_zero z]
theorem analyticAt_lvlSixOrdinaryRegularEta :
    AnalyticAt ℂ lvlSixOrdinaryRegularEta 0 :=
  ((analyticAt_etaRatioAnalytic 2 (by decide)).fun_pow 12).fun_div
    analyticAt_lvlSixRegularAnalyticU (regularU_zero ▸ one_ne_zero)
theorem lvlSixOrdinaryRegularEta_zero : lvlSixOrdinaryRegularEta 0 = 1 := by
  simp [lvlSixOrdinaryRegularEta, regularU_zero, etaRatioAnalytic, etaProductAnalytic]
theorem mdifferentiable_lvlSixOrdinaryEta : MDiff lvlSixOrdinaryEta := by
  apply UpperHalfPlane.mdifferentiable_iff.mpr
  intro w hw
  let z : ℍ := ⟨w, hw⟩
  have hη (k : ℝ) (hk : 0 < k) := eta_mul_differentiable hw hk
  have h₂ : DifferentiableAt ℂ (fun t : ℂ ↦ ModularForm.eta (2 * t)) w := by
    simpa using hη 2 (by norm_num)
  have h₃ : DifferentiableAt ℂ (fun t : ℂ ↦ ModularForm.eta (3 * t)) w := by
    simpa using hη 3 (by norm_num)
  have h₆ : DifferentiableAt ℂ (fun t : ℂ ↦ ModularForm.eta (6 * t)) w := by
    simpa using hη 6 (by norm_num)
  have h₆₀ : ModularForm.eta (6 * w) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 6 (by norm_num)
  have h₁ := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw
  have h := (((h₂.div h₆ h₆₀).pow 8).mul
    ((h₃.div h₁ (ModularForm.eta_ne_zero hw)).pow 4)).differentiableWithinAt
      (s := upperHalfPlaneSet)
  refine h.congr (fun v hv ↦ ?_) ?_
  · rw [Function.comp_apply, ofComplex_apply_of_im_pos hv]
    exact lvlSixOrdinaryEta_eq_etaRatio ⟨v, hv⟩
  · rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact lvlSixOrdinaryEta_eq_etaRatio ⟨w, hw⟩
theorem deriv_regularU_zero : deriv lvlSixRegularAnalyticU 0 = -4 := by
  obtain ⟨H, hH, he⟩ := lvlSixRegularAnalyticJ_eventually_eq_one_add_sq
  have hconst := (((hasDerivAt_id (0 : ℂ)).pow 2).mul
    hH.differentiableAt.hasDerivAt).const_add 1
  have hzero : deriv lvlSixRegularAnalyticJ 0 = 0 := by
    simpa [zero_pow (by decide : (2 : ℕ) ≠ 0)] using he.deriv_eq.trans hconst.deriv
  have hq := hasDerivAt_id (0 : ℂ)
  have hU := analyticAt_lvlSixRegularAnalyticU.differentiableAt.hasDerivAt
  have h := (hU.add (hq.const_mul 4)).add (((hq.pow 2).const_mul 81).div hU
    (regularU_zero ▸ one_ne_zero))
  change HasDerivAt lvlSixRegularAnalyticJ _ 0 at h
  have hd := h.deriv
  rw [hzero] at hd
  simp [regularU_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hd
  linear_combination -hd
theorem hasDerivAt_etaRatioTwo_zero : HasDerivAt (etaRatioAnalytic 2) 0 0 := by
  have he : etaRatioAnalytic 2 = etaRatioAnalytic 1 ∘ (fun t : ℂ ↦ t ^ (2 : ℕ)) := by
    funext t
    simp [etaRatioAnalytic, ← pow_mul]
  have hq := (hasDerivAt_id (0 : ℂ)).pow 2
  have hr := (analyticAt_etaRatioAnalytic 1 one_ne_zero).differentiableAt.hasDerivAt
  have hr' : HasDerivAt (etaRatioAnalytic 1) (deriv (etaRatioAnalytic 1) 0) ((0 : ℂ) ^ 2) := by
    simpa using hr
  rw [he]
  have H := hr'.comp (h := fun t : ℂ ↦ t ^ 2) (0 : ℂ) hq
  simpa using H
theorem hasDerivAt_lvlSixOrdinaryRegularEta : HasDerivAt lvlSixOrdinaryRegularEta 4 0 := by
  have hr := hasDerivAt_etaRatioTwo_zero.pow 12
  have hU := analyticAt_lvlSixRegularAnalyticU.differentiableAt.hasDerivAt
  have h := hr.div hU (regularU_zero ▸ one_ne_zero)
  change HasDerivAt lvlSixOrdinaryRegularEta _ 0 at h
  simpa [regularU_zero, deriv_regularU_zero, etaRatioAnalytic, etaProductAnalytic] using h
theorem tendsto_lvlSixOrdinaryX_sub_pole :
    Tendsto (fun z : ℍ ↦ lvlSixOrdinaryX z - (qParam 1 (z : ℂ))⁻¹) atImInfty (𝓝 (1 / 2)) := by
  let q (z : ℍ) := qParam 1 (z : ℂ)
  have hq : Tendsto q atImInfty (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨qParam_tendsto_atImInfty zero_lt_one,
      .of_forall fun z ↦ qParam_ne_zero _⟩
  have ht := (hasDerivAt_lvlSixOrdinaryRegularEta.tendsto_slope.comp hq).sub_const (7 / 2)
  rw [show (4 : ℂ) - 7 / 2 = 1 / 2 by norm_num] at ht
  apply ht.congr'
  filter_upwards with z
  change slope lvlSixOrdinaryRegularEta 0 (q z) - 7 / 2 = lvlSixOrdinaryX z - (q z)⁻¹
  rw [slope_def_field, sub_zero, lvlSixOrdinaryRegularEta_zero,
    ← qParam_mul_lvlSixOrdinaryEta z, lvlSixOrdinaryX]
  change (q z * lvlSixOrdinaryEta z - 1) / q z - 7 / 2 =
    lvlSixOrdinaryEta z - 7 / 2 - (q z)⁻¹
  have hqz : q z ≠ 0 := qParam_ne_zero _
  field_simp [hqz]
  ring
noncomputable def lvlSixOrdinaryFiniteCuspValue (i : Fin 3) : ℂ :=
  ![-5 / 2, -7 / 2, 11 / 2] i
noncomputable def lvlSixOrdinaryFiniteCuspFactor (i : Fin 3) (t : ℂ) : ℂ :=
  ![-8 / (lvlSixOrdinaryRegularEta t - t), 9 / lvlSixOrdinaryRegularEta t,
    72 / (lvlSixOrdinaryRegularEta t - 9 * t)] i
theorem analyticAt_lvlSixOrdinaryFiniteCuspFactor (i : Fin 3) :
    AnalyticAt ℂ (lvlSixOrdinaryFiniteCuspFactor i) 0 ∧
      lvlSixOrdinaryFiniteCuspFactor i 0 = ![-8, 9, 72] i := by
  have hA := analyticAt_lvlSixOrdinaryRegularEta
  fin_cases i
  · exact ⟨analyticAt_const.fun_div (hA.fun_sub analyticAt_id) (by
      simp [lvlSixOrdinaryRegularEta_zero]), by
      simp [lvlSixOrdinaryFiniteCuspFactor, lvlSixOrdinaryRegularEta_zero]⟩
  · exact ⟨analyticAt_const.fun_div hA (by simp [lvlSixOrdinaryRegularEta_zero]), by
      simp [lvlSixOrdinaryFiniteCuspFactor, lvlSixOrdinaryRegularEta_zero]⟩
  · exact ⟨analyticAt_const.fun_div
      (hA.fun_sub (analyticAt_const.fun_mul analyticAt_id)) (by
        simp [lvlSixOrdinaryRegularEta_zero]), by
      simp [lvlSixOrdinaryFiniteCuspFactor, lvlSixOrdinaryRegularEta_zero]⟩
theorem lvlSixOrdinaryX_finiteCuspCharts (z : ℍ) :
    let q := qParam 1 (z : ℂ)
    (lvlSixOrdinaryX (lvlSixAtkinLehnerTwo z) =
      lvlSixOrdinaryFiniteCuspValue 0 + q * lvlSixOrdinaryFiniteCuspFactor 0 q) ∧
    (lvlSixOrdinaryX (lvlSixAtkinLehnerThree z) =
      lvlSixOrdinaryFiniteCuspValue 1 + q * lvlSixOrdinaryFiniteCuspFactor 1 q) ∧
    (lvlSixOrdinaryX (lvlSixFricke z) =
      lvlSixOrdinaryFiniteCuspValue 2 + q * lvlSixOrdinaryFiniteCuspFactor 2 q) := by
  let t := qParam 1 (z : ℂ)
  let x := lvlSixOrdinaryEta z
  let R := lvlSixOrdinaryRegularEta t
  have hR : R = t * x := (qParam_mul_lvlSixOrdinaryEta z).symm
  have hx : x ≠ 0 := lvlSixOrdinaryEta_ne_zero z
  have hx₁ : x - 1 ≠ 0 := sub_ne_zero.mpr (lvlSixOrdinaryEta_ne_one z)
  have hx₉ : x - 9 ≠ 0 := by
    intro he
    apply ordinaryEtaTwo_ne_zero z
    rw [ordinaryEtaTwo_eq_ratio, show lvlSixOrdinaryEta z - 9 = 0 from he, zero_div]
  have hq : t ≠ 0 := qParam_ne_zero _
  rw [lvlSixOrdinaryX, lvlSixOrdinaryX, lvlSixOrdinaryX,
    lvlSixOrdinaryEta_atkinTwo, lvlSixOrdinaryEta_atkinThree, lvlSixOrdinaryEta_fricke]
  change (x - 9) / (x - 1) - 7 / 2 = -5 / 2 + t * (-8 / (R - t)) ∧
    9 / x - 7 / 2 = -7 / 2 + t * (9 / R) ∧
    9 * (x - 1) / (x - 9) - 7 / 2 = 11 / 2 + t * (72 / (R - 9 * t))
  have h₁ : R - t = t * (x - 1) := by rw [hR]; ring
  have h₉ : R - 9 * t = t * (x - 9) := by rw [hR]; ring
  constructor
  · rw [h₁]
    field_simp [hx₁, hq]
    ring
  constructor
  · rw [hR]
    field_simp [hx, hq]
    ring
  · rw [h₉]
    field_simp [hx₉, hq]
    ring
end NewmanParity
end P35

section P36
open Complex UpperHalfPlane ModularGroup Topology Set
open scoped MatrixGroups Manifold
namespace NewmanParity
theorem gamma0Six_properlyDiscontinuous :
    ProperlyDiscontinuousSMul (CongruenceSubgroup.Gamma0 6) ℍ where
  finite_disjoint_inter_image := by
    intro K L hK hL
    let := sl₂z_properlyDiscontinuous
    exact Set.Finite.preimage (f := fun g : CongruenceSubgroup.Gamma0 6 ↦ g.val) Subtype.val_injective.injOn
      (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := SL(2, ℤ)) hK hL)
theorem gamma0Six_continuousConstSMul :
    ContinuousConstSMul (CongruenceSubgroup.Gamma0 6) ℍ where
  continuous_const_smul γ := by
    let g : lvlSixProjectiveGroup := ⟨lvlSixGammaPerm γ, lvlSixGammaPerm_mem γ⟩
    exact continuous_const_smul g
abbrev LvlSixOrdinaryOrbit := Quotient (MulAction.orbitRel (CongruenceSubgroup.Gamma0 6) ℍ)
theorem ordinaryOrbit_t2 : T2Space LvlSixOrdinaryOrbit := by
  let := gamma0Six_properlyDiscontinuous
  let := gamma0Six_continuousConstSMul
  infer_instance
noncomputable def lvlSixOrdinaryOrbitEta : LvlSixOrdinaryOrbit → ℂ :=
  Quotient.lift lvlSixOrdinaryEta (by
    rintro z w ⟨γ, hγ⟩
    change γ.val • w = z at hγ
    rw [← hγ, lvlSixOrdinaryEta_smul _
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property))])
@[simp] theorem lvlSixOrdinaryOrbitEta_mk (z : ℍ) :
    lvlSixOrdinaryOrbitEta (Quotient.mk _ z) = lvlSixOrdinaryEta z := rfl
theorem ordinaryEta_T_inv (z : ℍ) : lvlSixOrdinaryEta (T⁻¹ • z) = lvlSixOrdinaryEta z :=
  lvlSixOrdinaryEta_smul _ (by simp) z
theorem ordinaryEta_normalForm (z : ℍ) (b c : Bool) :
    lvlSixOrdinaryEta (lvlSixAtkinRepresentative b c z) =
      match b, c with
      | false, false => lvlSixOrdinaryEta z
      | true, false => (lvlSixOrdinaryEta z - 9) / (lvlSixOrdinaryEta z - 1)
      | false, true => 9 / lvlSixOrdinaryEta z
      | true, true => 9 * (lvlSixOrdinaryEta z - 1) / (lvlSixOrdinaryEta z - 9) := by
  cases b <;> cases c
  · simp [lvlSixAtkinRepresentative_zero]
  · simpa [lvlSixAtkinRepresentative, optionalAtkin, lvlSixAtkinPerm_true_apply] using
      lvlSixOrdinaryEta_atkinThree z
  · simpa [lvlSixAtkinRepresentative_two, lvlSixAtkinPerm_false_apply] using
      lvlSixOrdinaryEta_atkinTwo z
  · have h := lvlSixOrdinaryEta_fricke (T⁻¹ • z)
    rw [ordinaryEta_T_inv] at h
    simpa [lvlSixFricke_eq_atkinLehner_comp, mul_smul,
      lvlSixAtkinRepresentative, optionalAtkin, Equiv.Perm.mul_apply,
      lvlSixAtkinPerm_false_apply, lvlSixAtkinPerm_true_apply] using h
open Polynomial in
noncomputable def atkinFixedPolynomial : ℂ[X] :=
  X * (X - 1) * (X - 9) * (X ^ 2 - 2 * X + 9) * (X ^ 2 - 9) * (X ^ 2 - 18 * X + 9)
def ordinaryExceptionalValues : Set ℂ := { t | atkinFixedPolynomial.IsRoot t }
theorem ordinaryExceptionalValues_finite : ordinaryExceptionalValues.Finite := by
  apply Polynomial.finite_setOfPred_isRoot
  intro h
  have h' := congrArg (Polynomial.eval (2 : ℂ)) h
  norm_num [atkinFixedPolynomial] at h'
theorem atkin_is_identity_of_not_exceptional (z : ℍ) (b c : Bool)
    (h : lvlSixOrdinaryEta (lvlSixAtkinRepresentative b c z) = lvlSixOrdinaryEta z)
    (hex : lvlSixOrdinaryEta z ∉ ordinaryExceptionalValues) : b = false ∧ c = false := by
  rw [ordinaryEta_normalForm] at h
  by_contra hn
  apply hex
  change atkinFixedPolynomial.eval (lvlSixOrdinaryEta z) = 0
  set t := lvlSixOrdinaryEta z
  simp only [atkinFixedPolynomial, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_ofNat]
  by_cases ht0 : t = 0
  · simp [ht0]
  by_cases ht1 : t = 1
  · simp [ht1]
  by_cases ht9 : t = 9
  · simp [ht9]
  cases b <;> cases c
  · exact (hn ⟨rfl, rfl⟩).elim
  · have hp : t ^ 2 - 9 = 0 := by
      have hh := (div_eq_iff ht0).mp h
      linear_combination -hh
    simp [hp]
  · have hp : t ^ 2 - 2 * t + 9 = 0 := by
      have hh := (div_eq_iff (sub_ne_zero.mpr ht1)).mp h
      linear_combination -hh
    simp [hp]
  · have hp : t ^ 2 - 18 * t + 9 = 0 := by
      have hh := (div_eq_iff (sub_ne_zero.mpr ht9)).mp h
      linear_combination -hh
    simp [hp]
theorem eq_ordinaryOrbit_of_not_exceptional (z w : ℍ)
    (he : lvlSixOrdinaryEta z = lvlSixOrdinaryEta w)
    (hex : lvlSixOrdinaryEta z ∉ ordinaryExceptionalValues) :
    (Quotient.mk _ w : LvlSixOrdinaryOrbit) = Quotient.mk _ z := by
  have hU : lvlSixAnalyticU z = lvlSixAnalyticU w := by
    simp only [lvlSixAnalyticU_eq_ordinaryEta, he]
  have hJ : lvlSixAnalyticJ z = lvlSixAnalyticJ w := by
    simp only [lvlSixAnalyticJ, hU]
  obtain ⟨g, hg⟩ := (lvlSixAnalyticJ_eq_iff_projective z w).mp hJ
  obtain ⟨γ, b, c, hγ⟩ := lvlSixProjectiveGroup_normalForm g.property
  rw [hγ, Equiv.Perm.mul_apply, lvlSixGammaPerm_apply] at hg
  have hmem : (6 : ℤ) ∣ γ.val 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property)
  have h : lvlSixOrdinaryEta (lvlSixAtkinRepresentative b c z) = lvlSixOrdinaryEta z :=
    (lvlSixOrdinaryEta_smul _ hmem _).symm.trans ((congrArg _ hg).trans he.symm)
  obtain ⟨rfl, rfl⟩ := atkin_is_identity_of_not_exceptional z b c h hex
  rw [lvlSixAtkinRepresentative_zero, Equiv.Perm.one_apply] at hg
  exact Quotient.sound (show MulAction.orbitRel (CongruenceSubgroup.Gamma0 6) ℍ w z from
    ⟨γ, hg⟩)
theorem isOpenMap_lvlSixOrdinaryEta : IsOpenMap lvlSixOrdinaryEta := by
  have hpre : IsPreconnected upperHalfPlaneSet :=
    (convex_halfSpace_im_gt 0).isPreconnected
  have hA : AnalyticOnNhd ℂ (lvlSixOrdinaryEta ∘ ofComplex) upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_lvlSixOrdinaryEta).analyticOnNhd
      isOpen_upperHalfPlaneSet
  have hnot : ¬ ∃ c : ℂ, ∀ w ∈ upperHalfPlaneSet, (lvlSixOrdinaryEta ∘ ofComplex) w = c := by
    rintro ⟨c, hc⟩
    have hU (z : ℍ) : lvlSixAnalyticU z = c * (c - 9) / (c - 1) := by
      rw [lvlSixAnalyticU_eq_ordinaryEta,
        show lvlSixOrdinaryEta z = c by simpa using hc (z : ℂ) z.coe_im_pos]
    have hJ : lvlSixAnalyticJ = fun _ ↦ c * (c - 9) / (c - 1) + 4 +
        81 / (c * (c - 9) / (c - 1)) := by
      funext z
      rw [lvlSixAnalyticJ, hU]
    have h := isOpenMap_lvlSixAnalyticJ.isOpen_range
    rw [hJ, Set.range_const] at h
    exact (not_isOpen_singleton _ h)
  have h := (hA.is_constant_or_isOpen hpre).resolve_left hnot
  intro V hV
  have hV' := h (((↑) : ℍ → ℂ) '' V) (by rintro _ ⟨z, _, rfl⟩; exact z.coe_im_pos)
    (isOpenEmbedding_coe.isOpenMap V hV)
  simpa [image_image, Function.comp_def, ofComplex_apply] using hV'
theorem isOpenMap_lvlSixOrdinaryOrbitEta : IsOpenMap lvlSixOrdinaryOrbitEta := by
  let := gamma0Six_continuousConstSMul
  let mk : ℍ → LvlSixOrdinaryOrbit := Quotient.mk _
  have hmk : IsOpenQuotientMap mk := MulAction.isOpenQuotientMap_quotientMk
  intro V hV
  have h := isOpenMap_lvlSixOrdinaryEta (mk ⁻¹' V) (hV.preimage hmk.continuous)
  have he : lvlSixOrdinaryEta '' (mk ⁻¹' V) = lvlSixOrdinaryOrbitEta '' V := by
    ext c
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mk z, hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := hmk.surjective x
      exact ⟨z, hx, rfl⟩
  rwa [he] at h
theorem injective_lvlSixOrdinaryOrbitEta : Function.Injective lvlSixOrdinaryOrbitEta := by
  let := ordinaryOrbit_t2
  intro x y he
  by_contra hn
  obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hn
  let W := (lvlSixOrdinaryOrbitEta '' U) ∩ (lvlSixOrdinaryOrbitEta '' V)
  have hW : IsOpen W := (isOpenMap_lvlSixOrdinaryOrbitEta _ hU).inter
    (isOpenMap_lvlSixOrdinaryOrbitEta _ hV)
  have hne : W.Nonempty := ⟨_, ⟨x, hx, rfl⟩, ⟨y, hy, he.symm⟩⟩
  obtain ⟨c, ⟨⟨⟨z⟩, hz, hzc⟩, ⟨⟨w⟩, hw, hwc⟩⟩, hc⟩ :=
    (ordinaryExceptionalValues_finite.countable.dense_compl ℝ).inter_open_nonempty _ hW hne
  change lvlSixOrdinaryEta z = c at hzc
  change lvlSixOrdinaryEta w = c at hwc
  change (⟦z⟧ : LvlSixOrdinaryOrbit) ∈ U at hz
  change (⟦w⟧ : LvlSixOrdinaryOrbit) ∈ V at hw
  have h := eq_ordinaryOrbit_of_not_exceptional z w (hzc.trans hwc.symm) (hzc.symm ▸ hc)
  exact (Set.disjoint_left.mp hUV hz) (h ▸ hw)
theorem lvlSixOrdinaryEta_eq_iff_gamma0 (z w : ℍ) :
    lvlSixOrdinaryEta z = lvlSixOrdinaryEta w ↔
      ∃ γ : CongruenceSubgroup.Gamma0 6, γ.val • z = w := by
  constructor
  · intro h
    exact Quotient.exact (injective_lvlSixOrdinaryOrbitEta
      (show lvlSixOrdinaryOrbitEta (Quotient.mk _ w) =
        lvlSixOrdinaryOrbitEta (Quotient.mk _ z) from h.symm))
  · rintro ⟨γ, rfl⟩
    exact (lvlSixOrdinaryEta_smul _
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property))
      _).symm
end NewmanParity
end P36

section P37
open Matrix
open scoped MatrixGroups
namespace NewmanParity
def LvlSixDeterminantMatrix.traceUnit {n : ℕ}
    (A : LvlSixDeterminantMatrix n) : Prop :=
  IsUnit (((A.matrix 0 0 + A.matrix 1 1 : ℤ) : ZMod 6))
theorem zmod6_eq_of_mul_eq_one (a d : ZMod 6) (h : a * d = 1) : a = d := by
  decide +revert
theorem gamma_diagonal_zmod6 (γ : CongruenceSubgroup.Gamma0 6) :
    (γ.val 0 0 : ZMod 6) = (γ.val 1 1 : ZMod 6) ∧ IsUnit (γ.val 0 0 : ZMod 6) := by
  have hc := CongruenceSubgroup.Gamma0_mem.mp γ.property
  have h := congrArg (fun x : ℤ ↦ (x : ZMod 6)) γ.val.det_coe
  rw [Matrix.det_fin_two] at h
  push_cast at h
  rw [hc, mul_zero, sub_zero] at h
  exact ⟨zmod6_eq_of_mul_eq_one _ _ h, IsUnit.of_mul_eq_one _ h⟩
theorem LvlSixDeterminantMatrix.traceUnit_smul_iff {n : ℕ}
    (γ : CongruenceSubgroup.Gamma0 6) (A : LvlSixDeterminantMatrix n) :
    (γ • A).traceUnit ↔ A.traceUnit := by
  have hγ := gamma_diagonal_zmod6 γ
  have hγc := CongruenceSubgroup.Gamma0_mem.mp γ.property
  have hAc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr A.level
  rw [LvlSixDeterminantMatrix.traceUnit, LvlSixDeterminantMatrix.traceUnit, A.smul_matrix,
    Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  push_cast
  simp only [hγc, hAc, mul_zero, zero_mul, add_zero, zero_add, ← hγ.1, ← mul_add]
  refine ⟨?_, hγ.2.mul⟩
  intro hu
  obtain ⟨u, he⟩ := hγ.2
  simpa only [← mul_assoc, ← he, Units.inv_mul, one_mul] using
    u⁻¹.isUnit.mul hu
def lvlSixDeterminantCosetTraceUnit {n : ℕ} (C : LvlSixDeterminantCoset n) : Prop :=
  Quotient.lift (fun A : LvlSixDeterminantMatrix n ↦ A.traceUnit)
    (by
      intro A B h
      obtain ⟨γ, hγ⟩ := h
      exact propext (hγ ▸ B.traceUnit_smul_iff γ)) C
abbrev LvlSixUnitDeterminantCoset (n : ℕ) :=
  { C : LvlSixDeterminantCoset n // lvlSixDeterminantCosetTraceUnit C }
@[simp] theorem lvlSixDeterminantCosetTraceUnit_mk {n : ℕ} (A : LvlSixDeterminantMatrix n) :
    lvlSixDeterminantCosetTraceUnit (Quotient.mk _ A) ↔ A.traceUnit := Iff.rfl
theorem finite_lvlSixUnitDeterminantCoset {n : ℕ} (hn : 0 < n) :
    Finite (LvlSixUnitDeterminantCoset n) := by
  let : Finite (LvlSixDeterminantCoset n) := finite_lvlSixDeterminantCoset hn
  infer_instance
theorem traceUnit_gammaRightMultiply_iff {n : ℕ}
    (γ : CongruenceSubgroup.Gamma0 6) (M : LvlSixDeterminantMatrix n) :
    (gammaRightMultiply γ M).traceUnit ↔ M.traceUnit := by
  change IsUnit (((((M.matrix * γ.val.val) 0 0 + (M.matrix * γ.val.val) 1 1) : ℤ) : ZMod 6))
    ↔ M.traceUnit
  have he : ((((M.matrix * γ.val.val) 0 0 + (M.matrix * γ.val.val) 1 1 : ℤ) : ZMod 6)) =
      (((((γ • M).matrix 0 0 + (γ • M).matrix 1 1) : ℤ) : ZMod 6)) := by
    simpa only [M.smul_matrix, Matrix.trace, Fin.sum_univ_two, Matrix.diag] using
      congrArg (fun t : ℤ ↦ (t : ZMod 6)) (Matrix.trace_mul_comm M.matrix γ.val.val)
  rw [he]
  exact M.traceUnit_smul_iff γ
noncomputable def lvlSixUnitDeterminantGammaRightEquiv {n : ℕ}
    (γ : CongruenceSubgroup.Gamma0 6) :
    LvlSixUnitDeterminantCoset n ≃ LvlSixUnitDeterminantCoset n :=
  (gammaCosetRightEquiv γ).subtypeEquiv (fun C ↦
    Quotient.inductionOn C fun M ↦ (traceUnit_gammaRightMultiply_iff γ M).symm)
theorem LvlSixDeterminantMatrix.trace_atkinConj {n : ℕ}
    (p : Bool) (M : LvlSixDeterminantMatrix n) : (M.atkinConj p).matrix.trace = M.matrix.trace := by
  let W := (genMatrix p).matrix
  have h := congrArg (fun B ↦ Matrix.trace (B * W.adjugate)) (atkinConj_spec p M)
  change (W * (M.atkinConj p).matrix * W.adjugate).trace = (M.matrix * W * W.adjugate).trace at h
  rw [Matrix.trace_mul_comm (W * (M.atkinConj p).matrix), Matrix.mul_assoc,
    ← Matrix.mul_assoc W.adjugate, Matrix.adjugate_mul,
    Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_smul, Matrix.trace_smul] at h
  have hdet : W.det ≠ 0 := by
    rw [show W.det = (genDegree p : ℤ) from (genMatrix p).determinant]
    exact_mod_cast (genDegree_pos p).ne'
  exact mul_left_cancel₀ hdet h
theorem traceUnit_atkinConj_iff {n : ℕ} (p : Bool) (M : LvlSixDeterminantMatrix n) :
    (M.atkinConj p).traceUnit ↔ M.traceUnit := by
  simpa only [LvlSixDeterminantMatrix.traceUnit, Matrix.trace, Fin.sum_univ_two,
    Matrix.diag] using
    congrArg (fun r : ℤ ↦ IsUnit (r : ZMod 6)) (M.trace_atkinConj p) |>.to_iff
noncomputable def lvlSixUnitDeterminantAtkinEquiv {n : ℕ} (p : Bool) :
    LvlSixUnitDeterminantCoset n ≃ LvlSixUnitDeterminantCoset n :=
  (atkinCosetEquiv p).subtypeEquiv (fun C ↦
    Quotient.inductionOn C fun M ↦ (traceUnit_atkinConj_iff p M).symm)
theorem zmod24_sq_of_unit6_small (r : ℤ) (hr : 0 ≤ r) (hr' : r < 24)
    (hu : IsUnit (r : ZMod 6)) : (r : ZMod 24) ^ 2 = 1 := by
  have h : ∀ t : Fin 24, IsUnit ((t.val : ℤ) : ZMod 6) →
      ((t.val : ℤ) : ZMod 24) ^ 2 = 1 := by decide
  have htoNat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
  have ht : r.toNat < 24 := by omega
  exact htoNat ▸ h ⟨r.toNat, ht⟩ (htoNat.symm ▸ hu)
theorem zmod24_sq_of_unit6 (r : ℤ) (hu : IsUnit (r : ZMod 6)) : (r : ZMod 24) ^ 2 = 1 := by
  let s := r % 24
  have h24 : (24 : ℤ) ∣ r - s := by
    refine ⟨r / 24, ?_⟩
    dsimp only [s]
    omega
  have h6 : (6 : ℤ) ∣ r - s := (show (6 : ℤ) ∣ 24 by decide).trans h24
  have hr6 := ((ZMod.intCast_eq_intCast_iff_dvd_sub s r 6).mpr h6).symm
  have hr24 := ((ZMod.intCast_eq_intCast_iff_dvd_sub s r 24).mpr h24).symm
  rw [hr6] at hu
  rw [hr24]
  exact zmod24_sq_of_unit6_small s (Int.emod_nonneg r (by decide))
    (Int.emod_lt_of_pos r (by decide)) hu
theorem sub_trace_sq_eq_neg_one_zmod24 {n : ℕ} (hn : 6 ∣ n) (r : ℤ)
    (hr : IsUnit (r : ZMod 6)) : (((4 * (n : ℤ) - r ^ 2 : ℤ) : ZMod 24)) = -1 := by
  obtain ⟨m, rfl⟩ := hn
  push_cast
  rw [zmod24_sq_of_unit6 r hr]
  ring_nf
  rw [show (24 : ZMod 24) = 0 by decide, mul_zero, add_zero]
end NewmanParity
end P37

section P38
open Matrix UpperHalfPlane
open scoped MatrixGroups BigOperators
namespace NewmanParity
noncomputable def ordinaryCosetImage {n : ℕ} (hn : 0 < n)
    (C : LvlSixDeterminantCoset n) (z : ℍ) : ℂ :=
  Quotient.liftOn C (fun A : LvlSixDeterminantMatrix n ↦
    lvlSixOrdinaryX (A.realMatrix hn • z)) (by
    rintro A B ⟨γ, hγ⟩
    change γ • B = A at hγ
    rw [← hγ, B.realMatrix_smul_smul hn γ z, lvlSixOrdinaryX, lvlSixOrdinaryX,
      lvlSixOrdinaryEta_smul _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (CongruenceSubgroup.Gamma0_mem.mp γ.property))])
noncomputable def lvlSixUnitDeterminantValue {n : ℕ} (hn : 0 < n)
    (C : LvlSixUnitDeterminantCoset n) (z : ℍ) : ℂ := ordinaryCosetImage hn C.val z
@[simp] theorem lvlSixUnitDeterminantValue_mk {n : ℕ} (hn : 0 < n)
    (A : LvlSixDeterminantMatrix n) (hA : A.traceUnit) (z : ℍ) :
    lvlSixUnitDeterminantValue hn
      ⟨Quotient.mk _ A, (lvlSixDeterminantCosetTraceUnit_mk A).mpr hA⟩ z =
      lvlSixOrdinaryX (A.realMatrix hn • z) := by
  unfold lvlSixUnitDeterminantValue ordinaryCosetImage
  rfl
theorem lvlSixUnitDeterminantValue_out {n : ℕ} (hn : 0 < n)
    (C : LvlSixUnitDeterminantCoset n) (z : ℍ) :
    lvlSixUnitDeterminantValue hn C z =
      lvlSixOrdinaryX ((Quotient.out C.val).realMatrix hn • z) := by
  unfold lvlSixUnitDeterminantValue
  conv_lhs => rw [← Quotient.out_eq C.val]
  rfl
noncomputable def lvlSixUnitDeterminantFactor {n : ℕ} (hn : 0 < n)
    (C : LvlSixUnitDeterminantCoset n) (z : ℍ) : ℂ :=
  lvlSixOrdinaryX z - lvlSixUnitDeterminantValue hn C z
noncomputable def lvlSixUnitDeterminantProduct {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ :=
  letI : Finite (LvlSixUnitDeterminantCoset n) := finite_lvlSixUnitDeterminantCoset hn
  letI : Fintype (LvlSixUnitDeterminantCoset n) := Fintype.ofFinite _
  ∏ C : LvlSixUnitDeterminantCoset n, lvlSixUnitDeterminantFactor hn C z
end NewmanParity
end P38

section P39
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
variable {n : ℕ}
theorem LvlSixDeterminantMatrix.coe_realMatrix_smul (A : LvlSixDeterminantMatrix n)
    (hn : 0 < n) (z : ℍ) : (A.realMatrix hn • z : ℍ) =
      ((A.matrix 0 0 : ℂ) * (z : ℂ) + (A.matrix 0 1 : ℂ)) /
        ((A.matrix 1 0 : ℂ) * (z : ℂ) + (A.matrix 1 1 : ℂ)) := by
  have hd : 0 < (A.realMatrix hn).det.val := by
    rw [A.realMatrix_det]
    exact_mod_cast hn
  rw [coe_smul_of_det_pos hd, UpperHalfPlane.num, UpperHalfPlane.denom]
  change (((A.matrix 0 0 : ℝ) : ℂ) * (z : ℂ) + ((A.matrix 0 1 : ℝ) : ℂ)) /
      ((((A.matrix 1 0 : ℝ)) : ℂ) * (z : ℂ) + ((A.matrix 1 1 : ℝ) : ℂ)) = _
  push_cast
  rfl
theorem LvlSixDeterminantMatrix.denom_ne_zero (A : LvlSixDeterminantMatrix n)
    (hn : 0 < n) (z : ℍ) :
    (A.matrix 1 0 : ℂ) * (z : ℂ) + (A.matrix 1 1 : ℂ) ≠ 0 := by
  have h := UpperHalfPlane.denom_ne_zero (A.realMatrix hn) z
  rw [UpperHalfPlane.denom] at h
  change (((A.matrix 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.matrix 1 1 : ℝ) : ℂ)) ≠ 0 at h
  push_cast at h
  exact h
theorem LvlSixDeterminantMatrix.fixed_equations (A : LvlSixDeterminantMatrix n)
    (hn : 0 < n) (z : ℍ) (hz : A.realMatrix hn • z = z) :
    2 * (A.matrix 1 0 : ℝ) * z.re + (A.matrix 1 1 : ℝ) - (A.matrix 0 0 : ℝ) = 0 ∧
    (A.matrix 1 0 : ℝ) * (z.re ^ 2 - z.im ^ 2) +
      ((A.matrix 1 1 : ℝ) - (A.matrix 0 0 : ℝ)) * z.re - (A.matrix 0 1 : ℝ) = 0 := by
  have hfix := congrArg (fun w : ℍ ↦ (w : ℂ)) hz
  rw [A.coe_realMatrix_smul] at hfix
  have h := (div_eq_iff (A.denom_ne_zero hn z)).mp hfix
  have hq : (A.matrix 1 0 : ℂ) * (z : ℂ) ^ 2 +
      ((A.matrix 1 1 : ℂ) - (A.matrix 0 0 : ℂ)) * (z : ℂ) - (A.matrix 0 1 : ℂ) = 0 := by
    linear_combination -h
  have hi : (2 * (A.matrix 1 0 : ℝ) * z.re + (A.matrix 1 1 : ℝ) -
      (A.matrix 0 0 : ℝ)) * z.im = 0 := by
    have hIm := congrArg Complex.im hq
    simp [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.sub_im] at hIm
    linear_combination hIm
  refine ⟨(mul_eq_zero.mp hi).resolve_right z.im_pos.ne', ?_⟩
  have hRe := congrArg Complex.re hq
  simp [pow_two, Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.sub_re] at hRe
  linear_combination hRe
theorem LvlSixDeterminantMatrix.eq_smul_one_of_fixed_of_lowerLeft_eq_zero
    (A : LvlSixDeterminantMatrix n) (hn : 0 < n) (z : ℍ) (hz : A.realMatrix hn • z = z)
    (hc : A.matrix 1 0 = 0) : A.matrix = A.matrix 0 0 • 1 := by
  obtain ⟨hi, hr⟩ := A.fixed_equations hn z hz
  have hda : A.matrix 1 1 = A.matrix 0 0 := by
    have : (A.matrix 1 1 : ℝ) = (A.matrix 0 0 : ℝ) := by simpa [hc, sub_eq_zero] using hi
    exact_mod_cast this
  have hb : A.matrix 0 1 = 0 := by
    have : (A.matrix 0 1 : ℝ) = 0 := by simpa [hc, hda] using hr
    exact_mod_cast this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, hc, hda, hb]
theorem LvlSixDeterminantMatrix.realMatrix_smul_eq_self_of_eq_smul_one
    (A : LvlSixDeterminantMatrix n) (hn : 0 < n) (k : ℤ) (h : A.matrix = k • 1)
    (z : ℍ) : A.realMatrix hn • z = z := by
  apply UpperHalfPlane.ext
  rw [A.coe_realMatrix_smul]
  have h₀ : A.matrix 0 0 = k := by simp [h, Matrix.smul_apply]
  have h₁ : A.matrix 1 1 = k := by simp [h, Matrix.smul_apply]
  have hb : A.matrix 0 1 = 0 := by simp [h, Matrix.smul_apply]
  have hc : A.matrix 1 0 = 0 := by simp [h, Matrix.smul_apply]
  apply (div_eq_iff (A.denom_ne_zero hn z)).mpr
  simp [h₀, h₁, hb, hc, mul_comm]
theorem LvlSixDeterminantMatrix.four_det_sub_trace_sq_of_fixed
    (A : LvlSixDeterminantMatrix n) (hn : 0 < n) (z : ℍ) (hz : A.realMatrix hn • z = z) :
    4 * (n : ℝ) - ((A.matrix 0 0 : ℝ) + (A.matrix 1 1 : ℝ)) ^ 2 =
      4 * (A.matrix 1 0 : ℝ) ^ 2 * z.im ^ 2 := by
  obtain ⟨hi, hr⟩ := A.fixed_equations hn z hz
  have hd := A.determinant
  rw [Matrix.det_fin_two] at hd
  have hdet : (A.matrix 0 0 : ℝ) * (A.matrix 1 1 : ℝ) -
      (A.matrix 0 1 : ℝ) * (A.matrix 1 0 : ℝ) = (n : ℝ) := by exact_mod_cast hd
  linear_combination 4 * (A.matrix 1 0 : ℝ) * hr - 4 * hdet -
    (2 * (A.matrix 1 0 : ℝ) * z.re + (A.matrix 1 1 : ℝ) - (A.matrix 0 0 : ℝ)) * hi
def LvlSixDeterminantMatrix.neg (A : LvlSixDeterminantMatrix n) :
    LvlSixDeterminantMatrix n := by
  refine ⟨-A.matrix, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [Matrix.neg_apply, neg_mul_neg, ← Matrix.det_fin_two, A.determinant]
  · exact dvd_neg.mpr A.level
theorem LvlSixDeterminantMatrix.realMatrix_neg_smul (A : LvlSixDeterminantMatrix n)
    (hn : 0 < n) (z : ℍ) : A.neg.realMatrix hn • z = A.realMatrix hn • z := by
  apply UpperHalfPlane.ext
  rw [A.neg.coe_realMatrix_smul, A.coe_realMatrix_smul]
  simp only [LvlSixDeterminantMatrix.neg, Matrix.neg_apply, Int.cast_neg, neg_mul,
    ← neg_add, neg_div_neg_eq]
end NewmanParity
end P39

section P40
open Matrix UpperHalfPlane
namespace NewmanParity
end NewmanParity
end P40

section P41
open UpperHalfPlane Set
open scoped BigOperators
namespace NewmanParity
theorem analyticAt_finset_prod_and_order {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (z : ℂ) (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun w ↦ ∏ i ∈ s, f i w) z ∧
      analyticOrderAt (fun w ↦ ∏ i ∈ s, f i w) z = ∑ i ∈ s, analyticOrderAt (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · simpa only [Finset.prod_empty] using (analyticAt_const (v := (1 : ℂ)) (x := z))
    · simp only [Finset.prod_empty, Finset.sum_empty, analyticOrderAt_eq_zero]
      exact Or.inr one_ne_zero
  | insert a s ha ih =>
    obtain ⟨hs, horder⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have ha' := hf a (Finset.mem_insert_self a s)
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨ha'.mul hs, ?_⟩
    exact (analyticOrderAt_mul ha' hs).trans (congrArg (analyticOrderAt (f a) z + ·) horder)
end NewmanParity
end P41

section P42
open Complex Filter UpperHalfPlane Set Topology
open scoped Manifold
namespace NewmanParity
end NewmanParity
end P42

section P43
open Complex Filter UpperHalfPlane Topology
open scoped BigOperators
namespace NewmanParity
noncomputable def diagonalCuspQ (z : ℍ) : ℂ := Function.Periodic.qParam 1 (z : ℂ)
end NewmanParity
end P43

section P44
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
theorem LvlSixDeterminantMatrix.eq_smul_one_of_globally_fixed {n : ℕ}
    (A : LvlSixDeterminantMatrix n) (hn : 0 < n) (h : ∀ w : ℍ, A.realMatrix hn • w = w) :
    A.matrix = A.matrix 0 0 • 1 := by
  let i : ℍ := ⟨Complex.I, by simp⟩
  let j : ℍ := ⟨1 + Complex.I, by simp⟩
  have hi := (A.fixed_equations hn i (h i)).1
  have hj := (A.fixed_equations hn j (h j)).1
  have hir : i.re = 0 := Complex.I_re
  have hjr : j.re = 1 := by simp [j, UpperHalfPlane.re]
  rw [hir] at hi
  rw [hjr] at hj
  have hc : (A.matrix 1 0 : ℝ) = 0 := by
    linear_combination (1 / 2 : ℝ) * (hj - hi)
  exact A.eq_smul_one_of_fixed_of_lowerLeft_eq_zero hn i (h i) (by exact_mod_cast hc)
theorem LvlSixDeterminantMatrix.eq_of_fixed_of_coset_eq {n : ℕ} (hn : 0 < n)
    (A B : LvlSixDeterminantMatrix n) (z : ℍ)
    (ha : A.realMatrix hn • z = z) (hb : B.realMatrix hn • z = z)
    (ha₁ : 0 < A.matrix 1 0) (hb₁ : 0 < B.matrix 1 0)
    (h : (Quotient.mk _ A : LvlSixDeterminantCoset n) = Quotient.mk _ B) : A = B := by
  obtain ⟨g, hg⟩ := Quotient.exact h
  change g • B = A at hg
  have hfix : lvlSixGammaPerm g z = z := by
    rw [lvlSixGammaPerm_apply]
    calc
      _ = (g : SL(2, ℤ)) • (B.realMatrix hn • z) := congrArg ((g : SL(2, ℤ)) • ·) hb.symm
      _ = z := (B.realMatrix_smul_smul hn g z).symm.trans (hg ▸ ha)
  have hperm := lvlSixGammaPerm_eq_one_of_fix g z hfix
  let G : LvlSixDeterminantMatrix 1 :=
    ⟨g.val, g.val.det_coe, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (CongruenceSubgroup.Gamma0_mem.mp g.property)⟩
  have hG (w : ℍ) : G.realMatrix Nat.one_pos • w = w := by
    have hh : (g : SL(2, ℤ)) • w = w := by
      rw [← lvlSixGammaPerm_apply, hperm, Equiv.Perm.one_apply]
    have hreal : G.realMatrix Nat.one_pos = Matrix.SpecialLinearGroup.mapGL ℝ g.val := by
      apply Units.ext
      rfl
    rw [hreal]
    exact hh
  let k := G.matrix 0 0
  have hk : G.matrix = k • 1 := G.eq_smul_one_of_globally_fixed Nat.one_pos hG
  have hk₁ : k ^ 2 = 1 := by
    have hdet : G.matrix.det = 1 := G.determinant
    rw [hk, Matrix.det_fin_two] at hdet
    simpa [Matrix.smul_apply, pow_two] using hdet
  have hmat : A.matrix = k • B.matrix := by
    rw [← hg, B.smul_matrix]
    change G.matrix * B.matrix = _
    rw [hk, Matrix.smul_mul, Matrix.one_mul]
  have he : k = 1 := by
    rcases sq_eq_one_iff.mp hk₁ with h | h
    · exact h
    · have hbad : A.matrix 1 0 = k * B.matrix 1 0 :=
        congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X 1 0) hmat
      rw [h, neg_one_mul] at hbad
      omega
  apply LvlSixDeterminantMatrix.ext
  simpa [he] using hmat
end NewmanParity
end P44

section P45
open Filter Polynomial Topology UpperHalfPlane
open scoped BigOperators
namespace NewmanParity
end NewmanParity
end P45

section P46
open Complex Filter Matrix UpperHalfPlane Set Topology
open scoped MatrixGroups ComplexConjugate
namespace NewmanParity
noncomputable def realMobiusChart (A : GL (Fin 2) ℝ) (w : ℂ) : ℂ :=
  UpperHalfPlane.num A w / UpperHalfPlane.denom A w
theorem realMobiusChart_coe {A : GL (Fin 2) ℝ} (hA : 0 < A.det.val) (z : ℍ) :
    realMobiusChart A (z : ℂ) = (A • z : ℍ) := (coe_smul_of_det_pos hA z).symm
theorem cayley_conj_ne (z w : ℍ) : (w : ℂ) ≠ conj (z : ℂ) := by
  intro h
  have he := congrArg Complex.im h
  rw [Complex.conj_im] at he
  linarith [z.coe_im_pos, w.coe_im_pos]
noncomputable def fixedCayley (z : ℍ) (w : ℂ) : ℂ :=
  (w - (z : ℂ)) / (w - conj (z : ℂ))
noncomputable def fixedMobiusMultiplier (A : GL (Fin 2) ℝ) (z : ℍ) : ℂ :=
  UpperHalfPlane.denom A (conj (z : ℂ)) / UpperHalfPlane.denom A (z : ℂ)
theorem fixedMobius_equations (A : GL (Fin 2) ℝ) (hA : 0 < A.det.val)
    (z : ℍ) (hz : A • z = z) (w : ℂ) :
    UpperHalfPlane.num A w - (z : ℂ) * UpperHalfPlane.denom A w =
      UpperHalfPlane.denom A (conj (z : ℂ)) * (w - (z : ℂ)) ∧
    UpperHalfPlane.num A w - conj (z : ℂ) * UpperHalfPlane.denom A w =
      UpperHalfPlane.denom A (z : ℂ) * (w - conj (z : ℂ)) := by
  let a : ℂ := A 0 0
  let b : ℂ := A 0 1
  let c : ℂ := A 1 0
  let d : ℂ := A 1 1
  let Z : ℂ := (z : ℂ)
  have h := congrArg ((↑) : ℍ → ℂ) hz
  rw [coe_smul_of_det_pos hA] at h
  have he : a * Z + b = Z * (c * Z + d) := (div_eq_iff (denom_ne_zero A z)).mp h
  have he' : a * conj Z + b = conj Z * (c * conj Z + d) := by
    have h' := congrArg (starRingEnd ℂ) he
    simpa only [map_add, map_mul, a, b, c, d, Complex.conj_ofReal] using h'
  have hlin : a - d - c * (Z + conj Z) = 0 := by
    have h' : (a - d - c * (Z + conj Z)) * (Z - conj Z) = 0 := by
      linear_combination he - he'
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr (cayley_conj_ne z z))
  change a * w + b - Z * (c * w + d) = (c * conj Z + d) * (w - Z) ∧
    a * w + b - conj Z * (c * w + d) = (c * Z + d) * (w - conj Z)
  constructor
  · linear_combination he + (w - Z) * hlin
  · linear_combination he' + (w - conj Z) * hlin
theorem analyticAt_realMobiusChart (A : GL (Fin 2) ℝ) (z : ℍ) :
    AnalyticAt ℂ (realMobiusChart A) (z : ℂ) :=
  ((analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const).fun_div
    ((analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const) (denom_ne_zero A z)
theorem hasDerivAt_realMobiusChart_fixed (A : GL (Fin 2) ℝ) (hA : 0 < A.det.val)
    (z : ℍ) (hz : A • z = z) :
    HasDerivAt (realMobiusChart A) (fixedMobiusMultiplier A z) (z : ℂ) := by
  let Z : ℂ := (z : ℂ)
  have hd : UpperHalfPlane.denom A Z ≠ 0 := denom_ne_zero A z
  have hda : AnalyticAt ℂ (UpperHalfPlane.denom A) Z :=
    (analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const
  have dh : HasDerivAt (fun w : ℂ ↦ (w - Z) * UpperHalfPlane.denom A (conj Z))
      (UpperHalfPlane.denom A (conj Z)) Z := by
    simpa using (((hasDerivAt_id Z).sub_const Z).mul_const (UpperHalfPlane.denom A (conj Z)))
  have h := (dh.div hda.differentiableAt.hasDerivAt hd).add_const Z
  simp only [sub_self, zero_mul, sub_zero] at h
  have hh : (UpperHalfPlane.denom A (conj Z) * UpperHalfPlane.denom A Z) /
      UpperHalfPlane.denom A Z ^ 2 = fixedMobiusMultiplier A z := by
    rw [fixedMobiusMultiplier]
    field_simp [hd]
    ring
  rw [hh] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [hda.continuousAt.eventually_ne hd] with w hw
  have hx := (fixedMobius_equations A hA z hz w).1
  change num A w / denom A w = (w - Z) * denom A (conj Z) / denom A w + Z
  field_simp [hw]
  linear_combination hx
end NewmanParity
end P46

section P47
open Complex Filter Matrix UpperHalfPlane Set Topology
open scoped MatrixGroups ComplexConjugate
namespace NewmanParity
theorem LvlSixDeterminantMatrix.realMatrix_det_pos {n : ℕ}
    (A : LvlSixDeterminantMatrix n) (hn : 0 < n) : 0 < (A.realMatrix hn).det.val := by
  rw [A.realMatrix_det]
  exact_mod_cast hn
theorem LvlSixDeterminantMatrix.realMatrix_denom {n : ℕ}
    (A : LvlSixDeterminantMatrix n) (hn : 0 < n) (w : ℂ) :
    denom (A.realMatrix hn) w = (A.matrix 1 0 : ℂ) * w + (A.matrix 1 1 : ℂ) := by
  change (((A.matrix 1 0 : ℝ) : ℂ) * w + ((A.matrix 1 1 : ℝ) : ℂ)) = _
  push_cast
  rfl
theorem LvlSixDeterminantMatrix.lowerLeft_smul_eq_of_same_fixed_action {n m : ℕ}
    (A : LvlSixDeterminantMatrix n) (B : LvlSixDeterminantMatrix m)
    (hn : 0 < n) (hm : 0 < m) (z : ℍ) (hAz : A.realMatrix hn • z = z)
    (hBz : B.realMatrix hm • z = z)
    (he : ∀ w : ℍ, A.realMatrix hn • w = B.realMatrix hm • w) :
    B.matrix 1 0 • A.matrix = A.matrix 1 0 • B.matrix := by
  let P := A.realMatrix hn
  let Q := B.realMatrix hm
  let x : ℂ := z
  have h : realMobiusChart P =ᶠ[𝓝 x] realMobiusChart Q := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
    let τ : ℍ := ⟨w, hw⟩
    change realMobiusChart P (τ : ℂ) = realMobiusChart Q (τ : ℂ)
    rw [realMobiusChart_coe (A.realMatrix_det_pos hn),
      realMobiusChart_coe (B.realMatrix_det_pos hm), he τ]
  have hmul := h.deriv_eq
  rw [(hasDerivAt_realMobiusChart_fixed P (A.realMatrix_det_pos hn) z hAz).deriv,
    (hasDerivAt_realMobiusChart_fixed Q (B.realMatrix_det_pos hm) z hBz).deriv] at hmul
  dsimp only [fixedMobiusMultiplier, P, Q] at hmul
  have he' := (div_eq_div_iff (UpperHalfPlane.denom_ne_zero P z)
    (UpperHalfPlane.denom_ne_zero Q z)).mp hmul
  rw [A.realMatrix_denom hn, A.realMatrix_denom hn, B.realMatrix_denom hm,
    B.realMatrix_denom hm] at he'
  have hx : x - conj x ≠ 0 := by
    intro hh
    have hi := congrArg Complex.im (sub_eq_zero.mp hh)
    rw [Complex.conj_im] at hi
    linarith [z.coe_im_pos]
  have hd : B.matrix 1 0 * A.matrix 1 1 = A.matrix 1 0 * B.matrix 1 1 := by
    have hh : (x - conj x) * ((B.matrix 1 0 : ℂ) * A.matrix 1 1 -
        (A.matrix 1 0 : ℂ) * B.matrix 1 1) = 0 := by
      linear_combination he'
    have hh' := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hx)
    exact_mod_cast hh'
  obtain ⟨hA₀, hA₁⟩ := A.fixed_equations hn z hAz
  obtain ⟨hB₀, hB₁⟩ := B.fixed_equations hm z hBz
  have hd' : (B.matrix 1 0 : ℝ) * A.matrix 1 1 = (A.matrix 1 0 : ℝ) * B.matrix 1 1 := by
    exact_mod_cast hd
  have ha' : (B.matrix 1 0 : ℝ) * A.matrix 0 0 = (A.matrix 1 0 : ℝ) * B.matrix 0 0 := by
    linear_combination -(B.matrix 1 0 : ℝ) * hA₀ + (A.matrix 1 0 : ℝ) * hB₀ + hd'
  have hb' : (B.matrix 1 0 : ℝ) * A.matrix 0 1 = (A.matrix 1 0 : ℝ) * B.matrix 0 1 := by
    linear_combination -(B.matrix 1 0 : ℝ) * hA₁ + (A.matrix 1 0 : ℝ) * hB₁ + z.re * (hd' - ha')
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · exact_mod_cast ha'
  · exact_mod_cast hb'
  · exact mul_comm _ _
  · exact hd
theorem lvlSixAtkinDegree_int_squarefree (b c : Bool) :
    Squarefree (lvlSixAtkinDegree b c : ℤ) := by
  have h : Squarefree (6 : ℤ) := by
    rw [← Int.squarefree_natAbs]
    change Squarefree (2 * 3 : ℕ)
    exact Nat.squarefree_mul_iff.mpr
      ⟨by decide, (by decide : Nat.Prime 2).squarefree, (by decide : Nat.Prime 3).squarefree⟩
  exact h.squarefree_of_dvd (lvlSixAtkinDegree_dvd_six b c)
theorem lvlSixAtkinBranch_eq_of_same_fixed_action {n : ℕ} (hn : 0 < n)
    {b c b' c' : Bool}
    (A : LvlSixDeterminantMatrix (lvlSixAtkinDegree b c * n))
    (B : LvlSixDeterminantMatrix (lvlSixAtkinDegree b' c' * n))
    (z : ℍ) (ha : 0 < A.matrix 1 0) (hb : 0 < B.matrix 1 0)
    (hAz : A.realMatrix (Nat.mul_pos (lvlSixAtkinDegree_pos b c) hn) • z = z)
    (hBz : B.realMatrix (Nat.mul_pos (lvlSixAtkinDegree_pos b' c') hn) • z = z)
    (he : ∀ w : ℍ, A.realMatrix (Nat.mul_pos (lvlSixAtkinDegree_pos b c) hn) • w =
      B.realMatrix (Nat.mul_pos (lvlSixAtkinDegree_pos b' c') hn) • w) :
    b = b' ∧ c = c' ∧ A.matrix = B.matrix := by
  have hscale := A.lowerLeft_smul_eq_of_same_fixed_action B _ _ z hAz hBz he
  have hd := congrArg Matrix.det hscale
  rw [Matrix.det_smul, Matrix.det_smul, Fintype.card_fin, A.determinant, B.determinant,
    Nat.cast_mul, Nat.cast_mul] at hd
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsq : B.matrix 1 0 ^ 2 * (lvlSixAtkinDegree b c : ℤ) =
      A.matrix 1 0 ^ 2 * (lvlSixAtkinDegree b' c' : ℤ) := by
    apply mul_right_cancel₀ hn'
    simpa only [mul_assoc] using hd
  have hd' : (lvlSixAtkinDegree b c : ℤ) = lvlSixAtkinDegree b' c' := by
    have chk : ∀ (i j k l : Bool), IsSquare ((lvlSixAtkinDegree i j : ℤ) *
        lvlSixAtkinDegree k l) → (lvlSixAtkinDegree i j : ℤ) = lvlSixAtkinDegree k l := by
      intro i j k l hh
      obtain ⟨w,hw⟩ := hh
      have hb : ∀ (i j k l : Bool), (lvlSixAtkinDegree i j : ℤ) * lvlSixAtkinDegree k l ≤ 36 := by decide
      have hsmall : -6 ≤ w ∧ w ≤ 6 := by
        have hq := hb i j k l
        constructor <;> nlinarith
      have fin : ∀ (i j k l : Bool) (z : Fin 13),
          (lvlSixAtkinDegree i j : ℤ) * lvlSixAtkinDegree k l =
            ((z.val : ℤ)-6)*((z.val : ℤ)-6) →
          (lvlSixAtkinDegree i j : ℤ) = lvlSixAtkinDegree k l := by decide
      apply fin i j k l ⟨(w+6).toNat,by omega⟩
      change _ = (((w+6).toNat : ℤ)-6)*(((w+6).toNat : ℤ)-6)
      rwa [show ((w+6).toNat : ℤ)-6 = w by omega]
    apply chk
    have eq : (B.matrix 1 0 : ℚ)^2 * (lvlSixAtkinDegree b c : ℚ) =
        (A.matrix 1 0 : ℚ)^2 * (lvlSixAtkinDegree b' c' : ℚ) := by exact_mod_cast hsq
    rw [← Rat.isSquare_intCast_iff, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
    refine ⟨(A.matrix 1 0 : ℚ) * lvlSixAtkinDegree b' c' / (B.matrix 1 0 : ℚ), ?_⟩
    have hnz : (B.matrix 1 0 : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    field_simp
    <;> linear_combination (lvlSixAtkinDegree b' c' : ℚ) * eq
  have hAB : A.matrix 1 0 = B.matrix 1 0 := by
    rw [← hd'] at hsq
    have hp : (lvlSixAtkinDegree b c : ℤ) ≠ 0 := by
      exact_mod_cast (lvlSixAtkinDegree_pos b c).ne'
    have ht := mul_right_cancel₀ hp hsq
    nlinarith [sq_nonneg (A.matrix 1 0 - B.matrix 1 0)]
  have hm : A.matrix = B.matrix := by
    rw [hAB] at hscale
    ext i j
    exact mul_left_cancel₀ hb.ne'
      (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M i j) hscale)
  have hpair : (b, c) = (b', c') := by
    cases b <;> cases c <;> cases b' <;> cases c'
    all_goals first | rfl | norm_num [lvlSixAtkinDegree] at hd'
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair, hm⟩
end NewmanParity
end P47

section P48
open Filter Complex UpperHalfPlane Set Topology Matrix
open scoped MatrixGroups BigOperators ComplexConjugate
namespace NewmanParity
end NewmanParity
end P48

section P49
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
theorem gamma_mul_optionalAtkin (p t : Bool) (g : CongruenceSubgroup.Gamma0 6) :
    ∃ h : CongruenceSubgroup.Gamma0 6, lvlSixGammaPerm g * optionalAtkin p t =
      optionalAtkin p t * lvlSixGammaPerm h := by
  cases t
  · exact ⟨g, by simp [optionalAtkin]⟩
  · obtain ⟨h, hh⟩ := lvlSixAtkinPerm_mul_gamma0 p g⁻¹
    refine ⟨h⁻¹, ?_⟩
    have hi := congrArg Inv.inv hh
    simpa only [_root_.mul_inv_rev, ← map_inv, inv_inv, lvlSixAtkinPerm_inv, optionalAtkin,
      ite_true] using hi
theorem lvlSixProjectiveGroup_rightNormalForm (g : lvlSixProjectiveGroup) :
    ∃ (δ : CongruenceSubgroup.Gamma0 6) (b c : Bool),
      g.val = lvlSixAtkinRepresentative b c * lvlSixGammaPerm δ := by
  obtain ⟨γ, b, c, hg⟩ := lvlSixProjectiveGroup_normalForm g.property
  obtain ⟨γ₂, h₂⟩ := gamma_mul_optionalAtkin false b γ
  obtain ⟨γ₃, h₃⟩ := gamma_mul_optionalAtkin true c γ₂
  exact ⟨γ₃, b, c, by rw [hg, lvlSixAtkinRepresentative, ← mul_assoc, h₂, mul_assoc, h₃,
    ← mul_assoc]⟩
theorem LvlSixDeterminantMatrix.neg_coset {n : ℕ} (D : LvlSixDeterminantMatrix n) :
    (Quotient.mk _ D.neg : LvlSixDeterminantCoset n) = Quotient.mk _ D := by
  let G : SL(2, ℤ) := -1
  let g : CongruenceSubgroup.Gamma0 6 := ⟨G, CongruenceSubgroup.Gamma0_mem.mpr (by
    simp [G])⟩
  apply Quotient.sound
  refine ⟨g, LvlSixDeterminantMatrix.ext ?_⟩
  rw [D.smul_matrix]
  change -(1 : Matrix (Fin 2) (Fin 2) ℤ) * D.matrix = -D.matrix
  simp
theorem lvlSixAtkinIntegral_mul_injective (b c : Bool) (n : ℕ) :
    Function.Injective (fun D : LvlSixDeterminantMatrix n ↦
      (lvlSixAtkinIntegral b c).mul D) := by
  intro D E h
  let W := (lvlSixAtkinIntegral b c).matrix
  have he := congrArg (fun X ↦ W.adjugate * X.matrix) h
  change W.adjugate * (W * D.matrix) = W.adjugate * (W * E.matrix) at he
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, (lvlSixAtkinIntegral b c).determinant] at he
  apply LvlSixDeterminantMatrix.ext
  ext i j
  have hn : ((lvlSixAtkinDegree b c : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (lvlSixAtkinDegree_pos b c).ne'
  exact mul_left_cancel₀ hn (congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X i j) he)
structure LvlSixNormalizedTwistedFixed {n : ℕ} (hn : 0 < n) (z : ℍ) where
  atTwo : Bool
  atThree : Bool
  raw : LvlSixDeterminantMatrix (lvlSixAtkinDegree atTwo atThree * n)
  lowerLeft_pos : 0 < raw.matrix 1 0
  diag_dvd : ∀ i : Fin 2, (lvlSixAtkinDegree atTwo atThree : ℤ) ∣ raw.matrix i i
  fixes : raw.realMatrix (Nat.mul_pos (lvlSixAtkinDegree_pos atTwo atThree) hn) • z = z
  moving : (fun w : ℍ ↦ lvlSixAnalyticJ w - lvlSixAnalyticJ
    (raw.realMatrix (Nat.mul_pos (lvlSixAtkinDegree_pos atTwo atThree) hn) • w)) ≠ 0
structure LvlSixVanishingTwistedWitness {n : ℕ} (hn : 0 < n) (z : ℍ) where
  coset : LvlSixMovingDeterminantCoset hn
  g : lvlSixProjectiveGroup
  fixes : g.val ((Quotient.out coset.val).realMatrix hn • z) = z
theorem LvlSixVanishingTwistedWitness.ext {n : ℕ} {hn : 0 < n} {z : ℍ} {x y : LvlSixVanishingTwistedWitness hn z} (hcoset : x.coset = y.coset) (hg : x.g = y.g) : x = y := by
  cases x; cases y; simp_all
noncomputable def LvlSixNormalizedTwistedFixed.act {n : ℕ} {hn : 0 < n} {z : ℍ}
    (E : LvlSixNormalizedTwistedFixed hn z) (w : ℍ) : ℍ :=
  E.raw.realMatrix (Nat.mul_pos (lvlSixAtkinDegree_pos E.atTwo E.atThree) hn) • w
def TwistWitnessRel {n : ℕ} {hn : 0 < n} {z : ℍ}
    (W : LvlSixVanishingTwistedWitness hn z) (E : LvlSixNormalizedTwistedFixed hn z) : Prop :=
  (∃ D : LvlSixDeterminantMatrix n, (lvlSixAtkinIntegral E.atTwo E.atThree).mul D = E.raw ∧
    (Quotient.mk _ D : LvlSixDeterminantCoset n) = W.coset.val) ∧
  ∀ w : ℍ, E.act w = W.g.val ((Quotient.out W.coset.val).realMatrix hn • w)
theorem normalizedTwistedFixed_rel_exists {n : ℕ} {hn : 0 < n} {z : ℍ}
    (E : LvlSixNormalizedTwistedFixed hn z) :
    ∃ W : LvlSixVanishingTwistedWitness hn z, TwistWitnessRel W E := by
  obtain ⟨D, hD⟩ := lvlSixAtkinIntegral_exists_mul E.atTwo E.atThree E.raw E.diag_dvd
  let C := (Quotient.mk _ D : LvlSixDeterminantCoset n)
  let V := lvlSixAtkinRepresentative E.atTwo E.atThree
  have hV : V ∈ lvlSixProjectiveGroup := lvlSixAtkinRepresentative_mem _ _
  have hact (w : ℍ) : E.act w = V (D.realMatrix hn • w) := by
    unfold LvlSixNormalizedTwistedFixed.act
    rw [← hD, LvlSixDeterminantMatrix.realMatrix_mul_smul (lvlSixAtkinDegree_pos _ _) hn,
      lvlSixAtkinIntegral_realMatrix_smul]
  have hm : lvlSixDeterminantDiagonalFactor hn C ≠ 0 := by
    intro h
    apply E.moving
    funext w
    change lvlSixAnalyticJ w - lvlSixAnalyticJ (E.act w) = 0
    rw [hact, lvlSixAnalyticJ_invariant hV]
    simpa only [Pi.zero_apply, lvlSixDeterminantDiagonalFactor_mk, C] using congrFun h w
  obtain ⟨γ, hγ⟩ := Quotient.exact (Quotient.out_eq C).symm
  change γ • Quotient.out C = D at hγ
  let g : lvlSixProjectiveGroup := ⟨V * lvlSixGammaPerm γ,
    lvlSixProjectiveGroup.mul_mem hV (lvlSixGammaPerm_mem γ)⟩
  have he (w : ℍ) : E.act w = g.val ((Quotient.out C).realMatrix hn • w) := by
    rw [hact, ← hγ, LvlSixDeterminantMatrix.realMatrix_smul_smul]
    simp only [g, Equiv.Perm.mul_apply, lvlSixGammaPerm_apply]
  let W : LvlSixVanishingTwistedWitness hn z := ⟨⟨C, hm⟩, g, (he z).symm.trans E.fixes⟩
  exact ⟨W, ⟨D, hD, rfl⟩, he⟩
theorem vanishingTwistedWitness_rel_exists {n : ℕ} {hn : 0 < n} {z : ℍ}
    (W : LvlSixVanishingTwistedWitness hn z) :
    ∃ E : LvlSixNormalizedTwistedFixed hn z, TwistWitnessRel W E := by
  let M := Quotient.out W.coset.val
  obtain ⟨γ, b, c, hγ⟩ := lvlSixProjectiveGroup_rightNormalForm W.g
  let D := γ • M
  let V := lvlSixAtkinIntegral b c
  let hp := Nat.mul_pos (lvlSixAtkinDegree_pos b c) hn
  let A := V.mul D
  have hact (w : ℍ) : A.realMatrix hp • w = W.g.val (M.realMatrix hn • w) := by
    dsimp only [A, V, D]
    rw [LvlSixDeterminantMatrix.realMatrix_mul_smul (lvlSixAtkinDegree_pos b c) hn,
      lvlSixAtkinIntegral_realMatrix_smul,
      LvlSixDeterminantMatrix.realMatrix_smul_smul, hγ, Equiv.Perm.mul_apply,
      lvlSixGammaPerm_apply]
  have hfix : A.realMatrix hp • z = z := (hact z).trans W.fixes
  have hdiag (i : Fin 2) : (lvlSixAtkinDegree b c : ℤ) ∣ A.matrix i i := by
    simpa only [one_smul] using lvlSixAtkinTwist_diag_dvd D 1 b c i
  have hmov : (fun w : ℍ ↦ lvlSixAnalyticJ w - lvlSixAnalyticJ (A.realMatrix hp • w)) ≠ 0 := by
    intro h
    apply W.coset.property
    funext w
    have he := congrFun h w
    rw [hact, lvlSixAnalyticJ_invariant W.g.property] at he
    simpa only [lvlSixDeterminantDiagonalFactor_out] using he
  have hA₀ : A.matrix 1 0 ≠ 0 := by
    intro he
    have hsc := A.eq_smul_one_of_fixed_of_lowerLeft_eq_zero hp z hfix he
    apply hmov
    funext w
    rw [A.realMatrix_smul_eq_self_of_eq_smul_one hp _ hsc w, sub_self, Pi.zero_apply]
  have hD : (Quotient.mk _ D : LvlSixDeterminantCoset n) = W.coset.val := by
    rw [← Quotient.out_eq W.coset.val]
    exact Quotient.sound ⟨γ, rfl⟩
  by_cases hpos : 0 < A.matrix 1 0
  · exact ⟨⟨b, c, A, hpos, hdiag, hfix, hmov⟩, ⟨D, rfl, hD⟩, hact⟩
  · have hneg : 0 < A.neg.matrix 1 0 := by
      change 0 < -(A.matrix 1 0)
      omega
    have hdiag' (i : Fin 2) : (lvlSixAtkinDegree b c : ℤ) ∣ A.neg.matrix i i :=
      dvd_neg.mpr (hdiag i)
    have ha' (w : ℍ) : A.neg.realMatrix hp • w = W.g.val (M.realMatrix hn • w) :=
      (A.realMatrix_neg_smul hp w).trans (hact w)
    have hfix' : A.neg.realMatrix hp • z = z := (ha' z).trans W.fixes
    have hm' : (fun w : ℍ ↦ lvlSixAnalyticJ w -
        lvlSixAnalyticJ (A.neg.realMatrix hp • w)) ≠ 0 := by
      simpa only [LvlSixDeterminantMatrix.realMatrix_neg_smul] using hmov
    refine ⟨⟨b, c, A.neg, hneg, hdiag', hfix', hm'⟩, ⟨D.neg, ?_, D.neg_coset.trans hD⟩, ha'⟩
    apply LvlSixDeterminantMatrix.ext
    exact Matrix.mul_neg _ _
theorem TwistWitnessRel_right_unique {n : ℕ} {hn : 0 < n} {z : ℍ}
    {W : LvlSixVanishingTwistedWitness hn z} {E F : LvlSixNormalizedTwistedFixed hn z}
    (hE : TwistWitnessRel W E) (hF : TwistWitnessRel W F) : E = F := by
  rsuffices ⟨heb, hec, heM⟩ :
      E.atTwo = F.atTwo ∧ E.atThree = F.atThree ∧ E.raw.matrix = F.raw.matrix
  · rcases E with ⟨eb, ec, eM, eh, ed, ef, en⟩
    rcases F with ⟨fb, fc, fM, fh, fd, ff, fn⟩
    cases heb
    cases hec
    cases LvlSixDeterminantMatrix.ext heM
    rfl
  exact lvlSixAtkinBranch_eq_of_same_fixed_action hn E.raw F.raw z E.lowerLeft_pos F.lowerLeft_pos
    E.fixes F.fixes (fun w ↦ (hE.2 w).trans (hF.2 w).symm)
theorem TwistWitnessRel_left_unique {n : ℕ} {hn : 0 < n} {z : ℍ}
    {W X : LvlSixVanishingTwistedWitness hn z} {E : LvlSixNormalizedTwistedFixed hn z}
    (hW : TwistWitnessRel W E) (hX : TwistWitnessRel X E) : W = X := by
  obtain ⟨⟨D, hD, hDC⟩, hWa⟩ := hW
  obtain ⟨⟨F, hF, hFC⟩, hXa⟩ := hX
  obtain rfl := lvlSixAtkinIntegral_mul_injective E.atTwo E.atThree n (hD.trans hF.symm)
  have hc : W.coset = X.coset := Subtype.ext (hDC.symm.trans hFC)
  apply LvlSixVanishingTwistedWitness.ext hc
  apply Subtype.ext
  apply Equiv.ext
  intro w
  let M := (Quotient.out W.coset.val).realMatrix hn
  have he := (hWa (M⁻¹ • w)).symm.trans (hXa (M⁻¹ • w))
  rw [← hc] at he
  change W.g.val (M • (M⁻¹ • w)) = X.g.val (M • (M⁻¹ • w)) at he
  rwa [smul_inv_smul] at he
noncomputable def lvlSixTwistedWitnessEquiv {n : ℕ} (hn : 0 < n) (z : ℍ) :
    LvlSixVanishingTwistedWitness hn z ≃ LvlSixNormalizedTwistedFixed hn z := by
  classical
  choose f hf using fun W : LvlSixVanishingTwistedWitness hn z ↦
    vanishingTwistedWitness_rel_exists W
  apply Equiv.ofBijective f
  constructor
  · intro W X h
    exact TwistWitnessRel_left_unique (hf W) (h ▸ hf X)
  · intro E
    obtain ⟨W, hW⟩ := normalizedTwistedFixed_rel_exists E
    exact ⟨W, TwistWitnessRel_right_unique (hf W) hW⟩
abbrev VanishingCoset {n : ℕ} (hn : 0 < n) (z : ℍ) :=
  { C : LvlSixMovingDeterminantCoset hn // lvlSixDeterminantDiagonalFactor hn C.val z = 0 }
def vanishingTwistedWitnessSigmaEquiv {n : ℕ} (hn : 0 < n) (z : ℍ) :
    LvlSixVanishingTwistedWitness hn z ≃
      (Σ C : VanishingCoset hn z, LvlSixDiagonalFixedWitness hn (Quotient.out C.val.val) z) where
  toFun W := ⟨⟨W.coset, by
    rw [← Quotient.out_eq W.coset.val]
    exact (lvlSixDeterminantDiagonalFactor_mk_eq_zero_iff hn _ z).2 ⟨⟨W.g, W.fixes⟩⟩⟩,
      ⟨W.g, W.fixes⟩⟩
  invFun W := ⟨W.1.val, W.2.val, W.2.property⟩
  left_inv := by rintro ⟨C, g, hg⟩; rfl
  right_inv := by rintro ⟨⟨C, hC⟩, g, hg⟩; rfl
noncomputable def vanishingTwistedWitnessProdEquiv {n : ℕ} (hn : 0 < n) (z : ℍ) :
    LvlSixVanishingTwistedWitness hn z ≃
      VanishingCoset hn z × MulAction.stabilizer lvlSixProjectiveGroup z := by
  classical
  let S := MulAction.stabilizer lvlSixProjectiveGroup z
  let W (C : VanishingCoset hn z) := LvlSixDiagonalFixedWitness hn (Quotient.out C.val.val) z
  have hW (C : VanishingCoset hn z) : Nonempty (W C) := by
    apply (lvlSixDeterminantDiagonalFactor_mk_eq_zero_iff hn _ z).1
    rw [Quotient.out_eq C.val.val]
    exact C.property
  let E (C : VanishingCoset hn z) : W C ≃ S :=
    lvlSixDiagonalFixedWitnessEquivStabilizer hn _ z (Classical.choice (hW C))
  exact (vanishingTwistedWitnessSigmaEquiv hn z).trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaEquivProd (VanishingCoset hn z) S))
theorem finite_lvlSixNormalizedTwistedFixed {n : ℕ} (hn : 0 < n) (z : ℍ) :
    Finite (LvlSixNormalizedTwistedFixed hn z) := by
  let : Finite (LvlSixDeterminantCoset n) := finite_lvlSixDeterminantCoset hn
  let S := MulAction.stabilizer lvlSixProjectiveGroup z
  let : Finite S := (ProperlyDiscontinuousSMul.finite_stabilizer z).to_subtype
  have E := (lvlSixTwistedWitnessEquiv hn z).symm.trans (vanishingTwistedWitnessProdEquiv hn z)
  exact Finite.of_injective E E.injective
end NewmanParity
end P49

section P50
open Complex Filter Matrix Polynomial Set Topology UpperHalfPlane
open scoped BigOperators MatrixGroups Manifold
namespace NewmanParity
theorem lvlSixOrdinaryX_eq_iff_gamma0 (z w : ℍ) :
    lvlSixOrdinaryX z = lvlSixOrdinaryX w ↔
      ∃ γ : CongruenceSubgroup.Gamma0 6, γ.val • z = w := by
  rw [lvlSixOrdinaryX, lvlSixOrdinaryX, sub_left_inj, lvlSixOrdinaryEta_eq_iff_gamma0]
theorem analyticAt_lvlSixOrdinaryX (z : ℍ) :
    AnalyticAt ℂ (lvlSixOrdinaryX ∘ ofComplex) (z : ℂ) :=
  ((UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_lvlSixOrdinaryEta).analyticOnNhd
    isOpen_upperHalfPlaneSet _ z.coe_im_pos).sub analyticAt_const
theorem lvlSixOrdinaryProjective_properlyDiscontinuous :
    ProperlyDiscontinuousSMul lvlSixOrdinaryProjectiveGroup ℍ where
  finite_disjoint_inter_image := by
    intro K L hK hL
    exact Set.Finite.preimage (f := Subgroup.inclusion lvlSixOrdinaryProjectiveGroup_le) (Subgroup.inclusion_injective lvlSixOrdinaryProjectiveGroup_le).injOn
      (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := lvlSixProjectiveGroup) hK hL)
theorem deriv_lvlSixOrdinaryX_ne_zero (z : ℍ) :
    deriv (lvlSixOrdinaryX ∘ ofComplex) (z : ℂ) ≠ 0 := by
  let : ProperlyDiscontinuousSMul lvlSixOrdinaryProjectiveGroup ℍ :=
    lvlSixOrdinaryProjective_properlyDiscontinuous
  let : ContinuousConstSMul lvlSixOrdinaryProjectiveGroup ℍ :=
    ⟨fun g ↦ continuous_const_smul (Subgroup.inclusion lvlSixOrdinaryProjectiveGroup_le g)⟩
  obtain ⟨U, hU, hsep⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self lvlSixOrdinaryProjectiveGroup z
  let V := ((↑) : ℍ → ℂ) '' U
  have hV : V ∈ 𝓝 (z : ℂ) := isOpenEmbedding_coe.isOpenMap.image_mem_nhds hU
  apply deriv_ne_zero_of_locally_injOn (analyticAt_lvlSixOrdinaryX z) hV
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
  simp only [Function.comp_apply, ofComplex_apply] at he
  obtain ⟨γ, hγ⟩ := (lvlSixOrdinaryX_eq_iff_gamma0 x y).mp he
  let g : lvlSixOrdinaryProjectiveGroup :=
    ⟨lvlSixGammaPerm γ, (mem_lvlSixOrdinaryProjectiveGroup_iff _).mpr ⟨γ, rfl⟩⟩
  have hgy : g.val x = y := (lvlSixGammaPerm_apply γ x).trans hγ
  have hfix := hsep g ⟨y, ⟨x, hx, hgy⟩, hy⟩
  change lvlSixGammaPerm γ z = z at hfix
  rw [show g.val = 1 from lvlSixGammaPerm_eq_one_of_fix γ z hfix,
    Equiv.Perm.one_apply] at hgy
  rw [hgy]
def LvlSixUnitTraceIndex (n : ℕ) :=
  { r : ℤ // r ^ 2 < 4 * (n : ℤ) ∧ IsUnit (r : ZMod 6) }
def LvlSixUnitTraceIndex.discriminant {n : ℕ} (I : LvlSixUnitTraceIndex n) : ℕ :=
  (4 * (n : ℤ) - I.val ^ 2).toNat
theorem LvlSixUnitTraceIndex.discriminant_eq {n : ℕ} (I : LvlSixUnitTraceIndex n) :
    (I.discriminant : ℤ) = 4 * (n : ℤ) - I.val ^ 2 :=
  Int.toNat_of_nonneg (sub_pos.mpr I.property.1).le
theorem LvlSixUnitTraceIndex.discriminant_pos {n : ℕ} (I : LvlSixUnitTraceIndex n) :
    0 < I.discriminant := by
  have h : (0 : ℤ) < I.discriminant := I.discriminant_eq.symm ▸ sub_pos.mpr I.property.1
  exact_mod_cast h
theorem LvlSixUnitTraceIndex.split {n : ℕ} (h6 : 6 ∣ n) (I : LvlSixUnitTraceIndex n) :
    I.discriminant ≡ 23 [MOD 24] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← Int.cast_natCast, I.discriminant_eq,
    sub_trace_sq_eq_neg_one_zmod24 h6 I.val I.property.2]
  decide
theorem finite_lvlSixUnitTraceIndex (n : ℕ) : Finite (LvlSixUnitTraceIndex n) := by
  let T := (4 * (n : ℤ)) + 1
  have ht (I : LvlSixUnitTraceIndex n) : I.val ∈ Set.Icc (-T) T := by
    have h := I.property.1
    have hT : 1 ≤ T := by dsimp [T]; omega
    have hTsq : T ≤ T ^ 2 := by nlinarith [mul_nonneg (by omega : 0 ≤ T) (sub_nonneg.mpr hT)]
    have h' : I.val ^ 2 < T ^ 2 := by dsimp only [T] at hTsq ⊢; omega
    have h'' := sq_lt_sq.mp h'
    rw [abs_of_nonneg (by omega : 0 ≤ T), abs_lt] at h''
    exact ⟨h''.1.le, h''.2.le⟩
  have : Finite (Set.Icc (-T) T : Set ℤ) := Set.finite_Icc _ _
  exact Finite.of_injective (fun I : LvlSixUnitTraceIndex n ↦ (⟨I.val, ht I⟩ : Set.Icc (-T) T))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun x : Set.Icc (-T) T ↦ x.val) h))
abbrev LvlSixSplitOrientation :=
  { β : ZMod 12 // β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11 }
abbrev LvlSixUnitFixedOrbit (n : ℕ) :=
  (I : LvlSixUnitTraceIndex n) × (β : LvlSixSplitOrientation) ×
    LvlSixOrientedCMOrbit I.discriminant_pos β.val
theorem finite_lvlSixUnitFixedOrbit (n : ℕ) : Finite (LvlSixUnitFixedOrbit n) := by
  let : Finite (LvlSixUnitTraceIndex n) := finite_lvlSixUnitTraceIndex n
  let (I : LvlSixUnitTraceIndex n) (β : LvlSixSplitOrientation) :
      Finite (LvlSixOrientedCMOrbit I.discriminant_pos β.val) :=
    finite_lvlSixOrientedCMOrbit I.discriminant_pos β.val
  infer_instance
noncomputable def lvlSixOrientedCMOrbitX {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (Q : LvlSixOrientedCMOrbit hd β) : ℂ :=
  Quotient.lift (fun q : LvlSixOrientedCMForm d β ↦ lvlSixOrdinaryX (q.val.point hd))
    (by
      intro q r h
      obtain ⟨g, hg⟩ := (lvlSixOrientedCMOrbitRel_iff hd β q r).mp h
      obtain ⟨γ, hγ⟩ := (mem_lvlSixOrdinaryProjectiveGroup_iff _).mp g.property
      rw [← hγ, lvlSixGammaPerm_apply] at hg
      exact ((lvlSixOrdinaryX_eq_iff_gamma0 _ _).mpr ⟨γ, hg⟩).symm) Q
@[simp] theorem lvlSixOrientedCMOrbitX_mk {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (Q : LvlSixOrientedCMForm d β) :
    lvlSixOrientedCMOrbitX hd β (Quotient.mk (lvlSixOrientedCMOrbitRel hd β) Q) =
      lvlSixOrdinaryX (Q.val.point hd) := rfl
noncomputable def lvlSixUnitFixedOrbitValue {n : ℕ} (q : LvlSixUnitFixedOrbit n) : ℂ :=
  lvlSixOrientedCMOrbitX q.1.discriminant_pos q.2.1.val q.2.2
structure LvlSixUnitFixedMatrixAt {n : ℕ} (hn : 0 < n) (z : ℍ) where
  raw : LvlSixDeterminantMatrix n
  lowerLeft_pos : 0 < raw.matrix 1 0
  fixes : raw.realMatrix hn • z = z
  traceUnit : raw.traceUnit
theorem LvlSixUnitFixedMatrixAt.ext {n : ℕ} {hn : 0 < n} {z : ℍ} {x y : LvlSixUnitFixedMatrixAt hn z} (hraw : x.raw = y.raw) : x = y := by
  cases x; cases y; simp_all
namespace LvlSixUnitFixedMatrixAt
def index {n : ℕ} {hn : 0 < n} {z : ℍ} (A : LvlSixUnitFixedMatrixAt hn z) :
    LvlSixUnitTraceIndex n := by
  refine ⟨A.raw.matrix 0 0 + A.raw.matrix 1 1, ?_, A.traceUnit⟩
  have hc : (0 : ℝ) < A.raw.matrix 1 0 := by exact_mod_cast A.lowerLeft_pos
  have h : (0 : ℝ) < 4 * (n : ℝ) - ((A.raw.matrix 0 0 : ℝ) + (A.raw.matrix 1 1 : ℝ)) ^ 2 := by
    rw [A.raw.four_det_sub_trace_sq_of_fixed hn z A.fixes]
    positivity
  exact_mod_cast sub_pos.mp h
def elliptic {n : ℕ} {hn : 0 < n} {z : ℍ} (A : LvlSixUnitFixedMatrixAt hn z) :
    LvlSixEllipticMatrix n A.index.val ((A.raw.matrix 1 1 - A.raw.matrix 0 0 : ℤ) : ZMod 12) :=
  ⟨A.raw.matrix, A.raw.determinant, rfl, A.lowerLeft_pos, A.raw.level, rfl⟩
def form {n : ℕ} {hn : 0 < n} {z : ℍ} (A : LvlSixUnitFixedMatrixAt hn z) :
    LvlSixCMForm A.index.discriminant :=
  (A.elliptic.toOrientedForm A.index.discriminant_eq).val
theorem point_form {n : ℕ} {hn : 0 < n} {z : ℍ} (A : LvlSixUnitFixedMatrixAt hn z) :
    A.form.point A.index.discriminant_pos = z := by
  symm
  apply (A.elliptic.realMatrix_smul_eq_self_iff A.index.discriminant_pos
    A.index.discriminant_eq hn z).mp
  have h : A.elliptic.toDeterminantMatrix = A.raw := LvlSixDeterminantMatrix.ext rfl
  rw [← A.elliptic.toDeterminantMatrix_realMatrix, h]
  exact A.fixes
noncomputable def orbit {n : ℕ} {hn : 0 < n} {z : ℍ} (h6 : 6 ∣ n)
    (A : LvlSixUnitFixedMatrixAt hn z) : LvlSixUnitFixedOrbit n :=
  ⟨A.index, ⟨A.form.orientation, A.form.orientation_cases (A.index.split h6)⟩,
    Quotient.mk _ ⟨A.form, rfl⟩⟩
@[simp] theorem orbit_value {n : ℕ} {hn : 0 < n} {z : ℍ} (h6 : 6 ∣ n)
    (A : LvlSixUnitFixedMatrixAt hn z) :
    lvlSixUnitFixedOrbitValue (A.orbit h6) = lvlSixOrdinaryX z := by
  change lvlSixOrdinaryX (A.form.point A.index.discriminant_pos) = _
  rw [A.point_form]
end LvlSixUnitFixedMatrixAt
def LvlSixUnitFixedMatrixAt.toCoset {n : ℕ} {hn : 0 < n} {z : ℍ}
    (A : LvlSixUnitFixedMatrixAt hn z) : LvlSixUnitDeterminantCoset n :=
  ⟨Quotient.mk _ A.raw, (lvlSixDeterminantCosetTraceUnit_mk A.raw).mpr A.traceUnit⟩
theorem LvlSixUnitFixedMatrixAt.factor_toCoset {n : ℕ} {hn : 0 < n} {z : ℍ}
    (A : LvlSixUnitFixedMatrixAt hn z) (w : ℍ) :
    lvlSixUnitDeterminantFactor hn A.toCoset w =
      lvlSixOrdinaryX w - lvlSixOrdinaryX (A.raw.realMatrix hn • w) := by
  rw [lvlSixUnitDeterminantFactor, LvlSixUnitFixedMatrixAt.toCoset,
    lvlSixUnitDeterminantValue_mk hn A.raw A.traceUnit]
theorem exists_fixedUnitMatrix_of_factor_zero {n : ℕ} (hn : 0 < n) (z : ℍ)
    (C : LvlSixUnitDeterminantCoset n) (hz : lvlSixUnitDeterminantFactor hn C z = 0) :
    ∃ A : LvlSixUnitFixedMatrixAt hn z, A.toCoset = C := by
  let M := Quotient.out C.val
  have hM : (Quotient.mk _ M : LvlSixDeterminantCoset n) = C.val := Quotient.out_eq C.val
  have hU : M.traceUnit := (lvlSixDeterminantCosetTraceUnit_mk M).mp (hM.symm ▸ C.property)
  rw [lvlSixUnitDeterminantFactor, lvlSixUnitDeterminantValue_out, sub_eq_zero] at hz
  obtain ⟨γ, hγ⟩ := (lvlSixOrdinaryX_eq_iff_gamma0 _ _).mp hz.symm
  let D := γ • M
  have hDu : D.traceUnit := (M.traceUnit_smul_iff γ).mpr hU
  have hDz : D.realMatrix hn • z = z := (M.realMatrix_smul_smul hn γ z).trans hγ
  have hrel : MulAction.orbitRel (CongruenceSubgroup.Gamma0 6) (LvlSixDeterminantMatrix n) D M :=
    ⟨γ, rfl⟩
  have hDC : (Quotient.mk _ D : LvlSixDeterminantCoset n) = C.val :=
    (Quotient.sound hrel).trans hM
  have hD₀ : D.matrix 1 0 ≠ 0 := by
    intro hc
    have hs := D.eq_smul_one_of_fixed_of_lowerLeft_eq_zero hn z hDz hc
    have hdiag : D.matrix 1 1 = D.matrix 0 0 := by
      nth_rw 1 [hs]
      simp [Matrix.smul_apply]
    have hnot (t : ZMod 6) : ¬ IsUnit (t + t) := by decide +revert
    apply hnot (D.matrix 0 0 : ZMod 6)
    simpa only [LvlSixDeterminantMatrix.traceUnit, hdiag, Int.cast_add] using hDu
  rcases lt_or_gt_of_ne hD₀ with hDlt | hDgt
  · have hneg : 0 < D.neg.matrix 1 0 := neg_pos.mpr hDlt
    have hnz : D.neg.realMatrix hn • z = z := (D.realMatrix_neg_smul hn z).trans hDz
    have hnu : D.neg.traceUnit := by
      change IsUnit (((-D.matrix 0 0 + -D.matrix 1 1 : ℤ) : ZMod 6))
      rw [← neg_add, Int.cast_neg]
      exact hDu.neg
    exact ⟨⟨D.neg, hneg, hnz, hnu⟩, Subtype.ext (D.neg_coset.trans hDC)⟩
  · exact ⟨⟨D, hDgt, hDz, hDu⟩, Subtype.ext hDC⟩
def LvlSixUnitFixedMatrixAt.toVanishingCoset {n : ℕ} {hn : 0 < n} {z : ℍ}
    (A : LvlSixUnitFixedMatrixAt hn z) :
    {C : LvlSixUnitDeterminantCoset n // lvlSixUnitDeterminantFactor hn C z = 0} :=
  ⟨A.toCoset, by rw [A.factor_toCoset, A.fixes, sub_self]⟩
noncomputable def lvlSixUnitFixedMatrixEquivVanishingCoset {n : ℕ} (hn : 0 < n) (z : ℍ) :
    LvlSixUnitFixedMatrixAt hn z ≃
      { C : LvlSixUnitDeterminantCoset n // lvlSixUnitDeterminantFactor hn C z = 0 } :=
  Equiv.ofBijective LvlSixUnitFixedMatrixAt.toVanishingCoset (by
    constructor
    · intro A B h
      apply LvlSixUnitFixedMatrixAt.ext
      exact A.raw.eq_of_fixed_of_coset_eq hn B.raw z A.fixes B.fixes
        A.lowerLeft_pos B.lowerLeft_pos (congrArg (fun C ↦ C.val.val) h)
    · rintro ⟨C, hC⟩
      obtain ⟨A, hA⟩ := exists_fixedUnitMatrix_of_factor_zero hn z C hC
      exact ⟨A, Subtype.ext hA⟩)
theorem LvlSixUnitFixedMatrixAt.orbit_eq_of_index_eq_of_point_eq {n : ℕ}
    {hn : 0 < n} {z : ℍ} (h6 : 6 ∣ n) (A : LvlSixUnitFixedMatrixAt hn z)
    (I : LvlSixUnitTraceIndex n) (β : LvlSixSplitOrientation)
    (Q : LvlSixOrientedCMForm I.discriminant β.val) (hi : A.index = I)
    (hz : Q.val.point I.discriminant_pos = z) : A.orbit h6 = ⟨I, β, Quotient.mk _ Q⟩ := by
  subst I
  have hQ : A.form = Q.val := LvlSixCMForm.point_injective A.index.discriminant_pos
    (A.point_form.trans hz.symm)
  have hβ : (⟨A.form.orientation, A.form.orientation_cases (A.index.split h6)⟩ :
      LvlSixSplitOrientation) = β :=
    Subtype.ext ((congrArg LvlSixCMForm.orientation hQ).trans Q.property)
  change (⟨A.index, ⟨A.form.orientation, A.form.orientation_cases (A.index.split h6)⟩,
    Quotient.mk _ ⟨A.form, rfl⟩⟩ : LvlSixUnitFixedOrbit n) = _
  apply congrArg (Sigma.mk A.index)
  apply Sigma.ext hβ
  cases β with
  | mk b hb =>
    have he : A.form.orientation = b := congrArg Subtype.val hβ
    subst b
    exact heq_of_eq (congrArg (Quotient.mk _) (Subtype.ext hQ))
theorem LvlSixUnitFixedMatrixAt.orbit_injective {n : ℕ} {hn : 0 < n} {z : ℍ}
    (h6 : 6 ∣ n) : Function.Injective (LvlSixUnitFixedMatrixAt.orbit (hn := hn) (z := z) h6) := by
  intro A B he
  have hI : A.index = B.index := congrArg Sigma.fst he
  have ht := congrArg Subtype.val hI
  change A.raw.matrix 0 0 + A.raw.matrix 1 1 = B.raw.matrix 0 0 + B.raw.matrix 1 1 at ht
  have hcoeff (f : (d : ℕ) → LvlSixCMForm d → ℤ) :
      f A.index.discriminant A.form = f B.index.discriminant B.form := by
    have haux (I J : LvlSixUnitTraceIndex n) (Q : LvlSixCMForm I.discriminant)
        (R : LvlSixCMForm J.discriminant) (h : I = J)
        (hpt : Q.point I.discriminant_pos = R.point J.discriminant_pos) :
        f I.discriminant Q = f J.discriminant R := by
      subst J
      exact congrArg (f I.discriminant) (LvlSixCMForm.point_injective I.discriminant_pos hpt)
    exact haux A.index B.index A.form B.form hI (A.point_form.trans B.point_form.symm)
  have ha := hcoeff (fun _ q ↦ q.a)
  have hb := hcoeff (fun _ q ↦ q.b)
  have hc := hcoeff (fun _ q ↦ q.c)
  change A.raw.matrix 1 0 = B.raw.matrix 1 0 at ha
  change A.raw.matrix 1 1 - A.raw.matrix 0 0 = B.raw.matrix 1 1 - B.raw.matrix 0 0 at hb
  change -A.raw.matrix 0 1 = -B.raw.matrix 0 1 at hc
  apply LvlSixUnitFixedMatrixAt.ext
  apply LvlSixDeterminantMatrix.ext
  ext i j
  fin_cases i <;> fin_cases j
  · change A.raw.matrix 0 0 = B.raw.matrix 0 0
    omega
  · change A.raw.matrix 0 1 = B.raw.matrix 0 1
    omega
  · exact ha
  · change A.raw.matrix 1 1 = B.raw.matrix 1 1
    omega
theorem LvlSixUnitFixedMatrixAt.exists_orbit_eq {n : ℕ} (hn : 0 < n) (z : ℍ)
    (h6 : 6 ∣ n) (q : LvlSixUnitFixedOrbit n)
    (hq : lvlSixUnitFixedOrbitValue q = lvlSixOrdinaryX z) :
    ∃ A : LvlSixUnitFixedMatrixAt hn z, A.orbit h6 = q := by
  obtain ⟨I, β, u⟩ := q
  let Q := Quotient.out u
  have hQ : lvlSixOrdinaryX (Q.val.point I.discriminant_pos) = lvlSixOrdinaryX z := by
    rw [← lvlSixOrientedCMOrbitX_mk I.discriminant_pos β.val Q, Quotient.out_eq u]
    exact hq
  obtain ⟨γ, hγ⟩ := (lvlSixOrdinaryX_eq_iff_gamma0 _ _).mp hQ
  let R : LvlSixOrientedCMForm I.discriminant β.val :=
    ⟨Q.val.gammaTransform I.discriminant_pos γ,
      (Q.val.orientation_gammaTransform I.discriminant_pos γ).trans Q.property⟩
  have hR : R.val.point I.discriminant_pos = z :=
    (Q.val.point_gammaTransform I.discriminant_pos γ).trans hγ
  let E := LvlSixEllipticMatrix.ofOrientedForm I.discriminant_eq R
  have hER : E.toOrientedForm I.discriminant_eq = R :=
    (lvlSixEllipticMatrixEquiv I.discriminant_eq).apply_symm_apply R
  have hE : E.toDeterminantMatrix.realMatrix hn • z = z := by
    rw [E.toDeterminantMatrix_realMatrix, E.realMatrix_smul_eq_self_iff I.discriminant_pos
      I.discriminant_eq, hER, hR]
  have hEt : E.toDeterminantMatrix.traceUnit := by
    change IsUnit (((E.matrix 0 0 + E.matrix 1 1 : ℤ) : ZMod 6))
    rw [E.trace]
    exact I.property.2
  let A : LvlSixUnitFixedMatrixAt hn z := ⟨E.toDeterminantMatrix, E.lowerLeft_pos, hE, hEt⟩
  have hi : A.index = I := Subtype.ext E.trace
  refine ⟨A, (A.orbit_eq_of_index_eq_of_point_eq h6 I β R hi hR).trans ?_⟩
  apply congrArg (fun v : LvlSixOrientedCMOrbit I.discriminant_pos β.val ↦
    (⟨I, β, v⟩ : LvlSixUnitFixedOrbit n))
  rw [← Quotient.out_eq u]
  apply Quotient.sound
  apply (lvlSixOrientedCMOrbitRel_iff _ _ _ _).mpr
  refine ⟨⟨lvlSixGammaPerm γ, (mem_lvlSixOrdinaryProjectiveGroup_iff _).mpr ⟨γ, rfl⟩⟩, ?_⟩
  change lvlSixGammaPerm γ (Q.val.point I.discriminant_pos) = R.val.point I.discriminant_pos
  rw [lvlSixGammaPerm_apply, hγ, hR]
noncomputable def lvlSixUnitFixedMatrixEquivOrbitFiber {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) (z : ℍ) :
    LvlSixUnitFixedMatrixAt hn z ≃
      { q : LvlSixUnitFixedOrbit n // lvlSixUnitFixedOrbitValue q = lvlSixOrdinaryX z } :=
  Equiv.ofBijective (fun A ↦ ⟨A.orbit h6, A.orbit_value h6⟩) (by
    constructor
    · intro A B h
      exact LvlSixUnitFixedMatrixAt.orbit_injective h6 (congrArg Subtype.val h)
    · rintro ⟨q, hq⟩
      obtain ⟨A, hA⟩ := LvlSixUnitFixedMatrixAt.exists_orbit_eq hn z h6 q hq
      exact ⟨A, Subtype.ext hA⟩)
noncomputable def lvlSixUnitVanishingCosetEquivOrbitFiber {n : ℕ}
    (hn : 0 < n) (h6 : 6 ∣ n) (z : ℍ) :
    { C : LvlSixUnitDeterminantCoset n // lvlSixUnitDeterminantFactor hn C z = 0 } ≃
      { q : LvlSixUnitFixedOrbit n // lvlSixUnitFixedOrbitValue q = lvlSixOrdinaryX z } :=
  (lvlSixUnitFixedMatrixEquivVanishingCoset hn z).symm.trans
    (lvlSixUnitFixedMatrixEquivOrbitFiber hn h6 z)
theorem analyticAt_lvlSixUnitDeterminantFactor {n : ℕ} (hn : 0 < n)
    (C : LvlSixUnitDeterminantCoset n) (z : ℍ) :
    AnalyticAt ℂ (lvlSixUnitDeterminantFactor hn C ∘ ofComplex) (z : ℂ) := by
  let A := Quotient.out C.val
  let M := A.realMatrix hn
  let X := lvlSixOrdinaryX ∘ ofComplex
  have hM : 0 < M.det.val := by
    change 0 < (A.realMatrix hn).det.val
    rw [A.realMatrix_det]
    exact_mod_cast hn
  have hMz : realMobiusChart M (z : ℂ) = (M • z : ℍ) := realMobiusChart_coe hM z
  have hX' : AnalyticAt ℂ X (realMobiusChart M (z : ℂ)) :=
    hMz.symm ▸ analyticAt_lvlSixOrdinaryX (M • z)
  apply ((analyticAt_lvlSixOrdinaryX z).sub
    (hX'.comp (analyticAt_realMobiusChart M z))).congr
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
  let τ : ℍ := ⟨w, hw⟩
  change X (τ : ℂ) - X (realMobiusChart M (τ : ℂ)) =
    (lvlSixUnitDeterminantFactor hn C ∘ ofComplex) (τ : ℂ)
  rw [realMobiusChart_coe hM τ]
  simp only [X, Function.comp_apply, ofComplex_apply, lvlSixUnitDeterminantFactor,
    lvlSixUnitDeterminantValue_out]
  rfl
theorem LvlSixUnitFixedMatrixAt.hasDerivAt_factor {n : ℕ} {hn : 0 < n} {z : ℍ}
    (A : LvlSixUnitFixedMatrixAt hn z) :
    HasDerivAt (lvlSixUnitDeterminantFactor hn A.toCoset ∘ ofComplex)
      (deriv (lvlSixOrdinaryX ∘ ofComplex) (z : ℂ) *
        (1 - (n : ℂ) / ((A.raw.matrix 1 0 : ℂ) * (z : ℂ) + (A.raw.matrix 1 1 : ℂ)) ^ 2))
      (z : ℂ) := by
  let X := lvlSixOrdinaryX ∘ ofComplex
  let E := A.elliptic
  let D := (n : ℂ) / ((A.raw.matrix 1 0 : ℂ) * (z : ℂ) + (A.raw.matrix 1 1 : ℂ)) ^ 2
  have he : E.toDeterminantMatrix = A.raw := LvlSixDeterminantMatrix.ext rfl
  have hreal : E.realMatrix hn = A.raw.realMatrix hn := by
    rw [← E.toDeterminantMatrix_realMatrix, he]
  have hx : HasDerivAt X (deriv X (z : ℂ)) (z : ℂ) :=
    (analyticAt_lvlSixOrdinaryX z).differentiableAt.hasDerivAt
  have hEz : E.complexMobius (z : ℂ) = (z : ℂ) := by
    rw [E.complexMobius_eq_smul hn, hreal, A.fixes]
  have hx' : HasDerivAt X (deriv X (z : ℂ)) (E.complexMobius (z : ℂ)) := hEz.symm ▸ hx
  have hz := hx.sub (hx'.comp (z : ℂ) (E.hasDerivAt_complexMobius z))
  change HasDerivAt _ (deriv X (z : ℂ) - deriv X (z : ℂ) * D) _ at hz
  rw [← mul_one_sub] at hz
  apply hz.congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
  let τ : ℍ := ⟨w, hw⟩
  change (lvlSixUnitDeterminantFactor hn A.toCoset ∘ ofComplex) (τ : ℂ) =
    X (τ : ℂ) - X (E.complexMobius (τ : ℂ))
  rw [E.complexMobius_eq_smul hn, hreal]
  simp only [X, Function.comp_apply, ofComplex_apply, A.factor_toCoset]
theorem analyticOrderAt_lvlSixUnitDeterminantFactor_of_zero {n : ℕ} (hn : 0 < n)
    (C : LvlSixUnitDeterminantCoset n) (z : ℍ) (hz : lvlSixUnitDeterminantFactor hn C z = 0) :
    analyticOrderAt (lvlSixUnitDeterminantFactor hn C ∘ ofComplex) (z : ℂ) = 1 := by
  obtain ⟨A, hA⟩ := exists_fixedUnitMatrix_of_factor_zero hn z C hz
  have h := analyticAt_lvlSixUnitDeterminantFactor hn C z
  apply h.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · simpa only [Function.comp_apply, ofComplex_apply] using hz
  · rw [← hA, A.hasDerivAt_factor.deriv]
    exact mul_ne_zero (deriv_lvlSixOrdinaryX_ne_zero z)
      (sub_ne_zero.mpr (A.elliptic.mobius_deriv_ne_one hn z).symm)
theorem analyticOrderAt_lvlSixUnitDeterminantProduct {n : ℕ} (hn : 0 < n) (z : ℍ) :
    analyticOrderAt (lvlSixUnitDeterminantProduct hn ∘ ofComplex) (z : ℂ) =
      (Nat.card {C : LvlSixUnitDeterminantCoset n //
        lvlSixUnitDeterminantFactor hn C z = 0} : ℕ∞) := by
  classical
  let : Finite (LvlSixUnitDeterminantCoset n) := finite_lvlSixUnitDeterminantCoset hn
  let : Fintype (LvlSixUnitDeterminantCoset n) := Fintype.ofFinite _
  let f (C : LvlSixUnitDeterminantCoset n) := lvlSixUnitDeterminantFactor hn C ∘ ofComplex
  let p (C : LvlSixUnitDeterminantCoset n) := lvlSixUnitDeterminantFactor hn C z = 0
  change analyticOrderAt (fun w ↦ ∏ C, f C w) (z : ℂ) = (Nat.card (Subtype p) : ℕ∞)
  rw [(analyticAt_finset_prod_and_order Finset.univ f (z : ℂ) (fun C _ ↦
    analyticAt_lvlSixUnitDeterminantFactor hn C z)).2]
  have hpt (C : LvlSixUnitDeterminantCoset n) :
      analyticOrderAt (f C) (z : ℂ) = if p C then 1 else 0 := by
    by_cases hz : p C
    · rw [if_pos hz]
      exact analyticOrderAt_lvlSixUnitDeterminantFactor_of_zero hn C z hz
    · rw [if_neg hz, analyticOrderAt_eq_zero]
      exact Or.inr (by simpa only [f, Function.comp_apply, ofComplex_apply] using hz)
  simp only [hpt, Finset.sum_boole]
  congr 1
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun C ↦ by simp [p])).symm
end NewmanParity
end P50

section P51
open Complex Filter Polynomial UpperHalfPlane Topology
open scoped BigOperators
namespace NewmanParity
noncomputable def lvlSixUnitInteriorPolynomial (n : ℕ) : Polynomial ℂ :=
  letI := finite_lvlSixUnitFixedOrbit n
  letI : Fintype (LvlSixUnitFixedOrbit n) := Fintype.ofFinite _
  ∏ q : LvlSixUnitFixedOrbit n, (X - C (lvlSixUnitFixedOrbitValue q))
theorem natDegree_lvlSixUnitInteriorPolynomial (n : ℕ) :
    (lvlSixUnitInteriorPolynomial n).natDegree = Nat.card (LvlSixUnitFixedOrbit n) := by
  classical
  let := finite_lvlSixUnitFixedOrbit n
  let : Fintype (LvlSixUnitFixedOrbit n) := Fintype.ofFinite _
  unfold lvlSixUnitInteriorPolynomial
  rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Nat.card_eq_fintype_card]
theorem nextCoeff_lvlSixUnitInteriorPolynomial (n : ℕ) :
    letI := finite_lvlSixUnitFixedOrbit n
    letI : Fintype (LvlSixUnitFixedOrbit n) := Fintype.ofFinite _
    (lvlSixUnitInteriorPolynomial n).nextCoeff =
      -∑ q : LvlSixUnitFixedOrbit n, lvlSixUnitFixedOrbitValue q :=
  prod_X_sub_C_nextCoeff _
theorem analyticOrderAt_lvlSixUnitInteriorPolynomial (n : ℕ) (z : ℍ) :
    analyticOrderAt ((lvlSixUnitInteriorPolynomial n).eval ∘
      (lvlSixOrdinaryX ∘ ofComplex)) (z : ℂ) =
      (Nat.card {q : LvlSixUnitFixedOrbit n //
        lvlSixUnitFixedOrbitValue q = lvlSixOrdinaryX z} : ℕ∞) := by
  classical
  letI := finite_lvlSixUnitFixedOrbit n
  letI : Fintype (LvlSixUnitFixedOrbit n) := Fintype.ofFinite _
  let X := lvlSixOrdinaryX ∘ ofComplex
  let f (q : LvlSixUnitFixedOrbit n) := fun w : ℂ ↦ X w - lvlSixUnitFixedOrbitValue q
  let p (q : LvlSixUnitFixedOrbit n) := lvlSixUnitFixedOrbitValue q = lvlSixOrdinaryX z
  have hF : (lvlSixUnitInteriorPolynomial n).eval ∘ X = fun w ↦ ∏ q, f q w := by
    funext w
    simp only [lvlSixUnitInteriorPolynomial, Function.comp_apply, Polynomial.eval_prod, f,
      eval_sub, eval_X, eval_C]
  have hX : AnalyticAt ℂ X (z : ℂ) := analyticAt_lvlSixOrdinaryX z
  rw [show lvlSixOrdinaryX ∘ ofComplex = X from rfl, hF,
    (analyticAt_finset_prod_and_order Finset.univ f (z : ℂ) (fun _ _ ↦
      hX.fun_sub analyticAt_const)).2]
  have hpt (q : LvlSixUnitFixedOrbit n) :
      analyticOrderAt (f q) (z : ℂ) = if p q then 1 else 0 := by
    by_cases hq : p q
    · rw [if_pos hq]
      apply (hX.fun_sub (analyticAt_const (v := lvlSixUnitFixedOrbitValue q)))
        |>.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      · change X (z : ℂ) - lvlSixUnitFixedOrbitValue q = 0
        exact sub_eq_zero.mpr ((congrArg lvlSixOrdinaryX (ofComplex_apply z)).trans hq.symm)
      · change deriv (fun w : ℂ ↦ X w - lvlSixUnitFixedOrbitValue q) (z : ℂ) ≠ 0
        rw [(hX.differentiableAt.hasDerivAt.sub_const (lvlSixUnitFixedOrbitValue q)).deriv]
        exact deriv_lvlSixOrdinaryX_ne_zero z
    · rw [if_neg hq, analyticOrderAt_eq_zero]
      exact Or.inr (by simpa only [f, X, p, Function.comp_apply, ofComplex_apply, sub_ne_zero,
        ne_comm] using hq)
  simp only [hpt, Finset.sum_boole]
  congr 1
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun q ↦ by simp [p])).symm
theorem local_analytic_quotient {x : ℂ} {F G : ℂ → ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F x) (hG : AnalyticAt ℂ G x)
    (hmF : analyticOrderAt F x = m) (hmG : analyticOrderAt G x = m) :
    ∃ U, AnalyticAt ℂ U x ∧ U x ≠ 0 ∧
      (F =ᶠ[𝓝 x] fun w ↦ G w * U w) ∧
      ∀ᶠ w in 𝓝 x, w ≠ x → G w ≠ 0 := by
  obtain ⟨A, hA, hA₀, heA⟩ := hF.analyticOrderAt_eq_natCast.mp hmF
  obtain ⟨B, hB, hB₀, heB⟩ := hG.analyticOrderAt_eq_natCast.mp hmG
  have hB' : ∀ᶠ w in 𝓝 x, B w ≠ 0 :=
    hB.continuousAt.eventually_ne hB₀
  refine ⟨fun w ↦ A w / B w, hA.fun_div hB hB₀, div_ne_zero hA₀ hB₀, ?_, ?_⟩
  · filter_upwards [heA, heB, hB'] with w hAw hBw hne
    rw [hAw, hBw, smul_eq_mul, smul_eq_mul, mul_assoc, mul_div_cancel₀ _ hne]
  · filter_upwards [heB, hB'] with w hBw hne hw
    rw [hBw, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hw)) hne
theorem exists_lvlSixUnitInteriorQuotient {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    ∃ U : ℍ → ℂ,
      (∀ z : ℍ, AnalyticAt ℂ (U ∘ ofComplex) (z : ℂ)) ∧ (∀ z, U z ≠ 0) ∧
      ∀ z, lvlSixUnitDeterminantProduct hn z =
        (lvlSixUnitInteriorPolynomial n).eval (lvlSixOrdinaryX z) * U z := by
  classical
  let F := lvlSixUnitDeterminantProduct hn ∘ ofComplex
  let G := (lvlSixUnitInteriorPolynomial n).eval ∘ (lvlSixOrdinaryX ∘ ofComplex)
  have hl (z : ℍ) : ∃ V, AnalyticAt ℂ V (z : ℂ) ∧ V (z : ℂ) ≠ 0 ∧
      (F =ᶠ[𝓝 (z : ℂ)] fun w ↦ G w * V w) ∧
      ∀ᶠ w in 𝓝 (z : ℂ), w ≠ (z : ℂ) → G w ≠ 0 := by
    apply local_analytic_quotient (m := Nat.card {q : LvlSixUnitFixedOrbit n //
      lvlSixUnitFixedOrbitValue q = lvlSixOrdinaryX z})
    · let := finite_lvlSixUnitDeterminantCoset hn
      let : Fintype (LvlSixUnitDeterminantCoset n) := Fintype.ofFinite _
      exact (analyticAt_finset_prod_and_order Finset.univ
        (fun C ↦ lvlSixUnitDeterminantFactor hn C ∘ ofComplex) (z : ℂ)
        (fun C _ ↦ analyticAt_lvlSixUnitDeterminantFactor hn C z)).1
    · have hX := analyticAt_lvlSixOrdinaryX z
      have hG' : AnalyticAt ℂ (lvlSixUnitInteriorPolynomial n).eval
          ((lvlSixOrdinaryX ∘ ofComplex) (z : ℂ)) :=
        AnalyticOnNhd.eval_polynomial _ _ trivial
      exact hG'.comp hX
    · rw [show F = lvlSixUnitDeterminantProduct hn ∘ ofComplex from rfl,
        analyticOrderAt_lvlSixUnitDeterminantProduct,
        Nat.card_congr (lvlSixUnitVanishingCosetEquivOrbitFiber hn h6 z)]
    · exact analyticOrderAt_lvlSixUnitInteriorPolynomial n z
  choose V hV hv hFV hG using hl
  let U (z : ℍ) := V z (z : ℂ)
  have hFac (z : ℍ) : F (z : ℂ) = G (z : ℂ) * U z := (hFV z).eq_of_nhds
  refine ⟨U, ?_, hv, ?_⟩
  · intro z
    apply (hV z).congr
    filter_upwards [hFV z, hG z, isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hfw hgw hw
    let u : ℍ := ⟨w, hw⟩
    change V z (u : ℂ) = U (ofComplex (u : ℂ))
    rw [ofComplex_apply]
    by_cases he : (u : ℂ) = (z : ℂ)
    · obtain rfl : u = z := UpperHalfPlane.ext he
      rfl
    · exact mul_left_cancel₀ (hgw he) (hfw.symm.trans (hFac u))
  · intro z
    simpa only [F, G, Function.comp_apply, ofComplex_apply] using hFac z
end NewmanParity
end P51

section P52
namespace NewmanParity
open Filter UpperHalfPlane EisensteinSeries
open scoped Topology ArithmeticFunction.sigma
noncomputable def E4SeriesInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else 240 * (σ 3 n : ℤ)
@[simp] theorem map_E4SeriesInt_modTwo :
    PowerSeries.map (Int.castRingHom (ZMod 2)) E4SeriesInt = 1 := by
  ext n
  rw [PowerSeries.coeff_map, E4SeriesInt, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split_ifs
  · simp
  · rw [map_mul, show (Int.castRingHom (ZMod 2)) 240 = 0 by decide, zero_mul]
noncomputable def E6SeriesInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else -504 * (σ 5 n : ℤ)
@[simp] theorem constantCoeff_E4SeriesInt : E4SeriesInt.constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [E4SeriesInt]
@[simp] theorem coeff_one_E4SeriesInt : E4SeriesInt.coeff 1 = 240 := by
  norm_num [E4SeriesInt]
@[simp] theorem constantCoeff_E6SeriesInt : E6SeriesInt.constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [E6SeriesInt]
noncomputable def deltaSeries (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.X * etaProduct R ^ 24
@[simp] theorem map_deltaSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (deltaSeries R) = deltaSeries S := by
  simp [deltaSeries]
end NewmanParity
end P52

section P53
namespace NewmanParity
def lvlSixUnitBlockPairs (n w : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter fun ad ↦
    ad.1 * ad.2 = n ∧ w ∣ ad.1 ∧ Nat.gcd (Nat.gcd ad.1 ad.2) 6 ∣ w
def lvlSixUnitPhaseCount (n w : ℕ) : ℕ :=
  Nat.totient w * ∑ ad ∈ lvlSixUnitBlockPairs n w, ad.2
def lvlSixUnitAdjacentCount (n : ℕ) : ℕ :=
  ((lvlSixUnitBlockPairs n 1).filter fun ad ↦
    ad.1 + 1 = ad.2 ∨ ad.2 + 1 = ad.1).card
end NewmanParity
end P53

section P54
open Matrix ModularGroup
open scoped MatrixGroups BigOperators
namespace NewmanParity
def cuspTopLeft (i : Fin 4) : ℤ := ![1,0,1,1] i
theorem cuspTranslate_apply₀₀ (p : Fin 4 × Fin 6) :
    cuspTranslate p 0 0 = cuspTopLeft p.1 := by decide +revert
def LvlSixDetCuspData.phase {n : ℕ} (x : LvlSixDetCuspData n) : ℕ :=
  x.b + x.cusp.val.2.val * x.d
theorem LvlSixDetCuspData.phase_lt {n : ℕ} (x : LvlSixDetCuspData n) :
    x.phase < x.cusp.width * x.d := by
  have hj : x.cusp.val.2.val + 1 ≤ x.cusp.width := x.cusp.property
  have h := Nat.mul_le_mul_right x.d hj
  rw [Nat.add_mul, Nat.one_mul] at h
  have hb := x.b_lt_d
  unfold LvlSixDetCuspData.phase
  omega
theorem cuspRepresentative_trace {n : ℕ} (x : LvlSixDetCuspData n) :
    x.representative.matrix 0 0 + x.representative.matrix 1 1 =
      cuspTopLeft x.cusp.val.1 * (x.a : ℤ) + cuspBottomLeft x.cusp.val.1 * (x.phase : ℤ) +
      cuspBottomRight x.cusp.val.1 * (x.d : ℤ) := by
  simp [LvlSixDetCuspData.representative, Matrix.mul_apply, Fin.sum_univ_two]
  change cuspTranslate x.cusp.val 0 0 * (x.a : ℤ) +
    (cuspTranslate x.cusp.val 1 0 * (x.b : ℤ) + cuspTranslate x.cusp.val 1 1 * (x.d : ℤ)) = _
  rw [cuspTranslate_apply₀₀, cuspTranslate_apply₁₀, cuspTranslate_apply₁₁]
  push_cast [LvlSixDetCuspData.phase]
  ring
abbrev phaseAllowed (i : Fin 4) (a d : ℕ) : Prop :=
  ((2 ∣ a ∧ 2 ∣ d) → 2 ∣ lvlSixCuspWidth i) ∧
    ((3 ∣ a ∧ 3 ∣ d) → 3 ∣ lvlSixCuspWidth i)
theorem phaseAllowed_iff (i : Fin 4) (a d : ℕ) :
    phaseAllowed i a d ↔ Nat.gcd (Nat.gcd a d) 6 ∣ lvlSixCuspWidth i := by
  let g := Nat.gcd (Nat.gcd a d) 6
  have hg₆ : g ∣ 6 := Nat.gcd_dvd_right _ _
  have hg₂ : 2 ∣ g ↔ 2 ∣ a ∧ 2 ∣ d := by
    simp [g, Nat.dvd_gcd_iff]
  have hg₃ : 3 ∣ g ↔ 3 ∣ a ∧ 3 ∣ d := by
    simp [g, Nat.dvd_gcd_iff]
  have h (x : Fin 7) (i : Fin 4) : x.val ∣ 6 → (
      (((2 ∣ x.val) → 2 ∣ lvlSixCuspWidth i) ∧
      ((3 ∣ x.val) → 3 ∣ lvlSixCuspWidth i)) ↔ x.val ∣ lvlSixCuspWidth i) := by
    decide +revert
  have hg : g < 7 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hg₆)
  simpa only [hg₂, hg₃, phaseAllowed] using h ⟨g, hg⟩ i hg₆
theorem goodPhase_zmod (i : Fin 4) (a d k : Fin 6) :
    6 ∣ a.val * d.val → lvlSixCuspWidth i ∣ a.val →
    (IsUnit ((cuspTopLeft i : ZMod 6) * (a.val : ZMod 6) +
      (cuspBottomLeft i : ZMod 6) * (k.val : ZMod 6) + (cuspBottomRight i : ZMod 6) * d.val) ↔
    phaseAllowed i a.val d.val ∧ Nat.Coprime (k.val % lvlSixCuspWidth i) (lvlSixCuspWidth i)) := by
  unfold phaseAllowed
  fin_cases i <;> decide +revert
theorem mod_six_dvd_mul_mod_six (a d : ℕ) (h : 6 ∣ a * d) : 6 ∣ (a % 6) * (d % 6) := by
  simpa only [Nat.dvd_iff_mod_eq_zero, ← Nat.mul_mod] using h
theorem natCast_mod_six (a : ℕ) : ((a % 6 : ℕ) : ZMod 6) = (a : ZMod 6) := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod _ _
theorem LvlSixDetCuspData.traceUnit_iff {n : ℕ} (hn : 6 ∣ n)
    (x : LvlSixDetCuspData n) :
    x.representative.traceUnit ↔
      Nat.gcd (Nat.gcd x.a x.d) 6 ∣ x.cusp.width ∧
      Nat.Coprime (x.phase % x.cusp.width) x.cusp.width := by
  let i := x.cusp.val.1
  have hwa : lvlSixCuspWidth i ∣ x.a % 6 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (lvlSixCuspWidth_dvd i),
      ← Nat.dvd_iff_mod_eq_zero]
    exact x.width_dvd_a
  have hn' : 6 ∣ x.a * x.d := by rw [x.det_eq]; exact hn
  have h := goodPhase_zmod i ⟨x.a % 6, Nat.mod_lt _ (by decide)⟩
    ⟨x.d % 6, Nat.mod_lt _ (by decide)⟩ ⟨x.phase % 6, Nat.mod_lt _ (by decide)⟩
    (mod_six_dvd_mul_mod_six _ _ hn') hwa
  have ha (k : ℕ) : phaseAllowed i (k % 6) (x.d % 6) ↔ phaseAllowed i k x.d := by
    simp only [phaseAllowed, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 6), Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 6)]
  rw [LvlSixDeterminantMatrix.traceUnit, cuspRepresentative_trace]
  push_cast
  change IsUnit ((cuspTopLeft i : ZMod 6) * x.a + (cuspBottomLeft i : ZMod 6) * x.phase +
    (cuspBottomRight i : ZMod 6) * x.d) ↔
    Nat.gcd (Nat.gcd x.a x.d) 6 ∣ lvlSixCuspWidth i ∧
      Nat.Coprime (x.phase % lvlSixCuspWidth i) (lvlSixCuspWidth i)
  rw [← phaseAllowed_iff]
  simpa only [natCast_mod_six, ha, Nat.mod_mod_of_dvd _ (lvlSixCuspWidth_dvd i)] using h
abbrev LvlSixUnitCuspFiber (n : ℕ) (i : Fin 4) :=
  {x : LvlSixDetCuspData n // x.cusp.val.1 = i ∧ x.representative.traceUnit}
theorem block_mem {n w a d : ℕ} (hn : 0 < n) :
    (a, d) ∈ lvlSixUnitBlockPairs n w ↔
      a * d = n ∧ w ∣ a ∧ Nat.gcd (Nat.gcd a d) 6 ∣ w := by
  rw [lvlSixUnitBlockPairs, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, h⟩⟩
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn ⟨d, h.1.symm⟩))
  · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_dvd hn ⟨a, h.1.symm.trans (Nat.mul_comm _ _)⟩))
abbrev UnitPhase (w d : ℕ) := {k : Fin (w * d) // Nat.Coprime (k.val % w) w}
theorem finProdFinEquiv_phase {d w : ℕ} (j : Fin w) (b : Fin d) :
    (finProdFinEquiv (j,b)).val = b.val + j.val * d := by
  change b.val + d * j.val = b.val + j.val * d
  rw [mul_comm d]
noncomputable def unitCuspPhaseEquiv {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) (i : Fin 4) :
    LvlSixUnitCuspFiber n i ≃
      (Σ ad : lvlSixUnitBlockPairs n (lvlSixCuspWidth i),
        UnitPhase (lvlSixCuspWidth i) ad.val.2) := by
  let w := lvlSixCuspWidth i
  let s := lvlSixUnitBlockPairs n w
  let f (x : LvlSixUnitCuspFiber n i) : Σ ad : s, UnitPhase w ad.val.2 := by
    have hw : x.val.cusp.width = w := congrArg lvlSixCuspWidth x.property.1
    have hu := (x.val.traceUnit_iff h6).mp x.property.2
    rw [hw] at hu
    refine ⟨⟨(x.val.a, x.val.d), (block_mem hn).mpr
      ⟨x.val.det_eq, hw ▸ x.val.width_dvd_a, hu.1⟩⟩, ⟨⟨x.val.phase, ?_⟩, hu.2⟩⟩
    simpa only [hw] using x.val.phase_lt
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    have hA := congrArg (fun v : Σ ad : s, UnitPhase w ad.val.2 ↦ v.1.val.1) he
    have hD := congrArg (fun v : Σ ad : s, UnitPhase w ad.val.2 ↦ v.1.val.2) he
    have hK := congrArg (fun v : Σ ad : s, UnitPhase w ad.val.2 ↦ v.2.val.val) he
    change x.val.a = y.val.a at hA
    change x.val.d = y.val.d at hD
    change x.val.phase = y.val.phase at hK
    have hd : 0 < x.val.d := Nat.zero_lt_of_lt x.val.b_lt_d
    have hJ : x.val.cusp.val.2 = y.val.cusp.val.2 := by
      apply Fin.ext
      unfold LvlSixDetCuspData.phase at hK
      replace hK := congrArg (· / x.val.d) hK
      rw [← hD, Nat.add_mul_div_right _ _ hd, Nat.add_mul_div_right _ _ hd,
        Nat.div_eq_of_lt x.val.b_lt_d, Nat.div_eq_of_lt (hD ▸ y.val.b_lt_d),
        zero_add, zero_add] at hK
      exact hK
    have hb : x.val.b = y.val.b := by
      have hh := congrArg (· % x.val.d) hK
      unfold LvlSixDetCuspData.phase at hh
      rw [← hD, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt x.val.b_lt_d, Nat.mod_eq_of_lt (hD ▸ y.val.b_lt_d)] at hh
      exact hh
    exact Subtype.ext (LvlSixDetCuspData.ext
      (Subtype.ext (Prod.ext (x.property.1.trans y.property.1.symm) hJ)) hA hb hD)
  · rintro ⟨⟨⟨a,d⟩, had⟩, ⟨k,hk⟩⟩
    obtain ⟨hdet, hwd, hg⟩ := (block_mem hn).mp had
    have ha : 0 < a := by
      by_contra! ha
      obtain rfl : a = 0 := by omega
      exact hn.ne' (by simpa using hdet.symm)
    obtain ⟨⟨j,b⟩, hjb⟩ := (finProdFinEquiv : Fin w × Fin d ≃ Fin (w * d)).surjective k
    have hj₆ : j.val < 6 := j.isLt.trans_le (Nat.le_of_dvd (by decide) (lvlSixCuspWidth_dvd i))
    let C : LvlSixCuspIndex := ⟨(i, ⟨j.val, hj₆⟩), j.isLt⟩
    let x : LvlSixDetCuspData n := ⟨C, a, b.val, d, ha, b.isLt, hdet, hwd⟩
    have he : x.phase = k.val := (finProdFinEquiv_phase j b).symm.trans
      (congrArg Fin.val hjb)
    have hU : x.representative.traceUnit := (x.traceUnit_iff h6).mpr
      ⟨hg, by
        change Nat.Coprime (x.phase % w) w
        rwa [he]⟩
    refine ⟨⟨x, rfl, hU⟩, ?_⟩
    apply Sigma.ext
    · exact Subtype.ext rfl
    · exact heq_of_eq (Subtype.ext (Fin.ext he))
noncomputable def unitResidueEquiv (w d : ℕ) :
    UnitPhase w d ≃ Fin d × {t : Fin w // Nat.Coprime t.val w} := by
  let e := (finCongr (Nat.mul_comm w d)).trans
    (finProdFinEquiv : Fin d × Fin w ≃ Fin (d * w)).symm
  have he (k : Fin (w * d)) : (e k).2.val = k.val % w := by
    change ((finProdFinEquiv : Fin d × Fin w ≃ Fin (d * w)).symm
      (finCongr (Nat.mul_comm w d) k)).2.val = _
    rw [finProdFinEquiv_symm_apply]
    rfl
  exact (e.subtypeEquiv (q := fun z : Fin d × Fin w ↦ Nat.Coprime z.2.val w)
    (fun k ↦ by rw [he])).trans
    { toFun := fun z ↦ (z.val.1, ⟨z.val.2, z.property⟩)
      invFun := fun z ↦ ⟨(z.1, z.2.val), z.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
theorem card_coprime_fin (w : ℕ) :
    Nat.card {t : Fin w // Nat.Coprime t.val w} = Nat.totient w := by
  rw [Nat.totient_eq_card_lt_and_coprime]
  exact Nat.card_congr {
    toFun := fun t ↦ ⟨t.val.val, t.val.isLt, t.property.symm⟩
    invFun := fun t ↦ ⟨⟨t.val, t.property.1⟩, t.property.2.symm⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
theorem card_unitPhase (w d : ℕ) :
    Fintype.card (UnitPhase w d) = Nat.totient w * d := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (unitResidueEquiv w d), Nat.card_prod,
    Nat.card_fin, card_coprime_fin, mul_comm]
end NewmanParity
end P54

section P55
open Complex UpperHalfPlane ModularForm ModularGroup
open scoped MatrixGroups ModularForm Real
namespace NewmanParity
def etaQuarterExponent (a b c d : ZMod 4) : ZMod 4 :=
  if c.val % 2 = 1 then c * (a + d + 1) else a * (b - c + 1) - 1
theorem etaQuarterExponent_S : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    etaQuarterExponent (-c) (-d) a b = etaQuarterExponent a b c d + 1 := by decide
theorem etaQuarterExponent_T : ∀ a b c d : ZMod 4, a * d - b * c = 1 →
    etaQuarterExponent (a + c) (b + d) c d = etaQuarterExponent a b c d + 1 := by decide
def etaQuarter (γ : SL(2, ℤ)) : ZMod 4 :=
  etaQuarterExponent (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1)
theorem neg_I_pow_four : (-Complex.I : ℂ) ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, neg_sq, I_sq]
  norm_num
noncomputable def etaSquareMultiplier (γ : SL(2, ℤ)) : ℂ :=
  (-Complex.I) ^ (etaQuarter γ).val * (etaCubeRoot ^ 2) ^ (etaCube γ).val
theorem etaSquareCubeRoot_pow_three : (etaCubeRoot ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, etaCubeRoot_pow_three, one_pow]
theorem etaSquareMultiplier_one : etaSquareMultiplier 1 = 1 := by
  have hq : etaQuarter 1 = 0 := by decide
  have hc : etaCube 1 = 0 := by decide
  simp only [etaSquareMultiplier, hq, hc, ZMod.val_zero, pow_zero, one_mul]
theorem etaSquareMultiplier_mul_S (γ : SL(2, ℤ)) :
    etaSquareMultiplier (S * γ) = -Complex.I * etaSquareMultiplier γ := by
  have hs : etaQuarter (S * γ) = etaQuarter γ + 1 := by
    simpa [etaQuarter, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaQuarterExponent_S _ _ _ _ (det_residue 4 γ)
  have hc : etaCube (S * γ) = etaCube γ := by
    simpa [etaCube, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaCubeExponent_S _ _ _ _ (det_residue 3 γ)
  unfold etaSquareMultiplier
  rw [hs, hc, pow_val_add_of_pow_eq_one _ neg_I_pow_four]
  norm_num [show (1 : ZMod 4).val = 1 by decide, show (1 : ZMod 3).val = 1 by decide]
  ac_rfl
theorem etaSquareMultiplier_mul_T (γ : SL(2, ℤ)) :
    etaSquareMultiplier (T * γ) = (-Complex.I * etaCubeRoot ^ 2) * etaSquareMultiplier γ := by
  have hs : etaQuarter (T * γ) = etaQuarter γ + 1 := by
    simpa [etaQuarter, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaQuarterExponent_T _ _ _ _ (det_residue 4 γ)
  have hc : etaCube (T * γ) = etaCube γ + 1 := by
    simpa [etaCube, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      using etaCubeExponent_T _ _ _ _ (det_residue 3 γ)
  unfold etaSquareMultiplier
  rw [hs, hc, pow_val_add_of_pow_eq_one _ neg_I_pow_four,
    pow_val_add_of_pow_eq_one _ etaSquareCubeRoot_pow_three]
  norm_num [show (1 : ZMod 4).val = 1 by decide, show (1 : ZMod 3).val = 1 by decide]
  ac_rfl
noncomputable def etaSquare (z : ℍ) : ℂ := η z ^ 2
theorem csqrt_pow_two {z : ℂ} (hz : z ≠ 0) : sqrt z ^ 2 = z := by
  rw [sqrt_eq_exp hz, ← exp_nat_mul,
    show ((2 : ℕ) : ℂ) * (log z / 2) = log z by push_cast; ring, exp_log hz]
theorem etaSquare_slash_S : etaSquare ∣[(1 : ℤ)] S = (-Complex.I : ℂ) • etaSquare := by
  funext z
  have he : η (-(z : ℂ)⁻¹) = (sqrt Complex.I)⁻¹ * (sqrt z * η z) := by
    simpa [neg_div] using eta_comp_eq_csqrt_I_inv z.coe_im_pos
  rw [SL_slash_apply, ModularGroup.denom_S, UpperHalfPlane.modular_S_smul]
  simp only [etaSquare, inv_neg, he, mul_pow, inv_pow, csqrt_pow_two I_ne_zero,
    csqrt_pow_two z.ne_zero, inv_I, zpow_neg, zpow_one, Pi.smul_apply, smul_eq_mul]
  field_simp [z.ne_zero]
theorem etaSquare_slash_T :
    etaSquare ∣[(1 : ℤ)] T = (-Complex.I * etaCubeRoot ^ 2) • etaSquare := by
  have hroot : exp (2 * π * Complex.I / 24) ^ 2 = -Complex.I * etaCubeRoot ^ 2 := by
    have hi : (-Complex.I : ℂ) = exp (-(π / 2 * Complex.I)) := by
      rw [exp_neg, exp_pi_div_two_mul_I, inv_I]
    rw [← exp_nat_mul, etaCubeRoot, ← exp_nat_mul, hi, ← exp_add,
      show -(↑π / 2 * Complex.I) + ((2 : ℕ) : ℂ) * (-(2 * π * Complex.I) / 3) =
        ((2 : ℕ) : ℂ) * (2 * π * Complex.I / 24) + -(2 * π * Complex.I) by push_cast; ring,
      exp_add, exp_neg, exp_two_pi_mul_I, inv_one, mul_one]
  funext z
  rw [SL_slash_apply, UpperHalfPlane.modular_T_smul]
  have hd : denom T z = 1 := by simp [ModularGroup.denom_apply]
  simp [hd, etaSquare, UpperHalfPlane.coe_vadd, add_comm (1 : ℂ), eta_translate_one, mul_pow, hroot]
theorem etaSquare_slash (γ : SL(2, ℤ)) :
    etaSquare ∣[(1 : ℤ)] γ = etaSquareMultiplier γ • etaSquare := by
  induction γ using (FixedDetMatrices.induction_on one_ne_zero) with
  | h0 A ha hc _ hd =>
    rw [FixedDetMatrices.reps_one_id A ha hc hd, SlashAction.slash_one,
      etaSquareMultiplier_one, one_smul]
  | hS B hb =>
    let γ : SL(2, ℤ) := B
    change etaSquare ∣[(1 : ℤ)] γ = etaSquareMultiplier γ • etaSquare at hb
    change etaSquare ∣[(1 : ℤ)] (S * γ) = etaSquareMultiplier (S * γ) • etaSquare
    rw [SlashAction.slash_mul, etaSquare_slash_S, SL_smul_slash, hb,
      etaSquareMultiplier_mul_S, smul_smul]
  | hT B hb =>
    let γ : SL(2, ℤ) := B
    change etaSquare ∣[(1 : ℤ)] γ = etaSquareMultiplier γ • etaSquare at hb
    change etaSquare ∣[(1 : ℤ)] (T * γ) = etaSquareMultiplier (T * γ) • etaSquare
    rw [SlashAction.slash_mul, etaSquare_slash_T, SL_smul_slash, hb,
      etaSquareMultiplier_mul_T, smul_smul]
theorem eta_square_transform (γ : SL(2, ℤ)) (z : ℍ) :
    η (γ • z : ℍ) ^ 2 = etaSquareMultiplier γ * denom γ z * η z ^ 2 := by
  have h := congrFun (etaSquare_slash γ) z
  rw [SL_slash_apply] at h
  simp only [etaSquare, Pi.smul_apply, smul_eq_mul, zpow_neg, zpow_one] at h
  calc
    _ = (etaSquareMultiplier γ * η z ^ 2) * denom γ z :=
      (mul_inv_eq_iff_eq_mul₀ (denom_ne_zero γ z)).mp h
    _ = _ := by ac_rfl
end NewmanParity
end P55

section P56
open Complex UpperHalfPlane ModularForm ModularGroup
open scoped MatrixGroups Real Manifold
namespace NewmanParity
noncomputable def lvlSixWeightFourEta (z : ℍ) : ℂ :=
  η z ^ 2 * η (2 * (z : ℂ)) ^ 2 * η (3 * (z : ℂ)) ^ 2 * η (6 * (z : ℂ)) ^ 2
theorem etaSquareMultiplier_four_product (a b c d : SL(2, ℤ))
    (h₄ : etaQuarter a + etaQuarter b + etaQuarter c + etaQuarter d = 0)
    (h₃ : etaCube a + etaCube b + etaCube c + etaCube d = 0) :
    etaSquareMultiplier a * etaSquareMultiplier b * etaSquareMultiplier c *
      etaSquareMultiplier d = 1 := by
  calc
    _ = (-Complex.I : ℂ) ^ (etaQuarter a + etaQuarter b + etaQuarter c + etaQuarter d).val *
        (etaCubeRoot ^ 2) ^ (etaCube a + etaCube b + etaCube c + etaCube d).val := by
      simp only [etaSquareMultiplier, pow_val_add_of_pow_eq_one _ neg_I_pow_four,
        pow_val_add_of_pow_eq_one _ etaSquareCubeRoot_pow_three]
      ac_rfl
    _ = 1 := by simp [h₄, h₃]
theorem etaQuarterExponent_lvlSix : ∀ a b k d : ZMod 4, a * d - b * (6 * k) = 1 →
    etaQuarterExponent a b (6 * k) d + etaQuarterExponent a (2 * b) (3 * k) d +
      etaQuarterExponent a (3 * b) (2 * k) d + etaQuarterExponent a (6 * b) k d = 0 := by decide
theorem eta_square_scaled_transform (γ : SL(2, ℤ)) (n : ℕ) (hn : 0 < n) (k : ℤ)
    (hk : (n : ℤ) * k = γ 1 0) (z : ℍ) :
    η ((n : ℂ) * (γ • z : ℍ)) ^ 2 =
      etaSquareMultiplier (rescaledMatrix γ n k hk) * denom γ z * η ((n : ℂ) * z) ^ 2 := by
  have h := eta_square_transform (rescaledMatrix γ n k hk) (scalePoint n hn z)
  rw [rescaledMatrix_denom] at h
  simpa only [rescaledMatrix_smul, coe_scalePoint] using h
theorem lvlSixWeightFourEta_smul (γ : SL(2, ℤ)) (hγ : (6 : ℤ) ∣ γ 1 0) (z : ℍ) :
    lvlSixWeightFourEta (γ • z) = denom γ z ^ 4 * lvlSixWeightFourEta z := by
  obtain ⟨k, hk⟩ := hγ
  have h2 : (2 : ℤ) * (3 * k) = γ 1 0 := by rw [hk]; ring
  have h3 : (3 : ℤ) * (2 * k) = γ 1 0 := by rw [hk]; ring
  have h6 : (6 : ℤ) * k = γ 1 0 := hk.symm
  let g₂ := rescaledMatrix γ 2 (3 * k) h2
  let g₃ := rescaledMatrix γ 3 (2 * k) h3
  let g₆ := rescaledMatrix γ 6 k h6
  have h₄ : etaQuarter γ + etaQuarter g₂ + etaQuarter g₃ + etaQuarter g₆ = 0 := by
    have hD := det_residue 4 γ
    rw [hk, Int.cast_mul, Int.cast_ofNat] at hD
    have hh := etaQuarterExponent_lvlSix _ _ _ _ hD
    simpa [etaQuarter, g₂, g₃, g₆, rescaledMatrix, hk] using hh
  have hC₂ : etaCube g₂ = -etaCube γ := by
    have h := etaCube_rescaledMatrix_neg γ h2 (by simp : (1 : ℤ) * γ 1 0 = γ 1 0)
      (by decide) (by simp [hk, show (3 : ZMod 3) = 0 by decide,
        show (6 : ZMod 3) = 0 by decide])
    simpa only [rescaledMatrix_one, g₂] using h
  have hC₆ : etaCube g₆ = -etaCube g₃ := by
    apply etaCube_rescaledMatrix_neg γ h6 h3 (by decide)
    push_cast
    rw [← mul_assoc, show (2 : ZMod 3) * 2 = 1 by decide, one_mul]
  have h₃ : etaCube γ + etaCube g₂ + etaCube g₃ + etaCube g₆ = 0 := by simp [hC₂, hC₆]
  have hm := etaSquareMultiplier_four_product γ g₂ g₃ g₆ h₄ h₃
  have he₂ := eta_square_scaled_transform γ 2 (by decide) (3 * k) h2 z
  have he₃ := eta_square_scaled_transform γ 3 (by decide) (2 * k) h3 z
  have he₆ := eta_square_scaled_transform γ 6 (by decide) k h6 z
  simp only [Nat.cast_ofNat] at he₂ he₃ he₆
  dsimp only [g₂, g₃, g₆] at hm
  simp only [lvlSixWeightFourEta, eta_square_transform, he₂, he₃, he₆]
  rw [← one_mul (denom γ z ^ 4 * _), ← hm]
  ring
theorem eta_square_atkinTwo (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (lvlSixAtkinLehnerTwo z : ℂ)) ^ 2 =
      etaSquareMultiplier (atkinTwoMatrix i) * (atkinTwoDenomFactor i * (3 * (z : ℂ) - 1)) *
        η ((atkinTwoScale i : ℂ) * (z : ℂ)) ^ 2 := by
  rw [← atkinTwo_argument, eta_square_transform, atkinTwo_denom, coe_scalePoint]
theorem eta_square_atkinThree (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (lvlSixAtkinLehnerThree z : ℂ)) ^ 2 =
      etaSquareMultiplier (atkinThreeMatrix i) * (atkinThreeDenomFactor i * (2 * (z : ℂ) - 1)) *
        η ((atkinThreeScale i : ℂ) * (z : ℂ)) ^ 2 := by
  rw [← atkinThree_argument, eta_square_transform, atkinThree_denom, coe_scalePoint]
theorem lvlSixWeightFourEta_atkinLehnerTwo (z : ℍ) :
    lvlSixWeightFourEta (lvlSixAtkinLehnerTwo z) = 4 * (3 * (z : ℂ) - 1) ^ 4 *
      lvlSixWeightFourEta z := by
  have hm := etaSquareMultiplier_four_product (atkinTwoMatrix 0) (atkinTwoMatrix 1)
    (atkinTwoMatrix 2) (atkinTwoMatrix 3) (by decide) (by decide)
  have h₀ := eta_square_atkinTwo 0 z
  have h₁ := eta_square_atkinTwo 1 z
  have h₂ := eta_square_atkinTwo 2 z
  have h₃ := eta_square_atkinTwo 3 z
  norm_num [show etaScale (0 : Fin 4) = 1 from rfl, show etaScale (1 : Fin 4) = 2 from rfl, show etaScale (2 : Fin 4) = 3 from rfl, show etaScale (3 : Fin 4) = 6 from rfl, show atkinTwoScale (0 : Fin 4) = 2 from rfl, show atkinTwoScale (1 : Fin 4) = 1 from rfl, show atkinTwoScale (2 : Fin 4) = 6 from rfl, show atkinTwoScale (3 : Fin 4) = 3 from rfl, show atkinTwoDenomFactor (0 : Fin 4) = 2 from rfl, show atkinTwoDenomFactor (1 : Fin 4) = 1 from rfl, show atkinTwoDenomFactor (2 : Fin 4) = 2 from rfl, show atkinTwoDenomFactor (3 : Fin 4) = 1 from rfl] at h₀ h₁ h₂ h₃
  rw [lvlSixWeightFourEta]
  simp only [coe_lvlSixAtkinLehnerTwo]
  rw [h₀, h₁, h₂, h₃, ← one_mul (4 * _), ← hm, lvlSixWeightFourEta]
  ring
theorem lvlSixWeightFourEta_atkinLehnerThree (z : ℍ) :
    lvlSixWeightFourEta (lvlSixAtkinLehnerThree z) = 9 * (2 * (z : ℂ) - 1) ^ 4 *
      lvlSixWeightFourEta z := by
  have hm := etaSquareMultiplier_four_product (atkinThreeMatrix 0) (atkinThreeMatrix 1)
    (atkinThreeMatrix 2) (atkinThreeMatrix 3) (by decide) (by decide)
  have h₀ := eta_square_atkinThree 0 z
  have h₁ := eta_square_atkinThree 1 z
  have h₂ := eta_square_atkinThree 2 z
  have h₃ := eta_square_atkinThree 3 z
  norm_num [show etaScale (0 : Fin 4) = 1 from rfl, show etaScale (1 : Fin 4) = 2 from rfl, show etaScale (2 : Fin 4) = 3 from rfl, show etaScale (3 : Fin 4) = 6 from rfl, show atkinThreeScale (0 : Fin 4) = 3 from rfl, show atkinThreeScale (1 : Fin 4) = 6 from rfl, show atkinThreeScale (2 : Fin 4) = 1 from rfl, show atkinThreeScale (3 : Fin 4) = 2 from rfl, show atkinThreeDenomFactor (0 : Fin 4) = 3 from rfl, show atkinThreeDenomFactor (1 : Fin 4) = 3 from rfl, show atkinThreeDenomFactor (2 : Fin 4) = 1 from rfl, show atkinThreeDenomFactor (3 : Fin 4) = 1 from rfl] at h₀ h₁ h₂ h₃
  rw [lvlSixWeightFourEta]
  simp only [coe_lvlSixAtkinLehnerThree]
  rw [h₀, h₁, h₂, h₃, ← one_mul (9 * _), ← hm, lvlSixWeightFourEta]
  ring
noncomputable def lvlSixWeightFourEtaProduct (q : ℂ) : ℂ :=
  etaProductAnalytic q ^ 2 * etaProductAnalytic (q ^ 2) ^ 2 *
    etaProductAnalytic (q ^ 3) ^ 2 * etaProductAnalytic (q ^ 6) ^ 2
@[simp] theorem lvlSixWeightFourEtaProduct_zero : lvlSixWeightFourEtaProduct 0 = 1 := by
  simp [lvlSixWeightFourEtaProduct, etaProductAnalytic_zero]
end NewmanParity
end P56

section P57
open Complex Filter Matrix Topology UpperHalfPlane
open scoped MatrixGroups ComplexConjugate
namespace NewmanParity
noncomputable def lvlSixDiagonalLogKernel (A : GL (Fin 2) ℝ) (w : ℂ) : ℂ :=
  deriv (lvlSixAnalyticJ ∘ ofComplex) w /
    (lvlSixAnalyticJ (ofComplex w) - lvlSixAnalyticJ (A • ofComplex w))
noncomputable def lvlSixDiagonalWeightFourKernel (n : ℕ) (A : GL (Fin 2) ℝ) (w : ℂ) : ℂ :=
  ((n : ℂ) * (A.det.val : ℂ) ^ 2 *
    lvlSixWeightFourEta (ofComplex (realMobiusChart A w)) /
      (UpperHalfPlane.denom A w ^ 4 * lvlSixWeightFourEta (ofComplex w))) *
    lvlSixDiagonalLogKernel A w
end NewmanParity
end P57

section P58
open Complex Filter Matrix Topology UpperHalfPlane
open scoped MatrixGroups ComplexConjugate
namespace NewmanParity
def LvlSixDeterminantMatrix.positiveAdjugate {m : ℕ}
    (M : LvlSixDeterminantMatrix m) : LvlSixDeterminantMatrix m := by
  refine ⟨-M.matrix.adjugate, ?_, ?_⟩
  · rw [Matrix.det_neg, show Fintype.card (Fin 2) = 2 by decide, Matrix.det_adjugate,
      show Fintype.card (Fin 2) - 1 = 1 by decide, pow_one, M.determinant]
    norm_num
  · rw [Matrix.adjugate_fin_two, Matrix.neg_apply]
    change (6 : ℤ) ∣ -(-M.matrix 1 0)
    simpa only [neg_neg] using M.level
theorem LvlSixDeterminantMatrix.positiveAdjugate_realMatrix_left_act {m : ℕ}
    (M : LvlSixDeterminantMatrix m) (hm : 0 < m) (w : ℍ) :
    M.positiveAdjugate.realMatrix hm • (M.realMatrix hm • w) = w := by
  rw [← LvlSixDeterminantMatrix.realMatrix_mul_smul hm hm M.positiveAdjugate M]
  apply LvlSixDeterminantMatrix.realMatrix_smul_eq_self_of_eq_smul_one _ _ (-(m : ℤ))
  change (-M.matrix.adjugate) * M.matrix = _
  rw [Matrix.neg_mul, Matrix.adjugate_mul, M.determinant]
  exact neg_smul (m : ℤ) (1 : Matrix (Fin 2) (Fin 2) ℤ) |>.symm
noncomputable def LvlSixNormalizedTwistedFixed.positiveAdjugate {n : ℕ} {hn : 0 < n} {z : ℍ}
    (M : LvlSixNormalizedTwistedFixed hn z) : LvlSixNormalizedTwistedFixed hn z := by
  let hm := Nat.mul_pos (lvlSixAtkinDegree_pos M.atTwo M.atThree) hn
  refine ⟨M.atTwo, M.atThree, M.raw.positiveAdjugate, ?_, ?_, ?_, ?_⟩
  · change 0 < (-M.raw.matrix.adjugate) 1 0
    rw [Matrix.adjugate_fin_two, Matrix.neg_apply]
    change 0 < -(-M.raw.matrix 1 0)
    simpa only [neg_neg] using M.lowerLeft_pos
  · intro i
    fin_cases i
    · change _ ∣ (-M.raw.matrix.adjugate) 0 0
      rw [Matrix.adjugate_fin_two, Matrix.neg_apply]
      exact dvd_neg.mpr (M.diag_dvd 1)
    · change _ ∣ (-M.raw.matrix.adjugate) 1 1
      rw [Matrix.adjugate_fin_two, Matrix.neg_apply]
      exact dvd_neg.mpr (M.diag_dvd 0)
  · exact (congrArg (M.raw.positiveAdjugate.realMatrix hm • ·) M.fixes).symm.trans
      (M.raw.positiveAdjugate_realMatrix_left_act hm z)
  · intro h
    apply M.moving
    funext w
    have he := congrFun h (M.raw.realMatrix hm • w)
    rw [M.raw.positiveAdjugate_realMatrix_left_act] at he
    exact sub_eq_zero.mpr (sub_eq_zero.mp he).symm
noncomputable def LvlSixNormalizedTwistedFixed.simpleWeightFourResidue {n : ℕ}
    {hn : 0 < n} {z : ℍ} (M : LvlSixNormalizedTwistedFixed hn z) : ℂ :=
  let A := M.raw.realMatrix (Nat.mul_pos (lvlSixAtkinDegree_pos M.atTwo M.atThree) hn)
  let ρ := fixedMobiusMultiplier A z
  (n : ℂ) * ρ ^ 2 / (1 - ρ)
end NewmanParity
end P58

section P59
open Complex Filter Matrix Topology UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
noncomputable def lvlSixWeightFourTransport (A : GL (Fin 2) ℝ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (A.det.val : ℂ) ^ 2 / UpperHalfPlane.denom A z ^ 4 * f (A • z)
theorem lvlSixWeightFourTransport_mul (A B : GL (Fin 2) ℝ) (hB : 0 < B.det.val)
    (f : ℍ → ℂ) :
    lvlSixWeightFourTransport (A * B) f =
      lvlSixWeightFourTransport B (lvlSixWeightFourTransport A f) := by
  funext z
  simp only [lvlSixWeightFourTransport, denom_cocycle_σ, UpperHalfPlane.σ,
    if_pos hB, ContinuousAlgEquiv.refl_apply, mul_smul, map_mul, Units.val_mul,
    Complex.ofReal_mul, mul_pow, mul_div_mul_comm]
  ring
theorem lvlSixWeightFourTransport_one (f : ℍ → ℂ) :
    lvlSixWeightFourTransport 1 f = f := by
  funext z
  simp [lvlSixWeightFourTransport, UpperHalfPlane.denom]
theorem lvlSixWeightFourTransport_gamma (g : CongruenceSubgroup.Gamma0 6) :
    lvlSixWeightFourTransport ((g : SL(2, ℤ)) : GL (Fin 2) ℝ) lvlSixWeightFourEta =
      lvlSixWeightFourEta := by
  have hg := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)
  funext z
  rw [lvlSixWeightFourTransport]
  change (((((g : SL(2, ℤ)) : GL (Fin 2) ℝ).det.val : ℝ) : ℂ) ^ 2 /
    UpperHalfPlane.denom (g : SL(2, ℤ)) z ^ 4) * lvlSixWeightFourEta ((g : SL(2, ℤ)) • z) = _
  rw [lvlSixWeightFourEta_smul _ hg]
  have he := pow_ne_zero 4 (UpperHalfPlane.denom_ne_zero (g : SL(2, ℤ)) z)
  have hδ : (((g : SL(2, ℤ)) : GL (Fin 2) ℝ).det.val : ℝ) = 1 := by simp
  rw [hδ, ofReal_one, one_pow]
  field_simp
theorem lvlSixWeightFourTransport_wTwo :
    lvlSixWeightFourTransport lvlSixW₂Matrix lvlSixWeightFourEta = lvlSixWeightFourEta := by
  funext z
  rw [lvlSixWeightFourTransport, lvlSixW₂Matrix_smul, lvlSixWeightFourEta_atkinLehnerTwo]
  have hd : UpperHalfPlane.denom lvlSixW₂Matrix z = 2 * (3 * (z : ℂ) - 1) := by
    simp [UpperHalfPlane.denom, lvlSixW₂Matrix]
    ring
  have hd' := UpperHalfPlane.denom_ne_zero lvlSixW₂Matrix z
  rw [hd] at hd'
  have h₀ : 3 * (z : ℂ) - 1 ≠ 0 := (mul_ne_zero_iff.mp hd').2
  rw [hd]
  norm_num [lvlSixW₂Matrix]
  field_simp
  ring
theorem lvlSixWeightFourTransport_wThree :
    lvlSixWeightFourTransport lvlSixW₃Matrix lvlSixWeightFourEta = lvlSixWeightFourEta := by
  funext z
  rw [lvlSixWeightFourTransport, lvlSixW₃Matrix_smul, lvlSixWeightFourEta_atkinLehnerThree]
  have hd : UpperHalfPlane.denom lvlSixW₃Matrix z = 3 * (2 * (z : ℂ) - 1) := by
    simp [UpperHalfPlane.denom, lvlSixW₃Matrix]
    ring
  have hd' := UpperHalfPlane.denom_ne_zero lvlSixW₃Matrix z
  rw [hd] at hd'
  have h₀ : 2 * (z : ℂ) - 1 ≠ 0 := (mul_ne_zero_iff.mp hd').2
  rw [hd]
  norm_num [lvlSixW₃Matrix]
  field_simp
  ring
theorem lvlSixProjectiveGroup_exists_weightFourMatrix (g : lvlSixProjectiveGroup) :
    ∃ A : GL (Fin 2) ℝ, 0 < A.det.val ∧ (∀ z : ℍ, A • z = g.val z) ∧
      lvlSixWeightFourTransport A lvlSixWeightFourEta = lvlSixWeightFourEta := by
  obtain ⟨δ, b, c, hg⟩ := lvlSixProjectiveGroup_normalForm g.property
  let A : GL (Fin 2) ℝ := (δ : SL(2, ℤ))
  let B : GL (Fin 2) ℝ := if b then lvlSixW₂Matrix else 1
  let C : GL (Fin 2) ℝ := if c then lvlSixW₃Matrix else 1
  have ha : 0 < A.det.val := by simp [A]
  have hb : 0 < B.det.val := by cases b <;> norm_num [B, lvlSixW₂Matrix]
  have hc : 0 < C.det.val := by cases c <;> norm_num [C, lvlSixW₃Matrix]
  have hb' : lvlSixWeightFourTransport B lvlSixWeightFourEta = lvlSixWeightFourEta := by
    cases b
    · exact lvlSixWeightFourTransport_one _
    · exact lvlSixWeightFourTransport_wTwo
  have hc' : lvlSixWeightFourTransport C lvlSixWeightFourEta = lvlSixWeightFourEta := by
    cases c
    · exact lvlSixWeightFourTransport_one _
    · exact lvlSixWeightFourTransport_wThree
  have hB (z : ℍ) : B • z = optionalAtkin false b z := by
    cases b <;> simp [B, optionalAtkin, lvlSixAtkinPerm_false_apply, lvlSixW₂Matrix_smul]
  have hC (z : ℍ) : C • z = optionalAtkin true c z := by
    cases c <;> simp [C, optionalAtkin, lvlSixAtkinPerm_true_apply, lvlSixW₃Matrix_smul]
  refine ⟨(A * B) * C, ?_, ?_, ?_⟩
  · simp only [map_mul, Units.val_mul]
    exact mul_pos (mul_pos ha hb) hc
  · intro z
    rw [mul_smul, mul_smul, hC, hB, hg, Equiv.Perm.mul_apply, lvlSixGammaPerm_apply,
      lvlSixAtkinRepresentative, Equiv.Perm.mul_apply]
    rfl
  · rw [lvlSixWeightFourTransport_mul _ _ hc, lvlSixWeightFourTransport_mul _ _ hb,
      lvlSixWeightFourTransport_gamma δ, hb', hc']
theorem hasDerivAt_realMobiusChart_det (A : GL (Fin 2) ℝ) (z : ℍ) :
    HasDerivAt (realMobiusChart A) ((A.det.val : ℂ) / UpperHalfPlane.denom A z ^ 2) (z : ℂ) := by
  let a : ℂ := A 0 0
  let b : ℂ := A 0 1
  let c : ℂ := A 1 0
  let d : ℂ := A 1 1
  let Z : ℂ := z
  have hN : HasDerivAt (fun w ↦ a * w + b) a Z := by
    simpa using (((hasDerivAt_id Z).const_mul a).add_const b)
  have hD : HasDerivAt (fun w ↦ c * w + d) c Z := by
    simpa using (((hasDerivAt_id Z).const_mul c).add_const d)
  have h := hN.div hD (denom_ne_zero A z)
  have he : (A.det.val : ℂ) = a * d - b * c := by
    change (((A.val.det : ℝ) : ℂ)) = _
    rw [Matrix.det_fin_two]
    push_cast
    rfl
  convert h using 1 <;> try rfl
  change (A.det.val : ℂ) / (c * Z + d) ^ 2 =
    (a * (c * Z + d) - (a * Z + b) * c) / (c * Z + d) ^ 2
  rw [he]
  congr 1
  ring
end NewmanParity
end P59

section P60
open Complex Filter Matrix Topology UpperHalfPlane
open scoped MatrixGroups BigOperators
namespace NewmanParity
abbrev rawPos {n : ℕ} {hn : 0 < n} {z : ℍ}
    (M : LvlSixNormalizedTwistedFixed hn z) : 0 < lvlSixAtkinDegree M.atTwo M.atThree * n :=
  Nat.mul_pos (lvlSixAtkinDegree_pos M.atTwo M.atThree) hn
noncomputable abbrev LvlSixNormalizedTwistedFixed.realMatrix {n : ℕ} {hn : 0 < n} {z : ℍ}
    (M : LvlSixNormalizedTwistedFixed hn z) :=
  M.raw.realMatrix (Nat.mul_pos (lvlSixAtkinDegree_pos M.atTwo M.atThree) hn)
noncomputable def lvlSixFixedRawOfWitness {n : ℕ} {hn : 0 < n}
    {C : LvlSixMovingDeterminantCoset hn} {z : ℍ}
    (g : LvlSixDiagonalFixedWitness hn (Quotient.out C.val) z) :
    LvlSixNormalizedTwistedFixed hn z :=
  lvlSixTwistedWitnessEquiv hn z ⟨C, g.val, g.property⟩
noncomputable def witnessMultiplier {n : ℕ} {hn : 0 < n}
    {C : LvlSixMovingDeterminantCoset hn} {z : ℍ}
    (g : LvlSixDiagonalFixedWitness hn (Quotient.out C.val) z) : ℂ :=
  fixedMobiusMultiplier ((lvlSixFixedRawOfWitness g).realMatrix) z
end NewmanParity
end P60

section P61
open Complex Filter Matrix Topology UpperHalfPlane
open scoped MatrixGroups BigOperators
namespace NewmanParity
theorem lvlSixWeightFourTransport_congr {A B : GL (Fin 2) ℝ}
    (hA : 0 < A.det.val) (hB : 0 < B.det.val) (h : ∀ w : ℍ, A • w = B • w)
    (f : ℍ → ℂ) : lvlSixWeightFourTransport A f = lvlSixWeightFourTransport B f := by
  funext z
  have he : realMobiusChart A =ᶠ[𝓝 (z : ℂ)] realMobiusChart B := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
    let y : ℍ := ⟨w, hw⟩
    change realMobiusChart A (y : ℂ) = realMobiusChart B (y : ℂ)
    rw [realMobiusChart_coe hA, realMobiusChart_coe hB, h]
  have hder := ((hasDerivAt_realMobiusChart_det A z).congr_of_eventuallyEq he.symm).unique
    (hasDerivAt_realMobiusChart_det B z)
  have hs := congrArg (fun c : ℂ ↦ c ^ 2) hder
  simp only [div_pow, ← pow_mul] at hs
  simp only [lvlSixWeightFourTransport, h, hs]
theorem lvlSixWeightFourTransport_left_invariant
    {A B : GL (Fin 2) ℝ} (hA : 0 < A.det.val) (hB : 0 < B.det.val)
    (g : lvlSixProjectiveGroup) (h : ∀ w : ℍ, A • w = g.val (B • w)) :
    lvlSixWeightFourTransport A lvlSixWeightFourEta =
      lvlSixWeightFourTransport B lvlSixWeightFourEta := by
  obtain ⟨G, hG, hact, hE⟩ := lvlSixProjectiveGroup_exists_weightFourMatrix g
  have hGB : 0 < (G * B).det.val := by
    rw [map_mul, Units.val_mul]
    exact mul_pos hG hB
  have he (w : ℍ) : A • w = (G * B) • w := by rw [mul_smul, hact, h]
  rw [lvlSixWeightFourTransport_congr hA hGB he, lvlSixWeightFourTransport_mul _ _ hB, hE]
noncomputable abbrev movingFintype {n : ℕ} (hn : 0 < n) :
    Fintype (LvlSixMovingDeterminantCoset hn) := by
  classical
  let : Finite (LvlSixDeterminantCoset n) := finite_lvlSixDeterminantCoset hn
  exact Fintype.ofFinite _
noncomputable abbrev rawFintype {n : ℕ} (hn : 0 < n) (z : ℍ) :
    Fintype (LvlSixNormalizedTwistedFixed hn z) := by
  classical
  let : Finite (LvlSixNormalizedTwistedFixed hn z) := finite_lvlSixNormalizedTwistedFixed hn z
  exact Fintype.ofFinite _
noncomputable abbrev witnessFintype {n : ℕ} (hn : 0 < n) (z : ℍ)
    (C : LvlSixMovingDeterminantCoset hn) :
    Fintype (LvlSixDiagonalFixedWitness hn (Quotient.out C.val) z) := by
  classical
  let : Finite (LvlSixDiagonalFixedWitness hn (Quotient.out C.val) z) :=
    finite_lvlSixDiagonalFixedWitness hn _ z
  exact Fintype.ofFinite _
noncomputable def lvlSixDeterminantWeightFourDifferential {n : ℕ} (hn : 0 < n) (w : ℂ) : ℂ :=
  letI := movingFintype hn
  ∑ C : LvlSixMovingDeterminantCoset hn,
    lvlSixDiagonalWeightFourKernel n ((Quotient.out C.val).realMatrix hn) w
noncomputable def lvlSixDeterminantWeightFourSimpleSum {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ :=
  letI := rawFintype hn z
  ∑ M : LvlSixNormalizedTwistedFixed hn z, M.simpleWeightFourResidue
noncomputable def lvlSixDeterminantWeightFourPairedSum {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ :=
  letI := rawFintype hn z
  ∑ M : LvlSixNormalizedTwistedFixed hn z,
    ((n : ℂ) - ((M.raw.matrix 0 0 : ℂ) + (M.raw.matrix 1 1 : ℂ)) ^ 2 /
      (lvlSixAtkinDegree M.atTwo M.atThree : ℂ))
noncomputable def ordinarySigmaEquivRaw {n : ℕ} (hn : 0 < n) (z : ℍ) :
    (Σ C : LvlSixMovingDeterminantCoset hn,
      LvlSixDiagonalFixedWitness hn (Quotient.out C.val) z) ≃
      LvlSixNormalizedTwistedFixed hn z :=
  (show _ ≃ LvlSixVanishingTwistedWitness hn z from
    ⟨fun g ↦ ⟨g.1, g.2.val, g.2.property⟩, fun g ↦ ⟨g.coset, ⟨g.g, g.fixes⟩⟩,
      by rintro ⟨C, g, hg⟩; rfl, by rintro ⟨C, g, hg⟩; rfl⟩).trans
    (lvlSixTwistedWitnessEquiv hn z)
end NewmanParity
end P61

section P62
open Complex Matrix UpperHalfPlane
open scoped MatrixGroups BigOperators
namespace NewmanParity
theorem realMatrix_det_pos {n : ℕ} (hn : 0 < n) (M : LvlSixDeterminantMatrix n) :
    0 < (M.realMatrix hn).det.val := by
  rw [M.realMatrix_det]
  exact_mod_cast hn
noncomputable def lvlSixDeterminantTransportEta {n : ℕ} (hn : 0 < n)
    (C : LvlSixDeterminantCoset n) : ℍ → ℂ :=
  Quotient.liftOn C (fun M ↦ lvlSixWeightFourTransport (M.realMatrix hn) lvlSixWeightFourEta)
    (by
      rintro M N ⟨g, hg⟩
      apply lvlSixWeightFourTransport_left_invariant (realMatrix_det_pos hn M)
        (realMatrix_det_pos hn N) ⟨lvlSixGammaPerm g, lvlSixGammaPerm_mem g⟩
      intro z
      change g • N = M at hg
      rw [← hg, LvlSixDeterminantMatrix.realMatrix_smul_smul, lvlSixGammaPerm_apply])
@[simp] theorem lvlSixDeterminantTransportEta_mk {n : ℕ} (hn : 0 < n)
    (M : LvlSixDeterminantMatrix n) :
    lvlSixDeterminantTransportEta hn (Quotient.mk _ M) =
      lvlSixWeightFourTransport (M.realMatrix hn) lvlSixWeightFourEta := by
  unfold lvlSixDeterminantTransportEta
  rfl
noncomputable def determinantEtaRatio {n : ℕ} (hn : 0 < n)
    (C : LvlSixDeterminantCoset n) (w : ℍ) : ℂ :=
  lvlSixDeterminantTransportEta hn C w / lvlSixWeightFourEta w
noncomputable def lvlSixDeterminantWeightFourQuotient {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ :=
  letI := movingFintype hn
  ∑ C : LvlSixMovingDeterminantCoset hn,
    (n : ℂ) * determinantEtaRatio hn C.val z / lvlSixDeterminantDiagonalFactor hn C.val z
end NewmanParity
end P62

section P63
open Complex Matrix UpperHalfPlane ModularGroup
open scoped MatrixGroups
namespace NewmanParity
noncomputable def triangularReal (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : ℝ), (b : ℝ); 0, (d : ℝ)] (by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
    exact (mul_pos (by exact_mod_cast ha) (by exact_mod_cast hd)).ne')
theorem triangularReal_det (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    (triangularReal a b d ha hd).det.val = (a : ℝ) * d := by
  change Matrix.det !![(a : ℝ), (b : ℝ); 0, (d : ℝ)] = _
  rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
theorem triangularReal_det_pos (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) :
    0 < (triangularReal a b d ha hd).det.val := by
  rw [triangularReal_det]
  exact mul_pos (by exact_mod_cast ha) (by exact_mod_cast hd)
theorem triangularReal_denom (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) (z : ℂ) :
    UpperHalfPlane.denom (triangularReal a b d ha hd) z = (d : ℂ) := by
  simp [UpperHalfPlane.denom, triangularReal]
theorem triangularReal_smul_coe (a b d : ℕ) (ha : 0 < a) (hd : 0 < d) (z : ℍ) :
    (triangularReal a b d ha hd • z : ℍ).coe = ((a : ℂ) * z + (b : ℂ)) / d := by
  rw [coe_smul_of_det_pos (triangularReal_det_pos _ _ _ ha hd), triangularReal_denom]
  simp [UpperHalfPlane.num, triangularReal]
theorem LvlSixDetCuspData.representative_realMatrix_smul {n : ℕ}
    (hn : 0 < n) (x : LvlSixDetCuspData n) (z : ℍ) :
    x.representative.realMatrix hn • z = x.cusp.matrix •
      (triangularReal x.a x.b x.d x.a_pos (Nat.zero_lt_of_lt x.b_lt_d) • z) := by
  let U := triangularReal x.a x.b x.d x.a_pos (Nat.zero_lt_of_lt x.b_lt_d)
  change x.representative.realMatrix hn • z = Matrix.SpecialLinearGroup.mapGL ℝ x.cusp.matrix •
    (U • z)
  rw [← mul_smul]
  congr 1
  apply Units.ext
  change (Int.castRingHom ℝ).mapMatrix
      ((x.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) * !![(x.a : ℤ), x.b; 0, x.d]) =
    (Int.castRingHom ℝ).mapMatrix (x.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) *
      !![(x.a : ℝ), x.b; 0, x.d]
  rw [map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp
end NewmanParity
end P63

section P64
open Complex Filter Function.Periodic Matrix Topology UpperHalfPlane ModularGroup
open scoped MatrixGroups
namespace NewmanParity
noncomputable def lvlSixOrdinaryCuspChart (i : Fin 4) : ℍ → ℍ :=
  ![id, lvlSixFricke, lvlSixAtkinLehnerTwo, lvlSixAtkinLehnerThree] i
noncomputable def lvlSixOrdinaryCuspConstant (i : Fin 4) : ℂ :=
  ![0, 11 / 2, -5 / 2, -7 / 2] i
noncomputable def lvlSixOrdinaryCuspSlope (i : Fin 4) : ℂ :=
  ![0, 72, -8, 9] i
theorem lvlSixOrdinaryCuspSlope_ne_zero {i : Fin 4} (hi : i ≠ 0) :
    lvlSixOrdinaryCuspSlope i ≠ 0 := by
  fin_cases i <;> norm_num [lvlSixOrdinaryCuspSlope] at *
theorem tendsto_lvlSixOrdinaryCuspChart_sub_const_div (i : Fin 4) (hi : i ≠ 0) :
    Tendsto (fun z : ℍ ↦ (lvlSixOrdinaryX (lvlSixOrdinaryCuspChart i z) -
      lvlSixOrdinaryCuspConstant i) / qParam 1 (z : ℂ))
      atImInfty (𝓝 (lvlSixOrdinaryCuspSlope i)) := by
  have h (j : Fin 3) :=
    (analyticAt_lvlSixOrdinaryFiniteCuspFactor j).1.continuousAt.tendsto.comp
      (qParam_tendsto_atImInfty zero_lt_one)
  fin_cases i
  · exact (hi rfl).elim
  · have hh := h 2
    rw [(analyticAt_lvlSixOrdinaryFiniteCuspFactor 2).2] at hh
    apply hh.congr'
    filter_upwards with z
    change lvlSixOrdinaryFiniteCuspFactor 2 (qParam 1 (z : ℂ)) =
      (lvlSixOrdinaryX (lvlSixFricke z) - lvlSixOrdinaryFiniteCuspValue 2) / _
    rw [(lvlSixOrdinaryX_finiteCuspCharts z).2.2, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (qParam_ne_zero _)]
  · have hh := h 0
    rw [(analyticAt_lvlSixOrdinaryFiniteCuspFactor 0).2] at hh
    apply hh.congr'
    filter_upwards with z
    change lvlSixOrdinaryFiniteCuspFactor 0 (qParam 1 (z : ℂ)) =
      (lvlSixOrdinaryX (lvlSixAtkinLehnerTwo z) - lvlSixOrdinaryFiniteCuspValue 0) / _
    rw [(lvlSixOrdinaryX_finiteCuspCharts z).1, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (qParam_ne_zero _)]
  · have hh := h 1
    rw [(analyticAt_lvlSixOrdinaryFiniteCuspFactor 1).2] at hh
    apply hh.congr'
    filter_upwards with z
    change lvlSixOrdinaryFiniteCuspFactor 1 (qParam 1 (z : ℂ)) =
      (lvlSixOrdinaryX (lvlSixAtkinLehnerThree z) - lvlSixOrdinaryFiniteCuspValue 1) / _
    rw [(lvlSixOrdinaryX_finiteCuspCharts z).2.1, add_sub_cancel_left,
      mul_div_cancel_left₀ _ (qParam_ne_zero _)]
theorem tendsto_lvlSixOrdinaryCuspChart (i : Fin 4) (hi : i ≠ 0) :
    Tendsto (fun z : ℍ ↦ lvlSixOrdinaryX (lvlSixOrdinaryCuspChart i z)) atImInfty
      (𝓝 (lvlSixOrdinaryCuspConstant i)) := by
  have h := (tendsto_const_nhds (x := lvlSixOrdinaryCuspConstant i)).add
    ((qParam_tendsto_atImInfty zero_lt_one).mul
      (tendsto_lvlSixOrdinaryCuspChart_sub_const_div i hi))
  simp only [zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards with z
  rw [mul_div_cancel₀ _ (qParam_ne_zero _), add_sub_cancel]
theorem cuspRepresentative_eq_ordinaryChart (i : Fin 4) (z : ℍ) :
    cuspRepresentative i • z = lvlSixOrdinaryCuspChart i
      (inverseCuspWidth (lvlSixCuspWidth i) (lvlSixCuspWidth_pos i) • z) := by
  fin_cases i
  · change (1 : SL(2, ℤ)) • z = inverseCuspWidth 1 (by decide) • z
    apply UpperHalfPlane.ext
    simp [inverseCuspWidth, coe_pos_real_smul]
  · change S • z = lvlSixFricke (inverseCuspWidth 6 (by decide) • z)
    simp only [cuspS_smul, sixthScale, inverseCuspWidth, one_div, Nat.cast_ofNat]
  · change cuspTwoMatrix • z = lvlSixAtkinLehnerTwo (inverseCuspWidth 2 (by decide) • z)
    simp only [cuspTwoMatrix_smul, halfScale, inverseCuspWidth, one_div, Nat.cast_ofNat]
  · change cuspThreeMatrix • z = lvlSixAtkinLehnerThree (inverseCuspWidth 3 (by decide) • z)
    simp only [cuspThreeMatrix_smul, thirdScale, inverseCuspWidth, one_div, Nat.cast_ofNat]
theorem LvlSixDetCuspBlock.representative_smul_eq_ordinaryChart {n : ℕ}
    (hn : 0 < n) (B : LvlSixDetCuspBlock n) (k : Fin B.den) (z : ℍ) :
    ((lvlSixDetCuspBlockEquiv n).symm ⟨B,k⟩).representative.realMatrix hn • z =
      lvlSixOrdinaryCuspChart B.i (B.point k z) := by
  let x := B.toCuspData k
  let U := triangularReal x.a x.b x.d x.a_pos (Nat.zero_lt_of_lt x.b_lt_d)
  let j : ℤ := ((k.val / B.d : ℕ) : ℤ)
  change x.representative.realMatrix hn • z = _
  rw [x.representative_realMatrix_smul hn]
  change (cuspRepresentative B.i * T ^ j) • (U • z) = _
  rw [mul_smul, cuspRepresentative_eq_ordinaryChart]
  congr 1
  apply UpperHalfPlane.ext
  rw [coe_pos_real_smul, modular_T_zpow_smul, coe_vadd, B.point_coe]
  simp only [inverseCuspWidth, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_intCast]
  rw [show ((U • z : ℍ) : ℂ) = ((x.a : ℂ) * z + (x.b : ℂ)) / x.d from
    triangularReal_smul_coe _ _ _ _ _ _]
  dsimp only [j]
  rw [Int.cast_natCast]
  have hden : (B.den : ℂ) = (B.d : ℂ) * (lvlSixCuspWidth B.i : ℂ) := by
    rw [LvlSixDetCuspBlock.den, Nat.cast_mul]
  have hb : (B.d : ℂ) ≠ 0 := by exact_mod_cast B.d_pos.ne'
  have hw : (lvlSixCuspWidth B.i : ℂ) ≠ 0 := by
    exact_mod_cast (lvlSixCuspWidth_pos B.i).ne'
  change (↑(lvlSixCuspWidth B.i) : ℂ)⁻¹ *
      ((↑(k.val / B.d) : ℂ) + (((B.a : ℂ) * z + ↑(k.val % B.d)) / ↑B.d)) = _
  rw [hden, ← show (↑(k.val % B.d + B.d * (k.val / B.d)) : ℂ) = (k.val : ℂ) by
    rw [Nat.mod_add_div]]
  push_cast
  field_simp [hb, hw]
  ring
abbrev LvlSixUnitCuspBlock (n : ℕ) :=
  {B : LvlSixDetCuspBlock n // Nat.gcd (Nat.gcd B.a B.d) 6 ∣ lvlSixCuspWidth B.i}
abbrev LvlSixUnitBlockPhase {n : ℕ} (B : LvlSixUnitCuspBlock n) :=
  {k : Fin B.val.den // Nat.Coprime (k.val % lvlSixCuspWidth B.val.i) (lvlSixCuspWidth B.val.i)}
theorem phase_toCuspData {n : ℕ} (B : LvlSixDetCuspBlock n) (k : Fin B.den) :
    (B.toCuspData k).phase = k.val := by
  change k.val % B.d + (k.val / B.d) * B.d = _
  rw [Nat.mul_comm (k.val / B.d), Nat.mod_add_div]
theorem traceUnit_toCuspData_iff {n : ℕ} (h6 : 6 ∣ n)
    (B : LvlSixDetCuspBlock n) (k : Fin B.den) :
    (B.toCuspData k).representative.traceUnit ↔
      (Nat.gcd (Nat.gcd B.a B.d) 6 ∣ lvlSixCuspWidth B.i) ∧
        Nat.Coprime (k.val % lvlSixCuspWidth B.i) (lvlSixCuspWidth B.i) := by
  rw [(B.toCuspData k).traceUnit_iff h6, phase_toCuspData]
  rfl
noncomputable def lvlSixUnitCuspBlockEquiv {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    (Σ B : LvlSixUnitCuspBlock n, LvlSixUnitBlockPhase B) ≃ LvlSixUnitDeterminantCoset n := by
  let f : (Σ B : LvlSixUnitCuspBlock n, LvlSixUnitBlockPhase B) ≃
      {X : Σ B : LvlSixDetCuspBlock n, Fin B.den //
        (Nat.gcd (Nat.gcd X.1.a X.1.d) 6 ∣ lvlSixCuspWidth X.1.i) ∧
          Nat.Coprime (X.2.val % lvlSixCuspWidth X.1.i) (lvlSixCuspWidth X.1.i)} :=
    { toFun := fun ⟨⟨B,hB⟩,⟨k,hk⟩⟩ ↦ ⟨⟨B,k⟩,hB,hk⟩
      invFun := fun y ↦ ⟨⟨y.val.1,y.property.1⟩,⟨y.val.2,y.property.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact f.trans (((lvlSixDetCuspBlockEquiv n).symm.subtypeEquiv
    (q := fun x ↦ x.representative.traceUnit)
    (fun ⟨B,k⟩ ↦ (traceUnit_toCuspData_iff h6 B k).symm)).trans
    ((lvlSixDetCuspDataEquiv hn).subtypeEquiv (fun x ↦ by
      rw [lvlSixDetCuspDataEquiv_apply, LvlSixDetCuspData.coset,
        lvlSixDeterminantCosetTraceUnit_mk])))
theorem lvlSixUnitDeterminantValue_eq_cuspBlock {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (B : LvlSixUnitCuspBlock n) (k : LvlSixUnitBlockPhase B) (z : ℍ) :
    lvlSixUnitDeterminantValue hn (lvlSixUnitCuspBlockEquiv hn h6 ⟨B,k⟩) z =
      lvlSixOrdinaryX (lvlSixOrdinaryCuspChart B.val.i (B.val.point k.val z)) := by
  let x := B.val.toCuspData k.val
  have hx : x.representative.traceUnit :=
    (traceUnit_toCuspData_iff h6 B.val k.val).mpr ⟨B.property,k.property⟩
  have hx' : lvlSixDeterminantCosetTraceUnit (lvlSixDetCuspDataEquiv hn x) := by
    rw [lvlSixDetCuspDataEquiv_apply, LvlSixDetCuspData.coset,
      lvlSixDeterminantCosetTraceUnit_mk]
    exact hx
  change lvlSixUnitDeterminantValue hn
    ⟨lvlSixDetCuspDataEquiv hn x, hx'⟩ z = _
  have hC : (⟨lvlSixDetCuspDataEquiv hn x, hx'⟩ : LvlSixUnitDeterminantCoset n) =
      ⟨Quotient.mk _ x.representative, (lvlSixDeterminantCosetTraceUnit_mk _).mpr hx⟩ := by
    exact Subtype.ext (lvlSixDetCuspDataEquiv_apply hn x)
  rw [hC, lvlSixUnitDeterminantValue_mk hn x.representative hx]
  exact congrArg lvlSixOrdinaryX (B.val.representative_smul_eq_ordinaryChart hn k.val z)
end NewmanParity
end P64

section P65
open Complex Filter Function.Periodic Topology UpperHalfPlane
open scoped BigOperators
namespace NewmanParity
noncomputable def cuspQ (z : ℍ) : ℂ := qParam 1 (z : ℂ)
theorem cuspQ_tendsto : Tendsto cuspQ atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty zero_lt_one
theorem cuspQ_ne_zero (z : ℍ) : cuspQ z ≠ 0 := qParam_ne_zero _
def CuspJet (f : ℍ → ℂ) (a b : ℂ) : Prop :=
  Tendsto (fun z ↦ (f z - a) / cuspQ z) atImInfty (𝓝 b)
theorem CuspJet.tendsto {f : ℍ → ℂ} {a b : ℂ} (h : CuspJet f a b) :
    Tendsto f atImInfty (𝓝 a) := by
  have he := (tendsto_const_nhds (x := a)).add (cuspQ_tendsto.mul h)
  simp only [zero_mul, add_zero] at he
  apply Tendsto.congr' _ he
  filter_upwards with z
  rw [mul_div_cancel₀ _ (cuspQ_ne_zero z), add_sub_cancel]
theorem CuspJet.const (a : ℂ) : CuspJet (fun _ ↦ a) a 0 := by
  simp [CuspJet]
theorem CuspJet.fun_mul {f g : ℍ → ℂ} {a b c d : ℂ}
    (hf : CuspJet f a b) (hg : CuspJet g c d) :
    CuspJet (fun z ↦ f z * g z) (a * c) (b * c + a * d) := by
  have ht := (hf.mul hg.tendsto).add ((tendsto_const_nhds (x := a)).mul hg)
  apply Tendsto.congr' _ ht
  filter_upwards with z
  field_simp [cuspQ_ne_zero z]
  ring
theorem CuspJet.fun_pow {f : ℍ → ℂ} {a b : ℂ}
    (hf : CuspJet f a b) (n : ℕ) :
    CuspJet (fun z ↦ f z ^ n) (a ^ n) (n * a ^ (n - 1) * b) := by
  induction n with
  | zero => simpa using CuspJet.const 1
  | succ n ih =>
    have hm := ih.fun_mul hf
    rw [pow_succ a n]
    simp_rw [Nat.cast_succ, Nat.add_sub_cancel]
    change CuspJet (fun z ↦ f z ^ (n + 1)) _ _
    simp_rw [pow_succ (f _) n]
    convert hm using 1
    cases n with
    | zero => simp
    | succ n =>
      simp [pow_succ a n]
      ring
theorem CuspJet.prod_of_leading_one {ι : Type*} (s : Finset ι)
    (f : ι → ℍ → ℂ) (b : ι → ℂ) (hf : ∀ i ∈ s, CuspJet (f i) 1 (b i)) :
    CuspJet (fun z ↦ ∏ i ∈ s, f i z) 1 (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty] using CuspJet.const 1
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi, Finset.sum_insert hi, one_mul, mul_one] using
      (hf i (Finset.mem_insert_self i s)).fun_mul
        (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
theorem CuspJet.congr {f g : ℍ → ℂ} {a b : ℂ}
    (hf : CuspJet f a b) (he : ∀ z, f z = g z) : CuspJet g a b :=
  hf.congr' (.of_forall fun z ↦ congrArg (fun y ↦ (y - a) / cuspQ z) (he z))
theorem cuspJet_cuspQ_mul_J :
    CuspJet (fun z ↦ cuspQ z * lvlSixAnalyticJ z) 1 0 := by
  obtain ⟨H, hH, he⟩ := lvlSixRegularAnalyticJ_eventually_eq_one_add_sq
  have hl := cuspQ_tendsto.mul (hH.continuousAt.tendsto.comp cuspQ_tendsto)
  simp only [zero_mul] at hl
  apply Tendsto.congr' _ hl
  filter_upwards [he.comp_tendsto cuspQ_tendsto] with z hz
  change cuspQ z * H (cuspQ z) = (cuspQ z * lvlSixAnalyticJ z - 1) / cuspQ z
  change lvlSixRegularAnalyticJ (cuspQ z) = 1 + cuspQ z ^ 2 * H (cuspQ z) at hz
  have h := qParam_mul_lvlSixAnalyticJ z
  change cuspQ z * lvlSixAnalyticJ z = lvlSixRegularAnalyticJ (cuspQ z) at h
  rw [h, hz]
  field_simp [cuspQ_ne_zero z]
  ring
noncomputable def lvlSixDiagonalPoleOrder {n : ℕ} (hn : 0 < n) : ℕ := by
  classical
  let : Finite (LvlSixDetCuspBlock n) := finite_lvlSixDetCuspBlock hn
  let : Fintype (LvlSixDetCuspBlock n) := Fintype.ofFinite _
  exact ∑ B : LvlSixDetCuspBlock n, B.poleOrder
noncomputable def lvlSixDiagonalLeading {n : ℕ} (hn : 0 < n) : ℂ := by
  classical
  let : Finite (LvlSixDetCuspBlock n) := finite_lvlSixDetCuspBlock hn
  let : Fintype (LvlSixDetCuspBlock n) := Fintype.ofFinite _
  exact ∏ B : LvlSixDetCuspBlock n, B.cuspLeading
noncomputable def lvlSixDiagonalAdjacentCount {n : ℕ} (hn : 0 < n) : ℕ := by
  classical
  let : Finite (LvlSixDetCuspBlock n) := finite_lvlSixDetCuspBlock hn
  let : Fintype (LvlSixDetCuspBlock n) := Fintype.ofFinite _
  exact ∑ B : LvlSixDetCuspBlock n,
    if B.a + 1 = B.den ∨ B.den + 1 = B.a then 1 else 0
end NewmanParity
end P65

section P66
open Filter Function.Periodic Topology UpperHalfPlane
open scoped BigOperators
namespace NewmanParity
theorem tendsto_lvlSixAnalyticJ_sub_pole :
    Tendsto (fun z : ℍ ↦ lvlSixAnalyticJ z - (qParam 1 (z : ℂ))⁻¹) atImInfty (𝓝 0) := by
  apply cuspJet_cuspQ_mul_J.congr'
  filter_upwards with z
  rw [sub_div, mul_div_cancel_left₀ _ (cuspQ_ne_zero z), one_div]
  rfl
theorem tendsto_ordinaryX_sub_extendedJ :
    Tendsto (fun z : ℍ ↦ lvlSixOrdinaryX z - lvlSixAnalyticJ z) atImInfty (𝓝 (1 / 2)) := by
  have h := tendsto_lvlSixOrdinaryX_sub_pole.sub tendsto_lvlSixAnalyticJ_sub_pole
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with z
  ring
theorem tendsto_prod_diff_div {ι : Type*} (s : Finset ι)
    {F G : ι → ℍ → ℂ} {l : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (F i) atImInfty (𝓝 (l i)))
    (hg : ∀ i ∈ s, Tendsto (G i) atImInfty (𝓝 (l i)))
    (hfg : ∀ i ∈ s, Tendsto (fun z ↦ (F i z - G i z) / cuspQ z) atImInfty (𝓝 0)) :
    Tendsto (fun z ↦ ((∏ i ∈ s, F i z) - ∏ i ∈ s, G i z) / cuspQ z) atImInfty (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hS : ∀ i ∈ s, i ∈ insert a s := fun _ hi ↦ Finset.mem_insert_of_mem hi
    have hs := ih (fun i hi ↦ hf i (hS i hi)) (fun i hi ↦ hg i (hS i hi))
      (fun i hi ↦ hfg i (hS i hi))
    have hP : Tendsto (fun z ↦ ∏ i ∈ s, G i z) atImInfty (𝓝 (∏ i ∈ s, l i)) :=
      tendsto_finsetProd _ fun i hi ↦ hg i (hS i hi)
    have hh := ((hf a (Finset.mem_insert_self a s)).mul hs).add
      ((hfg a (Finset.mem_insert_self a s)).mul hP)
    simp only [mul_zero, zero_mul, add_zero] at hh
    apply hh.congr'
    filter_upwards with z
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    ring
namespace LvlSixDetCuspBlock
variable {n : ℕ} (B : LvlSixDetCuspBlock n)
noncomputable def branchQ (z : ℍ) : ℂ := qParam (B.den : ℝ) (z : ℂ)
theorem branchQ_tendsto : Tendsto B.branchQ atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty (by exact_mod_cast B.den_pos)
theorem branchQ_pow (z : ℍ) : B.branchQ z ^ B.den = cuspQ z :=
  qParam_natCast_pow _ B.den_pos.ne' z
noncomputable def widthOneFactorX (k : Fin B.den) (z : ℍ) : ℂ :=
  B.branchQ z ^ max B.a B.den * (lvlSixOrdinaryX z - lvlSixOrdinaryX (B.point k z))
noncomputable def widthOneFactorJ (k : Fin B.den) (z : ℍ) : ℂ :=
  B.branchQ z ^ max B.a B.den * (lvlSixAnalyticJ z - lvlSixAnalyticJ (B.point k z))
theorem tendsto_widthOneFactorJ (hne : B.a ≠ B.den) (k : Fin B.den) :
    Tendsto (B.widthOneFactorJ k) atImInfty (𝓝 (B.factorModel k 0)) := by
  obtain ⟨A, hA, he⟩ := lvlSixRegularAnalyticJ_eventually_eq_one_add_sq
  obtain ⟨G, hG, hg⟩ := B.normalizedFactor_eventually hA he k
  have h := ((B.analyticAt_factorModel k).continuousAt.tendsto.comp B.branchQ_tendsto).add
    ((B.branchQ_tendsto.pow (B.den + 1)).mul (hG.continuousAt.tendsto.comp B.branchQ_tendsto))
  simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards [hg] with z hz
  simpa only [factorPole, widthOneFactorJ, branchQ, Function.comp_apply, hne, false_and, not_false_eq_true,
    ite_true, ite_false] using hz.symm
theorem tendsto_widthOneFactor_diff_div (k : Fin B.den) :
    Tendsto (fun z ↦ (B.widthOneFactorX k z - B.widthOneFactorJ k z) / cuspQ z)
      atImInfty (𝓝 0) := by
  have hD := tendsto_ordinaryX_sub_extendedJ.sub
    (tendsto_ordinaryX_sub_extendedJ.comp (B.tendsto_point k))
  simp only [sub_self] at hD
  have h := (B.branchQ_tendsto.pow (max B.a B.den - B.den)).mul hD
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards with z
  change B.branchQ z ^ (max B.a B.den - B.den) *
      ((lvlSixOrdinaryX z - lvlSixAnalyticJ z) -
        (lvlSixOrdinaryX (B.point k z) - lvlSixAnalyticJ (B.point k z))) = _
  apply (eq_div_iff (cuspQ_ne_zero z)).mpr
  rw [widthOneFactorX, widthOneFactorJ, ← B.branchQ_pow z]
  rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (le_max_right ..)]
  ring
theorem tendsto_widthOneFactorX (hne : B.a ≠ B.den) (k : Fin B.den) :
    Tendsto (B.widthOneFactorX k) atImInfty (𝓝 (B.factorModel k 0)) := by
  have h := (B.tendsto_widthOneFactorJ hne k).add
    (cuspQ_tendsto.mul (B.tendsto_widthOneFactor_diff_div k))
  simp only [zero_mul, add_zero] at h
  apply h.congr'
  filter_upwards with z
  rw [mul_div_cancel₀ _ (cuspQ_ne_zero z), add_sub_cancel]
theorem tendsto_ordinaryWidthOneBlock_sub_leading_div (hne : B.a ≠ B.den) :
    Tendsto (fun z : ℍ ↦
      (qParam 1 (z : ℂ) ^ max B.a B.den *
        (∏ k : Fin B.den, (lvlSixOrdinaryX z - lvlSixOrdinaryX (B.point k z))) -
        B.cuspLeading) / qParam 1 (z : ℂ)) atImInfty (𝓝 B.cuspLinear) := by
  have hdiff := tendsto_prod_diff_div Finset.univ
    (fun k _ ↦ B.tendsto_widthOneFactorX hne k) (fun k _ ↦ B.tendsto_widthOneFactorJ hne k)
    (fun k _ ↦ B.tendsto_widthOneFactor_diff_div k)
  have h := B.tendsto_normalizedProduct_sub_leading_div.add hdiff
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards with z
  have hpow : (∏ _ : Fin B.den, B.branchQ z ^ max B.a B.den) =
      cuspQ z ^ max B.a B.den := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm, pow_mul,
      B.branchQ_pow]
  change (cuspQ z ^ B.poleOrder * B.reducedProduct z - B.cuspLeading) / cuspQ z +
    ((∏ k : Fin B.den, B.widthOneFactorX k z) - ∏ k : Fin B.den, B.widthOneFactorJ k z) / cuspQ z = _
  simp only [reducedProduct, poleOrder, hne, false_and, not_false_eq_true, ite_true, ite_false,
    widthOneFactorX, widthOneFactorJ, Finset.prod_mul_distrib, hpow, cuspQ]
  ring
end LvlSixDetCuspBlock
end NewmanParity
end P66

section P67
open Filter Function.Periodic Topology UpperHalfPlane
open scoped BigOperators
namespace NewmanParity
theorem finite_unitBlock {n : ℕ} (hn : 0 < n) : Finite (LvlSixUnitCuspBlock n) := by
  let := finite_lvlSixDetCuspBlock hn
  infer_instance
noncomputable def blockFintype {n : ℕ} (hn : 0 < n) :
    Fintype (LvlSixUnitCuspBlock n) :=
  letI := finite_unitBlock hn
  Fintype.ofFinite _
noncomputable def phaseFintype {n : ℕ} (B : LvlSixUnitCuspBlock n) :
    Fintype (LvlSixUnitBlockPhase B) := Fintype.ofFinite _
instance {n : ℕ} (B : LvlSixUnitCuspBlock n) : Finite (LvlSixUnitBlockPhase B) := inferInstance
noncomputable def blockPole {n : ℕ} (B : LvlSixUnitCuspBlock n) : ℕ :=
  if B.val.i = 0 then max B.val.a B.val.den else Nat.card (LvlSixUnitBlockPhase B)
noncomputable def blockLeading {n : ℕ} (B : LvlSixUnitCuspBlock n) : ℂ :=
  if B.val.i = 0 then B.val.cuspLeading else 1
theorem blockLeading_ne_zero {n : ℕ} (B : LvlSixUnitCuspBlock n) :
    blockLeading B ≠ 0 := by
  unfold blockLeading
  split_ifs
  · exact B.val.cuspLeading_ne_zero
  · exact one_ne_zero
noncomputable def blockLinearRatio {n : ℕ} (B : LvlSixUnitCuspBlock n) : ℂ :=
  if B.val.i = 0 then
    if B.val.a + 1 = B.val.den ∨ B.val.den + 1 = B.val.a then -1 else 0
  else (Nat.card (LvlSixUnitBlockPhase B) : ℂ) * (1 / 2 - lvlSixOrdinaryCuspConstant B.val.i)
noncomputable def lvlSixUnitPoleOrder {n : ℕ} (hn : 0 < n) : ℕ :=
  letI := blockFintype hn
  ∑ B : LvlSixUnitCuspBlock n, blockPole B
noncomputable def lvlSixUnitLeading {n : ℕ} (hn : 0 < n) : ℂ :=
  letI := blockFintype hn
  ∏ B : LvlSixUnitCuspBlock n, blockLeading B
theorem lvlSixUnitLeading_ne_zero {n : ℕ} (hn : 0 < n) : lvlSixUnitLeading hn ≠ 0 := by
  unfold lvlSixUnitLeading
  exact Finset.prod_ne_zero_iff.mpr fun B _ ↦ blockLeading_ne_zero B
noncomputable def lvlSixUnitInfinityLinear {n : ℕ} (hn : 0 < n) : ℂ :=
  letI := blockFintype hn
  ∑ B : LvlSixUnitCuspBlock n, blockLinearRatio B
noncomputable def rawBlock {n : ℕ} (B : LvlSixUnitCuspBlock n) (z : ℍ) : ℂ :=
  letI := phaseFintype B
  ∏ k : LvlSixUnitBlockPhase B, (lvlSixOrdinaryX z -
    lvlSixOrdinaryX (lvlSixOrdinaryCuspChart B.val.i (B.val.point k.val z)))
theorem lvlSixUnitDeterminantProduct_eq_blocks {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (z : ℍ) :
    lvlSixUnitDeterminantProduct hn z =
      letI := blockFintype hn
      ∏ B : LvlSixUnitCuspBlock n, rawBlock B z := by
  let := blockFintype hn
  let (B : LvlSixUnitCuspBlock n) := phaseFintype B
  let := finite_lvlSixUnitDeterminantCoset hn
  let : Fintype (LvlSixUnitDeterminantCoset n) := Fintype.ofFinite _
  let f (Q : Σ B : LvlSixUnitCuspBlock n, LvlSixUnitBlockPhase B) :=
    lvlSixOrdinaryX z -
      lvlSixOrdinaryX (lvlSixOrdinaryCuspChart Q.1.val.i (Q.1.val.point Q.2.val z))
  change (∏ C : LvlSixUnitDeterminantCoset n, lvlSixUnitDeterminantFactor hn C z) = _
  calc
    _ = ∏ Q, f Q := (Fintype.prod_equiv (lvlSixUnitCuspBlockEquiv hn h6) f
      (lvlSixUnitDeterminantFactor hn · z) fun ⟨B,k⟩ ↦
        congrArg (lvlSixOrdinaryX z - ·)
          (lvlSixUnitDeterminantValue_eq_cuspBlock hn h6 B k z).symm).symm
    _ = _ := by rw [Fintype.prod_sigma] <;> rfl
theorem block_a_ne_den {n : ℕ} (h6 : 6 ∣ n) (B : LvlSixUnitCuspBlock n)
    (hi : B.val.i = 0) : B.val.a ≠ B.val.den := by
  have hw : lvlSixCuspWidth B.val.i = 1 := by rw [hi]; rfl
  have hd : B.val.den = B.val.d := by simp [LvlSixDetCuspBlock.den, hw]
  intro he
  have had : B.val.a = B.val.d := he.trans hd
  have hp : 2 ∣ B.val.a * B.val.a := by
    rw [congrArg (B.val.a * ·) had, B.val.det_eq]
    exact (show 2 ∣ 6 by decide).trans h6
  have ha : 2 ∣ B.val.a := (Nat.prime_two.dvd_mul.mp hp).elim id id
  have hg : 2 ∣ Nat.gcd (Nat.gcd B.val.a B.val.d) 6 :=
    Nat.dvd_gcd (Nat.dvd_gcd ha (had ▸ ha)) (by decide)
  have hh : 2 ∣ 1 := (hg.trans B.property).trans (by simp [hw])
  exact (by decide : ¬ (2 ∣ 1)) hh
noncomputable def widthOnePhaseEquiv {n : ℕ} (B : LvlSixUnitCuspBlock n)
    (hi : B.val.i = 0) : LvlSixUnitBlockPhase B ≃ Fin B.val.den :=
  { toFun := Subtype.val
    invFun := fun k ↦ ⟨k, by simp [hi, lvlSixCuspWidth]⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
theorem rawBlock_widthOne {n : ℕ} (B : LvlSixUnitCuspBlock n)
    (hi : B.val.i = 0) (z : ℍ) :
    rawBlock B z = ∏ k : Fin B.val.den, (lvlSixOrdinaryX z - lvlSixOrdinaryX (B.val.point k z)) := by
  let := phaseFintype B
  unfold rawBlock
  exact Fintype.prod_equiv (widthOnePhaseEquiv B hi) _ _ fun k ↦ by
    change lvlSixOrdinaryX z -
      lvlSixOrdinaryX (lvlSixOrdinaryCuspChart B.val.i (B.val.point k.val z)) =
      lvlSixOrdinaryX z - lvlSixOrdinaryX (B.val.point k.val z)
    have he : lvlSixOrdinaryCuspChart B.val.i = id := by rw [hi]; rfl
    rw [he]
    rfl
theorem block_linearRatio_widthOne {n : ℕ} (B : LvlSixUnitCuspBlock n)
    (hi : B.val.i = 0) (hne : B.val.a ≠ B.val.den) :
    B.val.cuspLinear / blockLeading B = blockLinearRatio B := by
  rw [blockLeading, if_pos hi, blockLinearRatio, if_pos hi]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have he : B.val.den + 1 ≠ B.val.a := by omega
    simp only [LvlSixDetCuspBlock.cuspLeading, LvlSixDetCuspBlock.cuspLinear,
      hlt, he, ite_true, ite_false, or_false, div_one]
  · have he : B.val.a + 1 ≠ B.val.den := by omega
    simp only [LvlSixDetCuspBlock.cuspLeading, LvlSixDetCuspBlock.cuspLinear,
      not_lt_of_ge hgt.le, hgt, he, ite_true, ite_false, false_or, div_neg, div_one]
    split_ifs <;> simp
theorem finiteFactor_jet {n : ℕ} (B : LvlSixUnitCuspBlock n)
    (hi : B.val.i ≠ 0) (k : LvlSixUnitBlockPhase B) :
    CuspJet (fun z ↦ cuspQ z * (lvlSixOrdinaryX z -
      lvlSixOrdinaryX (lvlSixOrdinaryCuspChart B.val.i (B.val.point k.val z))))
      1 (1 / 2 - lvlSixOrdinaryCuspConstant B.val.i) := by
  have hh := tendsto_lvlSixOrdinaryX_sub_pole.sub
    ((tendsto_lvlSixOrdinaryCuspChart B.val.i hi).comp (B.val.tendsto_point k.val))
  apply hh.congr'
  filter_upwards with z
  change (lvlSixOrdinaryX z - (cuspQ z)⁻¹) - _ = _
  simp only [Function.comp_apply]
  field_simp [cuspQ_ne_zero z]
  ring
theorem block_jet {n : ℕ} (h6 : 6 ∣ n) (B : LvlSixUnitCuspBlock n) :
    CuspJet (fun z ↦ cuspQ z ^ blockPole B * rawBlock B z / blockLeading B) 1
      (blockLinearRatio B) := by
  by_cases hi : B.val.i = 0
  · have hne := block_a_ne_den h6 B hi
    rw [← block_linearRatio_widthOne B hi hne]
    have hh := (B.val.tendsto_ordinaryWidthOneBlock_sub_leading_div hne).div_const (blockLeading B)
    apply hh.congr'
    filter_upwards with z
    rw [rawBlock_widthOne B hi z]
    have hL : B.val.cuspLeading = blockLeading B := (if_pos hi).symm
    rw [← hL, blockPole, if_pos hi]
    dsimp only [cuspQ]
    field_simp [B.val.cuspLeading_ne_zero, qParam_ne_zero _]
  · let := phaseFintype B
    rw [blockLinearRatio, if_neg hi]
    rw [Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    apply (CuspJet.prod_of_leading_one Finset.univ _ _ fun k _ ↦ finiteFactor_jet B hi k).congr
    intro z
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    simp only [blockPole, blockLeading, hi, ite_false, div_one, Nat.card_eq_fintype_card, rawBlock]
theorem tendsto_lvlSixUnitProduct_normalized_sub_one_div {n : ℕ}
    (hn : 0 < n) (h6 : 6 ∣ n) :
    Tendsto (fun z : ℍ ↦ (qParam 1 (z : ℂ) ^ lvlSixUnitPoleOrder hn *
      lvlSixUnitDeterminantProduct hn z / lvlSixUnitLeading hn - 1) / qParam 1 (z : ℂ))
      atImInfty (𝓝 (lvlSixUnitInfinityLinear hn)) := by
  let := blockFintype hn
  change CuspJet _ 1 _
  apply (CuspJet.prod_of_leading_one Finset.univ _ _ fun B _ ↦ block_jet h6 B).congr
  intro z
  rw [lvlSixUnitDeterminantProduct_eq_blocks hn h6 z]
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, lvlSixUnitLeading,
    lvlSixUnitPoleOrder, ← Finset.prod_pow_eq_pow_sum, cuspQ]
theorem tendsto_lvlSixUnitProduct_normalized {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    Tendsto (fun z : ℍ ↦ qParam 1 (z : ℂ) ^ lvlSixUnitPoleOrder hn *
      lvlSixUnitDeterminantProduct hn z) atImInfty (𝓝 (lvlSixUnitLeading hn)) := by
  have hj : CuspJet (fun z : ℍ ↦ cuspQ z ^ lvlSixUnitPoleOrder hn *
      lvlSixUnitDeterminantProduct hn z / lvlSixUnitLeading hn) 1 (lvlSixUnitInfinityLinear hn) :=
    tendsto_lvlSixUnitProduct_normalized_sub_one_div hn h6
  simpa only [cuspQ, one_mul, div_mul_cancel₀ _ (lvlSixUnitLeading_ne_zero hn)] using
    (hj.tendsto.mul_const (lvlSixUnitLeading hn))
end NewmanParity
end P67

section P68
open scoped BigOperators
namespace NewmanParity
def blockPairsEquiv {n : ℕ} (hn : 0 < n) : LvlSixUnitCuspBlock n ≃
    (Σ i : Fin 4, lvlSixUnitBlockPairs n (lvlSixCuspWidth i)) where
  toFun B := ⟨B.val.i, ⟨(B.val.a, B.val.d), (block_mem hn).mpr
    ⟨B.val.det_eq, B.val.width_dvd_a, B.property⟩⟩⟩
  invFun := fun ⟨i, ad⟩ ↦ by
    have hdet := ((block_mem hn).mp ad.property).1
    have hwidth := ((block_mem hn).mp ad.property).2.1
    have hcop := ((block_mem hn).mp ad.property).2.2
    have ha : 0 < ad.val.1 := Nat.pos_of_ne_zero fun h ↦ hn.ne' (by simpa [h] using hdet.symm)
    have hd : 0 < ad.val.2 := Nat.pos_of_ne_zero fun h ↦ hn.ne' (by simpa [h] using hdet.symm)
    exact ⟨⟨i, ad.val.1, ad.val.2, ha, hd, hdet, hwidth⟩, hcop⟩
  left_inv B := Subtype.ext (LvlSixDetCuspBlock.ext rfl rfl rfl)
  right_inv := fun ⟨_, _⟩ ↦ rfl
theorem card_blockPhase {n : ℕ} (B : LvlSixUnitCuspBlock n) :
    Nat.card (LvlSixUnitBlockPhase B) = Nat.totient (lvlSixCuspWidth B.val.i) * B.val.d := by
  let w := lvlSixCuspWidth B.val.i
  let e : Fin B.val.den ≃ Fin (w * B.val.d) := finCongr (Nat.mul_comm _ _)
  let E : LvlSixUnitBlockPhase B ≃ UnitPhase w B.val.d := e.subtypeEquiv (fun _ ↦ Iff.rfl)
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, card_unitPhase]
theorem finiteBlock_sum {n : ℕ} (i : Fin 4) (c : ℂ) :
    ∑ ad : lvlSixUnitBlockPairs n (lvlSixCuspWidth i),
      (Nat.totient (lvlSixCuspWidth i) * ad.val.2) • c =
    lvlSixUnitPhaseCount n (lvlSixCuspWidth i) • c := by
  classical
  rw [Finset.sum_coe_sort _ (fun ad : ℕ × ℕ ↦ (_ * ad.2) • c)]
  simp only [lvlSixUnitPhaseCount, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
theorem adjacent_sum (n : ℕ) :
    ∑ ad : lvlSixUnitBlockPairs n 1,
      (if ad.val.1 + 1 = ad.val.2 ∨ ad.val.2 + 1 = ad.val.1 then (-1 : ℂ) else 0) =
    -(lvlSixUnitAdjacentCount n : ℂ) := by
  classical
  rw [Finset.sum_coe_sort _ (fun ad : ℕ × ℕ ↦
    if ad.1 + 1 = ad.2 ∨ ad.2 + 1 = ad.1 then (-1 : ℂ) else 0), ← Finset.sum_filter]
  simp [lvlSixUnitAdjacentCount]
theorem lvlSixUnitInfinityLinear_eq_counts {n : ℕ} (hn : 0 < n) :
    lvlSixUnitInfinityLinear hn = -(lvlSixUnitAdjacentCount n : ℂ) +
      3 * lvlSixUnitPhaseCount n 2 + 4 * lvlSixUnitPhaseCount n 3 -
      5 * lvlSixUnitPhaseCount n 6 := by
  classical
  let := blockFintype hn
  let g (y : Σ i : Fin 4, lvlSixUnitBlockPairs n (lvlSixCuspWidth i)) : ℂ :=
    if y.1 = 0 then
      if y.2.val.1 + 1 = y.2.val.2 ∨ y.2.val.2 + 1 = y.2.val.1 then -1 else 0
    else (Nat.totient (lvlSixCuspWidth y.1) * y.2.val.2) •
      (1 / 2 - lvlSixOrdinaryCuspConstant y.1)
  change (∑ B, blockLinearRatio B) = _
  rw [Fintype.sum_equiv (blockPairsEquiv hn) _ g (fun B ↦ by
    change blockLinearRatio B = g ⟨B.val.i, _⟩
    unfold blockLinearRatio g
    by_cases hi : B.val.i = 0
    · rw [if_pos hi, if_pos hi]
      simp [LvlSixDetCuspBlock.den, hi, lvlSixCuspWidth]
    · rw [if_neg hi, if_neg hi, card_blockPhase, nsmul_eq_mul])]
  rw [Fintype.sum_sigma]
  change (∑ i : Fin 4, ∑ ad : lvlSixUnitBlockPairs n (lvlSixCuspWidth i),
    g ⟨i, ad⟩) = _
  calc
    _ = ∑ i : Fin 4,
      if i = 0 then -(lvlSixUnitAdjacentCount n : ℂ) else
        lvlSixUnitPhaseCount n (lvlSixCuspWidth i) • (1 / 2 - lvlSixOrdinaryCuspConstant i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = 0
      · subst i
        simp only [g, ite_true]
        exact (Fintype.sum_congr _ _ fun ad ↦ by split_ifs <;> rfl).trans (adjacent_sum n)
      · simp only [g, hi, ite_false]
        exact finiteBlock_sum i _
    _ = _ := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one]
      norm_num [show lvlSixCuspWidth (0 : Fin 4) = 1 from rfl, show lvlSixCuspWidth (1 : Fin 4) = 6 from rfl, show lvlSixCuspWidth (2 : Fin 4) = 2 from rfl, show lvlSixCuspWidth (3 : Fin 4) = 3 from rfl, show lvlSixOrdinaryCuspConstant (0 : Fin 4) = (0 : ℂ) from rfl, show lvlSixOrdinaryCuspConstant (1 : Fin 4) = (11/2 : ℂ) from rfl, show lvlSixOrdinaryCuspConstant (2 : Fin 4) = (-5/2 : ℂ) from rfl, show lvlSixOrdinaryCuspConstant (3 : Fin 4) = (-7/2 : ℂ) from rfl, nsmul_eq_mul, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide, show (2 : Fin 3).succ = (3 : Fin 4) by decide, show lvlSixCuspWidth (Fin.succ 2) = 3 from rfl, show lvlSixOrdinaryCuspConstant (Fin.succ 2) = (-7/2 : ℂ) from rfl]
      ring
theorem widthOne_sum_swap {n : ℕ} (hn : 0 < n) :
    ∑ ad ∈ lvlSixUnitBlockPairs n 1, ad.1 = ∑ ad ∈ lvlSixUnitBlockPairs n 1, ad.2 := by
  classical
  have hs (ad : ℕ × ℕ) (h : ad ∈ lvlSixUnitBlockPairs n 1) :
      ad.swap ∈ lvlSixUnitBlockPairs n 1 := by
    obtain ⟨a,d⟩ := ad
    obtain ⟨he, _, hc⟩ := (block_mem hn).mp h
    exact (block_mem hn).mpr ⟨(mul_comm d a).trans he, one_dvd _, by
      simpa only [Nat.gcd_comm d a] using hc⟩
  apply Finset.sum_bij (fun ad _ ↦ ad.swap)
  · exact hs
  · intro ad _ bd _ h
    exact Prod.swap_injective h
  · intro ad had
    exact ⟨ad.swap, hs ad had, Prod.swap_swap ad⟩
  · intro ad _
    rfl
theorem blockSum_min_eq_pairs {n : ℕ} (hn : 0 < n) :
    letI := blockFintype hn
    (∑ B : LvlSixUnitCuspBlock n, if B.val.i = 0 then min B.val.a B.val.den else 0) =
      ∑ ad ∈ lvlSixUnitBlockPairs n 1, min ad.1 ad.2 := by
  classical
  let := blockFintype hn
  let f (p : Σ i : Fin 4, lvlSixUnitBlockPairs n (lvlSixCuspWidth i)) : ℕ :=
    if p.1 = 0 then min p.2.val.1 p.2.val.2 else 0
  rw [Fintype.sum_equiv (blockPairsEquiv hn) _ f (fun B ↦ by
    change (if B.val.i = 0 then min B.val.a B.val.den else 0) = f ⟨B.val.i, _⟩
    unfold f
    by_cases hi : B.val.i = 0 <;> simp [hi, LvlSixDetCuspBlock.den, lvlSixCuspWidth])]
  rw [Fintype.sum_sigma]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one]
  norm_num [f]
  exact Finset.sum_coe_sort _ (fun ad : ℕ × ℕ ↦ min ad.1 ad.2)
theorem lvlSixUnitPoleOrder_add_blockMin {n : ℕ} (hn : 0 < n) :
    lvlSixUnitPoleOrder hn + (∑ ad ∈ lvlSixUnitBlockPairs n 1, min ad.1 ad.2) =
      2 * lvlSixUnitPhaseCount n 1 + lvlSixUnitPhaseCount n 2 +
        lvlSixUnitPhaseCount n 3 + lvlSixUnitPhaseCount n 6 := by
  classical
  let := blockFintype hn
  let f (p : Σ i : Fin 4, lvlSixUnitBlockPairs n (lvlSixCuspWidth i)) : ℕ :=
    if p.1 = 0 then p.2.val.1 + p.2.val.2 else Nat.totient (lvlSixCuspWidth p.1) * p.2.val.2
  rw [← blockSum_min_eq_pairs hn, lvlSixUnitPoleOrder, ← Finset.sum_add_distrib]
  rw [Fintype.sum_equiv (blockPairsEquiv hn) _ f (fun B ↦ by
    change blockPole B + (if B.val.i = 0 then min B.val.a B.val.den else 0) = f ⟨B.val.i, _⟩
    unfold blockPole f
    by_cases hi : B.val.i = 0
    · simp only [if_pos hi, max_add_min]
      simp [LvlSixDetCuspBlock.den, hi, lvlSixCuspWidth]
    · simp only [if_neg hi, add_zero, card_blockPhase])]
  rw [Fintype.sum_sigma]
  have hw (i : Fin 4) (hi : i ≠ 0) :
      (∑ ad : lvlSixUnitBlockPairs n (lvlSixCuspWidth i), f ⟨i,ad⟩) =
        lvlSixUnitPhaseCount n (lvlSixCuspWidth i) := by
    simp only [f, hi, ite_false, Finset.sum_coe_sort, ← Finset.mul_sum, lvlSixUnitPhaseCount]
  have h₀ : (∑ ad : lvlSixUnitBlockPairs n (lvlSixCuspWidth 0), f ⟨0,ad⟩) =
      2 * lvlSixUnitPhaseCount n 1 := by
    simp only [f, ite_true]
    rw [Finset.sum_coe_sort _ (fun ad : ℕ × ℕ ↦ ad.1 + ad.2), Finset.sum_add_distrib,
      show lvlSixCuspWidth 0 = 1 by decide, widthOne_sum_swap hn, lvlSixUnitPhaseCount]
    simp [two_mul]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one]
  rw [h₀, hw _ (by decide), hw _ (by decide), hw _ (by decide)]
  change 2 * lvlSixUnitPhaseCount n 1 + (lvlSixUnitPhaseCount n 6 +
    (lvlSixUnitPhaseCount n 2 + (lvlSixUnitPhaseCount n 3 + 0))) = _
  omega
end NewmanParity
end P68

section P69
open Matrix ModularGroup UpperHalfPlane
open scoped MatrixGroups BigOperators
namespace NewmanParity
theorem lvlSixOrdinaryX_sub_cuspConstant_ne_zero (i : Fin 4) (hi : i ≠ 0) (z : ℍ) :
    lvlSixOrdinaryX z - lvlSixOrdinaryCuspConstant i ≠ 0 := by
  have h₀ := lvlSixOrdinaryEta_ne_zero z
  have h₁ := sub_ne_zero.mpr (lvlSixOrdinaryEta_ne_one z)
  have h₉ : lvlSixOrdinaryEta z - 9 ≠ 0 := by
    intro hz
    apply ordinaryEtaTwo_ne_zero z
    rw [ordinaryEtaTwo_eq_ratio, hz, zero_div]
  fin_cases i
  · exact (hi rfl).elim
  · convert h₉ using 1
    norm_num [lvlSixOrdinaryX, lvlSixOrdinaryCuspConstant]
    ring
  · convert h₁ using 1
    norm_num [lvlSixOrdinaryX, lvlSixOrdinaryCuspConstant]
    ring
  · convert h₀ using 1
    norm_num [lvlSixOrdinaryX, lvlSixOrdinaryCuspConstant]
theorem lvlSixOrdinaryX_ordinaryCuspChart_eq (i : Fin 4) (hi : i ≠ 0) (z : ℍ) :
    lvlSixOrdinaryX (lvlSixOrdinaryCuspChart i z) =
      lvlSixOrdinaryCuspConstant i + lvlSixOrdinaryCuspSlope i /
        (lvlSixOrdinaryX z - lvlSixOrdinaryCuspConstant i) := by
  have h := lvlSixOrdinaryX_sub_cuspConstant_ne_zero i hi z
  fin_cases i
  · exact (hi rfl).elim
  · change lvlSixOrdinaryEta (lvlSixFricke z) - 7 / 2 =
      11 / 2 + 72 / (lvlSixOrdinaryEta z - 7 / 2 - 11 / 2)
    rw [lvlSixOrdinaryEta_fricke]
    have h₉ : lvlSixOrdinaryEta z - 9 ≠ 0 := by
      convert h using 1
      change _ = lvlSixOrdinaryEta z - 7 / 2 - 11 / 2
      ring
    rw [show lvlSixOrdinaryEta z - 7 / 2 - 11 / 2 =
      lvlSixOrdinaryEta z - 9 by ring]
    field_simp [h₉]
    ring
  · change lvlSixOrdinaryEta (lvlSixAtkinLehnerTwo z) - 7 / 2 =
      -5 / 2 + (-8) / (lvlSixOrdinaryEta z - 7 / 2 - (-5 / 2))
    rw [lvlSixOrdinaryEta_atkinTwo, show lvlSixOrdinaryEta z - 7 / 2 - (-5 / 2) =
      lvlSixOrdinaryEta z - 1 by ring]
    field_simp [sub_ne_zero.mpr (lvlSixOrdinaryEta_ne_one z)]
    ring
  · change lvlSixOrdinaryEta (lvlSixAtkinLehnerThree z) - 7 / 2 =
      -7 / 2 + 9 / (lvlSixOrdinaryEta z - 7 / 2 - (-7 / 2))
    rw [lvlSixOrdinaryEta_atkinThree,
      show lvlSixOrdinaryEta z - 7 / 2 - (-7 / 2) = lvlSixOrdinaryEta z by ring]
    ring
theorem lvlSixOrdinaryX_gammaRight (g : CongruenceSubgroup.Gamma0 6) (z : ℍ) :
    lvlSixOrdinaryX (g.val • z) = lvlSixOrdinaryX z := by
  simp only [lvlSixOrdinaryX, lvlSixOrdinaryEta_smul _
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp g.property))]
theorem lvlSixUnitDeterminantValue_gammaRight {n : ℕ} (hn : 0 < n)
    (g : CongruenceSubgroup.Gamma0 6) (C : LvlSixUnitDeterminantCoset n) (z : ℍ) :
    lvlSixUnitDeterminantValue hn C (g.val • z) =
      lvlSixUnitDeterminantValue hn (lvlSixUnitDeterminantGammaRightEquiv g C) z := by
  obtain ⟨c, hc⟩ := C
  revert hc
  refine Quotient.inductionOn c (fun M hM ↦ ?_)
  change lvlSixOrdinaryX (M.realMatrix hn • (g.val • z)) =
    lvlSixOrdinaryX ((gammaRightMultiply g M).realMatrix hn • z)
  rw [gammaRightMultiply_realMatrix_smul]
theorem lvlSixUnitDeterminantProduct_gamma0 {n : ℕ} (hn : 0 < n)
    (g : CongruenceSubgroup.Gamma0 6) (z : ℍ) :
    lvlSixUnitDeterminantProduct hn (g.val • z) = lvlSixUnitDeterminantProduct hn z := by
  classical
  let := finite_lvlSixUnitDeterminantCoset hn
  let : Fintype (LvlSixUnitDeterminantCoset n) := Fintype.ofFinite _
  unfold lvlSixUnitDeterminantProduct
  change (∏ C : LvlSixUnitDeterminantCoset n, _) = ∏ C : LvlSixUnitDeterminantCoset n, _
  simp only [lvlSixUnitDeterminantFactor, lvlSixOrdinaryX_gammaRight,
    lvlSixUnitDeterminantValue_gammaRight]
  exact Fintype.prod_equiv (lvlSixUnitDeterminantGammaRightEquiv g) _ _ fun _ ↦ rfl
noncomputable def cuspMobius (i : Fin 4) (x : ℂ) : ℂ :=
  lvlSixOrdinaryCuspConstant i + lvlSixOrdinaryCuspSlope i /
    (x - lvlSixOrdinaryCuspConstant i)
def generatorChart (p : Bool) : Fin 4 := if p then 3 else 2
theorem generatorChart_apply (p : Bool) (z : ℍ) :
    lvlSixOrdinaryCuspChart (generatorChart p) z = lvlSixAtkinPerm p z := by
  cases p
  · exact (lvlSixAtkinPerm_false_apply z).symm
  · exact (lvlSixAtkinPerm_true_apply z).symm
theorem value_atkin {n : ℕ} (hn : 0 < n) (p : Bool)
    (C : LvlSixUnitDeterminantCoset n) (z : ℍ) :
    lvlSixUnitDeterminantValue hn C (lvlSixAtkinPerm p z) = cuspMobius (generatorChart p)
      (lvlSixUnitDeterminantValue hn (lvlSixUnitDeterminantAtkinEquiv p C) z) := by
  obtain ⟨c, hc⟩ := C
  revert hc
  refine Quotient.inductionOn c (fun M hM ↦ ?_)
  change lvlSixOrdinaryX (M.realMatrix hn • lvlSixAtkinPerm p z) = cuspMobius (generatorChart p)
    (lvlSixOrdinaryX ((M.atkinConj p).realMatrix hn • z))
  rw [atkinConj_act hn p M z, ← generatorChart_apply]
  apply lvlSixOrdinaryX_ordinaryCuspChart_eq
  cases p <;> decide
theorem exists_cuspMobius_equiv {n : ℕ} (hn : 0 < n) (i : Fin 4) (hi : i ≠ 0) :
    ∃ e : LvlSixUnitDeterminantCoset n ≃ LvlSixUnitDeterminantCoset n,
      ∀ C z, lvlSixUnitDeterminantValue hn C (lvlSixOrdinaryCuspChart i z) =
        cuspMobius i (lvlSixUnitDeterminantValue hn (e C) z) := by
  fin_cases i
  · exact (hi rfl).elim
  · let g : CongruenceSubgroup.Gamma0 6 := gammaSixOfDvd T (by simp)
    refine ⟨(lvlSixUnitDeterminantAtkinEquiv false).trans
      ((lvlSixUnitDeterminantAtkinEquiv true).trans (lvlSixUnitDeterminantGammaRightEquiv g)),
      fun C z ↦ ?_⟩
    change lvlSixUnitDeterminantValue hn C (lvlSixFricke z) = _
    have hg (w : ℍ) : lvlSixOrdinaryX (T • w) = lvlSixOrdinaryX w :=
      lvlSixOrdinaryX_gammaRight g w
    rw [lvlSixFricke_eq_atkinLehner_comp, ← lvlSixAtkinPerm_false_apply,
      ← lvlSixAtkinPerm_true_apply, value_atkin, value_atkin,
      show T • z = g.val • z from rfl, lvlSixUnitDeterminantValue_gammaRight]
    rw [Equiv.trans_apply, Equiv.trans_apply, lvlSixUnitDeterminantValue_out]
    set w := (Quotient.out (lvlSixUnitDeterminantGammaRightEquiv g
      (lvlSixUnitDeterminantAtkinEquiv true
        (lvlSixUnitDeterminantAtkinEquiv false C))).val).realMatrix hn • z
    have hf := lvlSixOrdinaryX_ordinaryCuspChart_eq 1 (by decide) w
    change lvlSixOrdinaryX (lvlSixFricke w) = cuspMobius 1 (lvlSixOrdinaryX w) at hf
    rw [lvlSixFricke_eq_atkinLehner_comp] at hf
    change lvlSixOrdinaryX (lvlSixOrdinaryCuspChart 2
      (lvlSixOrdinaryCuspChart 3 (T • w))) = _ at hf
    rw [lvlSixOrdinaryX_ordinaryCuspChart_eq 2 (by decide),
      lvlSixOrdinaryX_ordinaryCuspChart_eq 3 (by decide), hg] at hf
    exact hf
  · refine ⟨lvlSixUnitDeterminantAtkinEquiv false, fun C z ↦ ?_⟩
    exact congrArg (lvlSixUnitDeterminantValue hn C) (generatorChart_apply false z) |>.trans
      (value_atkin hn false C z)
  · refine ⟨lvlSixUnitDeterminantAtkinEquiv true, fun C z ↦ ?_⟩
    exact congrArg (lvlSixUnitDeterminantValue hn C) (generatorChart_apply true z) |>.trans
      (value_atkin hn true C z)
theorem lvlSixUnitDeterminantProduct_ordinaryCuspChart_eq {n : ℕ} (hn : 0 < n)
    (i : Fin 4) (hi : i ≠ 0) (z : ℍ) :
    letI := finite_lvlSixUnitDeterminantCoset hn
    letI : Fintype (LvlSixUnitDeterminantCoset n) := Fintype.ofFinite _
    lvlSixUnitDeterminantProduct hn (lvlSixOrdinaryCuspChart i z) =
      (-lvlSixOrdinaryCuspSlope i) ^ Nat.card (LvlSixUnitDeterminantCoset n) *
        lvlSixUnitDeterminantProduct hn z /
        ((lvlSixOrdinaryX z - lvlSixOrdinaryCuspConstant i) ^
          Nat.card (LvlSixUnitDeterminantCoset n) *
          ∏ C : LvlSixUnitDeterminantCoset n,
            (lvlSixUnitDeterminantValue hn C z - lvlSixOrdinaryCuspConstant i)) := by
  classical
  let := finite_lvlSixUnitDeterminantCoset hn
  let : Fintype (LvlSixUnitDeterminantCoset n) := Fintype.ofFinite _
  let S := LvlSixUnitDeterminantCoset n
  let c := lvlSixOrdinaryCuspConstant i
  let k := lvlSixOrdinaryCuspSlope i
  let x := lvlSixOrdinaryX z
  let y (C : S) := lvlSixUnitDeterminantValue hn C z
  obtain ⟨e, he⟩ := exists_cuspMobius_equiv hn i hi
  have hf (C : S) : lvlSixUnitDeterminantFactor hn C (lvlSixOrdinaryCuspChart i z) =
      ((-k) * (x - y (e C))) / ((x - c) * (y (e C) - c)) := by
    rw [lvlSixUnitDeterminantFactor, lvlSixOrdinaryX_ordinaryCuspChart_eq i hi, he]
    change (c + k / (x - c)) - (c + k / (y (e C) - c)) = _
    have hx : x - c ≠ 0 := lvlSixOrdinaryX_sub_cuspConstant_ne_zero i hi z
    have hy : y (e C) - c ≠ 0 := by
      dsimp only [y]
      rw [lvlSixUnitDeterminantValue_out]
      apply lvlSixOrdinaryX_sub_cuspConstant_ne_zero i hi
    field_simp [hx, hy]
    ring
  change (∏ C : S, _) = _
  simp only [hf]
  rw [Fintype.prod_equiv e _ (fun C ↦ (-k * (x - y C)) / ((x - c) * (y C - c)))
    (fun _ ↦ rfl), Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  rfl
end NewmanParity
end P69

section P70
open scoped BigOperators
namespace NewmanParity
def lvlSixDivisorSumAt (b m : ℕ) : ℤ :=
  if b ∣ m then (ArithmeticFunction.sigma 1 (m / b) : ℤ) else 0


theorem divisorSumAt_one (m : ℕ) : lvlSixDivisorSumAt 1 m = ((ArithmeticFunction.sigma 1) m : ℤ) := by
  simp [lvlSixDivisorSumAt]
theorem divisorSumAt_mul_cancel {c : ℕ} (hc : 0 < c) (b m : ℕ) :
    lvlSixDivisorSumAt (c * b) (c * m) = lvlSixDivisorSumAt b m := by
  simp only [lvlSixDivisorSumAt, Nat.mul_dvd_mul_iff_left hc, Nat.mul_div_mul_left _ _ hc]
theorem divisorSumAt_comp {b m : ℕ} (hb : b ∣ m) (a : ℕ) :
    lvlSixDivisorSumAt a (m / b) = lvlSixDivisorSumAt (b * a) m := by
  simp only [lvlSixDivisorSumAt, Nat.dvd_div_iff_mul_dvd hb, Nat.div_div_eq_div_mul]
def scaleFactorPair {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (ℕ × ℕ) ↪ (ℕ × ℕ) where
  toFun x := (u * x.1, v * x.2)
  inj' := by
    intro x y h
    exact Prod.ext ((Nat.mul_right_inj hu).mp (congrArg Prod.fst h))
      ((Nat.mul_right_inj hv).mp (congrArg Prod.snd h))
theorem map_scaleFactorPair {n u v : ℕ} (hn : n ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u * v ∣ n) :
    (n / (u * v)).divisorsAntidiagonal.map (scaleFactorPair hu hv) =
      n.divisorsAntidiagonal.filter (fun x ↦ u ∣ x.1 ∧ v ∣ x.2) := by
  have huv := mul_ne_zero hu hv
  have hn' : n / (u * v) ≠ 0 := by
    intro hz
    apply hn
    rw [← Nat.div_mul_cancel h, hz, zero_mul]
  ext x
  constructor
  · intro hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_map.mp hx
    have hab' := (Nat.mem_divisorsAntidiagonal.mp hab).1
    change a * b = n / (u * v) at hab'
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hn⟩,
      dvd_mul_right u a, dvd_mul_right v b⟩
    change (u * a) * (v * b) = n
    rw [show (u * a) * (v * b) = (a * b) * (u * v) by ring, hab', Nat.div_mul_cancel h]
  · intro hx
    obtain ⟨hx, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_map.mpr ⟨(a, b), Nat.mem_divisorsAntidiagonal.mpr ⟨?_, hn'⟩,
      Prod.ext ha.symm hb.symm⟩
    change a * b = n / (u * v)
    apply (Nat.mul_left_inj huv).mp
    rw [Nat.div_mul_cancel h, show a * b * (u * v) = (u * a) * (v * b) by ring,
      ← ha, ← hb, (Nat.mem_divisorsAntidiagonal.mp hx).1]
theorem sum_antidiagonal_snd (n : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal, (x.2 : ℤ) = ((ArithmeticFunction.sigma 1) n : ℤ) := by
  rw [Nat.sum_divisorsAntidiagonal' (fun _ b ↦ (b : ℤ)), ArithmeticFunction.sigma_one_apply]
  push_cast
  rfl
theorem sum_scaled_snd {n u v : ℕ} (hn : n ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    ∑ x ∈ n.divisorsAntidiagonal.filter (fun x ↦ u ∣ x.1 ∧ v ∣ x.2), (x.2 : ℤ) =
      (v : ℤ) * lvlSixDivisorSumAt (u * v) n := by
  by_cases h : u * v ∣ n
  · rw [← map_scaleFactorPair hn hu hv h, Finset.sum_map, lvlSixDivisorSumAt, if_pos h]
    change (∑ x ∈ (n / (u * v)).divisorsAntidiagonal, ((v * x.2 : ℕ) : ℤ)) = _
    simp only [Nat.cast_mul, ← Finset.mul_sum, sum_antidiagonal_snd]
  · rw [lvlSixDivisorSumAt, if_neg h, mul_zero]
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨hx, ha, hb⟩ := Finset.mem_filter.mp hx
    exact (h ((Nat.mem_divisorsAntidiagonal.mp hx).1 ▸ Nat.mul_dvd_mul ha hb)).elim
theorem sum_left_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0) :
    ∑ x ∈ n.divisorsAntidiagonal.filter (fun x ↦ p ∣ x.1), (x.2 : ℤ) = lvlSixDivisorSumAt p n := by
  simpa using sum_scaled_snd hn hp (one_ne_zero : (1 : ℕ) ≠ 0)
theorem sum_right_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p ≠ 0) :
    ∑ x ∈ n.divisorsAntidiagonal.filter (fun x ↦ p ∣ x.2), (x.2 : ℤ) = (p : ℤ) * lvlSixDivisorSumAt p n := by
  simpa using sum_scaled_snd hn (one_ne_zero : (1 : ℕ) ≠ 0) hp
theorem sigma_mul_prime {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    ((ArithmeticFunction.sigma 1) (p * m) : ℤ) = ((p : ℤ) + 1) * ((ArithmeticFunction.sigma 1) m : ℤ) - (p : ℤ) * lvlSixDivisorSumAt p m := by
  have hn := mul_ne_zero hp.ne_zero hm
  have hsum : ((ArithmeticFunction.sigma 1) (p * m) : ℤ) + (p : ℤ) * lvlSixDivisorSumAt (p * p) (p * m) =
      lvlSixDivisorSumAt p (p * m) + (p : ℤ) * lvlSixDivisorSumAt p (p * m) := calc
    _ = (∑ x ∈ (p * m).divisorsAntidiagonal, (x.2 : ℤ)) +
        ∑ x ∈ (p * m).divisorsAntidiagonal.filter (fun x ↦ p ∣ x.1 ∧ p ∣ x.2), (x.2 : ℤ) := by
          rw [sum_antidiagonal_snd, sum_scaled_snd hn hp.ne_zero hp.ne_zero]
    _ = (∑ x ∈ (p * m).divisorsAntidiagonal.filter (fun x ↦ p ∣ x.1), (x.2 : ℤ)) +
        ∑ x ∈ (p * m).divisorsAntidiagonal.filter (fun x ↦ p ∣ x.2), (x.2 : ℤ) := by
          simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x hx
          have h : p ∣ x.1 ∨ p ∣ x.2 := hp.dvd_mul.mp
            ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm ▸ dvd_mul_right p m)
          rcases h with h | h
          · by_cases hh : p ∣ x.2 <;> simp [h, hh]
          · by_cases hh : p ∣ x.1 <;> simp [h, hh]
    _ = _ := by rw [sum_left_dvd hn hp.ne_zero, sum_right_dvd hn hp.ne_zero]
  have hs : lvlSixDivisorSumAt p (p * m) = ((ArithmeticFunction.sigma 1) m : ℤ) := by
    simpa only [Nat.mul_one, divisorSumAt_one] using divisorSumAt_mul_cancel hp.pos 1 m
  rw [divisorSumAt_mul_cancel hp.pos, hs] at hsum
  linear_combination hsum
theorem divisorSumAt_mul_prime {b p m : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hc : b.Coprime p) : lvlSixDivisorSumAt b (p * m) = ((p : ℤ) + 1) * lvlSixDivisorSumAt b m - (p : ℤ) * lvlSixDivisorSumAt (b * p) m := by
  have hd : b ∣ p * m ↔ b ∣ m := ⟨hc.dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h _⟩
  by_cases hb : b ∣ m
  · have hmb : m / b ≠ 0 := by
      intro h
      exact hm (by rw [← Nat.div_mul_cancel hb, h, zero_mul])
    have hs := sigma_mul_prime hp hmb
    rw [divisorSumAt_comp hb] at hs
    have hh : lvlSixDivisorSumAt b (p * m) = ((ArithmeticFunction.sigma 1) (p * (m / b)) : ℤ) := by
      simp only [lvlSixDivisorSumAt, hd, if_pos hb, Nat.mul_div_assoc p hb]
    rw [hh, show lvlSixDivisorSumAt b m = ((ArithmeticFunction.sigma 1) (m / b) : ℤ) by simp only [lvlSixDivisorSumAt, if_pos hb]]
    exact hs
  · have hbp : ¬ b * p ∣ m := fun h ↦ hb ((dvd_mul_right b p).trans h)
    simp [lvlSixDivisorSumAt, hd, hb, hbp]
abbrev commonPrime (p : ℕ) (x : ℕ × ℕ) : Prop := p ∣ x.1 ∧ p ∣ x.2
abbrev divisorPhase (w : ℕ) (x : ℕ × ℕ) : Prop :=
  (commonPrime 2 x → 2 ∣ w) ∧ (commonPrime 3 x → 3 ∣ w)
theorem commonPrime_six (x : ℕ × ℕ) :
    commonPrime 6 x ↔ commonPrime 2 x ∧ commonPrime 3 x := by
  constructor
  · intro h
    refine ⟨⟨(by decide : 2 ∣ 6).trans h.1, (by decide : 2 ∣ 6).trans h.2⟩,
      ⟨(by decide : 3 ∣ 6).trans h.1, (by decide : 3 ∣ 6).trans h.2⟩⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨(by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h₁ h₃,
      (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h₂ h₄⟩
theorem gcd_dvd_iff_divisorPhase (w : ℕ) (x : ℕ × ℕ) :
    Nat.gcd (Nat.gcd x.1 x.2) 6 ∣ w ↔ divisorPhase w x := by
  let g := Nat.gcd (Nat.gcd x.1 x.2) 6
  have hg : g ∣ 6 := Nat.gcd_dvd_right _ _
  have h₂ : 2 ∣ g ↔ commonPrime 2 x := by simp [g, Nat.dvd_gcd_iff]
  have h₃ : 3 ∣ g ↔ commonPrime 3 x := by simp [g, Nat.dvd_gcd_iff]
  change g ∣ w ↔ (commonPrime 2 x → 2 ∣ w) ∧ (commonPrime 3 x → 3 ∣ w)
  rw [← h₂, ← h₃]
  constructor
  · exact fun h ↦ ⟨fun h₂ ↦ h₂.trans h, fun h₃ ↦ h₃.trans h⟩
  · clear h₂ h₃
    rintro ⟨hd₂, hd₃⟩
    have hg' : g ≤ 6 := Nat.le_of_dvd (by decide) hg
    interval_cases g <;> norm_num at *
    · exact hd₂
    · exact hd₃
    · exact (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd hd₂ hd₃
theorem divisorPhase_scale (w : ℕ) (x : ℕ × ℕ) :
    divisorPhase w (w * x.1, x.2) ↔ divisorPhase w x := by
  simp only [divisorPhase, commonPrime, Nat.Prime.dvd_mul (by decide : Nat.Prime 2),
    Nat.Prime.dvd_mul (by decide : Nat.Prime 3)]
  by_cases h₂ : 2 ∣ w <;> by_cases h₃ : 3 ∣ w <;> simp [h₂, h₃]
theorem mem_blockPairs {n w : ℕ} (hn : n ≠ 0) (x : ℕ × ℕ) :
    x ∈ lvlSixUnitBlockPairs n w ↔
      x ∈ n.divisorsAntidiagonal.filter (fun x ↦ w ∣ x.1 ∧ divisorPhase w x) := by
  rw [lvlSixUnitBlockPairs, Finset.mem_filter, Finset.mem_filter, Nat.mem_divisorsAntidiagonal,
    gcd_dvd_iff_divisorPhase]
  constructor
  · exact fun h ↦ ⟨⟨h.2.1, hn⟩, h.2.2⟩
  · intro h
    have hx₁ : x.1 ∣ n := ⟨x.2, h.1.1.symm⟩
    have hx₂ : x.2 ∣ n := ⟨x.1, h.1.1.symm.trans (Nat.mul_comm _ _)⟩
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩, h.1.1, h.2⟩
    · exact Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hx₁)
    · exact Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hx₂)
theorem blockPairs_map {n w : ℕ} (hn : n ≠ 0) (hw : w ≠ 0) (h : w ∣ n) :
    lvlSixUnitBlockPairs n w =
      ((n / w).divisorsAntidiagonal.filter (divisorPhase w)).map
        (scaleFactorPair hw (one_ne_zero : (1 : ℕ) ≠ 0)) := by
  ext x
  rw [mem_blockPairs hn]
  have he := map_scaleFactorPair hn hw (one_ne_zero : (1 : ℕ) ≠ 0)
    (show w * 1 ∣ n by simpa using h)
  simp only [Nat.mul_one, one_dvd, and_true] at he
  have he' : ∀ y : ℕ × ℕ,
      divisorPhase w (scaleFactorPair hw (one_ne_zero : (1 : ℕ) ≠ 0) y) ↔ divisorPhase w y := by
    intro y
    simpa only [scaleFactorPair, Function.Embedding.coeFn_mk, one_mul] using divisorPhase_scale w y
  have hf : ((n / w).divisorsAntidiagonal.filter (divisorPhase w)).map
      (scaleFactorPair hw (one_ne_zero : (1 : ℕ) ≠ 0)) =
      (((n / w).divisorsAntidiagonal).map
        (scaleFactorPair hw (one_ne_zero : (1 : ℕ) ≠ 0))).filter (divisorPhase w) := by
    rw [Finset.filter_map]
    congr 1
    ext y
    simp only [Finset.mem_filter, Function.comp_apply, he']
  rw [hf, he]
  simp [and_assoc]
theorem lvlSixUnitBlockPairs_sum_div_width {n w : ℕ} (hn : n ≠ 0) (hw : 0 < w) (h : w ∣ n) :
    (∑ ad ∈ lvlSixUnitBlockPairs n w, ad.1 / w) = ∑ ad ∈ lvlSixUnitBlockPairs n w, ad.2 := by
  rw [blockPairs_map hn hw.ne' h, Finset.sum_map, Finset.sum_map]
  change (∑ x ∈ (n / w).divisorsAntidiagonal.filter (divisorPhase w), (w * x.1) / w) =
    ∑ x ∈ (n / w).divisorsAntidiagonal.filter (divisorPhase w), 1 * x.2
  simp only [Nat.mul_div_cancel_left _ hw, one_mul]
  have swap_mem (x : ℕ × ℕ)
      (hx : x ∈ (n / w).divisorsAntidiagonal.filter (divisorPhase w)) :
      x.swap ∈ (n / w).divisorsAntidiagonal.filter (divisorPhase w) := by
    obtain ⟨hm, h₂, h₃⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Nat.swap_mem_divisorsAntidiagonal.mpr hm,
      fun h ↦ h₂ h.symm, fun h ↦ h₃ h.symm⟩
  exact Finset.sum_bij' (fun x _ ↦ x.swap) (fun x _ ↦ x.swap) swap_mem swap_mem
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
theorem phaseCount_eq_sum {n w : ℕ} (hn : n ≠ 0) (hw : w ≠ 0) (h : w ∣ n) :
    (lvlSixUnitPhaseCount n w : ℤ) = (Nat.totient w : ℤ) *
      ∑ x ∈ (n / w).divisorsAntidiagonal.filter (divisorPhase w), (x.2 : ℤ) := by
  rw [lvlSixUnitPhaseCount, blockPairs_map hn hw h, Finset.sum_map]
  change ((Nat.totient w * ∑ x ∈ (n / w).divisorsAntidiagonal.filter (divisorPhase w),
    1 * x.2 : ℕ) : ℤ) = _
  simp only [one_mul, Nat.cast_mul, Nat.cast_sum]
theorem sum_allowed {n : ℕ} (hn : n ≠ 0) (w : ℕ) :
    ∑ x ∈ n.divisorsAntidiagonal.filter (divisorPhase w), (x.2 : ℤ) =
      ((ArithmeticFunction.sigma 1) n : ℤ) - (if 2 ∣ w then 0 else 2 * lvlSixDivisorSumAt 4 n) -
        (if 3 ∣ w then 0 else 3 * lvlSixDivisorSumAt 9 n) + (if 2 ∣ w ∨ 3 ∣ w then 0 else 6 * lvlSixDivisorSumAt 36 n) := by
  have h₂ := sum_scaled_snd hn (by decide : 2 ≠ 0) (by decide : 2 ≠ 0)
  have h₃ := sum_scaled_snd hn (by decide : 3 ≠ 0) (by decide : 3 ≠ 0)
  have h₆ := sum_scaled_snd hn (by decide : 6 ≠ 0) (by decide : 6 ≠ 0)
  norm_num at h₂ h₃ h₆
  rw [← sum_antidiagonal_snd, ← h₂, ← h₃, ← h₆]
  by_cases hw₂ : 2 ∣ w <;> by_cases hw₃ : 3 ∣ w <;>
    simp only [hw₂, hw₃, ite_true, ite_false, false_or, true_or, or_true, sub_zero, add_zero,
      Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;> intro x hx <;>
    have hx₆ := commonPrime_six x <;>
    by_cases hx₂ : commonPrime 2 x <;> by_cases hx₃ : commonPrime 3 x <;>
    simp only [divisorPhase, commonPrime] at hx₂ hx₃ hx₆ ⊢ <;>
    simp [hw₂, hw₃, hx₂, hx₃, hx₆]
theorem six_mul_div_width (m : ℕ) {w : ℕ} (hw : w ∣ 6) :
    (6 * m) / w = (6 / w) * m := by
  rw [mul_comm 6 m, Nat.mul_div_assoc m hw, mul_comm]
theorem lvlSixUnitPhaseCounts_eq_divisorSums {m : ℕ} (hm : 0 < m) :
    (lvlSixUnitPhaseCount (6 * m) 1 : ℤ) =
      12 * lvlSixDivisorSumAt 1 m - 16 * lvlSixDivisorSumAt 2 m - 18 * lvlSixDivisorSumAt 3 m + 24 * lvlSixDivisorSumAt 6 m ∧
    (lvlSixUnitPhaseCount (6 * m) 2 : ℤ) = 4 * lvlSixDivisorSumAt 1 m - 6 * lvlSixDivisorSumAt 3 m ∧
    (lvlSixUnitPhaseCount (6 * m) 3 : ℤ) = 6 * lvlSixDivisorSumAt 1 m - 8 * lvlSixDivisorSumAt 2 m ∧
    (lvlSixUnitPhaseCount (6 * m) 6 : ℤ) = 2 * lvlSixDivisorSumAt 1 m := by
  have hn : 6 * m ≠ 0 := mul_ne_zero (by decide) hm.ne'
  have phase {w : ℕ} (hw : w ≠ 0) (hdvd : w ∣ 6) :
      (lvlSixUnitPhaseCount (6 * m) w : ℤ) =
        (Nat.totient w : ℤ) * ∑ x ∈ ((6 / w) * m).divisorsAntidiagonal.filter (divisorPhase w),
          (x.2 : ℤ) := by
    rw [phaseCount_eq_sum hn hw (dvd_mul_of_dvd_left hdvd _), six_mul_div_width m hdvd]
  have hσ₂ := sigma_mul_prime (by decide : Nat.Prime 2) hm.ne'
  have hσ₃ := sigma_mul_prime (by decide : Nat.Prime 3) hm.ne'
  have hσ₂₃ := sigma_mul_prime (by decide : Nat.Prime 2) (mul_ne_zero (by decide : 3 ≠ 0) hm.ne')
  have hs₂₃ := divisorSumAt_mul_prime (by decide : Nat.Prime 3) hm.ne' (by decide : Nat.Coprime 2 3)
  have hs₃₂ := divisorSumAt_mul_prime (by decide : Nat.Prime 2) hm.ne' (by decide : Nat.Coprime 3 2)
  have hσ₆ : ((ArithmeticFunction.sigma 1) (6 * m) : ℤ) = 12 * lvlSixDivisorSumAt 1 m - 8 * lvlSixDivisorSumAt 2 m - 9 * lvlSixDivisorSumAt 3 m + 6 * lvlSixDivisorSumAt 6 m := by
    rw [show 6 * m = 2 * (3 * m) by ring, hσ₂₃, hσ₃, hs₂₃, divisorSumAt_one]
    norm_num
    ring
  have hc₄ : lvlSixDivisorSumAt 4 (6 * m) = lvlSixDivisorSumAt 2 (3 * m) := by
    simpa only [show 2 * (3 * m) = 6 * m by ring] using
      divisorSumAt_mul_cancel (by decide : 0 < 2) 2 (3 * m)
  have hc₉ : lvlSixDivisorSumAt 9 (6 * m) = lvlSixDivisorSumAt 3 (2 * m) := by
    simpa only [show 3 * (2 * m) = 6 * m by ring] using
      divisorSumAt_mul_cancel (by decide : 0 < 3) 3 (2 * m)
  have hc₃₆ : lvlSixDivisorSumAt 36 (6 * m) = lvlSixDivisorSumAt 6 m := divisorSumAt_mul_cancel (by decide : 0 < 6) 6 m
  have hc₉' : lvlSixDivisorSumAt 9 (3 * m) = lvlSixDivisorSumAt 3 m := divisorSumAt_mul_cancel (by decide : 0 < 3) 3 m
  have hc₄' : lvlSixDivisorSumAt 4 (2 * m) = lvlSixDivisorSumAt 2 m := divisorSumAt_mul_cancel (by decide : 0 < 2) 2 m
  constructor
  · rw [phase (w := 1) (by decide) (by decide)]
    change (Nat.totient 1 : ℤ) * ∑ x ∈ (6 * m).divisorsAntidiagonal.filter (divisorPhase 1),
      (x.2 : ℤ) = _
    rw [sum_allowed hn, hσ₆]
    norm_num
    rw [hc₄, hc₉, hc₃₆, hs₂₃, hs₃₂]
    norm_num
    ring
  constructor
  · rw [phase (w := 2) (by decide) (by decide)]
    change (Nat.totient 2 : ℤ) * ∑ x ∈ (3 * m).divisorsAntidiagonal.filter (divisorPhase 2),
      (x.2 : ℤ) = _
    rw [sum_allowed (mul_ne_zero (by decide) hm.ne'), hσ₃, divisorSumAt_one]
    norm_num
    rw [hc₉']
    ring
  constructor
  · rw [phase (w := 3) (by decide) (by decide)]
    change (Nat.totient 3 : ℤ) * ∑ x ∈ (2 * m).divisorsAntidiagonal.filter (divisorPhase 3),
      (x.2 : ℤ) = _
    rw [sum_allowed (mul_ne_zero (by decide) hm.ne'), hσ₂, divisorSumAt_one]
    norm_num [show Nat.totient 3 = 2 by decide]
    rw [hc₄']
    ring
  · rw [phase (w := 6) (by decide) (by decide)]
    simp only [show 6 / 6 = 1 by decide, one_mul]
    rw [sum_allowed hm.ne', divisorSumAt_one]
    norm_num [show Nat.totient 6 = 2 by decide]
theorem lvlSixUnitPhaseCount_signed_eq_divisorSums {m : ℕ} (hm : 0 < m) :
    5 * (lvlSixUnitPhaseCount (6 * m) 2 : ℤ) + 7 * (lvlSixUnitPhaseCount (6 * m) 3 : ℤ) -
      11 * (lvlSixUnitPhaseCount (6 * m) 6 : ℤ) - (lvlSixUnitPhaseCount (6 * m) 1 : ℤ) =
    28 * lvlSixDivisorSumAt 1 m - 40 * lvlSixDivisorSumAt 2 m - 12 * lvlSixDivisorSumAt 3 m - 24 * lvlSixDivisorSumAt 6 m := by
  obtain ⟨h₁, h₂, h₃, h₆⟩ := lvlSixUnitPhaseCounts_eq_divisorSums hm
  rw [h₁, h₂, h₃, h₆]
  ring
end NewmanParity
end P70

section P71
open Filter Function.Periodic Topology UpperHalfPlane
open scoped BigOperators
namespace NewmanParity
noncomputable def cuspParameter (z : ℍ) : ℂ := qParam 1 (z : ℂ)
theorem cuspParameter_ne_zero (z : ℍ) : cuspParameter z ≠ 0 := qParam_ne_zero _
theorem cuspParameter_tendsto : Tendsto cuspParameter atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty zero_lt_one
theorem tendsto_q_mul_ordinaryX_sub (c : ℂ) :
    Tendsto (fun z ↦ cuspParameter z * (lvlSixOrdinaryX z - c)) atImInfty (𝓝 1) := by
  have hh := (tendsto_const_nhds (x := (1 : ℂ))).add
    (cuspParameter_tendsto.mul (tendsto_lvlSixOrdinaryX_sub_pole.sub_const c))
  simp only [zero_mul, add_zero] at hh
  apply hh.congr'
  filter_upwards with z
  change 1 + cuspParameter z * (lvlSixOrdinaryX z - (cuspParameter z)⁻¹ - c) = _
  rw [mul_sub, mul_sub, mul_inv_cancel₀ (cuspParameter_ne_zero z)]
  ring
theorem tendsto_prod {α ι : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℂ) (b : ι → ℂ) (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (tendsto_const_nhds (x := (1 : ℂ)))
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))
theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {x : ℂ}
    (hx : x ≠ 0) (e : ι → ℤ) : (∏ i ∈ s, x ^ e i) = x ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]
noncomputable def phaseOrder {n : ℕ} (i : Fin 4) (B : LvlSixUnitCuspBlock n) : ℤ :=
  if B.val.i = 0 then -(B.val.a : ℤ) else if B.val.i = i then (B.val.a : ℤ) else 0
noncomputable def divisorBlockOrder {n : ℕ} (i : Fin 4) (B : LvlSixUnitCuspBlock n) : ℤ :=
  -(if B.val.i = 0 then (B.val.a : ℤ) else 0) +
    if B.val.i = i then
      ((Nat.totient (lvlSixCuspWidth i) * (B.val.a / lvlSixCuspWidth i) : ℕ) : ℤ)
    else 0
theorem phaseOrder_mul_card {n : ℕ} (i : Fin 4) (hi : i ≠ 0)
    (B : LvlSixUnitCuspBlock n) :
    phaseOrder i B * (Nat.card (LvlSixUnitBlockPhase B) : ℤ) =
      (B.val.den : ℤ) * divisorBlockOrder i B := by
  rw [card_blockPhase, phaseOrder, divisorBlockOrder]
  by_cases h₀ : B.val.i = 0
  · have h₁ : B.val.i ≠ i := fun h ↦ hi (h.symm.trans h₀)
    have hw : lvlSixCuspWidth B.val.i = 1 := by rw [h₀]; rfl
    rw [if_pos h₀, if_pos h₀, if_neg h₁, LvlSixDetCuspBlock.den, hw]
    simp only [Nat.totient_one, one_mul, mul_one, add_zero]
    ring
  · by_cases h₁ : B.val.i = i
    · have ha : (B.val.a / lvlSixCuspWidth i) * lvlSixCuspWidth i = B.val.a := by
        apply Nat.div_mul_cancel
        rw [← h₁]
        exact B.val.width_dvd_a
      rw [if_neg h₀, if_pos h₁, if_neg h₀, if_pos h₁,
        LvlSixDetCuspBlock.den, h₁, neg_zero, zero_add]
      exact_mod_cast (show B.val.a * (Nat.totient (lvlSixCuspWidth i) * B.val.d) =
          B.val.d * lvlSixCuspWidth i *
            (Nat.totient (lvlSixCuspWidth i) * (B.val.a / lvlSixCuspWidth i)) by
        nth_rw 1 [← ha]
        ring)
    · simp [h₀, h₁]
theorem cuspConstant_ne {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    lvlSixOrdinaryCuspConstant i ≠ lvlSixOrdinaryCuspConstant j := by
  fin_cases i <;> fin_cases j <;> norm_num [lvlSixOrdinaryCuspConstant] at *
theorem exists_tendsto_phase {n : ℕ} (i : Fin 4) (hi : i ≠ 0)
    (B : LvlSixUnitCuspBlock n) (k : LvlSixUnitBlockPhase B) :
    ∃ a : ℂ, a ≠ 0 ∧ Tendsto (fun z : ℍ ↦
      qParam (B.val.den : ℝ) (z : ℂ) ^ (-phaseOrder i B) *
        (lvlSixOrdinaryX (lvlSixOrdinaryCuspChart B.val.i (B.val.point k.val z)) -
          lvlSixOrdinaryCuspConstant i)) atImInfty (𝓝 a) := by
  let t (z : ℍ) := qParam (B.val.den : ℝ) (z : ℂ)
  let pt := B.val.point k.val
  let ζ := B.val.phase ^ k.val.val
  let c := lvlSixOrdinaryCuspConstant i
  have hζ : ζ ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hq (z : ℍ) : cuspParameter (pt z) = ζ * t z ^ B.val.a := B.val.qParam_point _ _
  have hp : Tendsto pt atImInfty atImInfty := B.val.tendsto_point _
  by_cases hz : B.val.i = 0
  · refine ⟨1 / ζ, div_ne_zero one_ne_zero hζ, ?_⟩
    apply ((tendsto_q_mul_ordinaryX_sub c).comp hp).div_const ζ |>.congr'
    filter_upwards with z
    have hchart : lvlSixOrdinaryCuspChart B.val.i = id := by rw [hz]; rfl
    change cuspParameter (pt z) * (lvlSixOrdinaryX (pt z) - c) / ζ =
      t z ^ (-phaseOrder i B) * (lvlSixOrdinaryX (lvlSixOrdinaryCuspChart B.val.i (pt z)) - c)
    rw [hchart, phaseOrder, if_pos hz, neg_neg, zpow_natCast, hq]
    simp only [id_eq, mul_assoc, mul_div_cancel_left₀ _ hζ]
  · by_cases hzi : B.val.i = i
    · let s := lvlSixOrdinaryCuspSlope i
      refine ⟨ζ * s, mul_ne_zero hζ (lvlSixOrdinaryCuspSlope_ne_zero hi), ?_⟩
      apply ((tendsto_lvlSixOrdinaryCuspChart_sub_const_div i hi).comp hp).const_mul ζ |>.congr'
      filter_upwards with z
      change ζ * ((lvlSixOrdinaryX (lvlSixOrdinaryCuspChart i (pt z)) - c) /
          cuspParameter (pt z)) = t z ^ (-phaseOrder i B) *
        (lvlSixOrdinaryX (lvlSixOrdinaryCuspChart B.val.i (pt z)) - c)
      rw [phaseOrder, if_neg hz, if_pos hzi, hzi, zpow_neg, zpow_natCast, hq]
      field_simp [hζ, show t z ≠ 0 from qParam_ne_zero _]
    · refine ⟨lvlSixOrdinaryCuspConstant B.val.i - c,
        sub_ne_zero.mpr (cuspConstant_ne hz hi hzi), ?_⟩
      simpa only [phaseOrder, hz, hzi, ite_false, neg_zero, zpow_zero, one_mul,
        Function.comp_apply, pt, c] using
        (((tendsto_lvlSixOrdinaryCuspChart B.val.i hz).comp hp).sub_const c)
noncomputable def denominatorBlock {n : ℕ} (i : Fin 4)
    (B : LvlSixUnitCuspBlock n) (z : ℍ) : ℂ :=
  letI := phaseFintype B
  ∏ k : LvlSixUnitBlockPhase B,
    (lvlSixOrdinaryX (lvlSixOrdinaryCuspChart B.val.i (B.val.point k.val z)) -
      lvlSixOrdinaryCuspConstant i)
theorem exists_tendsto_divisorBlock {n : ℕ} (i : Fin 4) (hi : i ≠ 0)
    (B : LvlSixUnitCuspBlock n) :
    ∃ a : ℂ, a ≠ 0 ∧ Tendsto (fun z ↦ cuspParameter z ^ (-divisorBlockOrder i B) *
      denominatorBlock i B z) atImInfty (𝓝 a) := by
  classical
  let := phaseFintype B
  let t (z : ℍ) := qParam (B.val.den : ℝ) (z : ℂ)
  choose a ha ht using exists_tendsto_phase i hi B
  refine ⟨∏ k : LvlSixUnitBlockPhase B, a k, Finset.prod_ne_zero_iff.mpr fun k _ ↦ ha k, ?_⟩
  apply (tendsto_prod Finset.univ _ _ (fun k _ ↦ ht k)).congr'
  filter_upwards with z
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, denominatorBlock]
  congr 1
  have he := phaseOrder_mul_card i hi B
  rw [Nat.card_eq_fintype_card] at he
  have hf : (-phaseOrder i B) * (Fintype.card (LvlSixUnitBlockPhase B) : ℤ) =
      (B.val.den : ℤ) * (-divisorBlockOrder i B) := by simp only [neg_mul, mul_neg, he]
  change (t z ^ (-phaseOrder i B)) ^ Fintype.card (LvlSixUnitBlockPhase B) = _
  rw [← zpow_natCast, ← zpow_mul, hf, zpow_mul, zpow_natCast,
    qParam_natCast_pow _ B.val.den_pos.ne' z]
  rfl
def lvlSixUnitMinOrder {n : ℕ} (_hn : 0 < n) : ℕ :=
  ∑ ad ∈ lvlSixUnitBlockPairs n 1, min ad.1 ad.2
noncomputable def lvlSixUnitFiniteOrder {n : ℕ} (hn : 0 < n) (i : Fin 4) : ℤ :=
  (lvlSixUnitMinOrder hn : ℤ) - (lvlSixUnitPhaseCount n (lvlSixCuspWidth i) : ℤ)
noncomputable def divisorDenominatorOrder {n : ℕ} (hn : 0 < n) (i : Fin 4) : ℤ :=
  letI := blockFintype hn
  ∑ B : LvlSixUnitCuspBlock n, divisorBlockOrder i B
noncomputable def divisorDenominatorProduct {n : ℕ} (hn : 0 < n) (i : Fin 4)
    (z : ℍ) : ℂ :=
  letI := finite_lvlSixUnitDeterminantCoset hn
  letI : Fintype (LvlSixUnitDeterminantCoset n) := Fintype.ofFinite _
  ∏ C : LvlSixUnitDeterminantCoset n,
    (lvlSixUnitDeterminantValue hn C z - lvlSixOrdinaryCuspConstant i)
theorem divisorDenominatorProduct_ne_zero {n : ℕ} (hn : 0 < n)
    (i : Fin 4) (hi : i ≠ 0) (z : ℍ) : divisorDenominatorProduct hn i z ≠ 0 := by
  classical
  unfold divisorDenominatorProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro C _
  rw [lvlSixUnitDeterminantValue_out]
  exact lvlSixOrdinaryX_sub_cuspConstant_ne_zero i hi _
theorem divisorDenominatorProduct_eq_blocks {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (i : Fin 4) (z : ℍ) :
    divisorDenominatorProduct hn i z = letI := blockFintype hn
      ∏ B : LvlSixUnitCuspBlock n, denominatorBlock i B z := by
  classical
  let := blockFintype hn
  let (B : LvlSixUnitCuspBlock n) := phaseFintype B
  let := finite_lvlSixUnitDeterminantCoset hn
  let : Fintype (LvlSixUnitDeterminantCoset n) := Fintype.ofFinite _
  let f (Q : Σ B : LvlSixUnitCuspBlock n, LvlSixUnitBlockPhase B) :=
    lvlSixOrdinaryX (lvlSixOrdinaryCuspChart Q.1.val.i (Q.1.val.point Q.2.val z)) -
      lvlSixOrdinaryCuspConstant i
  change (∏ C : LvlSixUnitDeterminantCoset n, _) = _
  calc
    _ = ∏ Q, f Q := (Fintype.prod_equiv (lvlSixUnitCuspBlockEquiv hn h6) f
      (fun C ↦ lvlSixUnitDeterminantValue hn C z - lvlSixOrdinaryCuspConstant i)
      fun ⟨B,k⟩ ↦ congrArg (· - lvlSixOrdinaryCuspConstant i)
        (lvlSixUnitDeterminantValue_eq_cuspBlock hn h6 B k z).symm).symm
    _ = _ := by rw [Fintype.prod_sigma]; rfl
theorem exists_tendsto_divisorDenominatorProduct {n : ℕ} (hn : 0 < n)
    (h6 : 6 ∣ n) (i : Fin 4) (hi : i ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ Tendsto (fun z ↦ cuspParameter z ^ (-divisorDenominatorOrder hn i) *
      divisorDenominatorProduct hn i z) atImInfty (𝓝 a) := by
  classical
  let := blockFintype hn
  choose a ha ht using exists_tendsto_divisorBlock (n := n) i hi
  refine ⟨∏ B : LvlSixUnitCuspBlock n, a B, Finset.prod_ne_zero_iff.mpr fun B _ ↦ ha B, ?_⟩
  apply (tendsto_prod Finset.univ _ _ (fun B _ ↦ ht B)).congr'
  filter_upwards with z
  rw [Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum _ (cuspParameter_ne_zero z),
    divisorDenominatorProduct_eq_blocks hn h6 i z]
  simp only [divisorDenominatorOrder, Finset.sum_neg_distrib]
theorem sum_blocks_at {n : ℕ} (hn : 0 < n) (i : Fin 4)
    {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    letI := blockFintype hn
    (∑ B : LvlSixUnitCuspBlock n, if B.val.i = i then f (B.val.a, B.val.d) else 0) =
      ∑ ad ∈ lvlSixUnitBlockPairs n (lvlSixCuspWidth i), f ad := by
  classical
  let := blockFintype hn
  let g (p : Σ j : Fin 4, lvlSixUnitBlockPairs n (lvlSixCuspWidth j)) : M :=
    if p.1 = i then f p.2.val else 0
  rw [Fintype.sum_equiv (blockPairsEquiv hn)
    (fun B ↦ if B.val.i = i then f (B.val.a, B.val.d) else 0) g (fun B ↦ rfl),
    Fintype.sum_sigma]
  simp only [g, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_coe_sort _ f
theorem divisorDenominatorOrder_eq_counts {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n)
    (i : Fin 4) :
    divisorDenominatorOrder hn i =
      -(lvlSixUnitPhaseCount n 1 : ℤ) + (lvlSixUnitPhaseCount n (lvlSixCuspWidth i) : ℤ) := by
  classical
  let := blockFintype hn
  have hd := sum_blocks_at hn 0 (fun ad ↦ (ad.1 : ℤ))
  change _ = ∑ ad ∈ lvlSixUnitBlockPairs n 1, (ad.1 : ℤ) at hd
  have hs := lvlSixUnitBlockPairs_sum_div_width hn.ne' (by decide : 0 < 1)
    (one_dvd n)
  simp only [Nat.div_one] at hs
  have hS : (∑ ad ∈ lvlSixUnitBlockPairs n 1, (ad.1 : ℤ)) =
      (lvlSixUnitPhaseCount n 1 : ℤ) := by
    rw [lvlSixUnitPhaseCount, Nat.totient_one, one_mul, ← hs, Nat.cast_sum]
  have hi := sum_blocks_at hn i
    (fun ad ↦ ((Nat.totient (lvlSixCuspWidth i) * (ad.1 / lvlSixCuspWidth i) : ℕ) : ℤ))
  have hw : lvlSixCuspWidth i ∣ n := (lvlSixCuspWidth_dvd i).trans h6
  have ht : (∑ ad ∈ lvlSixUnitBlockPairs n (lvlSixCuspWidth i),
      ((Nat.totient (lvlSixCuspWidth i) * (ad.1 / lvlSixCuspWidth i) : ℕ) : ℤ)) =
      (lvlSixUnitPhaseCount n (lvlSixCuspWidth i) : ℤ) := by
    rw [← Nat.cast_sum, ← Finset.mul_sum,
      lvlSixUnitBlockPairs_sum_div_width hn.ne' (lvlSixCuspWidth_pos i) hw]
    rfl
  unfold divisorDenominatorOrder divisorBlockOrder
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, hd, hS, hi, ht]
theorem card_cosets_eq_counts {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    Nat.card (LvlSixUnitDeterminantCoset n) =
      lvlSixUnitPhaseCount n 1 + lvlSixUnitPhaseCount n 2 +
        lvlSixUnitPhaseCount n 3 + lvlSixUnitPhaseCount n 6 := by
  classical
  let := blockFintype hn
  let (B : LvlSixUnitCuspBlock n) := phaseFintype B
  rw [Nat.card_congr (lvlSixUnitCuspBlockEquiv hn h6).symm, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  let f (p : Σ j : Fin 4, lvlSixUnitBlockPairs n (lvlSixCuspWidth j)) :=
    Nat.totient (lvlSixCuspWidth p.1) * p.2.val.2
  rw [Fintype.sum_equiv (blockPairsEquiv hn) _ f (fun B ↦ by
    rw [← Nat.card_eq_fintype_card, card_blockPhase]; rfl), Fintype.sum_sigma]
  have he (j : Fin 4) : (∑ ad : lvlSixUnitBlockPairs n (lvlSixCuspWidth j), f ⟨j,ad⟩) =
      lvlSixUnitPhaseCount n (lvlSixCuspWidth j) := by
    change (∑ ad : lvlSixUnitBlockPairs n (lvlSixCuspWidth j),
      Nat.totient (lvlSixCuspWidth j) * ad.val.2) = _
    rw [Finset.sum_coe_sort _ (fun ad : ℕ × ℕ ↦ Nat.totient (lvlSixCuspWidth j) * ad.2),
      ← Finset.mul_sum, lvlSixUnitPhaseCount]
  simp only [he, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.succ_zero_eq_one]
  norm_num [show lvlSixCuspWidth (0 : Fin 4) = 1 from rfl, show lvlSixCuspWidth (1 : Fin 4) = 6 from rfl, show lvlSixCuspWidth (2 : Fin 4) = 2 from rfl, show lvlSixCuspWidth (3 : Fin 4) = 3 from rfl, show lvlSixCuspWidth (Fin.succ 2) = 3 from rfl]
  omega
theorem finiteOrder_eq_sub {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) (i : Fin 4) :
    lvlSixUnitFiniteOrder hn i =
      (Nat.card (LvlSixUnitDeterminantCoset n) : ℤ) - divisorDenominatorOrder hn i -
        (lvlSixUnitPoleOrder hn : ℤ) := by
  rw [divisorDenominatorOrder_eq_counts hn h6, card_cosets_eq_counts hn h6,
    lvlSixUnitFiniteOrder, lvlSixUnitMinOrder]
  have h := lvlSixUnitPoleOrder_add_blockMin hn
  simp only [Nat.cast_add]
  omega
theorem exists_tendsto_lvlSixUnitProduct_finite_normalized {n : ℕ} (hn : 0 < n)
    (h6 : 6 ∣ n) (i : Fin 4) (hi : i ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ Tendsto (fun z : ℍ ↦
      qParam 1 (z : ℂ) ^ (-lvlSixUnitFiniteOrder hn i) *
        lvlSixUnitDeterminantProduct hn (lvlSixOrdinaryCuspChart i z)) atImInfty (𝓝 a) := by
  let N := Nat.card (LvlSixUnitDeterminantCoset n)
  let P := lvlSixUnitPoleOrder hn
  let E := divisorDenominatorOrder hn i
  let c := lvlSixOrdinaryCuspConstant i
  let K := (-lvlSixOrdinaryCuspSlope i) ^ N
  let L := lvlSixUnitLeading hn
  obtain ⟨a, ha, ht⟩ := exists_tendsto_divisorDenominatorProduct hn h6 i hi
  have hX := (tendsto_q_mul_ordinaryX_sub c).pow N
  simp only [one_pow, mul_pow] at hX
  have hh := ((tendsto_lvlSixUnitProduct_normalized hn h6).div (hX.mul ht)
    (mul_ne_zero one_ne_zero ha)).const_mul K
  refine ⟨K * (L / (1 * a)), mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr
    (lvlSixOrdinaryCuspSlope_ne_zero hi))) (div_ne_zero (lvlSixUnitLeading_ne_zero hn)
      (mul_ne_zero one_ne_zero ha)), ?_⟩
  apply hh.congr'
  filter_upwards with z
  let q := cuspParameter z
  let x := lvlSixOrdinaryX z
  let D := lvlSixUnitDeterminantProduct hn z
  let R := divisorDenominatorProduct hn i z
  have hq : q ≠ 0 := cuspParameter_ne_zero z
  have hR : R ≠ 0 := divisorDenominatorProduct_ne_zero hn i hi z
  have hx : x - c ≠ 0 := lvlSixOrdinaryX_sub_cuspConstant_ne_zero i hi z
  have he : -lvlSixUnitFiniteOrder hn i = (P : ℤ) - (N : ℤ) + E := by
    rw [finiteOrder_eq_sub hn h6]
    change -((N : ℤ) - E - (P : ℤ)) = _
    ring
  change K * ((q ^ P * D) / ((q ^ N * (x - c) ^ N) * (q ^ (-E) * R))) =
    q ^ (-lvlSixUnitFiniteOrder hn i) *
      lvlSixUnitDeterminantProduct hn (lvlSixOrdinaryCuspChart i z)
  rw [lvlSixUnitDeterminantProduct_ordinaryCuspChart_eq hn i hi z]
  change _ = q ^ (-lvlSixUnitFiniteOrder hn i) * (K * D / ((x - c) ^ N * R))
  rw [he, zpow_add₀ hq, show (P : ℤ) - (N : ℤ) = (P : ℤ) + -(N : ℤ) from sub_eq_add_neg _ _,
    zpow_add₀ hq, zpow_neg q (N : ℤ),
    zpow_neg q E, zpow_natCast, zpow_natCast]
  field_simp [hq, hR, hx, zpow_ne_zero _ hq]
end NewmanParity
end P71

section P72
open Filter Function.Periodic Topology UpperHalfPlane
open scoped BigOperators
namespace NewmanParity
noncomputable def lvlSixUnitCuspFactorProduct {n : ℕ} (hn : 0 < n)
    (z : ℍ) : ℂ :=
  ∏ i ∈ Finset.univ.erase (0 : Fin 4),
    (lvlSixOrdinaryX z - lvlSixOrdinaryCuspConstant i) ^ lvlSixUnitFiniteOrder hn i
theorem lvlSixUnitCuspFactorProduct_ne_zero {n : ℕ} (hn : 0 < n) (z : ℍ) :
    lvlSixUnitCuspFactorProduct hn z ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact zpow_ne_zero _ (lvlSixOrdinaryX_sub_cuspConstant_ne_zero i (Finset.ne_of_mem_erase hi) z)
theorem analyticAt_lvlSixUnitCuspFactorProduct {n : ℕ} (hn : 0 < n) (z : ℍ) :
    AnalyticAt ℂ (lvlSixUnitCuspFactorProduct hn ∘ ofComplex) (z : ℂ) := by
  let X := lvlSixOrdinaryX ∘ ofComplex
  let f (i : Fin 4) (w : ℂ) := (X w - lvlSixOrdinaryCuspConstant i) ^ lvlSixUnitFiniteOrder hn i
  change AnalyticAt ℂ (fun w ↦ ∏ i ∈ Finset.univ.erase (0 : Fin 4), f i w) (z : ℂ)
  apply (analyticAt_finset_prod_and_order _ f _ ?_).1
  intro i hi
  have hX := analyticAt_lvlSixOrdinaryX z
  exact (hX.fun_sub analyticAt_const).fun_zpow (by
    simpa only [X, Function.comp_apply, ofComplex_apply] using
      lvlSixOrdinaryX_sub_cuspConstant_ne_zero i (Finset.ne_of_mem_erase hi) z)
theorem exists_tendsto_lvlSixUnitCuspFactorProduct_finite_normalized {n : ℕ}
    (hn : 0 < n) (i : Fin 4) (hi : i ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ Tendsto (fun z : ℍ ↦
      qParam 1 (z : ℂ) ^ (-lvlSixUnitFiniteOrder hn i) *
        lvlSixUnitCuspFactorProduct hn (lvlSixOrdinaryCuspChart i z)) atImInfty (𝓝 a) := by
  let S := Finset.univ.erase (0 : Fin 4)
  let c := lvlSixOrdinaryCuspConstant
  let v := lvlSixUnitFiniteOrder hn
  let f (j : Fin 4) (z : ℍ) := (lvlSixOrdinaryX (lvlSixOrdinaryCuspChart i z) - c j) ^ v j
  let b (j : Fin 4) := (c i - c j) ^ v j
  have hmem : i ∈ S := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
  have hb {j : Fin 4} (hj : j ∈ S.erase i) : c i - c j ≠ 0 := by
    obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
    exact sub_ne_zero.mpr (cuspConstant_ne hi (Finset.ne_of_mem_erase hjs) hji.symm)
  have ht : Tendsto (fun z ↦ ∏ j ∈ S.erase i, f j z) atImInfty (𝓝 (∏ j ∈ S.erase i, b j)) :=
    tendsto_prod _ _ _ fun j hj ↦
      ((tendsto_lvlSixOrdinaryCuspChart i hi).sub_const (c j)).zpow₀ (v j) (Or.inl (hb hj))
  have h0 := lvlSixOrdinaryCuspSlope_ne_zero hi
  have hI := (tendsto_lvlSixOrdinaryCuspChart_sub_const_div i hi).zpow₀ (v i) (Or.inl h0)
  refine ⟨(lvlSixOrdinaryCuspSlope i) ^ v i * ∏ j ∈ S.erase i, b j,
    mul_ne_zero (zpow_ne_zero _ h0) (Finset.prod_ne_zero_iff.mpr fun j hj ↦
      zpow_ne_zero _ (hb hj)), ?_⟩
  apply (hI.mul ht).congr'
  filter_upwards with z
  change ((lvlSixOrdinaryX (lvlSixOrdinaryCuspChart i z) - c i) / qParam 1 (z : ℂ)) ^
    v i * (∏ j ∈ S.erase i, f j z) = qParam 1 (z : ℂ) ^ (-v i) * ∏ j ∈ S, f j z
  rw [← Finset.mul_prod_erase S (fun j ↦ f j z) hmem, div_zpow, zpow_neg, div_eq_mul_inv]
  unfold f
  ring
end NewmanParity
end P72

section P73
open Filter Topology UpperHalfPlane Function.Periodic Polynomial ModularGroup
open scoped BigOperators Manifold MatrixGroups
namespace NewmanParity
theorem tendsto_ofComplex_coe (z : ℍ) :
    Tendsto ofComplex (𝓝 (z : ℂ)) (𝓝 z) := by
  rw [UpperHalfPlane.isEmbedding_coe.isInducing.tendsto_nhds_iff]
  apply tendsto_id.congr'
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
  exact congrArg UpperHalfPlane.coe (ofComplex_apply (⟨w, hw⟩ : ℍ)).symm
theorem interiorPolynomial_eval_eq_prod {n : ℕ} (x : ℂ) :
    letI := finite_lvlSixUnitFixedOrbit n
    letI : Fintype (LvlSixUnitFixedOrbit n) := Fintype.ofFinite _
    (lvlSixUnitInteriorPolynomial n).eval x =
      ∏ Q : LvlSixUnitFixedOrbit n, (x - lvlSixUnitFixedOrbitValue Q) := by
  simp only [lvlSixUnitInteriorPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
theorem interiorPolynomial_eval_cusp_ne_zero {n : ℕ} {i : Fin 4} (hi : i ≠ 0) :
    (lvlSixUnitInteriorPolynomial n).eval (lvlSixOrdinaryCuspConstant i) ≠ 0 := by
  classical
  let := finite_lvlSixUnitFixedOrbit n
  let : Fintype (LvlSixUnitFixedOrbit n) := Fintype.ofFinite _
  rw [interiorPolynomial_eval_eq_prod]
  apply Finset.prod_ne_zero_iff.mpr
  rintro ⟨I, β, Q⟩ _
  induction Q using Quotient.inductionOn with
  | h Q =>
    change lvlSixOrdinaryCuspConstant i -
      lvlSixOrientedCMOrbitX I.discriminant_pos β.val ⟦Q⟧ ≠ 0
    rw [lvlSixOrientedCMOrbitX_mk, ← neg_sub]
    exact neg_ne_zero.mpr (lvlSixOrdinaryX_sub_cuspConstant_ne_zero i hi _)
theorem interiorPolynomial_eventually_ne_zero {n : ℕ} (z : ℍ) :
    ∀ᶠ w : ℂ in 𝓝[≠] (z : ℂ),
      (lvlSixUnitInteriorPolynomial n).eval (lvlSixOrdinaryX (ofComplex w)) ≠ 0 := by
  classical
  let := finite_lvlSixUnitFixedOrbit n
  let : Fintype (LvlSixUnitFixedOrbit n) := Fintype.ofFinite _
  have hX := (analyticAt_lvlSixOrdinaryX z).differentiableAt.hasDerivAt
  have hQ := eventually_all.mpr (fun Q : LvlSixUnitFixedOrbit n ↦
    hX.eventually_ne (deriv_lvlSixOrdinaryX_ne_zero z) (c := lvlSixUnitFixedOrbitValue Q))
  filter_upwards [hQ] with w hw
  rw [interiorPolynomial_eval_eq_prod]
  exact Finset.prod_ne_zero_iff.mpr fun Q _ ↦ sub_ne_zero.mpr (hw Q)
theorem interiorQuotient_gamma0 {n : ℕ} {hn : 0 < n} {U : ℍ → ℂ}
    (hU : ∀ z : ℍ, AnalyticAt ℂ (U ∘ ofComplex) (z : ℂ))
    (hfac : ∀ z, lvlSixUnitDeterminantProduct hn z =
      (lvlSixUnitInteriorPolynomial n).eval (lvlSixOrdinaryX z) * U z)
    (g : CongruenceSubgroup.Gamma0 6) (z : ℍ) : U ((g : SL(2, ℤ)) • z) = U z := by
  have hm : MDiff U := mdifferentiable_iff.mpr (fun w hw ↦
    (hU (⟨w, hw⟩ : ℍ)).differentiableAt.differentiableWithinAt)
  have hg : Continuous (fun z : ℍ ↦ (g : SL(2, ℤ)) • z) := by
    change Continuous (fun z : ℍ ↦ (((g : SL(2, ℤ)) : SL(2, ℝ))) • z)
    exact continuous_const_smul _
  have hG := ((hm.continuous.comp hg).continuousAt (x := z)).tendsto.comp
    (tendsto_ofComplex_coe z)
  have hZ := (hm.continuous.continuousAt (x := z)).tendsto.comp (tendsto_ofComplex_coe z)
  apply tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (z : ℂ))
    (hG.mono_left nhdsWithin_le_nhds) (hZ.mono_left nhdsWithin_le_nhds)
  filter_upwards [interiorPolynomial_eventually_ne_zero (n := n) z] with w hw
  let v := ofComplex w
  change U ((g : SL(2, ℤ)) • v) = U v
  have hdiv : (6 : ℤ) ∣ (g : SL(2, ℤ)) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp g.property)
  have hx : lvlSixOrdinaryX ((g : SL(2, ℤ)) • v) = lvlSixOrdinaryX v := by
    unfold lvlSixOrdinaryX
    rw [lvlSixOrdinaryEta_smul _ hdiv]
  apply mul_left_cancel₀ hw
  calc
    _ = lvlSixUnitDeterminantProduct hn ((g : SL(2, ℤ)) • v) := by rw [hfac, hx]
    _ = lvlSixUnitDeterminantProduct hn v := lvlSixUnitDeterminantProduct_gamma0 hn g v
    _ = _ := hfac v
theorem ordinaryFactorJet (c : ℂ) :
    CuspJet (fun z : ℍ ↦ cuspQ z * (lvlSixOrdinaryX z - c)) 1 (1 / 2 - c) := by
  apply (tendsto_lvlSixOrdinaryX_sub_pole.sub_const c).congr'
  filter_upwards with z
  dsimp only [cuspQ]
  field_simp [qParam_ne_zero _]
  ring
theorem interiorPolynomial_jet (n : ℕ) :
    CuspJet (fun z : ℍ ↦ cuspQ z ^ (lvlSixUnitInteriorPolynomial n).natDegree *
      (lvlSixUnitInteriorPolynomial n).eval (lvlSixOrdinaryX z)) 1
      ((lvlSixUnitInteriorPolynomial n).natDegree / 2 +
        (lvlSixUnitInteriorPolynomial n).nextCoeff) := by
  classical
  let := finite_lvlSixUnitFixedOrbit n
  let : Fintype (LvlSixUnitFixedOrbit n) := Fintype.ofFinite _
  rw [natDegree_lvlSixUnitInteriorPolynomial, nextCoeff_lvlSixUnitInteriorPolynomial,
    Nat.card_eq_fintype_card]
  have h := CuspJet.prod_of_leading_one Finset.univ _ _
    (fun (Q : LvlSixUnitFixedOrbit n) _ ↦ ordinaryFactorJet (lvlSixUnitFixedOrbitValue Q))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  convert h using 1
  · funext z
    rw [interiorPolynomial_eval_eq_prod, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]
  · ring
theorem CuspJet.inv_one {f : ℍ → ℂ} {b : ℂ} (h : CuspJet f 1 b) :
    CuspJet (fun z ↦ (f z)⁻¹) 1 (-b) := by
  have hs := h.tendsto
  change Tendsto _ atImInfty (𝓝 b) at h
  have ht := h.neg.div hs one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [hs.eventually_ne one_ne_zero] with z hz
  change (-((f z - 1) / cuspQ z)) / f z = ((f z)⁻¹ - 1) / cuspQ z
  field_simp [hz, cuspQ_ne_zero z]
  ring
theorem CuspJet.zpow_one {f : ℍ → ℂ} {b : ℂ} (h : CuspJet f 1 b) (v : ℤ) :
    CuspJet (fun z ↦ f z ^ v) 1 ((v : ℂ) * b) := by
  cases v with
  | ofNat n => simpa using h.fun_pow n
  | negSucc n =>
    have h' : CuspJet (fun z ↦ f z ^ (n + 1)) 1 ((↑(n + 1) : ℂ) * b) := by
      simpa using h.fun_pow (n + 1)
    simpa only [zpow_negSucc, Int.cast_negSucc, Nat.cast_succ, neg_mul] using h'.inv_one
def finiteCuspIndices : Finset (Fin 4) := Finset.univ.erase 0
theorem prod_zpow_eq_zpow_sum_of_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    {q : ℂ} (hq : q ≠ 0) : ∏ i ∈ s, q ^ f i = q ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ hq]
theorem cuspFactorProduct_jet {n : ℕ} (hn : 0 < n) :
    CuspJet (fun z : ℍ ↦ cuspQ z ^ (∑ i ∈ finiteCuspIndices, lvlSixUnitFiniteOrder hn i) *
      lvlSixUnitCuspFactorProduct hn z) 1
      (∑ i ∈ finiteCuspIndices,
        (lvlSixUnitFiniteOrder hn i : ℂ) * (1 / 2 - lvlSixOrdinaryCuspConstant i)) := by
  apply (CuspJet.prod_of_leading_one finiteCuspIndices _ _ fun i _ ↦
    (ordinaryFactorJet (lvlSixOrdinaryCuspConstant i)).zpow_one _).congr
  intro z
  simp only [mul_zpow, Finset.prod_mul_distrib,
    prod_zpow_eq_zpow_sum_of_ne_zero _ _ (cuspQ_ne_zero z),
    lvlSixUnitCuspFactorProduct, finiteCuspIndices]
theorem normalizedInteriorCuspProduct_jet {n : ℕ} (hn : 0 < n) :
    CuspJet (fun z : ℍ ↦ cuspQ z ^ ((lvlSixUnitInteriorPolynomial n).natDegree +
      ∑ i ∈ finiteCuspIndices, lvlSixUnitFiniteOrder hn i : ℤ) *
      ((lvlSixUnitInteriorPolynomial n).eval (lvlSixOrdinaryX z) *
        lvlSixUnitCuspFactorProduct hn z)) 1
      ((lvlSixUnitInteriorPolynomial n).natDegree / 2 +
        (lvlSixUnitInteriorPolynomial n).nextCoeff + ∑ i ∈ finiteCuspIndices,
          (lvlSixUnitFiniteOrder hn i : ℂ) * (1 / 2 - lvlSixOrdinaryCuspConstant i)) := by
  have h := (interiorPolynomial_jet n).fun_mul (cuspFactorProduct_jet hn)
  simp only [one_mul, mul_one] at h
  apply h.congr
  intro z
  rw [zpow_add₀ (cuspQ_ne_zero z), zpow_natCast]
  ring
theorem q_zpow_tendsto_zero {k : ℤ} (hk : 0 < k) :
    Tendsto (fun z : ℍ ↦ cuspQ z ^ k) atImInfty (𝓝 0) := by
  have h := cuspQ_tendsto.zpow₀ k (Or.inr hk.le)
  rwa [zero_zpow _ hk.ne'] at h
theorem const_of_bounded_ordinary_charts (f : ℍ → ℂ) (hf : MDiff f)
    (hΓ : ∀ g : SL(2, ℤ), (6 : ℤ) ∣ g 1 0 → ∀ z : ℍ, f (g • z) = f z)
    (hrep : ∀ i : Fin 4, ∃ a : ℂ, Tendsto (fun z ↦ f (lvlSixOrdinaryCuspChart i z))
      atImInfty (𝓝 a)) : ∃ a : ℂ, f = Function.const ℍ a := by
  apply constant_of_lvlSix_cusps f hf hΓ
  intro i
  obtain ⟨a, ha⟩ := hrep i
  have h := ha.comp (tendsto_pos_real_smul_atImInfty
    (inverseCuspWidth (lvlSixCuspWidth i) (lvlSixCuspWidth_pos i)))
  simp_rw [Function.comp_def, ← cuspRepresentative_eq_ordinaryChart] at h
  have hbd := h.norm.eventually (eventually_lt_nhds (lt_add_one ‖a‖))
  rw [atImInfty, eventually_comap, eventually_atTop] at hbd
  obtain ⟨H, hH⟩ := hbd
  exact isBoundedAtImInfty_iff.mpr ⟨‖a‖ + 1, H, fun z hz ↦ (hH z.im hz z rfl).le⟩
theorem const_of_signed_cusp_order {R : ℍ → ℂ} (hR : ∀ z, R z ≠ 0)
    (hRa : ∀ z : ℍ, AnalyticAt ℂ (R ∘ ofComplex) (z : ℂ))
    (hΓ : ∀ g : SL(2, ℤ), (6 : ℤ) ∣ g 1 0 → ∀ z : ℍ, R (g • z) = R z)
    (hfin : ∀ (i : Fin 4), i ≠ 0 → ∃ a : ℂ, a ≠ 0 ∧
      Tendsto (fun z ↦ R (lvlSixOrdinaryCuspChart i z)) atImInfty (𝓝 a))
    {k : ℤ} {L : ℂ} (hL : L ≠ 0)
    (hInf : Tendsto (fun z : ℍ ↦ cuspQ z ^ k * R z) atImInfty (𝓝 L)) :
    k = 0 ∧ R = Function.const ℍ L := by
  have hm : MDiff R := mdifferentiable_iff.mpr fun w hw ↦
    (hRa (⟨w, hw⟩ : ℍ)).differentiableAt.differentiableWithinAt
  have hinv (z : ℍ) : AnalyticAt ℂ ((fun w : ℍ ↦ (R w)⁻¹) ∘ ofComplex) (z : ℂ) :=
    (hRa z).fun_inv (by simpa only [Function.comp_apply, ofComplex_apply] using hR z)
  have hmI : MDiff (fun z : ℍ ↦ (R z)⁻¹) := mdifferentiable_iff.mpr fun w hw ↦
    (hinv (⟨w, hw⟩ : ℍ)).differentiableAt.differentiableWithinAt
  have hchart₀ : lvlSixOrdinaryCuspChart 0 = id := rfl
  have hnotpos (hk : 0 < k) : False := by
    have hinfI : Tendsto (fun z : ℍ ↦ (R z)⁻¹) atImInfty (𝓝 0) := by
      have h := (q_zpow_tendsto_zero hk).div hInf hL
      rw [zero_div] at h
      apply h.congr'
      filter_upwards with z
      change cuspQ z ^ k / (cuspQ z ^ k * R z) = (R z)⁻¹
      rw [div_mul_eq_div_div, div_self (zpow_ne_zero _ (cuspQ_ne_zero z)), one_div]
    obtain ⟨a, ha⟩ := const_of_bounded_ordinary_charts (fun z ↦ (R z)⁻¹) hmI
      (fun g hg z ↦ congrArg Inv.inv (hΓ g hg z)) (fun i ↦ by
        by_cases hi : i = 0
        · subst i
          simpa only [hchart₀, id_eq] using Exists.intro 0 hinfI
        · obtain ⟨b, hb, hbi⟩ := hfin i hi
          exact ⟨b⁻¹, hbi.inv₀ hb⟩)
    have hz := tendsto_nhds_unique (ha ▸ hinfI) (tendsto_const_nhds (x := a))
    exact (inv_ne_zero (hR UpperHalfPlane.I)) ((congrFun ha UpperHalfPlane.I).trans hz.symm)
  have hnotneg (hk : k < 0) : False := by
    have hR₀ : Tendsto R atImInfty (𝓝 0) := by
      have h := (q_zpow_tendsto_zero (neg_pos.mpr hk)).mul hInf
      rw [zero_mul] at h
      apply h.congr'
      filter_upwards with z
      rw [← mul_assoc, ← zpow_add₀ (cuspQ_ne_zero z), neg_add_cancel, zpow_zero, one_mul]
    obtain ⟨a, ha⟩ := const_of_bounded_ordinary_charts R hm hΓ (fun i ↦ by
      by_cases hi : i = 0
      · subst i
        exact ⟨0, by simpa only [hchart₀, id_eq] using hR₀⟩
      · obtain ⟨b, _, hb⟩ := hfin i hi
        exact ⟨b, hb⟩)
    have hz := tendsto_nhds_unique (ha ▸ hR₀) (tendsto_const_nhds (x := a))
    exact hR UpperHalfPlane.I ((congrFun ha UpperHalfPlane.I).trans hz.symm)
  obtain rfl : k = 0 := by
    rcases lt_trichotomy k 0 with hk | hk | hk
    · exact (hnotneg hk).elim
    · exact hk
    · exact (hnotpos hk).elim
  simp only [zpow_zero, one_mul] at hInf
  obtain ⟨a, ha⟩ := const_of_bounded_ordinary_charts R hm hΓ (fun i ↦ by
    by_cases hi : i = 0
    · subst i
      exact ⟨L, by simpa only [hchart₀, id_eq] using hInf⟩
    · obtain ⟨b, _, hb⟩ := hfin i hi
      exact ⟨b, hb⟩)
  have hz := tendsto_nhds_unique (ha ▸ hInf) (tendsto_const_nhds (x := a))
  exact ⟨rfl, hz ▸ ha⟩
theorem lvlSixUnitProduct_factorization {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    (lvlSixUnitPoleOrder hn : ℤ) = (lvlSixUnitInteriorPolynomial n).natDegree +
      ∑ i ∈ Finset.univ.erase (0 : Fin 4), lvlSixUnitFiniteOrder hn i ∧
    ∀ z : ℍ, lvlSixUnitDeterminantProduct hn z = lvlSixUnitLeading hn *
      ((lvlSixUnitInteriorPolynomial n).eval (lvlSixOrdinaryX z) *
        lvlSixUnitCuspFactorProduct hn z) := by
  obtain ⟨U, hUa, hU, hFac⟩ := exists_lvlSixUnitInteriorQuotient hn h6
  let P := lvlSixUnitInteriorPolynomial n
  let F := lvlSixUnitCuspFactorProduct hn
  let R (z : ℍ) := U z / F z
  let s : ℤ := P.natDegree + ∑ i ∈ finiteCuspIndices, lvlSixUnitFiniteOrder hn i
  let k : ℤ := (lvlSixUnitPoleOrder hn : ℤ) - s
  have hF := lvlSixUnitCuspFactorProduct_ne_zero hn
  have hRa (z : ℍ) : AnalyticAt ℂ (R ∘ ofComplex) (z : ℂ) :=
    (hUa z).fun_div (analyticAt_lvlSixUnitCuspFactorProduct hn z) (by
      simpa only [Function.comp_apply, ofComplex_apply] using hF z)
  have hR₀ (z : ℍ) : R z ≠ 0 := div_ne_zero (hU z) (hF z)
  have hΓ (g : SL(2, ℤ)) (hg : (6 : ℤ) ∣ g 1 0) (z : ℍ) : R (g • z) = R z := by
    let G : CongruenceSubgroup.Gamma0 6 :=
      ⟨g, CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg)⟩
    have hu := interiorQuotient_gamma0 hUa hFac G z
    have hx : lvlSixOrdinaryX (g • z) = lvlSixOrdinaryX z := by
      unfold lvlSixOrdinaryX
      rw [lvlSixOrdinaryEta_smul _ hg]
    change U ((G : SL(2, ℤ)) • z) / F (g • z) = U z / F z
    rw [hu]
    simp only [F, lvlSixUnitCuspFactorProduct, hx]
  have hRFac (z : ℍ) : lvlSixUnitDeterminantProduct hn z =
      (P.eval (lvlSixOrdinaryX z) * F z) * R z := by
    rw [hFac, mul_assoc, show F z * R z = U z by
      rw [mul_comm]; exact div_mul_cancel₀ _ (hF z)]
  have hfin (i : Fin 4) (hi : i ≠ 0) : ∃ a : ℂ, a ≠ 0 ∧
      Tendsto (fun z ↦ R (lvlSixOrdinaryCuspChart i z)) atImInfty (𝓝 a) := by
    obtain ⟨a, ha, hd⟩ := exists_tendsto_lvlSixUnitProduct_finite_normalized hn h6 i hi
    obtain ⟨b, hb, hf⟩ := exists_tendsto_lvlSixUnitCuspFactorProduct_finite_normalized hn i hi
    have hpA : AnalyticAt ℂ P.eval (lvlSixOrdinaryCuspConstant i) :=
      AnalyticOnNhd.eval_polynomial P _ (Set.mem_univ _)
    have hp := hpA.continuousAt.tendsto.comp (tendsto_lvlSixOrdinaryCuspChart i hi)
    have hP₀ : P.eval (lvlSixOrdinaryCuspConstant i) ≠ 0 :=
      interiorPolynomial_eval_cusp_ne_zero hi
    have hden := hp.mul hf
    have hden₀ := mul_ne_zero hP₀ hb
    refine ⟨_, div_ne_zero ha hden₀, (hd.div hden hden₀).congr' ?_⟩
    filter_upwards [hden.eventually_ne hden₀] with z hz
    apply (div_eq_iff hz).mpr
    dsimp only [Function.comp_apply]
    rw [hRFac]
    dsimp only [F]
    ring
  have hi := tendsto_lvlSixUnitProduct_normalized hn h6
  have hj := (normalizedInteriorCuspProduct_jet hn).tendsto
  have hInf : Tendsto (fun z : ℍ ↦ cuspQ z ^ k * R z) atImInfty
      (𝓝 (lvlSixUnitLeading hn)) := by
    have h := hi.div hj one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [hj.eventually_ne one_ne_zero] with z hz
    apply (div_eq_iff hz).mpr
    change cuspQ z ^ lvlSixUnitPoleOrder hn * lvlSixUnitDeterminantProduct hn z = _
    rw [hRFac, ← zpow_natCast, show (lvlSixUnitPoleOrder hn : ℤ) = k + s by dsimp [k]; omega,
      zpow_add₀ (cuspQ_ne_zero z)]
    change cuspQ z ^ k * cuspQ z ^ s * ((P.eval (lvlSixOrdinaryX z) * F z) * R z) = _
    ring
  obtain ⟨hk, hconst⟩ := const_of_signed_cusp_order hR₀ hRa hΓ hfin
    (lvlSixUnitLeading_ne_zero hn) hInf
  refine ⟨by change (lvlSixUnitPoleOrder hn : ℤ) = s; change (_ : ℤ) - s = 0 at hk; omega,
    fun z ↦ ?_⟩
  rw [hRFac, hconst, Function.const_apply, mul_comm (lvlSixUnitLeading hn)]
theorem lvlSixUnitInfinityLinear_eq_nextCoeff {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    lvlSixUnitInfinityLinear hn = (lvlSixUnitPoleOrder hn : ℂ) / 2 +
      (lvlSixUnitInteriorPolynomial n).nextCoeff - ∑ i ∈ finiteCuspIndices,
        (lvlSixUnitFiniteOrder hn i : ℂ) * lvlSixOrdinaryCuspConstant i := by
  have hd := tendsto_lvlSixUnitProduct_normalized_sub_one_div hn h6
  have hb := normalizedInteriorCuspProduct_jet hn
  obtain ⟨horder, hfac⟩ := lvlSixUnitProduct_factorization hn h6
  have hcmp := tendsto_nhds_unique_of_eventuallyEq hd hb (Filter.Eventually.of_forall fun z ↦ by
    have he : (lvlSixUnitPoleOrder hn : ℤ) = (lvlSixUnitInteriorPolynomial n).natDegree +
        ∑ i ∈ finiteCuspIndices, lvlSixUnitFiniteOrder hn i := horder
    dsimp only [cuspQ]
    rw [← he, zpow_natCast, hfac]
    field_simp [lvlSixUnitLeading_ne_zero hn, qParam_ne_zero _])
  have hc := congrArg (fun k : ℤ ↦ (k : ℂ)) horder
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_sum] at hc
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hcmp
  change (_ : ℂ) = (_ : ℂ) + ∑ i ∈ finiteCuspIndices, (lvlSixUnitFiniteOrder hn i : ℂ) at hc
  linear_combination hcmp - hc / 2
theorem finite_cusp_weighted_order {n : ℕ} (hn : 0 < n) :
    (∑ i ∈ finiteCuspIndices,
      (lvlSixUnitFiniteOrder hn i : ℂ) * lvlSixOrdinaryCuspConstant i) =
      -(lvlSixUnitMinOrder hn : ℂ) / 2 - (11 / 2) * lvlSixUnitPhaseCount n 6 +
        (5 / 2) * lvlSixUnitPhaseCount n 2 + (7 / 2) * lvlSixUnitPhaseCount n 3 := by
  have hS : finiteCuspIndices = {1, 2, 3} := by decide
  rw [hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [lvlSixUnitFiniteOrder, show lvlSixCuspWidth (0 : Fin 4) = 1 from rfl, show lvlSixCuspWidth (1 : Fin 4) = 6 from rfl, show lvlSixCuspWidth (2 : Fin 4) = 2 from rfl, show lvlSixCuspWidth (3 : Fin 4) = 3 from rfl, show lvlSixOrdinaryCuspConstant (0 : Fin 4) = (0 : ℂ) from rfl, show lvlSixOrdinaryCuspConstant (1 : Fin 4) = (11/2 : ℂ) from rfl, show lvlSixOrdinaryCuspConstant (2 : Fin 4) = (-5/2 : ℂ) from rfl, show lvlSixOrdinaryCuspConstant (3 : Fin 4) = (-7/2 : ℂ) from rfl]
  ring
theorem lvlSixUnitFixedOrbit_sum_value {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    letI := finite_lvlSixUnitFixedOrbit n
    letI : Fintype (LvlSixUnitFixedOrbit n) := Fintype.ofFinite _
    (∑ Q : LvlSixUnitFixedOrbit n, lvlSixUnitFixedOrbitValue Q) =
      (lvlSixUnitPhaseCount n 1 : ℂ) - 5 * lvlSixUnitPhaseCount n 2 -
        7 * lvlSixUnitPhaseCount n 3 + 11 * lvlSixUnitPhaseCount n 6 +
        lvlSixUnitAdjacentCount n := by
  classical
  let := finite_lvlSixUnitFixedOrbit n
  let : Fintype (LvlSixUnitFixedOrbit n) := Fintype.ofFinite _
  have hp : (lvlSixUnitPoleOrder hn : ℂ) + (lvlSixUnitMinOrder hn : ℂ) =
      2 * lvlSixUnitPhaseCount n 1 + lvlSixUnitPhaseCount n 2 +
        lvlSixUnitPhaseCount n 3 + lvlSixUnitPhaseCount n 6 := by
    exact_mod_cast lvlSixUnitPoleOrder_add_blockMin hn
  have h := lvlSixUnitInfinityLinear_eq_nextCoeff hn h6
  rw [lvlSixUnitInfinityLinear_eq_counts, nextCoeff_lvlSixUnitInteriorPolynomial,
    finite_cusp_weighted_order] at h
  linear_combination h + hp / 2
end NewmanParity
end P73

section P74
open UpperHalfPlane ModularGroup
open scoped MatrixGroups BigOperators
namespace NewmanParity
def orientationOne : LvlSixSplitOrientation := ⟨1, Or.inl rfl⟩
def orientationTwo : LvlSixSplitOrientation := ⟨7, Or.inr (Or.inr (Or.inl rfl))⟩
def orientationThree : LvlSixSplitOrientation := ⟨5, Or.inr (Or.inl rfl)⟩
def orientationSix : LvlSixSplitOrientation := ⟨11, Or.inr (Or.inr (Or.inr rfl))⟩
def orientationByIndex : Fin 4 → LvlSixSplitOrientation :=
  ![orientationOne, orientationTwo, orientationThree, orientationSix]
noncomputable def orientationEquiv : Fin 4 ≃ LvlSixSplitOrientation := by
  refine Equiv.ofBijective orientationByIndex ⟨?_, ?_⟩
  · decide
  · rintro ⟨β, hβ⟩
    rcases hβ with (h | h | h | h) <;> subst β
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
noncomputable def orbitEquivExtended {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (β : LvlSixSplitOrientation) : LvlSixOrientedCMOrbit hd β.val ≃ LvlSixCMOrbit hd :=
  Equiv.ofBijective _ (lvlSixOrientedCMOrbit_toExtended_bijective hd hD β.val β.property)
theorem orbitEquivExtended_apply_mk {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (β : LvlSixSplitOrientation) (Q : LvlSixOrientedCMForm d β.val) :
    orbitEquivExtended hd hD β ⟦Q⟧ = ⟦Q.val⟧ := rfl
def translationT : CongruenceSubgroup.Gamma0 6 := gammaSixOfDvd T (by simp)
def orientationFormTwo {d : ℕ} (hd : 0 < d)
    (Q : LvlSixOrientedCMForm d 1) : LvlSixOrientedCMForm d orientationTwo.val :=
  ⟨Q.val.atkinLehnerTwo hd, by
    rw [LvlSixCMForm.orientation_atkinLehnerTwo, Q.property, mul_one]; rfl⟩
def orientationFormThree {d : ℕ} (hd : 0 < d)
    (Q : LvlSixOrientedCMForm d 1) : LvlSixOrientedCMForm d orientationThree.val :=
  ⟨Q.val.atkinLehnerThree hd, by
    rw [LvlSixCMForm.orientation_atkinLehnerThree, Q.property, mul_one]; rfl⟩
def orientationFormSix {d : ℕ} (hd : 0 < d)
    (Q : LvlSixOrientedCMForm d 1) : LvlSixOrientedCMForm d orientationSix.val :=
  ⟨((Q.val.gammaTransform hd translationT).atkinLehnerThree hd).atkinLehnerTwo hd, by
    rw [LvlSixCMForm.orientation_atkinLehnerTwo, LvlSixCMForm.orientation_atkinLehnerThree,
      LvlSixCMForm.orientation_gammaTransform, Q.property, mul_one]
    decide⟩
theorem orientationFormSix_point {d : ℕ} (hd : 0 < d)
    (Q : LvlSixOrientedCMForm d 1) :
    (orientationFormSix hd Q).val.point hd = lvlSixFricke (Q.val.point hd) := by
  rw [orientationFormSix, LvlSixCMForm.point_atkinLehnerTwo,
    LvlSixCMForm.point_atkinLehnerThree, LvlSixCMForm.point_gammaTransform,
    lvlSixFricke_eq_atkinLehner_comp]
  rfl
theorem forms_eq_extended_atkin {d : ℕ} (hd : 0 < d) (b : Bool) {Q R : LvlSixCMForm d}
    (h : R.point hd = lvlSixAtkinPerm b (Q.point hd)) :
    (Quotient.mk (lvlSixCMOrbitRel hd) R : LvlSixCMOrbit hd) = ⟦Q⟧ :=
  Quotient.sound ((lvlSixCMOrbitRel_iff hd R Q).mpr
    ⟨⟨lvlSixAtkinPerm b, lvlSixAtkinPerm_mem b⟩, h.symm⟩)
theorem forms_eq_extended_fricke {d : ℕ} (hd : 0 < d) {Q R : LvlSixCMForm d}
    (h : R.point hd = lvlSixFricke (Q.point hd)) :
    (Quotient.mk (lvlSixCMOrbitRel hd) R : LvlSixCMOrbit hd) = ⟦Q⟧ := by
  let a := lvlSixAtkinPerm false * lvlSixAtkinPerm true * lvlSixGammaPerm translationT
  have ha : a ∈ lvlSixProjectiveGroup := lvlSixProjectiveGroup.mul_mem
    (lvlSixProjectiveGroup.mul_mem (lvlSixAtkinPerm_mem false) (lvlSixAtkinPerm_mem true))
    (lvlSixGammaPerm_mem translationT)
  apply Quotient.sound ((lvlSixCMOrbitRel_iff hd R Q).mpr ⟨⟨a, ha⟩, ?_⟩)
  rw [h, lvlSixFricke_eq_atkinLehner_comp]
  simp only [a, Equiv.Perm.mul_apply, lvlSixAtkinPerm_false_apply,
    lvlSixAtkinPerm_true_apply, lvlSixGammaPerm_apply]
  rfl
set_option maxHeartbeats 2000000 in
theorem sum_oriented_lifts_X {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (q : LvlSixCMOrbit hd) :
    (∑ β : LvlSixSplitOrientation, lvlSixOrientedCMOrbitX hd β.val
      ((orbitEquivExtended hd hD β).symm q)) = lvlSixCMOrbitJ hd q := by
  obtain ⟨u, rfl⟩ := (orbitEquivExtended hd hD orientationOne).surjective q
  refine Quotient.inductionOn u ?_
  intro Q
  rw [orbitEquivExtended_apply_mk, lvlSixCMOrbitJ_mk]
  let X (β : LvlSixSplitOrientation) :=
    lvlSixOrientedCMOrbitX hd β.val ((orbitEquivExtended hd hD β).symm ⟦Q.val⟧)
  have hX (β : LvlSixSplitOrientation) (R : LvlSixOrientedCMForm d β.val)
      (hr : (Quotient.mk (lvlSixCMOrbitRel hd) R.val : LvlSixCMOrbit hd) = ⟦Q.val⟧) :
      X β = lvlSixOrdinaryX (R.val.point hd) := by
    unfold X
    rw [← hr, ← orbitEquivExtended_apply_mk hd hD β R]
    exact (congrArg (lvlSixOrientedCMOrbitX hd β.val)
      ((orbitEquivExtended hd hD β).symm_apply_apply
        (Quotient.mk (lvlSixOrientedCMOrbitRel hd β.val) R))).trans
        (lvlSixOrientedCMOrbitX_mk hd β.val R)
  have ha := hX orientationOne Q rfl
  have hb := hX orientationTwo (orientationFormTwo hd Q) (forms_eq_extended_atkin hd false
    (Q := Q.val) (R := (orientationFormTwo hd Q).val) (by
      change (Q.val.atkinLehnerTwo hd).point hd = _
      rw [LvlSixCMForm.point_atkinLehnerTwo, lvlSixAtkinPerm_false_apply]))
  have hc := hX orientationThree (orientationFormThree hd Q) (forms_eq_extended_atkin hd true
    (Q := Q.val) (R := (orientationFormThree hd Q).val) (by
      change (Q.val.atkinLehnerThree hd).point hd = _
      rw [LvlSixCMForm.point_atkinLehnerThree, lvlSixAtkinPerm_true_apply]))
  have he := hX orientationSix (orientationFormSix hd Q)
    (forms_eq_extended_fricke hd (orientationFormSix_point hd Q))
  change (∑ β : LvlSixSplitOrientation, X β) = _
  rw [← Fintype.sum_equiv orientationEquiv (X ∘ orientationByIndex) X (fun i ↦ rfl),
    Fin.sum_univ_four]
  change X orientationOne + X orientationTwo + X orientationThree + X orientationSix = _
  rw [ha, hb, hc, he]
  change lvlSixOrdinaryX (Q.val.point hd) +
    lvlSixOrdinaryX ((Q.val.atkinLehnerTwo hd).point hd) +
    lvlSixOrdinaryX ((Q.val.atkinLehnerThree hd).point hd) +
    lvlSixOrdinaryX ((orientationFormSix hd Q).val.point hd) = _
  erw [orientationFormSix_point hd Q, LvlSixCMForm.point_atkinLehnerTwo,
    LvlSixCMForm.point_atkinLehnerThree]
  exact lvlSixOrdinaryX_trace _
theorem sum_oriented_orbit_X_eq_trace {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    [(β : LvlSixSplitOrientation) → Fintype (LvlSixOrientedCMOrbit hd β.val)] :
    (∑ β : LvlSixSplitOrientation, ∑ Q : LvlSixOrientedCMOrbit hd β.val,
      lvlSixOrientedCMOrbitX hd β.val Q) = lvlSixOrientedWeightedTrace hd 1 id := by
  let := finite_lvlSixCMOrbit hd
  let : Fintype (LvlSixCMOrbit hd) := Fintype.ofFinite _
  rw [lvlSixOrientedWeightedTrace_eq_extended hd hD 1 (Or.inl rfl)]
  unfold lvlSixWeightedTrace
  calc
    _ = ∑ β : LvlSixSplitOrientation, ∑ Q : LvlSixCMOrbit hd,
        lvlSixOrientedCMOrbitX hd β.val ((orbitEquivExtended hd hD β).symm Q) := by
      apply Fintype.sum_congr
      intro β
      exact Fintype.sum_equiv (orbitEquivExtended hd hD β) _ _
        (fun Q ↦ congrArg (lvlSixOrientedCMOrbitX hd β.val) (Equiv.symm_apply_apply _ _).symm)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro Q _
      rw [sum_oriented_lifts_X hd hD]
      have hc : lvlSixCMOrbitStabilizerCard hd Q = 1 := by
        refine Quotient.inductionOn Q ?_
        exact card_lvlSixCMStabilizer_split hd hD
      rw [hc, Nat.cast_one, div_one, id_eq]
theorem lvlSixUnitFixedOrbit_sum_eq_weightedTrace {n : ℕ} (h6 : 6 ∣ n) :
    letI : Finite (LvlSixUnitTraceIndex n) := finite_lvlSixUnitTraceIndex _
    letI : Fintype (LvlSixUnitTraceIndex n) := Fintype.ofFinite _
    letI : Finite (LvlSixUnitFixedOrbit n) := finite_lvlSixUnitFixedOrbit _
    letI : Fintype (LvlSixUnitFixedOrbit n) := Fintype.ofFinite _
    (∑ Q : LvlSixUnitFixedOrbit n, lvlSixUnitFixedOrbitValue Q) =
      ∑ I : LvlSixUnitTraceIndex n, lvlSixOrientedWeightedTrace I.discriminant_pos 1 id := by
  classical
  let : Finite (LvlSixUnitTraceIndex n) := finite_lvlSixUnitTraceIndex _
  let : Fintype (LvlSixUnitTraceIndex n) := Fintype.ofFinite _
  let (I : LvlSixUnitTraceIndex n) (β : LvlSixSplitOrientation) :
      Finite (LvlSixOrientedCMOrbit I.discriminant_pos β.val) :=
    finite_lvlSixOrientedCMOrbit _ _
  let (I : LvlSixUnitTraceIndex n) (β : LvlSixSplitOrientation) :
      Fintype (LvlSixOrientedCMOrbit I.discriminant_pos β.val) := Fintype.ofFinite _
  have hs := Fintype.sum_sigma (fun Q : LvlSixUnitFixedOrbit n ↦ lvlSixUnitFixedOrbitValue Q)
  let G : Fintype (LvlSixUnitFixedOrbit n) := inferInstance
  let F : Fintype (LvlSixUnitFixedOrbit n) := Fintype.ofFinite _
  change (∑ Q ∈ @Finset.univ _ F, lvlSixUnitFixedOrbitValue Q) = _
  rw [show F = G from Subsingleton.elim _ _]
  refine hs.trans ?_
  apply Fintype.sum_congr
  intro I
  rw [Fintype.sum_sigma (fun Q : (β : LvlSixSplitOrientation) ×
    LvlSixOrientedCMOrbit I.discriminant_pos β.val ↦ lvlSixUnitFixedOrbitValue ⟨I, Q⟩)]
  exact sum_oriented_orbit_X_eq_trace I.discriminant_pos (I.split h6)
end NewmanParity
end P74

namespace NewmanParity
open UpperHalfPlane Nat

def canonSet (d : ℕ) (x : ℂ) : Prop :=
  ∃ (a b c : ℤ) (z : ℍ), 0 < a ∧ 6 ∣ a ∧ b^2 - 4*a*c = -(d : ℤ) ∧
    (a : ℂ) * (z : ℂ)^2 + (b : ℂ) * (z : ℂ) + (c : ℂ) = 0 ∧
    x = lvlSixAnalyticJ z

theorem range_cm {d : ℕ} (hd : 0 < d) (x : ℂ) :
    x ∈ Set.range (lvlSixCMOrbitJ hd) ↔ canonSet d x := by
  constructor
  · rintro ⟨Q,rfl⟩
    refine Quotient.inductionOn Q ?_
    intro R
    exact ⟨R.a,R.b,R.c,R.point hd,R.a_pos,R.level,R.disc,R.point_quadratic hd,rfl⟩
  · rintro ⟨a,b,c,z,ha,hl,hdc,hz,rfl⟩
    let Q : LvlSixCMForm d := ⟨⟨a,b,c,ha,hdc⟩,hl⟩
    have h : z = Q.point hd := Q.toPositiveCMForm.eq_point_of_quadratic hd z hz
    exact ⟨Quotient.mk (lvlSixCMOrbitRel hd) Q, congrArg lvlSixAnalyticJ h.symm⟩

theorem j_inj {d : ℕ} (hd : 0 < d) : Function.Injective (lvlSixCMOrbitJ hd) := by
  intro Q R
  refine Quotient.inductionOn₂ Q R ?_
  intro A B h
  exact Quotient.sound ((lvlSixCMOrbitRel_iff hd A B).mpr
    ((lvlSixAnalyticJ_eq_iff_projective _ _).mp h.symm))

theorem trace_image {d : ℕ} (hd : 0 < d) (S : Finset ℂ)
    (hS : ∀ x, x ∈ S ↔ canonSet d x) (f : ℂ → ℂ) :
    letI : Finite (LvlSixCMOrbit hd) := finite_lvlSixCMOrbit hd
    letI : Fintype (LvlSixCMOrbit hd) := Fintype.ofFinite _
    ∑ x ∈ S, f x = ∑ Q : LvlSixCMOrbit hd, f (lvlSixCMOrbitJ hd Q) := by
  classical
  letI : Finite (LvlSixCMOrbit hd) := finite_lvlSixCMOrbit hd
  letI : Fintype (LvlSixCMOrbit hd) := Fintype.ofFinite _
  symm
  apply Finset.sum_bij (fun Q _ => lvlSixCMOrbitJ hd Q)
  · intro Q _
    exact (hS _).mpr ((range_cm hd _).mp ⟨Q,rfl⟩)
  · exact fun _ _ _ _ h => j_inj hd h
  · intro x hx
    obtain ⟨Q,hQ⟩ := (range_cm hd _).mpr ((hS _).mp hx)
    exact ⟨Q,Finset.mem_univ _,hQ⟩
  · intros; rfl

theorem firstCard {d : ℕ} (hd : 0 < d) (hr : d ≡ 23 [MOD 24])
    (S : Finset ℂ) (hs : ∀ x, x ∈ S ↔ canonSet d x) :
    lvlSixOrientedWeightedTrace hd 1 id = ∑ x ∈ S, x := by
  classical
  rw [lvlSixOrientedWeightedTrace_eq_extended hd hr 1 (.inl rfl)]
  have hi := trace_image hd S hs id
  refine Eq.trans ?_ hi.symm
  letI : Finite (LvlSixCMOrbit hd) := finite_lvlSixCMOrbit hd
  letI : Fintype (LvlSixCMOrbit hd) := Fintype.ofFinite _
  unfold lvlSixWeightedTrace
  apply Finset.sum_congr rfl
  intro Q _
  have hc : lvlSixCMOrbitStabilizerCard hd Q = 1 := by
    refine Quotient.inductionOn Q ?_
    exact card_lvlSixCMStabilizer_split hd hr
  rw [hc,Nat.cast_one,div_one]

noncomputable def trSet (d : ℕ) : Finset ℂ := by
  classical
  exact if hd : 0 < d then
    letI := finite_lvlSixCMOrbit hd
    (Set.finite_range (lvlSixCMOrbitJ hd)).toFinset else ∅

theorem trSet_spec {d : ℕ} (hd : 0 < d) (x : ℂ) :
    x ∈ trSet d ↔ canonSet d x := by
  classical
  rw [trSet, dif_pos hd, Set.Finite.mem_toFinset, range_cm hd]

theorem first_trace_sum (m : ℕ) (hm : 0 < m) :
    letI : Finite (LvlSixUnitTraceIndex (6*m)) := finite_lvlSixUnitTraceIndex _
    letI : Fintype (LvlSixUnitTraceIndex (6*m)) := Fintype.ofFinite _
    ∃ k : ℤ, (∑ i : LvlSixUnitTraceIndex (6*m), ∑ x ∈ trSet i.discriminant, x) =
      4 * (k : ℂ) + lvlSixUnitAdjacentCount (6*m) := by
  classical
  have h6 : 6 ∣ 6*m := dvd_mul_right _ _
  letI : Finite (LvlSixUnitTraceIndex (6*m)) := finite_lvlSixUnitTraceIndex _
  letI : Fintype (LvlSixUnitTraceIndex (6*m)) := Fintype.ofFinite _
  letI := finite_lvlSixUnitFixedOrbit (6*m)
  letI : Fintype (LvlSixUnitFixedOrbit (6*m)) := Fintype.ofFinite _
  have h := (lvlSixUnitFixedOrbit_sum_eq_weightedTrace h6).symm.trans
    (lvlSixUnitFixedOrbit_sum_value (by positivity) h6)
  simp_rw [fun i : LvlSixUnitTraceIndex (6*m) =>
    firstCard i.discriminant_pos (i.split h6) _ (trSet_spec i.discriminant_pos)] at h
  have hh := congrArg (Int.castRingHom ℂ) (lvlSixUnitPhaseCount_signed_eq_divisorSums hm)
  simp only [map_sub,map_add,map_mul,map_ofNat,map_natCast,Int.coe_castRingHom] at hh
  refine ⟨-7*lvlSixDivisorSumAt 1 m + 10*lvlSixDivisorSumAt 2 m +
     3*lvlSixDivisorSumAt 3 m + 6*lvlSixDivisorSumAt 6 m,?_⟩
  rw [h]
  push_cast at *
  linear_combination -hh
end NewmanParity

open Nat
namespace NewmanParity
private abbrev boundedPartitions (n k : ℕ) : Finset (Nat.Partition n) :=
  Nat.Partition.restricted n (· ≤ k)
private theorem mem_boundedPartitions {n k : ℕ} {p : Nat.Partition n} :
    p ∈ boundedPartitions n k ↔ ∀ a ∈ p.parts, a ≤ k := by
  simp [Nat.Partition.restricted]
private theorem boundedPartitions_eq_univ {n k : ℕ} (h : n ≤ k) :
    boundedPartitions n k = Finset.univ := by
  ext p
  simp only [mem_boundedPartitions, Finset.mem_univ, iff_true]
  exact fun _ ha => (Nat.Partition.le_of_mem_parts ha).trans h
private theorem card_boundedPartitions_zero (n : ℕ) :
    (boundedPartitions n 0).card = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [boundedPartitions_eq_univ (Nat.le_refl 0)]
  | succ n =>
    have h : boundedPartitions (n + 1) 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hz : p.parts = 0 := Multiset.eq_zero_of_forall_notMem fun _ ha =>
        (Nat.not_lt_of_ge (mem_boundedPartitions.mp hp _ ha)) (p.parts_pos ha)
      simpa [hz] using p.parts_sum
    simp [h]
private theorem card_filter_contains_max {n k : ℕ} (h : k + 1 ≤ n) :
    ((boundedPartitions n (k + 1)).filter (fun p => k + 1 ∈ p.parts)).card =
      (boundedPartitions (n - (k + 1)) (k + 1)).card := by
  let e := Nat.Partition.partitionWithPartEquiv (Nat.succ_pos k) h
  let i (p : Nat.Partition n)
      (hp : p ∈ (boundedPartitions n (k + 1)).filter (fun p => k + 1 ∈ p.parts)) :=
    e ⟨p, (Finset.mem_filter.mp hp).2⟩
  apply Finset.card_bij i
  · intro p hp
    apply mem_boundedPartitions.mpr
    intro a ha
    have ha' : a ∈ p.parts.erase (k + 1) := by
      simpa only [i, e, Nat.Partition.partitionWithPartEquiv_apply_parts] using ha
    exact mem_boundedPartitions.mp (Finset.mem_filter.mp hp).1 a
      (Multiset.erase_subset _ _ ha')
  · intro p hp q hq heq
    exact congrArg Subtype.val (e.injective heq)
  · intro q hq
    have hs : (e.symm q).1 ∈ (boundedPartitions n (k + 1)).filter (fun p => k + 1 ∈ p.parts) := by
      apply Finset.mem_filter.mpr
      refine ⟨mem_boundedPartitions.mpr ?_, (e.symm q).2⟩
      intro a ha
      have ha' : a ∈ (k + 1) ::ₘ q.parts := by
        simpa only [e, Nat.Partition.partitionWithPartEquiv_symm_apply_parts] using ha
      rcases Multiset.mem_cons.mp ha' with rfl | ha'
      · exact le_rfl
      · exact mem_boundedPartitions.mp hq a ha'
    exact ⟨(e.symm q).1, hs, e.apply_symm_apply q⟩
private theorem card_boundedPartitions_succ (n k : ℕ) :
    (boundedPartitions n (k + 1)).card = (boundedPartitions n k).card +
      if k + 1 ≤ n then (boundedPartitions (n - (k + 1)) (k + 1)).card else 0 := by
  by_cases h : k + 1 ≤ n
  · rw [if_pos h, ← card_filter_contains_max h]
    have hs : (boundedPartitions n (k + 1)).filter (fun p => k + 1 ∉ p.parts) =
        boundedPartitions n k := by
      ext p
      simp only [Finset.mem_filter, mem_boundedPartitions]
      constructor
      · rintro ⟨hp, hnot⟩ a ha
        have hne : a ≠ k + 1 := fun heq => hnot (heq ▸ ha)
        exact Nat.le_of_lt_succ (lt_of_le_of_ne (hp a ha) hne)
      · intro hp
        exact ⟨fun _ ha => (hp _ ha).trans (Nat.le_succ k), fun ha =>
          (Nat.not_succ_le_self k) (hp _ ha)⟩
    rw [← hs]
    exact (Finset.card_filter_add_card_filter_not (s := boundedPartitions n (k + 1))
      (fun p => k + 1 ∈ p.parts)).symm.trans (Nat.add_comm _ _)
  · have hk : n ≤ k := by omega
    simp [h, boundedPartitions_eq_univ hk, boundedPartitions_eq_univ (hk.trans (Nat.le_succ k))]
def partitionCountUpTo (k n : ℕ) : ℕ :=
  match k with
  | 0 => if n = 0 then 1 else 0
  | k + 1 => partitionCountUpTo k n +
      if k + 1 ≤ n then partitionCountUpTo (k + 1) (n - (k + 1)) else 0
termination_by (n, k)
theorem partitionCountUpTo_zero (n : ℕ) :
    partitionCountUpTo 0 n = if n = 0 then 1 else 0 := by
  rw [partitionCountUpTo]
theorem partitionCountUpTo_succ (k n : ℕ) :
    partitionCountUpTo (k + 1) n = partitionCountUpTo k n +
      if k + 1 ≤ n then partitionCountUpTo (k + 1) (n - (k + 1)) else 0 := by
  rw [partitionCountUpTo]
private theorem partitionCountUpTo_eq_card (k n : ℕ) :
    partitionCountUpTo k n = (boundedPartitions n k).card := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    induction k with
    | zero => rw [partitionCountUpTo, card_boundedPartitions_zero]
    | succ k hk =>
      rw [partitionCountUpTo, card_boundedPartitions_succ, hk]
      split
      · rename_i h
        rw [ih _ (by omega)]
      · rfl
theorem partitionCountUpTo_eq_partitionNumber_of_le {k n : ℕ} (h : n ≤ k) :
    partitionCountUpTo k n = partitionNumber n := by
  rw [partitionCountUpTo_eq_card, boundedPartitions_eq_univ h]
  exact Finset.card_univ
theorem partitionCountUpTo_self (n : ℕ) : partitionCountUpTo n n = partitionNumber n :=
  partitionCountUpTo_eq_partitionNumber_of_le le_rfl

end NewmanParity
namespace NewmanParity
open PowerSeries
open scoped PowerSeries.WithPiTopology
noncomputable def partitionSeries (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun n => (partitionNumber n : R)
@[simp] theorem coeff_partitionSeries (R : Type*) [CommRing R] (n : ℕ) :
    (partitionSeries R).coeff n = (partitionNumber n : R) := coeff_mk _ _
private def partitionSeriesUpTo (R : Type*) [CommRing R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => (partitionCountUpTo k n : R)
private theorem one_sub_X_pow_mul_partitionSeriesUpTo (R : Type*) [CommRing R] (k : ℕ) :
    (1 - X ^ (k + 1)) * partitionSeriesUpTo R (k + 1) = partitionSeriesUpTo R k := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  by_cases h : k + 1 ≤ n
  · simp only [h, ite_true, partitionSeriesUpTo, coeff_mk]
    conv_lhs => lhs; rw [partitionCountUpTo_succ k n]
    simp [h]
  · simp only [h, ite_false, partitionSeriesUpTo, coeff_mk, sub_zero]
    conv_lhs => rw [partitionCountUpTo_succ k n]
    simp [h]
private theorem prod_mul_partitionSeriesUpTo (R : Type*) [CommRing R] (k : ℕ) :
    (∏ i ∈ Finset.range k, (1 - X ^ (i + 1))) * partitionSeriesUpTo R k = 1 := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, one_mul]
    ext n
    cases n <;> simp [partitionSeriesUpTo, partitionCountUpTo_zero]
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc, one_sub_X_pow_mul_partitionSeriesUpTo, ih]
theorem pentagonalSeries_mul_partitionSeries (R : Type*) [CommRing R] :
    pentagonalSeries R * partitionSeries R = 1 := by
  let : TopologicalSpace R := ⊥
  let : DiscreteTopology R := ⟨rfl⟩
  have hprod : Filter.Tendsto
      (fun k => ∏ i ∈ Finset.range k, (1 - X ^ (i + 1) : PowerSeries R))
      Filter.atTop (nhds (pentagonalSeries R)) :=
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R).comp Filter.tendsto_finset_range
  have hpart : Filter.Tendsto (partitionSeriesUpTo R) Filter.atTop (nhds (partitionSeries R)) := by
    rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [Filter.eventually_ge_atTop n] with k hk
    simp [partitionSeriesUpTo, partitionCountUpTo_eq_partitionNumber_of_le hk]
  have h := hprod.mul hpart
  simp only [prod_mul_partitionSeriesUpTo] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
end NewmanParity

namespace NewmanParity
open Nat Finset

theorem psq (k : ℤ) : (6*k-1)^2 = 24*(pentagonal k : ℤ)+1 := by
  linear_combination -12 * two_mul_natCast_pentagonal k

theorem back {m : ℕ} {r : ℤ} (h : r^2 = 24*(m : ℤ)+1) :
    m ∈ Set.range pentagonal := by
  have e : (r : ZMod 6)^2 = 1 := by
    have e' := congrArg (Int.castRingHom (ZMod 6)) h
    simpa [show (24 : ZMod 6) = 0 by decide] using e'
  have he : ∀ a : ZMod 6, a^2 = 1 → a = 1 ∨ a = -1 := by decide
  rcases he _ e with a|a
  · obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (r-1) 6).mp (by simp [a])
    refine ⟨-k, ?_⟩
    have t := psq (-k)
    rw [show 6*(-k)-1 = -r by omega, neg_sq,h] at t
    omega
  · obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (r+1) 6).mp (by simp [a])
    refine ⟨k, ?_⟩
    have t := psq k
    rw [show 6*k-1 = r by omega, h] at t
    omega

theorem adj_formula (m : ℕ) (hm : 0 < m) :
    letI := Classical.propDecidable (m ∈ Set.range pentagonal)
    lvlSixUnitAdjacentCount (6*m) = if m ∈ Set.range pentagonal then 2 else 0 := by
  classical
  let A := (lvlSixUnitBlockPairs (6*m) 1).filter fun ad ↦
    ad.1 + 1 = ad.2 ∨ ad.2 + 1 = ad.1
  change A.card = _
  have mem (x y : ℕ) : (x,y) ∈ A ↔ x*y = 6*m ∧ (x+1=y ∨ y+1=x) := by
    simp only [A, lvlSixUnitBlockPairs, mem_filter, one_dvd,
      true_and]
    constructor
    · exact fun h => ⟨h.1.2.1, h.2⟩
    · rintro ⟨e,h⟩
      have hx := Nat.le_of_dvd (show 0 < 6*m by omega) (show x ∣ 6*m from ⟨y,e.symm⟩)
      have hy := Nat.le_of_dvd (show 0 < 6*m by omega) (show y ∣ 6*m from ⟨x,by rw [mul_comm y, e]⟩)
      have hg : Nat.gcd x y = 1 := by rcases h with rfl|rfl <;> simp
      exact ⟨⟨Finset.mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,e,by simp [hg]⟩,h⟩
  have sq (x y : ℕ) (h : (x,y) ∈ A) : ((x : ℤ)+y)^2 = 24*(m : ℤ)+1 := by
    obtain ⟨e,h⟩ := (mem x y).mp h
    have e' : (x : ℤ)*y = 6*m := by exact_mod_cast e
    rcases h with h|h
    · have : (x : ℤ)+1 = y := by exact_mod_cast h
      rw [← this] at e' ⊢
      linear_combination 4*e'
    · have : (y : ℤ)+1 = x := by exact_mod_cast h
      rw [← this] at e' ⊢
      linear_combination 4*e'
  split_ifs with h
  · obtain ⟨k,hk⟩ := h
    let a := ((6*k-1).natAbs-1)/2
    have hv : (2*(a : ℤ)+1)^2 = 24*(m : ℤ)+1 := by
      have hp := psq k
      rw [hk] at hp
      have ha : 2*(a : ℤ)+1 = 6*k-1 ∨ 2*(a : ℤ)+1 = -(6*k-1) := by dsimp [a]; omega
      rcases ha with ha|ha <;> rw [ha] <;> simpa only [neg_sq] using hp
    have he : a*(a+1) = 6*m := by
      have e : (a : ℤ)*(a+1) = 6*m := by nlinarith only [hv]
      exact_mod_cast e
    have ha : A = {(a,a+1),(a+1,a)} := by
      ext ⟨x,y⟩
      constructor
      · intro hh
        have e := sq x y hh
        have es : (x : ℤ)+y = 2*a+1 := by
          nlinarith only [e,hv,show 0 ≤ (x : ℤ)+y by positivity,show 0 < 2*(a : ℤ)+1 by positivity]
        have := ((mem x y).mp hh).2
        simp only [mem_insert,mem_singleton,Prod.mk.injEq]
        omega
      · rw [mem]
        simp only [mem_insert,mem_singleton,Prod.mk.injEq]
        rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [he,mul_comm (a+1) a]
    rw [ha]
    simp
  · apply Finset.card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ hxy
    exact h (back (sq x y hxy))

def idx {m : ℕ} (i : LvlSixUnitTraceIndex (6*m)) : ℕ := ((i.val^2-1)/24).toNat
theorem idx_spec {m : ℕ} (i : LvlSixUnitTraceIndex (6*m)) :
    i.val^2 = 24*(idx i : ℤ)+1 ∧ idx i < m ∧ i.discriminant = 24*(m-idx i)-1 := by
  have hi := i.discriminant_eq
  have hs := i.split (dvd_mul_right _ m)
  have hh := i.discriminant_pos
  unfold Nat.ModEq at hs
  have hz := sq_nonneg i.val
  dsimp [idx]
  omega

theorem two_signs {m : ℕ} (j : ℕ) (hj : j < m) :
    letI := finite_lvlSixUnitTraceIndex (6*m)
    letI := Fintype.ofFinite (LvlSixUnitTraceIndex (6*m))
    letI := Classical.propDecidable (j ∈ Set.range pentagonal)
    (univ.filter fun i : LvlSixUnitTraceIndex (6*m) => idx i = j).card =
      if j ∈ Set.range pentagonal then 2 else 0 := by
  classical
  letI := finite_lvlSixUnitTraceIndex (6*m)
  letI := Fintype.ofFinite (LvlSixUnitTraceIndex (6*m))
  split_ifs with h
  · obtain ⟨k,hk⟩ := h
    have hp := psq k
    rw [hk] at hp
    let a : LvlSixUnitTraceIndex (6*m) := ⟨6*k-1,by omega,by simp [show (6:ZMod 6)=0 by decide]⟩
    let b : LvlSixUnitTraceIndex (6*m) := ⟨-(6*k-1),by rw [neg_sq]; omega,by simp [show (6:ZMod 6)=0 by decide]⟩
    have hn : a ≠ b := by
      intro h
      have : 6*k-1 = -(6*k-1) := congrArg Subtype.val h
      omega
    have he : (univ.filter fun i : LvlSixUnitTraceIndex (6*m) => idx i = j) = {a,b} := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      have e := (idx_spec i).1
      constructor
      · intro h
        rw [h,← hp] at e
        exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).imp Subtype.ext Subtype.ext
      · rintro (rfl|rfl)
        · change (6*k-1)^2 = _ at e; omega
        · change (-(6*k-1))^2 = _ at e; rw [neg_sq] at e; omega
    rw [he]; simp [hn]
  · apply Finset.card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact h ((mem_filter.mp hi).2 ▸ back (idx_spec i).1)

end NewmanParity

namespace NewmanParity
open Nat Finset
open scoped Classical

theorem trace_comb (T : ℕ → ℂ) (m : ℕ) :
    letI := finite_lvlSixUnitTraceIndex (6*m)
    letI := Fintype.ofFinite (LvlSixUnitTraceIndex (6*m))
    ∑ i : LvlSixUnitTraceIndex (6*m), T i.discriminant =
      2 * ∑ j ∈ range m, if j ∈ Set.range pentagonal then T (24*(m-j)-1) else 0 := by
  letI := finite_lvlSixUnitTraceIndex (6*m)
  letI := Fintype.ofFinite (LvlSixUnitTraceIndex (6*m))
  have hm : ∀ i : LvlSixUnitTraceIndex (6*m), i ∈ univ → idx i ∈ range m :=
    fun i _ => mem_range.mpr (idx_spec i).2.1
  rw [← sum_fiberwise_of_maps_to hm (fun i => T i.discriminant), mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [sum_congr rfl (g := fun _ => T (24*(m-j)-1)) (fun i hi =>
      congrArg T ((idx_spec i).2.2.trans (by rw [(mem_filter.mp hi).2]))),
    sum_const, two_signs j (mem_range.mp hj), nsmul_eq_mul]
  split <;> simp

theorem euler_step (m : ℕ) (hm : 0 < m) :
    (∑ i ∈ range m, if i ∈ Set.range pentagonal then
      (partitionNumber (m-i) : ZMod 2) else 0) = if m ∈ Set.range pentagonal then 1 else 0 := by
  have he := congrArg (PowerSeries.coeff m) (pentagonalSeries_mul_partitionSeries (ZMod 2))
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (PowerSeries.pentagonalSeries (ZMod 2)).coeff i *
      (partitionSeries (ZMod 2)).coeff j), Finset.sum_range_succ] at he
  have hc (i : ℕ) : (PowerSeries.pentagonalSeries (ZMod 2)).coeff i =
      if i ∈ Set.range pentagonal then 1 else 0 := by
    split_ifs with h
    · obtain ⟨k,rfl⟩ := h
      have h' := (PowerSeries.coeff_pentagonalSeries_eq_zero_iff (ZMod 2) (n := pentagonal k)).not.mpr
        (not_not.mpr (Set.mem_range_self k))
      exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ h'
    · exact PowerSeries.coeff_pentagonalSeries_eq_zero _ h
  have hp0 : partitionNumber 0 = 1 := Fintype.card_unique
  simp only [hc, coeff_partitionSeries, Nat.sub_self, hp0, Nat.cast_one, mul_one,
    ite_mul, one_mul, zero_mul,PowerSeries.coeff_one,if_neg hm.ne'] at he
  exact CharTwo.add_eq_zero.mp he
end NewmanParity
namespace NewmanParity
open scoped Classical
open Nat Finset

theorem first_mod_two (T : ℕ → ℂ)
    (ht : ∀ m : ℕ, 0 < m →
      letI : Finite (LvlSixUnitTraceIndex (6*m)) := finite_lvlSixUnitTraceIndex _
      letI : Fintype (LvlSixUnitTraceIndex (6*m)) := Fintype.ofFinite _
      ∃ k : ℤ, (∑ i : LvlSixUnitTraceIndex (6*m), T i.discriminant) =
        4 * (k : ℂ) + lvlSixUnitAdjacentCount (6*m))
    (m : ℕ) (hm : 0 < m) :
    ∃ z : ℤ, T (24*m-1) = (z : ℂ) ∧
      (z : ZMod 2) = (partitionNumber m : ZMod 2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    letI : Finite (LvlSixUnitTraceIndex (6*m)) := finite_lvlSixUnitTraceIndex _
    letI : Fintype (LvlSixUnitTraceIndex (6*m)) := Fintype.ofFinite _
    obtain ⟨k,hk⟩ := ht m hm
    rw [trace_comb, adj_formula m hm] at hk
    let I := (range m).erase 0
    have h0 : 0 ∈ Set.range pentagonal := ⟨0,rfl⟩
    rw [← add_sum_erase _ _ (mem_range.mpr hm), if_pos h0, Nat.sub_zero] at hk
    have he := euler_step m hm
    rw [← add_sum_erase _ _ (mem_range.mpr hm), if_pos h0, Nat.sub_zero] at he
    have h (i : ℕ) (hi : i ∈ I) :
        ∃ z : ℤ, T (24*(m-i)-1) = (z : ℂ) ∧
          (z : ZMod 2) = (partitionNumber (m-i) : ZMod 2) := by
      obtain ⟨hi0,hmi⟩ := mem_erase.mp hi
      have := mem_range.mp hmi
      exact ih (m-i) (by omega) (by omega)
    choose! a ha hb using h
    let y : ℤ := ∑ i ∈ I, if i ∈ Set.range pentagonal then a i else 0
    have hC : (y : ℂ) = ∑ i ∈ I, if i ∈ Set.range pentagonal then T (24*(m-i)-1) else 0 := by
      simp only [y,Int.cast_sum,apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero]
      exact sum_congr rfl (fun i hi => by rw [ha i hi])
    have hF : (y : ZMod 2) = ∑ i ∈ I, if i ∈ Set.range pentagonal then
        (partitionNumber (m-i) : ZMod 2) else 0 := by
      simp only [y,Int.cast_sum,apply_ite (Int.cast : ℤ → ZMod 2),Int.cast_zero]
      exact sum_congr rfl (fun i hi => by rw [hb i hi])
    rw [← hC] at hk
    rw [← hF] at he
    refine ⟨2*k + (if m ∈ Set.range pentagonal then 1 else 0) - y, ?_, ?_⟩
    · split_ifs at hk ⊢ <;> push_cast at * <;> linear_combination hk / 2
    · split_ifs at he ⊢ <;>
        simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,Int.cast_zero,
          show (2 : ZMod 2) = 0 by decide,zero_mul,zero_add] <;> exact sub_eq_iff_eq_add.mpr he.symm

end NewmanParity

open Nat UpperHalfPlane NewmanParity

theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1.H1 := by
  refine ⟨trSet,?_⟩
  intro d hd
  have hp : 0 < d := by omega
  refine ⟨trSet_spec hp,?_⟩
  have h := first_mod_two (fun n => ∑ x ∈ trSet n, x) first_trace_sum ((d+1)/24) (by omega)
  rwa [show 24*((d+1)/24) - 1 = d by omega] at h
