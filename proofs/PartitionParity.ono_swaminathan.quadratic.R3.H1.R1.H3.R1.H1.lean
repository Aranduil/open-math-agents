import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1_H3_R1
import Mathlib

/-!
解析坐标部分改编自 AxiomMath/NewmanParity (bf2d976) 的水平三、水平六模函数引理。
对每个 CM 轨道选取中项为 1 模 12、首项被 36 整除的代表元，
用它构造作用在有限集合上的两个置换。
-/

section P0
open UpperHalfPlane
namespace NewmanParity
abbrev newSL (A : Matrix (Fin 2) (Fin 2) ℤ) (h : A.det = 1) : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨A,h⟩
noncomputable def levelThreeAnalyticT (z : ℍ) : ℂ :=
  (ModularForm.eta (z : ℂ) / ModularForm.eta (3 * (z : ℂ))) ^ 12
noncomputable def levelSixAnalyticU (z : ℍ) : ℂ :=
  (ModularForm.eta (z : ℂ) * ModularForm.eta (2 * (z : ℂ)) /
    (ModularForm.eta (3 * (z : ℂ)) * ModularForm.eta (6 * (z : ℂ)))) ^ 4
noncomputable def levelSixAnalyticJ (z : ℍ) : ℂ :=
  levelSixAnalyticU z + 4 + 81 / levelSixAnalyticU z
theorem eta_pos_scale_ne_zero (z : ℍ) (r : ℝ) (hr : 0 < r) :
    ModularForm.eta ((r : ℂ) * (z : ℂ)) ≠ 0 := by
  apply ModularForm.eta_ne_zero
  change 0 < (((r : ℂ) * (z : ℂ))).im
  simpa [Complex.mul_im] using mul_pos hr z.coe_im_pos
theorem levelSixAnalyticU_ne_zero (z : ℍ) : levelSixAnalyticU z ≠ 0 := by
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
      levelSixAnalyticU z ^ 3 := by
  rw [levelThreeAnalyticT, levelSixAnalyticU, ← pow_mul, ← mul_pow, div_mul_div_comm]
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
noncomputable def levelSixRegularAnalyticU (q : ℂ) : ℂ :=
  (etaProductAnalytic q * etaProductAnalytic (q ^ 2) /
    (etaProductAnalytic (q ^ 3) * etaProductAnalytic (q ^ 6))) ^ 4
theorem qParam_mul_levelSixAnalyticU (z : ℍ) :
    let q := Function.Periodic.qParam 1 (z : ℂ)
    q * levelSixAnalyticU z = levelSixRegularAnalyticU q := by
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
  change q * levelSixAnalyticU z = levelSixRegularAnalyticU q
  rw [levelSixAnalyticU, levelSixRegularAnalyticU, h1, h2, h3, h6]
  rw [mul_mul_mul_comm (a 1), mul_mul_mul_comm (a 3), mul_div_mul_comm, mul_pow,
    ← mul_assoc, hmono, one_mul]
theorem qParam_mul_levelSixAnalyticJ (z : ℍ) :
    let q := Function.Periodic.qParam 1 (z : ℂ)
    let A := levelSixRegularAnalyticU q
    q * levelSixAnalyticJ z = A + 4 * q + 81 * q ^ 2 / A := by
  dsimp only
  rw [← qParam_mul_levelSixAnalyticU z, levelSixAnalyticJ]
  have hU := levelSixAnalyticU_ne_zero z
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
theorem levelSixAnalyticU_smul (γ : SL(2, ℤ)) (hγ : (6 : ℤ) ∣ γ 1 0) (z : ℍ) :
    levelSixAnalyticU (γ • z) = levelSixAnalyticU z := by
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
  simp only [levelSixAnalyticU, div_pow, mul_pow, he₁, he₂, he₃, he₆]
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
theorem levelSixAnalyticJ_smul (γ : SL(2, ℤ)) (hγ : (6 : ℤ) ∣ γ 1 0) (z : ℍ) :
    levelSixAnalyticJ (γ • z) = levelSixAnalyticJ z := by
  simp only [levelSixAnalyticJ, levelSixAnalyticU_smul γ hγ z]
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
noncomputable def levelSixAtkinLehnerTwo (z : ℍ) : ℍ :=
  atkinTwoMatrix 0 • scalePoint 2 (by decide) z
noncomputable def levelSixAtkinLehnerThree (z : ℍ) : ℍ :=
  atkinThreeMatrix 0 • scalePoint 3 (by decide) z
@[simp] theorem coe_levelSixAtkinLehnerTwo (z : ℍ) :
    (levelSixAtkinLehnerTwo z : ℂ) = (2 * (z : ℂ) - 1) / (6 * (z : ℂ) - 2) := by
  simp only [levelSixAtkinLehnerTwo, atkinTwoMatrix, Matrix.cons_val_zero, coe_etaSL2_smul,
    coe_scalePoint]
  push_cast
  ring
@[simp] theorem coe_levelSixAtkinLehnerThree (z : ℍ) :
    (levelSixAtkinLehnerThree z : ℂ) = (3 * (z : ℂ) - 2) / (6 * (z : ℂ) - 3) := by
  simp only [levelSixAtkinLehnerThree, atkinThreeMatrix, Matrix.cons_val_zero, coe_etaSL2_smul,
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
      (etaScale i : ℂ) * (levelSixAtkinLehnerTwo z : ℂ) := by
  have hd := atkinTwoDenom_ne_zero z
  have hD : 6 * (z : ℂ) - 2 ≠ 0 := by
    rw [show 6 * (z : ℂ) - 2 = 2 * (3 * (z : ℂ) - 1) by ring]
    exact mul_ne_zero (by norm_num) hd
  fin_cases i <;>
    norm_num only [atkinTwoMatrix, atkinTwoScale, etaScale, Matrix.cons_val_zero',
      Matrix.cons_val_succ', coe_etaSL2_smul, coe_scalePoint, coe_levelSixAtkinLehnerTwo,
      Nat.cast_ofNat, Nat.cast_one, Int.cast_ofNat, Int.cast_one, Int.cast_neg, one_mul]
  all_goals ring_nf at hd hD ⊢
  all_goals field_simp [hd, hD]
  all_goals ring
theorem atkinThree_argument (i : Fin 4) (z : ℍ) :
    ((atkinThreeMatrix i • scalePoint (atkinThreeScale i) (atkinThreeScale_pos i) z : ℍ) : ℂ) =
      (etaScale i : ℂ) * (levelSixAtkinLehnerThree z : ℂ) := by
  have hd := atkinThreeDenom_ne_zero z
  have hD : 6 * (z : ℂ) - 3 ≠ 0 := by
    rw [show 6 * (z : ℂ) - 3 = 3 * (2 * (z : ℂ) - 1) by ring]
    exact mul_ne_zero (by norm_num) hd
  fin_cases i <;>
    norm_num only [atkinThreeMatrix, atkinThreeScale, etaScale, Matrix.cons_val_zero',
      Matrix.cons_val_succ', coe_etaSL2_smul, coe_scalePoint, coe_levelSixAtkinLehnerThree,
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
    η ((etaScale i : ℂ) * (levelSixAtkinLehnerTwo z : ℂ)) ^ 4 =
      etaFourthMultiplier (atkinTwoMatrix i) *
        (atkinTwoDenomFactor i * (3 * (z : ℂ) - 1)) ^ (2 : ℕ) *
        η ((atkinTwoScale i : ℂ) * z) ^ 4 := by
  have h := eta_fourth_transform (atkinTwoMatrix i)
    (scalePoint (atkinTwoScale i) (atkinTwoScale_pos i) z)
  rw [atkinTwo_argument, atkinTwo_denom, coe_scalePoint] at h
  exact h
theorem eta_fourth_atkinThree (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (levelSixAtkinLehnerThree z : ℂ)) ^ 4 =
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
    η ((etaScale i : ℂ) * (levelSixAtkinLehnerTwo z : ℂ)) ^ 12 =
      (atkinTwoDenomFactor i * (3 * (z : ℂ) - 1)) ^ (6 : ℕ) *
        η ((atkinTwoScale i : ℂ) * z) ^ 12 := by
  have hs : etaSign (atkinTwoMatrix i) = 0 := by fin_cases i <;> decide
  have h := congrArg (fun x : ℂ ↦ x ^ (3 : ℕ)) (eta_fourth_atkinTwo i z)
  simpa only [mul_pow, etaFourthMultiplier_pow_three, hs, ZMod.val_zero, pow_zero,
    one_mul, ← pow_mul] using h
theorem eta_twelfth_atkinThree (i : Fin 4) (z : ℍ) :
    η ((etaScale i : ℂ) * (levelSixAtkinLehnerThree z : ℂ)) ^ 12 =
      (-1 : ℂ) ^ (etaSign (atkinThreeMatrix i)).val *
        (atkinThreeDenomFactor i * (2 * (z : ℂ) - 1)) ^ (6 : ℕ) *
        η ((atkinThreeScale i : ℂ) * z) ^ 12 := by
  have h := congrArg (fun x : ℂ ↦ x ^ (3 : ℕ)) (eta_fourth_atkinThree i z)
  simpa only [mul_pow, etaFourthMultiplier_pow_three, ← pow_mul] using h
theorem levelThreeAnalyticT_atkinLehnerTwo (z : ℍ) :
    levelThreeAnalyticT (levelSixAtkinLehnerTwo z) =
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
    levelThreeAnalyticT (levelSixAtkinLehnerThree z) = 3 ^ (6 : ℕ) / levelThreeAnalyticT z := by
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
theorem levelSixAnalyticU_atkinLehnerTwo (z : ℍ) :
    levelSixAnalyticU (levelSixAtkinLehnerTwo z) = levelSixAnalyticU z := by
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
  simp only [levelSixAnalyticU, div_pow, mul_pow]
  rw [h₀, h₁, h₂, h₃]
  calc
    _ = (C * (η z ^ 4 * η (2 * (z : ℂ)) ^ 4)) /
        (C * (η (3 * (z : ℂ)) ^ 4 * η (6 * (z : ℂ)) ^ 4)) := by
      unfold C
      congr 1 <;> ac_rfl
    _ = _ := mul_div_mul_left _ _ hC
theorem levelSixAnalyticU_atkinLehnerThree (z : ℍ) :
    levelSixAnalyticU (levelSixAtkinLehnerThree z) = 81 / levelSixAnalyticU z := by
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
  simp only [levelSixAnalyticU, div_pow, mul_pow]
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
theorem levelSixAnalyticJ_atkinLehnerTwo (z : ℍ) :
    levelSixAnalyticJ (levelSixAtkinLehnerTwo z) = levelSixAnalyticJ z := by
  simp only [levelSixAnalyticJ, levelSixAnalyticU_atkinLehnerTwo]
theorem levelSixAnalyticJ_atkinLehnerThree (z : ℍ) :
    levelSixAnalyticJ (levelSixAtkinLehnerThree z) = levelSixAnalyticJ z := by
  rw [levelSixAnalyticJ, levelSixAnalyticJ, levelSixAnalyticU_atkinLehnerThree]
  have hU := levelSixAnalyticU_ne_zero z
  field_simp [hU]
  ring
theorem analyticT_mul_double_ne_zero (z : ℍ) : levelThreeAnalyticT z *
    (η (2 * (z : ℂ)) / η (6 * (z : ℂ))) ^ 12 ≠ 0 := by
  rw [levelThreeAnalyticT_mul_double]
  exact pow_ne_zero _ (levelSixAnalyticU_ne_zero z)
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
    levelSixAnalyticU_smul γ hγ, ← levelThreeAnalyticT_mul_double z] at h
theorem levelThreeAnalyticT_double_atkinLehnerTwo (z : ℍ) :
    (η (2 * (levelSixAtkinLehnerTwo z : ℂ)) / η (6 * (levelSixAtkinLehnerTwo z : ℂ))) ^ 12 =
      levelThreeAnalyticT z := by
  apply mul_left_cancel₀ (analyticT_double_ne_zero z)
  have h := levelThreeAnalyticT_mul_double (levelSixAtkinLehnerTwo z)
  rwa [levelSixAnalyticU_atkinLehnerTwo, levelThreeAnalyticT_atkinLehnerTwo,
    ← levelThreeAnalyticT_mul_double z, mul_comm (levelThreeAnalyticT z)] at h
theorem levelThreeAnalyticT_double_atkinLehnerThree (z : ℍ) :
    (η (2 * (levelSixAtkinLehnerThree z : ℂ)) / η (6 * (levelSixAtkinLehnerThree z : ℂ))) ^ 12 =
      3 ^ (6 : ℕ) / (η (2 * (z : ℂ)) / η (6 * (z : ℂ))) ^ 12 := by
  have h := levelThreeAnalyticT_mul_double (levelSixAtkinLehnerThree z)
  rw [levelSixAnalyticU_atkinLehnerThree, levelThreeAnalyticT_atkinLehnerThree,
    div_pow (81 : ℂ), ← levelThreeAnalyticT_mul_double z] at h
  apply mul_left_cancel₀ (div_ne_zero (by norm_num : (3 : ℂ) ^ 6 ≠ 0)
    (levelThreeAnalyticT_ne_zero z))
  rw [h]
  rw [div_mul_div_comm]
  congr 1
  norm_num
noncomputable def levelThreeFricke (z : ℍ) : ℍ := S • scalePoint 3 (by decide) z
theorem scalePoint_levelThreeFricke (z : ℍ) :
    scalePoint 3 (by decide) (levelThreeFricke z) = S • z := by
  apply UpperHalfPlane.ext
  simp only [levelThreeFricke, coe_scalePoint, modular_S_smul, inv_neg, Nat.cast_ofNat]
  field_simp [z.ne_zero]
theorem levelThreeAnalyticT_fricke (z : ℍ) :
    levelThreeAnalyticT (levelThreeFricke z) = (3 : ℂ) ^ 6 / levelThreeAnalyticT z := by
  have hu := eta_twelfth_transform S (scalePoint 3 (by decide) z)
  have hd := eta_twelfth_transform S z
  have hS : etaSign S = 1 := by decide
  simp only [hS, ZMod.val_one, pow_one, denom_S] at hu hd
  have harg : 3 * (levelThreeFricke z : ℂ) = (S • z : ℍ) := by
    simpa only [coe_scalePoint, Nat.cast_ofNat] using
      congrArg UpperHalfPlane.coe (scalePoint_levelThreeFricke z)
  unfold levelThreeAnalyticT
  rw [harg, div_pow, div_pow, levelThreeFricke, hu, hd]
  simp only [coe_scalePoint, Nat.cast_ofNat]
  have h3 := ModularForm.eta_ne_zero (scalePoint 3 (by decide) z).coe_im_pos
  have h1 := ModularForm.eta_ne_zero z.coe_im_pos
  simp only [coe_scalePoint, Nat.cast_ofNat] at h3
  field_simp [z.ne_zero, h3, h1]
noncomputable def levelSixFricke (z : ℍ) : ℍ := S • scalePoint 6 (by decide) z
@[simp] theorem coe_levelSixFricke (z : ℍ) :
    (levelSixFricke z : ℂ) = -((6 : ℂ) * z)⁻¹ := by
  rw [levelSixFricke, modular_S_smul]
  simp only [inv_neg]
  rfl
theorem levelSixFricke_eq_atkinLehner_comp (z : ℍ) :
    levelSixFricke z = levelSixAtkinLehnerTwo (levelSixAtkinLehnerThree (T • z)) := by
  apply UpperHalfPlane.ext
  simp only [coe_levelSixFricke, coe_levelSixAtkinLehnerTwo, coe_levelSixAtkinLehnerThree,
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
noncomputable def levelSixU (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single (-1) 1 *
    ((etaRatio R ^ 4 * ((etaRatio R).expand 2 (by decide)) ^ 4 : PowerSeries R) : LaurentSeries R)
noncomputable def levelThreeT2 (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single (-2) 1 *
    (((etaRatio R).expand 2 (by decide) ^ 12 : PowerSeries R) : LaurentSeries R)
noncomputable def levelSixUInv (R : Type*) [CommRing R] : LaurentSeries R :=
  HahnSeries.single 1 1 *
    ((etaRatioInv R ^ 4 * ((etaRatioInv R).expand 2 (by decide)) ^ 4 : PowerSeries R) :
      LaurentSeries R)
noncomputable def levelSixJ (R : Type*) [CommRing R] : LaurentSeries R :=
  levelSixU R + 4 + 81 * levelSixUInv R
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
@[simp] theorem map_levelSixU (f : R →+* S) :
    mapLaurent f (levelSixU R) = levelSixU S := by
  simp [levelSixU, PowerSeries.map_expand]
@[simp] theorem map_levelSixUInv (f : R →+* S) :
    mapLaurent f (levelSixUInv R) = levelSixUInv S := by
  simp [levelSixUInv, PowerSeries.map_expand]
@[simp] theorem map_levelSixJ (f : R →+* S) :
    mapLaurent f (levelSixJ R) = levelSixJ S := by
  simp only [levelSixJ, map_add, map_mul, map_ofNat, map_levelSixU, map_levelSixUInv]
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
noncomputable def levelSixRegular (R : Type*) [CommRing R] : PowerSeries R :=
  etaRatio R ^ 4 * ((etaRatio R).expand 2 (by decide)) ^ 4 + 4 * X +
    81 * X ^ 2 * (etaRatioInv R ^ 4 * ((etaRatioInv R).expand 2 (by decide)) ^ 4)
@[simp] theorem constantCoeff_levelSixRegular (R : Type*) [CommRing R] :
    (levelSixRegular R).constantCoeff = 1 := by
  simp [levelSixRegular]
@[simp] theorem map_levelSixRegular {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    PowerSeries.map f (levelSixRegular R) = levelSixRegular S := by
  simp only [levelSixRegular, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X,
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
@[simp] theorem coeff_one_levelSixRegular (R : Type*) [CommRing R] :
    (levelSixRegular R).coeff 1 = 0 := by
  have h₂ : ((etaRatio R).expand 2 (by decide)).coeff 1 = 0 := by
    simp [coeff_expand]
  have hlast (B : PowerSeries R) : (81 * X ^ 2 * B).coeff 1 = 0 := by
    rw [mul_assoc, coeff_one_mul, coeff_one_mul (X ^ 2), coeff_one_pow]
    simp
  simp [levelSixRegular, coeff_one_mul, coeff_one_pow, h₂,
    coeff_one_etaRatio, hlast, map_ofNat]
noncomputable def levelSixFaber (R : Type*) [CommRing R] (n : ℕ) : Polynomial R :=
  faberPolynomial (levelSixRegular R) n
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
theorem complexTaylor_etaProductAnalytic : complexTaylor etaProductAnalytic = etaProduct ℂ := by
  simpa using complexTaylor_etaProductAnalytic_pow 1 one_ne_zero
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
theorem levelSixRegularAnalyticU_eq : levelSixRegularAnalyticU = fun q ↦
    etaRatioAnalytic 1 q ^ 4 * etaRatioAnalytic 2 q ^ 4 := by
  funext q
  simp only [levelSixRegularAnalyticU, etaRatioAnalytic, pow_one, Nat.mul_one]
  rw [← div_mul_div_comm, mul_pow]
theorem analyticAt_levelSixRegularAnalyticU :
    AnalyticAt ℂ levelSixRegularAnalyticU 0 := by
  rw [levelSixRegularAnalyticU_eq]
  exact ((analyticAt_etaRatioAnalytic 1 one_ne_zero).fun_pow 4).fun_mul
    ((analyticAt_etaRatioAnalytic 2 (by decide)).fun_pow 4)
theorem levelSixRegularAnalyticU_zero : levelSixRegularAnalyticU 0 = 1 := by
  simp [levelSixRegularAnalyticU, etaProductAnalytic_zero]
theorem complexTaylor_levelSixRegularAnalyticU :
    complexTaylor levelSixRegularAnalyticU =
      etaRatio ℂ ^ 4 * ((etaRatio ℂ).expand 2 (by decide)) ^ 4 := by
  rw [levelSixRegularAnalyticU_eq, complexTaylor_mul
    ((analyticAt_etaRatioAnalytic 1 one_ne_zero).fun_pow 4)
    ((analyticAt_etaRatioAnalytic 2 (by decide)).fun_pow 4),
    complexTaylor_pow (analyticAt_etaRatioAnalytic 1 one_ne_zero),
    complexTaylor_pow (analyticAt_etaRatioAnalytic 2 (by decide)),
    complexTaylor_etaRatioAnalytic 1 one_ne_zero, complexTaylor_etaRatioAnalytic 2 (by decide),
    PowerSeries.expand_one_apply]
noncomputable def levelSixRegularAnalyticJ (q : ℂ) : ℂ :=
  levelSixRegularAnalyticU q + 4 * q + 81 * q ^ 2 / levelSixRegularAnalyticU q
@[simp] theorem levelSixRegularAnalyticJ_zero : levelSixRegularAnalyticJ 0 = 1 := by
  simp [levelSixRegularAnalyticJ, levelSixRegularAnalyticU_zero]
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
theorem tendsto_levelThreeAnalyticT_sum_sub_levelSixAnalyticU :
    Tendsto (fun z : ℍ ↦ levelThreeAnalyticT z +
      (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ (12 : ℕ) -
      levelSixAnalyticU z ^ 2 - 9 * levelSixAnalyticU z) atImInfty (𝓝 0) := by
  let q : ℍ → ℂ := fun z ↦ Function.Periodic.qParam 1 (z : ℂ)
  let U := levelSixRegularAnalyticU
  let T := etaRatioAnalytic 1
  let T₂ := etaRatioAnalytic 2
  let H : ℂ → ℂ := fun r ↦ r * T r ^ 12 + T₂ r ^ 12 - U r ^ 2 - 9 * r * U r
  have hT : AnalyticAt ℂ T 0 := analyticAt_etaRatioAnalytic 1 one_ne_zero
  have hT₂ : AnalyticAt ℂ T₂ 0 := analyticAt_etaRatioAnalytic 2 (by decide)
  have hU : AnalyticAt ℂ U 0 := analyticAt_levelSixRegularAnalyticU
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
      show complexTaylor U = _ from complexTaylor_levelSixRegularAnalyticU,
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
  have h₃ : q z * levelSixAnalyticU z = U (q z) := qParam_mul_levelSixAnalyticU z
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
theorem constant_of_levelSix_cusps (f : ℍ → ℂ) (hf : MDiff f)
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
theorem constant_of_levelThree_cusps (f : ℍ → ℂ) (hf : MDiff f)
    (hΓ : ∀ g : SL(2, ℤ), (3 : ℤ) ∣ g 1 0 → ∀ z : ℍ, f (g • z) = f z)
    (hinfty : IsBoundedAtImInfty f)
    (hzero : IsBoundedAtImInfty (fun z ↦ f (S • z))) :
    ∃ c : ℂ, f = Function.const ℍ c := by
  apply constant_of_levelSix_cusps f hf
    (fun g hg ↦ hΓ g ((by decide : (3 : ℤ) ∣ 6).trans hg))
  intro i
  fin_cases i
  · change IsBoundedAtImInfty (fun z ↦ f ((1 : SL(2, ℤ)) • z))
    simpa only [one_smul] using hinfty
  · exact hzero
  · change IsBoundedAtImInfty (fun z ↦ f (cuspTwoMatrix • z))
    simpa only [hΓ cuspTwoMatrix (by decide)] using hinfty
  · change IsBoundedAtImInfty (fun z ↦ f (cuspThreeMatrix • z))
    have h (z : ℍ) : f (cuspThreeMatrix • z) = f (S • z) := by
      have he := hΓ (cuspThreeMatrix * S⁻¹) (by decide) (S • z)
      rwa [mul_smul, ← mul_smul S⁻¹ S z, inv_mul_cancel, one_smul] at he
    simpa only [h] using hzero
noncomputable def etaSymmetricDifference (z : ℍ) : ℂ :=
  levelThreeAnalyticT z + (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12 -
    levelSixAnalyticU z ^ 2 - 9 * levelSixAnalyticU z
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
  · simp [f, etaSymmetricDifference, levelThreeAnalyticT, levelSixAnalyticU,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz]
theorem etaSymmetricDifference_smul (g : SL(2, ℤ)) (hg : (6 : ℤ) ∣ g 1 0) (z : ℍ) :
    etaSymmetricDifference (g • z) = etaSymmetricDifference z := by
  have h3 : (3 : ℤ) ∣ g 1 0 := (by decide : (3 : ℤ) ∣ 6).trans hg
  simp only [etaSymmetricDifference, levelThreeAnalyticT_smul g h3,
    levelThreeAnalyticT_double_smul g hg, levelSixAnalyticU_smul g hg]
theorem etaSymmetricDifference_atkinLehnerTwo (z : ℍ) :
    etaSymmetricDifference (levelSixAtkinLehnerTwo z) = etaSymmetricDifference z := by
  simp only [etaSymmetricDifference, levelThreeAnalyticT_atkinLehnerTwo,
    levelThreeAnalyticT_double_atkinLehnerTwo, levelSixAnalyticU_atkinLehnerTwo, add_comm]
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
    cuspTwoMatrix • z = levelSixAtkinLehnerTwo (halfScale • z) := by
  apply UpperHalfPlane.ext
  rw [coe_levelSixAtkinLehnerTwo, coe_specialLinearGroup_apply, coe_pos_real_smul]
  norm_num [cuspTwoMatrix, cuspMatrix, halfScale, Complex.real_smul,
    Matrix.SpecialLinearGroup.coe_mk]
  congr 1 <;> ring
theorem cuspThreeMatrix_smul (z : ℍ) :
    cuspThreeMatrix • z = levelSixAtkinLehnerThree (thirdScale • z) := by
  apply UpperHalfPlane.ext
  rw [coe_levelSixAtkinLehnerThree, coe_specialLinearGroup_apply, coe_pos_real_smul]
  norm_num [cuspThreeMatrix, cuspMatrix, thirdScale, Complex.real_smul,
    Matrix.SpecialLinearGroup.coe_mk]
  congr 1 <;> ring
theorem cuspS_smul (z : ℍ) : S • z = levelSixFricke (sixthScale • z) := by
  apply UpperHalfPlane.ext
  rw [coe_levelSixFricke, coe_pos_real_smul, modular_S_smul, Complex.real_smul]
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
    have h := pow_ne_zero 3 (levelSixAnalyticU_ne_zero z)
    rw [← levelThreeAnalyticT_mul_double] at h
    exact (mul_ne_zero_iff.mp h).2
  apply tendsto_inv_of_normalized (g := fun z ↦ Function.Periodic.qParam 1 (z : ℂ) ^ (2 : ℕ))
    hne (fun _ ↦ pow_ne_zero 2 (Complex.exp_ne_zero _))
  · simpa only [zero_pow (Nat.succ_ne_zero 1)] using qParam_tendsto_zero.pow 2
  · simpa only [qParam_sq_mul_doubleLevelThreeAnalyticT] using
      etaRatioAnalytic_tendsto 2 (by decide)
theorem levelSixAnalyticU_inv_tendsto :
    Tendsto (fun z : ℍ ↦ (levelSixAnalyticU z)⁻¹) atImInfty (𝓝 0) := by
  have hz : etaProductAnalytic 0 = 1 := by simp [etaProductAnalytic]
  have h₀ : levelSixRegularAnalyticU 0 = 1 := by simp [levelSixRegularAnalyticU, hz]
  apply tendsto_inv_of_normalized (g := fun z ↦ Function.Periodic.qParam 1 (z : ℂ))
    levelSixAnalyticU_ne_zero (fun _ ↦ Complex.exp_ne_zero _) qParam_tendsto_zero
  have h := analyticAt_levelSixRegularAnalyticU.continuousAt.tendsto.comp qParam_tendsto_zero
  simpa only [Function.comp_def, h₀, qParam_mul_levelSixAnalyticU] using h
theorem etaSymmetricDifference_tendsto_atkinLehnerThree :
    Tendsto (fun z ↦ etaSymmetricDifference (levelSixAtkinLehnerThree z)) atImInfty (𝓝 0) := by
  have h₁ := levelThreeAnalyticT_inv_tendsto.const_mul (3 ^ (6 : ℕ))
  have h₂ := levelThreeAnalyticT_double_inv_tendsto.const_mul (3 ^ (6 : ℕ))
  have hU := levelSixAnalyticU_inv_tendsto.const_mul 81
  have ht := (((h₁.add h₂).sub (hU.pow 2)).sub (hU.const_mul 9))
  simp only [etaSymmetricDifference, levelThreeAnalyticT_atkinLehnerThree,
    levelThreeAnalyticT_double_atkinLehnerThree, levelSixAnalyticU_atkinLehnerThree]
  simpa only [div_eq_mul_inv, mul_zero, add_zero, sub_zero, zero_pow (Nat.succ_ne_zero 1)] using ht
theorem etaSymmetricDifference_cusps
    (h₀ : Tendsto etaSymmetricDifference atImInfty (𝓝 0))
    (h₃ : Tendsto (fun z ↦ etaSymmetricDifference (levelSixAtkinLehnerThree z))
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
    simpa only [cuspS_smul, levelSixFricke_eq_atkinLehner_comp,
      etaSymmetricDifference_atkinLehnerTwo, Function.comp_def, zpow_one] using ht
  · change Tendsto (fun z : ℍ ↦ etaSymmetricDifference (cuspTwoMatrix • z)) _ _
    simpa only [cuspTwoMatrix_smul, etaSymmetricDifference_atkinLehnerTwo, Function.comp_def] using
      h₀.comp (tendsto_pos_real_smul_atImInfty halfScale)
  · change Tendsto (fun z : ℍ ↦ etaSymmetricDifference (cuspThreeMatrix • z)) _ _
    simpa only [cuspThreeMatrix_smul, Function.comp_def] using
      h₃.comp (tendsto_pos_real_smul_atImInfty thirdScale)
theorem levelThreeAnalyticT_sum_double (z : ℍ) :
    levelThreeAnalyticT z + (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12 =
      levelSixAnalyticU z ^ 2 + 9 * levelSixAnalyticU z := by
  have h₀ : Tendsto etaSymmetricDifference atImInfty (𝓝 0) :=
    tendsto_levelThreeAnalyticT_sum_sub_levelSixAnalyticU
  obtain ⟨c, hc⟩ := constant_of_levelSix_cusps etaSymmetricDifference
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
theorem levelSixAnalyticJ_fricke (z : ℍ) : levelSixAnalyticJ (levelSixFricke z) =
    levelSixAnalyticJ z := by
  rw [levelSixFricke_eq_atkinLehner_comp, levelSixAnalyticJ_atkinLehnerTwo,
    levelSixAnalyticJ_atkinLehnerThree]
  exact levelSixAnalyticJ_smul T (by simp) z
def levelSixCuspWidth (i : Fin 4) : ℕ := ![1, 6, 2, 3] i
theorem levelSixCuspWidth_pos (i : Fin 4) : 0 < levelSixCuspWidth i := by
  decide +revert
theorem levelSixCuspWidth_dvd (i : Fin 4) : levelSixCuspWidth i ∣ 6 := by
  decide +revert
theorem levelSixAnalyticJ_cuspRepresentative_width (i : Fin 4) (z : ℍ) :
    levelSixAnalyticJ (cuspRepresentative i • z) =
      levelSixAnalyticJ (inverseCuspWidth (levelSixCuspWidth i)
        (levelSixCuspWidth_pos i) • z) := by
  fin_cases i
  · change levelSixAnalyticJ ((1 : SL(2, ℤ)) • z) =
      levelSixAnalyticJ (inverseCuspWidth 1 (by decide) • z)
    have hz : inverseCuspWidth 1 (by decide) • z = z := by
      apply UpperHalfPlane.ext
      simp [coe_pos_real_smul, inverseCuspWidth]
    rw [one_smul, hz]
  · change levelSixAnalyticJ (S • z) =
      levelSixAnalyticJ (inverseCuspWidth 6 (by decide) • z)
    rw [cuspS_smul, levelSixAnalyticJ_fricke]
    simp [sixthScale, inverseCuspWidth, one_div]
  · change levelSixAnalyticJ (cuspTwoMatrix • z) =
      levelSixAnalyticJ (inverseCuspWidth 2 (by decide) • z)
    rw [cuspTwoMatrix_smul, levelSixAnalyticJ_atkinLehnerTwo]
    simp [halfScale, inverseCuspWidth, one_div]
  · change levelSixAnalyticJ (cuspThreeMatrix • z) =
      levelSixAnalyticJ (inverseCuspWidth 3 (by decide) • z)
    rw [cuspThreeMatrix_smul, levelSixAnalyticJ_atkinLehnerThree]
    simp [thirdScale, inverseCuspWidth, one_div]
theorem levelSixAnalyticJ_cuspRepresentative (i : Fin 4) :
    ∃ w : ℕ, ∃ hw : 0 < w, w ∣ 6 ∧ ∀ z : ℍ,
      levelSixAnalyticJ (cuspRepresentative i • z) =
        levelSixAnalyticJ (inverseCuspWidth w hw • z) :=
  ⟨levelSixCuspWidth i, levelSixCuspWidth_pos i, levelSixCuspWidth_dvd i,
    levelSixAnalyticJ_cuspRepresentative_width i⟩
theorem mdifferentiable_levelSixAnalyticJ : MDiff levelSixAnalyticJ := by
  have hU : MDiff levelSixAnalyticU := by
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
      simp only [Function.comp_apply, levelSixAnalyticU, ofComplex_apply_of_im_pos hz, U]
  exact (hU.add mdifferentiable_const).add (mdifferentiable_const.div hU levelSixAnalyticU_ne_zero)
theorem tendsto_qParam_mul_levelSixAnalyticJ_sub (c : ℂ) :
    Tendsto (fun z : ℍ ↦ Function.Periodic.qParam 1 (z : ℂ) * (levelSixAnalyticJ z - c))
      atImInfty (𝓝 1) := by
  let q (z : ℍ) := Function.Periodic.qParam 1 (z : ℂ)
  let A (z : ℍ) := levelSixRegularAnalyticU (q z)
  have hq : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty one_pos
  have hA₀ : levelSixRegularAnalyticU 0 = 1 := by
    simp [levelSixRegularAnalyticU, etaProductAnalytic]
  have hA : Tendsto A atImInfty (𝓝 1) := by
    simpa only [A, Function.comp_def, hA₀] using
      analyticAt_levelSixRegularAnalyticU.continuousAt.tendsto.comp hq
  have h := ((hA.add (hq.const_mul (4 : ℂ))).add
      (((hq.pow 2).const_mul (81 : ℂ)).div hA one_ne_zero)).sub (hq.mul_const c)
  have hlim : Tendsto (fun z ↦ A z + 4 * q z + 81 * q z ^ (2 : ℕ) / A z - q z * c)
      atImInfty (𝓝 1) := by simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div,
        add_zero, zero_mul, sub_zero, Pi.div_apply] using h
  apply hlim.congr'
  filter_upwards with z
  rw [mul_sub, qParam_mul_levelSixAnalyticJ]
theorem qParam_inverseCuspWidth_translate (w : ℕ) (hw : 0 < w) (j : ℤ) (z : ℍ) :
    Function.Periodic.qParam 1 ((inverseCuspWidth w hw • (T ^ j • z) : ℍ) : ℂ) =
      Function.Periodic.qParam w ((z : ℂ) + (j : ℂ)) := by
  simp only [coe_pos_real_smul, inverseCuspWidth, Complex.real_smul, ofReal_inv, ofReal_natCast,
    modular_T_zpow_smul, coe_vadd, ofReal_intCast, Function.Periodic.qParam, ofReal_one, div_one]
  congr 1
  simp only [div_eq_mul_inv]
  ring
theorem levelSixAnalyticJ_cusp_leading_one (γ : SL(2, ℤ)) :
    ∃ w : ℕ, 0 < w ∧ w ∣ 6 ∧ ∃ j : ℤ, ∀ c : ℂ,
      Tendsto (fun z : ℍ ↦ Function.Periodic.qParam w ((z : ℂ) + (j : ℂ)) *
        (levelSixAnalyticJ (γ • z) - c)) atImInfty (𝓝 1) := by
  obtain ⟨g, i, j, hg, rfl⟩ := cusp_decomposition γ
  obtain ⟨w, hw, hd, he⟩ := levelSixAnalyticJ_cuspRepresentative i
  refine ⟨w, hw, hd, j, fun c ↦ ?_⟩
  let R (z : ℍ) := inverseCuspWidth w hw • (T ^ j • z)
  have hR : Tendsto R atImInfty atImInfty :=
    (tendsto_pos_real_smul_atImInfty (inverseCuspWidth w hw)).comp
      (tendsto_T_zpow_atImInfty j)
  have h := (tendsto_qParam_mul_levelSixAnalyticJ_sub c).comp hR
  apply h.congr'
  filter_upwards with z
  change Function.Periodic.qParam 1 (R z : ℂ) * (levelSixAnalyticJ (R z) - c) = _
  rw [mul_smul, mul_smul, levelSixAnalyticJ_smul g hg, he, ← qParam_inverseCuspWidth_translate w hw]
theorem tendsto_norm_levelSixAnalyticJ_cusp (γ : SL(2, ℤ)) :
    Tendsto (fun z : ℍ ↦ ‖levelSixAnalyticJ (γ • z)‖) atImInfty atTop := by
  obtain ⟨w, hw, _, j, hγ⟩ := levelSixAnalyticJ_cusp_leading_one γ
  let q (z : ℍ) := Function.Periodic.qParam w ((z : ℂ) + (j : ℂ))
  have he : q = (fun z : ℍ ↦ Function.Periodic.qParam w ((T ^ j • z : ℍ) : ℂ)) := by
    funext z
    simp only [q, modular_T_zpow_smul, coe_vadd, Complex.ofReal_intCast, add_comm]
  have hq : Tendsto q atImInfty (𝓝 0) := by
    rw [he]
    exact (qParam_tendsto_atImInfty (by exact_mod_cast hw)).comp (tendsto_T_zpow_atImInfty j)
  have hnorm : Tendsto (fun z : ℍ ↦ ‖q z * levelSixAnalyticJ (γ • z)‖) atImInfty (𝓝 1) := by
    simpa only [q, sub_zero, norm_one] using (hγ 0).norm
  apply tendsto_atTop.2
  intro b
  let M : ℝ := max b 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right b 1)
  have hsmall : ∀ᶠ z : ℍ in atImInfty, ‖q z‖ < 1 / (2 * M) := by
    have hh := hq.norm.eventually_lt tendsto_const_nhds (by
      rw [norm_zero]; positivity : ‖(0 : ℂ)‖ < 1 / (2 * M))
    exact hh
  have hlarge : ∀ᶠ z : ℍ in atImInfty, (1 / 2 : ℝ) < ‖q z * levelSixAnalyticJ (γ • z)‖ :=
    tendsto_const_nhds.eventually_lt hnorm (by norm_num)
  filter_upwards [hsmall, hlarge] with z hs hl
  apply (le_max_left b 1).trans
  by_contra! hn
  have hp : ‖q z‖ * ‖levelSixAnalyticJ (γ • z)‖ ≤ 1 / (2 * M) * M :=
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
structure LevelSixCMForm (d : ℕ) extends PositiveCMForm d where
  level : (6 : ℤ) ∣ a
theorem LevelSixCMForm.ext {d : ℕ} {x y : LevelSixCMForm d} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  rcases x with ⟨⟨_, _, _, _, _⟩, _⟩; rcases y with ⟨⟨_, _, _, _, _⟩, _⟩; simp_all
noncomputable def LevelSixCMForm.point {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) : ℍ :=
  Q.toPositiveCMForm.point hd
theorem LevelSixCMForm.point_toPositiveCMForm {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    Q.point hd = Q.toPositiveCMForm.point hd := by
  unfold point
  rfl
theorem LevelSixCMForm.point_quadratic {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    let z : ℂ := Q.point hd
    (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) = 0 :=
  Q.toPositiveCMForm.point_quadratic hd
theorem LevelSixCMForm.point_injective {d : ℕ} (hd : 0 < d) :
    Function.Injective (LevelSixCMForm.point hd) := by
  intro Q R h
  have he : Q.toPositiveCMForm = R.toPositiveCMForm := PositiveCMForm.point_injective hd h
  cases Q
  cases R
  cases he
  rfl
theorem nonempty_levelSixCMForm_iff (d : ℕ) :
    Nonempty (LevelSixCMForm d) ↔ ∃ b : ℤ, b ^ 2 ≡ -(d : ℤ) [ZMOD 24] := by
  constructor
  · rintro ⟨Q⟩
    obtain ⟨k, hk⟩ := Q.level
    refine ⟨Q.b, Int.modEq_iff_dvd.mpr ⟨-k * Q.c, ?_⟩⟩
    rw [← Q.disc, hk]
    ring
  · rintro ⟨b, hb⟩
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hb
    refine ⟨⟨⟨6, b, -k, by decide, ?_⟩, dvd_rfl⟩⟩
    linarith
noncomputable def levelSixW₂Matrix : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, -1; 6, -2] (by
    norm_num [Matrix.det_fin_two_of])
noncomputable def levelSixW₃Matrix : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![3, -2; 6, -3] (by
    norm_num [Matrix.det_fin_two_of])
theorem levelSixW₂Matrix_smul (z : ℍ) :
    levelSixW₂Matrix • z = levelSixAtkinLehnerTwo z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos, coe_levelSixAtkinLehnerTwo]
  · simp [UpperHalfPlane.num, UpperHalfPlane.denom, levelSixW₂Matrix, sub_eq_add_neg]
  · change 0 < Matrix.det (!![2, -1; 6, -2] : Matrix (Fin 2) (Fin 2) ℝ)
    norm_num [Matrix.det_fin_two_of]
theorem levelSixW₃Matrix_smul (z : ℍ) :
    levelSixW₃Matrix • z = levelSixAtkinLehnerThree z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos, coe_levelSixAtkinLehnerThree]
  · simp [UpperHalfPlane.num, UpperHalfPlane.denom, levelSixW₃Matrix, sub_eq_add_neg]
  · change 0 < Matrix.det (!![3, -2; 6, -3] : Matrix (Fin 2) (Fin 2) ℝ)
    norm_num [Matrix.det_fin_two_of]
noncomputable def levelSixProjectiveGroup : Subgroup (Equiv.Perm ℍ) :=
  Subgroup.closure
    (Set.range (fun γ : CongruenceSubgroup.Gamma0 6 ↦ MulAction.toPerm (γ : SL(2, ℤ))) ∪
      {MulAction.toPerm levelSixW₂Matrix, MulAction.toPerm levelSixW₃Matrix})
theorem levelSixAnalyticJ_invariant {g : Equiv.Perm ℍ} (hg : g ∈ levelSixProjectiveGroup)
    (z : ℍ) : levelSixAnalyticJ (g z) = levelSixAnalyticJ z := by
  let K : Subgroup (Equiv.Perm ℍ) :=
    { carrier := {f | ∀ w : ℍ, levelSixAnalyticJ (f w) = levelSixAnalyticJ w}
      one_mem' := fun _ ↦ rfl
      mul_mem' := by intro f h hf hh w; exact (hf (h w)).trans (hh w)
      inv_mem' := by intro f hf w; simpa using (hf (f⁻¹ w)).symm }
  have h : levelSixProjectiveGroup ≤ K := by
    refine (Subgroup.closure_le K).mpr ?_
    rintro f (hf | hf)
    · obtain ⟨γ, rfl⟩ := hf
      intro w
      exact levelSixAnalyticJ_smul γ
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property)) w
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · intro w
        exact (congrArg levelSixAnalyticJ (levelSixW₂Matrix_smul w)).trans
          (levelSixAnalyticJ_atkinLehnerTwo w)
      · intro w
        exact (congrArg levelSixAnalyticJ (levelSixW₃Matrix_smul w)).trans
          (levelSixAnalyticJ_atkinLehnerThree w)
  exact h hg z
noncomputable def levelSixCMOrbitRel {d : ℕ} (hd : 0 < d) : Setoid (LevelSixCMForm d) :=
  Setoid.comap (LevelSixCMForm.point hd) (MulAction.orbitRel levelSixProjectiveGroup ℍ)
def LevelSixCMOrbit {d : ℕ} (hd : 0 < d) := Quotient (levelSixCMOrbitRel hd)
theorem levelSixCMOrbitRel_iff {d : ℕ} (hd : 0 < d) (Q R : LevelSixCMForm d) :
    levelSixCMOrbitRel hd Q R ↔
      ∃ g : levelSixProjectiveGroup, g.val (R.point hd) = Q.point hd := by
  constructor <;> intro h <;> exact h
noncomputable def levelSixCMOrbitJ {d : ℕ} (hd : 0 < d) : LevelSixCMOrbit hd → ℂ :=
  Quotient.lift (fun Q ↦ levelSixAnalyticJ (Q.point hd)) (by
    intro Q R h
    obtain ⟨g, hg⟩ := h
    exact (congrArg levelSixAnalyticJ hg).symm.trans
      (levelSixAnalyticJ_invariant g.property (R.point hd)))
theorem levelSixCMOrbitJ_mk {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    levelSixCMOrbitJ hd (Quotient.mk (levelSixCMOrbitRel hd) Q) =
      levelSixAnalyticJ (Q.point hd) := by
  unfold levelSixCMOrbitJ
  rfl
noncomputable def levelSixCMStabilizer {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    Subgroup levelSixProjectiveGroup := MulAction.stabilizer levelSixProjectiveGroup (Q.point hd)
theorem mem_levelSixCMStabilizer_iff {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (g : levelSixProjectiveGroup) : g ∈ levelSixCMStabilizer hd Q ↔
      g.val (Q.point hd) = Q.point hd := by
  rw [levelSixCMStabilizer, MulAction.mem_stabilizer_iff]
  rfl
theorem card_levelSixCMStabilizer_eq {d : ℕ} (hd : 0 < d) {Q R : LevelSixCMForm d}
    (h : (levelSixCMOrbitRel hd) Q R) :
    Nat.card (levelSixCMStabilizer hd Q) = Nat.card (levelSixCMStabilizer hd R) := by
  obtain ⟨g, hg⟩ := h
  unfold levelSixCMStabilizer
  rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  let H := MulAction.stabilizer levelSixProjectiveGroup (R.point hd)
  let e := H.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  exact (Nat.card_congr e.toEquiv).symm
theorem gamma0_toPerm_mem (g : CongruenceSubgroup.Gamma0 6) :
    MulAction.toPerm (g : SL(2, ℤ)) ∈ levelSixProjectiveGroup :=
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
theorem finite_levelSixCMOrbit {d : ℕ} (hd : 0 < d) : Finite (LevelSixCMOrbit hd) := by
  have := CongruenceSubgroup.instFiniteIndexGamma0 6
  exact finite_cmPointOrbits_of_contains hd LevelSixCMForm.toPositiveCMForm
    (CongruenceSubgroup.Gamma0 6) levelSixProjectiveGroup gamma0_toPerm_mem
noncomputable def atkinLehnerMatrix (atThree : Bool) : GL (Fin 2) ℝ :=
  if atThree then levelSixW₃Matrix else levelSixW₂Matrix
noncomputable def levelSixAtkinPerm (atThree : Bool) : Equiv.Perm ℍ :=
  MulAction.toPerm (atkinLehnerMatrix atThree)
noncomputable def levelSixGammaPerm : CongruenceSubgroup.Gamma0 6 →* Equiv.Perm ℍ :=
  (MulAction.toPermHom SL(2, ℤ) ℍ).comp (CongruenceSubgroup.Gamma0 6).subtype
theorem levelSixAtkinPerm_sq (p : Bool) : levelSixAtkinPerm p * levelSixAtkinPerm p = 1 := by
  apply Equiv.ext
  intro z
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, levelSixAtkinPerm,
    MulAction.toPerm_apply, ← mul_smul]
  have hW (p : Bool) : 0 < (atkinLehnerMatrix p).det.val := by
    cases p <;> change 0 < Matrix.det (_ : Matrix (Fin 2) (Fin 2) ℝ) <;>
      norm_num [atkinLehnerMatrix, levelSixW₂Matrix, levelSixW₃Matrix, Matrix.det_fin_two_of]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simpa using mul_pos (hW p) (hW p))]
  cases p <;>
    norm_num [UpperHalfPlane.num, UpperHalfPlane.denom, atkinLehnerMatrix, levelSixW₂Matrix,
      levelSixW₃Matrix, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
theorem levelSixAtkinPerm_inv (p : Bool) : (levelSixAtkinPerm p)⁻¹ = levelSixAtkinPerm p :=
  inv_eq_of_mul_eq_one_right (levelSixAtkinPerm_sq p)
theorem levelSixAtkinPerm_mul_gamma0 (p : Bool) (g : CongruenceSubgroup.Gamma0 6) :
    ∃ h : CongruenceSubgroup.Gamma0 6,
      levelSixAtkinPerm p * levelSixGammaPerm g = levelSixGammaPerm h * levelSixAtkinPerm p := by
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
      simp [atkinLehnerMatrix, levelSixW₂Matrix, levelSixW₃Matrix, B, t, hk, a, b, d] <;> ring
  apply Equiv.ext
  intro z
  simp only [Equiv.Perm.mul_apply, levelSixAtkinPerm, levelSixGammaPerm, MonoidHom.comp_apply,
    Subgroup.subtype_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply,
    ModularGroup.sl_moeb, ← mul_smul]
  exact congrArg (fun M : GL (Fin 2) ℝ ↦ M • z) hh
theorem levelSixAtkinPerm_false_apply (z : ℍ) :
    levelSixAtkinPerm false z = levelSixAtkinLehnerTwo z := by
  exact levelSixW₂Matrix_smul z
theorem levelSixAtkinPerm_true_apply (z : ℍ) :
    levelSixAtkinPerm true z = levelSixAtkinLehnerThree z := by
  exact levelSixW₃Matrix_smul z
theorem levelSixGammaPerm_apply (g : CongruenceSubgroup.Gamma0 6) (z : ℍ) :
    levelSixGammaPerm g z = (g : SL(2, ℤ)) • z := by
  rfl
theorem levelSixGammaPerm_eq_toPerm (g : CongruenceSubgroup.Gamma0 6) :
    levelSixGammaPerm g = MulAction.toPerm (g : SL(2, ℤ)) := by
  unfold levelSixGammaPerm
  rfl
theorem levelSixGammaPerm_mem (g : CongruenceSubgroup.Gamma0 6) :
    levelSixGammaPerm g ∈ levelSixProjectiveGroup := by
  exact gamma0_toPerm_mem g
theorem levelSixAtkinPerm_mem (p : Bool) : levelSixAtkinPerm p ∈ levelSixProjectiveGroup := by
  apply Subgroup.subset_closure
  right
  cases p <;> simp [levelSixAtkinPerm, atkinLehnerMatrix]
theorem levelSixProjectiveGroup_le_iff (K : Subgroup (Equiv.Perm ℍ)) :
    levelSixProjectiveGroup ≤ K ↔ (∀ g, levelSixGammaPerm g ∈ K) ∧
      (∀ p, levelSixAtkinPerm p ∈ K) := by
  constructor
  · intro h
    exact ⟨fun g ↦ h (levelSixGammaPerm_mem g), fun p ↦ h (levelSixAtkinPerm_mem p)⟩
  · rintro ⟨hg, hw⟩
    apply (Subgroup.closure_le K).mpr
    rintro f (⟨g, rfl⟩ | hf)
    · exact hg g
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
      rcases hf with rfl | rfl
      · exact hw false
      · exact hw true
theorem levelSixAtkinPerm_comm_mod_gamma0 :
    ∃ g : CongruenceSubgroup.Gamma0 6,
      levelSixAtkinPerm true * levelSixAtkinPerm false =
        levelSixGammaPerm g * (levelSixAtkinPerm false * levelSixAtkinPerm true) := by
  let A : SL(2, ℤ) := NewmanParity.newSL !![5, -1; 6, -1] (by decide)
  let g : CongruenceSubgroup.Gamma0 6 := ⟨A, CongruenceSubgroup.Gamma0_mem.mpr (by decide)⟩
  refine ⟨g, ?_⟩
  have hg : levelSixW₃Matrix * levelSixW₂Matrix =
      (A : GL (Fin 2) ℝ) * (levelSixW₂Matrix * levelSixW₃Matrix) := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        levelSixW₂Matrix, levelSixW₃Matrix, A]
  apply Equiv.ext
  intro z
  simp only [Equiv.Perm.mul_apply, levelSixAtkinPerm, levelSixGammaPerm, MonoidHom.comp_apply,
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
    levelSixProjectiveGroup := ⟨levelSixGammaPerm γ, levelSixGammaPerm_mem γ⟩
noncomputable def levelSixAtkinProjective (b : Bool) : levelSixProjectiveGroup :=
  ⟨levelSixAtkinPerm b, levelSixAtkinPerm_mem b⟩
theorem inverse_smul_cuspTranslate (z : ℍ) :
    ∃ (τ : ℍ) (p : Fin 4 × Fin 6) (g : levelSixProjectiveGroup),
      τ ∈ 𝒟 ∧ z = g.val (cuspTranslate p • τ) := by
  obtain ⟨h, hτ⟩ := exists_smul_mem_fd z
  obtain ⟨p, γ, hγ⟩ := cusp_decomposition_finite h⁻¹
  refine ⟨h • z, p, gammaSixProjective γ, hτ, ?_⟩
  change z = levelSixGammaPerm γ (cuspTranslate p • (h • z))
  rw [levelSixGammaPerm_apply, ← mul_smul, ← hγ, inv_smul_smul]
noncomputable def levelSixTruncatedReps (H : (Fin 4 × Fin 6) → ℝ) : Set ℍ :=
  ⋃ p, (fun τ : ℍ ↦ cuspTranslate p • τ) '' truncatedFundamentalDomain (H p)
theorem isCompact_levelSixTruncatedReps (H : (Fin 4 × Fin 6) → ℝ) :
    IsCompact (levelSixTruncatedReps H) := by
  apply isCompact_iUnion
  intro p
  apply (isCompact_truncatedFundamentalDomain (H p)).image
  change Continuous (fun τ : ℍ ↦ (cuspTranslate p : SL(2, ℝ)) • τ)
  exact continuous_const_smul _
theorem exists_isCompact_levelSix_representatives_of_norm_le (R : ℝ) :
    ∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ‖levelSixAnalyticJ z‖ ≤ R →
      ∃ g : levelSixProjectiveGroup, g.val z ∈ K := by
  classical
  have h (p : Fin 4 × Fin 6) : ∃ H : ℝ, ∀ τ : ℍ, H ≤ τ.im →
      R < ‖levelSixAnalyticJ (cuspTranslate p • τ)‖ := by
    have ht : ∀ᶠ τ : ℍ in atImInfty, R + 1 ≤ ‖levelSixAnalyticJ (cuspTranslate p • τ)‖ :=
      tendsto_atTop.mp (tendsto_norm_levelSixAnalyticJ_cusp (cuspTranslate p)) (R + 1)
    rw [atImInfty, eventually_comap, eventually_atTop] at ht
    obtain ⟨H, hH⟩ := ht
    exact ⟨H, fun τ hτ ↦ (by linarith : R < R + 1).trans_le (hH τ.im hτ τ rfl)⟩
  choose H hH using h
  refine ⟨levelSixTruncatedReps H, isCompact_levelSixTruncatedReps H, fun z hz ↦ ?_⟩
  obtain ⟨τ, p, g, hτ, hzg⟩ := inverse_smul_cuspTranslate z
  refine ⟨g⁻¹, ?_⟩
  have he : (g⁻¹).val z = cuspTranslate p • τ := by
    rw [hzg]
    exact g.val.symm_apply_apply _
  have hbound : τ.im ≤ H p := by
    by_contra! hlarge
    rw [hzg, levelSixAnalyticJ_invariant g.property] at hz
    exact (hH p τ hlarge.le).not_ge hz
  rw [he]
  exact Set.mem_iUnion.mpr ⟨p, τ, ⟨hτ, hbound⟩, rfl⟩
theorem cuspRepresentative_extended (i : Fin 4) :
    ∃ (w : ℕ) (hw : 0 < w) (g : levelSixProjectiveGroup), w ≤ 6 ∧ ∀ τ : ℍ,
      cuspRepresentative i • τ = g.val (inverseCuspWidth w hw • τ) := by
  fin_cases i
  · refine ⟨1, by decide, 1, by decide, fun τ ↦ ?_⟩
    change (1 : SL(2, ℤ)) • τ = inverseCuspWidth 1 (by decide) • τ
    apply UpperHalfPlane.ext
    simp [coe_pos_real_smul, inverseCuspWidth]
  · let t := gammaSixProjective (gammaSixOfDvd T (by simp))
    refine ⟨6, by decide, levelSixAtkinProjective false * levelSixAtkinProjective true * t,
      by decide, fun τ ↦ ?_⟩
    change S • τ = (levelSixAtkinPerm false * levelSixAtkinPerm true * t.val)
      (inverseCuspWidth 6 (by decide) • τ)
    simp only [Equiv.Perm.mul_apply, t, gammaSixProjective, levelSixGammaPerm_apply,
      gammaSixOfDvd, levelSixAtkinPerm_false_apply, levelSixAtkinPerm_true_apply]
    rw [← levelSixFricke_eq_atkinLehner_comp, cuspS_smul]
    simp [inverseCuspWidth, sixthScale, one_div]
  · refine ⟨2, by decide, levelSixAtkinProjective false, by decide, fun τ ↦ ?_⟩
    change cuspTwoMatrix • τ = levelSixAtkinPerm false (inverseCuspWidth 2 (by decide) • τ)
    rw [levelSixAtkinPerm_false_apply, cuspTwoMatrix_smul]
    simp [inverseCuspWidth, halfScale, one_div]
  · refine ⟨3, by decide, levelSixAtkinProjective true, by decide, fun τ ↦ ?_⟩
    change cuspThreeMatrix • τ = levelSixAtkinPerm true (inverseCuspWidth 3 (by decide) • τ)
    rw [levelSixAtkinPerm_true_apply, cuspThreeMatrix_smul]
    simp [inverseCuspWidth, thirdScale, one_div]
theorem exists_levelSix_representative_high_of_norm_gt (Y : ℝ) :
    ∃ R : ℝ, ∀ z : ℍ, R < ‖levelSixAnalyticJ z‖ →
      ∃ g : levelSixProjectiveGroup, Y < (g.val z).im := by
  let H := fun _ : Fin 4 × Fin 6 ↦ 6 * max Y 0
  obtain ⟨R, hR⟩ := (isCompact_levelSixTruncatedReps H).exists_bound_of_continuousOn
    mdifferentiable_levelSixAnalyticJ.continuous.continuousOn
  refine ⟨R, fun z hz ↦ ?_⟩
  obtain ⟨τ, p, g, hτ, hzg⟩ := inverse_smul_cuspTranslate z
  have him : H p < τ.im := by
    by_contra! hsmall
    have hm : cuspTranslate p • τ ∈ levelSixTruncatedReps H :=
      Set.mem_iUnion.mpr ⟨p, τ, ⟨hτ, hsmall⟩, rfl⟩
    rw [hzg, levelSixAnalyticJ_invariant g.property] at hz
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
abbrev LevelSixCuspIndex := {p : Fin 4 × Fin 6 // p.2.val < levelSixCuspWidth p.1}
def LevelSixCuspIndex.width (p : LevelSixCuspIndex) : ℕ := levelSixCuspWidth p.val.1
def LevelSixCuspIndex.matrix (p : LevelSixCuspIndex) : SL(2, ℤ) := cuspTranslate p.val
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
    j.val < levelSixCuspWidth i ∧
      c * ((cuspBottomRight i : ZMod 6) + (cuspBottomLeft i : ZMod 6) * j.val) -
      d * (cuspBottomLeft i : ZMod 6) = 0 := by decide
theorem cuspResidues_width_injective : ∀ (i k : Fin 4) (j l : Fin 6),
    j.val < levelSixCuspWidth i → l.val < levelSixCuspWidth k →
    (cuspBottomLeft i : ZMod 6) *
        ((cuspBottomRight k : ZMod 6) + (cuspBottomLeft k : ZMod 6) * l.val) -
      ((cuspBottomRight i : ZMod 6) + (cuspBottomLeft i : ZMod 6) * j.val) *
        (cuspBottomLeft k : ZMod 6) = 0 → i = k ∧ j = l := by decide
theorem exists_LevelSixCuspIndex (g : SL(2, ℤ)) :
    ∃ (p : LevelSixCuspIndex) (γ : CongruenceSubgroup.Gamma0 6),
      g = (γ : SL(2, ℤ)) * p.matrix := by
  obtain ⟨i, j, hwidth, hcross⟩ := cuspResidues_of_width (g 1 0) (g 1 1)
  let p : LevelSixCuspIndex := ⟨(i, j), hwidth⟩
  let γ := g * p.matrix⁻¹
  have hγ : (6 : ℤ) ∣ γ 1 0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 6).mp
    dsimp only [γ, p, LevelSixCuspIndex.matrix, cuspTranslate]
    rw [mul_inv_cusp_translate_apply₁₀, cuspRepresentative_apply₁₀,
      cuspRepresentative_apply₁₁]
    push_cast
    exact hcross
  refine ⟨p, gammaSixOfDvd γ hγ, ?_⟩
  change g = (g * p.matrix⁻¹) * p.matrix
  simp [mul_assoc]
theorem LevelSixCuspIndex.eq_of_mul_inv_mem (p q : LevelSixCuspIndex)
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
theorem LevelSixCuspIndex.dvd_lowerLeft_mul_iff (p : LevelSixCuspIndex) (a : ℤ) :
    (6 : ℤ) ∣ p.matrix 1 0 * a ↔ (p.width : ℤ) ∣ a := by
  change (6 : ℤ) ∣ cuspTranslate p.val 1 0 * a ↔ (levelSixCuspWidth p.val.1 : ℤ) ∣ a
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
def LevelSixCMForm.orientation {d : ℕ} (Q : LevelSixCMForm d) : ZMod 12 := Q.b
theorem LevelSixCMForm.square_middleCoeff {d : ℕ} (Q : LevelSixCMForm d) :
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
theorem LevelSixCMForm.orientation_cases {d : ℕ} (hd : d ≡ 23 [MOD 24])
    (Q : LevelSixCMForm d) : Q.orientation = 1 ∨ Q.orientation = 5 ∨
      Q.orientation = 7 ∨ Q.orientation = 11 := by
  have hd' : (d : ZMod 24) = 23 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd
  have h : (Q.b : ZMod 24) ^ 2 = 1 := by rw [Q.square_middleCoeff, hd']; decide
  simpa only [LevelSixCMForm.orientation, map_intCast] using
    reduce_square_one_orientation (Q.b : ZMod 24) h
theorem levelSix_split_mul_sq {d m : ℕ} (hd : d ≡ 23 [MOD 24]) (hm : m.Coprime 6) :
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
def LevelSixCMForm.gammaTransform {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (g : CongruenceSubgroup.Gamma0 6) : LevelSixCMForm d where
  toPositiveCMForm := Q.toPositiveCMForm.slTransform hd g
  level := by
    obtain ⟨k, hk⟩ := Q.level
    obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (CongruenceSubgroup.Gamma0_mem.mp g.property)
    simp only [PositiveCMForm.slTransform_a]
    use k * ((g : SL(2, ℤ)) 1 1) ^ 2 - Q.b * ((g : SL(2, ℤ)) 1 1) * l + 6 * Q.c * l ^ 2
    rw [hk, hl]
    ring
theorem LevelSixCMForm.point_gammaTransform {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (g : CongruenceSubgroup.Gamma0 6) :
    (Q.gammaTransform hd g).point hd = (g : SL(2, ℤ)) • Q.point hd := by
  simpa only [LevelSixCMForm.point_toPositiveCMForm, gammaTransform] using
    Q.toPositiveCMForm.point_slTransform hd g
theorem LevelSixCMForm.orientation_gammaTransform {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (g : CongruenceSubgroup.Gamma0 6) : (Q.gammaTransform hd g).orientation = Q.orientation := by
  let A : SL(2, ℤ) := g
  obtain ⟨k, hk⟩ := Q.level
  obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using A.det_coe
  have h₁ : A 0 0 * A 1 1 + A 0 1 * A 1 0 = 1 + 2 * A 0 1 * A 1 0 := by
    linear_combination hdet
  simp only [LevelSixCMForm.orientation, gammaTransform, PositiveCMForm.slTransform_b]
  change ((-(2 * Q.a * A 1 1 * A 0 1) + Q.b * (A 0 0 * A 1 1 + A 0 1 * A 1 0) -
      2 * Q.c * A 1 0 * A 0 0 : ℤ) : ZMod 12) = (Q.b : ZMod 12)
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  refine ⟨k * A 1 1 * A 0 1 - Q.b * A 0 1 * l + Q.c * l * A 0 0, ?_⟩
  change A 1 0 = 6 * l at hl
  rw [h₁, hk, hl]
  ring
def levelSixCMLeadingQuotient {d : ℕ} (Q : LevelSixCMForm d) : ℤ := Q.a / 6
theorem levelSixCMLeadingQuotient_spec {d : ℕ} (Q : LevelSixCMForm d) :
    Q.a = 6 * levelSixCMLeadingQuotient Q := by
  obtain ⟨k, hk⟩ := Q.level
  unfold levelSixCMLeadingQuotient
  rw [hk]
  omega
def LevelSixCMForm.atkinLehnerTwo {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    LevelSixCMForm d where
  a := 2 * Q.a + 6 * Q.b + 18 * Q.c
  b := -2 * Q.a - 5 * Q.b - 12 * Q.c
  c := 3 * levelSixCMLeadingQuotient Q + Q.b + 2 * Q.c
  a_pos := by
    have h := Q.toPositiveCMForm.eval_pos hd (x := 2) (y := 6) (Or.inl (by decide))
    norm_num at h
    linarith
  disc := by
    let k := levelSixCMLeadingQuotient Q
    change (-2 * Q.a - 5 * Q.b - 12 * Q.c) ^ 2 -
      4 * (2 * Q.a + 6 * Q.b + 18 * Q.c) * (3 * k + Q.b + 2 * Q.c) = -(d : ℤ)
    have hk : Q.a = 6 * k := levelSixCMLeadingQuotient_spec Q
    linear_combination Q.disc + (4 * Q.a + 12 * Q.b + 36 * Q.c) * hk
  level := by
    let k := levelSixCMLeadingQuotient Q
    have hk : Q.a = 6 * k := levelSixCMLeadingQuotient_spec Q
    refine ⟨2 * k + Q.b + 3 * Q.c, ?_⟩
    linear_combination 2 * hk
def LevelSixCMForm.atkinLehnerThree {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    LevelSixCMForm d where
  a := 3 * Q.a + 6 * Q.b + 12 * Q.c
  b := -4 * Q.a - 7 * Q.b - 12 * Q.c
  c := 8 * levelSixCMLeadingQuotient Q + 2 * Q.b + 3 * Q.c
  a_pos := by
    have h := Q.toPositiveCMForm.eval_pos hd (x := 3) (y := 6) (Or.inl (by decide))
    norm_num at h
    linarith
  disc := by
    let k := levelSixCMLeadingQuotient Q
    change (-4 * Q.a - 7 * Q.b - 12 * Q.c) ^ 2 -
      4 * (3 * Q.a + 6 * Q.b + 12 * Q.c) * (8 * k + 2 * Q.b + 3 * Q.c) = -(d : ℤ)
    have hk : Q.a = 6 * k := levelSixCMLeadingQuotient_spec Q
    linear_combination Q.disc + (16 * Q.a + 32 * Q.b + 64 * Q.c) * hk
  level := by
    let k := levelSixCMLeadingQuotient Q
    have hk : Q.a = 6 * k := levelSixCMLeadingQuotient_spec Q
    refine ⟨3 * k + Q.b + 2 * Q.c, ?_⟩
    linear_combination 3 * hk
theorem six_mul_coe_sub_ne_zero (z : ℍ) (r : ℝ) :
    6 * (z : ℂ) - (r : ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [Complex.sub_im, Complex.mul_im] at hi
  linarith [z.im_pos]
theorem LevelSixCMForm.point_atkinLehnerTwo {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    (Q.atkinLehnerTwo hd).point hd = levelSixAtkinLehnerTwo (Q.point hd) := by
  symm
  simp only [LevelSixCMForm.point_toPositiveCMForm]
  apply (Q.atkinLehnerTwo hd).toPositiveCMForm.eq_point_of_quadratic hd
  let z : ℍ := Q.toPositiveCMForm.point hd
  let k := levelSixCMLeadingQuotient Q
  have hq := Q.toPositiveCMForm.point_quadratic hd
  change (Q.a : ℂ) * (z : ℂ) ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) = 0 at hq
  have hk : (Q.a : ℂ) = 6 * (k : ℂ) := by exact_mod_cast levelSixCMLeadingQuotient_spec Q
  have hden : (6 : ℂ) * z - 2 ≠ 0 := by exact_mod_cast six_mul_coe_sub_ne_zero z 2
  change _ * (levelSixAtkinLehnerTwo z : ℂ) ^ 2 + _ * (levelSixAtkinLehnerTwo z : ℂ) + _ = 0
  rw [coe_levelSixAtkinLehnerTwo]
  simp only [atkinLehnerTwo, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_ofNat]
  change (2 * (Q.a : ℂ) + 6 * Q.b + 18 * Q.c) * ((2 * (z : ℂ) - 1) / (6 * z - 2)) ^ 2 +
    (-2 * (Q.a : ℂ) - 5 * Q.b - 12 * Q.c) * ((2 * (z : ℂ) - 1) / (6 * z - 2)) +
      (3 * (k : ℂ) + Q.b + 2 * Q.c) = 0
  field_simp [hden]
  linear_combination 2 * hq - (18 * (z : ℂ) ^ 2 - 12 * z + 2) * hk
theorem LevelSixCMForm.point_atkinLehnerThree {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    (Q.atkinLehnerThree hd).point hd = levelSixAtkinLehnerThree (Q.point hd) := by
  symm
  simp only [LevelSixCMForm.point_toPositiveCMForm]
  apply (Q.atkinLehnerThree hd).toPositiveCMForm.eq_point_of_quadratic hd
  let z : ℍ := Q.toPositiveCMForm.point hd
  let k := levelSixCMLeadingQuotient Q
  have hq := Q.toPositiveCMForm.point_quadratic hd
  change (Q.a : ℂ) * (z : ℂ) ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) = 0 at hq
  have hk : (Q.a : ℂ) = 6 * (k : ℂ) := by exact_mod_cast levelSixCMLeadingQuotient_spec Q
  have hden : (6 : ℂ) * z - 3 ≠ 0 := by exact_mod_cast six_mul_coe_sub_ne_zero z 3
  change _ * (levelSixAtkinLehnerThree z : ℂ) ^ 2 + _ * (levelSixAtkinLehnerThree z : ℂ) + _ = 0
  rw [coe_levelSixAtkinLehnerThree]
  simp only [atkinLehnerThree, Int.cast_add, Int.cast_sub, Int.cast_neg, Int.cast_mul,
    Int.cast_ofNat]
  change (3 * (Q.a : ℂ) + 6 * Q.b + 12 * Q.c) * ((3 * (z : ℂ) - 2) / (6 * z - 3)) ^ 2 +
    (-4 * (Q.a : ℂ) - 7 * Q.b - 12 * Q.c) * ((3 * (z : ℂ) - 2) / (6 * z - 3)) +
      (8 * (k : ℂ) + 2 * Q.b + 3 * Q.c) = 0
  field_simp [hden]
  linear_combination 3 * hq - (48 * (z : ℂ) ^ 2 - 48 * z + 12) * hk
theorem LevelSixCMForm.orientation_atkinLehnerTwo {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    (Q.atkinLehnerTwo hd).orientation = 7 * Q.orientation := by
  obtain ⟨k, hk⟩ := Q.level
  have hb : (7 * Q.b : ℤ) - (-2 * Q.a - 5 * Q.b - 12 * Q.c) = 12 * (k + Q.b + Q.c) := by
    linear_combination 2 * hk
  change ((-2 * Q.a - 5 * Q.b - 12 * Q.c : ℤ) : ZMod 12) = 7 * (Q.b : ZMod 12)
  rw [← Int.cast_ofNat (R := ZMod 12) (n := 7), ← Int.cast_mul]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ⟨_, hb⟩
theorem LevelSixCMForm.orientation_atkinLehnerThree {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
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
  if useIt then levelSixAtkinPerm atThree else 1
noncomputable def levelSixAtkinRepresentative (atTwo atThree : Bool) : Equiv.Perm ℍ :=
  optionalAtkin false atTwo * optionalAtkin true atThree
theorem optionalAtkin_gamma (p b : Bool) (g : CongruenceSubgroup.Gamma0 6) :
    ∃ h : CongruenceSubgroup.Gamma0 6, optionalAtkin p b * levelSixGammaPerm g =
      levelSixGammaPerm h * optionalAtkin p b := by
  cases b
  · exact ⟨g, by simp [optionalAtkin]⟩
  · exact levelSixAtkinPerm_mul_gamma0 p g
def HasNormalForm (f : Equiv.Perm ℍ) : Prop :=
  ∃ (g : CongruenceSubgroup.Gamma0 6) (b c : Bool),
    f = levelSixGammaPerm g * levelSixAtkinRepresentative b c
theorem hasNormalForm_one : HasNormalForm 1 := by
  exact ⟨1, false, false, by simp [levelSixAtkinRepresentative, optionalAtkin]⟩
theorem hasNormalForm_mul_gamma {f : Equiv.Perm ℍ} (hf : HasNormalForm f)
    (g : CongruenceSubgroup.Gamma0 6) : HasNormalForm (f * levelSixGammaPerm g) := by
  obtain ⟨h, b, c, rfl⟩ := hf
  obtain ⟨g₃, hg₃⟩ := optionalAtkin_gamma true c g
  obtain ⟨g₂, hg₂⟩ := optionalAtkin_gamma false b g₃
  refine ⟨h * g₂, b, c, ?_⟩
  simp only [levelSixAtkinRepresentative, map_mul]
  calc
    _ = levelSixGammaPerm h * (optionalAtkin false b *
        (optionalAtkin true c * levelSixGammaPerm g)) := by group
    _ = levelSixGammaPerm h * ((optionalAtkin false b * levelSixGammaPerm g₃) *
        optionalAtkin true c) := by rw [hg₃, mul_assoc]
    _ = _ := by rw [hg₂]; group
theorem hasNormalForm_mul_three {f : Equiv.Perm ℍ} (hf : HasNormalForm f) :
    HasNormalForm (f * levelSixAtkinPerm true) := by
  obtain ⟨g, b, c, rfl⟩ := hf
  refine ⟨g, b, !c, ?_⟩
  cases c <;> simp [levelSixAtkinRepresentative, optionalAtkin, mul_assoc, levelSixAtkinPerm_sq]
theorem hasNormalForm_mul_two {f : Equiv.Perm ℍ} (hf : HasNormalForm f) :
    HasNormalForm (f * levelSixAtkinPerm false) := by
  obtain ⟨g, b, c, rfl⟩ := hf
  obtain ⟨g', hg'⟩ := levelSixAtkinPerm_comm_mod_gamma0
  obtain ⟨h, hh⟩ := levelSixAtkinPerm_mul_gamma0 false g'
  cases c
  · refine ⟨g, !b, false, ?_⟩
    cases b <;> simp [levelSixAtkinRepresentative, optionalAtkin, mul_assoc, levelSixAtkinPerm_sq]
  · cases b
    · refine ⟨g * g', true, true, ?_⟩
      simp only [levelSixAtkinRepresentative, optionalAtkin, Bool.false_eq_true, ↓reduceIte,
        one_mul, mul_assoc, map_mul]
      rw [hg']
    · refine ⟨g * h, false, true, ?_⟩
      simp only [levelSixAtkinRepresentative, optionalAtkin, Bool.false_eq_true, ↓reduceIte,
        one_mul, mul_assoc, map_mul]
      rw [hg', ← mul_assoc (levelSixAtkinPerm false) (levelSixGammaPerm g'), hh]
      simp only [mul_assoc, levelSixAtkinPerm_sq, ← mul_assoc (levelSixAtkinPerm false), one_mul]
theorem hasNormalForm_mul_atkin {f : Equiv.Perm ℍ} (hf : HasNormalForm f) (p : Bool) :
    HasNormalForm (f * levelSixAtkinPerm p) := by
  cases p
  · exact hasNormalForm_mul_two hf
  · exact hasNormalForm_mul_three hf
theorem levelSixProjectiveGroup_normalForm {f : Equiv.Perm ℍ}
    (hf : f ∈ levelSixProjectiveGroup) :
    ∃ (g : CongruenceSubgroup.Gamma0 6) (b c : Bool),
      f = levelSixGammaPerm g * levelSixAtkinRepresentative b c := by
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
  have hK : levelSixProjectiveGroup ≤ K := by
    apply (levelSixProjectiveGroup_le_iff K).mpr
    refine ⟨fun g ↦ ⟨fun _ h ↦ hasNormalForm_mul_gamma h g, ?_⟩,
      fun p ↦ ⟨fun _ h ↦ hasNormalForm_mul_atkin h p, ?_⟩⟩
    · intro k hk
      rw [← map_inv]
      exact hasNormalForm_mul_gamma hk g⁻¹
    · intro k hk
      rw [levelSixAtkinPerm_inv]
      exact hasNormalForm_mul_atkin hk p
  have h : HasNormalForm (1 * f) := (hK hf).1 _ hasNormalForm_one
  simpa only [HasNormalForm, one_mul] using h
theorem levelSixAtkinRepresentative_mem (b c : Bool) :
    levelSixAtkinRepresentative b c ∈ levelSixProjectiveGroup := by
  exact levelSixProjectiveGroup.mul_mem
    (by cases b <;> simp [optionalAtkin, levelSixAtkinPerm_mem])
    (by cases c <;> simp [optionalAtkin, levelSixAtkinPerm_mem])
theorem levelSixAtkinRepresentative_zero : levelSixAtkinRepresentative false false = 1 := by
  simp [levelSixAtkinRepresentative, optionalAtkin]
theorem levelSixAtkinRepresentative_two :
    levelSixAtkinRepresentative true false = levelSixAtkinPerm false := by
  simp [levelSixAtkinRepresentative, optionalAtkin]
def LevelSixCMForm.atkinRepresentative {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (b c : Bool) : LevelSixCMForm d :=
  let R := if c then Q.atkinLehnerThree hd else Q
  if b then R.atkinLehnerTwo hd else R
theorem LevelSixCMForm.point_atkinRepresentative {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (b c : Bool) : (Q.atkinRepresentative hd b c).point hd =
      levelSixAtkinRepresentative b c (Q.point hd) := by
  cases b <;> cases c <;>
    simp [atkinRepresentative, levelSixAtkinRepresentative, optionalAtkin,
      Equiv.Perm.mul_apply, Equiv.Perm.one_apply, point_atkinLehnerTwo, point_atkinLehnerThree,
      levelSixAtkinPerm_false_apply, levelSixAtkinPerm_true_apply]
def atkinOrientationMultiplier (b c : Bool) : ZMod 12 :=
  (if b then 7 else 1) * (if c then 5 else 1)
theorem LevelSixCMForm.orientation_atkinRepresentative {d : ℕ} (hd : 0 < d)
    (Q : LevelSixCMForm d) (b c : Bool) : (Q.atkinRepresentative hd b c).orientation =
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
theorem LevelSixCMForm.exists_levelSixCMOrbitRel_of_orientation {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (Q : LevelSixCMForm d) (β : ZMod 12)
    (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) :
    ∃ R : LevelSixCMForm d, R.orientation = β ∧ levelSixCMOrbitRel hd R Q := by
  obtain ⟨b, c, hb⟩ := exists_orientation_multiplier _ _ (Q.orientation_cases hD) hβ
  let R := Q.atkinRepresentative hd b c
  refine ⟨R, (Q.orientation_atkinRepresentative hd b c).trans hb,
    (levelSixCMOrbitRel_iff hd R Q).mpr ?_⟩
  exact ⟨⟨levelSixAtkinRepresentative b c, levelSixAtkinRepresentative_mem b c⟩,
    (Q.point_atkinRepresentative hd b c).symm⟩
theorem levelSixProjective_is_gamma_of_same_orientation {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (Q R : LevelSixCMForm d) (g : levelSixProjectiveGroup)
    (hg : g.val (R.point hd) = Q.point hd) (hQR : Q.orientation = R.orientation) :
    ∃ γ : CongruenceSubgroup.Gamma0 6, g.val = levelSixGammaPerm γ := by
  obtain ⟨γ, b, c, he⟩ := levelSixProjectiveGroup_normalForm g.property
  have ht : (R.atkinRepresentative hd b c).gammaTransform hd γ = Q := by
    apply LevelSixCMForm.point_injective hd
    rw [LevelSixCMForm.point_gammaTransform, LevelSixCMForm.point_atkinRepresentative,
      ← levelSixGammaPerm_apply, ← Equiv.Perm.mul_apply, ← he]
    exact hg
  have hϕ := congrArg LevelSixCMForm.orientation ht
  rw [LevelSixCMForm.orientation_gammaTransform, LevelSixCMForm.orientation_atkinRepresentative,
    hQR] at hϕ
  obtain ⟨rfl, rfl⟩ := orientation_multiplier_eq_self _ _ _ (R.orientation_cases hD) hϕ
  exact ⟨γ, by simpa only [levelSixAtkinRepresentative_zero, mul_one] using he⟩
end NewmanParity
end P14

section P15
open UpperHalfPlane
open scoped BigOperators MatrixGroups
namespace NewmanParity
noncomputable def levelSixOrdinaryProjectiveGroup : Subgroup (Equiv.Perm ℍ) :=
  levelSixGammaPerm.range
theorem levelSixGammaPerm_mem_ordinary (g : CongruenceSubgroup.Gamma0 6) :
    levelSixGammaPerm g ∈ levelSixOrdinaryProjectiveGroup := by
  exact ⟨g, rfl⟩
theorem mem_levelSixOrdinaryProjectiveGroup_iff (f : Equiv.Perm ℍ) :
    f ∈ levelSixOrdinaryProjectiveGroup ↔
      ∃ g : CongruenceSubgroup.Gamma0 6, levelSixGammaPerm g = f := by
  constructor <;> intro h <;> exact h
theorem levelSixOrdinaryProjectiveGroup_le :
    levelSixOrdinaryProjectiveGroup ≤ levelSixProjectiveGroup := by
  rintro _ ⟨g, rfl⟩
  exact levelSixGammaPerm_mem g
noncomputable def levelSixOrdinaryCMStabilizer {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    Subgroup levelSixOrdinaryProjectiveGroup :=
  MulAction.stabilizer levelSixOrdinaryProjectiveGroup (Q.point hd)
theorem mem_levelSixOrdinaryCMStabilizer_iff {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (g : levelSixOrdinaryProjectiveGroup) : g ∈ levelSixOrdinaryCMStabilizer hd Q ↔
      g.val (Q.point hd) = Q.point hd := by
  rw [levelSixOrdinaryCMStabilizer, MulAction.mem_stabilizer_iff]
  rfl
def levelSixOrdinaryCMStabilizer_inclusion {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (g : levelSixOrdinaryCMStabilizer hd Q) : levelSixCMStabilizer hd Q :=
  ⟨⟨g.val.val, levelSixOrdinaryProjectiveGroup_le g.val.property⟩,
    (mem_levelSixCMStabilizer_iff hd Q _).mpr
      ((mem_levelSixOrdinaryCMStabilizer_iff hd Q _).mp g.property)⟩
theorem levelSixOrdinaryCMStabilizer_inclusion_injective {d : ℕ} (hd : 0 < d)
    (Q : LevelSixCMForm d) : Function.Injective (levelSixOrdinaryCMStabilizer_inclusion hd Q) := by
  intro g h he
  exact Subtype.ext (Subtype.ext (congrArg (fun f : levelSixCMStabilizer hd Q ↦ f.val.val) he))
theorem card_levelSixOrdinaryCMStabilizer_eq_extended {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (Q : LevelSixCMForm d) :
    Nat.card (levelSixOrdinaryCMStabilizer hd Q) = Nat.card (levelSixCMStabilizer hd Q) := by
  apply Nat.card_congr (Equiv.ofBijective (levelSixOrdinaryCMStabilizer_inclusion hd Q) ⟨
    levelSixOrdinaryCMStabilizer_inclusion_injective hd Q, ?_⟩)
  intro g
  have hg := (mem_levelSixCMStabilizer_iff hd Q _).mp g.property
  obtain ⟨γ, hγ⟩ := levelSixProjective_is_gamma_of_same_orientation hd hD Q Q g.val hg rfl
  have hΓ : g.val.val ∈ levelSixOrdinaryProjectiveGroup := hγ ▸ levelSixGammaPerm_mem_ordinary γ
  refine ⟨⟨⟨g.val.val, hΓ⟩, (mem_levelSixOrdinaryCMStabilizer_iff hd Q _).mpr hg⟩, ?_⟩
  exact Subtype.ext (Subtype.ext rfl)
def LevelSixOrientedCMForm (d : ℕ) (β : ZMod 12) :=
  { Q : LevelSixCMForm d // Q.orientation = β }
noncomputable def levelSixOrientedCMOrbitRel {d : ℕ} (hd : 0 < d) (β : ZMod 12) :
    Setoid (LevelSixOrientedCMForm d β) :=
  Setoid.comap (fun Q ↦ Q.val.point hd) (MulAction.orbitRel levelSixOrdinaryProjectiveGroup ℍ)
def LevelSixOrientedCMOrbit {d : ℕ} (hd : 0 < d) (β : ZMod 12) :=
  Quotient (levelSixOrientedCMOrbitRel hd β)
noncomputable def levelSixOrientedCMOrbit_toExtended {d : ℕ} (hd : 0 < d) (β : ZMod 12) :
    LevelSixOrientedCMOrbit hd β → LevelSixCMOrbit hd :=
  Quotient.map Subtype.val fun {Q R} h ↦ by
    obtain ⟨g, hg⟩ := h
    exact (levelSixCMOrbitRel_iff hd Q.val R.val).mpr
      ⟨⟨g.val, levelSixOrdinaryProjectiveGroup_le g.property⟩, hg⟩
theorem finite_levelSixOrientedCMOrbit {d : ℕ} (hd : 0 < d) (β : ZMod 12) :
    Finite (LevelSixOrientedCMOrbit hd β) := by
  have := CongruenceSubgroup.instFiniteIndexGamma0 6
  unfold LevelSixOrientedCMOrbit levelSixOrientedCMOrbitRel
  simp only [LevelSixCMForm.point_toPositiveCMForm]
  exact finite_cmPointOrbits_of_contains hd (fun Q : LevelSixOrientedCMForm d β ↦
    Q.val.toPositiveCMForm) (CongruenceSubgroup.Gamma0 6) levelSixOrdinaryProjectiveGroup
    (fun g ↦ levelSixGammaPerm_eq_toPerm g ▸ levelSixGammaPerm_mem_ordinary g)
theorem levelSixOrientedCMOrbit_toExtended_bijective {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) :
    Function.Bijective (levelSixOrientedCMOrbit_toExtended hd β) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro Q R h
    have hQR : levelSixCMOrbitRel hd Q.val R.val := Quotient.exact h
    obtain ⟨g, hg⟩ := (levelSixCMOrbitRel_iff hd Q.val R.val).mp hQR
    obtain ⟨γ, hγ⟩ := levelSixProjective_is_gamma_of_same_orientation hd hD Q.val R.val g hg
      (Q.property.trans R.property.symm)
    have hΓ : g.val ∈ levelSixOrdinaryProjectiveGroup := hγ ▸ levelSixGammaPerm_mem_ordinary γ
    exact Quotient.sound ⟨⟨g.val, hΓ⟩, hg⟩
  · intro q
    refine Quotient.inductionOn q ?_
    intro Q
    obtain ⟨R, hR, hQR⟩ := Q.exists_levelSixCMOrbitRel_of_orientation hd hD β hβ
    refine ⟨Quotient.mk _ ⟨R, hR⟩, ?_⟩
    exact Quotient.sound hQR
noncomputable def levelSixCMOrbitStabilizerCard {d : ℕ} (hd : 0 < d) : LevelSixCMOrbit hd → ℕ :=
  Quotient.lift (fun Q ↦ Nat.card (levelSixCMStabilizer hd Q)) fun _ _ h ↦
    card_levelSixCMStabilizer_eq hd h
theorem levelSixOrdinaryCMStabilizer_card_eq_of_rel {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    {Q R : LevelSixOrientedCMForm d β} (h : levelSixOrientedCMOrbitRel hd β Q R) :
    Nat.card (levelSixOrdinaryCMStabilizer hd Q.val) =
      Nat.card (levelSixOrdinaryCMStabilizer hd R.val) := by
  obtain ⟨g, hg⟩ := h
  unfold levelSixOrdinaryCMStabilizer
  change g • R.val.point hd = Q.val.point hd at hg
  rw [← hg, MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  exact (Nat.card_congr ((levelSixOrdinaryCMStabilizer hd R.val).equivMapOfInjective
    (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toEquiv).symm
noncomputable def levelSixOrientedCMOrbitStabilizerCard {d : ℕ} (hd : 0 < d) (β : ZMod 12) :
    LevelSixOrientedCMOrbit hd β → ℕ :=
  Quotient.lift (fun Q ↦ Nat.card (levelSixOrdinaryCMStabilizer hd Q.val)) fun _ _ h ↦
    levelSixOrdinaryCMStabilizer_card_eq_of_rel hd β h
noncomputable def levelSixWeightedTrace {d : ℕ} (hd : 0 < d) (f : ℂ → ℂ) : ℂ :=
  letI : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  letI := Fintype.ofFinite (LevelSixCMOrbit hd)
  ∑ Q : LevelSixCMOrbit hd, f (levelSixCMOrbitJ hd Q) / levelSixCMOrbitStabilizerCard hd Q
noncomputable def levelSixOrientedWeightedTrace {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (f : ℂ → ℂ) : ℂ :=
  letI : Finite (LevelSixOrientedCMOrbit hd β) := finite_levelSixOrientedCMOrbit hd β
  letI := Fintype.ofFinite (LevelSixOrientedCMOrbit hd β)
  ∑ Q : LevelSixOrientedCMOrbit hd β,
    f (levelSixCMOrbitJ hd (levelSixOrientedCMOrbit_toExtended hd β Q)) /
      levelSixOrientedCMOrbitStabilizerCard hd β Q
theorem levelSixOrientedWeightedTrace_eq_extended {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) (f : ℂ → ℂ) :
    levelSixOrientedWeightedTrace hd β f = levelSixWeightedTrace hd f := by
  have := finite_levelSixCMOrbit hd
  have := finite_levelSixOrientedCMOrbit hd β
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite (LevelSixCMOrbit hd)
  let : Fintype (LevelSixOrientedCMOrbit hd β) := Fintype.ofFinite (LevelSixOrientedCMOrbit hd β)
  unfold levelSixOrientedWeightedTrace levelSixWeightedTrace
  apply Fintype.sum_equiv
    (Equiv.ofBijective _ (levelSixOrientedCMOrbit_toExtended_bijective hd hD β hβ))
  intro q
  refine Quotient.inductionOn q ?_
  intro Q
  change f (levelSixCMOrbitJ hd (Quotient.mk (levelSixCMOrbitRel hd) Q.val)) /
      (Nat.card (levelSixOrdinaryCMStabilizer hd Q.val) : ℂ) =
    f (levelSixCMOrbitJ hd (Quotient.mk (levelSixCMOrbitRel hd) Q.val)) /
      (Nat.card (levelSixCMStabilizer hd Q.val) : ℂ)
  rw [card_levelSixOrdinaryCMStabilizer_eq_extended hd hD]
end NewmanParity
end P15

section P16
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
structure LevelSixEllipticMatrix (n : ℕ) (r : ℤ) (β : ZMod 12) where
  matrix : Matrix (Fin 2) (Fin 2) ℤ
  determinant : matrix.det = n
  trace : matrix 0 0 + matrix 1 1 = r
  lowerLeft_pos : 0 < matrix 1 0
  level : (6 : ℤ) ∣ matrix 1 0
  orientation : ((matrix 1 1 - matrix 0 0 : ℤ) : ZMod 12) = β
theorem LevelSixEllipticMatrix.ext {n : ℕ} {r : ℤ} {β : ZMod 12} {x y : LevelSixEllipticMatrix n r β} (hmatrix : x.matrix = y.matrix) : x = y := by
  cases x; cases y; simp_all
def LevelSixEllipticMatrix.toOrientedForm {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) (M : LevelSixEllipticMatrix n r β) :
    LevelSixOrientedCMForm d β := by
  refine ⟨⟨⟨M.matrix 1 0, M.matrix 1 1 - M.matrix 0 0, -M.matrix 0 1,
    M.lowerLeft_pos, ?_⟩, M.level⟩, M.orientation⟩
  have hdet := M.determinant
  rw [Matrix.det_fin_two] at hdet
  have htrace := congrArg (fun t : ℤ ↦ t ^ 2) M.trace
  linear_combination -4 * hdet + htrace + hD
theorem matrix_of_orientedForm_parity {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) (Q : LevelSixOrientedCMForm d β) :
    (r : ZMod 2) = (Q.val.b : ZMod 2) := by
  have h : Q.val.b ^ 2 - 4 * Q.val.a * Q.val.c = -(4 * (n : ℤ) - r ^ 2) :=
    Q.val.disc.trans (congrArg Neg.neg hD)
  have h₂ := congrArg (Int.castRingHom (ZMod 2)) h
  have hs : ∀ x : ZMod 2, x ^ 2 = x := by decide
  simpa [hs, show (4 : ZMod 2) = 0 by decide, eq_comm] using h₂
theorem matrix_of_orientedForm_entries {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) (Q : LevelSixOrientedCMForm d β) :
    2 * ((r - Q.val.b) / 2) = r - Q.val.b ∧
      2 * ((r + Q.val.b) / 2) = r + Q.val.b := by
  have h := matrix_of_orientedForm_parity hD Q
  have hsub : (2 : ℤ) ∣ r - Q.val.b :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm
  have hadd : (2 : ℤ) ∣ r + Q.val.b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_add, h, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  exact ⟨Int.mul_ediv_cancel' hsub, Int.mul_ediv_cancel' hadd⟩
def LevelSixEllipticMatrix.ofOrientedForm {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) (Q : LevelSixOrientedCMForm d β) :
    LevelSixEllipticMatrix n r β := by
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
def levelSixEllipticMatrixEquiv {n d : ℕ} {r : ℤ} {β : ZMod 12}
    (hD : (d : ℤ) = 4 * n - r ^ 2) :
    LevelSixEllipticMatrix n r β ≃ LevelSixOrientedCMForm d β where
  toFun := LevelSixEllipticMatrix.toOrientedForm hD
  invFun := LevelSixEllipticMatrix.ofOrientedForm hD
  left_inv M := by
    have ht := M.trace
    have h₁ : (r - (M.matrix 1 1 - M.matrix 0 0)) / 2 = M.matrix 0 0 := by omega
    have h₂ : (r + (M.matrix 1 1 - M.matrix 0 0)) / 2 = M.matrix 1 1 := by omega
    apply LevelSixEllipticMatrix.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LevelSixEllipticMatrix.ofOrientedForm, LevelSixEllipticMatrix.toOrientedForm, h₁, h₂]
  right_inv Q := by
    obtain ⟨ha, he⟩ := matrix_of_orientedForm_entries hD Q
    apply Subtype.ext
    apply LevelSixCMForm.ext
    · rfl
    · change (r + Q.val.b) / 2 - (r - Q.val.b) / 2 = Q.val.b
      omega
    · exact neg_neg _
noncomputable def LevelSixEllipticMatrix.realMatrix {n : ℕ} {r : ℤ} {β : ZMod 12}
    (hn : 0 < n) (M : LevelSixEllipticMatrix n r β) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℝ).mapMatrix M.matrix) (by
    rw [← RingHom.map_det, M.determinant]
    change (((n : ℤ) : ℝ)) ≠ 0
    exact_mod_cast hn.ne')
end NewmanParity
end P16

section P17
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
structure LevelSixDeterminantMatrix (n : ℕ) where
  matrix : Matrix (Fin 2) (Fin 2) ℤ
  determinant : matrix.det = n
  level : (6 : ℤ) ∣ matrix 1 0
theorem LevelSixDeterminantMatrix.ext {n : ℕ} {x y : LevelSixDeterminantMatrix n} (hmatrix : x.matrix = y.matrix) : x = y := by
  cases x; cases y; simp_all
def LevelSixDeterminantMatrix.leftMultiply {n : ℕ}
    (γ : CongruenceSubgroup.Gamma0 6) (M : LevelSixDeterminantMatrix n) :
    LevelSixDeterminantMatrix n := by
  let G : SL(2, ℤ) := γ
  refine ⟨(G : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix, ?_, ?_⟩
  · rw [Matrix.det_mul, G.det_coe, one_mul, M.determinant]
  · have hG : (6 : ℤ) ∣ G 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        (CongruenceSubgroup.Gamma0_mem.mp γ.property)
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left hG _) (dvd_mul_of_dvd_right M.level _)
instance (n : ℕ) :
    MulAction (CongruenceSubgroup.Gamma0 6) (LevelSixDeterminantMatrix n) where
  smul := LevelSixDeterminantMatrix.leftMultiply
  one_smul M := by
    apply LevelSixDeterminantMatrix.ext
    exact Matrix.one_mul _
  mul_smul γ δ M := by
    apply LevelSixDeterminantMatrix.ext
    change ((↑((γ * δ).val) : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix) =
      (↑γ.val : Matrix (Fin 2) (Fin 2) ℤ) * ((↑δ.val : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix)
    rw [Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
theorem LevelSixDeterminantMatrix.smul_matrix {n : ℕ} (γ : CongruenceSubgroup.Gamma0 6)
    (M : LevelSixDeterminantMatrix n) : (γ • M).matrix =
      (γ.val : Matrix (Fin 2) (Fin 2) ℤ) * M.matrix := rfl
abbrev LevelSixDeterminantCoset (n : ℕ) :=
  Quotient (MulAction.orbitRel (CongruenceSubgroup.Gamma0 6) (LevelSixDeterminantMatrix n))
def LevelSixDeterminantMatrix.residues {n : ℕ} (M : LevelSixDeterminantMatrix n) :
    Matrix (Fin 2) (Fin 2) (ZMod (6 * n)) := fun i j ↦ (M.matrix i j : ZMod (6 * n))
theorem LevelSixDeterminantMatrix.exists_smul_eq_of_residues_eq {n : ℕ} (hn : 0 < n)
    (A B : LevelSixDeterminantMatrix n)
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
  exact ⟨⟨Γ, hΓ⟩, LevelSixDeterminantMatrix.ext hGA⟩
theorem finite_levelSixDeterminantCoset {n : ℕ} (hn : 0 < n) :
    Finite (LevelSixDeterminantCoset n) := by
  classical
  let : NeZero (6 * n) := ⟨Nat.mul_ne_zero (by decide) hn.ne'⟩
  let f : LevelSixDeterminantCoset n → Matrix (Fin 2) (Fin 2) (ZMod (6 * n)) :=
    fun x ↦ LevelSixDeterminantMatrix.residues (Quotient.out x)
  apply Finite.of_injective f
  intro x y hxy
  obtain ⟨g, hg⟩ := LevelSixDeterminantMatrix.exists_smul_eq_of_residues_eq hn
    (Quotient.out y) (Quotient.out x) (fun i j ↦ congrFun (congrFun hxy.symm i) j)
  rw [← Quotient.out_eq x, ← Quotient.out_eq y]
  exact Quotient.sound ⟨g, hg⟩
noncomputable def LevelSixDeterminantMatrix.realMatrix {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((Int.castRingHom ℝ).mapMatrix M.matrix) (by
    rw [← RingHom.map_det, M.determinant]
    change (((n : ℤ) : ℝ)) ≠ 0
    exact_mod_cast hn.ne')
theorem LevelSixDeterminantMatrix.realMatrix_smul_smul {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) (g : CongruenceSubgroup.Gamma0 6) (z : ℍ) :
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
def LevelSixEllipticMatrix.toDeterminantMatrix {n : ℕ} {r : ℤ} {β : ZMod 12}
    (M : LevelSixEllipticMatrix n r β) : LevelSixDeterminantMatrix n :=
  ⟨M.matrix, M.determinant, M.level⟩
end NewmanParity
end P17

section P18
open Complex Filter Set Topology
open scoped Real
namespace NewmanParity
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
theorem continuous_levelSixAtkinRepresentative (b c : Bool) :
    Continuous (levelSixAtkinRepresentative b c : ℍ → ℍ) := by
  have h (p e : Bool) : Continuous (optionalAtkin p e : ℍ → ℍ) := by
    cases e
    · exact continuous_id
    · change Continuous (fun z : ℍ ↦ atkinLehnerMatrix p • z)
      exact continuous_const_smul _
  exact (h false b).comp (h true c)
instance levelSix_continuousConstSMul : ContinuousConstSMul levelSixProjectiveGroup ℍ where
  continuous_const_smul g := by
    change Continuous (g.val : ℍ → ℍ)
    obtain ⟨γ, b, c, hγ⟩ := levelSixProjectiveGroup_normalForm g.property
    rw [hγ]
    simp only [Equiv.Perm.coe_mul]
    have h : Continuous (fun z : ℍ ↦ (γ : SL(2, ℤ)) • z) := by
      change Continuous (fun z : ℍ ↦ ((γ : SL(2, ℤ)) : SL(2, ℝ)) • z)
      exact continuous_const_smul _
    exact h.comp (continuous_levelSixAtkinRepresentative b c)
instance levelSix_properlyDiscontinuous : ProperlyDiscontinuousSMul levelSixProjectiveGroup ℍ where
  finite_disjoint_inter_image := by
    intro K L hK hL
    let := sl₂z_properlyDiscontinuous
    let W (p : Bool × Bool) := levelSixAtkinRepresentative p.1 p.2
    let S (p : Bool × Bool) : Set SL(2, ℤ) :=
      {g | ((g • ·) '' (W p '' K) ∩ L).Nonempty}
    let f (p : Bool × Bool) (g : SL(2, ℤ)) : Equiv.Perm ℍ := MulAction.toPerm g * W p
    have hS (p : Bool × Bool) : (S p).Finite :=
      finite_disjoint_inter_image (hK.image (continuous_levelSixAtkinRepresentative p.1 p.2)) hL
    have hU : (⋃ p, f p '' S p).Finite := Set.finite_iUnion fun p ↦ (hS p).image (f p)
    refine (hU.preimage Subtype.val_injective.injOn).subset ?_
    intro g hg
    obtain ⟨γ, b, c, hγ⟩ := levelSixProjectiveGroup_normalForm g.property
    change g.val ∈ ⋃ p, f p '' S p
    refine mem_iUnion.mpr ⟨(b, c), (γ : SL(2, ℤ)), ?_, ?_⟩
    · obtain ⟨_, ⟨z, hz, rfl⟩, hgz⟩ := hg
      change g.val z ∈ L at hgz
      rw [hγ, Equiv.Perm.mul_apply, levelSixGammaPerm_apply] at hgz
      exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hgz⟩
    · exact (congrArg (· * W (b, c)) (levelSixGammaPerm_eq_toPerm γ).symm).trans hγ.symm
abbrev LevelSixAnalyticOrbit := Quotient (MulAction.orbitRel levelSixProjectiveGroup ℍ)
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
  levelSixRegularAnalyticU q + 4 * q + 81 * q ^ 2 / levelSixRegularAnalyticU q
noncomputable def reciprocalCuspJ (q : ℂ) : ℂ := q / normalizedCuspJ q
theorem normalizedCuspJ_zero : normalizedCuspJ 0 = 1 := by
  simp [normalizedCuspJ, levelSixRegularAnalyticU, etaProductAnalytic]
theorem analyticAt_normalizedCuspJ : AnalyticAt ℂ normalizedCuspJ 0 := by
  have hA := analyticAt_levelSixRegularAnalyticU
  have hA₀ : levelSixRegularAnalyticU 0 ≠ 0 := by
    simp [levelSixRegularAnalyticU, etaProductAnalytic]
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
    reciprocalCuspJ (Function.Periodic.qParam 1 (z : ℂ)) = (levelSixAnalyticJ z)⁻¹ := by
  let q := Function.Periodic.qParam 1 (z : ℂ)
  have h : q * levelSixAnalyticJ z = normalizedCuspJ q := qParam_mul_levelSixAnalyticJ z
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
theorem levelSixAnalyticJ_eq_of_high_mem_translation_orbit :
    ∃ Y : ℝ, ∀ {z w : ℍ}, Y < z.im → Y < w.im →
      levelSixAnalyticJ z = levelSixAnalyticJ w → ∃ m : ℤ, T ^ m • z = w := by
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
theorem levelSixAnalyticJ_large_fiber_single_orbit :
    ∃ R : ℝ, ∀ {z w : ℍ}, R < ‖levelSixAnalyticJ z‖ →
      levelSixAnalyticJ z = levelSixAnalyticJ w →
        ∃ g : levelSixProjectiveGroup, g.val z = w := by
  obtain ⟨Y, hY⟩ := levelSixAnalyticJ_eq_of_high_mem_translation_orbit
  obtain ⟨R, hR⟩ := exists_levelSix_representative_high_of_norm_gt Y
  refine ⟨R, fun {z w} hz he ↦ ?_⟩
  obtain ⟨g, hg⟩ := hR z hz
  obtain ⟨k, hk⟩ := hR w (he ▸ hz)
  obtain ⟨m, hm⟩ := hY hg hk (by rw [levelSixAnalyticJ_invariant g.property,
    levelSixAnalyticJ_invariant k.property, he])
  let t := gammaSixProjective (gammaSixOfDvd T (by simp))
  have ht : (t ^ m).val = levelSixGammaPerm (gammaSixOfDvd T (by simp) ^ m) := by
    change (_ : Equiv.Perm ℍ) ^ m = _
    rw [map_zpow]
    rfl
  refine ⟨k⁻¹ * t ^ m * g, ?_⟩
  change (k.val⁻¹ * (t ^ m).val * g.val) z = w
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ht, levelSixGammaPerm_apply]
  rw [show ((↑(gammaSixOfDvd T (by simp) ^ m) : SL(2, ℤ))) = T ^ m from rfl, hm]
  exact k.val.symm_apply_apply w
end NewmanParity
end P20

section P21
open Complex Filter ModularGroup UpperHalfPlane Set Topology
open scoped MatrixGroups Manifold
namespace NewmanParity
noncomputable abbrev levelSixAnalyticOrbitMk : ℍ → LevelSixAnalyticOrbit :=
  Quotient.mk (MulAction.orbitRel levelSixProjectiveGroup ℍ)
noncomputable def levelSixAnalyticOrbitJ : LevelSixAnalyticOrbit → ℂ :=
  Quotient.lift levelSixAnalyticJ (by
    intro z w h
    obtain ⟨g, hg⟩ := h
    change g.val w = z at hg
    rw [← hg, levelSixAnalyticJ_invariant g.property])
@[simp] theorem levelSixAnalyticOrbitJ_mk (z : ℍ) :
    levelSixAnalyticOrbitJ (levelSixAnalyticOrbitMk z) = levelSixAnalyticJ z := by rfl
theorem isOpenQuotientMap_levelSixAnalyticOrbitMk :
    IsOpenQuotientMap levelSixAnalyticOrbitMk :=
  MulAction.isOpenQuotientMap_quotientMk
theorem continuous_levelSixAnalyticOrbitJ : Continuous levelSixAnalyticOrbitJ := by
  apply isOpenQuotientMap_levelSixAnalyticOrbitMk.isQuotientMap.continuous_iff.mpr
  exact mdifferentiable_levelSixAnalyticJ.continuous
theorem analyticOnNhd_levelSixAnalyticJ :
    AnalyticOnNhd ℂ (levelSixAnalyticJ ∘ ofComplex) upperHalfPlaneSet :=
  (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_levelSixAnalyticJ).analyticOnNhd
    isOpen_upperHalfPlaneSet
theorem levelSixAnalyticJ_not_const : ¬ ∃ c : ℂ, ∀ z : ℍ, levelSixAnalyticJ z = c := by
  rintro ⟨c, hc⟩
  have h := tendsto_norm_levelSixAnalyticJ_cusp (1 : SL(2, ℤ))
  simp only [one_smul, hc] at h
  obtain ⟨z, hz⟩ := (tendsto_atTop.mp h (‖c‖ + 1)).exists
  linarith
theorem levelSixAnalyticJ_chart_not_const :
    ¬ ∃ c : ℂ, ∀ w ∈ upperHalfPlaneSet, (levelSixAnalyticJ ∘ ofComplex) w = c := by
  rintro ⟨c, hc⟩
  apply levelSixAnalyticJ_not_const
  refine ⟨c, fun z ↦ ?_⟩
  simpa only [Function.comp_apply, ofComplex_apply] using hc (z : ℂ) z.coe_im_pos
theorem isOpenMap_levelSixAnalyticJ : IsOpenMap levelSixAnalyticJ := by
  have hpre : IsPreconnected upperHalfPlaneSet := (convex_halfSpace_im_gt 0).isPreconnected
  have h := (analyticOnNhd_levelSixAnalyticJ.is_constant_or_isOpen hpre).resolve_left
    levelSixAnalyticJ_chart_not_const
  intro V hV
  have hV' := h (((↑) : ℍ → ℂ) '' V) (by rintro _ ⟨z, _, rfl⟩; exact z.coe_im_pos)
    (isOpenEmbedding_coe.isOpenMap V hV)
  simpa [image_image, Function.comp_def, ofComplex_apply] using hV'
theorem isOpenMap_levelSixAnalyticOrbitJ : IsOpenMap levelSixAnalyticOrbitJ := by
  intro V hV
  have h := isOpenMap_levelSixAnalyticJ (levelSixAnalyticOrbitMk ⁻¹' V)
    (hV.preimage isOpenQuotientMap_levelSixAnalyticOrbitMk.continuous)
  have he : levelSixAnalyticJ '' (levelSixAnalyticOrbitMk ⁻¹' V) = levelSixAnalyticOrbitJ '' V := by
    ext c
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨levelSixAnalyticOrbitMk z, hz, levelSixAnalyticOrbitJ_mk z⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := isOpenQuotientMap_levelSixAnalyticOrbitMk.surjective x
      exact ⟨z, hx, (levelSixAnalyticOrbitJ_mk z).symm⟩
  rwa [he] at h
theorem isProperMap_levelSixAnalyticOrbitJ : IsProperMap levelSixAnalyticOrbitJ := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_levelSixAnalyticOrbitJ, ?_⟩
  intro C hC
  obtain ⟨R, hR⟩ := hC.exists_bound_of_continuousOn
    (continuous_id : Continuous (id : ℂ → ℂ)).continuousOn
  obtain ⟨K, hK, hrep⟩ := exists_isCompact_levelSix_representatives_of_norm_le R
  apply (hK.image isOpenQuotientMap_levelSixAnalyticOrbitMk.continuous).of_isClosed_subset
    (hC.isClosed.preimage continuous_levelSixAnalyticOrbitJ)
  rintro ⟨z⟩ hz
  change levelSixAnalyticJ z ∈ C at hz
  obtain ⟨g, hg⟩ := hrep z (hR _ hz)
  exact ⟨g.val z, hg, Quotient.sound (show MulAction.orbitRel levelSixProjectiveGroup ℍ
    (g.val z) z from ⟨g, rfl⟩)⟩
noncomputable def levelSixCriticalValues : Set ℂ :=
  levelSixAnalyticJ '' {z : ℍ | deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) = 0}
theorem not_chart_deriv_eqOn_zero :
    ¬ EqOn (deriv (levelSixAnalyticJ ∘ ofComplex)) 0 upperHalfPlaneSet := by
  intro h
  exact levelSixAnalyticJ_chart_not_const
    (isOpen_upperHalfPlaneSet.exists_is_const_of_deriv_eq_zero
      (convex_halfSpace_im_gt 0).isPreconnected analyticOnNhd_levelSixAnalyticJ.differentiableOn h)
theorem countable_levelSixCriticalValues : levelSixCriticalValues.Countable := by
  let f := deriv (levelSixAnalyticJ ∘ ofComplex)
  let A : Set ℂ := {w | w ∈ upperHalfPlaneSet ∧ f w = 0}
  let B : Set ℂ := {w | f w = 0}
  have hf : AnalyticOnNhd ℂ f upperHalfPlaneSet :=
    fun w hw ↦ (analyticOnNhd_levelSixAnalyticJ w hw).deriv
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
  exact hi.image levelSixAnalyticJ
theorem exists_levelSixAnalyticOrbitJ_injOn_of_not_critical (x : LevelSixAnalyticOrbit)
    (hx : levelSixAnalyticOrbitJ x ∉ levelSixCriticalValues) :
    ∃ U : Set LevelSixAnalyticOrbit, IsOpen U ∧ x ∈ U ∧ Set.InjOn levelSixAnalyticOrbitJ U := by
  induction x using Quotient.inductionOn with
  | _ z =>
    have hz : deriv (levelSixAnalyticJ ∘ ofComplex) (z : ℂ) ≠ 0 :=
      fun h ↦ hx ⟨z, h, rfl⟩
    obtain ⟨V, hV, hzV, hinj⟩ := analyticAt_local_injOn
      (analyticOnNhd_levelSixAnalyticJ (z : ℂ) z.coe_im_pos) hz
    let W := ((↑) : ℍ → ℂ) ⁻¹' V
    refine ⟨levelSixAnalyticOrbitMk '' W,
      isOpenQuotientMap_levelSixAnalyticOrbitMk.isOpenMap _ (hV.preimage continuous_coe),
      mem_image_of_mem levelSixAnalyticOrbitMk (show z ∈ W from hzV), ?_⟩
    rintro _ ⟨w, hw, rfl⟩ _ ⟨t, ht, rfl⟩ he
    change levelSixAnalyticJ w = levelSixAnalyticJ t at he
    apply congrArg levelSixAnalyticOrbitMk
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
  {c | ∃ x y : LevelSixAnalyticOrbit, x ≠ y ∧
    levelSixAnalyticOrbitJ x = c ∧ levelSixAnalyticOrbitJ y = c}
theorem isOpen_multipleOrbitValues : IsOpen multipleOrbitValues := by
  apply isOpen_iff_mem_nhds.mpr
  intro c hc
  obtain ⟨x, y, hxy, hx, hy⟩ := hc
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ := t2_separation hxy
  let W := (levelSixAnalyticOrbitJ '' U) ∩ (levelSixAnalyticOrbitJ '' V)
  have hW : IsOpen W := (isOpenMap_levelSixAnalyticOrbitJ _ hU).inter
    (isOpenMap_levelSixAnalyticOrbitJ _ hV)
  have hcW : c ∈ W := ⟨⟨x, hxU, hx⟩, ⟨y, hyV, hy⟩⟩
  apply mem_of_superset (hW.mem_nhds hcW)
  rintro w ⟨⟨x', hx', hfx'⟩, ⟨y', hy', hfy'⟩⟩
  exact ⟨x', y', fun h ↦ (Set.disjoint_left.mp hdisj hx') (h ▸ hy'), hfx', hfy'⟩
theorem mem_interior_singleOrbitValues {c : ℂ} (hc : c ∉ levelSixCriticalValues)
    (h : c ∉ multipleOrbitValues) : c ∈ interior multipleOrbitValuesᶜ := by
  have hclosed := isProperMap_levelSixAnalyticOrbitJ.isClosedMap
  suffices ∃ U : Set LevelSixAnalyticOrbit, IsOpen U ∧
      levelSixAnalyticOrbitJ ⁻¹' {c} ⊆ U ∧ Set.InjOn levelSixAnalyticOrbitJ U by
    obtain ⟨U, hU, hsub, hinj⟩ := this
    let V := (levelSixAnalyticOrbitJ '' Uᶜ)ᶜ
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
  by_cases hr : ∃ x, levelSixAnalyticOrbitJ x = c
  · obtain ⟨x, hx⟩ := hr
    have hx' : levelSixAnalyticOrbitJ x ∉ levelSixCriticalValues := hx.symm ▸ hc
    obtain ⟨U, hU, hm, hi⟩ := exists_levelSixAnalyticOrbitJ_injOn_of_not_critical x hx'
    refine ⟨U, hU, fun y hy ↦ ?_, hi⟩
    have hxy : x = y := Classical.not_not.mp (fun hxy ↦ h ⟨x, y, hxy, hx, hy⟩)
    exact hxy ▸ hm
  · exact ⟨∅, isOpen_empty, fun x hx ↦ (hr ⟨x, hx⟩).elim, Set.injOn_empty _⟩
theorem singleOrbit_of_large_value : ∃ R : ℝ, ∀ c, R < ‖c‖ → c ∉ multipleOrbitValues := by
  obtain ⟨R, hR⟩ := levelSixAnalyticJ_large_fiber_single_orbit
  refine ⟨R, fun c hc ↦ ?_⟩
  rintro ⟨⟨z⟩, ⟨w⟩, hne, hz, hw⟩
  change levelSixAnalyticOrbitJ (levelSixAnalyticOrbitMk z) = c at hz
  change levelSixAnalyticOrbitJ (levelSixAnalyticOrbitMk w) = c at hw
  rw [levelSixAnalyticOrbitJ_mk] at hz hw
  obtain ⟨g, hg⟩ := hR (hz.symm ▸ hc) (hz.trans hw.symm)
  exact hne (Quotient.sound (show MulAction.orbitRel levelSixProjectiveGroup ℍ w z
    from ⟨g, hg⟩)).symm
theorem one_lt_complex_rank : 1 < Module.rank ℝ ℂ := by
  rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
  norm_num
theorem isEmpty_multipleOrbitValues : multipleOrbitValues = ∅ := by
  let D := levelSixCriticalValuesᶜ
  have hPath : IsPathConnected D :=
    countable_levelSixCriticalValues.isPathConnected_compl_of_one_lt_rank one_lt_complex_rank
  have hD : IsPreconnected D := hPath.isConnected.isPreconnected
  have hDense : Dense D := countable_levelSixCriticalValues.dense_compl ℝ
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
theorem injective_levelSixAnalyticOrbitJ : Function.Injective levelSixAnalyticOrbitJ := by
  intro x y h
  by_contra hne
  have hm : levelSixAnalyticOrbitJ x ∈ multipleOrbitValues := ⟨x, y, hne, rfl, h.symm⟩
  rwa [isEmpty_multipleOrbitValues] at hm
theorem levelSixAnalyticJ_eq_iff_projective (z w : ℍ) :
    levelSixAnalyticJ z = levelSixAnalyticJ w ↔
      ∃ g : levelSixProjectiveGroup, g.val z = w := by
  constructor
  · intro h
    have h' : levelSixAnalyticOrbitMk w = levelSixAnalyticOrbitMk z :=
      injective_levelSixAnalyticOrbitJ (by simpa only [levelSixAnalyticOrbitJ_mk] using h.symm)
    exact Quotient.exact h'
  · rintro ⟨g, hg⟩
    rw [← hg, levelSixAnalyticJ_invariant g.property]
end NewmanParity
end P22

section P23
namespace NewmanParity
open UpperHalfPlane
def levelSixFormEight : LevelSixCMForm 8 :=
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
theorem levelSixGammaVal_eq_one_or_neg_of_fix (g : CongruenceSubgroup.Gamma0 6) (z : ℍ)
    (hg : levelSixGammaPerm g z = z) : (g : SL(2, ℤ)) = 1 ∨ (g : SL(2, ℤ)) = -1 := by
  rw [levelSixGammaPerm_apply] at hg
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
theorem levelSixGammaPerm_eq_one_of_fix (g : CongruenceSubgroup.Gamma0 6) (z : ℍ)
    (hg : levelSixGammaPerm g z = z) : levelSixGammaPerm g = 1 := by
  apply Equiv.ext
  intro w
  rw [levelSixGammaPerm_apply, Equiv.Perm.one_apply]
  rcases levelSixGammaVal_eq_one_or_neg_of_fix g z hg with h | h <;> simp [h]
theorem card_levelSixOrdinaryCMStabilizer {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d) :
    Nat.card (levelSixOrdinaryCMStabilizer hd Q) = 1 := by
  have hone (g : levelSixOrdinaryCMStabilizer hd Q) : g = 1 := by
    obtain ⟨γ, hγ⟩ := (mem_levelSixOrdinaryProjectiveGroup_iff _).mp g.val.property
    have hfix := (mem_levelSixOrdinaryCMStabilizer_iff hd Q g.val).mp g.property
    rw [← hγ] at hfix
    exact Subtype.ext (Subtype.ext (hγ.symm.trans (levelSixGammaPerm_eq_one_of_fix γ _ hfix)))
  have : Subsingleton (levelSixOrdinaryCMStabilizer hd Q) :=
    ⟨fun g h ↦ (hone g).trans (hone h).symm⟩
  exact Nat.card_unique
theorem card_levelSixCMStabilizer_split {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (Q : LevelSixCMForm d) : Nat.card (levelSixCMStabilizer hd Q) = 1 := by
  rw [← card_levelSixOrdinaryCMStabilizer_eq_extended hd hD, card_levelSixOrdinaryCMStabilizer]
def reduceTwelve : ZMod 24 →+* ZMod 12 :=
  ZMod.castHom (show 12 ∣ 24 by decide) (ZMod 12)
end NewmanParity
end P24

section P25
open Complex UpperHalfPlane Filter
open scoped MatrixGroups Topology Manifold
namespace NewmanParity
variable {n : ℕ} {r : ℤ} {β : ZMod 12}
noncomputable def LevelSixEllipticMatrix.complexMobius
    (M : LevelSixEllipticMatrix n r β) (z : ℂ) : ℂ :=
  ((M.matrix 0 0 : ℂ) * z + (M.matrix 0 1 : ℂ)) /
    ((M.matrix 1 0 : ℂ) * z + (M.matrix 1 1 : ℂ))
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
noncomputable def levelSixDeterminantDiagonalFactor {n : ℕ} (hn : 0 < n)
    (c : LevelSixDeterminantCoset n) (z : ℍ) : ℂ :=
  Quotient.liftOn c (fun M : LevelSixDeterminantMatrix n ↦
    levelSixAnalyticJ z - levelSixAnalyticJ (M.realMatrix hn • z)) (by
    rintro M N ⟨g, hg⟩
    change g • N = M at hg
    rw [← hg, N.realMatrix_smul_smul hn g z, ← levelSixGammaPerm_apply,
      levelSixAnalyticJ_invariant (levelSixGammaPerm_mem g)])
@[simp] theorem levelSixDeterminantDiagonalFactor_mk {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) (z : ℍ) :
    levelSixDeterminantDiagonalFactor hn (Quotient.mk _ M) z =
      levelSixAnalyticJ z - levelSixAnalyticJ (M.realMatrix hn • z) := rfl
abbrev LevelSixMovingDeterminantCoset {n : ℕ} (hn : 0 < n) :=
  {c : LevelSixDeterminantCoset n // levelSixDeterminantDiagonalFactor hn c ≠ 0}
noncomputable def levelSixDeterminantDiagonalProduct {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ := by
  classical
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  let : Fintype (LevelSixMovingDeterminantCoset hn) := Fintype.ofFinite _
  exact ∏ c : LevelSixMovingDeterminantCoset hn, levelSixDeterminantDiagonalFactor hn c.val z
abbrev LevelSixDiagonalFixedWitness {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) (z : ℍ) :=
  {g : levelSixProjectiveGroup // g.val (M.realMatrix hn • z) = z}
noncomputable def levelSixDiagonalFixedWitnessEquivStabilizer {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) (z : ℍ) (g₀ : LevelSixDiagonalFixedWitness hn M z) :
    LevelSixDiagonalFixedWitness hn M z ≃ MulAction.stabilizer levelSixProjectiveGroup z where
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
end NewmanParity
end P27

section P28
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
def LevelSixDeterminantMatrix.mul {n m : ℕ}
    (A : LevelSixDeterminantMatrix n) (B : LevelSixDeterminantMatrix m) :
    LevelSixDeterminantMatrix (n * m) := by
  refine ⟨A.matrix * B.matrix, ?_, ?_⟩
  · rw [Matrix.det_mul, A.determinant, B.determinant, Nat.cast_mul]
  · rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left A.level _) (dvd_mul_of_dvd_right B.level _)
def levelSixAtkinDegree (atTwo atThree : Bool) : ℕ :=
  (if atTwo then 2 else 1) * (if atThree then 3 else 1)
theorem levelSixAtkinDegree_pos (b c : Bool) : 0 < levelSixAtkinDegree b c := by
  cases b <;> cases c <;> decide
theorem levelSixAtkinDegree_dvd_six (b c : Bool) : (levelSixAtkinDegree b c : ℤ) ∣ 6 := by
  cases b <;> cases c <;> decide
def levelSixAtkinIntegral (b c : Bool) :
    LevelSixDeterminantMatrix (levelSixAtkinDegree b c) := by
  cases b <;> cases c
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨!![3, -2; 6, -3], by decide, by decide⟩
  · exact ⟨!![2, -1; 6, -2], by decide, by decide⟩
  · exact ⟨!![0, -1; 6, -6], by decide, by decide⟩
theorem levelSixAtkinIntegral_diag_dvd (b c : Bool) (i : Fin 2) :
    (levelSixAtkinDegree b c : ℤ) ∣ (levelSixAtkinIntegral b c).matrix i i := by
  cases b <;> cases c <;> fin_cases i <;> decide
theorem levelSixAtkinIntegral_exists_mul {n : ℕ} (b c : Bool)
    (A : LevelSixDeterminantMatrix (levelSixAtkinDegree b c * n))
    (hA : ∀ i : Fin 2, (levelSixAtkinDegree b c : ℤ) ∣ A.matrix i i) :
    ∃ M : LevelSixDeterminantMatrix n, (levelSixAtkinIntegral b c).mul M = A := by
  classical
  let W := levelSixAtkinIntegral b c
  let e : ℤ := (levelSixAtkinDegree b c : ℤ)
  have he : e ≠ 0 := by
    change ((levelSixAtkinDegree b c : ℕ) : ℤ) ≠ 0
    exact_mod_cast (levelSixAtkinDegree_pos b c).ne'
  have ha₀ : e ∣ A.matrix 0 0 := hA 0
  have ha₁ : e ∣ A.matrix 1 1 := hA 1
  have ha₂ : e ∣ A.matrix 1 0 := (levelSixAtkinDegree_dvd_six b c).trans A.level
  have hw₀ : e ∣ W.matrix 0 0 := levelSixAtkinIntegral_diag_dvd b c 0
  have hw₁ : e ∣ W.matrix 1 1 := levelSixAtkinIntegral_diag_dvd b c 1
  have hw₂ : e ∣ W.matrix 1 0 := (levelSixAtkinDegree_dvd_six b c).trans W.level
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
  exact ⟨⟨D, hd, hl⟩, LevelSixDeterminantMatrix.ext hWD⟩
end NewmanParity
end P28

section P29
open Matrix UpperHalfPlane
open scoped MatrixGroups BigOperators
namespace NewmanParity
def gammaDeterminantOne (g : CongruenceSubgroup.Gamma0 6) :
    LevelSixDeterminantMatrix 1 :=
  ⟨g.val, g.val.det_coe, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)⟩
def determinantOneGamma (A : LevelSixDeterminantMatrix 1) : CongruenceSubgroup.Gamma0 6 :=
  ⟨⟨A.matrix, A.determinant⟩, CongruenceSubgroup.Gamma0_mem.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr A.level)⟩
def gammaRightMultiply {n : ℕ} (g : CongruenceSubgroup.Gamma0 6)
    (M : LevelSixDeterminantMatrix n) : LevelSixDeterminantMatrix n :=
  ⟨(M.mul (gammaDeterminantOne g)).matrix,
    by simpa only [mul_one] using (M.mul (gammaDeterminantOne g)).determinant,
    (M.mul (gammaDeterminantOne g)).level⟩
theorem gammaRightMultiply_smul {n : ℕ} (g h : CongruenceSubgroup.Gamma0 6)
    (M : LevelSixDeterminantMatrix n) :
    gammaRightMultiply g (h • M) = h • gammaRightMultiply g M := by
  apply LevelSixDeterminantMatrix.ext
  simp only [gammaRightMultiply, LevelSixDeterminantMatrix.smul_matrix,
    LevelSixDeterminantMatrix.mul, gammaDeterminantOne]
  exact Matrix.mul_assoc _ _ _
theorem gammaRightMultiply_inverse {n : ℕ} (g : CongruenceSubgroup.Gamma0 6)
    (M : LevelSixDeterminantMatrix n) : gammaRightMultiply g⁻¹ (gammaRightMultiply g M) = M := by
  apply LevelSixDeterminantMatrix.ext
  change M.matrix * (g.val : Matrix (Fin 2) (Fin 2) ℤ) *
    ((g.val⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = M.matrix
  rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
def gammaCosetRightEquiv {n : ℕ} (g : CongruenceSubgroup.Gamma0 6) :
    LevelSixDeterminantCoset n ≃ LevelSixDeterminantCoset n := by
  let f (g : CongruenceSubgroup.Gamma0 6) : LevelSixDeterminantCoset n →
      LevelSixDeterminantCoset n :=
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
abbrev genDegree (p : Bool) := levelSixAtkinDegree (!p) p
abbrev genMatrix (p : Bool) := levelSixAtkinIntegral (!p) p
theorem genDegree_pos (p : Bool) : 0 < genDegree p := levelSixAtkinDegree_pos (!p) p
theorem genMatrix_sq (p : Bool) :
    (genMatrix p).matrix * (genMatrix p).matrix = -(genDegree p : ℤ) • 1 := by
  cases p
  · change (!![2, -1; 6, -2] : Matrix (Fin 2) (Fin 2) ℤ) * !![2, -1; 6, -2] = (-2 : ℤ) • 1
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · change (!![3, -2; 6, -3] : Matrix (Fin 2) (Fin 2) ℤ) * !![3, -2; 6, -3] = (-3 : ℤ) • 1
    ext i j
    fin_cases i <;> fin_cases j <;> decide
def atkinRightProduct {n : ℕ} (p : Bool) (M : LevelSixDeterminantMatrix n) :
    LevelSixDeterminantMatrix (genDegree p * n) :=
  ⟨(M.mul (genMatrix p)).matrix, by
    rw [LevelSixDeterminantMatrix.mul, Matrix.det_mul, M.determinant, (genMatrix p).determinant,
      Nat.cast_mul, mul_comm], (M.mul (genMatrix p)).level⟩
theorem atkinRightProduct_diag {n : ℕ} (p : Bool) (M : LevelSixDeterminantMatrix n)
    (i : Fin 2) : (genDegree p : ℤ) ∣ (atkinRightProduct p M).matrix i i := by
  have hW := (levelSixAtkinDegree_dvd_six (!p) p).trans (genMatrix p).level
  have hM := (levelSixAtkinDegree_dvd_six (!p) p).trans M.level
  change (genDegree p : ℤ) ∣ (M.matrix * (genMatrix p).matrix) i i
  fin_cases i <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
  · exact dvd_add (dvd_mul_of_dvd_right (levelSixAtkinIntegral_diag_dvd (!p) p 0) _)
      (dvd_mul_of_dvd_right hW _)
  · exact dvd_add (dvd_mul_of_dvd_left hM _)
      (dvd_mul_of_dvd_right (levelSixAtkinIntegral_diag_dvd (!p) p 1) _)
noncomputable def LevelSixDeterminantMatrix.atkinConj {n : ℕ} (p : Bool)
    (M : LevelSixDeterminantMatrix n) : LevelSixDeterminantMatrix n :=
  Classical.choose (levelSixAtkinIntegral_exists_mul (!p) p (atkinRightProduct p M)
    (atkinRightProduct_diag p M))
theorem atkinConj_spec {n : ℕ} (p : Bool) (M : LevelSixDeterminantMatrix n) :
    (genMatrix p).matrix * (M.atkinConj p).matrix = M.matrix * (genMatrix p).matrix :=
  congrArg LevelSixDeterminantMatrix.matrix (Classical.choose_spec
    (levelSixAtkinIntegral_exists_mul (!p) p (atkinRightProduct p M) (atkinRightProduct_diag p M)))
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
theorem atkinConj_involutive {n : ℕ} (p : Bool) (M : LevelSixDeterminantMatrix n) :
    (M.atkinConj p).atkinConj p = M := by
  apply LevelSixDeterminantMatrix.ext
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
    (M : LevelSixDeterminantMatrix n) : ∃ h : CongruenceSubgroup.Gamma0 6,
      (g • M).atkinConj p = h • M.atkinConj p := by
  let G := gammaDeterminantOne g
  refine ⟨determinantOneGamma (G.atkinConj p), LevelSixDeterminantMatrix.ext ?_⟩
  apply atkinLeftMatrix_mul_injective p
  change (genMatrix p).matrix * ((g • M).atkinConj p).matrix =
    (genMatrix p).matrix * ((G.atkinConj p).matrix * (M.atkinConj p).matrix)
  rw [atkinConj_spec, ← Matrix.mul_assoc, atkinConj_spec, Matrix.mul_assoc, atkinConj_spec,
    ← Matrix.mul_assoc, LevelSixDeterminantMatrix.smul_matrix]
  rfl
noncomputable def atkinCosetEquiv {n : ℕ} (p : Bool) :
    LevelSixDeterminantCoset n ≃ LevelSixDeterminantCoset n := by
  let f : LevelSixDeterminantCoset n → LevelSixDeterminantCoset n :=
    Quotient.map (LevelSixDeterminantMatrix.atkinConj p) (by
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
end NewmanParity
end P30

section P31
open Matrix UpperHalfPlane ModularGroup
open scoped MatrixGroups
namespace NewmanParity
theorem LevelSixDeterminantMatrix.exists_triangular_reduction {n : ℕ} (hn : 0 < n)
    (A : LevelSixDeterminantMatrix n) :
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
structure LevelSixDeterminantCuspData (n : ℕ) where
  cusp : LevelSixCuspIndex
  a : ℕ
  b : ℕ
  d : ℕ
  a_pos : 0 < a
  b_lt_d : b < d
  det_eq : a * d = n
  width_dvd_a : cusp.width ∣ a
theorem LevelSixDeterminantCuspData.ext {n : ℕ} {x y : LevelSixDeterminantCuspData n} (hcusp : x.cusp = y.cusp) (ha : x.a = y.a) (hb : x.b = y.b) (hd : x.d = y.d) : x = y := by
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
def LevelSixDeterminantCuspData.representative {n : ℕ}
    (x : LevelSixDeterminantCuspData n) : LevelSixDeterminantMatrix n where
  matrix := (x.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) * !![(x.a : ℤ), x.b; 0, x.d]
  determinant := by
    rw [Matrix.det_mul, x.cusp.matrix.det_coe, one_mul, Matrix.det_fin_two_of, mul_zero, sub_zero]
    exact_mod_cast x.det_eq
  level := by
    change (6 : ℤ) ∣ ((x.cusp.matrix : Matrix (Fin 2) (Fin 2) ℤ) *
      hermiteRepresentative x.a x.b x.d) 1 0
    rw [lowerLeft_mul_hermite, x.cusp.dvd_lowerLeft_mul_iff]
    exact_mod_cast x.width_dvd_a
def LevelSixDeterminantCuspData.coset {n : ℕ} (x : LevelSixDeterminantCuspData n) :
    LevelSixDeterminantCoset n := Quotient.mk _ x.representative
theorem cuspData_injective {n : ℕ} :
    Function.Injective (LevelSixDeterminantCuspData.coset (n := n)) := by
  intro x y h
  obtain ⟨γ, hg⟩ := Quotient.exact h
  have hm : (γ.val : Matrix (Fin 2) (Fin 2) ℤ) * y.representative.matrix =
      x.representative.matrix := congrArg LevelSixDeterminantMatrix.matrix hg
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
  exact LevelSixDeterminantCuspData.ext hcp (by exact_mod_cast ha.symm)
    (by exact_mod_cast hb.symm) (by exact_mod_cast hd.symm)
theorem cuspData_surjective {n : ℕ} (hn : 0 < n) :
    Function.Surjective (LevelSixDeterminantCuspData.coset (n := n)) := by
  intro C
  obtain ⟨A⟩ := C
  obtain ⟨g, a, b, d, ha, hd, hb, hbd, had, hmat⟩ := A.exists_triangular_reduction hn
  obtain ⟨p, γ, hg⟩ := exists_LevelSixCuspIndex g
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
  let x : LevelSixDeterminantCuspData n := ⟨p, a, b, d, by exact_mod_cast ha,
    by exact_mod_cast hbd, by exact_mod_cast had, by
      exact_mod_cast (p.dvd_lowerLeft_mul_iff a).mp hpD⟩
  refine ⟨x, Quotient.sound ⟨γ⁻¹, ?_⟩⟩
  have hAx : γ • x.representative = A := by
    apply LevelSixDeterminantMatrix.ext
    rw [x.representative.smul_matrix, hmat, hg, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    rfl
  simp only [← hAx, inv_smul_smul]
noncomputable def levelSixDeterminantCuspDataEquiv {n : ℕ} (hn : 0 < n) :
    LevelSixDeterminantCuspData n ≃ LevelSixDeterminantCoset n :=
  Equiv.ofBijective _ ⟨cuspData_injective, cuspData_surjective hn⟩
@[simp] theorem levelSixDeterminantCuspDataEquiv_apply {n : ℕ} (hn : 0 < n)
    (x : LevelSixDeterminantCuspData n) : levelSixDeterminantCuspDataEquiv hn x = x.coset := by
  rfl
end NewmanParity
end P32

section P33
open Complex Filter ModularGroup UpperHalfPlane
open scoped BigOperators MatrixGroups
namespace NewmanParity
structure LevelSixDeterminantCuspBlock (n : ℕ) where
  i : Fin 4
  a : ℕ
  d : ℕ
  a_pos : 0 < a
  d_pos : 0 < d
  det_eq : a * d = n
  width_dvd_a : levelSixCuspWidth i ∣ a
theorem LevelSixDeterminantCuspBlock.ext {n : ℕ} {x y : LevelSixDeterminantCuspBlock n} (hi : x.i = y.i) (ha : x.a = y.a) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all
def LevelSixDeterminantCuspBlock.den {n : ℕ} (B : LevelSixDeterminantCuspBlock n) : ℕ :=
  B.d * levelSixCuspWidth B.i
theorem LevelSixDeterminantCuspBlock.den_pos {n : ℕ} (B : LevelSixDeterminantCuspBlock n) :
    0 < B.den := Nat.mul_pos B.d_pos (levelSixCuspWidth_pos B.i)
def LevelSixDeterminantCuspData.toBlock {n : ℕ} (x : LevelSixDeterminantCuspData n) :
    LevelSixDeterminantCuspBlock n :=
  ⟨x.cusp.val.1, x.a, x.d, x.a_pos, Nat.zero_lt_of_lt x.b_lt_d, x.det_eq, x.width_dvd_a⟩
def LevelSixDeterminantCuspData.toBlockShift {n : ℕ} (x : LevelSixDeterminantCuspData n) :
    Fin x.toBlock.den := ⟨x.b + x.d * x.cusp.val.2.val, by
  change x.b + x.d * x.cusp.val.2.val < x.d * levelSixCuspWidth x.cusp.val.1
  calc
    _ < x.d + x.d * x.cusp.val.2.val := Nat.add_lt_add_right x.b_lt_d _
    _ = x.d * (x.cusp.val.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left x.d (Nat.succ_le_of_lt x.cusp.property)⟩
def LevelSixDeterminantCuspBlock.toCuspData {n : ℕ} (B : LevelSixDeterminantCuspBlock n)
    (k : Fin B.den) : LevelSixDeterminantCuspData n := by
  have hk : k.val / B.d < levelSixCuspWidth B.i := by
    apply (Nat.div_lt_iff_lt_mul B.d_pos).mpr
    simpa only [LevelSixDeterminantCuspBlock.den, Nat.mul_comm] using k.isLt
  have hwidth : levelSixCuspWidth B.i ≤ 6 := Nat.le_of_dvd (by decide)
    (levelSixCuspWidth_dvd B.i)
  exact ⟨⟨(B.i, ⟨k.val / B.d, hk.trans_le hwidth⟩), hk⟩,
    B.a, k.val % B.d, B.d, B.a_pos, Nat.mod_lt _ B.d_pos, B.det_eq, B.width_dvd_a⟩
def levelSixDeterminantCuspBlockEquiv (n : ℕ) :
    LevelSixDeterminantCuspData n ≃ (Σ B : LevelSixDeterminantCuspBlock n, Fin B.den) where
  toFun x := ⟨x.toBlock, x.toBlockShift⟩
  invFun x := x.1.toCuspData x.2
  left_inv x := by
    apply LevelSixDeterminantCuspData.ext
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
      Σ B : LevelSixDeterminantCuspBlock n, Fin B.den) = ⟨B, k⟩
    congr 1
    exact Fin.ext (Nat.mod_add_div k.val B.d)
noncomputable def LevelSixDeterminantCuspBlock.point {n : ℕ} (B : LevelSixDeterminantCuspBlock n)
    (k : Fin B.den) (z : ℍ) : ℍ :=
  positiveAffine B.a k.val B.den (by exact_mod_cast B.a_pos) (by exact_mod_cast B.den_pos) z
noncomputable def levelSixDiagonalBlockIndexEquiv {n : ℕ} (hn : 0 < n) :
    (Σ B : LevelSixDeterminantCuspBlock n, Fin B.den) ≃ LevelSixDeterminantCoset n :=
  (levelSixDeterminantCuspBlockEquiv n).symm.trans (levelSixDeterminantCuspDataEquiv hn)
theorem finite_levelSixDeterminantCuspBlock {n : ℕ} (hn : 0 < n) :
    Finite (LevelSixDeterminantCuspBlock n) := by
  let : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  let e := levelSixDiagonalBlockIndexEquiv hn
  refine Finite.of_injective (fun B : LevelSixDeterminantCuspBlock n ↦ e ⟨B, ⟨0, B.den_pos⟩⟩)
    (fun _ _ h ↦ congrArg Sigma.fst (e.injective h))
noncomputable def levelSixDiagonalCuspBlockProduct {n : ℕ} (hn : 0 < n) (z : ℍ) : ℂ := by
  classical
  let : Finite (LevelSixDeterminantCuspBlock n) := finite_levelSixDeterminantCuspBlock hn
  let : Fintype (LevelSixDeterminantCuspBlock n) := Fintype.ofFinite _
  exact ∏ B : LevelSixDeterminantCuspBlock n, ∏ k : Fin B.den,
    if ¬ (B.a = B.den ∧ k.val = 0) then levelSixAnalyticJ z - levelSixAnalyticJ (B.point k z) else 1
end NewmanParity
end P33

section P34
open Complex Filter Function.Periodic Topology UpperHalfPlane
open scoped BigOperators
namespace NewmanParity
noncomputable def LevelSixDeterminantCuspBlock.phase {n : ℕ}
    (B : LevelSixDeterminantCuspBlock n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / B.den)
namespace LevelSixDeterminantCuspBlock
variable {n : ℕ} (B : LevelSixDeterminantCuspBlock n)
def poleOrder : ℕ := if B.a = B.den then B.den - 1 else max B.a B.den
noncomputable def reducedProduct (z : ℍ) : ℂ :=
  ∏ k : Fin B.den,
    if ¬ (B.a = B.den ∧ k.val = 0) then levelSixAnalyticJ z - levelSixAnalyticJ (B.point k z) else 1
noncomputable def cuspModel (q : ℂ) : ℂ :=
  if B.a < B.den then 1 - q ^ (B.den - B.a)
  else if B.den < B.a then q ^ (B.a - B.den) - 1
  else B.den
noncomputable def factorModel (k : Fin B.den) : ℂ → ℂ :=
  if B.a = B.den ∧ k.val = 0 then fun _ ↦ 1 else fun t ↦
    t ^ (max B.a B.den - B.den) - (B.phase⁻¹) ^ k.val * t ^ (max B.a B.den - B.a)
def factorPole (k : Fin B.den) : ℕ :=
  if B.a = B.den ∧ k.val = 0 then 0 else max B.a B.den
noncomputable def cuspLeading : ℂ :=
  if B.a < B.den then 1 else if B.den < B.a then -1 else B.den
noncomputable def cuspLinear : ℂ :=
  if B.a + 1 = B.den then -1 else if B.den + 1 = B.a then 1 else 0
end LevelSixDeterminantCuspBlock
end NewmanParity
end P34

section P35
open Complex Filter Function.Periodic Matrix Topology UpperHalfPlane
open scoped MatrixGroups Manifold
namespace NewmanParity
noncomputable def levelThreeAnalyticTDouble (z : ℍ) : ℂ :=
  (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 12
noncomputable def levelSixOrdinaryEta (z : ℍ) : ℂ :=
  levelThreeAnalyticTDouble z / levelSixAnalyticU z
noncomputable def ordinaryEtaTwo (z : ℍ) : ℂ :=
  levelThreeAnalyticT z / levelSixAnalyticU z
theorem levelSixOrdinaryEta_eq_etaRatio (z : ℍ) :
    levelSixOrdinaryEta z = (ModularForm.eta (2 * (z : ℂ)) / ModularForm.eta (6 * (z : ℂ))) ^ 8 *
      (ModularForm.eta (3 * (z : ℂ)) / ModularForm.eta (z : ℂ)) ^ 4 := by
  have h₁ := ModularForm.eta_ne_zero z.coe_im_pos
  have h₂ : ModularForm.eta (2 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 2 (by norm_num)
  have h₃ : ModularForm.eta (3 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 3 (by norm_num)
  have h₆ : ModularForm.eta (6 * (z : ℂ)) ≠ 0 := by
    simpa using eta_pos_scale_ne_zero z 6 (by norm_num)
  unfold levelSixOrdinaryEta levelThreeAnalyticTDouble levelSixAnalyticU
  field_simp [h₁, h₂, h₃, h₆]
theorem levelSixOrdinaryEta_smul (γ : SL(2, ℤ)) (hγ : (6 : ℤ) ∣ γ 1 0) (z : ℍ) :
    levelSixOrdinaryEta (γ • z) = levelSixOrdinaryEta z := by
  simp only [levelSixOrdinaryEta, levelThreeAnalyticTDouble, levelThreeAnalyticT_double_smul γ hγ,
    levelSixAnalyticU_smul γ hγ]
theorem ordinaryEta_mul_two (z : ℍ) :
    levelSixOrdinaryEta z * ordinaryEtaTwo z = levelSixAnalyticU z := by
  have hU := levelSixAnalyticU_ne_zero z
  unfold levelSixOrdinaryEta ordinaryEtaTwo
  have hp : levelThreeAnalyticT z * levelThreeAnalyticTDouble z = levelSixAnalyticU z ^ 3 :=
    levelThreeAnalyticT_mul_double z
  rw [div_mul_div_comm, mul_comm (levelThreeAnalyticTDouble z), hp]
  field_simp
theorem ordinaryEta_add_two (z : ℍ) :
    levelSixOrdinaryEta z + ordinaryEtaTwo z = levelSixAnalyticU z + 9 := by
  have hU := levelSixAnalyticU_ne_zero z
  unfold levelSixOrdinaryEta ordinaryEtaTwo
  have hs : levelThreeAnalyticT z + levelThreeAnalyticTDouble z =
      levelSixAnalyticU z ^ 2 + 9 * levelSixAnalyticU z := levelThreeAnalyticT_sum_double z
  rw [← add_div, add_comm (levelThreeAnalyticTDouble z), hs]
  field_simp
theorem levelSixOrdinaryEta_ne_zero (z : ℍ) : levelSixOrdinaryEta z ≠ 0 :=
  div_ne_zero (analyticT_double_ne_zero z) (levelSixAnalyticU_ne_zero z)
theorem levelSixOrdinaryEta_ne_one (z : ℍ) : levelSixOrdinaryEta z ≠ 1 := by
  intro h
  have hm := ordinaryEta_mul_two z
  have hs := ordinaryEta_add_two z
  rw [h, one_mul] at hm
  rw [h, hm] at hs
  have he : (1 : ℂ) = 9 := by linear_combination hs
  norm_num at he
theorem ordinaryEtaTwo_eq_ratio (z : ℍ) :
    ordinaryEtaTwo z = (levelSixOrdinaryEta z - 9) / (levelSixOrdinaryEta z - 1) := by
  apply (eq_div_iff (sub_ne_zero.mpr (levelSixOrdinaryEta_ne_one z))).mpr
  linear_combination ordinaryEta_mul_two z - ordinaryEta_add_two z
theorem levelSixAnalyticU_eq_ordinaryEta (z : ℍ) :
    levelSixAnalyticU z = levelSixOrdinaryEta z * (levelSixOrdinaryEta z - 9) /
      (levelSixOrdinaryEta z - 1) := by
  rw [← ordinaryEta_mul_two z, ordinaryEtaTwo_eq_ratio z, mul_div_assoc]
theorem ordinaryEta_atkinTwo (z : ℍ) :
    levelSixOrdinaryEta (levelSixAtkinLehnerTwo z) = ordinaryEtaTwo z := by
  simp only [levelSixOrdinaryEta, ordinaryEtaTwo, levelThreeAnalyticTDouble,
    levelThreeAnalyticT_double_atkinLehnerTwo, levelSixAnalyticU_atkinLehnerTwo]
theorem ordinaryEta_atkinThree (z : ℍ) :
    levelSixOrdinaryEta (levelSixAtkinLehnerThree z) = 9 / levelSixOrdinaryEta z := by
  have hU := levelSixAnalyticU_ne_zero z
  have hT : levelThreeAnalyticTDouble z ≠ 0 := analyticT_double_ne_zero z
  have hd : levelThreeAnalyticTDouble (levelSixAtkinLehnerThree z) =
      3 ^ (6 : ℕ) / levelThreeAnalyticTDouble z := levelThreeAnalyticT_double_atkinLehnerThree z
  rw [levelSixOrdinaryEta, hd, levelSixAnalyticU_atkinLehnerThree, levelSixOrdinaryEta]
  field_simp [hU, hT]
  ring
theorem levelSixOrdinaryEta_atkinTwo (z : ℍ) :
    levelSixOrdinaryEta (levelSixAtkinLehnerTwo z) =
      (levelSixOrdinaryEta z - 9) / (levelSixOrdinaryEta z - 1) :=
  (ordinaryEta_atkinTwo z).trans (ordinaryEtaTwo_eq_ratio z)
theorem levelSixOrdinaryEta_atkinThree (z : ℍ) :
    levelSixOrdinaryEta (levelSixAtkinLehnerThree z) = 9 / levelSixOrdinaryEta z :=
  ordinaryEta_atkinThree z
theorem ordinaryEta_fricke (z : ℍ) :
    levelSixOrdinaryEta (levelSixFricke z) = 9 / ordinaryEtaTwo z := by
  have hU := levelSixAnalyticU_ne_zero z
  have hT := levelThreeAnalyticT_ne_zero z
  rw [levelSixFricke_eq_atkinLehner_comp, ordinaryEta_atkinTwo]
  simp only [ordinaryEtaTwo, levelThreeAnalyticT_atkinLehnerThree,
    levelSixAnalyticU_atkinLehnerThree]
  rw [levelThreeAnalyticT_smul _ (by simp) z, levelSixAnalyticU_smul _ (by simp) z]
  field_simp [hU, hT]
  ring
theorem levelSixOrdinaryEta_fricke (z : ℍ) :
    levelSixOrdinaryEta (levelSixFricke z) =
      9 * (levelSixOrdinaryEta z - 1) / (levelSixOrdinaryEta z - 9) := by
  rw [ordinaryEta_fricke, ordinaryEtaTwo_eq_ratio, div_div_eq_mul_div]
noncomputable def levelSixOrdinaryX (z : ℍ) : ℂ :=
  levelSixOrdinaryEta z - 7 / 2
noncomputable def levelSixOrdinaryRegularEta (t : ℂ) : ℂ :=
  etaRatioAnalytic 2 t ^ 12 / levelSixRegularAnalyticU t
theorem mdifferentiable_levelSixOrdinaryEta : MDiff levelSixOrdinaryEta := by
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
    exact levelSixOrdinaryEta_eq_etaRatio ⟨v, hv⟩
  · rw [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact levelSixOrdinaryEta_eq_etaRatio ⟨w, hw⟩
noncomputable def levelSixOrdinaryFiniteCuspValue (i : Fin 3) : ℂ :=
  ![-5 / 2, -7 / 2, 11 / 2] i
noncomputable def levelSixOrdinaryFiniteCuspFactor (i : Fin 3) (t : ℂ) : ℂ :=
  ![-8 / (levelSixOrdinaryRegularEta t - t), 9 / levelSixOrdinaryRegularEta t,
    72 / (levelSixOrdinaryRegularEta t - 9 * t)] i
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
    let g : levelSixProjectiveGroup := ⟨levelSixGammaPerm γ, levelSixGammaPerm_mem γ⟩
    exact continuous_const_smul g
abbrev LevelSixOrdinaryOrbit := Quotient (MulAction.orbitRel (CongruenceSubgroup.Gamma0 6) ℍ)
theorem ordinaryOrbit_t2 : T2Space LevelSixOrdinaryOrbit := by
  let := gamma0Six_properlyDiscontinuous
  let := gamma0Six_continuousConstSMul
  infer_instance
noncomputable def levelSixOrdinaryOrbitEta : LevelSixOrdinaryOrbit → ℂ :=
  Quotient.lift levelSixOrdinaryEta (by
    rintro z w ⟨γ, hγ⟩
    change γ.val • w = z at hγ
    rw [← hγ, levelSixOrdinaryEta_smul _
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property))])
@[simp] theorem levelSixOrdinaryOrbitEta_mk (z : ℍ) :
    levelSixOrdinaryOrbitEta (Quotient.mk _ z) = levelSixOrdinaryEta z := rfl
theorem ordinaryEta_T_inv (z : ℍ) : levelSixOrdinaryEta (T⁻¹ • z) = levelSixOrdinaryEta z :=
  levelSixOrdinaryEta_smul _ (by simp) z
theorem ordinaryEta_normalForm (z : ℍ) (b c : Bool) :
    levelSixOrdinaryEta (levelSixAtkinRepresentative b c z) =
      match b, c with
      | false, false => levelSixOrdinaryEta z
      | true, false => (levelSixOrdinaryEta z - 9) / (levelSixOrdinaryEta z - 1)
      | false, true => 9 / levelSixOrdinaryEta z
      | true, true => 9 * (levelSixOrdinaryEta z - 1) / (levelSixOrdinaryEta z - 9) := by
  cases b <;> cases c
  · simp [levelSixAtkinRepresentative_zero]
  · simpa [levelSixAtkinRepresentative, optionalAtkin, levelSixAtkinPerm_true_apply] using
      levelSixOrdinaryEta_atkinThree z
  · simpa [levelSixAtkinRepresentative_two, levelSixAtkinPerm_false_apply] using
      levelSixOrdinaryEta_atkinTwo z
  · have h := levelSixOrdinaryEta_fricke (T⁻¹ • z)
    rw [ordinaryEta_T_inv] at h
    simpa [levelSixFricke_eq_atkinLehner_comp, mul_smul,
      levelSixAtkinRepresentative, optionalAtkin, Equiv.Perm.mul_apply,
      levelSixAtkinPerm_false_apply, levelSixAtkinPerm_true_apply] using h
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
    (h : levelSixOrdinaryEta (levelSixAtkinRepresentative b c z) = levelSixOrdinaryEta z)
    (hex : levelSixOrdinaryEta z ∉ ordinaryExceptionalValues) : b = false ∧ c = false := by
  rw [ordinaryEta_normalForm] at h
  by_contra hn
  apply hex
  change atkinFixedPolynomial.eval (levelSixOrdinaryEta z) = 0
  set t := levelSixOrdinaryEta z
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
    (he : levelSixOrdinaryEta z = levelSixOrdinaryEta w)
    (hex : levelSixOrdinaryEta z ∉ ordinaryExceptionalValues) :
    (Quotient.mk _ w : LevelSixOrdinaryOrbit) = Quotient.mk _ z := by
  have hU : levelSixAnalyticU z = levelSixAnalyticU w := by
    simp only [levelSixAnalyticU_eq_ordinaryEta, he]
  have hJ : levelSixAnalyticJ z = levelSixAnalyticJ w := by
    simp only [levelSixAnalyticJ, hU]
  obtain ⟨g, hg⟩ := (levelSixAnalyticJ_eq_iff_projective z w).mp hJ
  obtain ⟨γ, b, c, hγ⟩ := levelSixProjectiveGroup_normalForm g.property
  rw [hγ, Equiv.Perm.mul_apply, levelSixGammaPerm_apply] at hg
  have hmem : (6 : ℤ) ∣ γ.val 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property)
  have h : levelSixOrdinaryEta (levelSixAtkinRepresentative b c z) = levelSixOrdinaryEta z :=
    (levelSixOrdinaryEta_smul _ hmem _).symm.trans ((congrArg _ hg).trans he.symm)
  obtain ⟨rfl, rfl⟩ := atkin_is_identity_of_not_exceptional z b c h hex
  rw [levelSixAtkinRepresentative_zero, Equiv.Perm.one_apply] at hg
  exact Quotient.sound (show MulAction.orbitRel (CongruenceSubgroup.Gamma0 6) ℍ w z from
    ⟨γ, hg⟩)
theorem isOpenMap_levelSixOrdinaryEta : IsOpenMap levelSixOrdinaryEta := by
  have hpre : IsPreconnected upperHalfPlaneSet :=
    (convex_halfSpace_im_gt 0).isPreconnected
  have hA : AnalyticOnNhd ℂ (levelSixOrdinaryEta ∘ ofComplex) upperHalfPlaneSet :=
    (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_levelSixOrdinaryEta).analyticOnNhd
      isOpen_upperHalfPlaneSet
  have hnot : ¬ ∃ c : ℂ, ∀ w ∈ upperHalfPlaneSet, (levelSixOrdinaryEta ∘ ofComplex) w = c := by
    rintro ⟨c, hc⟩
    have hU (z : ℍ) : levelSixAnalyticU z = c * (c - 9) / (c - 1) := by
      rw [levelSixAnalyticU_eq_ordinaryEta,
        show levelSixOrdinaryEta z = c by simpa using hc (z : ℂ) z.coe_im_pos]
    have hJ : levelSixAnalyticJ = fun _ ↦ c * (c - 9) / (c - 1) + 4 +
        81 / (c * (c - 9) / (c - 1)) := by
      funext z
      rw [levelSixAnalyticJ, hU]
    have h := isOpenMap_levelSixAnalyticJ.isOpen_range
    rw [hJ, Set.range_const] at h
    exact (not_isOpen_singleton _ h)
  have h := (hA.is_constant_or_isOpen hpre).resolve_left hnot
  intro V hV
  have hV' := h (((↑) : ℍ → ℂ) '' V) (by rintro _ ⟨z, _, rfl⟩; exact z.coe_im_pos)
    (isOpenEmbedding_coe.isOpenMap V hV)
  simpa [image_image, Function.comp_def, ofComplex_apply] using hV'
theorem isOpenMap_levelSixOrdinaryOrbitEta : IsOpenMap levelSixOrdinaryOrbitEta := by
  let := gamma0Six_continuousConstSMul
  let mk : ℍ → LevelSixOrdinaryOrbit := Quotient.mk _
  have hmk : IsOpenQuotientMap mk := MulAction.isOpenQuotientMap_quotientMk
  intro V hV
  have h := isOpenMap_levelSixOrdinaryEta (mk ⁻¹' V) (hV.preimage hmk.continuous)
  have he : levelSixOrdinaryEta '' (mk ⁻¹' V) = levelSixOrdinaryOrbitEta '' V := by
    ext c
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mk z, hz, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, rfl⟩ := hmk.surjective x
      exact ⟨z, hx, rfl⟩
  rwa [he] at h
theorem injective_levelSixOrdinaryOrbitEta : Function.Injective levelSixOrdinaryOrbitEta := by
  let := ordinaryOrbit_t2
  intro x y he
  by_contra hn
  obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation hn
  let W := (levelSixOrdinaryOrbitEta '' U) ∩ (levelSixOrdinaryOrbitEta '' V)
  have hW : IsOpen W := (isOpenMap_levelSixOrdinaryOrbitEta _ hU).inter
    (isOpenMap_levelSixOrdinaryOrbitEta _ hV)
  have hne : W.Nonempty := ⟨_, ⟨x, hx, rfl⟩, ⟨y, hy, he.symm⟩⟩
  obtain ⟨c, ⟨⟨⟨z⟩, hz, hzc⟩, ⟨⟨w⟩, hw, hwc⟩⟩, hc⟩ :=
    (ordinaryExceptionalValues_finite.countable.dense_compl ℝ).inter_open_nonempty _ hW hne
  change levelSixOrdinaryEta z = c at hzc
  change levelSixOrdinaryEta w = c at hwc
  change (⟦z⟧ : LevelSixOrdinaryOrbit) ∈ U at hz
  change (⟦w⟧ : LevelSixOrdinaryOrbit) ∈ V at hw
  have h := eq_ordinaryOrbit_of_not_exceptional z w (hzc.trans hwc.symm) (hzc.symm ▸ hc)
  exact (Set.disjoint_left.mp hUV hz) (h ▸ hw)
theorem levelSixOrdinaryEta_eq_iff_gamma0 (z w : ℍ) :
    levelSixOrdinaryEta z = levelSixOrdinaryEta w ↔
      ∃ γ : CongruenceSubgroup.Gamma0 6, γ.val • z = w := by
  constructor
  · intro h
    exact Quotient.exact (injective_levelSixOrdinaryOrbitEta
      (show levelSixOrdinaryOrbitEta (Quotient.mk _ w) =
        levelSixOrdinaryOrbitEta (Quotient.mk _ z) from h.symm))
  · rintro ⟨γ, rfl⟩
    exact (levelSixOrdinaryEta_smul _
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp γ.property))
      _).symm
end NewmanParity
end P36

section P37
namespace NewmanParity
open Filter UpperHalfPlane EisensteinSeries
open scoped Topology ArithmeticFunction.sigma
noncomputable def E4SeriesInt : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n = 0 then 1 else 240 * (σ 3 n : ℤ)
theorem map_E4SeriesInt_complex :
    PowerSeries.map (Int.castRingHom ℂ) E4SeriesInt = qExpansion 1 ModularForm.E₄ := by
  ext n
  have h := E_qExpansion_coeff (k := 4) (by decide) ⟨2, rfl⟩ n
  change (qExpansion 1 ModularForm.E₄).coeff n = _ at h
  rw [PowerSeries.coeff_map, E4SeriesInt, PowerSeries.coeff_mk, h]
  split_ifs <;>
    norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]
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
end P37

section P38
open Complex Filter ModularForm PowerSeries UpperHalfPlane
open scoped Topology ArithmeticFunction.sigma
namespace NewmanParity
noncomputable def modularJ (z : ℍ) : ℂ := E₄ z ^ 3 / discriminant z
noncomputable def levelThreeSourceJ (t : ℂ) : ℂ :=
  (t + 27) * (t + 243) ^ 3 / t ^ 3
noncomputable def levelThreeTargetJ (t : ℂ) : ℂ :=
  (t + 27) * (t + 3) ^ 3 / t
noncomputable def q (z : ℍ) : ℂ := Function.Periodic.qParam 1 (z : ℂ)
theorem q_ne_zero (z : ℍ) : q z ≠ 0 :=
  Function.Periodic.qParam_ne_zero _
theorem q_tendsto_zero : Tendsto q atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty zero_lt_one
theorem q_scale_three (z : ℍ) :
    q (scalePoint 3 (by decide) z) = q z ^ 3 := by
  unfold q Function.Periodic.qParam
  rw [coe_scalePoint, ← exp_nat_mul]
  congr 1
  push_cast
  ring
noncomputable def A (r : ℂ) : ℂ :=
  cuspFunction 1 E₄ r ^ 3 / etaProductAnalytic r ^ 24
noncomputable def B (r : ℂ) : ℂ := etaRatioAnalytic 1 r ^ 12
theorem etaProduct_zero : etaProductAnalytic 0 = 1 := by
  simp [etaProductAnalytic]
theorem analyticAt_etaProduct : AnalyticAt ℂ etaProductAnalytic 0 :=
  differentiableOn_etaProductAnalytic.analyticAt (Metric.isOpen_ball.mem_nhds (by simp))
theorem analyticAt_E4 : AnalyticAt ℂ (cuspFunction 1 E₄) 0 :=
  ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
theorem analyticAt_A : AnalyticAt ℂ A 0 :=
  (analyticAt_E4.fun_pow 3).fun_div (analyticAt_etaProduct.fun_pow 24)
    (by simp [etaProduct_zero])
theorem analyticAt_B : AnalyticAt ℂ B 0 :=
  (analyticAt_etaRatioAnalytic 1 one_ne_zero).fun_pow 12
theorem q_mul_modularJ (z : ℍ) : q z * modularJ z = A (q z) := by
  have hq : ‖q z‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos z.coe_im_pos
  have hΔ : discriminant z = q z * etaProductAnalytic (q z) ^ 24 := by
    rw [ModularForm.discriminant_eq_q_prod]
    rw [etaProductAnalytic, ← (ModularForm.multipliable_one_sub_pow hq).tprod_pow]
    rfl
  have hE : cuspFunction 1 E₄ (q z) = E₄ z := by
    unfold q
    exact SlashInvariantFormClass.eq_cuspFunction E₄ z one_mem_strictPeriods_SL one_ne_zero
  rw [modularJ, A, hΔ, hE, ← mul_div_assoc, mul_div_mul_left _ _ (q_ne_zero z)]
theorem q_mul_levelThreeAnalyticT (z : ℍ) :
    q z * levelThreeAnalyticT z = B (q z) := qParam_mul_levelThreeAnalyticT z
theorem complexTaylor_E4 :
    complexTaylor (cuspFunction 1 E₄) =
      PowerSeries.map (Int.castRingHom ℂ) E4SeriesInt := by
  rw [map_E4SeriesInt_complex]
  ext n
  rw [coeff_complexTaylor, qExpansion_coeff, div_eq_mul_inv, mul_comm]
theorem etaProduct_coeff_one : (etaProduct ℂ).coeff 1 = -1 := by
  have h := PowerSeries.coeff_pentagonalSeries_pentagonal ℂ (1 : ℤ)
  rw [show pentagonal 1 = 1 by norm_num [pentagonal_def] <;> rfl] at h
  simpa [etaProduct] using h
theorem etaProduct_coeff_two : (etaProduct ℂ).coeff 2 = -1 := by
  have h := PowerSeries.coeff_pentagonalSeries_pentagonal ℂ (-1 : ℤ)
  rw [show pentagonal (-1) = 2 by norm_num [pentagonal_def] <;> rfl] at h
  simpa [etaProduct] using h
theorem coeff_two_pow_of_constantCoeff_one (F : PowerSeries ℂ)
    (hF : F.constantCoeff = 1) (n : ℕ) :
    (F ^ n).coeff 2 = (n : ℂ) * F.coeff 2 +
      (n : ℂ) * ((n : ℂ) - 1) / 2 * (F.coeff 1) ^ 2 := by
  induction n with
  | zero => simp [PowerSeries.coeff_one]
  | succ n ih =>
    rw [pow_succ, coeff_two_mul_complex, ih, coeff_one_pow, hF]
    simp only [map_pow, hF, one_pow, mul_one, one_mul, Nat.cast_succ]
    ring
theorem A_coeffs :
    (complexTaylor A).constantCoeff = 1 ∧ (complexTaylor A).coeff 1 = 744 ∧
      (complexTaylor A).coeff 2 = 196884 := by
  let P := (complexTaylor etaProductAnalytic) ^ 24
  let Q := (complexTaylor (cuspFunction 1 E₄)) ^ 3
  have he : complexTaylor A * P = Q := by
    dsimp only [P, Q]
    rw [← complexTaylor_pow analyticAt_etaProduct, ← complexTaylor_pow analyticAt_E4,
      ← complexTaylor_mul analyticAt_A (analyticAt_etaProduct.fun_pow 24)]
    apply complexTaylor_eq_of_eventuallyEq
    filter_upwards [analyticAt_etaProduct.continuousAt.eventually_ne
      (show etaProductAnalytic 0 ≠ 0 by simp [etaProduct_zero])] with r hr
    exact div_mul_cancel₀ _ (pow_ne_zero _ hr)
  have hp0 : P.constantCoeff = 1 := by simp [P, complexTaylor_etaProductAnalytic]
  have hp1 : P.coeff 1 = -24 := by
    norm_num [P, complexTaylor_etaProductAnalytic, coeff_one_pow, etaProduct_coeff_one]
  have hE0 : (complexTaylor (cuspFunction 1 E₄)).constantCoeff = 1 := by
    rw [complexTaylor_E4, ← congrFun PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  have hq0 : Q.constantCoeff = 1 := by simp [Q, hE0]
  have hq1 : Q.coeff 1 = 720 := by
    dsimp only [Q]
    rw [coeff_one_pow, hE0, complexTaylor_E4, PowerSeries.coeff_map, coeff_one_E4SeriesInt]
    norm_num
  have h0 := congrArg PowerSeries.constantCoeff he
  rw [map_mul, hp0, mul_one, hq0] at h0
  refine ⟨h0, ?_⟩
  have h1 := congrArg (PowerSeries.coeff 1) he
  rw [coeff_one_mul, hp0, hp1, hq1, h0] at h1
  have hA1 : (complexTaylor A).coeff 1 = 744 := by linear_combination h1
  refine ⟨hA1, ?_⟩
  have hp2 : P.coeff 2 = 252 := by
    dsimp only [P]
    rw [coeff_two_pow_of_constantCoeff_one _ (by simp [complexTaylor_etaProductAnalytic]),
      complexTaylor_etaProductAnalytic, etaProduct_coeff_one, etaProduct_coeff_two]
    norm_num
  have hE2 : (complexTaylor (cuspFunction 1 E₄)).coeff 2 = 2160 := by
    rw [complexTaylor_E4, PowerSeries.coeff_map]
    have h : E4SeriesInt.coeff 2 = 2160 := by
      norm_num [E4SeriesInt, show (σ 3 2 : ℕ) = 9 by decide +kernel]
    rw [h]
    norm_num
  have hq2 : Q.coeff 2 = 179280 := by
    dsimp only [Q]
    rw [coeff_two_pow_of_constantCoeff_one _ hE0, hE2,
      complexTaylor_E4, PowerSeries.coeff_map, coeff_one_E4SeriesInt]
    norm_num
  have h2 := congrArg (PowerSeries.coeff 2) he
  rw [coeff_two_mul_complex, hp0, hp1, hp2, hq2, h0, hA1] at h2
  linear_combination h2
theorem B_coeffs :
    (complexTaylor B).constantCoeff = 1 ∧ (complexTaylor B).coeff 1 = -12 ∧
      (complexTaylor B).coeff 2 = 54 := by
  have h : complexTaylor B = etaRatio ℂ ^ 12 := by
    unfold B
    rw [complexTaylor_pow (analyticAt_etaRatioAnalytic 1 one_ne_zero),
      complexTaylor_etaRatioAnalytic 1 one_ne_zero, expand_one_apply]
  rw [h]
  have h1 (n : ℕ) : ((etaRatio ℂ) ^ n).coeff 1 = -(n : ℂ) := by
    simp [coeff_one_pow, coeff_one_etaRatio]
  refine ⟨by simp, h1 12, ?_⟩
  have hs (m n : ℕ) :
      (etaRatio ℂ ^ (m+n)).coeff 2 =
        (etaRatio ℂ ^ m).coeff 2 + (m : ℂ) * (n : ℂ) + (etaRatio ℂ ^ n).coeff 2 := by
    rw [pow_add, coeff_two_mul_complex, h1, h1]
    simp only [map_pow, constantCoeff_etaRatio, one_pow, mul_one, one_mul, neg_mul_neg]
    ring
  have h2 : (etaRatio ℂ ^ 2).coeff 2 = -1 := by
    rw [show (2 : ℕ) = 1+1 by decide, hs]
    norm_num [coeff_two_etaRatio_complex]
  have h4 : (etaRatio ℂ ^ 4).coeff 2 = 2 := by
    rw [show (4 : ℕ) = 2+2 by decide, hs, h2]
    norm_num
  have h8 : (etaRatio ℂ ^ 8).coeff 2 = 20 := by
    rw [show (8 : ℕ) = 4+4 by decide, hs, h4]
    norm_num
  rw [show (12 : ℕ) = 8+4 by decide, hs, h8, h4]
  norm_num
theorem exists_A_tail :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a 0 ∧
      ∀ᶠ r in 𝓝 (0 : ℂ), A r = 1 + 744 * r + r ^ 2 * a r := by
  obtain ⟨a, ha, he⟩ := analyticAt_A.exists_eventuallyEq_sum_add_pow_mul 2
  refine ⟨a, ha, he.mono fun r hr ↦ hr.trans ?_⟩
  have h0 : A 0 = 1 := by
    simpa [← coeff_zero_eq_constantCoeff] using A_coeffs.1
  have h1 : iteratedDeriv 1 A 0 = 744 := by
    have h := A_coeffs.2.1
    rw [coeff_complexTaylor] at h
    norm_num at h
    simpa using h
  simp [Finset.sum_range_succ, h0, h1, smul_eq_mul, mul_comm]
theorem exists_B_tail :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b 0 ∧
      ∀ᶠ r in 𝓝 (0 : ℂ), B r = 1 - 12 * r + 54 * r ^ 2 + r ^ 3 * b r := by
  obtain ⟨b, hb, he⟩ := analyticAt_B.exists_eventuallyEq_sum_add_pow_mul 3
  refine ⟨b, hb, he.mono fun r hr ↦ hr.trans ?_⟩
  have h0 : B 0 = 1 := by
    simpa [← coeff_zero_eq_constantCoeff] using B_coeffs.1
  have h1 : iteratedDeriv 1 B 0 = -12 := by
    have h := B_coeffs.2.1
    rw [coeff_complexTaylor] at h
    norm_num at h
    simpa using h
  have h2 : iteratedDeriv 2 B 0 = 108 := by
    have h := B_coeffs.2.2
    rw [coeff_complexTaylor] at h
    norm_num [Nat.factorial] at h
    linear_combination 2 * h
  simp [Finset.sum_range_succ, h0, h1, h2, Nat.factorial, smul_eq_mul]
  ring
theorem levelThreeAnalyticT_inv_tendsto_at_cusp :
    Tendsto (fun z ↦ (levelThreeAnalyticT z)⁻¹) atImInfty (𝓝 0) := by
  have hb : B 0 = 1 := by simp [B, etaRatioAnalytic, etaProduct_zero]
  have hB := analyticAt_B.continuousAt.tendsto.comp q_tendsto_zero
  rw [hb] at hB
  have h := q_tendsto_zero.div hB one_ne_zero
  simp only [zero_div, Function.comp_def] at h
  apply h.congr
  intro z
  change q z / B (q z) = _
  rw [q_mul_levelThreeAnalyticT z |>.symm, div_mul_eq_div_div,
    div_self (q_ne_zero z), one_div]
theorem levelThreeSourceJ_laurent {t : ℂ} (ht : t ≠ 0) :
    levelThreeSourceJ t = t + 756 + 196830 * t⁻¹ +
      19131876 * (t⁻¹) ^ 2 + 387420489 * (t⁻¹) ^ 3 := by
  unfold levelThreeSourceJ
  field_simp [ht]
  ring
theorem levelThreeTargetJ_laurent {t : ℂ} (ht : t ≠ 0) :
    levelThreeTargetJ t = t ^ 3 + 36 * t ^ 2 + 270 * t + 756 + 729 * t⁻¹ := by
  unfold levelThreeTargetJ
  field_simp [ht]
  ring
theorem tendsto_modularJ_sub_levelThreeSourceJ :
    Tendsto (fun z ↦ modularJ z - levelThreeSourceJ (levelThreeAnalyticT z))
      atImInfty (𝓝 0) := by
  obtain ⟨a, ha, hea⟩ := exists_A_tail
  obtain ⟨b, hb, heb⟩ := exists_B_tail
  let R (z : ℍ) := q z * a (q z) - 54 * q z - q z ^ 2 * b (q z)
  have hR : Tendsto R atImInfty (𝓝 0) := by
    have ha' := ha.continuousAt.tendsto.comp q_tendsto_zero
    have hb' := hb.continuousAt.tendsto.comp q_tendsto_zero
    simpa only [R, Function.comp_def, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
      using ((q_tendsto_zero.mul ha').sub (q_tendsto_zero.const_mul 54)).sub
        ((q_tendsto_zero.pow 2).mul hb')
  have hi := levelThreeAnalyticT_inv_tendsto_at_cusp
  have h := ((hR.sub (hi.const_mul 196830)).sub
    ((hi.pow 2).const_mul 19131876)).sub ((hi.pow 3).const_mul 387420489)
  simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [q_tendsto_zero.eventually hea, q_tendsto_zero.eventually heb] with z haz hbz
  have hA := q_mul_modularJ z
  have hB := q_mul_levelThreeAnalyticT z
  rw [haz] at hA
  rw [hbz] at hB
  have hcancel : modularJ z - (levelThreeAnalyticT z + 756) = R z := by
    apply mul_left_cancel₀ (q_ne_zero z)
    unfold R
    linear_combination hA - hB
  rw [levelThreeSourceJ_laurent (levelThreeAnalyticT_ne_zero z)]
  linear_combination -hcancel
noncomputable def targetTail (r b : ℂ) : ℂ :=
  b ^ 3 * r ^ 6 + 162 * b ^ 2 * r ^ 5 + 8748 * b * r ^ 4 +
    (3 * b ^ 2 + 157464) * r ^ 3 + 162 * b * r ^ 2 + 3 * b + 216
theorem target_principal_parts (r b : ℂ) :
    let c := 1 - 12 * r + 54 * r ^ 2 + r ^ 3 * b
    c ^ 3 + 36 * r * c ^ 2 + 270 * r ^ 2 * c = 1 + r ^ 3 * targetTail r b := by
  dsimp only [targetTail]
  ring
theorem exists_tendsto_modularJ_scaleThree_sub_levelThreeTargetJ :
    ∃ c : ℂ, Tendsto
      (fun z ↦ modularJ (scalePoint 3 (by decide) z) -
        levelThreeTargetJ (levelThreeAnalyticT z)) atImInfty (𝓝 c) := by
  obtain ⟨a, ha, hea⟩ := exists_A_tail
  obtain ⟨b, hb, heb⟩ := exists_B_tail
  have hq3 : Tendsto (fun z ↦ q z ^ 3) atImInfty (𝓝 0) := by
    simpa only [zero_pow (by decide : 3 ≠ 0)] using q_tendsto_zero.pow 3
  let R (r : ℂ) := 744 + r ^ 3 * a (r ^ 3) - targetTail r (b r) - 756
  have hR : ContinuousAt R 0 := by
    have ha' : ContinuousAt (fun r : ℂ ↦ a (r ^ 3)) 0 := by
      have ha₀ : ContinuousAt a ((0 : ℂ) ^ 3) := by simpa using ha.continuousAt
      exact ha₀.comp (f := fun r : ℂ ↦ r ^ 3) (by fun_prop)
    have hb' : ContinuousAt b 0 := hb.continuousAt
    have h₁ : ContinuousAt (fun r : ℂ ↦ 744 + r ^ 3 * a (r ^ 3)) 0 :=
      continuousAt_const.add ((show ContinuousAt (fun r : ℂ ↦ r ^ 3) 0 by fun_prop).mul ha')
    have h₂ : ContinuousAt (fun r : ℂ ↦ targetTail r (b r)) 0 := by
      unfold targetTail
      fun_prop
    exact (h₁.sub h₂).sub continuousAt_const
  have h := (hR.tendsto.comp q_tendsto_zero).sub
    (levelThreeAnalyticT_inv_tendsto_at_cusp.const_mul 729)
  simp only [mul_zero, sub_zero] at h
  refine ⟨R 0, h.congr' ?_⟩
  filter_upwards [hq3.eventually hea, q_tendsto_zero.eventually heb] with z haz hbz
  have hA := q_mul_modularJ (scalePoint 3 (by decide) z)
  rw [q_scale_three, haz] at hA
  have hB := q_mul_levelThreeAnalyticT z
  have hcanon := target_principal_parts (q z) (b (q z))
  dsimp only at hcanon
  rw [← hbz, ← hB] at hcanon
  have hcancel : modularJ (scalePoint 3 (by decide) z) -
      ((levelThreeAnalyticT z) ^ 3 + 36 * (levelThreeAnalyticT z) ^ 2 +
        270 * levelThreeAnalyticT z + 756) = R (q z) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (q_ne_zero z))
    unfold R
    linear_combination hA - hcanon
  rw [levelThreeTargetJ_laurent (levelThreeAnalyticT_ne_zero z)]
  dsimp only [Function.comp_apply]
  linear_combination -hcancel
end NewmanParity
end P38

section P39
open Complex Filter ModularForm UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold Topology
namespace NewmanParity
theorem modularJ_smul (γ : SL(2, ℤ)) (z : ℍ) : modularJ (γ • z) = modularJ z := by
  have hγ : (mapGL ℝ γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have hE : E₄ (γ • z) = denom (mapGL ℝ γ) z ^ (4 : ℤ) * E₄ z :=
    SlashInvariantForm.slash_action_eqn'' E₄ hγ z
  have hΔ : discriminant (γ • z) = denom (mapGL ℝ γ) z ^ (12 : ℤ) * discriminant z := by
    have h := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ z
    simp only [CuspForm.coe_discriminant] at h
    exact h
  have hd : denom (mapGL ℝ γ : GL (Fin 2) ℝ) z ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  unfold modularJ
  rw [hE, hΔ, mul_pow, ← zpow_natCast, ← zpow_mul]
  norm_num
  rw [mul_div_mul_left _ _ (pow_ne_zero 12 hd)]
theorem modularJ_holo : MDiff modularJ := by
  have hE := ModularFormClass.holo E₄
  have hΔ : MDiff discriminant := CuspFormClass.holo CuspForm.discriminant
  rw [mdifferentiable_iff] at hE hΔ ⊢
  intro z hz
  exact ((hE z hz).pow 3).div (hΔ z hz) (discriminant_ne_zero _)
theorem levelThreeAnalyticT_holo : MDiff levelThreeAnalyticT := by
  rw [mdifferentiable_iff]
  let f (z : ℂ) := (ModularForm.eta z / ModularForm.eta (3 * z)) ^ (12 : ℕ)
  refine DifferentiableOn.congr (f := f) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · apply DifferentiableAt.differentiableWithinAt
    have h₁ := differentiableAt_eta_of_mem_upperHalfPlaneSet hz
    have h₃ : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta (3 * w)) z := by
      simpa only [Complex.ofReal_ofNat] using
        eta_mul_differentiable hz (by norm_num : (0 : ℝ) < 3)
    have hn : ModularForm.eta (3 * z) ≠ 0 := eta_ne_zero (by
      change 0 < ((3 : ℂ) * z).im
      simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) hz)
    exact (h₁.div h₃ hn).pow 12
  · simp [f, levelThreeAnalyticT, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
theorem levelThreeSourceJ_holo :
    MDiff (fun z ↦ levelThreeSourceJ (levelThreeAnalyticT z)) := by
  have h := levelThreeAnalyticT_holo
  rw [mdifferentiable_iff] at h ⊢
  intro z hz
  unfold levelThreeSourceJ
  have h27 : DifferentiableWithinAt ℂ (fun _ : ℂ ↦ (27 : ℂ)) upperHalfPlaneSet z :=
    differentiableWithinAt_const _
  have h243 : DifferentiableWithinAt ℂ (fun _ : ℂ ↦ (243 : ℂ)) upperHalfPlaneSet z :=
    differentiableWithinAt_const _
  exact (((h z hz).add h27).mul (((h z hz).add h243).pow 3)).div ((h z hz).pow 3)
    (pow_ne_zero _ (levelThreeAnalyticT_ne_zero _))
theorem levelThreeSourceJ_fricke {t : ℂ} (ht : t ≠ 0) :
    levelThreeSourceJ ((3 : ℂ) ^ 6 / t) = levelThreeTargetJ t := by
  unfold levelThreeSourceJ levelThreeTargetJ
  field_simp [ht]
  ring
noncomputable def thirdScaleJ : {x : ℝ // 0 < x} := ⟨1 / 3, by norm_num⟩
theorem S_smul_eq_levelThreeFricke (z : ℍ) :
    S • z = levelThreeFricke (thirdScaleJ • z) := by
  unfold levelThreeFricke
  congr 1
  apply UpperHalfPlane.ext
  rw [coe_scalePoint, coe_pos_real_smul, Complex.real_smul]
  norm_num [thirdScaleJ]
  ring
theorem jSourceDifference_tendsto_zeroCusp :
    ∃ c : ℂ, Tendsto
      (fun z ↦ modularJ (S • z) - levelThreeSourceJ (levelThreeAnalyticT (S • z)))
      atImInfty (𝓝 c) := by
  obtain ⟨c, hc⟩ := exists_tendsto_modularJ_scaleThree_sub_levelThreeTargetJ
  refine ⟨c, (hc.comp (tendsto_pos_real_smul_atImInfty thirdScaleJ)).congr ?_⟩
  intro z
  dsimp only [Function.comp_apply]
  conv_rhs => rw [S_smul_eq_levelThreeFricke]
  rw [levelThreeAnalyticT_fricke, levelThreeSourceJ_fricke (levelThreeAnalyticT_ne_zero _)]
  rw [levelThreeFricke, modularJ_smul]
theorem isBoundedAtImInfty_of_tendsto {f : ℍ → ℂ} {c : ℂ}
    (hc : Tendsto f atImInfty (𝓝 c)) : IsBoundedAtImInfty f := by
  have hnorm := hc.norm
  have h := hnorm.eventually (eventually_lt_nhds (lt_add_one ‖c‖))
  obtain ⟨a, ha⟩ := atImInfty_mem _ |>.mp h
  exact isBoundedAtImInfty_iff.mpr ⟨‖c‖ + 1, a, fun z hz ↦ (ha z hz).le⟩
theorem modularJ_eq_levelThreeSourceJ (z : ℍ) :
    modularJ z = levelThreeSourceJ (levelThreeAnalyticT z) := by
  let f (w : ℍ) := modularJ w - levelThreeSourceJ (levelThreeAnalyticT w)
  have hf : MDiff f := modularJ_holo.sub levelThreeSourceJ_holo
  have h₁ : Tendsto f atImInfty (𝓝 0) := tendsto_modularJ_sub_levelThreeSourceJ
  obtain ⟨c, hc⟩ := jSourceDifference_tendsto_zeroCusp
  obtain ⟨C, hC⟩ := constant_of_levelThree_cusps f hf
    (fun γ hγ w ↦ by simp only [f, modularJ_smul, levelThreeAnalyticT_smul γ hγ])
    (isBoundedAtImInfty_of_tendsto h₁) (isBoundedAtImInfty_of_tendsto hc)
  rw [hC] at h₁
  have hz : C = 0 := tendsto_nhds_unique tendsto_const_nhds h₁
  exact sub_eq_zero.mp (by simpa only [f, hz, Function.const_apply] using congrFun hC z)
theorem modularJ_scaleThree_eq_levelThreeTargetJ (z : ℍ) :
    modularJ (scalePoint 3 (by decide) z) = levelThreeTargetJ (levelThreeAnalyticT z) := by
  have h := modularJ_eq_levelThreeSourceJ (levelThreeFricke z)
  rw [levelThreeAnalyticT_fricke, levelThreeSourceJ_fricke (levelThreeAnalyticT_ne_zero z),
    levelThreeFricke, modularJ_smul] at h
  exact h
end NewmanParity
end P39
namespace NewmanParity
open UpperHalfPlane
open scoped MatrixGroups

def cmSet (d : ℕ) (x : ℂ) : Prop :=
  ∃ (a b c : ℤ) (z : ℍ), 0 < a ∧ 6 ∣ a ∧ b^2 - 4*a*c = -(d : ℤ) ∧
    (a : ℂ) * (z : ℂ)^2 + (b : ℂ) * (z : ℂ) + (c : ℂ) = 0 ∧ x = levelSixAnalyticJ z

variable {d : ℕ} (hd : 0 < d) (hr : d ≡ 23 [MOD 24])

theorem cm_member (Q : LevelSixCMForm d) :
    cmSet d (levelSixAnalyticJ (Q.point hd)) :=
  ⟨Q.a,Q.b,Q.c,Q.point hd,Q.a_pos,Q.level,Q.disc,Q.point_quadratic hd,rfl⟩

include hr in
theorem oriented_repr {v : ℂ} (h : cmSet d v) :
    ∃ Q : LevelSixCMForm d, Q.orientation = 1 ∧ 36 ∣ Q.a ∧
      levelSixAnalyticJ (Q.point hd) = v := by
  obtain ⟨a,b,c,z,ha,hl,hdc,hz,rfl⟩ := h
  let Q : LevelSixCMForm d := ⟨⟨a,b,c,ha,hdc⟩,hl⟩
  have eq : z = Q.point hd := Q.toPositiveCMForm.eq_point_of_quadratic hd z hz
  obtain ⟨R,hR,hrel⟩ := Q.exists_levelSixCMOrbitRel_of_orientation hd hr 1 (.inl rfl)
  have hj : levelSixAnalyticJ (Q.point hd) = levelSixAnalyticJ (R.point hd) :=
    (levelSixAnalyticJ_eq_iff_projective _ _).mpr ((levelSixCMOrbitRel_iff hd R Q).mp hrel)
  let A := etaSL2 1 0 R.a 1 (by ring)
  have ha6 : (6 : ℤ) ∣ A 1 0 := R.level
  let g : CongruenceSubgroup.Gamma0 6 := ⟨A, CongruenceSubgroup.Gamma0_mem.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha6)⟩
  refine ⟨R.gammaTransform hd g,(R.orientation_gammaTransform hd g).trans hR,?_,?_⟩
  · have h12 : (12 : ℤ) ∣ R.b - 1 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, Int.cast_one, show (R.b : ZMod 12) = 1 from hR, sub_self])
    change (36 : ℤ) ∣ R.a * 1 ^ 2 + R.b * 1 * (-R.a) + R.c * R.a ^ 2
    obtain ⟨k,hk⟩ := R.level
    obtain ⟨u,hu⟩ := h12
    refine ⟨R.c*k^2 - 2*k*u,?_⟩
    rw [hk,show R.b = 12*u + 1 by omega]
    ring
  · rw [R.point_gammaTransform,eq,hj]
    exact levelSixAnalyticJ_smul A ha6 _

include hr in
theorem oriented_equiv (Q R : LevelSixCMForm d) (hq : Q.orientation = 1)
    (hr' : R.orientation = 1) (he : levelSixAnalyticJ (Q.point hd) = levelSixAnalyticJ (R.point hd)) :
    ∃ g : CongruenceSubgroup.Gamma0 6, g.val • Q.point hd = R.point hd := by
  obtain ⟨g,hg⟩ := (levelSixAnalyticJ_eq_iff_projective _ _).mp he
  obtain ⟨a,ha⟩ := levelSixProjective_is_gamma_of_same_orientation hd hr R Q g hg (hr'.trans hq.symm)
  rw [ha,levelSixGammaPerm_apply] at hg
  exact ⟨a,hg⟩

theorem scale_form {p : ℕ} (hp : 0 < p) (h6 : p ∣ 6) (Q : LevelSixCMForm d)
    (hq : Q.orientation = 1) (h36 : 36 ∣ Q.a) :
    ∃ R : LevelSixCMForm d, R.orientation = 1 ∧ (p : ℤ) ∣ R.c ∧
      R.point hd = scalePoint p hp (Q.point hd) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hf : (p : ℤ) ∣ 6 := by exact_mod_cast h6
  have h : (p : ℤ)*6 ∣ Q.a := (mul_dvd_mul hf (dvd_refl (6 : ℤ))).trans h36
  obtain ⟨v,hv⟩ := h
  have ha : Q.a = (p : ℤ)*(6*v) := by rw [hv,mul_assoc]
  have hpos : 0 < 6*v := pos_of_mul_pos_right (ha ▸ Q.a_pos : 0 < (p : ℤ)*(6*v)) hp'.le
  have disc : Q.b^2-4*(6*v)*((p : ℤ)*Q.c) = -(d : ℤ) := by
    rw [← Q.disc,ha]; ring
  let R : LevelSixCMForm d := ⟨⟨6*v,Q.b,p*Q.c,hpos,disc⟩,dvd_mul_right _ _⟩
  refine ⟨R,hq,dvd_mul_right _ _,?_⟩
  symm
  apply R.toPositiveCMForm.eq_point_of_quadratic hd
  have hh := Q.point_quadratic hd
  dsimp only at hh
  rw [ha] at hh
  change ((6*v : ℤ) : ℂ) * ((p : ℂ) * Q.point hd)^2 +
    (Q.b : ℂ) * ((p : ℂ) * Q.point hd) + (((p : ℤ)*Q.c : ℤ) : ℂ) = 0
  push_cast at hh ⊢
  linear_combination (p : ℂ) * hh

theorem down_dvd {p : ℕ} (h6 : p ∣ 6) (Q R : LevelSixCMForm d)
    (hQ : Q.orientation = 1) (h1 : (p : ℤ) ∣ Q.c) (h2 : (p : ℤ) ∣ R.c)
    (g : CongruenceSubgroup.Gamma0 6) (hg : g.val • Q.point hd = R.point hd) :
    (p : ℤ) ∣ g.val 0 1 := by
  have he : Q.gammaTransform hd g = R := by
    apply LevelSixCMForm.point_injective hd
    rw [Q.point_gammaTransform,hg]
  rw [← he] at h2
  let G : SL(2, ℤ) := g
  change (p : ℤ) ∣ Q.a * (G 0 1)^2 + Q.b * (-G 0 1) * G 0 0 + Q.c * (G 0 0)^2 at h2
  have hp6 : (p : ℤ) ∣ 6 := by exact_mod_cast h6
  have hp12 : (p : ℤ) ∣ 12 := hp6.trans (by decide)
  have h10 : (6 : ℤ) ∣ G 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)
  have hb : (12 : ℤ) ∣ Q.b - 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, Int.cast_one, show (Q.b : ZMod 12) = 1 from hQ, sub_self])
  have zero (a : ℤ) (h : (p : ℤ) ∣ a) : (a : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr h
  have ha0 := zero _ (hp6.trans Q.level)
  have hc0 := zero _ h1
  have hb1 := zero _ (hp12.trans hb)
  rw [Int.cast_sub,Int.cast_one,sub_eq_zero] at hb1
  have he0 := zero _ (hp6.trans h10)
  have ht := zero _ h2
  have hdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by simpa only [Matrix.det_fin_two] using G.det_coe
  have hde := congrArg (Int.castRingHom (ZMod p)) hdet
  simp only [Int.coe_castRingHom,Int.cast_sub,Int.cast_mul,Int.cast_one,he0,mul_zero,sub_zero] at hde
  simp only [Int.cast_add,Int.cast_mul,ha0,hc0,hb1,zero_mul,one_mul,zero_add,add_zero,
    Int.cast_neg,neg_mul,neg_eq_zero] at ht
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (G 0 1 : ZMod p) = 0
  rw [← mul_one (G 0 1 : ZMod p), ← hde, ← mul_assoc, ht, zero_mul]

theorem descend_J {p : ℕ} (hp : 0 < p) (z w : ℍ)
    (g : CongruenceSubgroup.Gamma0 6) (hg : g.val • scalePoint p hp z = scalePoint p hp w)
    (hdv : (p : ℤ) ∣ g.val 0 1) : levelSixAnalyticJ z = levelSixAnalyticJ w := by
  let G : SL(2, ℤ) := g
  obtain ⟨k,hk⟩ := hdv
  change G 0 1 = (p : ℤ)*k at hk
  have hdet : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by simpa only [Matrix.det_fin_two] using G.det_coe
  have ht : G 0 0 * G 1 1 - k * ((p : ℤ)*G 1 0) = 1 := by
    rw [hk] at hdet
    linear_combination hdet
  let A := etaSL2 (G 0 0) k ((p : ℤ)*G 1 0) (G 1 1) ht
  have ha : rescaledMatrix A p (G 1 0) rfl = G := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rescaledMatrix,A,etaSL2,hk]
  have hw : A • z = w := by
    have hu := rescaledMatrix_smul A p hp (G 1 0) rfl z
    rw [ha,show G • scalePoint p hp z = scalePoint p hp w from hg] at hu
    have hu' := congrArg (fun x : ℍ => (x : ℂ)) hu
    simp only [coe_scalePoint] at hu'
    exact UpperHalfPlane.ext (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne') hu'.symm)
  have h10 : (6 : ℤ) ∣ G 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (CongruenceSubgroup.Gamma0_mem.mp g.property)
  rw [← hw]
  exact (levelSixAnalyticJ_smul A (dvd_mul_of_dvd_right h10 _) _).symm

include hr in
theorem scaled_perm {S : Finset ℂ} (hS : ∀ x, x ∈ S ↔ cmSet d x)
    (Q : S → LevelSixCMForm d) (ho : ∀ i, (Q i).orientation = 1)
    (ha : ∀ i, 36 ∣ (Q i).a) (he : ∀ i : S, levelSixAnalyticJ ((Q i).point hd) = i.val)
    {p : ℕ} (hp : 0 < p) (h6 : p ∣ 6) :
    ∃ σ : Equiv.Perm S, ∀ i, ∃ g : CongruenceSubgroup.Gamma0 6,
      g.val • scalePoint p hp ((Q i).point hd) = (Q (σ i)).point hd := by
  classical
  choose R hR hc hpoint using fun i => scale_form hd hp h6 (Q i) (ho i) (ha i)
  let e (i : S) : S := ⟨levelSixAnalyticJ ((R i).point hd),(hS _).mpr (cm_member hd _)⟩
  have hi : Function.Injective e := by
    intro i j h
    obtain ⟨g,hg⟩ := oriented_equiv hd hr (R i) (R j) (hR i) (hR j) (congrArg Subtype.val h)
    have hv := down_dvd hd h6 _ _ (hR i) (hc i) (hc j) g hg
    rw [hpoint,hpoint] at hg
    apply Subtype.ext
    rw [← he,← he]
    exact descend_J hp _ _ g hg hv
  refine ⟨Equiv.ofBijective e ⟨hi,Finite.surjective_of_injective hi⟩,?_⟩
  intro i
  change ∃ g : CongruenceSubgroup.Gamma0 6, g.val • scalePoint p hp ((Q i).point hd) = (Q (e i)).point hd
  rw [← hpoint]
  exact oriented_equiv hd hr _ _ (hR i) (ho (e i)) (he (e i)).symm

theorem firstT (z : ℍ) :
    levelThreeAnalyticT z = levelSixOrdinaryEta z * ordinaryEtaTwo z ^ 2 := by
  rw [pow_two,← mul_assoc,ordinaryEta_mul_two]
  exact (mul_div_cancel₀ _ (levelSixAnalyticU_ne_zero z)).symm

theorem secondT (z : ℍ) :
    levelThreeAnalyticT (scalePoint 2 (by decide) z) =
      levelSixOrdinaryEta z ^ 2 * ordinaryEtaTwo z := by
  rw [pow_two,mul_assoc,ordinaryEta_mul_two]
  have h : levelThreeAnalyticT (scalePoint 2 (by decide) z) = levelThreeAnalyticTDouble z := by
    simp only [levelThreeAnalyticT,levelThreeAnalyticTDouble,coe_scalePoint]
    push_cast
    rw [← mul_assoc,show (3:ℂ)*2 = 6 by norm_num]
  rw [h]
  exact (div_mul_cancel₀ _ (levelSixAnalyticU_ne_zero z)).symm

theorem no_reverse {Q R : LevelSixCMForm d} (ho : Q.orientation = 1) (ho' : R.orientation = 1) :
    levelSixOrdinaryEta (R.point hd) ≠ ordinaryEtaTwo (Q.point hd) := by
  intro h
  rw [← ordinaryEta_atkinTwo, ← Q.point_atkinLehnerTwo hd] at h
  obtain ⟨g,hg⟩ := (levelSixOrdinaryEta_eq_iff_gamma0 _ _).mp h
  have he : R.gammaTransform hd g = Q.atkinLehnerTwo hd := by
    apply LevelSixCMForm.point_injective hd
    rw [R.point_gammaTransform,hg]
  have he' := congrArg LevelSixCMForm.orientation he
  rw [R.orientation_gammaTransform,Q.orientation_atkinLehnerTwo,ho,ho'] at he'
  exact (by decide : (1 : ZMod 12) ≠ 7*1) he'

end NewmanParity

namespace NewmanParity
open UpperHalfPlane
open scoped MatrixGroups

theorem geometry (D : ℕ) (h : 1 < D) (hm : D % 24 = 23)
    (S : Finset ℂ) (hs : ∀ x, x ∈ S ↔ cmSet D x) : S.Nonempty ∧
    ∃ (x y : S → ℂ) (σ τ : Equiv.Perm S), ∀ i,
      let t := x i * y i ^ 2
      let w := x (τ i) * y (τ i) ^ 2
      x i ≠ 0 ∧ y i ≠ 0 ∧ x i + y i = x i*y i + 9 ∧
      i.val = x i*y i + 4 + 81 / (x i*y i) ∧
      x i ^ 2 * y i = x (σ i) * y (σ i) ^ 2 ∧ x (σ i) ≠ y i ∧
      (t + 27)*(t + 3)^3 / t = (w + 27)*(w + 243)^3 / w^3 := by
  classical
  have hd : 0 < D := by omega
  have hr : D ≡ 23 [MOD 24] := by simpa [Nat.ModEq] using hm
  constructor
  · obtain ⟨Q⟩ := (nonempty_levelSixCMForm_iff D).mpr ⟨1,by
      rw [Int.ModEq,one_pow]
      omega⟩
    exact ⟨_, (hs _).mpr (cm_member hd Q)⟩
  choose Q ho ha he using fun i : S => oriented_repr hd hr ((hs _).mp i.property)
  obtain ⟨σ,hσ⟩ := scaled_perm hd hr hs Q ho ha he (p:=2) (by decide) (by decide)
  obtain ⟨τ,hτ⟩ := scaled_perm hd hr hs Q ho ha he (p:=3) (by decide) (by decide)
  let z (i : S) := (Q i).point hd
  refine ⟨fun i => levelSixOrdinaryEta (z i),fun i => ordinaryEtaTwo (z i),σ,τ,?_⟩
  intro i
  dsimp only
  have hz : ordinaryEtaTwo (z i) ≠ 0 :=
    div_ne_zero (levelThreeAnalyticT_ne_zero _) (levelSixAnalyticU_ne_zero _)
  refine ⟨levelSixOrdinaryEta_ne_zero _,hz,?_,?_,?_,no_reverse hd (ho i) (ho (σ i)),?_⟩
  · rw [ordinaryEta_mul_two,ordinaryEta_add_two]
  · rw [ordinaryEta_mul_two]
    exact (he i).symm
  · obtain ⟨g,hg⟩ := hσ i
    have hv : (6 : ℤ) ∣ g.val 1 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp g.property)
    rw [← secondT,← firstT]
    exact (congrArg levelThreeAnalyticT hg).symm.trans
       (levelThreeAnalyticT_smul g.val ((show (3 : ℤ) ∣ 6 by decide).trans hv) _)
       |>.symm
  · obtain ⟨g,hg⟩ := hτ i
    rw [← firstT,← firstT]
    change levelThreeTargetJ (levelThreeAnalyticT (z i)) =
      levelThreeSourceJ (levelThreeAnalyticT (z (τ i)))
    rw [← modularJ_scaleThree_eq_levelThreeTargetJ,← modularJ_eq_levelThreeSourceJ]
    exact (modularJ_smul g.val _).symm.trans (congrArg modularJ hg)

end NewmanParity

theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1_H3_R1.H1 := NewmanParity.geometry
