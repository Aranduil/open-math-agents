import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1
import Mathlib

/-!
下列水平六的模函数与 Faber 多项式引理移植自
AxiomMath/NewmanParity (bf2d976), 由 AxiomProver 完成的
Prescribing the parity of partition numbers 形式化项目。
已裁剪依赖，调整到本题的 Mathlib 版本，并用复数集合表示 CM 轨道。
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
noncomputable def etaProductAnalytic (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))
theorem qParam_nat_mul (k : ℕ) (z : ℂ) :
    Function.Periodic.qParam 1 ((k : ℂ) * z) = (Function.Periodic.qParam 1 z) ^ k := by
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  ring
noncomputable def etaRatioAnalytic (k : ℕ) (q : ℂ) : ℂ :=
  etaProductAnalytic (q ^ k) / etaProductAnalytic (q ^ (3 * k))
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
noncomputable def levelThreeFricke (z : ℍ) : ℍ := S • scalePoint 3 (by decide) z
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
end P2

section P3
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
end P3

section P4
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
end P4

section P5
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
end P5

section P6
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
theorem levelSixOrientedCMOrbitRel_iff {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (Q R : LevelSixOrientedCMForm d β) :
    levelSixOrientedCMOrbitRel hd β Q R ↔
      ∃ g : levelSixOrdinaryProjectiveGroup, g.val (R.val.point hd) = Q.val.point hd := by
  constructor <;> intro h <;> exact h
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
end P6

section P7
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
end P7

section P8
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
theorem LevelSixDeterminantMatrix.realMatrix_det {n : ℕ} (hn : 0 < n)
    (M : LevelSixDeterminantMatrix n) : (M.realMatrix hn).det.val = (n : ℝ) := by
  change ((Int.castRingHom ℝ).mapMatrix M.matrix).det = (n : ℝ)
  rw [← RingHom.map_det, M.determinant]
  exact Int.cast_natCast _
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
end P8

section P9
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
structure CMFormCoefficients (R : Type*) where
  a : R
  b : R
  c : R
theorem CMFormCoefficients.ext {R : Type*} {x y : CMFormCoefficients R} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp_all
namespace CMFormCoefficients
variable {R : Type*} [CommRing R]
def substitute (Q : CMFormCoefficients R) (A : Matrix (Fin 2) (Fin 2) R) :
    CMFormCoefficients R :=
  ⟨Q.a * (A 0 0) ^ 2 + Q.b * A 0 0 * A 1 0 + Q.c * (A 1 0) ^ 2,
    2 * Q.a * A 0 0 * A 0 1 + Q.b * (A 0 0 * A 1 1 + A 0 1 * A 1 0) +
      2 * Q.c * A 1 0 * A 1 1,
    Q.a * (A 0 1) ^ 2 + Q.b * A 0 1 * A 1 1 + Q.c * (A 1 1) ^ 2⟩
def scale (Q : CMFormCoefficients R) (s : R) : CMFormCoefficients R :=
  ⟨s * Q.a, s * Q.b, s * Q.c⟩
def discriminant (Q : CMFormCoefficients R) : R := Q.b ^ 2 - 4 * Q.a * Q.c
@[simp] theorem substitute_mul (Q : CMFormCoefficients R) (A B : Matrix (Fin 2) (Fin 2) R) :
    (Q.substitute A).substitute B = Q.substitute (A * B) := by
  apply CMFormCoefficients.ext <;> simp only [substitute, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
@[simp] theorem substitute_smul_one (Q : CMFormCoefficients R) (s : R) :
    Q.substitute (s • (1 : Matrix (Fin 2) (Fin 2) R)) = Q.scale (s ^ 2) := by
  apply CMFormCoefficients.ext <;> simp [substitute, scale, Matrix.smul_apply] <;> ring
@[simp] theorem discriminant_substitute (Q : CMFormCoefficients R)
    (A : Matrix (Fin 2) (Fin 2) R) :
    (Q.substitute A).discriminant = Q.discriminant * A.det ^ 2 := by
  simp only [substitute, discriminant, Matrix.det_fin_two]
  ring
@[simp] theorem substitute_scale (Q : CMFormCoefficients R) (s : R)
    (A : Matrix (Fin 2) (Fin 2) R) : (Q.scale s).substitute A = (Q.substitute A).scale s := by
  apply CMFormCoefficients.ext <;> simp only [substitute, scale] <;> ring
end CMFormCoefficients
def PositiveCMForm.coefficients {d : ℕ} (Q : PositiveCMForm d) :
    CMFormCoefficients ℤ := ⟨Q.a, Q.b, Q.c⟩
def LevelSixDeterminantMatrix.adj {n : ℕ} (M : LevelSixDeterminantMatrix n) :
    LevelSixDeterminantMatrix n where
  matrix := M.matrix.adjugate
  determinant := by simpa using (Matrix.det_adjugate M.matrix).trans (by simp [M.determinant])
  level := by simpa [Matrix.adjugate_fin_two] using M.level
def LevelSixCMForm.detTransform {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (Q : LevelSixCMForm d) (M : LevelSixDeterminantMatrix n) : LevelSixCMForm (d * n ^ 2) := by
  let R := Q.toPositiveCMForm.coefficients.substitute M.matrix.adjugate
  refine ⟨⟨R.a, R.b, R.c, ?_, ?_⟩, ?_⟩
  · have hcol : M.matrix 1 1 ≠ 0 ∨ -M.matrix 1 0 ≠ 0 := by
      by_contra! hnz
      have h := M.determinant
      rw [Matrix.det_fin_two, hnz.1, neg_eq_zero.mp hnz.2] at h
      simp only [mul_zero, sub_self] at h
      exact hn.ne' (by exact_mod_cast h.symm)
    simpa [R, CMFormCoefficients.substitute, PositiveCMForm.coefficients,
      Matrix.adjugate_fin_two] using Q.toPositiveCMForm.eval_pos hd hcol
  · change R.discriminant = -(↑(d * n ^ 2) : ℤ)
    have h := M.adj.determinant
    change M.matrix.adjugate.det = (n : ℤ) at h
    rw [CMFormCoefficients.discriminant_substitute, h]
    change (Q.b ^ 2 - 4 * Q.a * Q.c) * (n : ℤ) ^ 2 = -(↑(d * n ^ 2) : ℤ)
    rw [Q.disc, Nat.cast_mul, Nat.cast_pow, neg_mul]
  · change (6 : ℤ) ∣ R.a
    simp only [R, CMFormCoefficients.substitute, PositiveCMForm.coefficients,
      Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', neg_sq]
    obtain ⟨l, hl⟩ := M.level
    obtain ⟨k, hk⟩ := Q.level
    refine ⟨k * (M.matrix 1 1) ^ 2 - Q.b * M.matrix 1 1 * l + 6 * Q.c * l ^ 2, ?_⟩
    rw [hl, hk]
    ring
theorem LevelSixCMForm.detTransform_coefficients {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (Q : LevelSixCMForm d) (M : LevelSixDeterminantMatrix n) :
    (Q.detTransform hd hn M).toPositiveCMForm.coefficients =
      Q.toPositiveCMForm.coefficients.substitute M.matrix.adjugate := rfl
theorem LevelSixCMForm.detTransform_substitute_matrix {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (Q : LevelSixCMForm d) (M : LevelSixDeterminantMatrix n) :
    (Q.detTransform hd hn M).toPositiveCMForm.coefficients.substitute M.matrix =
      Q.toPositiveCMForm.coefficients.scale ((n : ℤ) ^ 2) := by
  rw [Q.detTransform_coefficients, CMFormCoefficients.substitute_mul, Matrix.adjugate_mul,
    M.determinant, CMFormCoefficients.substitute_smul_one]
theorem LevelSixCMForm.orientation_detTransform {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (Q : LevelSixCMForm d) (M : LevelSixDeterminantMatrix n) :
    (Q.detTransform hd hn M).orientation = (n : ZMod 12) * Q.orientation := by
  have hb := congrArg CMFormCoefficients.b (Q.detTransform_coefficients hd hn M)
  change (Q.detTransform hd hn M).b = _ at hb
  obtain ⟨k, hk⟩ := Q.level
  obtain ⟨l, hl⟩ := M.level
  have hm : M.matrix 0 0 * M.matrix 1 1 + M.matrix 0 1 * M.matrix 1 0 =
      (n : ℤ) + 2 * M.matrix 0 1 * M.matrix 1 0 := by
    have h := M.determinant
    rw [Matrix.det_fin_two] at h
    linear_combination h
  change (((Q.detTransform hd hn M).b : ℤ) : ZMod 12) = ↑n * ↑Q.b
  rw [hb, ← Int.cast_natCast (R := ZMod 12) n, ← Int.cast_mul]
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
  refine ⟨k * M.matrix 1 1 * M.matrix 0 1 - Q.b * M.matrix 0 1 * l +
    Q.c * l * M.matrix 0 0, ?_⟩
  simp only [CMFormCoefficients.substitute, PositiveCMForm.coefficients, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
  rw [hl] at hm
  rw [hl, hk]
  linear_combination -Q.b * hm
theorem LevelSixCMForm.point_detTransform {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (Q : LevelSixCMForm d) (M : LevelSixDeterminantMatrix n) :
    (Q.detTransform hd hn M).point (Nat.mul_pos hd (pow_pos hn 2)) =
      M.realMatrix hn • Q.point hd := by
  let R := Q.detTransform hd hn M
  symm
  rw [LevelSixCMForm.point_toPositiveCMForm _ R]
  apply R.toPositiveCMForm.eq_point_of_quadratic
  let z : ℂ := Q.point hd
  let x : ℂ := (M.matrix 0 0 : ℤ)
  let y : ℂ := (M.matrix 0 1 : ℤ)
  let u : ℂ := (M.matrix 1 0 : ℤ)
  let v : ℂ := (M.matrix 1 1 : ℤ)
  have he : (↑(M.realMatrix hn • Q.point hd) : ℂ) = (x * z + y) / (u * z + v) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos]
    · rfl
    · rw [M.realMatrix_det]
      exact_mod_cast hn
  have hv : u * z + v ≠ 0 := denom_ne_zero (M.realMatrix hn) (Q.point hd)
  have hq : (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + Q.c = 0 := Q.point_quadratic hd
  rw [he]
  have hR := Q.detTransform_coefficients hd hn M
  change R.toPositiveCMForm.coefficients = _ at hR
  have ha := congrArg CMFormCoefficients.a hR
  have hb := congrArg CMFormCoefficients.b hR
  have hc := congrArg CMFormCoefficients.c hR
  change R.a = _ at ha
  change R.b = _ at hb
  change R.c = _ at hc
  change (R.a : ℂ) * _ + (R.b : ℂ) * _ + (R.c : ℂ) = 0
  rw [ha, hb, hc]
  simp only [CMFormCoefficients.substitute, PositiveCMForm.coefficients, Matrix.adjugate_fin_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Int.cast_add,
    Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  change ((Q.a : ℂ) * v ^ 2 + Q.b * v * -u + Q.c * (-u) ^ 2) * ((x * z + y) / (u * z + v)) ^ 2 +
    (2 * (Q.a : ℂ) * v * (-y) + Q.b * (v * x + (-y) * (-u)) + 2 * Q.c * (-u) * x) *
      ((x * z + y) / (u * z + v)) + ((Q.a : ℂ) * (-y) ^ 2 + Q.b * (-y) * x + Q.c * x ^ 2) = 0
  field_simp [hv]
  linear_combination (x * v - y * u) ^ 2 * hq
end NewmanParity
end P9

section P10
open Matrix
open scoped MatrixGroups
namespace NewmanParity
theorem LevelSixDeterminantMatrix.leftOrbitRel_iff_dvd {n : ℕ} (hn : 0 < n)
    (hc : n.Coprime 6) (A B : LevelSixDeterminantMatrix n) :
    (∃ g : CongruenceSubgroup.Gamma0 6, g • B = A) ↔
      ∀ i j, (n : ℤ) ∣ (A.matrix * B.matrix.adjugate) i j := by
  constructor
  · rintro ⟨g, rfl⟩ i j
    rw [B.smul_matrix, Matrix.mul_assoc, Matrix.mul_adjugate, B.determinant,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro h
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    choose g hg using h
    let G : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of g
    have hG : A.matrix * B.matrix.adjugate = (n : ℤ) • G := by
      ext i j
      exact hg i j
    have hGB : G * B.matrix = A.matrix := by
      have hh := congrArg (· * B.matrix) hG
      rw [Matrix.mul_assoc, Matrix.adjugate_mul, B.determinant, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul] at hh
      ext i j
      exact mul_left_cancel₀ hn' (congrFun (congrFun hh.symm i) j)
    have hdet : G.det = 1 := by
      have hh := congrArg Matrix.det hGB
      rw [Matrix.det_mul, A.determinant, B.determinant] at hh
      exact mul_right_cancel₀ hn' (hh.trans (one_mul _).symm)
    have hcop : IsCoprime (6 : ℤ) (n : ℤ) := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa using hc.symm
    have hlev : (6 : ℤ) ∣ G 1 0 := by
      apply hcop.dvd_of_dvd_mul_left
      rw [show (n : ℤ) * G 1 0 = (A.matrix * B.matrix.adjugate) 1 0 from
        (congrFun (congrFun hG 1) 0).symm]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
      exact dvd_add (A.level.mul_right _) (dvd_mul_of_dvd_right (dvd_neg.mpr B.level) _)
    let U : SL(2, ℤ) := ⟨G, hdet⟩
    have hU : U ∈ CongruenceSubgroup.Gamma0 6 :=
      CongruenceSubgroup.Gamma0_mem.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hlev)
    exact ⟨⟨U, hU⟩, LevelSixDeterminantMatrix.ext hGB⟩
def levelSixHeckePrimeRepresentative (p : ℕ) : Option (ZMod p) →
    LevelSixDeterminantMatrix p
  | none => ⟨!![(p : ℤ), 0; 0, 1], by simp [Matrix.det_fin_two_of], dvd_zero _⟩
  | some t => ⟨!![1, (t.val : ℤ); 0, (p : ℤ)], by simp [Matrix.det_fin_two_of], dvd_zero _⟩
theorem zmod_prime_cast_self (p : ℕ) : ((p : ℤ) : ZMod p) = 0 := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd_rfl
theorem primeRep_dvd_eq {p : ℕ} (hp : p.Prime) (i j : Option (ZMod p))
    (h : ∀ k l, (p : ℤ) ∣ ((levelSixHeckePrimeRepresentative p i).matrix *
      (levelSixHeckePrimeRepresentative p j).matrix.adjugate) k l) : i = j := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some t =>
      have h' := h 1 1
      change (p : ℤ) ∣ (!![(p : ℤ), 0; 0, 1] *
        (!![1, (t.val : ℤ); 0, (p : ℤ)]).adjugate) 1 1 at h'
      rw [Matrix.adjugate_fin_two_of] at h'
      have hp1 : p ∣ 1 := by exact_mod_cast (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h' :
        (p : ℤ) ∣ (1 : ℤ))
      exact False.elim (hp.not_dvd_one hp1)
  | some s =>
    cases j with
    | none =>
      have h' := h 0 0
      change (p : ℤ) ∣ (!![1, (s.val : ℤ); 0, (p : ℤ)] *
        (!![(p : ℤ), 0; 0, 1]).adjugate) 0 0 at h'
      rw [Matrix.adjugate_fin_two_of] at h'
      have hp1 : p ∣ 1 := by exact_mod_cast (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using h' :
        (p : ℤ) ∣ (1 : ℤ))
      exact False.elim (hp.not_dvd_one hp1)
    | some t =>
      have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h 0 1)
      change ((((!![1, (s.val : ℤ); 0, (p : ℤ)] *
        (!![1, (t.val : ℤ); 0, (p : ℤ)]).adjugate) 0 1 : ℤ) : ZMod p)) = 0 at h'
      rw [Matrix.adjugate_fin_two_of] at h'
      have hst : s - t = 0 := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_val, sub_eq_add_neg, add_comm] using h'
      exact congrArg some (sub_eq_zero.mp hst)
theorem primeRep_exists {p : ℕ} (hp : p.Prime) (A : LevelSixDeterminantMatrix p) :
    ∃ t : Option (ZMod p), ∀ i j, (p : ℤ) ∣
      (A.matrix * (levelSixHeckePrimeRepresentative p t).matrix.adjugate) i j := by
  letI : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := A.matrix 0 0
  let b : ZMod p := A.matrix 0 1
  let c : ZMod p := A.matrix 1 0
  let d : ZMod p := A.matrix 1 1
  have hdet : a * d - b * c = 0 := by
    have hh := congrArg (Int.castRingHom (ZMod p)) A.determinant
    rw [Matrix.det_fin_two] at hh
    simpa [a, b, c, d, zmod_prime_cast_self] using hh
  by_cases h₀ : a = 0 ∧ c = 0
  · refine ⟨none, fun i j ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    change (((A.matrix * (!![(p : ℤ), 0; 0, 1]).adjugate) i j : ℤ) : ZMod p) = 0
    rw [Matrix.adjugate_fin_two_of]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | exact h₀.1 | exact h₀.2
  · obtain ⟨t, ht₀, ht₁⟩ : ∃ t, b = a * t ∧ d = c * t := by
      by_cases ha : a = 0
      · have hc : c ≠ 0 := fun hc ↦ h₀ ⟨ha, hc⟩
        have hb : b = 0 := by
          rw [ha, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hdet
          exact hdet.resolve_right hc
        exact ⟨d / c, by simp [ha, hb], by field_simp⟩
      · refine ⟨b / a, by field_simp, ?_⟩
        apply mul_left_cancel₀ ha
        field_simp
        simpa only [mul_comm c b] using sub_eq_zero.mp hdet
    refine ⟨some t, fun i j ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    change (((A.matrix * (!![1, (t.val : ℤ); 0, (p : ℤ)]).adjugate) i j : ℤ) : ZMod p) = 0
    rw [Matrix.adjugate_fin_two_of]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ZMod.natCast_val]
    · change -(a * t) + b = 0
      rw [ht₀, neg_add_cancel]
    · change -(c * t) + d = 0
      rw [ht₁, neg_add_cancel]
noncomputable def levelSixHeckePrimeCosetEquiv {p : ℕ} (hp : p.Prime) (hc : p.Coprime 6) :
    Option (ZMod p) ≃ LevelSixDeterminantCoset p := by
  let f : Option (ZMod p) → LevelSixDeterminantCoset p := fun t ↦
    Quotient.mk'' (levelSixHeckePrimeRepresentative p t)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    have hh : ∃ g : CongruenceSubgroup.Gamma0 6,
        g • levelSixHeckePrimeRepresentative p j = levelSixHeckePrimeRepresentative p i :=
      Quotient.exact h
    exact primeRep_dvd_eq hp i j
      ((LevelSixDeterminantMatrix.leftOrbitRel_iff_dvd hp.pos hc _ _).mp hh)
  · intro x
    obtain ⟨t, ht⟩ := primeRep_exists hp (Quotient.out x)
    have hh := (LevelSixDeterminantMatrix.leftOrbitRel_iff_dvd hp.pos hc _ _).mpr ht
    exact ⟨t, (Quotient.sound hh).symm.trans (Quotient.out_eq x)⟩
@[simp] theorem levelSixHeckePrimeCosetEquiv_apply {p : ℕ} (hp : p.Prime) (hc : p.Coprime 6)
    (t : Option (ZMod p)) : levelSixHeckePrimeCosetEquiv hp hc t =
      Quotient.mk'' (levelSixHeckePrimeRepresentative p t) := by
  unfold levelSixHeckePrimeCosetEquiv
  rfl
end NewmanParity
end P10

section P11
open Complex Filter Set Topology
open scoped Real
namespace NewmanParity
end NewmanParity
end P11

section P12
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
end P12

section P13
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
end P13

section P14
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
theorem map_derivative_series (f : R →+* S) (A : PowerSeries R) :
    PowerSeries.map f (d⁄dX _ A) = d⁄dX _ (PowerSeries.map f A) := by
  ext n
  simp only [coeff_map, coeff_derivative, map_mul, map_add, map_one, map_natCast]
theorem constantCoeff_map_series (f : R →+* S) (A : PowerSeries R) :
    (PowerSeries.map f A).constantCoeff = f A.constantCoeff := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
theorem map_invOfUnit_one_series (f : R →+* S) (A : PowerSeries R)
    (hA : A.constantCoeff = 1) :
    PowerSeries.map f (A.invOfUnit 1) = (PowerSeries.map f A).invOfUnit 1 := by
  have h : (PowerSeries.map f A).constantCoeff = 1 := by
    rw [constantCoeff_map_series, hA, map_one]
  symm
  calc
    _ = (PowerSeries.map f (A.invOfUnit 1) * PowerSeries.map f A) *
        (PowerSeries.map f A).invOfUnit 1 := by
      rw [← map_mul, invOfUnit_mul _ _ hA, map_one, one_mul]
    _ = _ := by rw [mul_assoc, mul_invOfUnit _ _ h, mul_one]
theorem map_faberFactor (f : R →+* S) (A : PowerSeries R) (x : R) :
    PowerSeries.map f (faberFactor A x) = faberFactor (PowerSeries.map f A) (f x) := by
  simp [faberFactor]
theorem map_faberSeries (f : R →+* S) (A : PowerSeries R) (x : R)
    (hA : A.constantCoeff = 1) :
    PowerSeries.map f (faberSeries A x) = faberSeries (PowerSeries.map f A) (f x) := by
  simp only [faberSeries, map_mul, map_sub, PowerSeries.map_X, map_derivative_series,
    map_invOfUnit_one_series f _ ((constantCoeff_faberFactor A x).trans hA), map_faberFactor]
theorem coeff_faberSeries_eval₂ (f : R →+* S) (A : PowerSeries R)
    (hA : A.constantCoeff = 1) (x : S) (n : ℕ) :
    (faberSeries (PowerSeries.map f A) x).coeff n = (faberPolynomial A n).eval₂ f x := by
  let g : Polynomial R →+* S := Polynomial.eval₂RingHom f x
  have hg : g.comp Polynomial.C = f := by ext r; simp [g]
  have hc : (PowerSeries.map Polynomial.C A).constantCoeff = 1 := by
    rw [constantCoeff_map_series, hA, map_one]
  have h := map_faberSeries g (PowerSeries.map Polynomial.C A) Polynomial.X hc
  have hm : PowerSeries.map g (PowerSeries.map Polynomial.C A) = PowerSeries.map f A := by
    ext i
    rw [coeff_map, coeff_map, coeff_map, ← RingHom.comp_apply, hg]
  rw [hm] at h
  simpa [g, faberPolynomial, coeff_map] using (congrArg (PowerSeries.coeff n) h).symm
theorem coeff_faberSeries (A : PowerSeries R) (hA : A.constantCoeff = 1) (x : R) (n : ℕ) :
    (faberSeries A x).coeff n = (faberPolynomial A n).eval x := by
  have hm : PowerSeries.map (RingHom.id R) A = A := by ext i; simp
  simpa [hm, Polynomial.eval₂_id] using coeff_faberSeries_eval₂ (RingHom.id R) A hA x n
@[simp] theorem faberPolynomial_zero (A : PowerSeries R) (hA : A.constantCoeff = 1) :
    faberPolynomial A 0 = 1 := by
  rw [faberPolynomial, coeff_zero_eq_constantCoeff_apply]
  simp [faberSeries, constantCoeff_map_series, hA]
theorem faberPolynomial_succ (A : PowerSeries R) (hA : A.constantCoeff = 1) (n : ℕ) :
    faberPolynomial A (n + 1) = Polynomial.X * faberPolynomial A n +
      (Polynomial.C ((A - X * d⁄dX _ A).coeff (n + 1)) -
        ∑ i ∈ Finset.range (n + 1),
          Polynomial.C (A.coeff (i + 1)) * faberPolynomial A (n - i)) := by
  let U := PowerSeries.map Polynomial.C A
  let F := faberSeries U Polynomial.X
  have hU : U.constantCoeff = 1 := by
    simp [U, constantCoeff_map_series, hA]
  have hF : faberFactor U Polynomial.X * F = U - X * d⁄dX _ U := by
    dsimp only [F, faberSeries]
    rw [mul_left_comm, mul_invOfUnit _ _ ((constantCoeff_faberFactor U _).trans hU), mul_one]
  have hh := congrArg (PowerSeries.coeff (n + 1)) hF
  have hCX : coeff (n + 1) ((C Polynomial.X * X) * F) = Polynomial.X * coeff n F := by
    rw [mul_assoc, coeff_C_mul, ← pow_one (X : PowerSeries (Polynomial R)), coeff_X_pow_mul]
  have hN : U - X * d⁄dX _ U = PowerSeries.map Polynomial.C (A - X * d⁄dX _ A) := by
    simp [U, map_derivative_series]
  simp only [faberFactor, sub_mul, map_sub, hCX, hN, coeff_map] at hh
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i U * coeff j F),
    Finset.sum_range_succ', Nat.sub_zero, coeff_zero_eq_constantCoeff_apply, hU, one_mul] at hh
  simp only [Nat.add_sub_add_right, U, coeff_map] at hh
  change coeff (n + 1) F = Polynomial.X * coeff n F +
    (Polynomial.C ((A - X * d⁄dX _ A).coeff (n + 1)) -
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (A.coeff (i + 1)) * coeff (n - i) F)
  rw [map_sub, map_sub, ← hh]
  abel
theorem faberPolynomial_monic_natDegree [Nontrivial R] (A : PowerSeries R)
    (hA : A.constantCoeff = 1) (n : ℕ) :
    (faberPolynomial A n).Monic ∧ (faberPolynomial A n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [faberPolynomial_zero A hA]
    | succ n =>
      obtain ⟨hm, hd⟩ := ih n (Nat.lt_succ_self n)
      rw [faberPolynomial_succ A hA n]
      let P := Polynomial.X * faberPolynomial A n
      let H := Polynomial.C ((A - X * d⁄dX _ A).coeff (n + 1)) -
        ∑ i ∈ Finset.range (n + 1), Polynomial.C (A.coeff (i + 1)) * faberPolynomial A (n - i)
      change (P + H).Monic ∧ (P + H).natDegree = n + 1
      have hp : P.Monic := Polynomial.monic_X.mul hm
      have hpd : P.natDegree = n + 1 := by
        simpa [P, hd, add_comm] using Polynomial.natDegree_X_mul hm.ne_zero
      have hH : H.natDegree ≤ n := by
        dsimp only [H]
        apply (Polynomial.natDegree_sub_le _ _).trans
        rw [Polynomial.natDegree_C, max_eq_right (Nat.zero_le _)]
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro i hi
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add, (ih (n - i) (by omega)).2]
        exact Nat.sub_le _ _
      have hle : (P + H).natDegree ≤ n + 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le hpd.le (hH.trans (Nat.le_succ _)))
      have hc : (P + H).coeff (n + 1) = 1 := by
        rw [Polynomial.coeff_add, ← hpd, Polynomial.coeff_natDegree, hp.leadingCoeff,
          hpd, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hH), add_zero]
      have hdeg : (P + H).natDegree = n + 1 :=
        le_antisymm hle (Polynomial.le_natDegree_of_ne_zero (hc.trans_ne one_ne_zero))
      exact ⟨by rw [Polynomial.Monic, ← Polynomial.coeff_natDegree, hdeg, hc], hdeg⟩
noncomputable def regularLogDerivative (A : PowerSeries R) : PowerSeries R :=
  X * d⁄dX _ A * A.invOfUnit 1
theorem map_regularLogDerivative (f : R →+* S) (A : PowerSeries R)
    (hA : A.constantCoeff = 1) :
    PowerSeries.map f (regularLogDerivative A) = regularLogDerivative (PowerSeries.map f A) := by
  simp only [regularLogDerivative, map_mul, PowerSeries.map_X, map_derivative_series,
    map_invOfUnit_one_series f A hA]
theorem regularLogDerivative_mul (A B : PowerSeries R)
    (hA : A.constantCoeff = 1) (hB : B.constantCoeff = 1) :
    regularLogDerivative (A * B) = regularLogDerivative A + regularLogDerivative B := by
  have hc : (A * B).constantCoeff = 1 := by rw [map_mul, hA, hB, mul_one]
  have hinv : (A * B).invOfUnit 1 = A.invOfUnit 1 * B.invOfUnit 1 := by
    calc
      _ = (A * B).invOfUnit 1 * ((A * A.invOfUnit 1) * (B * B.invOfUnit 1)) := by
        rw [mul_invOfUnit _ _ hA, mul_invOfUnit _ _ hB, mul_one, mul_one]
      _ = ((A * B).invOfUnit 1 * (A * B)) * (A.invOfUnit 1 * B.invOfUnit 1) := by ac_rfl
      _ = _ := by rw [invOfUnit_mul _ _ hc, one_mul]
  rw [regularLogDerivative, Derivation.leibniz, hinv]
  simp only [smul_eq_mul, mul_add, add_mul]
  unfold regularLogDerivative
  calc
    _ = (A * A.invOfUnit 1) * (X * d⁄dX _ B * B.invOfUnit 1) +
        (B * B.invOfUnit 1) * (X * d⁄dX _ A * A.invOfUnit 1) := by ac_rfl
    _ = _ := by rw [mul_invOfUnit _ _ hA, mul_invOfUnit _ _ hB, one_mul, one_mul, add_comm]
theorem faberSeries_eq (A : PowerSeries R) (hA : A.constantCoeff = 1) (x : R) :
    faberSeries A x = 1 - regularLogDerivative (faberFactor A x) := by
  have hf : faberFactor A x * (faberFactor A x).invOfUnit 1 = 1 :=
    mul_invOfUnit _ _ ((constantCoeff_faberFactor A x).trans hA)
  nth_rw 1 [← hf]
  simp only [faberSeries, regularLogDerivative, faberFactor, map_sub, Derivation.leibniz,
    derivative_C, derivative_X, smul_eq_mul, mul_zero, mul_one, add_zero]
  ring
open scoped LaurentSeries
noncomputable def shiftedSeries (A : PowerSeries R) (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => A.coeff (n + k)
theorem shiftedSeries_zero (A : PowerSeries R) : shiftedSeries A 0 = A := by
  ext n
  simp [shiftedSeries]
theorem shiftedSeries_eq (A : PowerSeries R) (k : ℕ) :
    shiftedSeries A k = C (A.coeff k) + X * shiftedSeries A (k + 1) := by
  ext n
  cases n with
  | zero =>
    simp only [map_add, coeff_C, ite_true, coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_X, zero_mul, add_zero]
    rw [← coeff_zero_eq_constantCoeff_apply, shiftedSeries, coeff_mk, Nat.zero_add]
  | succ n =>
    rw [map_add, ← pow_one (X : PowerSeries R), coeff_X_pow_mul]
    simp [shiftedSeries, Nat.succ_add, Nat.add_assoc]
noncomputable def dividedDifference (A : PowerSeries R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun n => if n = 0 then 1 else - X * shiftedSeries A (n + 1)
noncomputable abbrev poleMonomial : LaurentSeries R := HahnSeries.single (-1) 1
theorem pole_mul_ofPowerSeries_X :
    (poleMonomial : LaurentSeries R) * ((X : PowerSeries R) : LaurentSeries R) = 1 := by
  rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
  simp [HahnSeries.single_zero_one]
theorem constantCoeff_ofPowerSeries (x : R) :
    ((C x : PowerSeries R) : LaurentSeries R) = HahnSeries.C x := HahnSeries.ofPowerSeries_C x
theorem pole_mul_shiftedSeries (A : PowerSeries R) (k : ℕ) :
    (poleMonomial : LaurentSeries R) * (shiftedSeries A k : LaurentSeries R) =
      poleMonomial * HahnSeries.C (A.coeff k) + (shiftedSeries A (k + 1) : LaurentSeries R) := by
  nth_rw 1 [shiftedSeries_eq A k]
  rw [PowerSeries.coe_add, PowerSeries.coe_mul, constantCoeff_ofPowerSeries, mul_add,
    ← mul_assoc, pole_mul_ofPowerSeries_X, one_mul]
theorem dividedDifference_factorization (A : PowerSeries R)
    (hA : A.constantCoeff = 1) :
    faberFactor (PowerSeries.map HahnSeries.C A) (poleMonomial * (A : LaurentSeries R)) =
      faberFactor 1 poleMonomial *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ R) (dividedDifference A) := by
  have h (k : ℕ) := pole_mul_shiftedSeries A k
  have hz := h 0
  rw [shiftedSeries_zero, coeff_zero_eq_constantCoeff_apply, hA, map_one, mul_one] at hz
  apply PowerSeries.ext
  intro n
  simp only [faberFactor, sub_mul, one_mul, map_sub, coeff_map, mul_assoc, coeff_C_mul]
  have hx := coeff_X_pow_mul' (PowerSeries.map (HahnSeries.ofPowerSeries ℤ R)
    (dividedDifference A)) 1 n
  rw [pow_one] at hx
  rw [hx, coeff_map, coeff_X]
  cases n with
  | zero => simp [dividedDifference, coeff_zero_eq_constantCoeff_apply, hA]
  | succ n =>
    cases n with
    | zero =>
      suffices HahnSeries.C (A.coeff 1) - poleMonomial * (A : LaurentSeries R) =
          -(HahnSeries.single 1 1 * (shiftedSeries A 2 : LaurentSeries R)) - poleMonomial by
        simpa [dividedDifference, PowerSeries.coe_mul] using this
      rw [hz]
      have hs := congrArg (HahnSeries.ofPowerSeries ℤ R) (shiftedSeries_eq A 1)
      simp only [map_add, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X] at hs
      rw [hs]
      abel
    | succ n =>
      suffices HahnSeries.C (A.coeff (n + 2)) =
          -(((X : PowerSeries R) : LaurentSeries R) * (shiftedSeries A (n + 3) : LaurentSeries R)) +
            poleMonomial * (((X : PowerSeries R) : LaurentSeries R) *
              (shiftedSeries A (n + 2) : LaurentSeries R)) by
        simpa [dividedDifference, PowerSeries.coe_mul] using this
      rw [← mul_assoc, pole_mul_ofPowerSeries_X, one_mul, shiftedSeries_eq A (n + 2),
        PowerSeries.coe_add, PowerSeries.coe_mul, constantCoeff_ofPowerSeries]
      abel
theorem faberPolynomial_one (n : ℕ) :
    faberPolynomial (1 : PowerSeries R) n = Polynomial.X ^ n := by
  induction n with
  | zero => rw [pow_zero, faberPolynomial_zero _ (by simp)]
  | succ n ih =>
    rw [faberPolynomial_succ 1 (by simp), ih, pow_succ']
    simp [coeff_one]
theorem constCoeff_dividedDifference (A : PowerSeries R) :
    (dividedDifference A).constantCoeff = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply, dividedDifference, -coeff_zero_eq_constantCoeff]
theorem map_constCoeff_dividedDifference (A : PowerSeries R) :
    PowerSeries.map (constantCoeff (R := R)) (dividedDifference A) = 1 := by
  ext n
  cases n <;> simp [dividedDifference]
theorem eval₂_faberPolynomial_polar (A : PowerSeries R) (hA : A.constantCoeff = 1) (n : ℕ) :
    ∃ B : PowerSeries R, B.constantCoeff = 0 ∧
      (faberPolynomial A n).eval₂ HahnSeries.C
        (HahnSeries.single (-1 : ℤ) 1 * (A : LaurentSeries R)) =
        (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) ^ n + (B : LaurentSeries R) := by
  let D := dividedDifference A
  let j : LaurentSeries R := poleMonomial * (A : LaurentSeries R)
  let f := HahnSeries.ofPowerSeries ℤ R
  have hD : D.constantCoeff = 1 := constCoeff_dividedDifference A
  have hJ : (PowerSeries.map (HahnSeries.C (Γ := ℤ)) A).constantCoeff = (1 : LaurentSeries R) := by
    simp [constantCoeff_map_series, hA]
  have hmD : (PowerSeries.map f D).constantCoeff = 1 := by
    simp [constantCoeff_map_series, hD]
  have hs : faberSeries (PowerSeries.map HahnSeries.C A) j =
      faberSeries 1 poleMonomial - PowerSeries.map f (regularLogDerivative D) := by
    rw [faberSeries_eq _ hJ, dividedDifference_factorization A hA,
      regularLogDerivative_mul _ _ (by simp) hmD, ← map_regularLogDerivative f D hD,
      faberSeries_eq 1 (by simp), sub_add_eq_sub_sub]
  have hzero : PowerSeries.map (constantCoeff (R := R)) (regularLogDerivative D) = 0 := by
    rw [map_regularLogDerivative _ D hD, map_constCoeff_dividedDifference A]
    simp [regularLogDerivative]
  refine ⟨- (regularLogDerivative D).coeff n, ?_, ?_⟩
  · have h := congrArg (PowerSeries.coeff n) hzero
    rw [coeff_map, map_zero] at h
    rw [map_neg, h, neg_zero]
  · change (faberPolynomial A n).eval₂ HahnSeries.C j =
      poleMonomial ^ n + f (- (regularLogDerivative D).coeff n)
    rw [← coeff_faberSeries_eval₂ (HahnSeries.C (Γ := ℤ)) A hA j n, hs, map_sub, coeff_map,
      coeff_faberSeries 1 (by simp), faberPolynomial_one, Polynomial.eval_pow,
      Polynomial.eval_X, map_neg, sub_eq_add_neg]
end CommRing
end NewmanParity
end P14

section P15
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
  rw [show pentagonal 1 = 1 by norm_num [pentagonal_def]] at h'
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
set_option maxHeartbeats 1200000 in
theorem levelSixJ_eq_single_mul_regular (R : Type*) [CommRing R] :
    levelSixJ R = HahnSeries.single (-1 : ℤ) 1 * (levelSixRegular R : LaurentSeries R) := by
  have h : (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) * (X : PowerSeries R) = 1 := by
    rw [HahnSeries.ofPowerSeries_X, HahnSeries.single_mul_single]
    simp [HahnSeries.single_zero_one]
  simp only [levelSixJ, levelSixU, levelSixUInv, levelSixRegular, PowerSeries.coe_add,
    PowerSeries.coe_mul, PowerSeries.coe_pow, map_ofNat, mul_add]
  rw [show (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) * (4 * (X : PowerSeries R)) = 4 by
    rw [mul_left_comm, h, mul_one]]
  have h₂ : (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) *
      ((X : PowerSeries R) : LaurentSeries R) ^ 2 = HahnSeries.single 1 1 := by
    rw [pow_two, ← mul_assoc, h, one_mul, HahnSeries.ofPowerSeries_X]
  congr 1
  rw [← h₂]
  ring
noncomputable def levelSixFaber (R : Type*) [CommRing R] (n : ℕ) : Polynomial R :=
  faberPolynomial (levelSixRegular R) n
theorem eval₂_levelSixFaber_polar (R : Type*) [CommRing R] (n : ℕ) :
    ∃ B : PowerSeries R, B.constantCoeff = 0 ∧
      (levelSixFaber R n).eval₂ HahnSeries.C (levelSixJ R) =
        (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) ^ n + (B : LaurentSeries R) := by
  rw [levelSixJ_eq_single_mul_regular]
  exact eval₂_faberPolynomial_polar _ (constantCoeff_levelSixRegular R) n
end NewmanParity
end P15

section P16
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
theorem levelSixRegularAnalyticJ_qParam (z : UpperHalfPlane) :
    levelSixRegularAnalyticJ (Function.Periodic.qParam 1 (z : ℂ)) =
      Function.Periodic.qParam 1 (z : ℂ) * levelSixAnalyticJ z :=
  (qParam_mul_levelSixAnalyticJ z).symm
theorem analyticAt_levelSixRegularAnalyticJ : AnalyticAt ℂ levelSixRegularAnalyticJ 0 := by
  unfold levelSixRegularAnalyticJ
  have hA := analyticAt_levelSixRegularAnalyticU
  exact (hA.fun_add (analyticAt_const.fun_mul analyticAt_id)).fun_add
    ((analyticAt_const.fun_mul (analyticAt_id.fun_pow 2)).fun_div hA
      (by rw [levelSixRegularAnalyticU_zero]; exact one_ne_zero))
theorem invOfUnit_levelSixRegularU :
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
theorem complexTaylor_levelSixRegularAnalyticJ :
    complexTaylor levelSixRegularAnalyticJ = levelSixRegular ℂ := by
  have hA := analyticAt_levelSixRegularAnalyticU
  have hA0 : levelSixRegularAnalyticU 0 ≠ 0 := by
    rw [levelSixRegularAnalyticU_zero]; exact one_ne_zero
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
  unfold levelSixRegularAnalyticJ levelSixRegular
  simp only [div_eq_mul_inv]
  rw [complexTaylor_add (hA.fun_add h4a) (h81a.fun_mul (hA.fun_inv hA0)),
    complexTaylor_add hA h4a, complexTaylor_mul h81a (hA.fun_inv hA0), h4, h81,
    complexTaylor_inv hA levelSixRegularAnalyticU_zero,
    complexTaylor_levelSixRegularAnalyticU, invOfUnit_levelSixRegularU]
end NewmanParity
end P16

section P17
open UpperHalfPlane PowerSeries Filter Topology
namespace NewmanParity
end NewmanParity
end P17

section P18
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
end NewmanParity
end P18

section P19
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
end P19

section P20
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
end P20

section P21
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
end P21

section P22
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
end P22

section P23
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
theorem surjective_levelSixAnalyticOrbitJ : Function.Surjective levelSixAnalyticOrbitJ := by
  have hc : IsClopen (Set.range levelSixAnalyticOrbitJ) :=
    ⟨isProperMap_levelSixAnalyticOrbitJ.isClosedMap.isClosed_range,
      isOpenMap_levelSixAnalyticOrbitJ.isOpen_range⟩
  have hn : (Set.range levelSixAnalyticOrbitJ).Nonempty := ⟨_, levelSixAnalyticOrbitMk .I, rfl⟩
  exact Set.range_eq_univ.mp (hc.eq_univ hn)
end NewmanParity
end P23

section P24
namespace NewmanParity
open UpperHalfPlane
def levelSixFormEight : LevelSixCMForm 8 :=
  ⟨⟨6, -4, 1, by decide, by decide⟩, by decide⟩
end NewmanParity
end P24

section P25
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
end P25

section P26
open Complex UpperHalfPlane Filter
open scoped MatrixGroups Topology Manifold
namespace NewmanParity
variable {n : ℕ} {r : ℤ} {β : ZMod 12}
noncomputable def LevelSixEllipticMatrix.complexMobius
    (M : LevelSixEllipticMatrix n r β) (z : ℂ) : ℂ :=
  ((M.matrix 0 0 : ℂ) * z + (M.matrix 0 1 : ℂ)) /
    ((M.matrix 1 0 : ℂ) * z + (M.matrix 1 1 : ℂ))
end NewmanParity
end P26

section P27
open Complex Filter UpperHalfPlane Set Topology
open scoped MatrixGroups
namespace NewmanParity
end NewmanParity
end P27

section P28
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
theorem levelSixDeterminantDiagonalFactor_out {n : ℕ} (hn : 0 < n)
    (c : LevelSixDeterminantCoset n) (z : ℍ) :
    levelSixDeterminantDiagonalFactor hn c z = levelSixAnalyticJ z -
      levelSixAnalyticJ ((Quotient.out c).realMatrix hn • z) := by
  conv_lhs => rw [← Quotient.out_eq c]
  rfl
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
end P28

section P29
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
theorem LevelSixDeterminantMatrix.realMatrix_mul_smul {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : LevelSixDeterminantMatrix n) (B : LevelSixDeterminantMatrix m) (z : ℍ) :
    (A.mul B).realMatrix (Nat.mul_pos hn hm) • z = A.realMatrix hn • (B.realMatrix hm • z) := by
  rw [← mul_smul]
  congr 1
  apply Units.ext
  change (Int.castRingHom ℝ).mapMatrix (A.matrix * B.matrix) =
    (Int.castRingHom ℝ).mapMatrix A.matrix * (Int.castRingHom ℝ).mapMatrix B.matrix
  exact map_mul _ _ _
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
theorem degreeTwo_realMatrix :
    (levelSixAtkinIntegral true false).realMatrix (levelSixAtkinDegree_pos true false) =
      levelSixW₂Matrix := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [levelSixAtkinIntegral,
    LevelSixDeterminantMatrix.realMatrix, levelSixW₂Matrix]
theorem degreeThree_realMatrix :
    (levelSixAtkinIntegral false true).realMatrix (levelSixAtkinDegree_pos false true) =
      levelSixW₃Matrix := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [levelSixAtkinIntegral,
    LevelSixDeterminantMatrix.realMatrix, levelSixW₃Matrix]
theorem levelSixAtkinIntegral_realMatrix_smul (b c : Bool) (z : ℍ) :
    (levelSixAtkinIntegral b c).realMatrix (levelSixAtkinDegree_pos b c) • z =
      levelSixAtkinRepresentative b c z := by
  cases b <;> cases c
  · rw [levelSixAtkinRepresentative_zero, Equiv.Perm.one_apply]
    have h : (levelSixAtkinIntegral false false).realMatrix
        (levelSixAtkinDegree_pos false false) = 1 := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [LevelSixDeterminantMatrix.realMatrix,
        levelSixAtkinIntegral, Matrix.one_apply]
    rw [h, one_smul]
  · rw [degreeThree_realMatrix]
    rfl
  · rw [degreeTwo_realMatrix]
    rfl
  · have h : (levelSixAtkinIntegral true true).realMatrix
        (levelSixAtkinDegree_pos true true) = levelSixW₂Matrix * levelSixW₃Matrix := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [LevelSixDeterminantMatrix.realMatrix,
        levelSixAtkinIntegral, levelSixW₂Matrix, levelSixW₃Matrix,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h, mul_smul]
    rfl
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
end P29

section P30
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
variable {n : ℕ}
theorem LevelSixDeterminantMatrix.coe_realMatrix_smul (A : LevelSixDeterminantMatrix n)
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
theorem LevelSixDeterminantMatrix.denom_ne_zero (A : LevelSixDeterminantMatrix n)
    (hn : 0 < n) (z : ℍ) :
    (A.matrix 1 0 : ℂ) * (z : ℂ) + (A.matrix 1 1 : ℂ) ≠ 0 := by
  have h := UpperHalfPlane.denom_ne_zero (A.realMatrix hn) z
  rw [UpperHalfPlane.denom] at h
  change (((A.matrix 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A.matrix 1 1 : ℝ) : ℂ)) ≠ 0 at h
  push_cast at h
  exact h
def LevelSixDeterminantMatrix.neg (A : LevelSixDeterminantMatrix n) :
    LevelSixDeterminantMatrix n := by
  refine ⟨-A.matrix, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    simp only [Matrix.neg_apply, neg_mul_neg, ← Matrix.det_fin_two, A.determinant]
  · exact dvd_neg.mpr A.level
end NewmanParity
end P30

section P31
open Matrix UpperHalfPlane
namespace NewmanParity
end NewmanParity
end P31

section P32
open UpperHalfPlane Set
open scoped BigOperators
namespace NewmanParity
theorem analyticAt_levelSixDeterminantDiagonalFactor {n : ℕ} (hn : 0 < n)
    (C : LevelSixDeterminantCoset n) (z : ℍ) :
    AnalyticAt ℂ (fun w : ℂ ↦ levelSixDeterminantDiagonalFactor hn C (ofComplex w)) (z : ℂ) := by
  let A := Quotient.out C
  let J := levelSixAnalyticJ ∘ ofComplex
  let F (w : ℂ) := ((A.matrix 0 0 : ℂ) * w + (A.matrix 0 1 : ℂ)) /
    ((A.matrix 1 0 : ℂ) * w + (A.matrix 1 1 : ℂ))
  have hJ : AnalyticAt ℂ J (z : ℂ) := analyticOnNhd_levelSixAnalyticJ (z : ℂ) z.coe_im_pos
  have hF : AnalyticAt ℂ F (z : ℂ) := ((analyticAt_const.mul analyticAt_id).add
    analyticAt_const).div ((analyticAt_const.mul analyticAt_id).add analyticAt_const)
    (A.denom_ne_zero hn z)
  have hFz : F (z : ℂ) = (A.realMatrix hn • z : ℍ) :=
    (A.coe_realMatrix_smul hn z).symm
  have hJF : AnalyticAt ℂ J (F (z : ℂ)) := by
    rw [hFz]
    exact analyticOnNhd_levelSixAnalyticJ _ (A.realMatrix hn • z : ℍ).coe_im_pos
  apply (hJ.sub (hJF.comp hF)).congr
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.coe_im_pos] with w hw
  let τ : ℍ := ⟨w, hw⟩
  have hFw : F w = (A.realMatrix hn • τ : ℍ) := (A.coe_realMatrix_smul hn τ).symm
  change J w - J (F w) = _
  rw [hFw, show w = (τ : ℂ) from rfl]
  simp only [J, Function.comp_apply, ofComplex_apply, levelSixDeterminantDiagonalFactor_out]
  rfl
end NewmanParity
end P32

section P33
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
theorem gammaRightMultiply_realMatrix_smul {n : ℕ} (hn : 0 < n)
    (g : CongruenceSubgroup.Gamma0 6) (M : LevelSixDeterminantMatrix n) (z : ℍ) :
    (gammaRightMultiply g M).realMatrix hn • z = M.realMatrix hn • (g : SL(2, ℤ)) • z := by
  change _ = M.realMatrix hn • (Matrix.SpecialLinearGroup.mapGL ℝ g.val • z)
  rw [← mul_smul]
  congr 1
  apply Units.ext
  change (Int.castRingHom ℝ).mapMatrix (M.matrix * (g.val : Matrix (Fin 2) (Fin 2) ℤ)) = _
  rw [map_mul]
  rfl
theorem diagonalFactor_gammaRight {n : ℕ} (hn : 0 < n)
    (g : CongruenceSubgroup.Gamma0 6) (C : LevelSixDeterminantCoset n) (z : ℍ) :
    levelSixDeterminantDiagonalFactor hn C (levelSixGammaPerm g z) =
      levelSixDeterminantDiagonalFactor hn (gammaCosetRightEquiv g C) z := by
  refine Quotient.inductionOn C fun M ↦ ?_
  change levelSixDeterminantDiagonalFactor hn (Quotient.mk _ M) (levelSixGammaPerm g z) =
    levelSixDeterminantDiagonalFactor hn (Quotient.mk _ (gammaRightMultiply g M)) z
  rw [levelSixDeterminantDiagonalFactor_mk, levelSixDeterminantDiagonalFactor_mk,
    levelSixAnalyticJ_invariant (levelSixGammaPerm_mem g), levelSixGammaPerm_apply,
    gammaRightMultiply_realMatrix_smul]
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
theorem genMatrix_act (p : Bool) (z : ℍ) :
    (genMatrix p).realMatrix (genDegree_pos p) • z = levelSixAtkinPerm p z := by
  rw [levelSixAtkinIntegral_realMatrix_smul]
  cases p <;> simp [levelSixAtkinRepresentative, optionalAtkin]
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
theorem atkinConj_act {n : ℕ} (hn : 0 < n) (p : Bool)
    (M : LevelSixDeterminantMatrix n) (z : ℍ) :
    M.realMatrix hn • levelSixAtkinPerm p z =
      levelSixAtkinPerm p ((M.atkinConj p).realMatrix hn • z) := by
  rw [← genMatrix_act, ← genMatrix_act, ← LevelSixDeterminantMatrix.realMatrix_mul_smul hn
    (genDegree_pos p), ← LevelSixDeterminantMatrix.realMatrix_mul_smul (genDegree_pos p) hn]
  congr 1
  apply Units.ext
  exact congrArg ((Int.castRingHom ℝ).mapMatrix) (atkinConj_spec p M).symm
theorem diagonalFactor_atkin {n : ℕ} (hn : 0 < n)
    (p : Bool) (C : LevelSixDeterminantCoset n) (z : ℍ) :
    levelSixDeterminantDiagonalFactor hn C (levelSixAtkinPerm p z) =
      levelSixDeterminantDiagonalFactor hn (atkinCosetEquiv p C) z := by
  refine Quotient.inductionOn C fun M ↦ ?_
  change levelSixDeterminantDiagonalFactor hn (Quotient.mk _ M) (levelSixAtkinPerm p z) =
    levelSixDeterminantDiagonalFactor hn (Quotient.mk _ (M.atkinConj p)) z
  rw [levelSixDeterminantDiagonalFactor_mk, levelSixDeterminantDiagonalFactor_mk,
    atkinConj_act, levelSixAnalyticJ_invariant (levelSixAtkinPerm_mem p),
    levelSixAnalyticJ_invariant (levelSixAtkinPerm_mem p)]
end NewmanParity
end P33

section P34
open Matrix UpperHalfPlane
open scoped BigOperators MatrixGroups
namespace NewmanParity
noncomputable def levelSixDeterminantHecke {n : ℕ} (hn : 0 < n)
    (f : ℂ → ℂ) (z : ℍ) : ℂ := by
  classical
  letI : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  letI : Fintype (LevelSixDeterminantCoset n) := Fintype.ofFinite _
  exact ∑ C : LevelSixDeterminantCoset n,
    f (levelSixAnalyticJ z - levelSixDeterminantDiagonalFactor hn C z)
theorem levelSixDeterminantHecke_eq_sum {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι]
    (e : ι ≃ LevelSixDeterminantCoset n) (A : ι → LevelSixDeterminantMatrix n)
    (he : ∀ i, e i = Quotient.mk'' (A i)) (f : ℂ → ℂ) (z : ℍ) :
    levelSixDeterminantHecke hn f z = ∑ i, f (levelSixAnalyticJ ((A i).realMatrix hn • z)) := by
  classical
  letI : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  letI : Fintype (LevelSixDeterminantCoset n) := Fintype.ofFinite _
  unfold levelSixDeterminantHecke
  refine (Fintype.sum_equiv e
    (fun i ↦ f (levelSixAnalyticJ ((A i).realMatrix hn • z)))
    (fun C ↦ f (levelSixAnalyticJ z - levelSixDeterminantDiagonalFactor hn C z)) ?_).symm
  intro i
  rw [he, levelSixDeterminantDiagonalFactor_mk, sub_sub_cancel]
theorem levelSixDeterminantHecke_invariant_of_equiv {n : ℕ} (hn : 0 < n)
    (g : Equiv.Perm ℍ) (hg : g ∈ levelSixProjectiveGroup)
    (e : LevelSixDeterminantCoset n ≃ LevelSixDeterminantCoset n)
    (he : ∀ C z, levelSixDeterminantDiagonalFactor hn C (g z) =
      levelSixDeterminantDiagonalFactor hn (e C) z) (f : ℂ → ℂ) (z : ℍ) :
    levelSixDeterminantHecke hn f (g z) = levelSixDeterminantHecke hn f z := by
  classical
  letI : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  letI : Fintype (LevelSixDeterminantCoset n) := Fintype.ofFinite _
  unfold levelSixDeterminantHecke
  refine Fintype.sum_equiv e _ _ (fun C ↦ ?_)
  rw [levelSixAnalyticJ_invariant hg, he]
theorem levelSixDeterminantHecke_invariant {n : ℕ} (hn : 0 < n)
    (f : ℂ → ℂ) (g : levelSixProjectiveGroup) (z : ℍ) :
    levelSixDeterminantHecke hn f (g.val z) = levelSixDeterminantHecke hn f z := by
  obtain ⟨γ, b, c, hγ⟩ := levelSixProjectiveGroup_normalForm g.property
  rw [hγ, Equiv.Perm.mul_apply,
    levelSixDeterminantHecke_invariant_of_equiv hn (levelSixGammaPerm γ)
      (levelSixGammaPerm_mem γ) (gammaCosetRightEquiv γ) (diagonalFactor_gammaRight hn γ)]
  have hAtkin (p : Bool) (w : ℍ) :
      levelSixDeterminantHecke hn f (levelSixAtkinPerm p w) = levelSixDeterminantHecke hn f w :=
    levelSixDeterminantHecke_invariant_of_equiv hn (levelSixAtkinPerm p) (levelSixAtkinPerm_mem p)
      (atkinCosetEquiv p) (diagonalFactor_atkin hn p) f w
  cases b <;> cases c <;> simp [levelSixAtkinRepresentative, optionalAtkin, hAtkin]
theorem analyticAt_levelSixDeterminantHecke {n : ℕ} (hn : 0 < n) (f : ℂ → ℂ)
    (hf : ∀ x : ℂ, AnalyticAt ℂ f x) (z : ℍ) :
    AnalyticAt ℂ (levelSixDeterminantHecke hn f ∘ ofComplex) (z : ℂ) := by
  classical
  letI : Finite (LevelSixDeterminantCoset n) := finite_levelSixDeterminantCoset hn
  letI : Fintype (LevelSixDeterminantCoset n) := Fintype.ofFinite _
  change AnalyticAt ℂ (fun w : ℂ ↦ ∑ C : LevelSixDeterminantCoset n,
    f (levelSixAnalyticJ (ofComplex w) - levelSixDeterminantDiagonalFactor hn C (ofComplex w))) _
  apply Finset.analyticAt_fun_sum
  intro C _
  exact (hf _).comp ((analyticOnNhd_levelSixAnalyticJ (z : ℂ) z.coe_im_pos).fun_sub
    (analyticAt_levelSixDeterminantDiagonalFactor hn C z))
theorem levelSixDeterminantHecke_prime {p : ℕ} (hp : p.Prime) (hc : p.Coprime 6)
    (f : ℂ → ℂ) (z : ℍ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    levelSixDeterminantHecke hp.pos f z =
      f (levelSixAnalyticJ (ofComplex ((p : ℂ) * (z : ℂ)))) +
        ∑ t : ZMod p, f (levelSixAnalyticJ (ofComplex (((z : ℂ) + (t.val : ℂ)) / (p : ℂ)))) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [levelSixDeterminantHecke_eq_sum hp.pos (levelSixHeckePrimeCosetEquiv hp hc)
    (levelSixHeckePrimeRepresentative p) (levelSixHeckePrimeCosetEquiv_apply hp hc),
    Fintype.sum_option]
  have h (t : Option (ZMod p)) :
      ((levelSixHeckePrimeRepresentative p t).realMatrix hp.pos • z : ℍ) =
        ofComplex (match t with
          | none => (p : ℂ) * (z : ℂ)
          | some b => ((z : ℂ) + (b.val : ℂ)) / (p : ℂ)) := by
    rw [← ofComplex_apply ((levelSixHeckePrimeRepresentative p t).realMatrix hp.pos • z : ℍ),
      (levelSixHeckePrimeRepresentative p t).coe_realMatrix_smul hp.pos z]
    congr 1
    cases t <;> simp [levelSixHeckePrimeRepresentative, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val']
  rw [h none]
  congr 1
  exact Finset.sum_congr rfl (fun t _ ↦ by rw [h (some t)])
end NewmanParity
end P34

section P35
open Complex Filter ModularForm UpperHalfPlane ModularGroup Polynomial
open scoped MatrixGroups ModularForm Topology Manifold Real
namespace NewmanParity
noncomputable def negativeThetaLogDerivative (f : ℂ → ℂ) (z : ℍ) : ℂ :=
  -(2 * π * Complex.I)⁻¹ * logDeriv f z
noncomputable def integralMoebius (γ : SL(2, ℤ)) (z : ℂ) : ℂ :=
  num γ z / denom γ z
noncomputable def levelSixTraceArgument (P : Polynomial ℂ) (z : ℂ) : ℂ :=
  P.eval (levelSixAnalyticJ (ofComplex z))
theorem analyticOnNhd_levelSixTraceArgument (P : Polynomial ℂ) :
    AnalyticOnNhd ℂ (levelSixTraceArgument P) upperHalfPlaneSet := by
  have h := (UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_levelSixAnalyticJ).analyticOnNhd
    isOpen_upperHalfPlaneSet
  exact fun z hz ↦ (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P _ trivial).comp (h z hz)
end NewmanParity
end P35

section P36
open Complex Filter Function UpperHalfPlane ModularGroup
open scoped Topology Real PowerSeries MatrixGroups ModularForm LaurentSeries
namespace NewmanParity
noncomputable def normalizedTraceSeries {R : Type*} [CommRing R] (P : Polynomial R) :
    PowerSeries R :=
  ∑ i ∈ Finset.range (P.natDegree + 1), PowerSeries.C (P.coeff i) * levelSixRegular R ^ i *
    PowerSeries.X ^ (P.natDegree - i)
theorem coe_normalizedTraceSeries_eq {R : Type*} [CommRing R]
    (P : Polynomial R) :
    (normalizedTraceSeries P : LaurentSeries R) =
      ((PowerSeries.X : PowerSeries R) : LaurentSeries R) ^ P.natDegree *
        P.eval₂ HahnSeries.C (levelSixJ R) := by
  let q := ((PowerSeries.X : PowerSeries R) : LaurentSeries R)
  let J := levelSixJ R
  have hqJ : q * J = (levelSixRegular R : LaurentSeries R) := by
    have hq : q * (HahnSeries.single (-1 : ℤ) 1 : LaurentSeries R) = 1 := by
      rw [show q = (HahnSeries.single 1 1 : LaurentSeries R) from HahnSeries.ofPowerSeries_X,
        HahnSeries.single_mul_single]
      simp [HahnSeries.single_zero_one]
    rw [show J = levelSixJ R by rfl, levelSixJ_eq_single_mul_regular, ← mul_assoc, hq, one_mul]
  unfold normalizedTraceSeries
  change HahnSeries.ofPowerSeries ℤ R (∑ i ∈ _, _) = q ^ P.natDegree * P.eval₂ _ J
  rw [map_sum, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hni : i + (P.natDegree - i) = P.natDegree := by
    have hi' := Finset.mem_range.mp hi
    omega
  simp only [map_mul, map_pow, HahnSeries.ofPowerSeries_C]
  change HahnSeries.C (P.coeff i) * (↑(levelSixRegular R) : LaurentSeries R) ^ i *
    q ^ (P.natDegree - i) = q ^ P.natDegree * (HahnSeries.C (P.coeff i) * J ^ i)
  have he : q ^ P.natDegree = q ^ i * q ^ (P.natDegree - i) := by
    rw [← pow_add, hni]
  rw [← hqJ, mul_pow, he]
  ring
noncomputable def normalizedTraceGerm (P : Polynomial ℂ) (q : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * levelSixRegularAnalyticJ q ^ i *
    q ^ (P.natDegree - i)
@[simp] theorem constantCoeff_normalizedTraceSeries {R : Type*} [CommRing R]
    {P : Polynomial R} (hP : P.Monic) : (normalizedTraceSeries P).constantCoeff = 1 := by
  simp only [normalizedTraceSeries, map_sum, map_mul, map_pow, PowerSeries.constantCoeff_C,
    constantCoeff_levelSixRegular, one_pow, mul_one, PowerSeries.constantCoeff_X]
  rw [Finset.sum_eq_single P.natDegree]
  · simp [hP.coeff_natDegree]
  · intro i hi hne
    have := Finset.mem_range.mp hi
    rw [zero_pow (by omega : P.natDegree - i ≠ 0), mul_zero]
  · simp
@[simp] theorem normalizedTraceGerm_zero {P : Polynomial ℂ} (hP : P.Monic) :
    normalizedTraceGerm P 0 = 1 := by
  simp only [normalizedTraceGerm, levelSixRegularAnalyticJ_zero, one_pow, mul_one]
  rw [Finset.sum_eq_single P.natDegree]
  · simp [hP.coeff_natDegree]
  · intro i hi hne
    have := Finset.mem_range.mp hi
    rw [zero_pow (by omega : P.natDegree - i ≠ 0), mul_zero]
  · simp
theorem analyticAt_fun_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    AnalyticAt ℂ (fun x ↦ ∑ i ∈ s, f i x) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const (v := (0 : ℂ)) (x := (0 : ℂ)))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).fun_add
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))
theorem analyticAt_normalizedTraceGerm (P : Polynomial ℂ) :
    AnalyticAt ℂ (normalizedTraceGerm P) 0 := by
  unfold normalizedTraceGerm
  apply analyticAt_fun_sum
  intro i hi
  exact (analyticAt_const.fun_mul (analyticAt_levelSixRegularAnalyticJ.fun_pow i)).fun_mul
    (analyticAt_id.fun_pow (P.natDegree - i))
theorem normalizedTraceGerm_qParam (P : Polynomial ℂ) (z : ℍ) :
    normalizedTraceGerm P (Periodic.qParam 1 (z : ℂ)) =
      Periodic.qParam 1 (z : ℂ) ^ P.natDegree * levelSixTraceArgument P z := by
  simp only [normalizedTraceGerm, levelSixRegularAnalyticJ_qParam,
    levelSixTraceArgument, ofComplex_apply]
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have := Finset.mem_range.mp hi
  have hn : i + (P.natDegree - i) = P.natDegree := by omega
  have hq : Periodic.qParam 1 (z : ℂ) ^ P.natDegree =
      Periodic.qParam 1 (z : ℂ) ^ i * Periodic.qParam 1 (z : ℂ) ^ (P.natDegree - i) := by
    rw [← pow_add, hn]
  rw [hq, mul_pow]
  ring
theorem complexTaylor_fun_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    complexTaylor (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, complexTaylor (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using complexTaylor_eval (0 : Polynomial ℂ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ∀ j ∈ s, AnalyticAt ℂ (f j) 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [complexTaylor_add (hf i (Finset.mem_insert_self i s)) (analyticAt_fun_sum s f hs), ih hs]
theorem complexTaylor_const (c : ℂ) :
    complexTaylor (fun _ : ℂ ↦ c) = PowerSeries.C c := by
  simpa using complexTaylor_eval (Polynomial.C c)
theorem complexTaylor_X : complexTaylor (fun q : ℂ ↦ q) = PowerSeries.X := by
  simpa using complexTaylor_eval (Polynomial.X : Polynomial ℂ)
theorem analyticAt_X : AnalyticAt ℂ (fun q : ℂ ↦ q) 0 := analyticAt_id
theorem complexTaylor_normalizedTraceGerm (P : Polynomial ℂ) :
    complexTaylor (normalizedTraceGerm P) = normalizedTraceSeries P := by
  unfold normalizedTraceGerm normalizedTraceSeries
  rw [complexTaylor_fun_sum]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [complexTaylor_mul
      (analyticAt_const.fun_mul (analyticAt_levelSixRegularAnalyticJ.fun_pow i))
      (analyticAt_X.fun_pow (P.natDegree - i)),
      complexTaylor_mul analyticAt_const (analyticAt_levelSixRegularAnalyticJ.fun_pow i),
      complexTaylor_const, complexTaylor_pow analyticAt_levelSixRegularAnalyticJ,
      complexTaylor_levelSixRegularAnalyticJ, complexTaylor_pow analyticAt_X, complexTaylor_X]
  · exact fun i hi ↦ (analyticAt_const.fun_mul
      (analyticAt_levelSixRegularAnalyticJ.fun_pow i)).fun_mul
      (analyticAt_id.fun_pow (P.natDegree - i))
noncomputable def traceLogGerm (P : Polynomial ℂ) (q : ℂ) : ℂ :=
  (P.natDegree : ℂ) - q * deriv (normalizedTraceGerm P) q * (normalizedTraceGerm P q)⁻¹
end NewmanParity
end P36

section P37
open Filter Function Function.Periodic PowerSeries UpperHalfPlane
open scoped BigOperators LaurentSeries Topology
namespace NewmanParity
theorem normalizedTraceSeries_levelSixFaber (m : ℕ) :
    ∃ B : PowerSeries ℂ, B.constantCoeff = 0 ∧
      normalizedTraceSeries (levelSixFaber ℂ m) = 1 + X ^ m * B := by
  obtain ⟨B, hB, hpol⟩ := eval₂_levelSixFaber_polar ℂ m
  have hdeg : (levelSixFaber ℂ m).natDegree = m :=
    (faberPolynomial_monic_natDegree (levelSixRegular ℂ) (constantCoeff_levelSixRegular ℂ) m).2
  refine ⟨B, hB, HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ) ?_⟩
  rw [coe_normalizedTraceSeries_eq, hdeg, hpol]
  simp only [mul_add, map_add, map_mul, map_pow, map_one]
  congr 1
  rw [HahnSeries.ofPowerSeries_X, ← mul_pow, HahnSeries.single_mul_single]
  simp [HahnSeries.single_zero_one]
theorem exists_levelSixAnalyticFaber_cuspRemainder (m : ℕ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧
      ∀ᶠ z : ℍ in atImInfty,
        (levelSixFaber ℂ m).eval (levelSixAnalyticJ z) - (qParam 1 (z : ℂ))⁻¹ ^ m =
          qParam 1 (z : ℂ) * H (qParam 1 (z : ℂ)) := by
  let P := levelSixFaber ℂ m
  let f (q : ℂ) := normalizedTraceGerm P q - 1
  have hd : P.natDegree = m :=
    (faberPolynomial_monic_natDegree (levelSixRegular ℂ) (constantCoeff_levelSixRegular ℂ) m).2
  have hf : AnalyticAt ℂ f 0 := (analyticAt_normalizedTraceGerm P).fun_sub analyticAt_const
  obtain ⟨B, hB, hnorm⟩ := normalizedTraceSeries_levelSixFaber m
  have hTaylor : complexTaylor f = X ^ m * B := by
    have h := complexTaylor_add (analyticAt_normalizedTraceGerm P)
      (analyticAt_const (v := (-1 : ℂ)) (x := (0 : ℂ)))
    change complexTaylor f = _ at h
    rw [complexTaylor_normalizedTraceGerm, hnorm] at h
    have h₁ : complexTaylor (fun _ : ℂ ↦ (-1 : ℂ)) = -1 := by
      simpa using complexTaylor_eval (Polynomial.C (-1 : ℂ))
    rw [h₁] at h
    linear_combination h
  have horder : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt f 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mpr
    intro k hk
    have h := congrArg (PowerSeries.coeff k) hTaylor
    rw [coeff_complexTaylor, PowerSeries.coeff_X_pow_mul'] at h
    by_cases hk' : m ≤ k
    · have he : k = m := by omega
      subst k
      simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hB] at h
      exact (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast Nat.factorial_ne_zero m)
    · rw [if_neg hk'] at h
      exact (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast Nat.factorial_ne_zero k)
  obtain ⟨H, hH, hloc⟩ := (natCast_le_analyticOrderAt hf).mp horder
  refine ⟨H, hH, ?_⟩
  have hq : Tendsto (fun z : ℍ ↦ qParam 1 (z : ℂ)) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  filter_upwards [hq.eventually hloc] with z hz
  let q := qParam 1 (z : ℂ)
  have hq₀ : q ≠ 0 := qParam_ne_zero _
  change normalizedTraceGerm P (qParam 1 (z : ℂ)) - 1 = (q - 0) ^ (m + 1) • H q at hz
  rw [normalizedTraceGerm_qParam, hd] at hz
  simp only [levelSixTraceArgument, ofComplex_apply, sub_zero, smul_eq_mul] at hz
  change P.eval (levelSixAnalyticJ z) - q⁻¹ ^ m = q * H q
  apply mul_left_cancel₀ (pow_ne_zero m hq₀)
  rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hq₀, one_pow, ← mul_assoc, ← pow_succ]
  exact hz
theorem tendsto_levelSixAnalyticFaber_sub_pole (m : ℕ) :
    Tendsto (fun z : ℍ ↦ (levelSixFaber ℂ m).eval (levelSixAnalyticJ z) -
      (qParam 1 (z : ℂ))⁻¹ ^ m) atImInfty (𝓝 0) := by
  obtain ⟨H, hH, hloc⟩ := exists_levelSixAnalyticFaber_cuspRemainder m
  have hq : Tendsto (fun z : ℍ ↦ qParam 1 (z : ℂ)) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty one_pos
  have ht := hq.mul (hH.continuousAt.tendsto.comp hq)
  rw [zero_mul] at ht
  exact ht.congr' (hloc.mono fun _ h ↦ h.symm)
end NewmanParity
end P37

section P38
open Complex Filter UpperHalfPlane Set Topology
open scoped Manifold
namespace NewmanParity
theorem openQuotientMap_levelSixAnalyticJ : IsOpenQuotientMap levelSixAnalyticJ where
  surjective c := by
    obtain ⟨x, hx⟩ := surjective_levelSixAnalyticOrbitJ c
    obtain ⟨z, rfl⟩ := isOpenQuotientMap_levelSixAnalyticOrbitMk.surjective x
    exact ⟨z, hx⟩
  continuous := mdifferentiable_levelSixAnalyticJ.continuous
  isOpenMap := isOpenMap_levelSixAnalyticJ
theorem exists_entire_levelSixAnalyticJ {F : ℍ → ℂ}
    (hF : ∀ z : ℍ, AnalyticAt ℂ (F ∘ ofComplex) (z : ℂ))
    (hInv : ∀ (g : levelSixProjectiveGroup) (z : ℍ), F (g.val z) = F z) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z : ℍ, f (levelSixAnalyticJ z) = F z := by
  let s : ℂ → ℍ := fun c ↦ (openQuotientMap_levelSixAnalyticJ.surjective c).choose
  have hs (c : ℂ) : levelSixAnalyticJ (s c) = c :=
    (openQuotientMap_levelSixAnalyticJ.surjective c).choose_spec
  let f : ℂ → ℂ := F ∘ s
  have hf (z : ℍ) : f (levelSixAnalyticJ z) = F z := by
    obtain ⟨g, hg⟩ := (levelSixAnalyticJ_eq_iff_projective z (s (levelSixAnalyticJ z))).mp
      (hs (levelSixAnalyticJ z)).symm
    change F (s (levelSixAnalyticJ z)) = F z
    rw [← hg, hInv]
  have hcont : Continuous f := by
    apply openQuotientMap_levelSixAnalyticJ.isQuotientMap.continuous_iff.mpr
    convert (show Continuous F from ?_) using 1
    · exact funext hf
    · have hdiff : DifferentiableOn ℂ (F ∘ ofComplex) upperHalfPlaneSet := fun w hw ↦ by
        simpa only [ofComplex_apply_of_im_pos hw] using
          (hF (ofComplex w)).differentiableAt.differentiableWithinAt
      exact (UpperHalfPlane.mdifferentiable_iff.mpr hdiff).continuous
  have hreg (c : ℂ) (hc : c ∉ levelSixCriticalValues) : DifferentiableAt ℂ f c := by
    let z := s c
    let J := levelSixAnalyticJ ∘ ofComplex
    have hJz : J (z : ℂ) = c := by simpa only [J, Function.comp_apply, ofComplex_apply] using hs c
    have hd : deriv J (z : ℂ) ≠ 0 := fun h ↦ hc ⟨z, h, hs c⟩
    have hi := (analyticOnNhd_levelSixAnalyticJ (z : ℂ) z.coe_im_pos).hasStrictDerivAt
      |>.hasStrictFDerivAt_equiv hd
    let G := hi.localInverse J _ (z : ℂ)
    have hG : DifferentiableAt ℂ G c := hJz ▸ hi.to_localInverse.differentiableAt
    have hGz : G c = (z : ℂ) := hJz ▸ hi.localInverse_apply_image
    have hcomp : DifferentiableAt ℂ ((F ∘ ofComplex) ∘ G) c := by
      exact (hGz.symm ▸ (hF z).differentiableAt).comp c hG
    have hright : ∀ᶠ y in 𝓝 c, J (G y) = y := by
      rw [← hJz]
      exact hi.eventually_right_inverse
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [hright] with y hy
    change f y = F (ofComplex (G y))
    rw [← hf, show levelSixAnalyticJ (ofComplex (G y)) = y from hy]
  refine ⟨f, fun c ↦ ?_, hf⟩
  have hpow := Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (R := 1) (c := c) countable_levelSixCriticalValues hcont.continuousOn
    (fun w hw ↦ hreg w hw.2) (by norm_num)
  exact hpow.analyticAt.differentiableAt
theorem exists_polynomial_levelSixAnalyticJ {F : ℍ → ℂ} {C R : ℝ}
    (hF : ∀ z : ℍ, AnalyticAt ℂ (F ∘ ofComplex) (z : ℂ))
    (hInv : ∀ (g : levelSixProjectiveGroup) (z : ℍ), F (g.val z) = F z)
    (hb : ∀ z : ℍ, R ≤ ‖levelSixAnalyticJ z‖ → ‖F z‖ ≤ C * ‖levelSixAnalyticJ z‖ ^ 0) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ 0 ∧ ∀ z : ℍ, P.eval (levelSixAnalyticJ z) = F z := by
  obtain ⟨f, hd, hf⟩ := exists_entire_levelSixAnalyticJ hF hInv
  have ho : Asymptotics.IsBigO (Bornology.cobounded ℂ) f (fun w : ℂ ↦ w ^ 0) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    have hlarge : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, R ≤ ‖w‖ :=
      tendsto_norm_cobounded_atTop.eventually_ge_atTop R
    filter_upwards [hlarge] with w hw
    obtain ⟨z, hz⟩ := openQuotientMap_levelSixAnalyticJ.surjective w
    have hfw : f w = F z := hz ▸ hf z
    simpa only [norm_pow, hfw, hz] using hb z (hz.symm ▸ hw)
  have hx : Bornology.IsBounded (Set.range f) := by
    apply hd.continuous.isBounded_range_iff_isBigO.mpr
    rw [← Metric.cobounded_eq_cocompact]
    refine ho.trans (Asymptotics.isBigO_of_le _ fun _ ↦ ?_)
    simp
  obtain ⟨c, he⟩ := hd.exists_eq_const_of_bounded hx
  refine ⟨Polynomial.C c, by simp, fun z ↦ ?_⟩
  simpa only [he, Function.const_apply, Polynomial.eval_C] using hf z
end NewmanParity
end P38

section P39
open Complex Filter Function Function.Periodic UpperHalfPlane
open scoped BigOperators Topology
namespace NewmanParity
theorem tendsto_affine_atImInfty (a b d : ℝ) (ha : 0 < a) (hd : 0 < d) :
    Tendsto (fun z : ℍ ↦ ofComplex (((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ)))
      atImInfty atImInfty := by
  have him (z : ℍ) : im (((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ)) = (a / d) * z.im := by
    simp only [div_ofReal_im, add_im, ofReal_im, add_zero, mul_im, zero_mul, ofReal_re]
    change a * z.im * d⁻¹ = _
    ring
  rw [atImInfty, tendsto_comap_iff]
  have hpt (z : ℍ) : (ofComplex (((a : ℂ) * (z : ℂ) + (b : ℂ)) / (d : ℂ))).im =
      (a / d) * z.im := by
    rw [ofComplex_apply_of_im_pos (him z ▸ mul_pos (div_pos ha hd) z.im_pos)]
    exact him z
  simpa only [Function.comp_def, hpt] using
    (tendsto_comap.const_mul_atTop (div_pos ha hd) :
      Tendsto (fun z : ℍ ↦ (a / d) * z.im) (comap UpperHalfPlane.im atTop) atTop)
theorem qParam_primeUp {p : ℕ} (hp : 0 < p) (z : ℍ) :
    qParam 1 ((ofComplex ((p : ℂ) * (z : ℂ)) : ℍ) : ℂ) = qParam 1 (z : ℂ) ^ p := by
  have him : 0 < im ((p : ℂ) * (z : ℂ)) := by
    simpa only [← ofReal_natCast, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      UpperHalfPlane.coe_im] using
      mul_pos (show (0 : ℝ) < p by exact_mod_cast hp) z.im_pos
  rw [ofComplex_apply_of_im_pos him, qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  ring
noncomputable def primePhase (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
theorem qParam_primeDown {p : ℕ} (hp : 0 < p) (j : ℕ) (z : ℍ) :
    qParam 1 ((ofComplex (((z : ℂ) + (j : ℂ)) / (p : ℂ)) : ℍ) : ℂ) =
      primePhase p ^ j * qParam (p : ℝ) (z : ℂ) := by
  have him : 0 < im (((z : ℂ) + (j : ℂ)) / (p : ℂ)) := by
    simpa only [← ofReal_natCast, div_ofReal_im, add_im, ofReal_im, add_zero,
      UpperHalfPlane.coe_im] using
      div_pos z.im_pos (show (0 : ℝ) < p by exact_mod_cast hp)
  rw [ofComplex_apply_of_im_pos him, primePhase, qParam, qParam, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  simp only [ofReal_one, div_one, ofReal_natCast]
  congr 1
  ring
theorem qParam_width_pow (p : ℕ) (hp : 0 < p) (z : ℍ) :
    qParam (p : ℝ) (z : ℂ) ^ p = qParam 1 (z : ℂ) := by
  rw [qParam, qParam, ← Complex.exp_nat_mul, ofReal_natCast, ofReal_one, div_one]
  congr 1
  field_simp [show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne']
theorem sum_primePhase_inv_pow {p : ℕ} (hp : 0 < p) [NeZero p] (m : ℕ) :
    ∑ j : ZMod p, ((primePhase p ^ j.val)⁻¹) ^ m = if p ∣ m then (p : ℂ) else 0 := by
  let e := (ZMod.finEquiv p).toEquiv
  have he (j : Fin p) : (e j).val = j.val := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rfl
  rw [← Fintype.sum_equiv e (fun j : Fin p ↦ ((primePhase p ^ j.val)⁻¹) ^ m)
    (fun j : ZMod p ↦ ((primePhase p ^ j.val)⁻¹) ^ m) (fun j ↦ by rw [he])]
  simp_rw [← inv_pow, ← pow_mul, Nat.mul_comm _ m, pow_mul]
  rw [Fin.sum_univ_eq_sum_range]
  have hr : IsPrimitiveRoot (primePhase p) p := Complex.isPrimitiveRoot_exp p hp.ne'
  have heq : ((primePhase p)⁻¹) ^ m = 1 ↔ p ∣ m := by
    rw [inv_pow, inv_eq_one, hr.pow_eq_one_iff_dvd]
  by_cases hm : p ∣ m
  · simp only [if_pos hm, heq.mpr hm, one_pow, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  · have he' : ((primePhase p)⁻¹ ^ m) ^ p = 1 := by
      rw [← pow_mul, inv_pow, Nat.mul_comm m p, pow_mul, hr.pow_eq_one, one_pow, inv_one]
    rw [if_neg hm, geom_sum_eq (mt heq.mp hm), he', sub_self, zero_div]
theorem sum_primeDown_poles {p : ℕ} (hp : 0 < p) [NeZero p] (m : ℕ) (z : ℍ) :
    ∑ j : ZMod p, (qParam 1 ((ofComplex (((z : ℂ) + (j.val : ℂ)) / (p : ℂ)) : ℍ) : ℂ))⁻¹ ^ m =
      if p ∣ m then (p : ℂ) * (qParam 1 (z : ℂ))⁻¹ ^ (m / p) else 0 := by
  simp only [qParam_primeDown hp, mul_inv_rev, mul_pow, ← Finset.mul_sum, sum_primePhase_inv_pow hp]
  by_cases hm : p ∣ m
  · have hqp : ((qParam (p : ℝ) (z : ℂ))⁻¹) ^ m = (qParam 1 (z : ℂ))⁻¹ ^ (m / p) := by
      calc
        _ = (((qParam (p : ℝ) (z : ℂ))⁻¹) ^ p) ^ (m / p) := by
          rw [← pow_mul, Nat.mul_comm p, Nat.div_mul_cancel hm]
        _ = _ := by rw [inv_pow, qParam_width_pow p hp]
    simp only [if_pos hm, hqp, mul_comm]
  · simp only [if_neg hm, mul_zero]
theorem eq_zero_of_invariant_tendsto_cusp {F : ℍ → ℂ}
    (ha : ∀ z : ℍ, AnalyticAt ℂ (F ∘ ofComplex) (z : ℂ))
    (hi : ∀ (g : levelSixProjectiveGroup) (z : ℍ), F (g.val z) = F z)
    (ht : Tendsto F atImInfty (𝓝 0)) (z : ℍ) : F z = 0 := by
  have hb : ∀ᶠ u : ℍ in atImInfty, ‖F u‖ ≤ 1 := by
    have h := ht.norm
    rw [norm_zero] at h
    exact (h.eventually_lt_const (by norm_num)).mono fun _ hu ↦ hu.le
  rw [atImInfty, eventually_comap, eventually_atTop] at hb
  obtain ⟨Y, hY⟩ := hb
  obtain ⟨R, hR⟩ := exists_levelSix_representative_high_of_norm_gt Y
  obtain ⟨P, hP, he⟩ := exists_polynomial_levelSixAnalyticJ (C := 1) (R := R + 1)
    ha hi (by
      intro u hu
      obtain ⟨g, hg⟩ := hR u (by linarith)
      rw [pow_zero, mul_one, ← hi g u]
      exact hY (g.val u).im hg.le (g.val u) rfl)
  have hk (u : ℍ) : F u = P.coeff 0 := by
    calc
      F u = P.eval (levelSixAnalyticJ u) := (he u).symm
      _ = P.coeff 0 := by nth_rw 1 [Polynomial.eq_C_of_natDegree_le_zero hP]; simp
  have hz : P.coeff 0 = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x := P.coeff 0)) ht
    exact Filter.Eventually.of_forall (fun u ↦ (hk u).symm)
  exact (hk z).trans hz
theorem tendsto_levelSixFaberHecke_sub_poles {p m : ℕ} (hp : p.Prime)
    (hc : p.Coprime 6) :
    Tendsto (fun z : ℍ ↦ levelSixDeterminantHecke hp.pos (levelSixFaber ℂ m).eval z -
      ((qParam 1 (z : ℂ))⁻¹ ^ (m * p) +
        if p ∣ m then (p : ℂ) * (qParam 1 (z : ℂ))⁻¹ ^ (m / p) else 0)) atImInfty (𝓝 0) := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let r (z : ℍ) := (levelSixFaber ℂ m).eval (levelSixAnalyticJ z) - (qParam 1 (z : ℂ))⁻¹ ^ m
  let U (z : ℍ) := ofComplex ((p : ℂ) * (z : ℂ))
  let V (b : ZMod p) (z : ℍ) := ofComplex (((z : ℂ) + (b.val : ℂ)) / (p : ℂ))
  have hpℝ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hu : Tendsto U atImInfty atImInfty := by
    simpa only [U, ofReal_natCast, ofReal_zero, add_zero, ofReal_one, div_one] using
      tendsto_affine_atImInfty p 0 1 hpℝ one_pos
  have hv (b : ZMod p) : Tendsto (V b) atImInfty atImInfty := by
    simpa only [V, ofReal_one, one_mul, ofReal_natCast] using
      tendsto_affine_atImInfty 1 b.val p one_pos hpℝ
  have hr : Tendsto r atImInfty (𝓝 0) := tendsto_levelSixAnalyticFaber_sub_pole m
  have hs : Tendsto (fun z : ℍ ↦ ∑ b : ZMod p, r (V b z)) atImInfty (𝓝 0) := by
    simpa only [Finset.sum_const_zero, Function.comp_apply] using
      tendsto_finsetSum (Finset.univ : Finset (ZMod p)) (fun b _ ↦ hr.comp (hv b))
  have h := (hr.comp hu).add hs
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with z
  change r (U z) + (∑ b : ZMod p, r (V b z)) = _
  rw [levelSixDeterminantHecke_prime hp hc]
  have hU : (qParam 1 (U z : ℂ))⁻¹ ^ m = (qParam 1 (z : ℂ))⁻¹ ^ (m * p) := by
    dsimp only [U]
    rw [qParam_primeUp hp.pos, ← inv_pow, ← pow_mul, Nat.mul_comm p m]
  simp only [r, Finset.sum_sub_distrib, hU, V, sum_primeDown_poles hp.pos, U]
  ring
theorem levelSixDeterminantHecke_levelSixFaber {p m : ℕ} (hp : p.Prime)
    (hc : p.Coprime 6) (z : ℍ) :
    levelSixDeterminantHecke hp.pos (levelSixFaber ℂ m).eval z =
      (levelSixFaber ℂ (m * p)).eval (levelSixAnalyticJ z) +
        if p ∣ m then (p : ℂ) * (levelSixFaber ℂ (m / p)).eval (levelSixAnalyticJ z) else 0 := by
  let T (w : ℍ) := levelSixDeterminantHecke hp.pos (levelSixFaber ℂ m).eval w
  let S (w : ℍ) := (levelSixFaber ℂ (m * p)).eval (levelSixAnalyticJ w) +
    if p ∣ m then (p : ℂ) * (levelSixFaber ℂ (m / p)).eval (levelSixAnalyticJ w) else 0
  apply sub_eq_zero.mp
  change (fun w : ℍ ↦ T w - S w) z = 0
  refine eq_zero_of_invariant_tendsto_cusp (F := fun w : ℍ ↦ T w - S w) ?_ ?_ ?_ z
  · intro w
    have hT := analyticAt_levelSixDeterminantHecke hp.pos (levelSixFaber ℂ m).eval
      (fun x ↦ AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (levelSixFaber ℂ m) x trivial) w
    have hF (k : ℕ) : AnalyticAt ℂ (fun u : ℂ ↦
        (levelSixFaber ℂ k).eval (levelSixAnalyticJ (ofComplex u))) (w : ℂ) :=
      analyticOnNhd_levelSixTraceArgument (levelSixFaber ℂ k) (w : ℂ) w.coe_im_pos
    change AnalyticAt ℂ (fun v : ℂ ↦ T (ofComplex v) - S (ofComplex v)) (w : ℂ)
    unfold S
    split_ifs with h
    · exact hT.fun_sub ((hF _).fun_add (analyticAt_const.fun_mul (hF _)))
    · exact hT.fun_sub ((hF _).fun_add analyticAt_const)
  · intro g w
    simp only [T, S, levelSixDeterminantHecke_invariant hp.pos _ g w,
      levelSixAnalyticJ_invariant g.property]
  · let P (w : ℍ) := (qParam 1 (w : ℂ))⁻¹ ^ (m * p) +
      if p ∣ m then (p : ℂ) * (qParam 1 (w : ℂ))⁻¹ ^ (m / p) else 0
    have hT : Tendsto (fun w : ℍ ↦ T w - P w) atImInfty (𝓝 0) :=
      tendsto_levelSixFaberHecke_sub_poles hp hc
    have hS : Tendsto (fun w : ℍ ↦ S w - P w) atImInfty (𝓝 0) := by
      have h₁ := tendsto_levelSixAnalyticFaber_sub_pole (m * p)
      by_cases hm : p ∣ m
      · have h₂ := (tendsto_levelSixAnalyticFaber_sub_pole (m / p)).const_mul (p : ℂ)
        rw [mul_zero] at h₂
        have h := h₁.add h₂
        rw [add_zero] at h
        apply h.congr'
        filter_upwards with w
        simp only [S, P, if_pos hm]
        ring
      · simpa only [S, P, if_neg hm, add_zero] using h₁
    have h := hT.sub hS
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards with w
    change (T w - P w) - (S w - P w) = T w - S w
    ring
end NewmanParity
end P39

section P40
open Matrix
namespace NewmanParity
namespace CMFormCoefficients
def HasContent (Q : CMFormCoefficients ℤ) (s : ℤ) : Prop :=
  s ∣ Q.a ∧ s ∣ Q.b ∧ s ∣ Q.c
instance (Q : CMFormCoefficients ℤ) (s : ℤ) : Decidable (Q.HasContent s) := by
  unfold HasContent
  infer_instance
def primeReverseAdmissible {p : ℕ} (Q : CMFormCoefficients ℤ)
    (t : Option (ZMod p)) : Prop :=
  (Q.substitute (levelSixHeckePrimeRepresentative p t).matrix.adjugate).HasContent ((p : ℤ) ^ 2)
def onAffineLine {R : Type*} [CommRing R] (Q : CMFormCoefficients R) (t : R) : R :=
  Q.a * t ^ 2 - Q.b * t + Q.c
theorem prime_dvd_sq_dvd_iff {p : ℕ} (hp : p.Prime) (z : ℤ) :
    (p : ℤ) ^ 2 ∣ (p : ℤ) * z ↔ (p : ℤ) ∣ z := by
  rw [pow_two, mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)]
@[simp] theorem primeReverseAdmissible_none {p : ℕ} (hp : p.Prime) (Q : CMFormCoefficients ℤ) :
    Q.primeReverseAdmissible (none : Option (ZMod p)) ↔
      (p : ℤ) ^ 2 ∣ Q.a ∧ (p : ℤ) ∣ Q.b := by
  unfold primeReverseAdmissible HasContent levelSixHeckePrimeRepresentative
  rw [Matrix.adjugate_fin_two_of]
  simp only [substitute, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', neg_zero, one_pow, zero_pow two_ne_zero, mul_one, mul_zero, zero_mul,
    add_zero, zero_add]
  simp only [one_mul, dvd_mul_left, and_true]
  rw [mul_comm Q.b, prime_dvd_sq_dvd_iff hp]
@[simp] theorem primeReverseAdmissible_some {p : ℕ} (hp : p.Prime) (Q : CMFormCoefficients ℤ)
    (t : ZMod p) : Q.primeReverseAdmissible (some t) ↔
      (p : ℤ) ∣ Q.b - 2 * Q.a * (t.val : ℤ) ∧
        (p : ℤ) ^ 2 ∣ Q.onAffineLine (t.val : ℤ) := by
  unfold primeReverseAdmissible HasContent levelSixHeckePrimeRepresentative
  rw [Matrix.adjugate_fin_two_of, neg_zero]
  have hB : (Q.substitute (!![(p : ℤ), -(t.val : ℤ); 0, 1])).b =
      (p : ℤ) * (Q.b - 2 * Q.a * (t.val : ℤ)) := by simp [substitute]; ring
  have hC : (Q.substitute (!![(p : ℤ), -(t.val : ℤ); 0, 1])).c =
      Q.onAffineLine (t.val : ℤ) := by
    simp [substitute, onAffineLine, sub_eq_add_neg]
  rw [hB, prime_dvd_sq_dvd_iff hp, hC]
  exact and_iff_right (by simp [substitute])
theorem card_of_unique_predicate {α : Type*} {P : α → Prop} (x : α)
    (hx : ∀ y, P y ↔ y = x) : Nat.card {y // P y} = 1 := by
  let : Subsingleton {y // P y} := ⟨fun a b ↦
    Subtype.ext (((hx a.val).mp a.property).trans ((hx b.val).mp b.property).symm)⟩
  exact Nat.card_of_subsingleton ⟨x, (hx x).mpr rfl⟩
theorem intCast_four_ne_zero {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2) :
    (4 : ZMod p) ≠ 0 := by
  have h₂ : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hp₂
      ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left (Fact.out : p.Prime).ne_one)
  simpa only [show (4 : ZMod p) = 2 * 2 by norm_num] using mul_ne_zero h₂ h₂
theorem card_primeReverseAdmissible_primitive {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    (Q : CMFormCoefficients ℤ) (hdisc : (p : ℤ) ^ 2 ∣ Q.discriminant)
    (hprim : ¬ Q.HasContent p) :
    Nat.card {t : Option (ZMod p) // Q.primeReverseAdmissible t} = 1 := by
  have hp : p.Prime := Fact.out
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let a : ZMod p := Q.a
  let b : ZMod p := Q.b
  let c : ZMod p := Q.c
  have hred : b ^ 2 - 4 * a * c = 0 := by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      ((dvd_pow_self _ two_ne_zero).trans hdisc)
    simpa [discriminant, a, b, c] using hh
  have hfour : (4 : ZMod p) ≠ 0 := intCast_four_ne_zero hp₂
  by_cases ha : a = 0
  · have hb : b = 0 := by simpa [ha, sq_eq_zero_iff] using hred
    have hc : c ≠ 0 := fun hc ↦ hprim
      ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb,
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc⟩
    have hB : (p : ℤ) ∣ Q.b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
    have hA : (p : ℤ) ^ 2 ∣ Q.a := by
      have hn : ¬ (p : ℤ) ∣ 4 * Q.c := fun h ↦
        (mul_ne_zero hfour hc) (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
      apply hpi.pow_dvd_of_dvd_mul_right 2 hn
      have H := dvd_sub (pow_dvd_pow_of_dvd hB 2) hdisc
      rwa [discriminant, sub_sub_cancel, mul_comm 4 Q.a, mul_assoc] at H
    apply card_of_unique_predicate none
    intro t
    cases t with
    | none => simp [hp, hA, hB]
    | some t =>
      simp only [primeReverseAdmissible_some hp, reduceCtorEq, iff_false]
      intro h
      have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        ((dvd_pow_self _ two_ne_zero).trans h.2)
      have ht' : a * t ^ 2 - b * t + c = 0 := by
        simpa [onAffineLine, a, b, c, ZMod.natCast_val] using ht
      exact hc (by simpa [ha, hb] using ht')
  · have htwo : (2 : ZMod p) ≠ 0 := fun h ↦ hfour (by
      rw [show (4 : ZMod p) = 2 * 2 by norm_num, h, zero_mul])
    have hden : 2 * a ≠ 0 := mul_ne_zero htwo ha
    apply card_of_unique_predicate (some (b / (2 * a)))
    intro t
    cases t with
    | none =>
      simp only [primeReverseAdmissible_none hp, reduceCtorEq, iff_false]
      exact fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        ((dvd_pow_self _ two_ne_zero).trans h.1))
    | some t =>
      have hd' : (p : ℤ) ∣ Q.b - 2 * Q.a * (t.val : ℤ) ↔ t = b / (2 * a) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_val, ZMod.cast_id]
        change b - 2 * a * t = 0 ↔ _
        rw [sub_eq_zero, eq_div_iff hden, mul_comm t, eq_comm]
      simp only [primeReverseAdmissible_some hp, Option.some.injEq, ← hd']
      refine and_iff_left_of_imp fun h ↦ ?_
      have hn : ¬ (p : ℤ) ∣ 4 * Q.a := fun h ↦
        (mul_ne_zero hfour ha) (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
      apply hpi.pow_dvd_of_dvd_mul_left 2 hn
      have H := dvd_sub (pow_dvd_pow_of_dvd h 2) hdisc
      convert H using 1
      simp only [discriminant, onAffineLine]
      ring
def primeIsotropic {p : ℕ} (Q : CMFormCoefficients ℤ) : Option (ZMod p) → Prop
  | none => (Q.a : ZMod p) = 0
  | some t => (Q.a : ZMod p) * t ^ 2 - (Q.b : ZMod p) * t + (Q.c : ZMod p) = 0
theorem primeReverseAdmissible_scale_iff {p : ℕ} [Fact p.Prime] (Q : CMFormCoefficients ℤ)
    (t : Option (ZMod p)) :
    (Q.scale (p : ℤ)).primeReverseAdmissible t ↔ Q.primeIsotropic t := by
  have hp : p.Prime := Fact.out
  cases t with
  | none =>
    simp [primeReverseAdmissible_none hp, scale, primeIsotropic, prime_dvd_sq_dvd_iff hp,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
  | some t =>
    rw [primeReverseAdmissible_some hp]
    have hb : (Q.scale (p : ℤ)).b - 2 * (Q.scale (p : ℤ)).a * (t.val : ℤ) =
        (p : ℤ) * (Q.b - 2 * Q.a * (t.val : ℤ)) := by simp only [scale]; ring
    have hc : (Q.scale (p : ℤ)).onAffineLine (t.val : ℤ) =
        (p : ℤ) * Q.onAffineLine (t.val : ℤ) := by simp only [scale, onAffineLine]; ring
    rw [hb, hc, prime_dvd_sq_dvd_iff hp, and_iff_right (dvd_mul_right _ _)]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [primeIsotropic, onAffineLine, ZMod.natCast_val, ZMod.cast_id]
theorem discriminant_cast {p : ℕ} (Q : CMFormCoefficients ℤ) :
    (Q.discriminant : ZMod p) = (Q.b : ZMod p) ^ 2 - 4 * (Q.a : ZMod p) * (Q.c : ZMod p) := by
  unfold discriminant
  push_cast
  rfl
theorem card_isotropic_quad {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    (Q : CMFormCoefficients ℤ) (ha : (Q.a : ZMod p) ≠ 0) :
    (Nat.card {t : Option (ZMod p) // Q.primeIsotropic t} : ℤ) =
      1 + legendreSym p Q.discriminant := by
  let a : ZMod p := Q.a
  let b : ZMod p := Q.b
  let c : ZMod p := Q.c
  have htwo : (2 : ZMod p) ≠ 0 := fun h ↦ intCast_four_ne_zero hp₂ (by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num, h, zero_mul])
  have hden : 2 * a ≠ 0 := mul_ne_zero htwo ha
  have heq (x : ZMod p) : Q.primeIsotropic (some x) ↔ (2 * a * x - b) ^ 2 = Q.discriminant := by
    change a * x ^ 2 - b * x + c = 0 ↔ _
    rw [discriminant_cast]
    change _ ↔ (2 * a * x - b) ^ 2 = b ^ 2 - 4 * a * c
    have hmul : 4 * a ≠ 0 := mul_ne_zero (intCast_four_ne_zero hp₂) ha
    constructor
    · intro h
      linear_combination 4 * a * h
    · intro h
      apply mul_left_cancel₀ hmul
      linear_combination h
  let e₁ : {t : Option (ZMod p) // Q.primeIsotropic t} ≃
      {x : ZMod p // Q.primeIsotropic (some x)} :=
    { toFun := fun ⟨t, h⟩ ↦ match t with
        | none => (ha h).elim
        | some x => ⟨x, h⟩
      invFun := fun ⟨x, h⟩ ↦ ⟨some x, h⟩
      left_inv := by
        rintro ⟨t, h⟩
        cases t with
        | none => exact (ha h).elim
        | some x => rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : {x : ZMod p // Q.primeIsotropic (some x)} ≃
      {y : ZMod p // y ^ 2 = (Q.discriminant : ZMod p)} :=
    { toFun := fun ⟨x, h⟩ ↦ ⟨2 * a * x - b, (heq x).mp h⟩
      invFun := fun ⟨y, h⟩ ↦ ⟨(y + b) / (2 * a), (heq _).mpr (by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hden, add_sub_cancel_right]; exact h)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        dsimp only
        rw [sub_add_cancel, mul_div_cancel_left₀ _ hden]
      right_inv := by
        intro y
        apply Subtype.ext
        dsimp only
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hden, add_sub_cancel_right] }
  rw [Nat.card_congr (e₁.trans e₂)]
  rw [Nat.card_eq_fintype_card]
  change (Fintype.card ({y : ZMod p | y ^ 2 = (Q.discriminant : ZMod p)} : Set (ZMod p)) : ℤ) = _
  rw [← Set.toFinset_card, add_comm]
  exact legendreSym.card_sqrts p hp₂ Q.discriminant
theorem card_eq_two_of_iff {α : Type*} {P : α → Prop} (x y : α) (hne : x ≠ y)
    (hxy : ∀ z, P z ↔ z = x ∨ z = y) : Nat.card {z // P z} = 2 := by
  let f : Bool → {z // P z} := fun b ↦ if b then ⟨y, (hxy _).mpr (Or.inr rfl)⟩
    else ⟨x, (hxy _).mpr (Or.inl rfl)⟩
  let e := Equiv.ofBijective f ⟨by
    intro a b h
    cases a <;> cases b <;> simp [f, hne, Ne.symm hne] at h ⊢, by
    rintro ⟨z, hz⟩
    rcases (hxy z).mp hz with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
theorem card_primeIsotropic {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    (Q : CMFormCoefficients ℤ) :
    (Nat.card {t : Option (ZMod p) // Q.primeIsotropic t} : ℤ) =
      1 + legendreSym p Q.discriminant + (if Q.HasContent p then (p : ℤ) else 0) := by
  let a : ZMod p := Q.a
  let b : ZMod p := Q.b
  let c : ZMod p := Q.c
  have hcontent : Q.HasContent p ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
    simp only [HasContent, ← ZMod.intCast_zmod_eq_zero_iff_dvd, a, b, c]
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hl : legendreSym p Q.discriminant = 0 := by
        apply (legendreSym.eq_zero_iff p _).mpr
        rw [discriminant_cast]
        change b ^ 2 - 4 * a * c = 0
        simp [ha, hb]
      by_cases hc : c = 0
      · have hAll (t : Option (ZMod p)) : Q.primeIsotropic t := by
          cases t with
          | none => exact ha
          | some t => change a * t ^ 2 - b * t + c = 0; simp [ha, hb, hc]
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv hAll), Nat.card_eq_fintype_card]
        simp [hcontent, ha, hb, hc, hl, ZMod.card, add_comm]
      · have hOne : Nat.card {t : Option (ZMod p) // Q.primeIsotropic t} = 1 := by
          apply card_of_unique_predicate none
          intro t
          cases t with
          | none => exact iff_of_true ha rfl
          | some t =>
            have hNo : ¬ Q.primeIsotropic (some t) := by
              change a * t ^ 2 - b * t + c ≠ 0
              simpa [ha, hb] using hc
            exact iff_of_false hNo (by simp)
        simp [hOne, hcontent, ha, hb, hc, hl]
    · have hl : legendreSym p Q.discriminant = 1 := by
        have hm : (Q.discriminant : ZMod p) = b ^ 2 := by
          rw [discriminant_cast]
          change b ^ 2 - 4 * a * c = b ^ 2
          simp [ha]
        apply (legendreSym.eq_one_iff p (by rw [hm]; exact pow_ne_zero _ hb)).mpr
        exact ⟨b, by simpa only [pow_two] using hm⟩
      have hTwo : Nat.card {t : Option (ZMod p) // Q.primeIsotropic t} = 2 := by
        apply card_eq_two_of_iff none (some (c / b)) (by simp)
        intro t
        cases t with
        | none => exact iff_of_true ha (Or.inl rfl)
        | some t =>
          change a * t ^ 2 - b * t + c = 0 ↔ _
          simp only [ha, zero_mul, zero_sub, reduceCtorEq, Option.some.injEq, false_or]
          rw [neg_add_eq_sub, sub_eq_zero, eq_div_iff hb, mul_comm t, eq_comm]
      simp [hTwo, hcontent, ha, hb, hl]
  · simp [hcontent, ha, card_isotropic_quad hp₂ Q ha]
theorem card_primeReverseAdmissible_scale {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    (Q : CMFormCoefficients ℤ) :
    (Nat.card {t : Option (ZMod p) // (Q.scale (p : ℤ)).primeReverseAdmissible t} : ℤ) =
      1 + legendreSym p Q.discriminant + (if Q.HasContent p then (p : ℤ) else 0) := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (Q.primeReverseAdmissible_scale_iff))]
  exact Q.card_primeIsotropic hp₂
end CMFormCoefficients
end NewmanParity
end P40

section P41
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
namespace CMFormCoefficients
@[simp] theorem scale_discriminant (Q : CMFormCoefficients ℤ) (s : ℤ) :
    (Q.scale s).discriminant = s ^ 2 * Q.discriminant := by
  simp only [scale, discriminant]
  ring
theorem scale_injective {s : ℤ} (hs : s ≠ 0) :
    Function.Injective (fun Q : CMFormCoefficients ℤ ↦ Q.scale s) := by
  intro Q R h
  exact CMFormCoefficients.ext
    (mul_left_cancel₀ hs (congrArg CMFormCoefficients.a h))
    (mul_left_cancel₀ hs (congrArg CMFormCoefficients.b h))
    (mul_left_cancel₀ hs (congrArg CMFormCoefficients.c h))
def divide (Q : CMFormCoefficients ℤ) (s : ℤ) : CMFormCoefficients ℤ :=
  ⟨Q.a / s, Q.b / s, Q.c / s⟩
@[simp] theorem divide_scale {s : ℤ} (hs : s ≠ 0) (Q : CMFormCoefficients ℤ) :
    (Q.scale s).divide s = Q := by
  apply CMFormCoefficients.ext <;> simp [divide, scale, Int.mul_ediv_cancel_left _ hs]
@[simp] theorem divide_scale_eq {Q : CMFormCoefficients ℤ} {s : ℤ} (h : Q.HasContent s) :
    (Q.divide s).scale s = Q := by
  exact CMFormCoefficients.ext (Int.mul_ediv_cancel' h.1)
    (Int.mul_ediv_cancel' h.2.1) (Int.mul_ediv_cancel' h.2.2)
theorem HasContent.substitute {Q : CMFormCoefficients ℤ} {s : ℤ} (h : Q.HasContent s)
    (A : Matrix (Fin 2) (Fin 2) ℤ) : (Q.substitute A).HasContent s := by
  rw [← divide_scale_eq h, substitute_scale]
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
@[simp] theorem hasContent_scale_mul_iff (Q : CMFormCoefficients ℤ) {s : ℤ} (h : s ≠ 0) (r : ℤ) :
    (Q.scale s).HasContent (s * r) ↔ Q.HasContent r := by
  simp only [HasContent, scale, mul_dvd_mul_iff_left h]
end CMFormCoefficients
@[simp] theorem PositiveCMForm.discriminant_coefficients {d : ℕ} (Q : PositiveCMForm d) :
    Q.coefficients.discriminant = -(d : ℤ) := Q.disc
theorem LevelSixCMForm.coefficients_injective {d : ℕ} :
    Function.Injective (fun Q : LevelSixCMForm d ↦ Q.toPositiveCMForm.coefficients) := by
  intro Q R h
  exact LevelSixCMForm.ext (congrArg CMFormCoefficients.a h)
    (congrArg CMFormCoefficients.b h) (congrArg CMFormCoefficients.c h)
def LevelSixCMForm.scaleContent {d s : ℕ} (hs : 0 < s) (Q : LevelSixCMForm d) :
    LevelSixCMForm (d * s ^ 2) := by
  let R := Q.toPositiveCMForm.coefficients.scale (s : ℤ)
  have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
  refine ⟨⟨R.a, R.b, R.c, mul_pos hs' Q.a_pos, ?_⟩, ?_⟩
  · change R.discriminant = _
    rw [CMFormCoefficients.scale_discriminant, PositiveCMForm.discriminant_coefficients]
    push_cast
    ring
  · exact Q.level.mul_left _
@[simp] theorem LevelSixCMForm.coefficients_scaleContent {d s : ℕ} (hs : 0 < s)
    (Q : LevelSixCMForm d) : (Q.scaleContent hs).toPositiveCMForm.coefficients =
      Q.toPositiveCMForm.coefficients.scale (s : ℤ) := rfl
def LevelSixCMForm.factorContent {d s : ℕ} (hs : 0 < s) (hcop : s.Coprime 6)
    (Q : LevelSixCMForm (d * s ^ 2)) (h : Q.toPositiveCMForm.coefficients.HasContent s) :
    LevelSixCMForm d := by
  let R := Q.toPositiveCMForm.coefficients.divide (s : ℤ)
  have hf : R.scale (s : ℤ) = Q.toPositiveCMForm.coefficients :=
    CMFormCoefficients.divide_scale_eq h
  have ha : (s : ℤ) * R.a = Q.a := congrArg CMFormCoefficients.a hf
  have hs' : 0 < (s : ℤ) := by exact_mod_cast hs
  refine ⟨⟨R.a, R.b, R.c, pos_of_mul_pos_right (ha.symm ▸ Q.a_pos) hs'.le, ?_⟩, ?_⟩
  · change R.discriminant = _
    have hh := congrArg CMFormCoefficients.discriminant hf
    rw [CMFormCoefficients.scale_discriminant, PositiveCMForm.discriminant_coefficients] at hh
    apply mul_left_cancel₀ (pow_ne_zero 2 hs'.ne')
    rw [hh]
    push_cast
    ring
  · have hcop' : IsCoprime (6 : ℤ) (s : ℤ) := by
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa using hcop.symm
    exact hcop'.dvd_of_dvd_mul_left (ha.symm ▸ Q.level)
@[simp] theorem LevelSixCMForm.scaleContent_factorContent {d s : ℕ} (hs : 0 < s)
    (hcop : s.Coprime 6) (Q : LevelSixCMForm (d * s ^ 2))
    (h : Q.toPositiveCMForm.coefficients.HasContent s) :
    (Q.factorContent hs hcop h).scaleContent hs = Q := by
  apply LevelSixCMForm.coefficients_injective
  dsimp only
  rw [LevelSixCMForm.coefficients_scaleContent]
  unfold LevelSixCMForm.factorContent
  exact CMFormCoefficients.divide_scale_eq h
@[simp] theorem LevelSixCMForm.scaleContent_hasContent {d s : ℕ} (hs : 0 < s)
    (Q : LevelSixCMForm d) : (Q.scaleContent hs).toPositiveCMForm.coefficients.HasContent s := by
  rw [LevelSixCMForm.coefficients_scaleContent]
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
@[simp] theorem LevelSixCMForm.point_scaleContent {d s : ℕ} (hd : 0 < d) (hs : 0 < s)
    (Q : LevelSixCMForm d) :
    (Q.scaleContent hs).point (Nat.mul_pos hd (pow_pos hs 2)) = Q.point hd := by
  symm
  rw [LevelSixCMForm.point_toPositiveCMForm hd Q] at *
  rw [LevelSixCMForm.point_toPositiveCMForm _ (Q.scaleContent hs)]
  apply (Q.scaleContent hs).toPositiveCMForm.eq_point_of_quadratic
  change ((s : ℤ) * Q.a : ℤ) * ((↑(Q.toPositiveCMForm.point hd)) : ℂ) ^ 2 +
    ((s : ℤ) * Q.b : ℤ) * ((↑(Q.toPositiveCMForm.point hd)) : ℂ) + ((s : ℤ) * Q.c : ℤ) = 0
  push_cast
  linear_combination (s : ℂ) * Q.toPositiveCMForm.point_quadratic hd
@[simp] theorem LevelSixCMForm.orientation_scaleContent {d s : ℕ} (hs : 0 < s)
    (Q : LevelSixCMForm d) : (Q.scaleContent hs).orientation = (s : ZMod 12) * Q.orientation := by
  change (((s : ℤ) * Q.b : ℤ) : ZMod 12) = (s : ZMod 12) * (Q.b : ZMod 12)
  push_cast
  rfl
theorem LevelSixCMForm.coefficients_gammaTransform {d : ℕ} (hd : 0 < d)
    (Q : LevelSixCMForm d) (γ : CongruenceSubgroup.Gamma0 6) :
    (Q.gammaTransform hd γ).toPositiveCMForm.coefficients =
      Q.toPositiveCMForm.coefficients.substitute (γ.val : Matrix (Fin 2) (Fin 2) ℤ).adjugate := by
  apply CMFormCoefficients.ext <;> simp only [LevelSixCMForm.gammaTransform, PositiveCMForm.coefficients,
    PositiveCMForm.slTransform, Matrix.adjugate_fin_two, CMFormCoefficients.substitute,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val'] <;> ring
theorem LevelSixCMForm.hasContent_gammaTransform_iff {d : ℕ} (hd : 0 < d)
    (Q : LevelSixCMForm d) (γ : CongruenceSubgroup.Gamma0 6) (s : ℤ) :
    (Q.gammaTransform hd γ).toPositiveCMForm.coefficients.HasContent s ↔
      Q.toPositiveCMForm.coefficients.HasContent s := by
  constructor
  · intro he
    have hh := he.substitute (γ.val : Matrix (Fin 2) (Fin 2) ℤ)
    rw [Q.coefficients_gammaTransform, CMFormCoefficients.substitute_mul, Matrix.adjugate_mul,
      γ.val.det_coe, CMFormCoefficients.substitute_smul_one, one_pow] at hh
    convert hh using 1
    apply CMFormCoefficients.ext <;> simp [CMFormCoefficients.scale]
  · intro he
    rw [Q.coefficients_gammaTransform]
    exact he.substitute _
end NewmanParity
end P41

section P42
open Matrix UpperHalfPlane
open scoped MatrixGroups
namespace NewmanParity
abbrev Γ := CongruenceSubgroup.Gamma0 6
abbrev gmat (g : Γ) : Matrix (Fin 2) (Fin 2) ℤ := g.val
theorem levelSixOrientedCMOrbit_mk_eq_iff {d : ℕ} (hd : 0 < d) {β : ZMod 12}
    (Q R : LevelSixOrientedCMForm d β) :
    (Quotient.mk _ Q : LevelSixOrientedCMOrbit hd β) = Quotient.mk _ R ↔
      ∃ g : CongruenceSubgroup.Gamma0 6, Q.val = R.val.gammaTransform hd g := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (levelSixOrientedCMOrbitRel_iff hd β Q R).mp (Quotient.exact h)
    obtain ⟨γ, hγ⟩ := (mem_levelSixOrdinaryProjectiveGroup_iff g.val).mp g.property
    refine ⟨γ, LevelSixCMForm.point_injective hd ?_⟩
    rw [LevelSixCMForm.point_gammaTransform, ← levelSixGammaPerm_apply, hγ, hg]
  · rintro ⟨γ, hγ⟩
    apply Quotient.sound
    apply (levelSixOrientedCMOrbitRel_iff hd β Q R).mpr
    refine ⟨⟨levelSixGammaPerm γ, (mem_levelSixOrdinaryProjectiveGroup_iff _).mpr ⟨γ, rfl⟩⟩, ?_⟩
    rw [levelSixGammaPerm_apply, hγ, LevelSixCMForm.point_gammaTransform]
theorem gamma_same_image_matrix {d : ℕ} (hd : 0 < d) (Q : LevelSixCMForm d)
    (g h : Γ) (he : Q.gammaTransform hd g = Q.gammaTransform hd h) :
    gmat g = gmat h ∨ gmat g = -gmat h := by
  let u := h⁻¹ * g
  have hr := congrArg (LevelSixCMForm.point hd) he
  rw [LevelSixCMForm.point_gammaTransform, LevelSixCMForm.point_gammaTransform,
    ← levelSixGammaPerm_apply, ← levelSixGammaPerm_apply] at hr
  have hu : levelSixGammaPerm u (Q.point hd) = Q.point hd := by
    rw [show u = h⁻¹ * g from rfl, map_mul, Equiv.Perm.mul_apply, hr, map_inv]
    exact Equiv.symm_apply_apply _ _
  have hmul : gmat h * gmat u = gmat g := by
    change gmat h * gmat (h⁻¹ * g) = gmat g
    rw [← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul, ← mul_assoc,
      mul_inv_cancel, one_mul]
  rcases levelSixGammaVal_eq_one_or_neg_of_fix u _ hu with hU | hU
  · left
    exact hmul.symm.trans (by rw [show gmat u = (1 : Matrix (Fin 2) (Fin 2) ℤ) from
      congrArg (fun A : SL(2, ℤ) ↦ (A : Matrix (Fin 2) (Fin 2) ℤ)) hU, Matrix.mul_one])
  · right
    exact hmul.symm.trans (by rw [show gmat u = -(1 : Matrix (Fin 2) (Fin 2) ℤ) from
      congrArg (fun A : SL(2, ℤ) ↦ (A : Matrix (Fin 2) (Fin 2) ℤ)) hU, Matrix.mul_neg,
      Matrix.mul_one])
theorem reverse_matrix_identity {p : ℕ} (g k : Γ) (M N : LevelSixDeterminantMatrix p)
    (h : N.matrix = gmat k * (M.matrix.adjugate * gmat g)) :
    M.matrix = gmat g * (N.matrix.adjugate * gmat k) := by
  rw [h, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.adjugate_adjugate']
  simp only [Fintype.card_fin, show (2 : ℕ) - 2 = 0 by decide, pow_zero, one_smul]
  calc
    M.matrix = (gmat g * (gmat g).adjugate) * M.matrix * ((gmat k).adjugate * gmat k) := by
      rw [Matrix.mul_adjugate, Matrix.adjugate_mul, g.val.det_coe, k.val.det_coe]
      simp only [one_smul, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]
theorem levelSixOrientedCMReverseCoeff {d p : ℕ} (hd : 0 < d) (hp : 0 < p)
    (Q : LevelSixCMForm d) (R : LevelSixCMForm (d * p ^ 2)) (M N : LevelSixDeterminantMatrix p)
    (g k : Γ) (hN : N.matrix = gmat k * (M.matrix.adjugate * gmat g))
    (hR : Q.detTransform hd hp M = R.gammaTransform (Nat.mul_pos hd (pow_pos hp 2)) g) :
    R.toPositiveCMForm.coefficients.substitute N.matrix.adjugate =
      (Q.gammaTransform hd k).toPositiveCMForm.coefficients.scale ((p : ℤ) ^ 2) := by
  have he : R.toPositiveCMForm.coefficients.substitute (gmat g).adjugate =
      (Q.detTransform hd hp M).toPositiveCMForm.coefficients := by
    rw [hR, LevelSixCMForm.coefficients_gammaTransform]
  rw [hN, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.adjugate_adjugate']
  simp only [Fintype.card_fin, show (2 : ℕ) - 2 = 0 by decide, pow_zero, one_smul]
  rw [← CMFormCoefficients.substitute_mul, ← CMFormCoefficients.substitute_mul, he,
    LevelSixCMForm.detTransform_substitute_matrix, CMFormCoefficients.substitute_scale,
    LevelSixCMForm.coefficients_gammaTransform]
theorem levelSixOrientedCMForwardOfReverse {d p : ℕ} (hd : 0 < d) (hp : 0 < p)
    (Q : LevelSixCMForm d) (R : LevelSixCMForm (d * p ^ 2)) (M N : LevelSixDeterminantMatrix p)
    (g k : Γ) (hM : M.matrix = gmat g * (N.matrix.adjugate * gmat k))
    (hQ : R.toPositiveCMForm.coefficients.substitute N.matrix.adjugate =
      (Q.gammaTransform hd k).toPositiveCMForm.coefficients.scale ((p : ℤ) ^ 2)) :
    Q.detTransform hd hp M = R.gammaTransform (Nat.mul_pos hd (pow_pos hp 2)) g := by
  apply LevelSixCMForm.coefficients_injective
  dsimp only
  have hs : ∀ Q : CMFormCoefficients ℤ,
      (Q.substitute M.matrix).substitute M.matrix.adjugate = Q.scale ((p : ℤ) ^ 2) := by
    intro Q
    rw [CMFormCoefficients.substitute_mul, Matrix.mul_adjugate, M.determinant,
      CMFormCoefficients.substitute_smul_one]
  have hInj : Function.Injective (fun Q : CMFormCoefficients ℤ ↦ Q.substitute M.matrix) := by
    intro A B h
    apply CMFormCoefficients.scale_injective (s := (p : ℤ) ^ 2)
      (pow_ne_zero _ (by exact_mod_cast hp.ne'))
    change A.scale ((p : ℤ) ^ 2) = B.scale ((p : ℤ) ^ 2)
    change A.substitute M.matrix = B.substitute M.matrix at h
    rw [← hs A, ← hs B, h]
  apply hInj
  change (Q.detTransform hd hp M).toPositiveCMForm.coefficients.substitute M.matrix =
    (R.gammaTransform _ g).toPositiveCMForm.coefficients.substitute M.matrix
  rw [LevelSixCMForm.detTransform_substitute_matrix,
    LevelSixCMForm.coefficients_gammaTransform, CMFormCoefficients.substitute_mul]
  have haux : (gmat g).adjugate * M.matrix = N.matrix.adjugate * gmat k := by
    rw [hM, ← Matrix.mul_assoc, Matrix.adjugate_mul, g.val.det_coe, one_smul, Matrix.one_mul]
  rw [haux, ← CMFormCoefficients.substitute_mul, hQ, CMFormCoefficients.substitute_scale,
    LevelSixCMForm.coefficients_gammaTransform, CMFormCoefficients.substitute_mul,
    Matrix.adjugate_mul, k.val.det_coe, CMFormCoefficients.substitute_smul_one, one_pow]
  have hOne (Q : CMFormCoefficients ℤ) : Q.scale 1 = Q := by apply CMFormCoefficients.ext <;> simp [CMFormCoefficients.scale]
  rw [hOne]
def gammaMinusOne : Γ :=
  ⟨-1, CongruenceSubgroup.Gamma0_mem.mpr (by decide)⟩
theorem rebaseCoset_exists {p : ℕ} (hp : p.Prime) (hc : p.Coprime 6) (g : Γ)
    (M : LevelSixDeterminantMatrix p) :
    ∃ (t : Option (ZMod p)) (k : Γ), (levelSixHeckePrimeRepresentative p t).matrix =
      gmat k * (M.matrix.adjugate * gmat g) := by
  let B := gammaRightMultiply g M.adj
  let e := levelSixHeckePrimeCosetEquiv hp hc
  obtain ⟨t, ht⟩ := e.surjective (Quotient.mk'' B)
  change levelSixHeckePrimeCosetEquiv hp hc t = _ at ht
  rw [levelSixHeckePrimeCosetEquiv_apply] at ht
  have h := Quotient.exact ht
  change ∃ k : Γ, k • B = levelSixHeckePrimeRepresentative p t at h
  obtain ⟨k, hk⟩ := h
  refine ⟨t, k, ?_⟩
  rw [← hk, B.smul_matrix]
  rfl
theorem rebaseCoset_unique {p : ℕ} (hp : p.Prime) (hc : p.Coprime 6)
    (M : LevelSixDeterminantMatrix p) {g g' : Γ} (hgg : gmat g = gmat g' ∨ gmat g = -gmat g')
    {t t' : Option (ZMod p)} (k k' : Γ)
    (ht : (levelSixHeckePrimeRepresentative p t).matrix = gmat k * (M.matrix.adjugate * gmat g))
    (ht' : (levelSixHeckePrimeRepresentative p t').matrix = gmat k' * (M.matrix.adjugate * gmat g')) :
    t = t' := by
  let A := gammaRightMultiply g M.adj
  let A' := gammaRightMultiply g' M.adj
  let e := levelSixHeckePrimeCosetEquiv hp hc
  have hA : e t = Quotient.mk'' A := by
    change levelSixHeckePrimeCosetEquiv hp hc t = _
    rw [levelSixHeckePrimeCosetEquiv_apply]
    exact Quotient.sound ⟨k, LevelSixDeterminantMatrix.ext ht.symm⟩
  have hA' : e t' = Quotient.mk'' A' := by
    change levelSixHeckePrimeCosetEquiv hp hc t' = _
    rw [levelSixHeckePrimeCosetEquiv_apply]
    exact Quotient.sound ⟨k', LevelSixDeterminantMatrix.ext ht'.symm⟩
  apply e.injective
  rw [hA, hA']
  rcases hgg with h | h
  · congr 1
    apply LevelSixDeterminantMatrix.ext
    change M.matrix.adjugate * gmat g = M.matrix.adjugate * gmat g'
    rw [h]
  · apply Quotient.sound
    refine ⟨gammaMinusOne, LevelSixDeterminantMatrix.ext ?_⟩
    rw [A'.smul_matrix]
    change (-1 : Matrix (Fin 2) (Fin 2) ℤ) * (M.matrix.adjugate * gmat g') =
      M.matrix.adjugate * gmat g
    rw [h, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg]
theorem zmod_twelve_sq_eq_one_of_coprime {n : ℕ} (hc : n.Coprime 6) :
    (n : ZMod 12) ^ 2 = 1 := by
  have h₀ := (Nat.mod_modEq n 12).of_dvd (show 6 ∣ 12 by decide)
  have h₁ : (n % 12).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, h₀.gcd_eq]
    exact hc
  have h₂ : ∀ a : ZMod 12, a.val.Coprime 6 → a ^ 2 = 1 := by decide
  exact h₂ (n : ZMod 12) (by simpa only [ZMod.val_natCast] using h₁)
def castForm {d e : ℕ} (h : d = e) (Q : LevelSixCMForm d) : LevelSixCMForm e := h ▸ Q
theorem castForm_coefficients {d e : ℕ} (h : d = e) (Q : LevelSixCMForm d) :
    (castForm h Q).toPositiveCMForm.coefficients = Q.toPositiveCMForm.coefficients := by
  subst e
  rfl
def primeReverseForm {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    (R : LevelSixCMForm (d * p ^ 2)) (t : Option (ZMod p))
    (ht : R.toPositiveCMForm.coefficients.primeReverseAdmissible t) : LevelSixCMForm d := by
  let A := R.detTransform (Nat.mul_pos hd (pow_pos hp.pos 2)) hp.pos
    (levelSixHeckePrimeRepresentative p t)
  let B := castForm (show (d * p ^ 2) * p ^ 2 = d * (p ^ 2) ^ 2 by ring) A
  refine B.factorContent (pow_pos hp.pos 2) (hc.pow_left 2) ?_
  rw [castForm_coefficients, LevelSixCMForm.detTransform_coefficients, Nat.cast_pow]
  exact ht
theorem primeReverseForm_coefficients {d p : ℕ}
    (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    (R : LevelSixCMForm (d * p ^ 2)) (t : Option (ZMod p))
    (ht : R.toPositiveCMForm.coefficients.primeReverseAdmissible t) :
    R.toPositiveCMForm.coefficients.substitute (levelSixHeckePrimeRepresentative p t).matrix.adjugate =
      (primeReverseForm hd hp hc R t ht).toPositiveCMForm.coefficients.scale ((p : ℤ) ^ 2) := by
  unfold primeReverseForm
  rw [← Nat.cast_pow, ← LevelSixCMForm.coefficients_scaleContent (s := p ^ 2) (pow_pos hp.pos 2),
    LevelSixCMForm.scaleContent_factorContent, castForm_coefficients,
    LevelSixCMForm.detTransform_coefficients]
theorem primeReverseForm_orientation {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hc : p.Coprime 6) {β : ZMod 12} (R : LevelSixCMForm (d * p ^ 2))
    (hR : R.orientation = (p : ZMod 12) * β) (t : Option (ZMod p))
    (ht : R.toPositiveCMForm.coefficients.primeReverseAdmissible t) :
    (primeReverseForm hd hp hc R t ht).orientation = β := by
  let S := R.detTransform (Nat.mul_pos hd (pow_pos hp.pos 2)) hp.pos
    (levelSixHeckePrimeRepresentative p t)
  have hS := R.orientation_detTransform (Nat.mul_pos hd (pow_pos hp.pos 2)) hp.pos
    (levelSixHeckePrimeRepresentative p t)
  change S.orientation = _ at hS
  rw [hR, ← mul_assoc, ← pow_two, zmod_twelve_sq_eq_one_of_coprime hc, one_mul] at hS
  have hCoeff := primeReverseForm_coefficients hd hp hc R t ht
  rw [← R.detTransform_coefficients (Nat.mul_pos hd (pow_pos hp.pos 2)) hp.pos
    (levelSixHeckePrimeRepresentative p t)] at hCoeff
  have hb := congrArg (fun C : CMFormCoefficients ℤ ↦ (C.b : ZMod 12)) hCoeff
  change S.orientation = (((p : ℤ) ^ 2 * (primeReverseForm hd hp hc R t ht).b : ℤ) : ZMod 12) at hb
  push_cast at hb
  rw [zmod_twelve_sq_eq_one_of_coprime hc, one_mul] at hb
  exact hb.symm.trans hS
def LevelSixHeckePrimeReverseFiber {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    {β : ZMod 12} (y : LevelSixOrientedCMOrbit (Nat.mul_pos hd (pow_pos hp.pos 2))
      ((p : ZMod 12) * β)) :=
  {t : Option (ZMod p) // (Quotient.out y).val.toPositiveCMForm.coefficients.primeReverseAdmissible t}
abbrev Source {d p : ℕ} (hd : 0 < d) (β : ZMod 12) :=
  LevelSixOrientedCMOrbit hd β × Option (ZMod p)
abbrev Target {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (β : ZMod 12) :=
  (y : LevelSixOrientedCMOrbit (Nat.mul_pos hd (pow_pos hp.pos 2)) ((p : ZMod 12) * β)) ×
    LevelSixHeckePrimeReverseFiber hd hp (β := β) y
def forwardOrientedForm {d p : ℕ} (hd : 0 < d) (hp : p.Prime) {β : ZMod 12}
    (Q : LevelSixOrientedCMForm d β) (t : Option (ZMod p)) :
    LevelSixOrientedCMForm (d * p ^ 2) ((p : ZMod 12) * β) :=
  ⟨Q.val.detTransform hd hp.pos (levelSixHeckePrimeRepresentative p t),
    (Q.val.orientation_detTransform hd hp.pos _).trans (congrArg (_ * ·) Q.property)⟩
def Reversal {d p : ℕ} (hd : 0 < d) (hp : p.Prime) {β : ZMod 12}
    (x : Source (p := p) hd β) (y : Target hd hp β) : Prop :=
  ∃ g k : Γ,
    (forwardOrientedForm hd hp (Quotient.out x.1) x.2).val =
      (Quotient.out y.1).val.gammaTransform (Nat.mul_pos hd (pow_pos hp.pos 2)) g ∧
    (levelSixHeckePrimeRepresentative p y.2.val).matrix =
      gmat k * ((levelSixHeckePrimeRepresentative p x.2).matrix.adjugate * gmat g)
theorem source_mk_target {d p : ℕ} (hd : 0 < d) (hp : p.Prime) {β : ZMod 12}
    {x : Source (p := p) hd β} {y : Target hd hp β} (h : Reversal hd hp x y) :
    (Quotient.mk _ (forwardOrientedForm hd hp (Quotient.out x.1) x.2) :
      LevelSixOrientedCMOrbit (Nat.mul_pos hd (pow_pos hp.pos 2)) ((p : ZMod 12) * β)) = y.1 := by
  obtain ⟨g, _, hg, _⟩ := h
  rw [← Quotient.out_eq y.1]
  exact (levelSixOrientedCMOrbit_mk_eq_iff _ _ _).mpr ⟨g, hg⟩
theorem reversal_right_exists {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    {β : ZMod 12} (x : Source (p := p) hd β) : ∃ y : Target hd hp β, Reversal hd hp x y := by
  let Q := Quotient.out x.1
  let M := levelSixHeckePrimeRepresentative p x.2
  let R := forwardOrientedForm hd hp Q x.2
  let hd' := Nat.mul_pos hd (pow_pos hp.pos 2)
  let y : LevelSixOrientedCMOrbit hd' ((p : ZMod 12) * β) := Quotient.mk _ R
  obtain ⟨g, hg⟩ := (levelSixOrientedCMOrbit_mk_eq_iff hd' R (Quotient.out y)).mp
    (Quotient.out_eq y).symm
  obtain ⟨t, k, ht⟩ := rebaseCoset_exists hp hc g M
  have h := levelSixOrientedCMReverseCoeff hd hp.pos Q.val (Quotient.out y).val M
    (levelSixHeckePrimeRepresentative p t) g k ht hg
  have hAd : (Quotient.out y).val.toPositiveCMForm.coefficients.primeReverseAdmissible t := by
    unfold CMFormCoefficients.primeReverseAdmissible
    rw [h]
    exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
  exact ⟨⟨y, ⟨t, hAd⟩⟩, g, k, hg, ht⟩
theorem reversal_right_unique {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    {β : ZMod 12} {x : Source (p := p) hd β} {y y' : Target hd hp β}
    (h : Reversal hd hp x y) (h' : Reversal hd hp x y') : y = y' := by
  obtain ⟨y, j⟩ := y
  obtain ⟨y', j'⟩ := y'
  have he : y = y' := (source_mk_target hd hp h).symm.trans (source_mk_target hd hp h')
  subst y'
  obtain ⟨g, k, hg, hk⟩ := h
  obtain ⟨g', k', hg', hk'⟩ := h'
  have hgg := gamma_same_image_matrix _ (Quotient.out y).val g g' (hg.symm.trans hg')
  have hjj := rebaseCoset_unique hp hc (levelSixHeckePrimeRepresentative p x.2) hgg k k' hk hk'
  have hJJ : j = j' := Subtype.ext hjj
  subst j'
  rfl
noncomputable def reverseOrientedForm {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    {β : ZMod 12} (y : Target hd hp β) : LevelSixOrientedCMForm d β :=
  ⟨primeReverseForm hd hp hc (Quotient.out y.1).val y.2.val y.2.property,
    primeReverseForm_orientation hd hp hc (Quotient.out y.1).val (Quotient.out y.1).property
      y.2.val y.2.property⟩
theorem reversal_reverse_eq {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    {β : ZMod 12} {x : Source (p := p) hd β} {y : Target hd hp β} (h : Reversal hd hp x y) :
    ∃ g k : Γ,
      (reverseOrientedForm hd hp hc y).val = (Quotient.out x.1).val.gammaTransform hd k ∧
      (levelSixHeckePrimeRepresentative p x.2).matrix =
        gmat g * ((levelSixHeckePrimeRepresentative p y.2.val).matrix.adjugate * gmat k) := by
  obtain ⟨g, k, hg, hk⟩ := h
  refine ⟨g, k, ?_, reverse_matrix_identity g k _ _ hk⟩
  apply LevelSixCMForm.coefficients_injective
  apply CMFormCoefficients.scale_injective (s := (p : ℤ) ^ 2)
    (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  change (primeReverseForm hd hp hc (Quotient.out y.1).val y.2.val
    y.2.property).toPositiveCMForm.coefficients.scale ((p : ℤ) ^ 2) = _
  rw [← primeReverseForm_coefficients]
  exact levelSixOrientedCMReverseCoeff hd hp.pos (Quotient.out x.1).val (Quotient.out y.1).val
    (levelSixHeckePrimeRepresentative p x.2) (levelSixHeckePrimeRepresentative p y.2.val) g k hk hg
theorem reversal_left_exists {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    {β : ZMod 12} (y : Target hd hp β) : ∃ x : Source (p := p) hd β, Reversal hd hp x y := by
  let Q := reverseOrientedForm hd hp hc y
  let R := Quotient.out y.1
  let x : LevelSixOrientedCMOrbit hd β := Quotient.mk _ Q
  let N := levelSixHeckePrimeRepresentative p y.2.val
  obtain ⟨k, hk⟩ := (levelSixOrientedCMOrbit_mk_eq_iff hd Q (Quotient.out x)).mp
    (Quotient.out_eq x).symm
  obtain ⟨t, g, ht⟩ := rebaseCoset_exists hp hc k N
  refine ⟨(x, t), g, k, ?_, reverse_matrix_identity k g N _ ht⟩
  apply levelSixOrientedCMForwardOfReverse hd hp.pos (Quotient.out x).val R.val _ N g k ht
  rw [← hk]
  exact primeReverseForm_coefficients hd hp hc R.val y.2.val y.2.property
theorem reversal_left_unique {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hc : p.Coprime 6)
    {β : ZMod 12} {x x' : Source (p := p) hd β} {y : Target hd hp β}
    (h : Reversal hd hp x y) (h' : Reversal hd hp x' y) : x = x' := by
  obtain ⟨x, i⟩ := x
  obtain ⟨x', i'⟩ := x'
  obtain ⟨g, k, hg, hk⟩ := reversal_reverse_eq hd hp hc h
  obtain ⟨g', k', hg', hk'⟩ := reversal_reverse_eq hd hp hc h'
  have he : x = x' := by
    have hmk : ∀ (w : LevelSixOrientedCMOrbit hd β) (γ : Γ),
        (reverseOrientedForm hd hp hc y).val = (Quotient.out w).val.gammaTransform hd γ →
        (Quotient.mk _ (reverseOrientedForm hd hp hc y) : LevelSixOrientedCMOrbit hd β) = w := by
      intro w γ hγ
      exact ((levelSixOrientedCMOrbit_mk_eq_iff hd _ _).mpr ⟨γ, hγ⟩).trans (Quotient.out_eq w)
    exact (hmk x k hg).symm.trans (hmk x' k' hg')
  subst x'
  have hkk := gamma_same_image_matrix hd (Quotient.out x).val k k' (hg.symm.trans hg')
  exact Prod.ext rfl (rebaseCoset_unique hp hc (levelSixHeckePrimeRepresentative p y.2.val)
    hkk g g' hk hk')
noncomputable def levelSixHeckePrimeReversal {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hc : p.Coprime 6) (β : ZMod 12) :
    (LevelSixOrientedCMOrbit hd β × Option (ZMod p)) ≃
      ((y : LevelSixOrientedCMOrbit (Nat.mul_pos hd (pow_pos hp.pos 2)) ((p : ZMod 12) * β)) ×
        LevelSixHeckePrimeReverseFiber hd hp (β := β) y) :=
  { toFun := fun x ↦ (reversal_right_exists hd hp hc x).choose
    invFun := fun y ↦ (reversal_left_exists hd hp hc y).choose
    left_inv := fun x ↦ reversal_left_unique hd hp hc
      (reversal_left_exists hd hp hc ((reversal_right_exists hd hp hc x).choose)).choose_spec
      (reversal_right_exists hd hp hc x).choose_spec
    right_inv := fun y ↦ reversal_right_unique hd hp hc
      (reversal_right_exists hd hp hc ((reversal_left_exists hd hp hc y).choose)).choose_spec
      (reversal_left_exists hd hp hc y).choose_spec }
theorem levelSixHeckePrimeReversal_target {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hc : p.Coprime 6) (β : ZMod 12) (x : LevelSixOrientedCMOrbit hd β × Option (ZMod p)) :
    let y := (levelSixHeckePrimeReversal hd hp hc β x).1
    levelSixAnalyticJ ((Quotient.out y).val.point (Nat.mul_pos hd (pow_pos hp.pos 2))) =
      levelSixAnalyticJ ((levelSixHeckePrimeRepresentative p x.2).realMatrix hp.pos •
        (Quotient.out x.1).val.point hd) := by
  dsimp only
  let y := (reversal_right_exists hd hp hc x).choose
  change levelSixAnalyticJ ((Quotient.out y.1).val.point _) = _
  obtain ⟨g, k, hg, _⟩ := (reversal_right_exists hd hp hc x).choose_spec
  have h := congrArg (LevelSixCMForm.point (Nat.mul_pos hd (pow_pos hp.pos 2))) hg
  change ((Quotient.out x.1).val.detTransform hd hp.pos
    (levelSixHeckePrimeRepresentative p x.2)).point _ = _ at h
  rw [LevelSixCMForm.point_detTransform, LevelSixCMForm.point_gammaTransform,
    ← levelSixGammaPerm_apply] at h
  rw [h, levelSixAnalyticJ_invariant (levelSixGammaPerm_mem g)]
end NewmanParity
end P42

section P43
open UpperHalfPlane
open scoped BigOperators MatrixGroups
namespace NewmanParity
noncomputable def levelSixDeterminantWeightedTrace {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (f : ℂ → ℂ) : ℂ :=
  let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
  ∑ x : LevelSixCMOrbit hd, levelSixDeterminantHecke hn f ((Quotient.out x).point hd) /
    levelSixCMOrbitStabilizerCard hd x
theorem levelSixCMOrbitJ_out {d : ℕ} (hd : 0 < d) (x : LevelSixCMOrbit hd) :
    levelSixCMOrbitJ hd x = levelSixAnalyticJ ((Quotient.out x).point hd) :=
  (congrArg (levelSixCMOrbitJ hd) (Quotient.out_eq x)).symm.trans
    (levelSixCMOrbitJ_mk hd (Quotient.out x))
theorem levelSixDeterminantWeightedTrace_eq_weightedTrace_of_pointwise_eq {d n : ℕ}
    (hd : 0 < d) (hn : 0 < n) (f g : ℂ → ℂ)
    (h : ∀ z, levelSixDeterminantHecke hn f z = g (levelSixAnalyticJ z)) :
    levelSixDeterminantWeightedTrace hd hn f = levelSixWeightedTrace hd g := by
  let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
  unfold levelSixDeterminantWeightedTrace levelSixWeightedTrace
  apply Finset.sum_congr rfl
  intro x _
  rw [h, levelSixCMOrbitJ_out]
noncomputable def orientedVal {d : ℕ} (hd : 0 < d) {β : ZMod 12}
    (x : LevelSixOrientedCMOrbit hd β) : ℂ :=
  levelSixAnalyticJ ((Quotient.out x).val.point hd)
theorem orientedVal_mk {d : ℕ} (hd : 0 < d) {β : ZMod 12}
    (Q : LevelSixOrientedCMForm d β) :
    orientedVal hd (Quotient.mk (levelSixOrientedCMOrbitRel hd β) Q) =
      levelSixAnalyticJ (Q.val.point hd) := by
  let x : LevelSixOrientedCMOrbit hd β := Quotient.mk _ Q
  obtain ⟨g, hg⟩ := (levelSixOrientedCMOrbit_mk_eq_iff hd (Quotient.out x) Q).mp
    (Quotient.out_eq x)
  change levelSixAnalyticJ ((Quotient.out x).val.point hd) = _
  rw [hg, LevelSixCMForm.point_gammaTransform, ← levelSixGammaPerm_apply,
    levelSixAnalyticJ_invariant (levelSixGammaPerm_mem g)]
noncomputable def orientedSum {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (F : LevelSixOrientedCMOrbit hd β → ℂ) : ℂ :=
  let : Finite (LevelSixOrientedCMOrbit hd β) := finite_levelSixOrientedCMOrbit hd β
  let : Fintype (LevelSixOrientedCMOrbit hd β) := Fintype.ofFinite _
  ∑ x : LevelSixOrientedCMOrbit hd β, F x
theorem orientedVal_eq_extended {d : ℕ} (hd : 0 < d) (β : ZMod 12)
    (x : LevelSixOrientedCMOrbit hd β) :
    levelSixCMOrbitJ hd (levelSixOrientedCMOrbit_toExtended hd β x) = orientedVal hd x := by
  refine Quotient.inductionOn x ?_
  intro Q
  change levelSixCMOrbitJ hd (Quotient.mk (levelSixCMOrbitRel hd) Q.val) =
    orientedVal hd (Quotient.mk (levelSixOrientedCMOrbitRel hd β) Q)
  rw [levelSixCMOrbitJ_mk, orientedVal_mk]
theorem orientedSum_eq_weightedTrace {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) (f : ℂ → ℂ) :
    orientedSum hd β (fun x ↦ f (orientedVal hd x)) = levelSixWeightedTrace hd f := by
  let : Finite (LevelSixOrientedCMOrbit hd β) := finite_levelSixOrientedCMOrbit hd β
  let : Fintype (LevelSixOrientedCMOrbit hd β) := Fintype.ofFinite _
  rw [← levelSixOrientedWeightedTrace_eq_extended hd hD β hβ f]
  unfold orientedSum levelSixOrientedWeightedTrace
  apply Finset.sum_congr rfl
  intro x _
  rw [orientedVal_eq_extended]
  have h : levelSixOrientedCMOrbitStabilizerCard hd β x = 1 := by
    refine Quotient.inductionOn x ?_
    intro Q
    exact card_levelSixOrdinaryCMStabilizer hd Q.val
  rw [h, Nat.cast_one, div_one]
theorem weightedTraceDet_eq_orientedSum {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (hD : d ≡ 23 [MOD 24]) (β : ZMod 12) (hβ : β = 1 ∨ β = 5 ∨ β = 7 ∨ β = 11) (f : ℂ → ℂ) :
    levelSixDeterminantWeightedTrace hd hn f =
      orientedSum hd β (fun x ↦ levelSixDeterminantHecke hn f ((Quotient.out x).val.point hd)) := by
  let : Finite (LevelSixOrientedCMOrbit hd β) := finite_levelSixOrientedCMOrbit hd β
  let : Fintype (LevelSixOrientedCMOrbit hd β) := Fintype.ofFinite _
  let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
  unfold levelSixDeterminantWeightedTrace orientedSum
  symm
  apply Fintype.sum_equiv
    (Equiv.ofBijective _ (levelSixOrientedCMOrbit_toExtended_bijective hd hD β hβ))
  intro x
  let y := levelSixOrientedCMOrbit_toExtended hd β x
  have hy : (Quotient.mk (levelSixCMOrbitRel hd) (Quotient.out x).val :
      LevelSixCMOrbit hd) = y := by
    change levelSixOrientedCMOrbit_toExtended hd β
      (Quotient.mk (levelSixOrientedCMOrbitRel hd β) (Quotient.out x)) = _
    exact congrArg (levelSixOrientedCMOrbit_toExtended hd β) (Quotient.out_eq x)
  have h := Quotient.exact (hy.trans (Quotient.out_eq y).symm)
  obtain ⟨g, hg⟩ := (levelSixCMOrbitRel_iff hd _ _).mp h
  have hc : levelSixCMOrbitStabilizerCard hd y = 1 := by
    refine Quotient.inductionOn y ?_
    intro Q
    exact card_levelSixCMStabilizer_split hd hD Q
  change levelSixDeterminantHecke hn f ((Quotient.out x).val.point hd) =
    levelSixDeterminantHecke hn f ((Quotient.out y).point hd) / levelSixCMOrbitStabilizerCard hd y
  rw [hc, Nat.cast_one, div_one, ← hg, levelSixDeterminantHecke_invariant hn f g]
theorem prime_reversal_trace_sum {d p : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hc : p.Coprime 6) (β : ZMod 12) (f : ℂ → ℂ) :
    orientedSum hd β (fun x ↦ levelSixDeterminantHecke hp.pos f ((Quotient.out x).val.point hd)) =
      orientedSum (Nat.mul_pos hd (pow_pos hp.pos 2)) ((p : ZMod 12) * β)
        (fun y ↦ (Nat.card (LevelSixHeckePrimeReverseFiber hd hp (β := β) y) : ℂ) *
          f (orientedVal _ y)) := by
  classical
  let : Finite (LevelSixOrientedCMOrbit hd β) := finite_levelSixOrientedCMOrbit hd β
  let : Fintype (LevelSixOrientedCMOrbit hd β) := Fintype.ofFinite _
  let : NeZero p := ⟨hp.ne_zero⟩
  let hd' := Nat.mul_pos hd (pow_pos hp.pos 2)
  let β' : ZMod 12 := (p : ZMod 12) * β
  let : Finite (LevelSixOrientedCMOrbit hd' β') := finite_levelSixOrientedCMOrbit hd' β'
  let : Fintype (LevelSixOrientedCMOrbit hd' β') := Fintype.ofFinite _
  let : ∀ y : LevelSixOrientedCMOrbit hd' β', Fintype (LevelSixHeckePrimeReverseFiber hd hp y) :=
    fun y ↦ by
      unfold LevelSixHeckePrimeReverseFiber
      exact Fintype.ofFinite _
  let F : (LevelSixOrientedCMOrbit hd β × Option (ZMod p)) → ℂ := fun x ↦
    f (levelSixAnalyticJ ((levelSixHeckePrimeRepresentative p x.2).realMatrix hp.pos •
      (Quotient.out x.1).val.point hd))
  let G : ((y : LevelSixOrientedCMOrbit hd' β') × LevelSixHeckePrimeReverseFiber hd hp y) → ℂ :=
    fun x ↦ f (orientedVal hd' x.1)
  unfold orientedSum
  calc
    _ = ∑ x, F x := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      exact levelSixDeterminantHecke_eq_sum hp.pos (levelSixHeckePrimeCosetEquiv hp hc)
        (levelSixHeckePrimeRepresentative p) (levelSixHeckePrimeCosetEquiv_apply hp hc) f _
    _ = ∑ x, G x := by
      apply Fintype.sum_equiv (levelSixHeckePrimeReversal hd hp hc β) F G
      intro x
      exact congrArg f (levelSixHeckePrimeReversal_target hd hp hc β x).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro x _
      simp [G, Nat.card_eq_fintype_card, nsmul_eq_mul]
def orbitHasContent {d : ℕ} (hd : 0 < d) {β : ZMod 12}
    (x : LevelSixOrientedCMOrbit hd β) (s : ℤ) : Prop :=
  (Quotient.out x).val.toPositiveCMForm.coefficients.HasContent s
noncomputable instance {d : ℕ} (hd : 0 < d) {β : ZMod 12}
    (x : LevelSixOrientedCMOrbit hd β) (s : ℤ) : Decidable (orbitHasContent hd x s) := by
  unfold orbitHasContent
  infer_instance
theorem orbitHasContent_mk {d : ℕ} (hd : 0 < d) {β : ZMod 12}
    (Q : LevelSixOrientedCMForm d β) (s : ℤ) :
    orbitHasContent hd (Quotient.mk (levelSixOrientedCMOrbitRel hd β) Q) s ↔
      Q.val.toPositiveCMForm.coefficients.HasContent s := by
  let x : LevelSixOrientedCMOrbit hd β := Quotient.mk _ Q
  obtain ⟨g, hg⟩ := (levelSixOrientedCMOrbit_mk_eq_iff hd (Quotient.out x) Q).mp
    (Quotient.out_eq x)
  change (Quotient.out x).val.toPositiveCMForm.coefficients.HasContent s ↔ _
  rw [hg, LevelSixCMForm.hasContent_gammaTransform_iff]
def scaleOrientedForm {d s : ℕ} (hs : 0 < s) {β : ZMod 12}
    (Q : LevelSixOrientedCMForm d β) : LevelSixOrientedCMForm (d * s ^ 2) ((s : ZMod 12) * β) :=
  ⟨Q.val.scaleContent hs,
    (Q.val.orientation_scaleContent hs).trans (congrArg (_ * ·) Q.property)⟩
theorem scale_orbit_rel_iff {d s : ℕ} (hd : 0 < d) (hs : 0 < s) {β : ZMod 12}
    (Q R : LevelSixOrientedCMForm d β) :
    levelSixOrientedCMOrbitRel (Nat.mul_pos hd (pow_pos hs 2)) ((s : ZMod 12) * β)
      (scaleOrientedForm hs Q) (scaleOrientedForm hs R) ↔ levelSixOrientedCMOrbitRel hd β Q R := by
  rw [levelSixOrientedCMOrbitRel_iff, levelSixOrientedCMOrbitRel_iff]
  change (∃ g : levelSixOrdinaryProjectiveGroup,
    g.val ((R.val.scaleContent hs).point _) = (Q.val.scaleContent hs).point _) ↔ _
  rw [LevelSixCMForm.point_scaleContent hd hs, LevelSixCMForm.point_scaleContent hd hs]
noncomputable def scaleContentOrbitMap {d s : ℕ} (hd : 0 < d) (hs : 0 < s)
    (β : ZMod 12) : LevelSixOrientedCMOrbit hd β →
      {y : LevelSixOrientedCMOrbit (Nat.mul_pos hd (pow_pos hs 2)) ((s : ZMod 12) * β) //
        orbitHasContent _ y (s : ℤ)} := by
  let hd' := Nat.mul_pos hd (pow_pos hs 2)
  let β' := (s : ZMod 12) * β
  let F : LevelSixOrientedCMOrbit hd β → LevelSixOrientedCMOrbit hd' β' :=
    Quotient.map (scaleOrientedForm hs) fun {Q R} h ↦ (scale_orbit_rel_iff hd hs Q R).mpr h
  refine fun x ↦ ⟨F x, ?_⟩
  refine Quotient.inductionOn x ?_
  intro Q
  exact (orbitHasContent_mk hd' (scaleOrientedForm hs Q) s).mpr (Q.val.scaleContent_hasContent hs)
theorem scaleContentOrbitMap_bijective {d s : ℕ} (hd : 0 < d) (hs : 0 < s)
    (hc : s.Coprime 6) (β : ZMod 12) : Function.Bijective (scaleContentOrbitMap hd hs β) := by
  let hd' := Nat.mul_pos hd (pow_pos hs 2)
  let β' := (s : ZMod 12) * β
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro Q R h
    have hval := congrArg Subtype.val h
    have hrel : levelSixOrientedCMOrbitRel hd' β' (scaleOrientedForm hs Q)
        (scaleOrientedForm hs R) := Quotient.exact hval
    exact Quotient.sound ((scale_orbit_rel_iff hd hs Q R).mp hrel)
  · rintro ⟨x, hx⟩
    let Q := Quotient.out x
    let R := Q.val.factorContent hs hc hx
    have hR : R.scaleContent hs = Q.val := Q.val.scaleContent_factorContent hs hc hx
    have hβ : R.orientation = β := by
      have hm := R.orientation_scaleContent hs
      rw [hR, Q.property] at hm
      have hs' := zmod_twelve_sq_eq_one_of_coprime hc
      have hmul : (s : ZMod 12) * (s : ZMod 12) = 1 := by simpa only [pow_two] using hs'
      have hh := congrArg ((s : ZMod 12) * ·) hm
      simpa only [← mul_assoc, hmul, one_mul] using hh.symm
    let S : LevelSixOrientedCMForm d β := ⟨R, hβ⟩
    refine ⟨Quotient.mk _ S, Subtype.ext ?_⟩
    have hSQ : scaleOrientedForm hs S = Q := Subtype.ext hR
    change (Quotient.mk (levelSixOrientedCMOrbitRel hd' β') (scaleOrientedForm hs S) :
      LevelSixOrientedCMOrbit hd' β') = x
    rw [hSQ]
    exact Quotient.out_eq x
theorem scaleContentOrbitMap_value {d s : ℕ} (hd : 0 < d) (hs : 0 < s)
    (β : ZMod 12) (x : LevelSixOrientedCMOrbit hd β) :
    orientedVal (Nat.mul_pos hd (pow_pos hs 2)) (scaleContentOrbitMap hd hs β x).val =
      orientedVal hd x := by
  refine Quotient.inductionOn x ?_
  intro Q
  change orientedVal _ (Quotient.mk (levelSixOrientedCMOrbitRel _ _) (scaleOrientedForm hs Q)) =
    orientedVal hd (Quotient.mk (levelSixOrientedCMOrbitRel hd β) Q)
  rw [orientedVal_mk, orientedVal_mk]
  change levelSixAnalyticJ ((Q.val.scaleContent hs).point _) = levelSixAnalyticJ (Q.val.point hd)
  rw [LevelSixCMForm.point_scaleContent hd hs]
theorem orientedSum_content_subset {d e s : ℕ} (hd : 0 < d) (he : 0 < e)
    (hs : 0 < s) (hc : s.Coprime 6) (h : e = d * s ^ 2)
    {β β' : ZMod 12} (hβ : β' = (s : ZMod 12) * β) (f : ℂ → ℂ) :
    orientedSum he β' (fun y ↦ if orbitHasContent he y (s : ℤ) then f (orientedVal he y) else 0) =
      orientedSum hd β (fun x ↦ f (orientedVal hd x)) := by
  classical
  subst e β'
  let β' : ZMod 12 := (s : ZMod 12) * β
  let ι := LevelSixOrientedCMOrbit he β'
  let : Finite ι := finite_levelSixOrientedCMOrbit he β'
  let : Fintype ι := Fintype.ofFinite _
  let : Finite (LevelSixOrientedCMOrbit hd β) := finite_levelSixOrientedCMOrbit hd β
  let : Fintype (LevelSixOrientedCMOrbit hd β) := Fintype.ofFinite _
  let P : ι → Prop := fun y ↦ orbitHasContent he y (s : ℤ)
  let : Fintype (Subtype P) := Fintype.ofFinite _
  let E := Equiv.ofBijective _ (scaleContentOrbitMap_bijective hd hs hc β)
  unfold orientedSum
  change (∑ y : ι, if P y then f (orientedVal he y) else 0) = _
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun y ↦ by simp)]
  · symm
    apply Fintype.sum_equiv E
    intro x
    exact congrArg f (scaleContentOrbitMap_value hd hs β x).symm
theorem prime_card_raw {d p : ℕ} [Fact p.Prime] (hc : p.Coprime 6)
    (R : LevelSixCMForm (d * p ^ 2)) :
    (Nat.card {t : Option (ZMod p) //
      R.toPositiveCMForm.coefficients.primeReverseAdmissible t} : ℤ) =
      1 + (if R.toPositiveCMForm.coefficients.HasContent p then legendreSym p (-(d : ℤ)) else 0) +
        (if R.toPositiveCMForm.coefficients.HasContent ((p : ℤ) ^ 2) then (p : ℤ) else 0) := by
  have hp : p.Prime := Fact.out
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h₂ : p ≠ 2 := fun h ↦ (by decide : ¬ Nat.Coprime 2 6) (h ▸ hc)
  by_cases h : R.toPositiveCMForm.coefficients.HasContent p
  · let S := R.factorContent hp.pos hc h
    have hR : S.toPositiveCMForm.coefficients.scale (p : ℤ) = R.toPositiveCMForm.coefficients := by
      rw [← LevelSixCMForm.coefficients_scaleContent hp.pos,
        LevelSixCMForm.scaleContent_factorContent]
    have hSq : R.toPositiveCMForm.coefficients.HasContent ((p : ℤ) ^ 2) ↔
        S.toPositiveCMForm.coefficients.HasContent p := by
      rw [← hR, pow_two, CMFormCoefficients.hasContent_scale_mul_iff _ hp']
    have hs := S.toPositiveCMForm.coefficients.card_primeReverseAdmissible_scale h₂
    rw [hR, PositiveCMForm.discriminant_coefficients] at hs
    simpa only [if_pos h, hSq] using hs
  · have hDisc : (p : ℤ) ^ 2 ∣ R.toPositiveCMForm.coefficients.discriminant := by
      rw [PositiveCMForm.discriminant_coefficients, dvd_neg, Nat.cast_mul, Nat.cast_pow]
      exact dvd_mul_left _ _
    have hSq : ¬ R.toPositiveCMForm.coefficients.HasContent ((p : ℤ) ^ 2) := fun hh ↦
      h ⟨(dvd_pow_self _ two_ne_zero).trans hh.1, (dvd_pow_self _ two_ne_zero).trans hh.2.1,
        (dvd_pow_self _ two_ne_zero).trans hh.2.2⟩
    have hs := R.toPositiveCMForm.coefficients.card_primeReverseAdmissible_primitive h₂ hDisc h
    simp [hs, h, hSq]
theorem prime_card_contribution {d p : ℕ} [Fact p.Prime] (hc : p.Coprime 6)
    (R : LevelSixCMForm (d * p ^ 2)) (v : ℂ) :
    (Nat.card {t : Option (ZMod p) //
      R.toPositiveCMForm.coefficients.primeReverseAdmissible t} : ℂ) * v =
      v + (legendreSym p (-(d : ℤ)) : ℂ) *
        (if R.toPositiveCMForm.coefficients.HasContent p then v else 0) +
        (p : ℂ) * (if R.toPositiveCMForm.coefficients.HasContent ((p : ℤ) ^ 2) then v else 0) := by
  have hs := prime_card_raw hc R
  by_cases h₁ : R.toPositiveCMForm.coefficients.HasContent p <;>
    by_cases h₂ : R.toPositiveCMForm.coefficients.HasContent ((p : ℤ) ^ 2) <;>
    simp only [h₁, h₂, ite_true, ite_false, mul_zero, add_zero] at hs ⊢ <;>
    have hs' := congrArg (fun t : ℤ ↦ (t : ℂ)) hs <;>
    push_cast at hs' <;>
    rw [hs'] <;> ring
theorem prime_reversal_sum_by_content {d p : ℕ} (hd : 0 < d) [Fact p.Prime]
    (hc : p.Coprime 6) (β : ZMod 12) (f : ℂ → ℂ) :
    let hp : p.Prime := Fact.out
    let he := Nat.mul_pos hd (pow_pos hp.pos 2)
    let β' := (p : ZMod 12) * β
    orientedSum hd β (fun x ↦ levelSixDeterminantHecke hp.pos f ((Quotient.out x).val.point hd)) =
      orientedSum he β' (fun y ↦ f (orientedVal he y)) +
      (legendreSym p (-(d : ℤ)) : ℂ) *
        orientedSum he β' (fun y ↦ if orbitHasContent he y p then f (orientedVal he y) else 0) +
      (p : ℂ) * orientedSum he β'
        (fun y ↦ if orbitHasContent he y ((p : ℤ) ^ 2) then f (orientedVal he y) else 0) := by
  dsimp only
  rw [prime_reversal_trace_sum hd (Fact.out : p.Prime) hc β f]
  unfold orientedSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  exact prime_card_contribution hc (Quotient.out y).val _
theorem levelSixHeckeLowerDiscriminant_pos {d p : ℕ} (hd : 0 < d) (hp : 0 < p)
    (h : p ^ 2 ∣ d) : 0 < d / p ^ 2 :=
  Nat.div_pos (Nat.le_of_dvd hd h) (pow_pos hp 2)
theorem split_lower_discriminant {d p : ℕ} (hD : d ≡ 23 [MOD 24]) (hc : p.Coprime 6)
    (h : p ^ 2 ∣ d) : d / p ^ 2 ≡ 23 [MOD 24] := by
  have hpmod := (Nat.mod_modEq p 24).of_dvd (show 6 ∣ 24 by decide)
  have hpc : (p % 24).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, hpmod.gcd_eq]
    exact hc
  have hs : ∀ a : ZMod 24, a.val.Coprime 6 → a ^ 2 = 1 := by decide
  have hsq : (p : ZMod 24) ^ 2 = 1 := hs _ (by simpa only [ZMod.val_natCast] using hpc)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hdv := congrArg (fun t : ℕ ↦ (t : ZMod 24)) (Nat.div_mul_cancel h)
  simp only [Nat.cast_mul, Nat.cast_pow, hsq, mul_one] at hdv
  exact hdv.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hD)
theorem dvd_of_prime_sq_content {d p : ℕ} (hp : 0 < p) (R : LevelSixCMForm (d * p ^ 2))
    (h : R.toPositiveCMForm.coefficients.HasContent ((p : ℤ) ^ 2)) : p ^ 2 ∣ d := by
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have H := congrArg CMFormCoefficients.discriminant (CMFormCoefficients.divide_scale_eq h)
  rw [CMFormCoefficients.scale_discriminant, PositiveCMForm.discriminant_coefficients,
    Nat.cast_mul, Nat.cast_pow] at H
  have hdv : (p : ℤ) ^ 2 * (p : ℤ) ^ 2 ∣ (p : ℤ) ^ 2 * (d : ℤ) := by
    refine ⟨-(R.toPositiveCMForm.coefficients.divide ((p : ℤ) ^ 2)).discriminant, ?_⟩
    linear_combination H
  have hdv' := (mul_dvd_mul_iff_left (pow_ne_zero 2 hp')).mp hdv
  exact_mod_cast hdv'
theorem prime_orientation_cases {p : ℕ} (hc : p.Coprime 6) :
    (p : ZMod 12) = 1 ∨ (p : ZMod 12) = 5 ∨ (p : ZMod 12) = 7 ∨ (p : ZMod 12) = 11 := by
  have h : ∀ a : ZMod 12, a ^ 2 = 1 → a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11 := by decide
  exact h _ (zmod_twelve_sq_eq_one_of_coprime hc)
theorem levelSixDeterminantWeightedTrace_prime {d p : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) [Fact p.Prime] (hc : p.Coprime 6) (f : ℂ → ℂ) :
    let hp : p.Prime := Fact.out
    levelSixDeterminantWeightedTrace hd hp.pos f =
      levelSixWeightedTrace (Nat.mul_pos hd (pow_pos hp.pos 2)) f +
        (legendreSym p (-(d : ℤ)) : ℂ) * levelSixWeightedTrace hd f +
        (if h : p ^ 2 ∣ d then
          (p : ℂ) * levelSixWeightedTrace (levelSixHeckeLowerDiscriminant_pos hd hp.pos h) f
        else 0) := by
  dsimp only
  have hp : p.Prime := Fact.out
  let he := Nat.mul_pos hd (pow_pos hp.pos 2)
  have heD := levelSix_split_mul_sq hD hc
  have hor p' : p' = (p : ZMod 12) → p' = 1 ∨ p' = 5 ∨ p' = 7 ∨ p' = 11 := by
    rintro rfl
    exact prime_orientation_cases hc
  let β : ZMod 12 := (p : ZMod 12) * 1
  have hβ : β = (p : ZMod 12) := mul_one _
  rw [weightedTraceDet_eq_orientedSum hd hp.pos hD 1 (Or.inl rfl) f,
    prime_reversal_sum_by_content hd hc 1 f]
  change orientedSum he β (fun y ↦ f (orientedVal he y)) +
    (legendreSym p (-(d : ℤ)) : ℂ) *
      orientedSum he β (fun y ↦ if orbitHasContent he y (p : ℤ) then f (orientedVal he y) else 0) +
    (p : ℂ) * orientedSum he β
      (fun y ↦ if orbitHasContent he y ((p : ℤ) ^ 2) then f (orientedVal he y) else 0) = _
  rw [orientedSum_eq_weightedTrace he heD β (hor β hβ) f,
    orientedSum_content_subset hd he hp.pos hc rfl (β := 1) rfl f,
    orientedSum_eq_weightedTrace hd hD 1 (Or.inl rfl) f]
  by_cases h : p ^ 2 ∣ d
  · rw [dif_pos h]
    have hl := levelSixHeckeLowerDiscriminant_pos hd hp.pos h
    have hlD := split_lower_discriminant hD hc h
    have hE : d * p ^ 2 = (d / p ^ 2) * (p ^ 2) ^ 2 := by
      calc
        d * p ^ 2 = ((d / p ^ 2) * p ^ 2) * p ^ 2 := by rw [Nat.div_mul_cancel h]
        _ = _ := by ring
    have hβ' : β = ((p ^ 2 : ℕ) : ZMod 12) * β := by
      rw [Nat.cast_pow, zmod_twelve_sq_eq_one_of_coprime hc, one_mul]
    have hh := orientedSum_content_subset hl he (pow_pos hp.pos 2) (hc.pow_left 2) hE hβ' f
    push_cast at hh
    rw [hh, orientedSum_eq_weightedTrace hl hlD β (hor β hβ) f]
  · rw [dif_neg h]
    have hh : orientedSum he β
        (fun y ↦ if orbitHasContent he y ((p : ℤ) ^ 2) then f (orientedVal he y) else 0) = 0 := by
      unfold orientedSum
      apply Finset.sum_eq_zero
      intro y _
      exact if_neg (fun he ↦ h (dvd_of_prime_sq_content hp.pos (Quotient.out y).val he))
    rw [hh, mul_zero]
end NewmanParity
end P43

section P44
open scoped BigOperators
namespace NewmanParity
noncomputable def levelSixFaberWeightedTrace {d : ℕ} (hd : 0 < d) (m : ℕ) : ℂ :=
  levelSixWeightedTrace hd (levelSixFaber ℂ m).eval
theorem levelSixFaberWeightedTrace_prime {d p m : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) [Fact p.Prime] (hc : p.Coprime 6) :
    let hp : p.Prime := Fact.out
    levelSixFaberWeightedTrace hd (m * p) +
      (if p ∣ m then (p : ℂ) * levelSixFaberWeightedTrace hd (m / p) else 0) =
    levelSixFaberWeightedTrace (Nat.mul_pos hd (pow_pos hp.pos 2)) m +
      (legendreSym p (-(d : ℤ)) : ℂ) * levelSixFaberWeightedTrace hd m +
      (if h : p ^ 2 ∣ d then
        (p : ℂ) * levelSixFaberWeightedTrace (levelSixHeckeLowerDiscriminant_pos hd hp.pos h) m
      else 0) := by
  dsimp only
  have hp : p.Prime := Fact.out
  have hg := levelSixDeterminantWeightedTrace_prime hd hD hc (levelSixFaber ℂ m).eval
  dsimp only at hg
  rw [levelSixDeterminantWeightedTrace_eq_weightedTrace_of_pointwise_eq hd hp.pos _
    (fun x ↦ (levelSixFaber ℂ (m * p)).eval x +
      if p ∣ m then (p : ℂ) * (levelSixFaber ℂ (m / p)).eval x else 0)
    (levelSixDeterminantHecke_levelSixFaber hp hc)] at hg
  unfold levelSixFaberWeightedTrace
  rw [← hg]
  let : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  let : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
  unfold levelSixWeightedTrace
  by_cases hm : p ∣ m
  · simp only [if_pos hm, add_div, ← mul_div_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  · simp only [if_neg hm, add_zero]
end NewmanParity
end P44

section P45
namespace NewmanParity
def coeffAtQuotient {R : Type*} [Zero R] (a : ℤ → R) (n d : ℤ) : R :=
  if d ∣ n then a (n / d) else 0
def heckeThreeHalfCoeff (p : ℕ) [Fact p.Prime] (b : ℤ → ℤ) (n : ℤ) : ℤ :=
  b (n * (p : ℤ) ^ 2) + legendreSym p (-n) * b n +
    (p : ℤ) * coeffAtQuotient b n ((p : ℤ) ^ 2)
def heckeOneHalfCoeff (p : ℕ) [Fact p.Prime] (a : ℤ → ℤ) (n : ℤ) : ℤ :=
  (p : ℤ) * a (n * (p : ℤ) ^ 2) + legendreSym p n * a n +
    coeffAtQuotient a n ((p : ℤ) ^ 2)
def heckeModTwoCoeff (p : ℕ) (a : ℤ → ZMod 2) (n : ℤ) : ZMod 2 :=
  a (n * (p : ℤ) ^ 2) + (if (p : ℤ) ∣ n then 0 else a n) +
    coeffAtQuotient a n ((p : ℤ) ^ 2)
theorem cast_legendreSym_zmod_two (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (legendreSym p n : ZMod 2) = if (p : ℤ) ∣ n then 0 else 1 := by
  by_cases hn : (p : ℤ) ∣ n
  · rw [if_pos hn, (legendreSym.eq_zero_iff p n).mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mpr hn), Int.cast_zero]
  · rw [if_neg hn]
    have hz : (n : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn
    rcases legendreSym.eq_one_or_neg_one p hz with h | h
    · simp [h]
    · rw [h, Int.cast_neg, Int.cast_one]
      decide
def levelSixBadPrimeCount (u : ℕ) : ℕ :=
  (if 2 ∣ u then 1 else 0) + (if 3 ∣ u then 1 else 0)
def heckeTraceDivisorSum (m : ℕ) (B : ℕ → ℤ) : ℤ :=
  -∑ u ∈ m.divisors, ((2 : ℤ) ^ levelSixBadPrimeCount u * (u : ℤ)) * B (u ^ 2)
def exponentSpike (k n : ℤ) : ℤ := if n = k then 1 else 0
end NewmanParity
end P45

section P46
open Finset
namespace NewmanParity
def heckeBetaPrime (p : ℕ) : ℕ → (ℤ → ZMod 2) → (ℤ → ZMod 2)
  | 0, b => b
  | 1, b => heckeModTwoCoeff p b
  | k + 2, b => heckeBetaPrime p (k + 1) (heckeModTwoCoeff p b) + heckeBetaPrime p k b
def chainStep (e : ZMod 2) (b : ℕ → ZMod 2) : ℕ → ZMod 2
  | 0 => b 1 + e * b 0
  | j + 1 => b (j + 2) + b j
def chainSum (e : ZMod 2) : ℕ → (ℕ → ZMod 2) → ZMod 2
  | 0, b => b 0
  | k + 1, b => e * chainSum e k b + b (k + 1)
theorem chainSum_eq_sum (e : ZMod 2) (k : ℕ) (b : ℕ → ZMod 2) :
    chainSum e k b = ∑ j ∈ range (k + 1), e ^ (k - j) * b j := by
  induction k with
  | zero => simp [chainSum]
  | succ k ih =>
      rw [chainSum, ih, sum_range_succ (n := k + 1), mul_sum]
      simp only [Nat.sub_self, pow_zero, one_mul]
      congr 1
      refine sum_congr rfl fun j hj ↦ ?_
      have h : k + 1 - j = (k - j) + 1 := by have := mem_range.mp hj; omega
      rw [h, pow_succ]
      ac_rfl
theorem chainSum_step (e : ZMod 2) (k : ℕ) (b : ℕ → ZMod 2) :
    chainSum e (k + 1) (chainStep e b) = chainSum e (k + 2) b + chainSum e k b := by
  induction k with
  | zero => simp [chainSum, chainStep]; ring
  | succ k ih =>
      change e * chainSum e (k + 1) (chainStep e b) + (b (k + 3) + b (k + 1)) =
        (e * chainSum e (k + 2) b + b (k + 3)) + (e * chainSum e k b + b (k + 1))
      rw [ih]
      ring
def chainSample (p : ℕ) (d : ℤ) (b : ℤ → ZMod 2) (j : ℕ) : ZMod 2 :=
  b (d * (p : ℤ) ^ (2 * j))
def chainBoundary (p : ℕ) (d : ℤ) : ZMod 2 :=
  if (p : ℤ) ∣ d then 0 else 1
theorem chainSample_step {p : ℕ} (hp : p ≠ 0) {d : ℤ} (hd : ¬(p : ℤ) ^ 2 ∣ d)
    (b : ℤ → ZMod 2) :
    chainSample p d (heckeModTwoCoeff p b) = chainStep (chainBoundary p d) (chainSample p d b) := by
  funext j
  cases j with
  | zero =>
      simp only [chainSample, Nat.mul_zero, pow_zero, mul_one, heckeModTwoCoeff, coeffAtQuotient,
        if_neg hd, add_zero, chainStep, chainBoundary]
      split_ifs <;> simp
  | succ j =>
      let r := (p : ℤ)
      have hr : r ^ 2 ≠ 0 := pow_ne_zero _ (by dsimp only [r]; exact_mod_cast hp)
      have he (k : ℕ) : d * r ^ (2 * (k + 1)) = (d * r ^ (2 * k)) * r ^ 2 := by
        rw [Nat.mul_succ, pow_add, mul_assoc]
      have hdiv : r ^ 2 ∣ d * r ^ (2 * (j + 1)) :=
        ⟨d * r ^ (2 * j), by rw [he, mul_comm]⟩
      have hdiv' : r ∣ d * r ^ (2 * (j + 1)) :=
        (show r ∣ r ^ 2 by rw [pow_two]; exact dvd_mul_right _ _).trans hdiv
      have hquot : (d * r ^ (2 * (j + 1))) / r ^ 2 = d * r ^ (2 * j) := by
        rw [he, Int.mul_ediv_cancel _ hr]
      change heckeModTwoCoeff p b (d * r ^ (2 * (j + 1))) =
        b (d * r ^ (2 * (j + 2))) + b (d * r ^ (2 * j))
      unfold heckeModTwoCoeff coeffAtQuotient
      change b (d * r ^ (2 * (j + 1)) * r ^ 2) +
        (if r ∣ d * r ^ (2 * (j + 1)) then 0 else b (d * r ^ (2 * (j + 1)))) +
        (if r ^ 2 ∣ d * r ^ (2 * (j + 1)) then b ((d * r ^ (2 * (j + 1))) / r ^ 2) else 0) = _
      rw [if_pos hdiv', if_pos hdiv, hquot, add_zero, ← he (j + 1)]
theorem heckeBetaPrime_eq_chainSum {p : ℕ} (hp : p ≠ 0) {d : ℤ}
    (hd : ¬(p : ℤ) ^ 2 ∣ d) (k : ℕ) (b : ℤ → ZMod 2) :
    heckeBetaPrime p k b d = chainSum (chainBoundary p d) k (chainSample p d b) := by
  induction k using Nat.strong_induction_on generalizing b with
  | h k ih =>
      rcases k with _ | _ | k
      · simp [heckeBetaPrime, chainSum, chainSample]
      · have h := congrFun (chainSample_step hp hd b) 0
        simpa [heckeBetaPrime, chainSample, chainSum, chainStep, add_comm] using h
      · change heckeBetaPrime p (k + 1) (heckeModTwoCoeff p b) d + heckeBetaPrime p k b d = _
        rw [ih (k + 1) (by omega), ih k (by omega), chainSample_step hp hd, chainSum_step]
        have h : (2 : ZMod 2) = 0 := by decide
        ring_nf
        simp [h]
theorem heckeBetaPrime_apply {p : ℕ} (hp : p ≠ 0) {d : ℤ} (hd : ¬(p : ℤ) ^ 2 ∣ d)
    (k : ℕ) (b : ℤ → ZMod 2) :
    heckeBetaPrime p k b d = ∑ j ∈ range (k + 1),
      (if (p : ℤ) ∣ d then (0 : ZMod 2) else 1) ^ (k - j) * b (d * (p : ℤ) ^ (2 * j)) := by
  rw [heckeBetaPrime_eq_chainSum hp hd, chainSum_eq_sum]
  rfl
theorem coprime_pow_left_iff_nonzero {p d e : ℕ} (he : e ≠ 0) :
    (p ^ e).Coprime d ↔ p.Coprime d :=
  ⟨fun h ↦ h.coprime_dvd_left (dvd_pow_self p he), fun h ↦ h.pow_left e⟩
theorem heckeBetaPrime_apply_divisors {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : ¬p ^ 2 ∣ d)
    (k : ℕ) (b : ℤ → ZMod 2) :
    heckeBetaPrime p k b d = ∑ u ∈ (p ^ k).divisors,
      if (p ^ k / u).Coprime d then b ((d : ℤ) * (u : ℤ) ^ 2) else 0 := by
  have hd' : ¬(p : ℤ) ^ 2 ∣ (d : ℤ) := by exact_mod_cast hd
  rw [heckeBetaPrime_apply hp.ne_zero hd', Nat.sum_divisors_prime_pow hp]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  have hmul : p ^ k = p ^ (k - j) * p ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
  have hdiv : p ^ k / p ^ j = p ^ (k - j) := by
    conv_lhs => rw [hmul]
    exact Nat.mul_div_cancel _ (pow_pos hp.pos _)
  have hcast : ((p : ℤ) ∣ (d : ℤ)) ↔ p ∣ d := by exact_mod_cast Iff.rfl
  rw [hdiv, Nat.cast_pow, ← pow_mul, Nat.mul_comm j 2]
  simp only [hcast]
  by_cases he : k - j = 0
  · simp [he]
  · simp only [coprime_pow_left_iff_nonzero he, hp.coprime_iff_not_dvd]
    by_cases h : p ∣ d <;> simp [he, h]
end NewmanParity
end P46

section P47
open Finset
namespace NewmanParity
def heckePrimePowerIndex (e : ℕ → ℕ) (ps : List ℕ) : ℕ := (ps.map fun p ↦ p ^ e p).prod
def heckeBetaProduct (e : ℕ → ℕ) : List ℕ → (ℤ → ZMod 2) → (ℤ → ZMod 2)
  | [], b => b
  | p :: ps, b => heckeBetaPrime p (e p) (heckeBetaProduct e ps b)
theorem coprime_heckePrimePowerIndex (e : ℕ → ℕ) {p : ℕ} (hp : p.Prime)
    {ps : List ℕ} (hp' : p ∉ ps) (hps : ∀ q ∈ ps, Nat.Prime q) :
    p.Coprime (heckePrimePowerIndex e ps) := by
  induction ps with
  | nil => simp [heckePrimePowerIndex]
  | cons q qs ih =>
      have hpq : p ≠ q := fun h ↦ hp' (List.mem_cons.mpr (Or.inl h))
      have hq : q.Prime := hps q List.mem_cons_self
      change p.Coprime (q ^ e q * heckePrimePowerIndex e qs)
      refine Nat.coprime_mul_iff_right.mpr ⟨((Nat.coprime_primes hp hq).mpr hpq).pow_right _, ?_⟩
      exact ih (fun h ↦ hp' (List.mem_cons_of_mem _ h)) (fun q h ↦ hps q (List.mem_cons_of_mem _ h))
theorem sum_divisors_product {a b : ℕ} (hc : a.Coprime b) (f : ℕ → ZMod 2) :
    ∑ u ∈ (a * b).divisors, f u = ∑ v ∈ a.divisors, ∑ w ∈ b.divisors, f (v * w) := by
  rw [hc.divisors_mul, sum_map]
  change (∑ t ∈ (a.divisors ×ˢ b.divisors).attach, f (t.val.1 * t.val.2)) = _
  rw [sum_attach (a.divisors ×ˢ b.divisors) (fun t ↦ f (t.1 * t.2)), sum_product]
theorem heckeBetaProduct_apply_aux (e : ℕ → ℕ) (ps : List ℕ) (hnd : ps.Nodup)
    (hps : ∀ p ∈ ps, Nat.Prime p) {d : ℕ} (hd : ∀ p ∈ ps, ¬p ^ 2 ∣ d) (b : ℤ → ZMod 2) :
    heckeBetaProduct e ps b d = ∑ u ∈ (heckePrimePowerIndex e ps).divisors,
      if (heckePrimePowerIndex e ps / u).Coprime d then b ((d : ℤ) * (u : ℤ) ^ 2) else 0 := by
  induction ps generalizing d with
  | nil => simp [heckeBetaProduct, heckePrimePowerIndex, Nat.divisors_one]
  | cons p ps ih =>
      have hp := hps p List.mem_cons_self
      obtain ⟨hp', hps'⟩ := List.nodup_cons.mp hnd
      have hprime : ∀ q ∈ ps, Nat.Prime q := fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)
      let N := heckePrimePowerIndex e ps
      have hcop : (p ^ e p).Coprime N := (coprime_heckePrimePowerIndex e hp hp' hprime).pow_left _
      change heckeBetaPrime p (e p) (heckeBetaProduct e ps b) d = ∑ u ∈ (p ^ e p * N).divisors,
        if (p ^ e p * N / u).Coprime d then b ((d : ℤ) * (u : ℤ) ^ 2) else 0
      rw [heckeBetaPrime_apply_divisors hp (hd p List.mem_cons_self), sum_divisors_product hcop]
      refine sum_congr rfl fun u hu ↦ ?_
      have hup : u ∣ p ^ e p := (Nat.mem_divisors.mp hu).1
      have htail (q : ℕ) (hq : q ∈ ps) : ¬q ^ 2 ∣ d * u ^ 2 := by
        have hpq : q ≠ p := fun h ↦ hp' (h ▸ hq)
        have hc := ((Nat.coprime_pow_primes 2 (e p) (hprime q hq) hp hpq).coprime_dvd_right
          hup).pow_right 2
        exact fun h ↦ hd q (List.mem_cons_of_mem _ hq) (hc.dvd_of_dvd_mul_right h)
      rw [show (d : ℤ) * (u : ℤ) ^ 2 = ((d * u ^ 2 : ℕ) : ℤ) by push_cast; rfl,
        ih hps' hprime htail]
      by_cases hcu : (p ^ e p / u).Coprime d
      · simp only [if_pos hcu]
        refine sum_congr rfl fun v hv ↦ ?_
        have hvN : v ∣ N := (Nat.mem_divisors.mp hv).1
        have hvco : (N / v).Coprime (u ^ 2) :=
          (hcop.symm.coprime_dvd_left (Nat.div_dvd_of_dvd hvN) |>.coprime_dvd_right hup).pow_right 2
        have hleft : (N / v).Coprime (d * u ^ 2) ↔ (N / v).Coprime d := by
          rw [Nat.coprime_mul_iff_right]
          exact and_iff_left hvco
        have hright : (p ^ e p * N / (u * v)).Coprime d ↔ (N / v).Coprime d := by
          rw [← Nat.div_mul_div_comm hup hvN, Nat.coprime_mul_iff_left]
          exact and_iff_right hcu
        have hexp : ((d * u ^ 2 : ℕ) : ℤ) * (v : ℤ) ^ 2 = (d : ℤ) * ((u * v : ℕ) : ℤ) ^ 2 := by
          push_cast
          ring
        change (if (N / v).Coprime (d * u ^ 2) then b _ else 0) =
          (if (p ^ e p * N / (u * v)).Coprime d then b _ else 0)
        simp only [hleft, hright, hexp]
      · simp only [if_neg hcu]
        symm
        refine sum_eq_zero fun v hv ↦ ?_
        have hvN : v ∣ N := (Nat.mem_divisors.mp hv).1
        simp only [← Nat.div_mul_div_comm hup hvN, Nat.coprime_mul_iff_left, hcu, false_and,
          ite_false]
theorem heckeBetaProduct_apply (e : ℕ → ℕ) (ps : List ℕ) (hnd : ps.Nodup)
    (hps : ∀ p ∈ ps, Nat.Prime p) {d : ℕ} (hd : Squarefree d) (b : ℤ → ZMod 2) :
    heckeBetaProduct e ps b d = ∑ u ∈ (heckePrimePowerIndex e ps).divisors,
      if (heckePrimePowerIndex e ps / u).Coprime d then b ((d : ℤ) * (u : ℤ) ^ 2) else 0 := by
  apply heckeBetaProduct_apply_aux e ps hnd hps _ b
  intro p hp
  simpa only [pow_two] using (Nat.squarefree_iff_prime_squarefree.mp hd) p (hps p hp)
def heckeBeta (m : ℕ) (b : ℤ → ZMod 2) : ℤ → ZMod 2 :=
  heckeBetaProduct m.factorization (m.primeFactors.sort (· ≤ ·)) b
theorem heckePrimePowerIndex_sort {m : ℕ} (hm : m ≠ 0) :
    heckePrimePowerIndex m.factorization (m.primeFactors.sort (· ≤ ·)) = m := by
  unfold heckePrimePowerIndex
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  exact (Nat.prod_primeFactors_pow_factorization hm).symm
theorem heckeBeta_apply {m d : ℕ} (hm : m ≠ 0) (hd : Squarefree d) (b : ℤ → ZMod 2) :
    heckeBeta m b d = ∑ u ∈ m.divisors,
      if (m / u).Coprime d then b ((d : ℤ) * (u : ℤ) ^ 2) else 0 := by
  have hp : ∀ p ∈ m.primeFactors.sort (· ≤ ·), Nat.Prime p :=
    fun p hp ↦ Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).mp hp)
  rw [heckeBeta, heckeBetaProduct_apply _ _ (m.primeFactors.sort_nodup _) hp hd,
    heckePrimePowerIndex_sort hm]
end NewmanParity
end P47

section P48
namespace NewmanParity
def signedHeckeCoeff {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime]
    (b : ℤ → R) (d : ℤ) : R :=
  b (d * (p : ℤ) ^ 2) + (legendreSym p (-d) : R) * b d +
    (p : R) * coeffAtQuotient b d ((p : ℤ) ^ 2)
def signedHeckePrimePower {R : Type*} [Ring R] (p : ℕ) [Fact p.Prime] :
    ℕ → (ℤ → R) → (ℤ → R)
  | 0, b => b
  | 1, b => signedHeckeCoeff p b
  | k + 2, b => signedHeckeCoeff p (signedHeckePrimePower p (k + 1) b) -
    (p : R) • signedHeckePrimePower p k b
def signedHeckeProduct {R : Type*} [Ring R] (e : ℕ → ℕ) :
    (ps : List ℕ) → (∀ p ∈ ps, p.Prime) → (ℤ → R) → (ℤ → R)
  | [], _, b => b
  | p :: ps, hp, b =>
    letI : Fact p.Prime := ⟨hp p List.mem_cons_self⟩
    signedHeckePrimePower p (e p) (signedHeckeProduct e ps
      (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) b)
theorem map_signedHeckeCoeff {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (p : ℕ) [Fact p.Prime] (b : ℤ → R) (d : ℤ) :
    f (signedHeckeCoeff p b d) = signedHeckeCoeff p (fun x ↦ f (b x)) d := by
  unfold signedHeckeCoeff coeffAtQuotient
  simp only [map_add, map_mul, map_intCast, map_natCast]
  split_ifs <;> simp
theorem map_signedHeckePrimePower {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (p : ℕ) [Fact p.Prime] (k : ℕ) (b : ℤ → R) (d : ℤ) :
    f (signedHeckePrimePower p k b d) = signedHeckePrimePower p k (fun x ↦ f (b x)) d := by
  induction k using Nat.strong_induction_on generalizing d with
  | h k ih =>
      rcases k with _ | _ | k
      · rfl
      · exact map_signedHeckeCoeff f p b d
      · simp only [signedHeckePrimePower, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          map_sub, map_mul, map_natCast, map_signedHeckeCoeff]
        rw [show (fun x ↦ f (signedHeckePrimePower p (k + 1) b x)) =
            signedHeckePrimePower p (k + 1) (fun x ↦ f (b x)) from funext (by
              intro x
              exact ih (k + 1) (by omega) x), ih k (by omega)]
theorem map_signedHeckeProduct {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (e : ℕ → ℕ) (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (b : ℤ → R) (d : ℤ) :
    f (signedHeckeProduct e ps hp b d) = signedHeckeProduct e ps hp (fun x ↦ f (b x)) d := by
  induction ps generalizing d with
  | nil => rfl
  | cons p ps ih =>
      letI : Fact p.Prime := ⟨hp p List.mem_cons_self⟩
      simp only [signedHeckeProduct, map_signedHeckePrimePower]
      exact congrArg (fun a ↦ signedHeckePrimePower p (e p) a d) (funext (by
        intro x
        exact ih _ x))
theorem signedHeckeCoeff_zmod_two (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (b : ℤ → ZMod 2) (d : ℤ) : signedHeckeCoeff p b d = heckeModTwoCoeff p b d := by
  unfold signedHeckeCoeff heckeModTwoCoeff
  simp only [cast_legendreSym_zmod_two, dvd_neg, hp.natCast_zmod_two, one_mul]
  split_ifs <;> simp
theorem heckeModTwoCoeff_add' (p : ℕ) (a b : ℤ → ZMod 2) :
    heckeModTwoCoeff p (a + b) = heckeModTwoCoeff p a + heckeModTwoCoeff p b := by
  funext j
  simp only [heckeModTwoCoeff, coeffAtQuotient, Pi.add_apply]
  split_ifs <;> abel
theorem heckeModTwoCoeff_betaPrime_comm (p k : ℕ) (b : ℤ → ZMod 2) :
    heckeModTwoCoeff p (heckeBetaPrime p k b) = heckeBetaPrime p k (heckeModTwoCoeff p b) := by
  induction k using Nat.strong_induction_on generalizing b with
  | h k ih =>
      rcases k with _ | _ | k
      · rfl
      · rfl
      · change heckeModTwoCoeff p (heckeBetaPrime p (k + 1) (heckeModTwoCoeff p b) +
          heckeBetaPrime p k b) = _
        rw [heckeModTwoCoeff_add', ih (k + 1) (by omega), ih k (by omega)]
        rfl
theorem signedHeckePrimePower_zmod_two (p : ℕ) [Fact p.Prime] (hp : Odd p)
    (k : ℕ) (b : ℤ → ZMod 2) : signedHeckePrimePower p k b = heckeBetaPrime p k b := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      rcases k with _ | _ | k
      · rfl
      · exact funext (signedHeckeCoeff_zmod_two p hp b)
      · rw [signedHeckePrimePower, ih (k + 1) (by omega), ih k (by omega)]
        rw [show signedHeckeCoeff p (heckeBetaPrime p (k + 1) b) =
            heckeModTwoCoeff p (heckeBetaPrime p (k + 1) b) from
          funext (signedHeckeCoeff_zmod_two p hp _), heckeModTwoCoeff_betaPrime_comm]
        funext d
        change _ - (p : ZMod 2) * _ = _
        rw [hp.natCast_zmod_two, one_mul, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
        rfl
theorem signedHeckeProduct_zmod_two (e : ℕ → ℕ) (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (ho : ∀ p ∈ ps, Odd p) (b : ℤ → ZMod 2) :
    signedHeckeProduct e ps hp b = heckeBetaProduct e ps b := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      letI : Fact p.Prime := ⟨hp p List.mem_cons_self⟩
      rw [signedHeckeProduct, heckeBetaProduct, signedHeckePrimePower_zmod_two p
        (ho p List.mem_cons_self), ih]
      exact fun q hq ↦ ho q (List.mem_cons_of_mem _ hq)
theorem signedHeckePrimePower_eq_of_faberRecurrence {R : Type*} [Ring R] (p : ℕ)
    [Fact p.Prime] (F : ℕ → ℤ → R)
    (hrec : ∀ m, signedHeckeCoeff p (F m) = F (m * p) +
      if p ∣ m then (p : R) • F (m / p) else 0)
    (m : ℕ) (hm : ¬p ∣ m) (k : ℕ) :
    signedHeckePrimePower p k (F m) = F (m * p ^ k) := by
  have hp : p.Prime := Fact.out
  induction k using Nat.strong_induction_on with
  | h k ih =>
      rcases k with _ | _ | k
      · simp [signedHeckePrimePower]
      · simp [signedHeckePrimePower, hrec, hm]
      · have he : m * p ^ (k + 1) = m * p ^ k * p := by rw [pow_succ, mul_assoc]
        have hdiv : p ∣ m * p ^ (k + 1) := he ▸ dvd_mul_left p _
        have hq : (m * p ^ (k + 1)) / p = m * p ^ k := by
          rw [he, Nat.mul_div_cancel _ hp.pos]
        rw [signedHeckePrimePower, ih (k + 1) (by omega), ih k (by omega), hrec,
          if_pos hdiv, hq, add_sub_cancel_right, pow_succ p (k + 1), mul_assoc]
theorem not_dvd_heckePrimePowerIndex (e : ℕ → ℕ) {p : ℕ} (hp : p.Prime)
    (ps : List ℕ) (hps : ∀ q ∈ ps, q.Prime) (hnot : p ∉ ps) :
    ¬ p ∣ heckePrimePowerIndex e ps := by
  induction ps with
  | nil => simpa [heckePrimePowerIndex] using hp.not_dvd_one
  | cons q qs ih =>
      change ¬ p ∣ q ^ e q * heckePrimePowerIndex e qs
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · have he := hp.dvd_of_dvd_pow h
        have hq := hps q List.mem_cons_self
        exact hnot (List.mem_cons.mpr (.inl ((Nat.dvd_prime hq).mp he |>.resolve_left hp.ne_one)))
      · exact ih (fun r hr ↦ hps r (List.mem_cons_of_mem _ hr))
          (fun hq ↦ hnot (List.mem_cons_of_mem _ hq)) h
theorem signedHeckeProduct_eq_of_faberRecurrence {R : Type*} [Ring R]
    (F : ℕ → ℤ → R) (e : ℕ → ℕ) (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) (hn : ps.Nodup)
    (hrec : ∀ p (h : p ∈ ps), letI : Fact p.Prime := ⟨hp p h⟩
      ∀ m, signedHeckeCoeff p (F m) = F (m * p) +
        if p ∣ m then (p : R) • F (m / p) else 0) :
    signedHeckeProduct e ps hp (F 1) = F (heckePrimePowerIndex e ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨hp', hnd⟩ := List.nodup_cons.mp hn
      letI : Fact p.Prime := ⟨hp p List.mem_cons_self⟩
      rw [signedHeckeProduct, ih _ hnd (fun q hq ↦ hrec q (List.mem_cons_of_mem _ hq)),
        signedHeckePrimePower_eq_of_faberRecurrence p F (hrec p List.mem_cons_self) _
          (not_dvd_heckePrimePowerIndex e Fact.out ps
            (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) hp')]
      simp [heckePrimePowerIndex, mul_comm]
end NewmanParity
end P48

section P49
open scoped BigOperators
namespace NewmanParity
noncomputable def levelSixFaberTraceFunction (c : ℂ) (m : ℕ) (d : ℤ) : ℂ :=
  if h : 0 < d.toNat ∧ d.toNat ≡ 23 [MOD 24] then c * levelSixFaberWeightedTrace h.1 m else 0
theorem levelSixFaberTraceFunction_natCast {d : ℕ} (hd : 0 < d) (hD : d ≡ 23 [MOD 24])
    (c : ℂ) (m : ℕ) : levelSixFaberTraceFunction c m d = c * levelSixFaberWeightedTrace hd m := by
  simp [levelSixFaberTraceFunction, hd, hD]
theorem split_mul_sq_iff {d p : ℕ} (hc : p.Coprime 6) :
    d * p ^ 2 ≡ 23 [MOD 24] ↔ d ≡ 23 [MOD 24] := by
  have hm := (Nat.mod_modEq p 24).of_dvd (show 6 ∣ 24 by decide)
  have hp : (p % 24).Coprime 6 := by
    rwa [Nat.coprime_iff_gcd_eq_one, hm.gcd_eq]
  have hs : ∀ x : ZMod 24, x.val.Coprime 6 → x ^ 2 = 1 := by decide
  have h := hs (p : ZMod 24) (by simpa only [ZMod.val_natCast] using hp)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_pow, h, mul_one,
    ZMod.natCast_eq_natCast_iff]
theorem split_div_sq_iff {d p : ℕ} (hc : p.Coprime 6) (h : p ^ 2 ∣ d) :
    d / p ^ 2 ≡ 23 [MOD 24] ↔ d ≡ 23 [MOD 24] := by
  rw [← split_mul_sq_iff (d := d / p ^ 2) hc, Nat.div_mul_cancel h]
theorem signedHeckeCoeff_levelSixFaberTraceFunction (p : ℕ) [Fact p.Prime]
    (hc : p.Coprime 6) (c : ℂ) (m : ℕ) :
    signedHeckeCoeff p (levelSixFaberTraceFunction c m) =
      levelSixFaberTraceFunction c (m * p) +
        if p ∣ m then (p : ℂ) • levelSixFaberTraceFunction c (m / p) else 0 := by
  have hp : p.Prime := Fact.out
  funext d
  rw [Pi.add_apply, signedHeckeCoeff, coeffAtQuotient, ite_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply]
  obtain hd | hd := le_or_gt d 0
  · have hm : d * (p : ℤ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd (sq_nonneg _)
    have hq : d / (p : ℤ) ^ 2 ≤ 0 := by
      have hs : 0 < (p : ℤ) ^ 2 := pow_pos (by exact_mod_cast hp.pos) _
      by_contra! hn
      exact hd.not_gt ((mul_pos hn hs).trans_le (Int.ediv_mul_le _ hs.ne'))
    simp only [levelSixFaberTraceFunction, Int.toNat_of_nonpos hd, Int.toNat_of_nonpos hm,
      Int.toNat_of_nonpos hq, lt_self_iff_false, false_and, dite_false, ite_self, mul_zero,
      add_zero]
  · lift d to ℕ using hd.le
    have hd' : 0 < d := by exact_mod_cast hd
    have hu : (d : ℤ) * (p : ℤ) ^ 2 = ((d * p ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    have hdiv : ((p : ℤ) ^ 2 ∣ (d : ℤ)) ↔ p ^ 2 ∣ d := by exact_mod_cast Iff.rfl
    have hquot : (d : ℤ) / (p : ℤ) ^ 2 = ((d / p ^ 2 : ℕ) : ℤ) := by push_cast; rfl
    simp only [hu, hdiv, hquot]
    by_cases hD : d ≡ 23 [MOD 24]
    · have hU := (split_mul_sq_iff hc).mpr hD
      rw [levelSixFaberTraceFunction_natCast (Nat.mul_pos hd' (pow_pos hp.pos 2)) hU,
        levelSixFaberTraceFunction_natCast hd' hD, levelSixFaberTraceFunction_natCast hd' hD]
      have hrec := congrArg (fun x : ℂ ↦ c * x) (levelSixFaberWeightedTrace_prime
        (m := m) hd' hD hc).symm
      by_cases hl : p ^ 2 ∣ d
      · have hL := (split_div_sq_iff hc hl).mpr hD
        rw [if_pos hl,
          levelSixFaberTraceFunction_natCast (levelSixHeckeLowerDiscriminant_pos hd' hp.pos hl) hL]
        rw [dif_pos hl] at hrec
        by_cases hpm : p ∣ m
        · simp only [if_pos hpm,
            levelSixFaberTraceFunction_natCast hd' hD] at *
          linear_combination hrec
        · simp only [if_neg hpm, add_zero] at *
          linear_combination hrec
      · rw [if_neg hl, mul_zero, add_zero] at *
        rw [dif_neg hl] at hrec
        by_cases hpm : p ∣ m
        · simp only [if_pos hpm,
            levelSixFaberTraceFunction_natCast hd' hD, add_zero] at *
          linear_combination hrec
        · simp only [if_neg hpm, add_zero] at *
          linear_combination hrec
    · have hU : ¬ d * p ^ 2 ≡ 23 [MOD 24] := fun h ↦ hD ((split_mul_sq_iff hc).mp h)
      simp only [levelSixFaberTraceFunction, Int.toNat_natCast, hD, hU, and_false, dite_false,
        mul_zero, zero_add]
      by_cases hl : p ^ 2 ∣ d
      · have hL : ¬ d / p ^ 2 ≡ 23 [MOD 24] := fun h ↦ hD ((split_div_sq_iff hc hl).mp h)
        simp only [hl, hL, and_false, dite_false, mul_zero, ite_self]
      · simp only [hl, ite_false, mul_zero, ite_self]
theorem primes_in_sorted_factors (m : ℕ) :
    ∀ _p ∈ m.primeFactors.sort (· ≤ ·), _p.Prime :=
  fun _p hp ↦ Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).mp hp)
theorem signedHeckeProduct_levelSixFaberTraceFunction {m : ℕ} (hm : m ≠ 0)
    (hc : m.Coprime 6) (c : ℂ) :
    signedHeckeProduct m.factorization (m.primeFactors.sort (· ≤ ·))
      (primes_in_sorted_factors m) (levelSixFaberTraceFunction c 1) =
        levelSixFaberTraceFunction c m := by
  rw [signedHeckeProduct_eq_of_faberRecurrence _ _ _ _ (m.primeFactors.sort_nodup _) (fun p hp ↦ by
      let : Fact p.Prime := ⟨primes_in_sorted_factors m p hp⟩
      exact signedHeckeCoeff_levelSixFaberTraceFunction p
        (hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort _).mp hp))) c),
    heckePrimePowerIndex_sort hm]
theorem levelSixFaberWeightedTrace_eq_sum_of_split {d : ℕ} (hd : 0 < d)
    (hD : d ≡ 23 [MOD 24]) (n : ℕ) :
    letI : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
    letI : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
    levelSixFaberWeightedTrace hd n =
      ∑ Q : LevelSixCMOrbit hd, (levelSixFaber ℂ n).eval (levelSixCMOrbitJ hd Q) := by
  unfold levelSixFaberWeightedTrace levelSixWeightedTrace
  apply Finset.sum_congr rfl
  intro Q _
  have hS : levelSixCMOrbitStabilizerCard hd Q = 1 := by
    refine Quotient.inductionOn Q ?_
    intro R
    exact card_levelSixCMStabilizer_split hd hD R
  rw [hS, Nat.cast_one, div_one]
end NewmanParity
end P49

namespace NewmanParity
open UpperHalfPlane Nat

def canonSet (d : ℕ) (x : ℂ) : Prop :=
  ∃ (a b c : ℤ) (z : ℍ), 0 < a ∧ 6 ∣ a ∧ b^2 - 4*a*c = -(d : ℤ) ∧
    (a : ℂ) * (z : ℂ)^2 + (b : ℂ) * (z : ℂ) + (c : ℂ) = 0 ∧
    x = levelSixAnalyticJ z

theorem range_cm {d : ℕ} (hd : 0 < d) (x : ℂ) :
    x ∈ Set.range (levelSixCMOrbitJ hd) ↔ canonSet d x := by
  constructor
  · rintro ⟨Q,rfl⟩
    refine Quotient.inductionOn Q ?_
    intro R
    exact ⟨R.a,R.b,R.c,R.point hd,R.a_pos,R.level,R.disc,R.point_quadratic hd,rfl⟩
  · rintro ⟨a,b,c,z,ha,hl,hdc,hz,rfl⟩
    let Q : LevelSixCMForm d := ⟨⟨a,b,c,ha,hdc⟩,hl⟩
    have h : z = Q.point hd := Q.toPositiveCMForm.eq_point_of_quadratic hd z hz
    exact ⟨Quotient.mk (levelSixCMOrbitRel hd) Q, congrArg levelSixAnalyticJ h.symm⟩

theorem j_inj {d : ℕ} (hd : 0 < d) : Function.Injective (levelSixCMOrbitJ hd) := by
  intro Q R
  refine Quotient.inductionOn₂ Q R ?_
  intro A B h
  exact Quotient.sound ((levelSixCMOrbitRel_iff hd A B).mpr
    ((levelSixAnalyticJ_eq_iff_projective _ _).mp h.symm))

theorem trace_image {d : ℕ} (hd : 0 < d) (S : Finset ℂ)
    (hS : ∀ x, x ∈ S ↔ canonSet d x) (f : ℂ → ℂ) :
    letI : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
    letI : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
    ∑ x ∈ S, f x = ∑ Q : LevelSixCMOrbit hd, f (levelSixCMOrbitJ hd Q) := by
  classical
  letI : Finite (LevelSixCMOrbit hd) := finite_levelSixCMOrbit hd
  letI : Fintype (LevelSixCMOrbit hd) := Fintype.ofFinite _
  symm
  apply Finset.sum_bij (fun Q _ => levelSixCMOrbitJ hd Q)
  · intro Q _
    exact (hS _).mpr ((range_cm hd _).mp ⟨Q,rfl⟩)
  · exact fun _ _ _ _ h => j_inj hd h
  · intro x hx
    obtain ⟨Q,hQ⟩ := (range_cm hd _).mpr ((hS _).mp hx)
    exact ⟨Q,Finset.mem_univ _,hQ⟩
  · intros; rfl

open PowerSeries
theorem levelSixFaber_one : levelSixFaber ℂ 1 = Polynomial.X := by
  rw [levelSixFaber, show (1 : ℕ) = 0 + 1 from rfl,
    faberPolynomial_succ _ (constantCoeff_levelSixRegular ℂ),
    faberPolynomial_zero _ (constantCoeff_levelSixRegular ℂ)]
  simp
  rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
  simp

theorem good (S : ℕ → Finset ℂ)
    (hS : ∀ d : ℕ, d % 24 = 23 → (∀ x, x ∈ S d ↔ canonSet d x) ∧
    ∃ k : ℤ, (∑ x ∈ S d, x) = (k : ℂ) ∧
      (k : ZMod 2) = (partitionNumber ((d+1)/24) : ZMod 2))
    (D : ℕ) (hd : 1 < D) (hsq : Squarefree D) (hD : D % 24 = 23)
    (m : ℕ) (hm : 0 < m) (hc : m.Coprime 6) :
    ∃ k : ℤ,
      (∑ x ∈ S D, (faberSeries (levelSixRegular ℂ) x).coeff m) = (k : ℂ) ∧
      (k : ZMod 2) = ∑ u ∈ m.divisors, if (m/u).Coprime D then
        (partitionNumber ((D*u^2+1)/24) : ZMod 2) else 0 := by
  classical
  have lifts (d : ℤ) : ∃ k : ℤ, (k : ℂ) = levelSixFaberTraceFunction 1 1 d ∧
      (0 < d.toNat ∧ d.toNat % 24 = 23 →
        (k : ZMod 2) = (partitionNumber ((d.toNat+1)/24) : ZMod 2)) := by
    by_cases h : 0 < d.toNat ∧ d.toNat ≡ 23 [MOD 24]
    · have e : d.toNat % 24 = 23 := by simpa [Nat.ModEq] using h.2
      obtain ⟨hs,k,hk,hk'⟩ := hS d.toNat e
      refine ⟨k,?_, fun _ => hk'⟩
      rw [levelSixFaberTraceFunction, dif_pos h, one_mul,
        levelSixFaberWeightedTrace_eq_sum_of_split h.1 h.2, levelSixFaber_one, ← hk]
      simpa only [id_eq,Polynomial.eval_X] using trace_image h.1 _ hs id
    · refine ⟨0,by rw [levelSixFaberTraceFunction,dif_neg h,Int.cast_zero],fun w => ?_⟩
      exact (h ⟨w.1, by simpa [Nat.ModEq] using w.2⟩).elim
  choose b hb hb' using lifts
  let ps := m.primeFactors.sort (· ≤ ·)
  refine ⟨signedHeckeProduct m.factorization ps (primes_in_sorted_factors m) b D,?_,?_⟩
  · have h0 : 0 < D := by omega
    have hr : D ≡ 23 [MOD 24] := by simpa [Nat.ModEq] using hD
    change _ = Int.castRingHom ℂ (signedHeckeProduct _ _ _ _ _)
    rw [map_signedHeckeProduct, show (fun x => Int.castRingHom ℂ (b x)) =
      levelSixFaberTraceFunction 1 1 from funext hb,
      signedHeckeProduct_levelSixFaberTraceFunction hm.ne' hc,
      levelSixFaberTraceFunction_natCast h0 hr, one_mul,
      levelSixFaberWeightedTrace_eq_sum_of_split h0 hr]
    simp_rw [coeff_faberSeries _ (constantCoeff_levelSixRegular ℂ)]
    exact trace_image h0 _ (hS D hD).1 (levelSixFaber ℂ m).eval
  · have ho : ∀ p ∈ ps, Odd p := by
      intro p hp
      have hp6 := hc.coprime_dvd_left (Nat.dvd_of_mem_primeFactors ((Finset.mem_sort _).mp hp))
      exact Nat.coprime_two_left.mp (hp6.coprime_dvd_right (by decide : 2 ∣ 6)).symm
    change Int.castRingHom (ZMod 2) (signedHeckeProduct _ _ _ _ _) = _
    rw [map_signedHeckeProduct, signedHeckeProduct_zmod_two _ _ _ ho,
      ← heckeBeta, heckeBeta_apply hm.ne' hsq]
    apply Finset.sum_congr rfl
    intro u hu
    have hu6 := hc.coprime_dvd_left (Nat.mem_divisors.mp hu).1
    have hu0 := Nat.pos_of_mem_divisors hu
    have hr : D*u^2 ≡ 23 [MOD 24] :=
      levelSix_split_mul_sq (by simpa [Nat.ModEq] using hD) hu6
    have hh := hb' ((D*u^2 : ℕ) : ℤ) (by
      rw [Int.toNat_natCast]
      exact ⟨by positivity,by simpa [Nat.ModEq] using hr⟩)
    rw [Int.toNat_natCast] at hh
    rw [show (D : ℤ) * (u : ℤ)^2 = ((D*u^2 : ℕ) : ℤ) by push_cast; rfl]
    exact if_congr Iff.rfl hh rfl
end NewmanParity

theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R3_H1_R1.H2 := NewmanParity.good
