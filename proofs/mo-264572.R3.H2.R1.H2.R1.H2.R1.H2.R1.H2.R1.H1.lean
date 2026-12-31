import OMAReductions.R_mo_264572_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_264572_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open Filter OAI OAI.PiExponent
open PiNormality.RestrictedComparison
open OAI.PiExponent.AdmissibleMatrixInterpolation OAI.PiExponent.AdmissibleBlowupGeometry

theorem weight_eq_monomialWeight {m : ℕ} (w : Fin (m + 1) → ℝ) (e : Fin (m + 1) →₀ ℕ) :
    Finsupp.weight w e = PiExponentApprox.monomialWeight w e := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [PiExponentApprox.monomialWeight, nsmul_eq_mul]

theorem glue (hpack : ∀ D : InterpolationDatum, ∀ᶠ n : ℕ in atTop,
    Function.Surjective (packetMap D n)) : GlobalInterpolationStatement 10 := by
  classical
  intro nu hnu d L
  let D : InterpolationDatum := PiNormality.RestrictedParameters.Data.interpolationDatum d
  obtain ⟨n, hn, hnL⟩ := ((hpack D).and (eventually_ge_atTop ⌈L⌉₊)).exists
  have hrad : (1 : ℝ) ≤ ((scale D).radius : ℝ) := by exact_mod_cast (scale D).radius_pos
  have hw : ∀ i, 0 < MatrixArithmetic.logWeights (finiteDenominators d) i := by
    intro i
    rw [logWeights_eq]
    linarith [d.x_one_le (i.val + 1)]
  have hrow : ∀ i, ((D.curveJetWeights i : ℚ) : ℝ) =
      InterpolationMatrix.rowWeights (d.v0 : ℝ) (d.base.theta : ℝ)
        (MatrixArithmetic.logWeights (finiteDenominators d)) i := by
    intro i
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      change ((d.rationalWeight (i.val + 1) / d.base.theta : ℚ) : ℝ) =
        MatrixArithmetic.logWeights (finiteDenominators d) i / (d.base.theta : ℝ)
      push_cast
      rw [d.cast_rationalWeight]
      exact (congrArg (· / (d.base.theta : ℝ)) (logWeights_eq d i)).symm
  have hT : ∀ i : Fin d.m, D.curveJetWeights i.succ ≤
      ((MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℕ) : ℚ) *
        D.curveJetWeights 0 := by
    intro i
    have hθ : (0 : ℝ) < d.base.theta := d.base.theta_pos
    have hv : (0 : ℝ) < d.v0 := d.v0_pos
    have hx : (1 : ℝ) ≤ d.x (i.val + 1) := d.x_one_le _
    have hceil : d.F0 * MatrixArithmetic.logWeights (finiteDenominators d) i / d.v0 ≤
        ((MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℕ) : ℝ) :=
      Nat.le_ceil _
    rw [logWeights_eq, div_le_iff₀ hv] at hceil
    have hF : 2 / (d.base.theta : ℝ) < d.F0 := d.F0_large
    have hF2 : 2 < d.F0 * d.base.theta := by rwa [div_lt_iff₀ hθ] at hF
    have key : ((D.curveJetWeights i.succ : ℚ) : ℝ) ≤
        ((((MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℕ) : ℚ) *
          D.curveJetWeights 0 : ℚ) : ℝ) := by
      change ((d.rationalWeight (i.val + 1) / d.base.theta : ℚ) : ℝ) ≤
        ((((MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0 i : ℕ) : ℚ) *
          d.v0 : ℚ) : ℝ)
      push_cast
      rw [d.cast_rationalWeight]
      have h1 : d.x (i.val + 1) / d.base.theta ≤ d.F0 * d.x (i.val + 1) := by
        rw [div_le_iff₀ hθ]
        nlinarith
      linarith
    exact_mod_cast key
  have hcw : (fun i => ((D.curveDegreeWeights i : ℚ) : ℝ)) =
      InterpolationMatrix.columnWeights (d.w0 : ℝ)
        (MatrixArithmetic.logWeights (finiteDenominators d)) := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      change ((d.rationalWeight (i.val + 1) : ℚ) : ℝ) =
        MatrixArithmetic.logWeights (finiteDenominators d) i
      rw [d.cast_rationalWeight]
      exact (logWeights_eq d i).symm
  have hdeg : ∀ a : WeightedPolynomials D n,
      PiExponentApprox.HasWeightedDegreeLE
        (InterpolationMatrix.columnWeights (d.w0 : ℝ)
          (MatrixArithmetic.logWeights (finiteDenominators d)))
        ((((n : ℚ) * (scale D).radius : ℚ)) : ℝ) a.val := by
    intro a e he
    have hb := a.property e he
    rw [hcw] at hb
    have h2 := weight_eq_monomialWeight (m := d.m)
      (InterpolationMatrix.columnWeights (d.w0 : ℝ)
        (MatrixArithmetic.logWeights (finiteDenominators d))) e
    rw [← h2]
    push_cast
    exact hb
  refine ⟨((((n : ℚ) * (scale D).radius : ℚ)) : ℝ), ?_, ?_⟩
  · push_cast
    have h1 : L ≤ (n : ℝ) := (Nat.le_ceil L).trans (by exact_mod_cast hnL)
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  · exact FormalMatrixBridge.truncatedLogMatrix_surjective_of_formalLog_packets
      d.K d.w0 d.v0 d.base.theta (MatrixArithmetic.logWeights (finiteDenominators d))
      ((n : ℚ) * (scale D).radius) d.w0_pos hw D.curveJetWeights D.curveJetWeights_pos hrow
      (MatrixArithmetic.rationalCenters (finiteNumerators d) (finiteDenominators d))
      (MatrixArithmetic.truncationOrders (finiteDenominators d) d.F0 d.v0) hT
      (fun a : WeightedPolynomials D n => a.val) hdeg hn

end OMA.P_mo_264572_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_264572_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_264572_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.glue
