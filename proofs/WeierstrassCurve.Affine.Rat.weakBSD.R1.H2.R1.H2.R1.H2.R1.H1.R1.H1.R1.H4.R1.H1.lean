import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]     (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), 0 < E.Δ → (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →     ∃ a : ℕ, meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = (a : WithTop ℤ)

namespace OMA.BSDOrderAux

open ArithmeticFunction

lemma localEulerFactor_isMultiplicative (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) : (W.localEulerFactor R).IsMultiplicative := by
  have hc : PowerSeries.constantCoeff (W.localPowerSeries R) = 1 := by
    simp [WeierstrassCurve.localPowerSeries]
  unfold WeierstrassCurve.localEulerFactor
  by_cases hq : IsPrimePow (Nat.card (IsLocalRing.ResidueField R))
  · exact isMultiplicative_ofPowerSeries_of_isPrimePow _ hq _ hc
  · have h1 : ¬ 1 < Nat.card (IsLocalRing.ResidueField R) := by
      intro h1
      apply hq
      haveI : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by omega)
      letI := Fintype.ofFinite (IsLocalRing.ResidueField R)
      rw [Nat.card_eq_fintype_card]
      exact Fintype.isPrimePow_card_of_field
    simpa [ofPowerSeries, h1, hc] using (isMultiplicative_one (R := ℤ))

lemma LFunction_one (E : WeierstrassCurve ℚ) : E.LFunction 1 = 1 := by
  have h : (E.LFunction).IsMultiplicative := by
    unfold WeierstrassCurve.LFunction
    refine isMultiplicative_eulerProduct _ (fun _ => ?_)
    exact localEulerFactor_isMultiplicative _ _
  exact h.1

lemma coeff_one_eq_zero_of_hasSum_zero (a : ℕ → ℂ)
    (h : ∀ s : ℂ, 2 < s.re → HasSum (fun n : ℕ => a n / (n : ℂ) ^ s) 0) : a 1 = 0 := by
  have hterm : ∀ s : ℂ, 2 < s.re → HasSum (LSeries.term a s) 0 := by
    intro s hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    rw [show LSeries.term a s = fun n : ℕ => a n / (n : ℂ) ^ s from
      funext (LSeries.term_of_ne_zero' hs0 a)]
    exact h s hs
  have hsm : LSeriesSummable a (3 : ℂ) := (hterm 3 (by norm_num)).summable
  have hlt := hsm.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  refine (((LSeries_eventually_eq_zero_iff' (f := a)).mp ?_).resolve_right hlt.ne) 1 one_ne_zero
  filter_upwards [Filter.eventually_gt_atTop (2 : ℝ)] with x hx
  exact (hterm x (by simpa using hx)).tsum_eq

end OMA.BSDOrderAux

open OMA.BSDOrderAux

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro E _ N _ f _ hcoef
  have hd := CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f
  have han : ∀ z, AnalyticAt ℂ (ModularForm.L (two_pos : (0 : ℤ) < 2) f) z :=
    fun z => hd.analyticAt z
  have hne : analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ ⊤ := by
    intro htop
    have hzero : ModularForm.L (two_pos : (0 : ℤ) < 2) f = 0 :=
      (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (1 : ℂ) han).mp htop
    have hsum : ∀ s : ℂ, 2 < s.re →
        HasSum (fun n : ℕ =>
          (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n / (n : ℂ) ^ s) 0 := by
      intro s hs
      have hs' : ((2 : ℤ) : ℝ) / 2 + 1 < s.re := by
        push_cast
        linarith
      have h := CuspForm.hasSum_L (two_pos : (0 : ℤ) < 2) f hs'
      simpa only [hzero, Pi.zero_apply, mul_zero, CongruenceSubgroup.strictWidthInfty_Gamma0] using h
    have h1 := coeff_one_eq_zero_of_hasSum_zero
      (fun n : ℕ => (UpperHalfPlane.qExpansion (1 : ℝ) f).coeff n) hsum
    have h2 := (hcoef 1 le_rfl).symm.trans h1
    simp [LFunction_one] at h2
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  refine ⟨m, ?_⟩
  rw [(han 1).meromorphicOrderAt_eq, ← hm]
  all_goals first
    | rfl
    | simp
