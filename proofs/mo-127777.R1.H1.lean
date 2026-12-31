import OMAReductions.R_mo_127777_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_127777_R1_H1

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries CongruenceSubgroup
open OMA.S_mo_127777 (reductions MSharp)

private lemma gamma0_one_top : CongruenceSubgroup.Gamma0 1 = ⊤ := by
  ext A
  simp [CongruenceSubgroup.Gamma0_mem, eq_iff_true_of_subsingleton]

private lemma gamma0_one_coe_eq_SL :
    (↑(CongruenceSubgroup.Gamma0 1) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
  simp [gamma0_one_top, MonoidHom.range_eq_map]

private noncomputable def seriesU : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (ArithmeticFunction.sigma 3 n : ℤ)

private noncomputable def seriesV : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (ArithmeticFunction.sigma 5 n : ℤ)

private noncomputable def seriesW : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if n = 0 then 0
    else ((ArithmeticFunction.sigma 5 n : ℤ) - (ArithmeticFunction.sigma 3 n : ℤ)) / 12

private noncomputable def seriesA : PowerSeries ℤ :=
  1 + 240 * seriesU

private noncomputable def seriesB : PowerSeries ℤ :=
  1 - 504 * seriesV

private noncomputable def seriesD : PowerSeries ℤ :=
  seriesU + 100 * seriesU ^ 2 + 8000 * seriesU ^ 3 + 7 * seriesW - 147 * seriesV ^ 2

private lemma twelve_dvd_pow5_sub_pow3 (d : ℕ) : (12 : ℤ) ∣ (d : ℤ) ^ 5 - (d : ℤ) ^ 3 := by
  change ((12 : ℕ) : ℤ) ∣ (d : ℤ) ^ 5 - (d : ℤ) ^ 3
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  generalize (d : ZMod 12) = x
  revert x
  decide

private lemma twelve_dvd_sigma5_sub_sigma3 (n : ℕ) :
    (12 : ℤ) ∣ (ArithmeticFunction.sigma 5 n : ℤ) - (ArithmeticFunction.sigma 3 n : ℤ) := by
  simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun d _ => twelve_dvd_pow5_sub_pow3 d

private lemma seriesV_eq : seriesV = seriesU + 12 * seriesW := by
  ext n
  have h12 : (12 : PowerSeries ℤ) = PowerSeries.C 12 := by simp
  rw [h12]
  simp only [seriesV, seriesU, seriesW, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  split_ifs with hn
  · simp
  · have hdvd := twelve_dvd_sigma5_sub_sigma3 n
    have hmul := Int.mul_ediv_cancel' hdvd
    omega

private lemma seriesD_identity :
    (1728 : PowerSeries ℤ) * seriesD = seriesA ^ 3 - seriesB ^ 2 := by
  unfold seriesD seriesA seriesB
  rw [seriesV_eq]
  ring

private lemma map_seriesA_complex :
    PowerSeries.map (Int.castRingHom ℂ) seriesA = qExpansion 1 ModularForm.E₄ := by
  ext n
  have h4 : (qExpansion 1 ModularForm.E₄).coeff n =
      if n = 0 then 1
      else -(2 * (4 : ℕ) / bernoulli 4 : ℂ) * (ArithmeticFunction.sigma (4 - 1) n) :=
    EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ n
  rw [h4, PowerSeries.coeff_map]
  have hb4 : bernoulli 4 = -1 / 30 := by decide +kernel
  have h240 : (240 : PowerSeries ℤ) = PowerSeries.C 240 := by simp
  simp only [seriesA, seriesU, h240, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
    PowerSeries.coeff_mk, hb4, Int.coe_castRingHom]
  split_ifs with hn
  · simp
  · norm_num

private lemma map_seriesB_complex :
    PowerSeries.map (Int.castRingHom ℂ) seriesB = qExpansion 1 ModularForm.E₆ := by
  ext n
  have h6 : (qExpansion 1 ModularForm.E₆).coeff n =
      if n = 0 then 1
      else -(2 * (6 : ℕ) / bernoulli 6 : ℂ) * (ArithmeticFunction.sigma (6 - 1) n) :=
    EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 6) ⟨3, rfl⟩ n
  rw [h6, PowerSeries.coeff_map]
  have hb6 : bernoulli 6 = 1 / 42 := by decide +kernel
  have h504 : (504 : PowerSeries ℤ) = PowerSeries.C 504 := by simp
  simp only [seriesB, seriesV, h504, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
    PowerSeries.coeff_mk, hb6, Int.coe_castRingHom]
  split_ifs with hn
  · simp
  · norm_num

private lemma map_seriesA_zmod5 :
    PowerSeries.map (Int.castRingHom (ZMod 5)) seriesA = 1 := by
  ext n
  have h240 : (240 : PowerSeries ℤ) = PowerSeries.C 240 := by simp
  simp only [seriesA, seriesU, h240, PowerSeries.coeff_map, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_one, PowerSeries.coeff_mk, Int.coe_castRingHom]
  split_ifs with hn
  · simp
  · push_cast
    have h0 : (240 : ZMod 5) = 0 := by decide
    simp [h0]

private lemma map_seriesD_complex :
    PowerSeries.map (Int.castRingHom ℂ) seriesD = qExpansion 1 ModularForm.discriminant := by
  let F12 : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (ModularForm.E₄.pow 3) -
      ModularForm.mcast (by decide) (ModularForm.E₆.pow 2)
  have hF12_eq : ((1728 : ℂ) • (CuspForm.discriminant : ModularForm 𝒮ℒ 12) : ℍ → ℂ) = F12 := by
    ext z
    change (1728 : ℂ) * ModularForm.discriminant z = ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z]
    ring
  have hq_lhs :
      qExpansion 1 (F12 : ℍ → ℂ) = (1728 : ℂ) • qExpansion 1 ModularForm.discriminant := by
    rw [← hF12_eq]
    simpa [CuspForm.coe_discriminant] using
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (1728 : ℂ) CuspForm.discriminant
  have hq_rhs :
      qExpansion 1 (F12 : ℍ → ℂ) =
        qExpansion 1 ModularForm.E₄ ^ 3 - qExpansion 1 ModularForm.E₆ ^ 2 := by
    simp only [F12, FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℂ)) seriesD_identity
  simp only [map_mul, map_sub, map_pow, map_ofNat, map_seriesA_complex, map_seriesB_complex] at hmap
  rw [← hq_rhs, hq_lhs, PowerSeries.smul_eq_C_mul] at hmap
  have h1728_eq : (1728 : PowerSeries ℂ) = PowerSeries.C (1728 : ℂ) :=
    (map_ofNat PowerSeries.C 1728).symm
  rw [h1728_eq] at hmap
  have h1728_ne : PowerSeries.C (1728 : ℂ) ≠ 0 := by
    intro h0
    have := congrArg PowerSeries.constantCoeff h0
    norm_num at this
  exact mul_left_cancel₀ h1728_ne hmap

private lemma seriesD_coeff_zero : seriesD.coeff 0 = 0 := by
  apply Int.cast_injective (α := ℂ)
  have h := congrArg (PowerSeries.coeff 0) map_seriesD_complex
  simp only [PowerSeries.coeff_map, Int.coe_castRingHom] at h
  rw [h, Int.cast_zero]
  simpa using
    CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

private lemma seriesD_coeff_one : seriesD.coeff 1 = 1 := by
  apply Int.cast_injective (α := ℂ)
  have h := congrArg (PowerSeries.coeff 1) map_seriesD_complex
  simp only [PowerSeries.coeff_map, Int.coe_castRingHom] at h
  rw [h, Int.cast_one]
  exact ModularForm.discriminant_qExpansion_coeff_one

private noncomputable def seriesD5 : PowerSeries (ZMod 5) :=
  PowerSeries.map (Int.castRingHom (ZMod 5)) seriesD

private noncomputable def seriesT : LaurentSeries (ZMod 5) :=
  HahnSeries.ofPowerSeries ℤ (ZMod 5) seriesD5

private noncomputable def redHom : PowerSeries ℤ →+* LaurentSeries (ZMod 5) :=
  (HahnSeries.ofPowerSeries ℤ (ZMod 5)).comp (PowerSeries.map (Int.castRingHom (ZMod 5)))

private lemma redHom_seriesA : redHom seriesA = 1 := by
  simp [redHom, map_seriesA_zmod5]

private lemma aeval_ofPowerSeries (p : Polynomial (ZMod 5)) :
    Polynomial.aeval seriesT p =
      HahnSeries.ofPowerSeries ℤ (ZMod 5) (Polynomial.aeval seriesD5 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow, seriesT]
    congr 1

private lemma aeval_seriesD5_eq_zero {p : Polynomial (ZMod 5)}
    (hp : Polynomial.aeval seriesD5 p = 0) : p = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hd0 : PowerSeries.constantCoeff seriesD5 = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, seriesD5, PowerSeries.coeff_map,
      seriesD_coeff_zero]
    simp
  have hd1 : seriesD5.coeff 1 = 1 := by
    rw [seriesD5, PowerSeries.coeff_map, seriesD_coeff_one]
    simp
  have hd_ne : seriesD5 ≠ 0 := fun h => by simp [h] at hd1
  have hconst : ∀ q : Polynomial (ZMod 5),
      PowerSeries.constantCoeff (Polynomial.aeval seriesD5 q) = q.coeff 0 := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q r hq hr =>
      rw [map_add, map_add, hq, hr, Polynomial.coeff_add]
    | monomial k a =>
      cases k with
      | zero => simp
      | succ k => simp [hd0]
  suffices ∀ n (p : Polynomial (ZMod 5)),
      p.natDegree ≤ n → Polynomial.aeval seriesD5 p = 0 → p = 0 from
    this p.natDegree p le_rfl hp
  intro n
  induction n with
  | zero =>
    intro p hdeg h0
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
    have hcoeff : p.coeff 0 = 0 := by
      have hc := congrArg PowerSeries.constantCoeff h0
      rw [hconst, map_zero] at hc
      exact hc
    rw [hpC, hcoeff, map_zero]
  | succ n ih =>
    intro p hdeg h0
    have hcoeff : p.coeff 0 = 0 := by
      have hc := congrArg PowerSeries.constantCoeff h0
      rw [hconst, map_zero] at hc
      exact hc
    have hdiv : Polynomial.X * p.divX = p := by
      have h := Polynomial.X_mul_divX_add p
      rw [hcoeff, map_zero, add_zero] at h
      exact h
    have hmul : seriesD5 * Polynomial.aeval seriesD5 p.divX = 0 := by
      rw [← hdiv, map_mul, Polynomial.aeval_X] at h0
      exact h0
    have hdiv0 : Polynomial.aeval seriesD5 p.divX = 0 := (mul_eq_zero.mp hmul).resolve_left hd_ne
    have hdeg' : p.divX.natDegree ≤ n := by
      by_cases hq : p.divX = 0
      · simp [hq]
      · have hnd : p.natDegree = p.divX.natDegree + 1 := by
          conv_lhs => rw [← hdiv]
          exact Polynomial.natDegree_X_mul hq
        omega
    have hq0 : p.divX = 0 := ih p.divX hdeg' hdiv0
    rw [← hdiv, hq0, mul_zero]

private lemma transcendental_seriesT : Transcendental (ZMod 5) seriesT := by
  rw [transcendental_iff_injective, injective_iff_map_eq_zero]
  intro p hp
  rw [aeval_ofPowerSeries] at hp
  have hp' : Polynomial.aeval seriesD5 p = 0 :=
    HahnSeries.ofPowerSeries_injective
      (hp.trans (map_zero (HahnSeries.ofPowerSeries ℤ (ZMod 5))).symm)
  exact aeval_seriesD5_eq_zero hp'

private lemma exists_seriesD_mul (F : PowerSeries ℤ) (hF0 : F.coeff 0 = 0) :
    ∃ G : PowerSeries ℤ, seriesD * G = F := by
  let H : PowerSeries ℤ := PowerSeries.mk fun n => F.coeff (n + 1)
  let U : PowerSeries ℤ := PowerSeries.mk fun n => seriesD.coeff (n + 1)
  have hXH : PowerSeries.X * H = F := by
    ext n
    cases n with
    | zero => simp [hF0]
    | succ n => simp [H]
  have hXU : PowerSeries.X * U = seriesD := by
    ext n
    cases n with
    | zero => simp [seriesD_coeff_zero]
    | succ n => simp [U]
  have hU_unit : IsUnit U := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hU0 : PowerSeries.constantCoeff U = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [U, seriesD_coeff_one]
    rw [hU0]
    exact isUnit_one
  obtain ⟨u, hu⟩ := hU_unit
  refine ⟨H * ↑u⁻¹, ?_⟩
  rw [← hXU, ← hu]
  calc
    PowerSeries.X * ↑u * (H * ↑u⁻¹) = PowerSeries.X * H * (↑u * ↑u⁻¹) := by ring
    _ = F * 1 := by rw [hXH, Units.mul_inv]
    _ = F := mul_one F

private noncomputable def targetSubring : Subring (LaurentSeries (ZMod 5)) :=
  (Algebra.adjoin (ZMod 5) ({seriesT} : Set (LaurentSeries (ZMod 5)))).toSubring

private lemma mem_targetSubring_of_neg_weight {k : ℤ} (hk : k < 0)
    (f : ModularForm 𝒮ℒ k) (F : PowerSeries ℤ)
    (hF : PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 f) :
    redHom F ∈ targetSubring := by
  have hf0 : (f : ℍ → ℂ) = 0 := ModularFormClass.levelOne_neg_weight_eq_zero hk f
  rw [hf0, qExpansion_zero] at hF
  have hF0 : F = 0 :=
    PowerSeries.map_injective (f := Int.castRingHom ℂ) (Int.cast_injective (α := ℂ))
      (by simpa using hF)
  rw [hF0, map_zero]
  exact zero_mem targetSubring

private lemma mem_targetSubring_of_zero_weight
    (f : ModularForm 𝒮ℒ 0) (F : PowerSeries ℤ)
    (hF : PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 f) :
    redHom F ∈ targetSubring := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const f
  have hq : qExpansion 1 f = PowerSeries.C c := by
    have hf' : (f : ℍ → ℂ) = ((c • (1 : ModularForm 𝒮ℒ 0) : ModularForm 𝒮ℒ 0) : ℍ → ℂ) := by
      ext z
      simp [hc]
    rw [hf', FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c (1 : ModularForm 𝒮ℒ 0),
      ModularForm.qExpansion_one, PowerSeries.smul_eq_C_mul, mul_one]
  rw [hq] at hF
  have hFC : F = PowerSeries.C (F.coeff 0) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)]
      apply Int.cast_injective (α := ℂ)
      have hn := congrArg (PowerSeries.coeff (n + 1)) hF
      rw [PowerSeries.coeff_map, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)] at hn
      simpa using hn
  rw [hFC]
  have hcast : PowerSeries.C (F.coeff 0) = ((F.coeff 0 : ℤ) : PowerSeries ℤ) := by simp
  rw [hcast, map_intCast]
  exact intCast_mem targetSubring _

private lemma mem_targetSubring_of_four_mul :
    ∀ m : ℕ, ∀ (f : ModularForm 𝒮ℒ (4 * (m : ℤ))) (F : PowerSeries ℤ),
      PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 f →
      redHom F ∈ targetSubring := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro f F hF
    by_cases hm : m = 0
    · subst hm
      exact mem_targetSubring_of_zero_weight (ModularForm.mcast (by norm_num) f) F
        (by simpa using hF)
    · let c : ℤ := F.coeff 0
      let e4m : ModularForm 𝒮ℒ (4 * (m : ℤ)) :=
        ModularForm.mcast (by ring) (ModularForm.E₄.pow m)
      let f' : ModularForm 𝒮ℒ (4 * (m : ℤ)) := f - (c : ℂ) • e4m
      let F' : PowerSeries ℤ := F - PowerSeries.C c * seriesA ^ m
      have hF' : PowerSeries.map (Int.castRingHom ℂ) F' = qExpansion 1 f' := by
        have hqe4m : qExpansion 1 e4m = qExpansion 1 ModularForm.E₄ ^ m := by
          change qExpansion 1 (ModularForm.E₄.pow m : ℍ → ℂ) = _
          exact ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL ModularForm.E₄ m
        have hqf' : qExpansion 1 f' = qExpansion 1 f - (c : ℂ) • qExpansion 1 e4m := by
          rw [show (f' : ℍ → ℂ) =
              (f : ℍ → ℂ) - (((c : ℂ) • e4m : ModularForm 𝒮ℒ (4 * (m : ℤ))) : ℍ → ℂ) from rfl,
            ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f ((c : ℂ) • e4m),
            FunLike.coe_smul,
            ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (c : ℂ) e4m]
        rw [hqf', hqe4m, ← hF, ← map_seriesA_complex]
        simp only [F', map_sub, map_mul, map_pow, PowerSeries.map_C, Int.coe_castRingHom]
        congr 1
        rw [PowerSeries.smul_eq_C_mul]
      have hF'0 : F'.coeff 0 = 0 := by
        have hA0 : PowerSeries.constantCoeff seriesA = 1 := by
          rw [seriesA, map_add, map_one, map_mul, show PowerSeries.constantCoeff seriesU = 0 from by
            rw [← PowerSeries.coeff_zero_eq_constantCoeff, seriesU, PowerSeries.coeff_mk]; rfl]
          ring
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        simp only [F', c, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_C, hA0, one_pow,
          mul_one, PowerSeries.coeff_zero_eq_constantCoeff, sub_self]
      have hcusp : (qExpansion 1 f').coeff 0 = 0 := by
        rw [← hF', PowerSeries.coeff_map, hF'0, map_zero]
      obtain ⟨G, hDG⟩ := exists_seriesD_mul F' hF'0
      let g : ModularForm 𝒮ℒ (4 * (m : ℤ) - 12) :=
        CuspForm.discriminantEquiv (ModularForm.toCuspForm f' hcusp)
      have hG : PowerSeries.map (Int.castRingHom ℂ) G = qExpansion 1 g := by
        have hmul := ModularForm.qExpansion_eq_qExpansion_discriminant_mul f' hcusp
        have hmul2 : PowerSeries.map (Int.castRingHom ℂ) seriesD *
            PowerSeries.map (Int.castRingHom ℂ) G =
            PowerSeries.map (Int.castRingHom ℂ) seriesD * qExpansion 1 g := by
          rw [← map_mul, hDG, hF', map_seriesD_complex]
          exact hmul
        have hD_ne : PowerSeries.map (Int.castRingHom ℂ) seriesD ≠ 0 := by
          intro h0
          have h1 := congrArg (PowerSeries.coeff 1) h0
          rw [PowerSeries.coeff_map, seriesD_coeff_one] at h1
          simp at h1
        exact mul_left_cancel₀ hD_ne hmul2
      have hG_mem : redHom G ∈ targetSubring := by
        by_cases hm3 : m < 3
        · exact mem_targetSubring_of_neg_weight (by omega) g G hG
        · have hlt : m - 3 < m := by omega
          have heq : (4 * (m : ℤ) - 12 : ℤ) = 4 * ((m - 3 : ℕ) : ℤ) := by omega
          exact ih (m - 3) hlt (ModularForm.mcast heq g) G (by simpa using hG)
      have hF_eq : F = PowerSeries.C c * seriesA ^ m + seriesD * G := by
        rw [hDG]
        simp [F']
      rw [hF_eq, map_add, map_mul, map_pow, map_mul, redHom_seriesA, one_pow, mul_one]
      have hc_mem : redHom (PowerSeries.C c) ∈ targetSubring := by
        have hcast : PowerSeries.C c = (c : PowerSeries ℤ) := by simp
        rw [hcast, map_intCast]
        exact intCast_mem targetSubring c
      have ht_mem : redHom seriesD ∈ targetSubring :=
        Algebra.subset_adjoin (Set.mem_singleton _)
      exact add_mem hc_mem (mul_mem ht_mem hG_mem)

private lemma mSharp_map_eq_targetSubring :
    (MSharp 5 1).map (HahnSeries.ofPowerSeries ℤ (ZMod 5)) = targetSubring := by
  apply le_antisymm
  · rw [Subring.map_le_iff_le_comap]
    unfold MSharp
    apply Subring.closure_le.mpr
    rintro g ⟨k, hk4, f, F, hFC, rfl⟩
    change redHom F ∈ targetSubring
    have hk4' : (4 : ℤ) ∣ k := by simpa using hk4
    let fSL : ModularForm 𝒮ℒ k := ModularForm.mcast rfl f gamma0_one_coe_eq_SL.symm
    have hFSL : PowerSeries.map (Int.castRingHom ℂ) F = qExpansion 1 fSL := hFC
    by_cases hneg : k < 0
    · exact mem_targetSubring_of_neg_weight hneg fSL F hFSL
    · obtain ⟨q, hq⟩ := hk4'
      have hq_nonneg : 0 ≤ q := by omega
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hq_nonneg
      exact mem_targetSubring_of_four_mul m (ModularForm.mcast hq fSL) F (by simpa using hFSL)
  · unfold targetSubring
    rw [Algebra.adjoin_eq_ring_closure]
    apply Subring.closure_le.mpr
    rintro x (⟨a, rfl⟩ | hx)
    · obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
      rw [map_natCast]
      exact natCast_mem _ n
    · rw [Set.mem_singleton_iff.mp hx]
      refine ⟨seriesD5, Subring.subset_closure ?_, rfl⟩
      refine ⟨12, by norm_num,
        ModularForm.mcast rfl (CuspForm.discriminant : ModularForm 𝒮ℒ 12) gamma0_one_coe_eq_SL,
        seriesD, ?_, rfl⟩
      exact map_seriesD_complex

end OMA.P_mo_127777_R1_H1

theorem OMA.solution : OMA.R_mo_127777_R1.H1 := by
  refine ⟨OMA.P_mo_127777_R1_H1.seriesA, OMA.P_mo_127777_R1_H1.seriesD,
    OMA.P_mo_127777_R1_H1.map_seriesA_complex,
    OMA.P_mo_127777_R1_H1.map_seriesD_complex,
    OMA.P_mo_127777_R1_H1.map_seriesA_zmod5,
    OMA.P_mo_127777_R1_H1.transcendental_seriesT,
    OMA.P_mo_127777_R1_H1.mSharp_map_eq_targetSubring⟩
