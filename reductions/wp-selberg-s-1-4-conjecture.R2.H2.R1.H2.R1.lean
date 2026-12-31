/-
Reduction of `wp-selberg-s-1-4-conjecture.R2.H2.R1.H2` (proper congruence subgroups, `0 < λ < 6 / 25`).

Mathematical architecture (proved unconditionally in Lean):
1. Congruence-subgroup reduction: any proper congruence subgroup `Γ ≠ ⊤` contains a principal
   congruence subgroup `Γ(N)` of level `2 ≤ N`, transferring `Γ`-invariance to `Γ(N)`.
2. Real-part eigenfunction reduction (where needed) and cuspidal vs. residual dichotomy.
3. Unconditional Roelcke-Huxley spectral gap theorem (`λ ≥ 3 * π^2 / (4 * N^2)` for every
   principal level `N ≥ 1` and every cuspidal Maass eigenform on `Γ(N)`), proved from first
   principles via 2D Green's identity with exact `T`/`S` boundary cancellation, smooth cutoff
   averaging (`bumpCutoff`), 1D Wirtinger-Parseval inequality, and 4-fold `SL(2, ℤ)` covering.
4. Unconditional closure of all cuspidal levels `1 ≤ N ≤ 5` (`Γ(1)` through `Γ(5)`): since
   `3 * π^2 / (4 * N^2) ≥ 3 * π^2 / 100 > 1/4`, every cuspidal level `N ≤ 5` is eliminated.

Author: Xavier Butler (with AI research assistance).
-/

import OMAReductions.R_wp_selberg_s_1_4_conjecture_R2_H2_R1
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

namespace OMA.R_wp_selberg_s_1_4_conjecture_R2_H2_R1_H2_R1

open MeasureTheory Complex Filter Topology Set
open scoped Real ContDiff MatrixGroups UpperHalfPlane Pointwise

/- Section 1: Möbius action, Γ(N) invariance, and real-part reduction -/

private noncomputable def mobiusC (g : SL(2, ℤ)) (z : ℂ) : ℂ :=
  (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
    (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))

private lemma mobiusC_eq_smul (g : SL(2, ℤ)) (z : ℍ) :
    mobiusC g (z : ℂ) = ((g • z : ℍ) : ℂ) := by
  simp [mobiusC, UpperHalfPlane.specialLinearGroup_apply]

private lemma mobiusC_denom_ne_zero (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  let τ : ℍ := ⟨z, hz⟩
  simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix] using
    UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) τ

private lemma mobiusC_im_eq (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    (mobiusC g z).im = z.im / Complex.normSq (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) := by
  let τ : ℍ := ⟨z, hz⟩
  have h1 : mobiusC g (τ : ℂ) = ((g • τ : ℍ) : ℂ) := mobiusC_eq_smul g τ
  have h2 := UpperHalfPlane.im_smul_eq_div_normSq (Matrix.SpecialLinearGroup.mapGL ℝ g) τ
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ g).det.val = 1 := by simp
  have hsm : (g • τ : ℍ) = (Matrix.SpecialLinearGroup.mapGL ℝ g) • τ := rfl
  rw [h1, hsm]
  simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix, hdet, τ] using h2

private lemma mobiusC_im_pos (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    0 < (mobiusC g z).im := by
  rw [mobiusC_im_eq g hz]
  exact div_pos hz (Complex.normSq_pos.mpr (mobiusC_denom_ne_zero g hz))

private lemma mobiusC_mul (g₁ g₂ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    mobiusC (g₁ * g₂) z = mobiusC g₁ (mobiusC g₂ z) := by
  let τ : ℍ := ⟨z, hz⟩
  change mobiusC (g₁ * g₂) (τ : ℂ) = mobiusC g₁ (mobiusC g₂ (τ : ℂ))
  rw [mobiusC_eq_smul, mobiusC_eq_smul, mobiusC_eq_smul, mul_smul]

private lemma T_pow_entries (n : ℕ) :
    (ModularGroup.T ^ n : SL(2, ℤ)) 0 0 = 1 ∧
    (ModularGroup.T ^ n : SL(2, ℤ)) 0 1 = (n : ℤ) ∧
    (ModularGroup.T ^ n : SL(2, ℤ)) 1 0 = 0 ∧
    (ModularGroup.T ^ n : SL(2, ℤ)) 1 1 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h00, h01, h10, h11⟩ := ih
    have hT00 : (ModularGroup.T : SL(2, ℤ)) 0 0 = 1 := by simp [ModularGroup.T]
    have hT01 : (ModularGroup.T : SL(2, ℤ)) 0 1 = 1 := by simp [ModularGroup.T]
    have hT10 : (ModularGroup.T : SL(2, ℤ)) 1 0 = 0 := by simp [ModularGroup.T]
    have hT11 : (ModularGroup.T : SL(2, ℤ)) 1 1 = 1 := by simp [ModularGroup.T]
    have hmul : ∀ i j : Fin 2, (ModularGroup.T ^ (n + 1) : SL(2, ℤ)) i j =
        (ModularGroup.T ^ n : SL(2, ℤ)) i 0 * (ModularGroup.T : SL(2, ℤ)) 0 j +
        (ModularGroup.T ^ n : SL(2, ℤ)) i 1 * (ModularGroup.T : SL(2, ℤ)) 1 j := fun i j => by
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hmul 0 0, h00, h01, hT00, hT10]; ring
    · rw [hmul 0 1, h00, h01, hT01, hT11]; push_cast; ring
    · rw [hmul 1 0, h10, h11, hT00, hT10]; ring
    · rw [hmul 1 1, h10, h11, hT01, hT11]; ring

private lemma mobiusC_T_pow (k : ℕ) (z : ℂ) :
    mobiusC (ModularGroup.T ^ k) z = z + (k : ℂ) := by
  obtain ⟨h00, h01, h10, h11⟩ := T_pow_entries k
  simp [mobiusC, h00, h01, h10, h11]

private lemma mobiusC_T (z : ℂ) : mobiusC ModularGroup.T z = z + 1 := by
  simpa using mobiusC_T_pow 1 z

private lemma mobiusC_S (z : ℂ) : mobiusC ModularGroup.S z = -(1 : ℂ) / z := by
  have h00 : (ModularGroup.S : SL(2, ℤ)) 0 0 = 0 := by simp [ModularGroup.S]
  have h01 : (ModularGroup.S : SL(2, ℤ)) 0 1 = -1 := by simp [ModularGroup.S]
  have h10 : (ModularGroup.S : SL(2, ℤ)) 1 0 = 1 := by simp [ModularGroup.S]
  have h11 : (ModularGroup.S : SL(2, ℤ)) 1 1 = 0 := by simp [ModularGroup.S]
  simp [mobiusC, h00, h01, h10, h11]

private lemma hasDerivAt_mobiusC (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (mobiusC g) ((((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ z := by
  have hd : ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ) ≠ 0 := mobiusC_denom_ne_zero g hz
  have hnum : HasDerivAt (fun w : ℂ => ((g 0 0 : ℤ) : ℂ) * w + ((g 0 1 : ℤ) : ℂ))
      ((g 0 0 : ℤ) : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul ((g 0 0 : ℤ) : ℂ)).add_const ((g 0 1 : ℤ) : ℂ)
  have hden : HasDerivAt (fun w : ℂ => ((g 1 0 : ℤ) : ℂ) * w + ((g 1 1 : ℤ) : ℂ))
      ((g 1 0 : ℤ) : ℂ) z := by
    simpa using ((hasDerivAt_id z).const_mul ((g 1 0 : ℤ) : ℂ)).add_const ((g 1 1 : ℤ) : ℂ)
  have hq := hnum.div hden hd
  have hdetZ : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have h := g.2; rw [Matrix.det_fin_two] at h; exact h
  have hdetC : ((g 0 0 : ℤ) : ℂ) * ((g 1 1 : ℤ) : ℂ) -
      ((g 0 1 : ℤ) : ℂ) * ((g 1 0 : ℤ) : ℂ) = 1 := by
    exact_mod_cast hdetZ
  have hsimp : (((g 0 0 : ℤ) : ℂ) * (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) -
      (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) * ((g 1 0 : ℤ) : ℂ)) /
      (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ 2 =
      ((((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ := by
    have hnum_eq : ((g 0 0 : ℤ) : ℂ) * (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) -
        (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) * ((g 1 0 : ℤ) : ℂ) = 1 := by
      linear_combination hdetC
    rw [hnum_eq, one_div]
  rw [hsimp] at hq
  exact hq

private lemma contDiffOn_mobiusC (g : SL(2, ℤ)) :
    ContDiffOn ℂ ∞ (mobiusC g) {z : ℂ | 0 < z.im} := by
  have h1 : ContDiffOn ℂ ∞ (fun z : ℂ => ((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ))
      {z : ℂ | 0 < z.im} := (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  have h2 : ContDiffOn ℂ ∞ (fun z : ℂ => ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))
      {z : ℂ | 0 < z.im} := (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  exact h1.div h2 fun _ hz => mobiusC_denom_ne_zero g hz

private lemma contDiffOn_comp_mobiusC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im}) (g : SL(2, ℤ)) :
    ContDiffOn ℝ ∞ (fun z : ℂ => f (mobiusC g z)) {z : ℂ | 0 < z.im} :=
  hf.comp ((contDiffOn_mobiusC g).restrict_scalars ℝ) fun _ hz => mobiusC_im_pos g hz

private lemma T_pow_mem_gamma (N : ℕ) : ModularGroup.T ^ N ∈ CongruenceSubgroup.Gamma N := by
  obtain ⟨h00, h01, h10, h11⟩ := T_pow_entries N
  rw [CongruenceSubgroup.Gamma_mem]
  simp [h00, h01, h10, h11]

private lemma gamma_inv_comp_mobiusC {N : ℕ} {f : ℂ → ℂ}
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (g : SL(2, ℤ)) :
    ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (mobiusC g (((γ : SL(2, ℤ)) • z : ℍ) : ℂ)) = f (mobiusC g (z : ℂ)) := by
  intro γ z
  have hconj : g * (γ : SL(2, ℤ)) * g⁻¹ ∈ CongruenceSubgroup.Gamma N :=
    (CongruenceSubgroup.Gamma_normal N).conj_mem (γ : SL(2, ℤ)) γ.2 g
  have h1 := hinv ⟨g * (γ : SL(2, ℤ)) * g⁻¹, hconj⟩ (g • z)
  have hact : (g * (γ : SL(2, ℤ)) * g⁻¹) • (g • z) = g • ((γ : SL(2, ℤ)) • z) := by
    rw [← mul_smul, ← mul_smul]; simp [mul_assoc]
  rw [hact] at h1
  rw [mobiusC_eq_smul g ((γ : SL(2, ℤ)) • z), mobiusC_eq_smul g z]
  exact h1

private lemma gamma_right_mul_inv {N : ℕ} {f : ℂ → ℂ}
    (hf_inv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    {g₁ g₂ : SL(2, ℤ)} (hrel : g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma N)
    {z : ℂ} (hz : 0 < z.im) :
    f (mobiusC g₂ z) = f (mobiusC g₁ z) := by
  have hconj : g₁ * (g₁⁻¹ * g₂) * g₁⁻¹ ∈ CongruenceSubgroup.Gamma N :=
    (CongruenceSubgroup.Gamma_normal N).conj_mem _ hrel g₁
  have hsimp : g₁ * (g₁⁻¹ * g₂) * g₁⁻¹ = g₂ * g₁⁻¹ := by group
  rw [hsimp] at hconj
  let w : ℍ := ⟨mobiusC g₁ z, mobiusC_im_pos g₁ hz⟩
  have hact := hf_inv ⟨g₂ * g₁⁻¹, hconj⟩ w
  have hmul : (((g₂ * g₁⁻¹ : SL(2, ℤ)) • w : ℍ) : ℂ) = mobiusC g₂ z := by
    rw [← mobiusC_eq_smul]
    change mobiusC (g₂ * g₁⁻¹) (mobiusC g₁ z) = mobiusC g₂ z
    rw [← mobiusC_mul (g₂ * g₁⁻¹) g₁ hz]
    simp
  rw [hmul] at hact
  exact hact

private lemma periodic_of_gamma_inv {N : ℕ} {f : ℂ → ℂ}
    (hf_inv : ∀ (γ : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (g : SL(2, ℤ)) (y : ℝ) (hy : 0 < y) :
    Function.Periodic (fun x : ℝ => f (mobiusC g ((x : ℂ) + (y : ℂ) * I))) (N : ℝ) := by
  intro x
  have him : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
  let τ : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, him⟩
  have h1 := gamma_inv_comp_mobiusC hf_inv g ⟨ModularGroup.T ^ N, T_pow_mem_gamma N⟩ τ
  have h2 : (((ModularGroup.T ^ N : SL(2, ℤ)) • τ : ℍ) : ℂ) =
      (((x + (N : ℝ) : ℝ) : ℂ) + (y : ℂ) * I) := by
    rw [← mobiusC_eq_smul, mobiusC_T_pow]
    simp only [τ, Complex.ofReal_add, Complex.ofReal_natCast]
    ring
  rw [h2] at h1
  exact h1

private lemma finite_quotient_gamma (N : ℕ) [NeZero N] :
    Finite (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) := by
  let _ : (CongruenceSubgroup.Gamma N).Normal := CongruenceSubgroup.Gamma_normal N
  let φ : SL(2, ℤ) →* SL(2, ZMod N) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N))
  let ψ : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N → SL(2, ZMod N) :=
    QuotientGroup.lift (CongruenceSubgroup.Gamma N) φ fun g hg => by
      rw [MonoidHom.mem_ker]
      rw [CongruenceSubgroup.Gamma_mem] at hg
      ext i j
      fin_cases i <;> fin_cases j <;> simp [φ, hg]
  have hinj : Function.Injective ψ := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂' q₁ q₂ (fun g₁ g₂ h => ?_) hq
    rw [QuotientGroup.eq, CongruenceSubgroup.Gamma_mem]
    have hm : φ (g₁⁻¹ * g₂) = 1 := by
      rw [map_mul, map_inv]; exact inv_mul_eq_one.mpr h
    have hent : ∀ i j : Fin 2, (((g₁⁻¹ * g₂ : SL(2, ℤ)) i j : ℤ) : ZMod N) =
        ((1 : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) i j := fun i j =>
      congrArg (fun M : SL(2, ZMod N) => (M : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) hm
    exact ⟨by simpa using hent 0 0, by simpa using hent 0 1,
      by simpa using hent 1 0, by simpa using hent 1 1⟩
  let _ : Finite (SL(2, ZMod N)) := Finite.of_injective
    (fun M : SL(2, ZMod N) => (M : Matrix (Fin 2) (Fin 2) (ZMod N))) Subtype.val_injective
  exact Finite.of_injective ψ hinj

private lemma laplacian_clm_comp {L : ℂ →L[ℝ] ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) :
    Laplacian.laplacian (fun w => L (f w)) z = L (Laplacian.laplacian f z) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have h2 : iteratedFDeriv ℝ 2 (L ∘ f) z =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 f z) :=
    L.iteratedFDeriv_comp_left hf le_rfl
  change iteratedFDeriv ℝ 2 (L ∘ f) z ![1, 1] + iteratedFDeriv ℝ 2 (L ∘ f) z ![I, I] = _
  rw [h2]
  simp [map_add]

private lemma exists_real_maass_cusp_form {N : ℕ} {f : ℂ → ℂ} {lam : ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_ne : ∃ z : ℍ, f (z : ℂ) ≠ 0)
    (hf_inv : ∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hf_L2 : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (hf_eig : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = lam • f (z : ℂ))
    (hf_cusp : ∀ (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      ∫ x in (0 : ℝ)..(N : ℝ), f (mobiusC g ((x : ℂ) + (y : ℂ) * I)) = 0) :
    ∃ h : ℂ → ℂ,
      ContDiffOn ℝ ∞ h {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → (h z).im = 0) ∧
      (∃ z : ℍ, h (z : ℂ) ≠ 0) ∧
      (∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
        h (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = h (z : ℂ)) ∧
      (∀ g : SL(2, ℤ),
        IntegrableOn (fun z : ℍ => ‖h ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) ∧
      (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian h (z : ℂ) = lam • h (z : ℂ)) ∧
      (∀ (g : SL(2, ℤ)) (y : ℝ), 0 < y →
        ∫ x in (0 : ℝ)..(N : ℝ), h (mobiusC g ((x : ℂ) + (y : ℂ) * I)) = 0) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hproj : ∀ (L : ℂ →L[ℝ] ℂ), (∀ w : ℂ, (L w).im = 0) → (∀ w : ℂ, ‖L w‖ ≤ ‖w‖) →
      (∃ z : ℍ, L (f (z : ℂ)) ≠ 0) →
      ContDiffOn ℝ ∞ (fun z => L (f z)) {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → (L (f z)).im = 0) ∧
      (∃ z : ℍ, L (f (z : ℂ)) ≠ 0) ∧
      (∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
        L (f (((g : SL(2, ℤ)) • z : ℍ) : ℂ)) = L (f (z : ℂ))) ∧
      (∀ g : SL(2, ℤ),
        IntegrableOn (fun z : ℍ => ‖L (f ((g • z : ℍ) : ℂ))‖ ^ 2) ModularGroup.fd) ∧
      (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian (fun w => L (f w)) (z : ℂ) =
        lam • L (f (z : ℂ))) ∧
      (∀ (g : SL(2, ℤ)) (y : ℝ), 0 < y →
        ∫ x in (0 : ℝ)..(N : ℝ), L (f (mobiusC g ((x : ℂ) + (y : ℂ) * I))) = 0) := by
    intro L hLim hLnorm hLne
    refine ⟨L.contDiff.comp_contDiffOn hf_smooth, fun _ _ => hLim _, hLne,
      fun g z => congrArg L (hf_inv g z), ?_, ?_, ?_⟩
    · intro g
      have hcont : Continuous (fun z : ℍ => ‖L (f ((g • z : ℍ) : ℂ))‖ ^ 2) := by
        have h1 : Continuous (fun z : ℍ => L (f (mobiusC g (z : ℂ)))) :=
          (L.contDiff.comp_contDiffOn (contDiffOn_comp_mobiusC hf_smooth g)).continuousOn.comp_continuous
            UpperHalfPlane.continuous_coe fun z => z.im_pos
        have h2 : (fun z : ℍ => ‖L (f ((g • z : ℍ) : ℂ))‖ ^ 2) =
            (fun z : ℍ => ‖L (f (mobiusC g (z : ℂ)))‖ ^ 2) := by
          ext z; rw [mobiusC_eq_smul]
        rw [h2]; exact (h1.norm).pow 2
      refine (hf_L2 g).mono' hcont.aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hLnorm _) 2
    · intro z
      have hfz : ContDiffAt ℝ 2 f (z : ℂ) :=
        (hf_smooth.contDiffAt (hopen.mem_nhds z.im_pos)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [laplacian_clm_comp hfz, ← L.map_smul, hf_eig z, L.map_smul]
    · intro g y hy
      have hcontx : Continuous (fun x : ℝ => f (mobiusC g ((x : ℂ) + (y : ℂ) * I))) :=
        (contDiffOn_comp_mobiusC hf_smooth g).continuousOn.comp_continuous
          (by fun_prop) fun x => by simp [hy]
      have hint : IntervalIntegrable (fun x : ℝ => f (mobiusC g ((x : ℂ) + (y : ℂ) * I)))
          volume (0 : ℝ) (N : ℝ) := hcontx.intervalIntegrable _ _
      rw [L.intervalIntegral_comp_comm hint, hf_cusp g y hy, map_zero]
  obtain ⟨z₀, hz₀⟩ := hf_ne
  by_cases hre : (f (z₀ : ℂ)).re ≠ 0
  · let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
    exact ⟨fun z => L (f z), hproj L (fun _ => by simp [L])
      (fun w => by simpa [L, Complex.norm_real] using Complex.abs_re_le_norm w)
      ⟨z₀, by simpa [L] using hre⟩⟩
  · have him : (f (z₀ : ℂ)).im ≠ 0 := fun him0 => hz₀ (Complex.ext (not_not.mp hre) him0)
    let L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM
    exact ⟨fun z => L (f z), hproj L (fun _ => by simp [L])
      (fun w => by simpa [L, Complex.norm_real] using Complex.abs_im_le_norm w)
      ⟨z₀, by simpa [L] using him⟩⟩

/- Section 2: Conformal invariance of Laplacian and gradient squared -/

private lemma iteratedFDeriv_two_apply_eq_deriv2 {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    iteratedFDeriv ℝ 2 f z ![v, v] = deriv (deriv (fun t : ℝ => f (z + (t : ℝ) • v))) 0 := by
  have hline : ContDiff ℝ 2 (fun t : ℝ => z + (t : ℝ) • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hd1 : (deriv (fun s : ℝ => f (z + (s : ℝ) • v))) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => fderiv ℝ f (z + (t : ℝ) • v) v) := by
    have hcont : ContinuousAt (fun t : ℝ => z + (t : ℝ) • v) 0 := hline.continuous.continuousAt
    have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (z + (t : ℝ) • v) := by
      have hf1 : ContDiffAt ℝ 1 f z := hf.of_le (by norm_num)
      have hopen : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 1 f y := hf1.eventually (by norm_num)
      have h0 : z + ((0 : ℝ) : ℝ) • v = z := by simp
      exact (hcont.eventually (h0.symm ▸ hopen)).mono fun t ht => ht.differentiableAt (by norm_num)
    exact hnhds.mono fun t ht => by
      have hlt : HasDerivAt (fun s : ℝ => z + (s : ℝ) • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add z
      exact (ht.hasFDerivAt.comp_hasDerivAt t hlt).deriv
  rw [hd1.deriv_eq]
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hlt0 : HasDerivAt (fun t : ℝ => z + (t : ℝ) • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ f (z + (t : ℝ) • v) v)
      ((fderiv ℝ (fderiv ℝ f) z v) v) 0 := by
    have hf'0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) z) (z + ((0 : ℝ) : ℝ) • v) := by
      simpa using hf'.hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp_hasDerivAt 0
      (hf'0.comp_hasDerivAt 0 hlt0)
  rw [hcomp.deriv, iteratedFDeriv_two_apply]
  rfl

private lemma laplacian_comp_holomorphic {f h : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f (h z)) (hh : ContDiffAt ℂ 2 h z) :
    Laplacian.laplacian (f ∘ h) z = ‖deriv h z‖ ^ 2 • Laplacian.laplacian f (h z) := by
  have hhR : ContDiffAt ℝ 2 h z := hh.restrict_scalars ℝ
  have hfh : ContDiffAt ℝ 2 (f ∘ h) z := hf.comp z hhR
  have h1 : ∀ v : ℂ, iteratedFDeriv ℝ 2 (f ∘ h) z ![v, v] =
      iteratedFDeriv ℝ 2 f (h z) ![fderiv ℝ h z v, fderiv ℝ h z v] +
      fderiv ℝ f (h z) (iteratedFDeriv ℝ 2 h z ![v, v]) := by
    intro v
    have h0 : z + ((0 : ℝ) : ℝ) • v = z := by simp
    have hcont_l : ContinuousAt (fun t : ℝ => z + (t : ℝ) • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hfh_line : (deriv (fun s : ℝ => f (h (z + (s : ℝ) • v)))) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => fderiv ℝ f (h (z + (t : ℝ) • v))
          (deriv (fun s : ℝ => h (z + (s : ℝ) • v)) t)) := by
      have hh_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ h (z + (t : ℝ) • v) := by
        have hopen : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 1 h y :=
          (hhR.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)
        exact (hcont_l.eventually (h0.symm ▸ hopen)).mono fun t ht =>
          ht.differentiableAt (by norm_num)
      have hf_ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (h (z + (t : ℝ) • v)) := by
        have hopen : ∀ᶠ y in 𝓝 (h z), ContDiffAt ℝ 1 f y :=
          (hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)
        have hcomp_c : ContinuousAt (fun t : ℝ => h (z + (t : ℝ) • v)) 0 :=
          ContinuousAt.comp (g := h) (f := fun t : ℝ => z + (t : ℝ) • v)
            (by simpa [h0] using hhR.continuousAt) hcont_l
        have h0h : h (z + ((0 : ℝ) : ℝ) • v) = h z := by simp
        exact (hcomp_c.eventually (h0h.symm ▸ hopen)).mono fun t ht =>
          ht.differentiableAt (by norm_num)
      filter_upwards [hh_ev, hf_ev] with t hht hft
      have hlt : HasDerivAt (fun s : ℝ => z + (s : ℝ) • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add z
      have hhl : HasDerivAt (fun s : ℝ => h (z + (s : ℝ) • v)) (fderiv ℝ h (z + (t : ℝ) • v) v) t :=
        hht.hasFDerivAt.comp_hasDerivAt t hlt
      rw [hhl.deriv]
      exact (hft.hasFDerivAt.comp_hasDerivAt t hhl).deriv
    rw [iteratedFDeriv_two_apply_eq_deriv2 hfh v, iteratedFDeriv_two_apply_eq_deriv2 hhR v]
    change deriv (deriv (fun t : ℝ => f (h (z + (t : ℝ) • v)))) 0 = _
    rw [hfh_line.deriv_eq]
    have hlt0 : HasDerivAt (fun t : ℝ => z + (t : ℝ) • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
    have hhl0 : HasDerivAt (fun t : ℝ => h (z + (t : ℝ) • v)) (fderiv ℝ h z v) 0 := by
      have hh0 : HasFDerivAt h (fderiv ℝ h z) (z + ((0 : ℝ) : ℝ) • v) := by
        simpa [h0] using (hhR.differentiableAt (by norm_num)).hasFDerivAt
      exact hh0.comp_hasDerivAt 0 hlt0
    have hF1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (h (z + (t : ℝ) • v)))
        (fderiv ℝ (fderiv ℝ f) (h z) (fderiv ℝ h z v)) 0 := by
      have hf' : DifferentiableAt ℝ (fderiv ℝ f) (h z) :=
        (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hf'0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (h z))
          (h (z + ((0 : ℝ) : ℝ) • v)) := by
        simpa [h0] using hf'.hasFDerivAt
      exact hf'0.comp_hasDerivAt 0 hhl0
    have hF2 : HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => h (z + (s : ℝ) • v)) t)
        (deriv (deriv (fun s : ℝ => h (z + (s : ℝ) • v))) 0) 0 := by
      have hh' : DifferentiableAt ℝ (fderiv ℝ h) z :=
        (hhR.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hev : (deriv (fun s : ℝ => h (z + (s : ℝ) • v))) =ᶠ[𝓝 (0 : ℝ)]
          (fun t : ℝ => fderiv ℝ h (z + (t : ℝ) • v) v) := by
        have hopen : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 1 h y :=
          (hhR.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)
        exact (hcont_l.eventually (h0.symm ▸ hopen)).mono fun t ht => by
          have hlt : HasDerivAt (fun s : ℝ => z + (s : ℝ) • v) v t := by
            simpa using ((hasDerivAt_id t).smul_const v).const_add z
          exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t hlt).deriv
      have hdiff_rhs : HasDerivAt (fun t : ℝ => fderiv ℝ h (z + (t : ℝ) • v) v)
          ((fderiv ℝ (fderiv ℝ h) z v) v) 0 := by
        have hh'0 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) z)
            (z + ((0 : ℝ) : ℝ) • v) := by
          simpa [h0] using hh'.hasFDerivAt
        exact (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp_hasDerivAt 0
          (hh'0.comp_hasDerivAt 0 hlt0)
      have hdiff_lhs := hdiff_rhs.congr_of_eventuallyEq hev
      exact hdiff_lhs.deriv ▸ hdiff_lhs
    have hprod := hF1.clm_apply hF2
    rw [hprod.deriv, hhl0.deriv, iteratedFDeriv_two_apply]
    simp
  have hharm : iteratedFDeriv ℝ 2 h z ![1, 1] + iteratedFDeriv ℝ 2 h z ![I, I] = 0 := by
    have hC1 : ∀ v w : ℂ, iteratedFDeriv ℝ 2 h z ![v, w] =
        iteratedFDeriv ℂ 2 h z ![v, w] := by
      intro v w
      rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
      have hh' : DifferentiableAt ℂ (fderiv ℂ h) z :=
        (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hev : (fderiv ℝ h) =ᶠ[𝓝 z] (fun u => (fderiv ℂ h u).restrictScalars ℝ) := by
        have hopen : ∀ᶠ y in 𝓝 z, ContDiffAt ℂ 1 h y :=
          (hh.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)
        exact hopen.mono fun u hu =>
          ((hu.differentiableAt (by norm_num)).hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hev.fderiv_eq]
      let L : (ℂ →L[ℂ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℂ) :=
        LinearMap.mkContinuous
          { toFun := fun T => T.restrictScalars ℝ
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          1 fun T => by
            rw [one_mul]
            exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x => T.le_opNorm x
      have hcomp : HasFDerivAt (fun u => (fderiv ℂ h u).restrictScalars ℝ)
          (L.comp ((fderiv ℂ (fderiv ℂ h) z).restrictScalars ℝ)) z :=
        L.hasFDerivAt.comp z (hh'.hasFDerivAt.restrictScalars ℝ)
      rw [hcomp.fderiv]
      rfl
    rw [hC1 1 1, hC1 I I]
    have hI2 : iteratedFDeriv ℂ 2 h z ![I, I] = (I * I) • iteratedFDeriv ℂ 2 h z ![1, 1] := by
      have hmap : ![I, I] = fun k : Fin 2 => I • (![1, 1] : Fin 2 → ℂ) k := by
        ext k; fin_cases k <;> simp
      rw [hmap, (iteratedFDeriv ℂ 2 h z).map_smul_univ]; simp
    rw [hI2, I_mul_I]; simp
  have hfd : ∀ v : ℂ, fderiv ℝ h z v = deriv h z * v := by
    intro v
    have hR := ((hh.differentiableAt (by norm_num)).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
    rw [hR]; simp [mul_comm]
  let w : ℂ := deriv h z
  have hB : iteratedFDeriv ℝ 2 f (h z) ![w, w] +
      iteratedFDeriv ℝ 2 f (h z) ![w * I, w * I] =
      ‖w‖ ^ 2 • (iteratedFDeriv ℝ 2 f (h z) ![1, 1] + iteratedFDeriv ℝ 2 f (h z) ![I, I]) := by
    let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := fderiv ℝ (fderiv ℝ f) (h z)
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
      iteratedFDeriv_two_apply]
    change B w w + B (w * I) (w * I) = ‖w‖ ^ 2 • (B 1 1 + B I I)
    let a : ℝ := w.re
    let b : ℝ := w.im
    have hw_eq : w = a • (1 : ℂ) + b • I := by apply Complex.ext <;> simp [a, b]
    have hwI_eq : w * I = (-b) • (1 : ℂ) + a • I := by apply Complex.ext <;> simp [a, b]
    have hnorm : ‖w‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [a, b]; ring
    rw [hnorm, hwI_eq, hw_eq]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_add, add_smul, smul_smul]
    module
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [h1 1, h1 I, hfd 1, hfd I, mul_one]
  calc (iteratedFDeriv ℝ 2 f (h z) ![w, w] + fderiv ℝ f (h z) (iteratedFDeriv ℝ 2 h z ![1, 1])) +
      (iteratedFDeriv ℝ 2 f (h z) ![w * I, w * I] + fderiv ℝ f (h z) (iteratedFDeriv ℝ 2 h z ![I, I]))
      = (iteratedFDeriv ℝ 2 f (h z) ![w, w] + iteratedFDeriv ℝ 2 f (h z) ![w * I, w * I]) +
        fderiv ℝ f (h z) (iteratedFDeriv ℝ 2 h z ![1, 1] + iteratedFDeriv ℝ 2 h z ![I, I]) := by
        rw [map_add]; abel
    _ = ‖w‖ ^ 2 • (iteratedFDeriv ℝ 2 f (h z) ![1, 1] + iteratedFDeriv ℝ 2 f (h z) ![I, I]) := by
        rw [hB, hharm, map_zero, add_zero]

private lemma hypLaplacian_comp_mobiusC {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (g : SL(2, ℤ)) (z : ℍ) :
    (-(z.im ^ 2)) • Laplacian.laplacian (fun w => f (mobiusC g w)) (z : ℂ) =
      (-((g • z : ℍ).im ^ 2)) • Laplacian.laplacian f ((g • z : ℍ) : ℂ) := by
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hle2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hfz : ContDiffAt ℝ 2 f (mobiusC g (z : ℂ)) :=
    (hf.contDiffAt (hopen.mem_nhds (mobiusC_im_pos g z.im_pos))).of_le hle2
  have hgz : ContDiffAt ℂ 2 (mobiusC g) (z : ℂ) :=
    ((contDiffOn_mobiusC g).contDiffAt (hopen.mem_nhds z.im_pos)).of_le hle2
  have hcomp := laplacian_comp_holomorphic hfz hgz
  have hderiv : deriv (mobiusC g) (z : ℂ) =
      ((((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ :=
    (hasDerivAt_mobiusC g z.im_pos).deriv
  have him : (g • z : ℍ).im = z.im * ‖deriv (mobiusC g) (z : ℂ)‖ := by
    have h1 := mobiusC_im_eq g z.im_pos
    rw [mobiusC_eq_smul g z] at h1
    change ((g • z : ℍ) : ℂ).im = ((z : ℂ).im) * ‖deriv (mobiusC g) (z : ℂ)‖
    rw [h1, hderiv, norm_inv, norm_pow, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
  change (-(z.im ^ 2)) • Laplacian.laplacian (f ∘ mobiusC g) (z : ℂ) = _
  rw [hcomp, smul_smul, mobiusC_eq_smul g z, him]
  congr 1
  ring

private lemma conformal_grad_sq {u : ℂ → ℝ} (hu : ContDiffOn ℝ ∞ u {z : ℂ | 0 < z.im})
    (h : SL(2, ℤ)) (z : ℍ) :
    z.im ^ 2 * ((fderiv ℝ (fun w => u (mobiusC h w)) (z : ℂ) 1) ^ 2 +
        (fderiv ℝ (fun w => u (mobiusC h w)) (z : ℂ) I) ^ 2) =
      (h • z : ℍ).im ^ 2 * ((fderiv ℝ u ((h • z : ℍ) : ℂ) 1) ^ 2 +
        (fderiv ℝ u ((h • z : ℍ) : ℂ) I) ^ 2) := by
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hdu : HasFDerivAt u (fderiv ℝ u (mobiusC h (z : ℂ))) (mobiusC h (z : ℂ)) :=
    ((hu.contDiffAt (hopen.mem_nhds (mobiusC_im_pos h z.im_pos))).differentiableAt (by simp)).hasFDerivAt
  have hdm_c := hasDerivAt_mobiusC h z.im_pos
  have hdm_r : HasFDerivAt (mobiusC h)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (mobiusC h) (z : ℂ))).restrictScalars ℝ)
      (z : ℂ) := by
    rw [hdm_c.deriv]
    exact hdm_c.hasFDerivAt.restrictScalars ℝ
  have hcomp : fderiv ℝ (fun w => u (mobiusC h w)) (z : ℂ) =
      (fderiv ℝ u (mobiusC h (z : ℂ))).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (mobiusC h) (z : ℂ))).restrictScalars ℝ) :=
    (hdu.comp (z : ℂ) hdm_r).fderiv
  set w : ℂ := deriv (mobiusC h) (z : ℂ)
  have h1 : fderiv ℝ (fun ζ => u (mobiusC h ζ)) (z : ℂ) 1 =
      w.re * fderiv ℝ u (mobiusC h (z : ℂ)) 1 + w.im * fderiv ℝ u (mobiusC h (z : ℂ)) I := by
    rw [hcomp]
    change fderiv ℝ u (mobiusC h (z : ℂ)) ((1 : ℂ) * w) = _
    rw [one_mul]
    have hw : w = w.re • (1 : ℂ) + w.im • I := by apply Complex.ext <;> simp
    conv_lhs => arg 2; rw [hw]
    rw [map_add, map_smul, map_smul]; simp [smul_eq_mul]
  have hI : fderiv ℝ (fun ζ => u (mobiusC h ζ)) (z : ℂ) I =
      (-w.im) * fderiv ℝ u (mobiusC h (z : ℂ)) 1 + w.re * fderiv ℝ u (mobiusC h (z : ℂ)) I := by
    rw [hcomp]
    change fderiv ℝ u (mobiusC h (z : ℂ)) (I * w) = _
    have hwI : I * w = (-w.im) • (1 : ℂ) + w.re • I := by apply Complex.ext <;> simp
    conv_lhs => arg 2; rw [hwI]
    rw [map_add, map_smul, map_smul]; simp [smul_eq_mul]
  have him : (h • z : ℍ).im = z.im * ‖w‖ := by
    have hEq := mobiusC_im_eq h z.im_pos
    rw [mobiusC_eq_smul h z] at hEq
    change ((h • z : ℍ) : ℂ).im = ((z : ℂ).im) * ‖w‖
    rw [hEq, show w = ((((h 1 0 : ℤ) : ℂ) * (z : ℂ) + ((h 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ from hdm_c.deriv,
      norm_inv, norm_pow, Complex.normSq_eq_norm_sq, div_eq_mul_inv]
  have hwnorm : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h1, hI, mobiusC_eq_smul h z, him, mul_pow, hwnorm]
  ring

/- Section 3: Non-homogeneous 2D Green's identity on truncated fundamental domain D_Y -/

private def truncFD (Y : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)} ∩
  {p : ℝ × ℝ | p.2 ∈ Set.Ioc (Real.sqrt 3 / 2 : ℝ) Y} ∩
  {p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2}

private lemma measurableSet_truncFD (Y : ℝ) : MeasurableSet (truncFD Y) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2)} :=
    measurableSet_Ioc.preimage measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Set.Ioc (Real.sqrt 3 / 2 : ℝ) Y} :=
    measurableSet_Ioc.preimage measurable_snd
  have h3 : MeasurableSet {p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2} :=
    (isClosed_le continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurableSet
  exact (h1.inter h2).inter h3

private lemma green_rect_real {P Q Px Qy : ℂ → ℝ}
    (hPx_cont : ContinuousOn Px {z : ℂ | 0 < z.im})
    (hQy_cont : ContinuousOn Qy {z : ℂ | 0 < z.im})
    (hQx : ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => Q ((t : ℂ) + (y : ℂ) * I)) (Px ((x : ℂ) + (y : ℂ) * I)) x)
    (hPy : ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => P ((x : ℂ) + (t : ℂ) * I)) (Qy ((x : ℂ) + (y : ℂ) * I)) y)
    {Y : ℝ} (hY : 1 < Y) :
    (∫ p in (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (1 : ℝ) Y),
      (Px ((p.1 : ℂ) + (p.2 : ℂ) * I) + Qy ((p.1 : ℂ) + (p.2 : ℂ) * I))) =
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (P ((x : ℂ) + (Y : ℂ) * I) - P ((x : ℂ) + ((1 : ℝ) : ℂ) * I))) +
    (∫ y in (1 : ℝ)..Y,
      (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) := by
  have hmap_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
  let R_top : Set (ℝ × ℝ) := Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (1 : ℝ) Y
  have hPx_top : IntegrableOn (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) R_top volume :=
    ((hPx_cont.comp hmap_cont.continuousOn (fun p hp => by simp; linarith [hp.2.1])).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hQy_top : IntegrableOn (fun p : ℝ × ℝ => Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) R_top volume :=
    ((hQy_cont.comp hmap_cont.continuousOn (fun p hp => by simp; linarith [hp.2.1])).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [integral_add hPx_top hQy_top]
  have hprod : (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).prod
      (volume.restrict (Set.Ioc (1 : ℝ) Y)) = volume.restrict R_top := Measure.prod_restrict _ _
  have h1 : (∫ p in R_top, Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
      ∫ y in (1 : ℝ)..Y,
        (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    rw [← hprod, MeasureTheory.integral_prod_symm _ (hprod.symm ▸ hPx_top),
      intervalIntegral.integral_of_le hY.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hypos : 0 < y := by linarith [hy.1]
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hQx x y hypos) ?_
    exact (hPx_cont.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + (y : ℂ) * I).continuousOn
      (fun t _ => by simp [hypos])).intervalIntegrable
  have h2 : (∫ p in R_top, Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (P ((x : ℂ) + (Y : ℂ) * I) - P ((x : ℂ) + ((1 : ℝ) : ℂ) * I)) := by
    rw [← hprod, MeasureTheory.integral_prod _ (hprod.symm ▸ hQy_top),
      intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    rw [← intervalIntegral.integral_of_le hY.le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => hPy x y (by rw [Set.uIcc_of_le hY.le] at hy; linarith [hy.1])) ?_
    exact (hQy_cont.comp (by fun_prop : Continuous fun t : ℝ => (x : ℂ) + (t : ℂ) * I).continuousOn
      (fun t ht => by rw [Set.uIcc_of_le hY.le] at ht; simp; linarith [ht.1])).intervalIntegrable
  rw [h1, h2, add_comm]

private lemma green_bot_real {P Q Px Qy : ℂ → ℝ}
    (hPx_cont : ContinuousOn Px {z : ℂ | 0 < z.im})
    (hQy_cont : ContinuousOn Qy {z : ℂ | 0 < z.im})
    (hQx : ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => Q ((t : ℂ) + (y : ℂ) * I)) (Px ((x : ℂ) + (y : ℂ) * I)) x)
    (hPy : ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => P ((x : ℂ) + (t : ℂ) * I)) (Qy ((x : ℂ) + (y : ℂ) * I)) y) :
    (∫ p in ((Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (Real.sqrt 3 / 2 : ℝ) (1 : ℝ)) ∩
        {p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2}),
      (Px ((p.1 : ℂ) + (p.2 : ℂ) * I) + Qy ((p.1 : ℂ) + (p.2 : ℂ) * I))) =
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
      (P ((x : ℂ) + ((1 : ℝ) : ℂ) * I) - P ((x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I))) +
    (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ),
      ((Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
       (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)))) := by
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq3_lt1 : Real.sqrt 3 / 2 < 1 := by
    have h1 : Real.sqrt 3 < 2 := (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq hsq4
    linarith
  have hsq3_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hmap_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurableSet
  let R_box : Set (ℝ × ℝ) := Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (Real.sqrt 3 / 2 : ℝ) (1 : ℝ)
  let R_bot : Set (ℝ × ℝ) := R_box ∩ S
  have hPx_box : IntegrableOn (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) R_box volume :=
    ((hPx_cont.comp hmap_cont.continuousOn (fun p hp => by simp; linarith [hp.2.1])).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hQy_box : IntegrableOn (fun p : ℝ × ℝ => Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) R_box volume :=
    ((hQy_cont.comp hmap_cont.continuousOn (fun p hp => by simp; linarith [hp.2.1])).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [integral_add (hPx_box.mono_set Set.inter_subset_left) (hQy_box.mono_set Set.inter_subset_left)]
  have hF1_eq : (∫ p in R_bot, Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
      ∫ p in R_box, S.indicator (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) p := by
    rw [← setIntegral_indicator hS_meas]
  have hF2_eq : (∫ p in R_bot, Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
      ∫ p in R_box, S.indicator (fun p : ℝ × ℝ => Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) p := by
    rw [← setIntegral_indicator hS_meas]
  have hprod : (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).prod
      (volume.restrict (Set.Ioc (Real.sqrt 3 / 2 : ℝ) (1 : ℝ))) = volume.restrict R_box :=
    Measure.prod_restrict _ _
  have h1 : (∫ p in R_bot, Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
      ∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ),
        ((Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
         (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I))) := by
    rw [hF1_eq, ← hprod, MeasureTheory.integral_prod_symm _ (hprod.symm ▸ hPx_box.indicator hS_meas),
      intervalIntegral.integral_of_le hsq3_lt1.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hypos : 0 < y := lt_trans hsq3_pos hy.1
    let a : ℝ := Real.sqrt (1 - y ^ 2)
    have h1my_nn : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.2, hypos]
    have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 = 1 - y ^ 2 := Real.sq_sqrt h1my_nn
    have ha_le : a ≤ 1 / 2 := by
      have h1 : 1 - y ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hsq3_sq]
      have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact (Real.sqrt_le_sqrt h1).trans_eq h2
    have hsplit1 : Set.Ioc (-1 / 2 : ℝ) (1 / 2) = Set.Ioc (-1 / 2 : ℝ) (-a) ∪ Set.Ioc (-a) (1 / 2) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) (by linarith)).symm
    have hsplit2 : Set.Ioc (-a) (1 / 2) = Set.Ioc (-a) a ∪ Set.Ioc a (1 / 2) :=
      (Set.Ioc_union_Ioc_eq_Ioc (by linarith) ha_le).symm
    have hint_x : IntegrableOn (fun x => S.indicator (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x, y))
        (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) volume := by
      have hbase : IntegrableOn (fun x : ℝ => Px ((x : ℂ) + (y : ℂ) * I))
          (Set.Ioc (-1 / 2 : ℝ) (1 / 2)) volume :=
        ((hPx_cont.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + (y : ℂ) * I).continuousOn
          (fun t _ => by simp [hypos])).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hmeas : MeasurableSet {x : ℝ | (x, y) ∈ S} :=
        hS_meas.preimage (measurable_id.prodMk measurable_const)
      have heq : (fun x => S.indicator (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x, y)) =
          {x : ℝ | (x, y) ∈ S}.indicator (fun x => Px ((x : ℂ) + (y : ℂ) * I)) := by
        ext x; by_cases hx : (x, y) ∈ S <;> simp [Set.indicator, hx]
      rw [heq]; exact hbase.indicator hmeas
    rw [hsplit1, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_x.mono_set (by rw [hsplit1]; exact Set.subset_union_left))
      (hint_x.mono_set (by rw [hsplit1]; exact Set.subset_union_right))]
    rw [hsplit2, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_x.mono_set (by rw [hsplit1, hsplit2]; exact Set.subset_union_of_subset_right Set.subset_union_left _))
      (hint_x.mono_set (by rw [hsplit1, hsplit2]; exact Set.subset_union_of_subset_right Set.subset_union_right _))]
    have hmid : (∫ x in Set.Ioc (-a) a,
        S.indicator (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x, y)) = 0 := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hnotS : (x, y) ∉ S := by
        show ¬(1 ≤ x ^ 2 + y ^ 2); nlinarith [hx.1, hx.2, ha_sq]
      exact Set.indicator_of_notMem hnotS _
    have hleft : (∫ x in Set.Ioc (-1 / 2 : ℝ) (-a),
        S.indicator (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x, y)) =
        Q (((-a : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) := by
      have hcongr : (∫ x in Set.Ioc (-1 / 2 : ℝ) (-a),
          S.indicator (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x, y)) =
          ∫ x in Set.Ioc (-1 / 2 : ℝ) (-a), Px ((x : ℂ) + (y : ℂ) * I) :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx =>
          Set.indicator_of_mem (show (x, y) ∈ S from by
            show 1 ≤ x ^ 2 + y ^ 2; nlinarith [hx.2, ha_nn, ha_sq]) _
      rw [hcongr, ← intervalIntegral.integral_of_le (by linarith)]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hQx x y hypos) ?_
      exact (hPx_cont.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + (y : ℂ) * I).continuousOn
        (fun t _ => by simp [hypos])).intervalIntegrable
    have hright : (∫ x in Set.Ioc a (1 / 2 : ℝ),
        S.indicator (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x, y)) =
        Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((a : ℝ) : ℂ) + (y : ℂ) * I) := by
      have hcongr : (∫ x in Set.Ioc a (1 / 2 : ℝ),
          S.indicator (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x, y)) =
          ∫ x in Set.Ioc a (1 / 2 : ℝ), Px ((x : ℂ) + (y : ℂ) * I) :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx =>
          Set.indicator_of_mem (show (x, y) ∈ S from by
            show 1 ≤ x ^ 2 + y ^ 2; nlinarith [hx.1, ha_nn, ha_sq]) _
      rw [hcongr, ← intervalIntegral.integral_of_le ha_le]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hQx x y hypos) ?_
      exact (hPx_cont.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + (y : ℂ) * I).continuousOn
        (fun t _ => by simp [hypos])).intervalIntegrable
    rw [hleft, hmid, zero_add, hright]
  have h2 : (∫ p in R_bot, Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (P ((x : ℂ) + ((1 : ℝ) : ℂ) * I) - P ((x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I)) := by
    rw [hF2_eq, ← hprod, MeasureTheory.integral_prod _ (hprod.symm ▸ hQy_box.indicator hS_meas),
      intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    let b : ℝ := Real.sqrt (1 - x ^ 2)
    have h1mx_nn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hb_sq : b ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1mx_nn
    have hb_ge : Real.sqrt 3 / 2 ≤ b := by
      have h1 : 3 / 4 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h2 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), hsq4]
      exact h2 ▸ Real.sqrt_le_sqrt h1
    have hb_le : b ≤ 1 :=
      (Real.sqrt_le_sqrt (by nlinarith : 1 - x ^ 2 ≤ 1)).trans_eq Real.sqrt_one
    have hb_pos : 0 < b := lt_of_lt_of_le hsq3_pos hb_ge
    have hsplit : Set.Ioc (Real.sqrt 3 / 2 : ℝ) (1 : ℝ) =
        Set.Ioc (Real.sqrt 3 / 2 : ℝ) b ∪ Set.Ioc b (1 : ℝ) :=
      (Set.Ioc_union_Ioc_eq_Ioc hb_ge hb_le).symm
    have hint_y : IntegrableOn (fun y => S.indicator (fun p : ℝ × ℝ => Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x, y))
        (Set.Ioc (Real.sqrt 3 / 2 : ℝ) (1 : ℝ)) volume := by
      have hbase : IntegrableOn (fun y : ℝ => Qy ((x : ℂ) + (y : ℂ) * I))
          (Set.Ioc (Real.sqrt 3 / 2 : ℝ) (1 : ℝ)) volume :=
        ((hQy_cont.comp (by fun_prop : Continuous fun t : ℝ => (x : ℂ) + (t : ℂ) * I).continuousOn
          (fun t ht => by simp; linarith [ht.1, hsq3_pos])).integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hmeas : MeasurableSet {y : ℝ | (x, y) ∈ S} :=
        hS_meas.preimage (measurable_const.prodMk measurable_id)
      have heq : (fun y => S.indicator (fun p : ℝ × ℝ => Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x, y)) =
          {y : ℝ | (x, y) ∈ S}.indicator (fun y => Qy ((x : ℂ) + (y : ℂ) * I)) := by
        ext y; by_cases hy : (x, y) ∈ S <;> simp [Set.indicator, hy]
      rw [heq]; exact hbase.indicator hmeas
    rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_y.mono_set (by rw [hsplit]; exact Set.subset_union_left))
      (hint_y.mono_set (by rw [hsplit]; exact Set.subset_union_right))]
    have hlow : (∫ y in Set.Ioc (Real.sqrt 3 / 2 : ℝ) b,
        S.indicator (fun p : ℝ × ℝ => Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x, y)) = 0 := by
      rw [MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have hnotS : (x, y) ∉ S := by
        show ¬(1 ≤ x ^ 2 + y ^ 2); nlinarith [hy.1, hy.2, hsq3_pos, hb_sq]
      exact Set.indicator_of_notMem hnotS _
    have hhigh : (∫ y in Set.Ioc b (1 : ℝ),
        S.indicator (fun p : ℝ × ℝ => Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x, y)) =
        P ((x : ℂ) + ((1 : ℝ) : ℂ) * I) - P ((x : ℂ) + (b : ℂ) * I) := by
      have hcongr : (∫ y in Set.Ioc b (1 : ℝ),
          S.indicator (fun p : ℝ × ℝ => Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) (x, y)) =
          ∫ y in Set.Ioc b (1 : ℝ), Qy ((x : ℂ) + (y : ℂ) * I) :=
        setIntegral_congr_fun measurableSet_Ioc fun y hy =>
          Set.indicator_of_mem (show (x, y) ∈ S from by
            show 1 ≤ x ^ 2 + y ^ 2; nlinarith [hy.1, hb_pos, hb_sq]) _
      rw [hcongr, ← intervalIntegral.integral_of_le hb_le]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y hy => hPy x y (by rw [Set.uIcc_of_le hb_le] at hy; linarith [hy.1, hb_pos])) ?_
      exact (hQy_cont.comp (by fun_prop : Continuous fun t : ℝ => (x : ℂ) + (t : ℂ) * I).continuousOn
        (fun t ht => by rw [Set.uIcc_of_le hb_le] at ht; simp; linarith [ht.1, hb_pos])).intervalIntegrable
    rw [hlow, zero_add, hhigh]
  rw [h1, h2, add_comm]

private lemma green_identity_domain_real {P Q Px Qy : ℂ → ℝ}
    (hP_cont : ContinuousOn P {z : ℂ | 0 < z.im})
    (hQ_cont : ContinuousOn Q {z : ℂ | 0 < z.im})
    (hPx_cont : ContinuousOn Px {z : ℂ | 0 < z.im})
    (hQy_cont : ContinuousOn Qy {z : ℂ | 0 < z.im})
    (hQx : ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => Q ((t : ℂ) + (y : ℂ) * I)) (Px ((x : ℂ) + (y : ℂ) * I)) x)
    (hPy : ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => P ((x : ℂ) + (t : ℂ) * I)) (Qy ((x : ℂ) + (y : ℂ) * I)) y)
    {Y : ℝ} (hY : 1 < Y) :
    (∫ p in truncFD Y, (Px ((p.1 : ℂ) + (p.2 : ℂ) * I) + Qy ((p.1 : ℂ) + (p.2 : ℂ) * I))) =
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P ((x : ℂ) + (Y : ℂ) * I)) +
    (∫ y in (Real.sqrt 3 / 2 : ℝ)..Y,
      (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) -
    (∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
      (Real.cos θ * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
       Real.sin θ * P ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))) := by
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq3_lt1 : Real.sqrt 3 / 2 < 1 := by
    have h1 : Real.sqrt 3 < 2 := (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq hsq4
    linarith
  have hrect := green_rect_real hPx_cont hQy_cont hQx hPy hY
  have hbot := green_bot_real hPx_cont hQy_cont hQx hPy
  let R_top : Set (ℝ × ℝ) := Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (1 : ℝ) Y
  let R_bot : Set (ℝ × ℝ) :=
    (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (Real.sqrt 3 / 2 : ℝ) (1 : ℝ)) ∩
      {p : ℝ × ℝ | 1 ≤ p.1 ^ 2 + p.2 ^ 2}
  have hunion : truncFD Y = R_bot ∪ R_top := by
    ext ⟨x, y⟩
    simp only [truncFD, R_bot, R_top, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨hx, hy1, hy2⟩, hnorm⟩
      by_cases h1 : y ≤ 1
      · exact Or.inl ⟨⟨hx, hy1, h1⟩, hnorm⟩
      · exact Or.inr ⟨hx, not_le.mp h1, hy2⟩
    · rintro (⟨⟨hx, hy1, hy2⟩, hnorm⟩ | ⟨hx, hy1, hy2⟩)
      · exact ⟨⟨hx, hy1, hy2.trans hY.le⟩, hnorm⟩
      · exact ⟨⟨hx, lt_trans hsq3_lt1 hy1, hy2⟩, by nlinarith [sq_nonneg x]⟩
  have hdisj : Disjoint R_bot R_top := by
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨⟨_, _, hy1⟩, _⟩ ⟨_, hy2, _⟩; linarith
  have hmap_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) := by fun_prop
  have hint_top : IntegrableOn (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I) + Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) R_top volume :=
    (((hPx_cont.add hQy_cont).comp hmap_cont.continuousOn (fun p hp => by simp; linarith [hp.2.1])).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hint_bot : IntegrableOn (fun p : ℝ × ℝ => Px ((p.1 : ℂ) + (p.2 : ℂ) * I) + Qy ((p.1 : ℂ) + (p.2 : ℂ) * I)) R_bot volume :=
    ((((hPx_cont.add hQy_cont).comp hmap_cont.continuousOn (fun p hp => by simp; linarith [hp.2.1])).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)).mono_set Set.inter_subset_left
  have hdom : (∫ p in truncFD Y, (Px ((p.1 : ℂ) + (p.2 : ℂ) * I) + Qy ((p.1 : ℂ) + (p.2 : ℂ) * I))) =
      (∫ p in R_bot, (Px ((p.1 : ℂ) + (p.2 : ℂ) * I) + Qy ((p.1 : ℂ) + (p.2 : ℂ) * I))) +
      (∫ p in R_top, (Px ((p.1 : ℂ) + (p.2 : ℂ) * I) + Qy ((p.1 : ℂ) + (p.2 : ℂ) * I))) := by
    rw [hunion, setIntegral_union hdisj (measurableSet_Ioc.prod measurableSet_Ioc) hint_bot hint_top]
  have hsin_pos_arc : ∀ θ ∈ Set.uIcc (π / 3 : ℝ) (2 * π / 3 : ℝ), 0 < Real.sin θ := by
    intro θ hθ
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos, hθ.2])
  have harc_P :
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P ((x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I)) =
      ∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        Real.sin θ * P ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) := by
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := π / 3) (b := 2 * π / 3)
      (f := Real.cos) (f' := fun θ => -Real.sin θ)
      (g := fun x => P ((x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I))
      (fun θ _ => Real.hasDerivAt_cos θ)
      (by fun_prop : Continuous fun θ => -Real.sin θ).continuousOn
      (by
        refine hP_cont.comp (by fun_prop : Continuous fun x : ℝ =>
          (x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I).continuousOn ?_
        rintro x ⟨θ, hθ, rfl⟩
        have hsin := hsin_pos_arc θ hθ
        have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
          rw [← Real.sin_sq_add_cos_sq θ, add_sub_cancel_right, Real.sqrt_sq hsin.le]
        show 0 < ((Real.cos θ : ℂ) + (Real.sqrt (1 - Real.cos θ ^ 2) : ℂ) * I).im
        rw [hsq]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
        exact hsin)
    have hcos_l : Real.cos (π / 3) = 1 / 2 := Real.cos_pi_div_three
    have hcos_r : Real.cos (2 * π / 3) = -1 / 2 := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    rw [hcos_l, hcos_r, intervalIntegral.integral_symm (-1 / 2 : ℝ) (1 / 2 : ℝ)] at hsub
    have hlhs : (∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        ((fun x : ℝ => P ((x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I)) ∘ Real.cos) θ * (-Real.sin θ)) =
        -(∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
          Real.sin θ * P ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      have hsin := hsin_pos_arc θ hθ
      have hsq : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
        rw [← Real.sin_sq_add_cos_sq θ, add_sub_cancel_right, Real.sqrt_sq hsin.le]
      simp only [Function.comp_apply, hsq]; ring
    rw [hlhs] at hsub; linarith
  have harc_Qr :
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ), Q ((Real.sqrt (1 - y ^ 2) : ℂ) + (y : ℂ) * I)) =
      ∫ θ in (π / 3 : ℝ)..(π / 2 : ℝ),
        Real.cos θ * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) := by
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := π / 3) (b := π / 2)
      (f := Real.sin) (f' := Real.cos)
      (g := fun y => Q ((Real.sqrt (1 - y ^ 2) : ℂ) + (y : ℂ) * I))
      (fun θ _ => Real.hasDerivAt_sin θ) Real.continuous_cos.continuousOn
      (by
        refine hQ_cont.comp (by fun_prop : Continuous fun y : ℝ =>
          (Real.sqrt (1 - y ^ 2) : ℂ) + (y : ℂ) * I).continuousOn ?_
        rintro y ⟨θ, hθ, rfl⟩
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have hsin : 0 < Real.sin θ :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos, hθ.2])
        show 0 < ((Real.sqrt (1 - Real.sin θ ^ 2) : ℂ) + (Real.sin θ : ℂ) * I).im
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
        exact hsin)
    rw [Real.sin_pi_div_three, Real.sin_pi_div_two] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hcos_nn : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have hsq : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
      rw [← Real.sin_sq_add_cos_sq θ, add_sub_cancel_left, Real.sqrt_sq hcos_nn]
    simp only [Function.comp_apply, hsq, mul_comm]
  have harc_Ql :
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ), Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)) =
      -(∫ θ in (π / 2 : ℝ)..(2 * π / 3 : ℝ),
        Real.cos θ * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) := by
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := π / 2) (b := 2 * π / 3)
      (f := Real.sin) (f' := Real.cos)
      (g := fun y => Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I))
      (fun θ _ => Real.hasDerivAt_sin θ) Real.continuous_cos.continuousOn
      (by
        refine hQ_cont.comp (by fun_prop : Continuous fun y : ℝ =>
          ((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I).continuousOn ?_
        rintro y ⟨θ, hθ, rfl⟩
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have hsin : 0 < Real.sin θ :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos, hθ.2])
        show 0 < (((-Real.sqrt (1 - Real.sin θ ^ 2) : ℝ) : ℂ) + (Real.sin θ : ℂ) * I).im
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
        exact hsin)
    have hsin23 : Real.sin (2 * π / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [Real.sin_pi_div_two, hsin23, intervalIntegral.integral_symm (Real.sqrt 3 / 2 : ℝ) (1 : ℝ)] at hsub
    have hcongr : (∫ θ in (π / 2 : ℝ)..(2 * π / 3 : ℝ),
        ((fun y : ℝ => Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)) ∘ Real.sin) θ * Real.cos θ) =
        ∫ θ in (π / 2 : ℝ)..(2 * π / 3 : ℝ),
          Real.cos θ * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos_np : Real.cos θ ≤ 0 := by
        have h1 : 0 ≤ Real.cos (π - θ) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.2], by linarith [Real.pi_pos, hθ.1]⟩
        rw [Real.cos_pi_sub] at h1; linarith
      have hsq : Real.sqrt (1 - Real.sin θ ^ 2) = -Real.cos θ := by
        rw [← Real.sin_sq_add_cos_sq θ, add_sub_cancel_left,
          show Real.cos θ ^ 2 = (-Real.cos θ) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      simp only [Function.comp_apply, hsq, neg_neg, mul_comm]
    rw [hcongr] at hsub; linarith
  have hQ_arc_merge :
      (∫ θ in (π / 3 : ℝ)..(π / 2 : ℝ),
        Real.cos θ * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) +
      (∫ θ in (π / 2 : ℝ)..(2 * π / 3 : ℝ),
        Real.cos θ * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) =
      ∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        Real.cos θ * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) := by
    have hcont : ContinuousOn (fun θ : ℝ => Real.cos θ * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))
        (Set.Icc (π / 3 : ℝ) (2 * π / 3 : ℝ)) :=
      Real.continuous_cos.continuousOn.mul
        (hQ_cont.comp (by fun_prop : Continuous fun θ : ℝ => (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I).continuousOn fun θ hθ => by
          show 0 < ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I).im
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
            Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
          exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos, hθ.2]))
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont.mono (by rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; exact Set.Icc_subset_Icc_right (by linarith [Real.pi_pos]))).intervalIntegrable
      (hcont.mono (by rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; exact Set.Icc_subset_Icc_left (by linarith [Real.pi_pos]))).intervalIntegrable
  have harc_sum :
      (∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        Real.cos θ * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) +
      (∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        Real.sin θ * P ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) =
      ∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        (Real.cos θ * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
         Real.sin θ * P ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) := by
    have hcontQ : ContinuousOn (fun θ : ℝ => Real.cos θ * Q ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))
        (Set.uIcc (π / 3 : ℝ) (2 * π / 3 : ℝ)) :=
      Real.continuous_cos.continuousOn.mul
        (hQ_cont.comp (by fun_prop : Continuous fun θ : ℝ => (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I).continuousOn fun θ hθ => by
          show 0 < ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I).im
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
            Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
          exact hsin_pos_arc θ hθ)
    have hcontP : ContinuousOn (fun θ : ℝ => Real.sin θ * P ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))
        (Set.uIcc (π / 3 : ℝ) (2 * π / 3 : ℝ)) :=
      Real.continuous_sin.continuousOn.mul
        (hP_cont.comp (by fun_prop : Continuous fun θ : ℝ => (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I).continuousOn fun θ hθ => by
          show 0 < ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I).im
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
            Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]
          exact hsin_pos_arc θ hθ)
    exact (intervalIntegral.integral_add hcontQ.intervalIntegrable hcontP.intervalIntegrable).symm
  have hside_merge :
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ),
        (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) +
      (∫ y in (1 : ℝ)..Y,
        (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) =
      ∫ y in (Real.sqrt 3 / 2 : ℝ)..Y,
        (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hcont : ContinuousOn (fun y : ℝ =>
        Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))
        (Set.Icc (Real.sqrt 3 / 2 : ℝ) Y) :=
      (hQ_cont.comp (by fun_prop : Continuous fun y : ℝ => ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).continuousOn fun y hy => by simp; linarith [hy.1, hsq3_pos]).sub
        (hQ_cont.comp (by fun_prop : Continuous fun y : ℝ => ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).continuousOn fun y hy => by simp; linarith [hy.1, hsq3_pos])
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont.mono (by rw [Set.uIcc_of_le hsq3_lt1.le]; exact Set.Icc_subset_Icc_right hY.le)).intervalIntegrable
      (hcont.mono (by rw [Set.uIcc_of_le hY.le]; exact Set.Icc_subset_Icc_left hsq3_lt1.le)).intervalIntegrable
  have hP_int_Y : IntervalIntegrable (fun x : ℝ => P ((x : ℂ) + (Y : ℂ) * I)) volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
    (hP_cont.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn fun _ _ => by simp; linarith).intervalIntegrable
  have hP_int_1 : IntervalIntegrable (fun x : ℝ => P ((x : ℂ) + ((1 : ℝ) : ℂ) * I)) volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
    (hP_cont.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + ((1 : ℝ) : ℂ) * I).continuousOn fun _ _ => by simp).intervalIntegrable
  have hP_int_arc : IntervalIntegrable (fun x : ℝ => P ((x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I))
      volume (-1 / 2 : ℝ) (1 / 2 : ℝ) :=
    (hP_cont.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (Real.sqrt (1 - x ^ 2) : ℂ) * I).continuousOn fun x hx => by
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hx
      simp [Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2] : 0 < 1 - x ^ 2)]).intervalIntegrable
  have hbot_split :
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ),
        ((Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
         (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)))) =
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ),
        (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) +
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ),
        Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)) -
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..(1 : ℝ),
        Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)) := by
    have hi_side : IntervalIntegrable (fun y : ℝ =>
        Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))
        volume (Real.sqrt 3 / 2 : ℝ) (1 : ℝ) :=
      ((hQ_cont.comp (by fun_prop : Continuous fun y : ℝ => ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).continuousOn fun y hy => by
        rw [Set.uIcc_of_le hsq3_lt1.le] at hy; simp; linarith [hy.1, hsq3_pos]).sub
       (hQ_cont.comp (by fun_prop : Continuous fun y : ℝ => ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).continuousOn fun y hy => by
        rw [Set.uIcc_of_le hsq3_lt1.le] at hy; simp; linarith [hy.1, hsq3_pos])).intervalIntegrable
    have hi_l : IntervalIntegrable (fun y : ℝ =>
        Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I))
        volume (Real.sqrt 3 / 2 : ℝ) (1 : ℝ) :=
      (hQ_cont.comp (by fun_prop : Continuous fun y : ℝ => ((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I).continuousOn fun y hy => by
        rw [Set.uIcc_of_le hsq3_lt1.le] at hy; simp; linarith [hy.1, hsq3_pos]).intervalIntegrable
    have hi_r : IntervalIntegrable (fun y : ℝ =>
        Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I))
        volume (Real.sqrt 3 / 2 : ℝ) (1 : ℝ) :=
      (hQ_cont.comp (by fun_prop : Continuous fun y : ℝ => ((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I).continuousOn fun y hy => by
        rw [Set.uIcc_of_le hsq3_lt1.le] at hy; simp; linarith [hy.1, hsq3_pos]).intervalIntegrable
    have hrearr : (fun y : ℝ =>
        (Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
        (Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I))) =
        fun y : ℝ =>
          ((Q (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
           Q (((-Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I)) -
          Q (((Real.sqrt (1 - y ^ 2) : ℝ) : ℂ) + (y : ℂ) * I) := by
      ext y; ring
    rw [hrearr, intervalIntegral.integral_sub (hi_side.add hi_l) hi_r,
      intervalIntegral.integral_add hi_side hi_l]
  rw [intervalIntegral.integral_sub hP_int_Y hP_int_1] at hrect
  rw [intervalIntegral.integral_sub hP_int_1 hP_int_arc, hbot_split, harc_P, harc_Qr, harc_Ql] at hbot
  dsimp only [R_bot, R_top] at hdom
  linarith

/- Section 4: Boundary cancellation, smooth cutoff, and global Dirichlet energy bound -/

private def bumpCutoff (t : ℝ) : ℝ := 30 * (t - 1) ^ 2 * (2 - t) ^ 2

private def bumpCutoffDeriv (t : ℝ) : ℝ := 60 * (t - 1) * (2 - t) * (3 - 2 * t)

private lemma bumpCutoff_one : bumpCutoff 1 = 0 := by simp [bumpCutoff]
private lemma bumpCutoff_two : bumpCutoff 2 = 0 := by simp [bumpCutoff]

private lemma bumpCutoff_nonneg (t : ℝ) : 0 ≤ bumpCutoff t := by
  unfold bumpCutoff; positivity

private lemma hasDerivAt_bumpCutoff (t : ℝ) : HasDerivAt bumpCutoff (bumpCutoffDeriv t) t := by
  have h1 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t :=
    ((hasDerivAt_id t).sub_const 1).pow 2
  have h2 : HasDerivAt (fun x : ℝ => (2 - x) ^ 2) (2 * (2 - t) ^ 1 * (-1)) t := by
    have hsub : HasDerivAt (fun x : ℝ => 2 - x) (-1) t :=
      ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by norm_num)
    exact hsub.pow 2
  exact ((h1.const_mul (30 : ℝ)).mul h2).congr_deriv (by unfold bumpCutoffDeriv; ring)

private lemma integral_bumpCutoff : (∫ t in (1 : ℝ)..(2 : ℝ), bumpCutoff t) = 1 := by
  have hF : ∀ t : ℝ, HasDerivAt
      (fun x : ℝ => 6 * x ^ 5 - 45 * x ^ 4 + 130 * x ^ 3 - 180 * x ^ 2 + 120 * x)
      (bumpCutoff t) t := by
    intro t
    have h := ((((hasDerivAt_pow 5 t).const_mul (6 : ℝ)).sub
      ((hasDerivAt_pow 4 t).const_mul (45 : ℝ))).add
      ((hasDerivAt_pow 3 t).const_mul (130 : ℝ))).sub
      ((hasDerivAt_pow 2 t).const_mul (180 : ℝ)) |>.add
      ((hasDerivAt_id t).const_mul (120 : ℝ))
    exact h.congr_deriv (by unfold bumpCutoff; ring)
  have hcont : Continuous bumpCutoff := by unfold bumpCutoff; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hcont.intervalIntegrable 1 2)]
  norm_num

private lemma abs_bumpCutoffDeriv_le {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) :
    |bumpCutoffDeriv t| ≤ 60 := by
  unfold bumpCutoffDeriv
  have h1 : 0 ≤ t - 1 := by linarith
  have h2 : 0 ≤ 2 - t := by linarith
  have h3 : |3 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : (t - 1) * (2 - t) ≤ 1 := by nlinarith
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 60),
    abs_of_nonneg h1, abs_of_nonneg h2]
  nlinarith [mul_nonneg h1 h2]

private lemma setLIntegral_uhp_eq_prod {S : Set ℍ} (hS : MeasurableSet S)
    {F : ℂ → ℝ} (hF_meas : Measurable (fun τ : ℍ => ENNReal.ofReal (F (τ : ℂ)))) :
    ∫⁻ τ in S, ENNReal.ofReal (F (τ : ℂ)) ∂(volume : Measure ℍ) =
      ∫⁻ p : ℝ × ℝ in (Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) '' S,
        ENNReal.ofReal (F ((p.1 : ℂ) + (p.2 : ℂ) * I) / p.2 ^ 2) := by
  let e : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd
  have he_symm : ∀ p : ℝ × ℝ, e.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := fun p => by
    apply Complex.ext <;> simp [e]
  have hmp : MeasurePreserving e.symm volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hmp_coe : MeasurePreserving UpperHalfPlane.coe
      (volume.comap UpperHalfPlane.coe) (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have hdens : (volume : Measure ℍ) = (volume.comap UpperHalfPlane.coe).withDensity
      fun z => (((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 : NNReal) : ENNReal) :=
    UpperHalfPlane.volume_def
  have hdens_meas : Measurable
      (fun z : ℍ => (((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 : NNReal) : ENNReal)) := by
    refine Measurable.coe_nnreal_ennreal (Measurable.pow_const ?_ 2)
    exact measurable_const.div (UpperHalfPlane.continuous_im.measurable.subtype_mk)
  let gC : ℂ → ENNReal := fun z => ENNReal.ofReal (F z / z.im ^ 2)
  have hstep1 : ∫⁻ τ in S, ENNReal.ofReal (F (τ : ℂ)) ∂(volume : Measure ℍ) =
      ∫⁻ z in UpperHalfPlane.coe '' S, gC z := by
    rw [hdens, setLIntegral_withDensity_eq_setLIntegral_mul _ hdens_meas hF_meas hS]
    have hsub_rng : UpperHalfPlane.coe '' S ⊆ Set.range UpperHalfPlane.coe :=
      Set.image_subset_range _ _
    rw [← Set.inter_eq_self_of_subset_left hsub_rng,
      ← Measure.restrict_restrict' UpperHalfPlane.measurableEmbedding_coe.measurableSet_range,
      ← hmp_coe.setLIntegral_comp_emb UpperHalfPlane.measurableEmbedding_coe]
    refine setLIntegral_congr_fun hS fun τ _ => ?_
    simp only [gC, div_eq_mul_inv, Pi.mul_apply]
    rw [ENNReal.ofReal_mul' (inv_nonneg.mpr (sq_nonneg _)), mul_comm]
    congr 1
    rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (sq_nonneg _))]
    congr 1; ext; simp [sq]
  have himg : e.symm '' ((e ∘ UpperHalfPlane.coe) '' S) = UpperHalfPlane.coe '' S := by
    ext z
    simp only [Set.mem_image, Function.comp_apply, exists_exists_and_eq_and,
      MeasurableEquiv.symm_apply_apply]
  have hmeas_img : MeasurableSet ((e ∘ UpperHalfPlane.coe) '' S) := by
    rw [Set.image_comp]
    exact e.measurableEmbedding.measurableSet_image.mpr
      (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hS)
  rw [hstep1, ← himg, ← hmp.setLIntegral_comp_emb e.symm.measurableEmbedding]
  refine setLIntegral_congr_fun hmeas_img fun p _ => ?_
  simp [gC, he_symm p]

private lemma measurableSet_fd : MeasurableSet ModularGroup.fd := by
  have h1 : IsClosed {z : ℍ | 1 ≤ Complex.normSq (z : ℂ)} :=
    isClosed_le continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)
  have h2 : IsClosed {z : ℍ | |(z : ℂ).re| ≤ 1 / 2} :=
    isClosed_le (continuous_abs.comp (Complex.continuous_re.comp UpperHalfPlane.continuous_coe))
      continuous_const
  exact (h1.inter h2).measurableSet

private lemma fd_prod_image :
    (Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) '' ModularGroup.fd =
      {p : ℝ × ℝ | -1 / 2 ≤ p.1 ∧ p.1 ≤ 1 / 2 ∧ Real.sqrt 3 / 2 ≤ p.2 ∧ 1 ≤ p.1 ^ 2 + p.2 ^ 2} := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨τ, hτ, hEq⟩
    have hx : (τ : ℂ).re = x := by simpa using congrArg Prod.fst hEq
    have hy : (τ : ℂ).im = y := by simpa using congrArg Prod.snd hEq
    have hnorm : 1 ≤ x ^ 2 + y ^ 2 := by
      have h1 : 1 ≤ Complex.normSq (τ : ℂ) := hτ.1
      rw [Complex.normSq_apply, hx, hy] at h1; linarith
    have habs : -1 / 2 ≤ x ∧ x ≤ 1 / 2 := by
      have h2 : |(τ : ℂ).re| ≤ 1 / 2 := hτ.2
      rw [hx, abs_le] at h2
      exact ⟨by linarith, h2.2⟩
    have hypos : 0 < y := hy ▸ τ.im_pos
    have hsq3 : Real.sqrt 3 / 2 ≤ y := by
      have h1 : 3 / 4 ≤ y ^ 2 := by nlinarith [habs.1, habs.2, hnorm]
      have hsq4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h2 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
        rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), hsq4]
      rw [← h2, ← Real.sqrt_sq hypos.le]
      exact Real.sqrt_le_sqrt h1
    exact ⟨habs.1, habs.2, hsq3, hnorm⟩
  · rintro ⟨hx1, hx2, hy3, hnorm⟩
    have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy3
    let τ : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, by simp [hypos]⟩
    refine ⟨τ, ⟨?_, ?_⟩, ?_⟩
    · change 1 ≤ Complex.normSq ((x : ℂ) + (y : ℂ) * I)
      rw [Complex.normSq_apply]; simp; linarith
    · change |((x : ℂ) + (y : ℂ) * I).re| ≤ 1 / 2
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, abs_le]
      exact ⟨by linarith, hx2⟩
    · ext <;> simp [τ]

private lemma fd_prod_diff_iUnion_null :
    volume (((Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) '' ModularGroup.fd) \
      ⋃ n : ℕ, truncFD ((n : ℝ) + 2)) = 0 := by
  have hsub : ((Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) '' ModularGroup.fd) \
      (⋃ n : ℕ, truncFD ((n : ℝ) + 2)) ⊆
      ({(-1 / 2 : ℝ)} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(Real.sqrt 3 / 2 : ℝ)}) := by
    rw [fd_prod_image]
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2, hy3, hnorm⟩, hnot⟩
    by_cases hxe : x = -1 / 2
    · exact Or.inl ⟨hxe, trivial⟩
    · by_cases hye : y = Real.sqrt 3 / 2
      · exact Or.inr ⟨trivial, hye⟩
      · exfalso
        apply hnot
        refine Set.mem_iUnion.mpr ⟨Nat.ceil y, ?_⟩
        refine ⟨⟨⟨lt_of_le_of_ne hx1 (Ne.symm hxe), hx2⟩,
          ⟨lt_of_le_of_ne hy3 (Ne.symm hye), by linarith [Nat.le_ceil y]⟩⟩, hnorm⟩
  have hnull1 : volume (({(-1 / 2 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hnull2 : volume ((Set.univ : Set ℝ) ×ˢ ({(Real.sqrt 3 / 2 : ℝ)} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  exact measure_mono_null hsub (measure_union_null hnull1 hnull2)

private lemma energy_green_sum {N : ℕ} [NeZero N]
    [Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)]
    {f : ℂ → ℂ} {lam : ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_inv : ∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hf_eig : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = lam • f (z : ℂ))
    {Y : ℝ} (hY : 1 < Y) :
    let u : SL(2, ℤ) → ℂ → ℝ := fun g z => (f (mobiusC g z)).re
    ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      (∫ p in truncFD Y,
        ((fderiv ℝ (u (Quotient.out q)) ((p.1 : ℂ) + (p.2 : ℂ) * I) 1 ^ 2 +
          fderiv ℝ (u (Quotient.out q)) ((p.1 : ℂ) + (p.2 : ℂ) * I) I ^ 2) -
         lam * (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2))) =
    ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        u (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I) *
          fderiv ℝ (u (Quotient.out q)) ((x : ℂ) + (Y : ℂ) * I) I := by
  intro u
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let ux : SL(2, ℤ) → ℂ → ℝ := fun g z => fderiv ℝ (u g) z 1
  let uy : SL(2, ℤ) → ℂ → ℝ := fun g z => fderiv ℝ (u g) z I
  let uxx : SL(2, ℤ) → ℂ → ℝ := fun g z => fderiv ℝ (ux g) z 1
  let uyy : SL(2, ℤ) → ℂ → ℝ := fun g z => fderiv ℝ (uy g) z I
  let P : SL(2, ℤ) → ℂ → ℝ := fun g z => u g z * uy g z
  let Q : SL(2, ℤ) → ℂ → ℝ := fun g z => u g z * ux g z
  let Px : SL(2, ℤ) → ℂ → ℝ := fun g z => ux g z ^ 2 + u g z * uxx g z
  let Qy : SL(2, ℤ) → ℂ → ℝ := fun g z => uy g z ^ 2 + u g z * uyy g z
  have hu_smooth : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (u g) {z : ℂ | 0 < z.im} := fun g =>
    Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_comp_mobiusC hf_smooth g)
  have hux_smooth : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (ux g) {z : ℂ | 0 < z.im} := fun g => by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (u g)) {z : ℂ | 0 < z.im} :=
      fun z hz => (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ) : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hfd
  have huy_smooth : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (uy g) {z : ℂ | 0 < z.im} := fun g => by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (u g)) {z : ℂ | 0 < z.im} :=
      fun z hz => (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ I : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hfd
  have huxx_cont : ∀ g : SL(2, ℤ), ContinuousOn (uxx g) {z : ℂ | 0 < z.im} := fun g => by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (ux g)) {z : ℂ | 0 < z.im} :=
      fun z hz => (((hux_smooth g).contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ) : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hfd).continuousOn
  have huyy_cont : ∀ g : SL(2, ℤ), ContinuousOn (uyy g) {z : ℂ | 0 < z.im} := fun g => by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (uy g)) {z : ℂ | 0 < z.im} :=
      fun z hz => (((huy_smooth g).contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
    exact ((ContinuousLinearMap.apply ℝ ℝ I : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hfd).continuousOn
  have hdu_x : ∀ g : SL(2, ℤ), ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => u g ((t : ℂ) + (y : ℂ) * I)) (ux g ((x : ℂ) + (y : ℂ) * I)) x := fun g x y hy => by
    have hz : ((x : ℂ) + (y : ℂ) * I) ∈ {z : ℂ | 0 < z.im} := by simp [hy]
    have hfd : HasFDerivAt (u g) (fderiv ℝ (u g) ((x : ℂ) + (y : ℂ) * I)) ((x : ℂ) + (y : ℂ) * I) :=
      (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) 1 x := by
      simpa using Complex.ofRealCLM.hasDerivAt.add_const ((y : ℂ) * I)
    exact HasFDerivAt.comp_hasDerivAt (l := u g) x hfd hline
  have hdu_y : ∀ g : SL(2, ℤ), ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => u g ((x : ℂ) + (t : ℂ) * I)) (uy g ((x : ℂ) + (y : ℂ) * I)) y := fun g x y hy => by
    have hz : ((x : ℂ) + (y : ℂ) * I) ∈ {z : ℂ | 0 < z.im} := by simp [hy]
    have hfd : HasFDerivAt (u g) (fderiv ℝ (u g) ((x : ℂ) + (y : ℂ) * I)) ((x : ℂ) + (y : ℂ) * I) :=
      (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I y := by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (x : ℂ)
    exact HasFDerivAt.comp_hasDerivAt (l := u g) y hfd hline
  have hdux_x : ∀ g : SL(2, ℤ), ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => ux g ((t : ℂ) + (y : ℂ) * I)) (uxx g ((x : ℂ) + (y : ℂ) * I)) x := fun g x y hy => by
    have hz : ((x : ℂ) + (y : ℂ) * I) ∈ {z : ℂ | 0 < z.im} := by simp [hy]
    have hfd : HasFDerivAt (ux g) (fderiv ℝ (ux g) ((x : ℂ) + (y : ℂ) * I)) ((x : ℂ) + (y : ℂ) * I) :=
      (((hux_smooth g).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) 1 x := by
      simpa using Complex.ofRealCLM.hasDerivAt.add_const ((y : ℂ) * I)
    exact hfd.comp_hasDerivAt x hline
  have hduy_y : ∀ g : SL(2, ℤ), ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => uy g ((x : ℂ) + (t : ℂ) * I)) (uyy g ((x : ℂ) + (y : ℂ) * I)) y := fun g x y hy => by
    have hz : ((x : ℂ) + (y : ℂ) * I) ∈ {z : ℂ | 0 < z.im} := by simp [hy]
    have hfd : HasFDerivAt (uy g) (fderiv ℝ (uy g) ((x : ℂ) + (y : ℂ) * I)) ((x : ℂ) + (y : ℂ) * I) :=
      (((huy_smooth g).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I y := by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (x : ℂ)
    exact hfd.comp_hasDerivAt y hline
  have hdiv_eq : ∀ g : SL(2, ℤ), ∀ z : ℂ, 0 < z.im →
      Px g z + Qy g z = (ux g z ^ 2 + uy g z ^ 2) - lam * (u g z ^ 2 / z.im ^ 2) := by
    intro g z hz
    let τ : ℍ := ⟨z, hz⟩
    have hlap := hypLaplacian_comp_mobiusC hf_smooth g τ
    rw [hf_eig (g • τ), ← mobiusC_eq_smul g τ] at hlap
    have hlap_re := congrArg Complex.re hlap
    simp only [Complex.smul_re, smul_eq_mul] at hlap_re
    have hfg : ContDiffAt ℝ 2 (fun w => f (mobiusC g w)) z :=
      ((contDiffOn_comp_mobiusC hf_smooth g).contDiffAt (hopen.mem_nhds hz)).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hre_lap : (Laplacian.laplacian (fun w => f (mobiusC g w)) z).re = uxx g z + uyy g z := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, Complex.add_re]
      have h2re : ∀ v : ℂ, (iteratedFDeriv ℝ 2 (fun w => f (mobiusC g w)) z ![v, v]).re =
          fderiv ℝ (fun w => fderiv ℝ (u g) w v) z v := by
        intro v
        have hcomp2 : iteratedFDeriv ℝ 2 (u g) z =
            Complex.reCLM.compContinuousMultilinearMap
              (iteratedFDeriv ℝ 2 (fun w => f (mobiusC g w)) z) :=
          Complex.reCLM.iteratedFDeriv_comp_left hfg le_rfl
        have heval := congrArg (fun M => M ![v, v]) hcomp2
        simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
          Complex.reCLM_apply] at heval
        rw [← heval, iteratedFDeriv_two_apply]
        have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ (u g)) z :=
          (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
        change _ = fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ) ∘ fderiv ℝ (u g)) z v
        rw [((ContinuousLinearMap.apply ℝ ℝ v : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).hasFDerivAt.comp z hdiff_fd.hasFDerivAt).fderiv]
        rfl
      rw [h2re 1, h2re I]
    rw [hre_lap] at hlap_re
    have hpde : uxx g z + uyy g z = -(lam / z.im ^ 2) * u g z := by
      have h1 : -(z.im ^ 2) * (uxx g z + uyy g z) = lam * u g z := hlap_re
      field_simp [hz.ne']
      linarith
    dsimp only [Px, Qy]
    linear_combination u g z * hpde
  have hu_rel : ∀ {g₁ g₂ : SL(2, ℤ)}, g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma N →
      ∀ z : ℂ, 0 < z.im → u g₂ z = u g₁ z := fun hrel _ hz =>
    congrArg Complex.re (gamma_right_mul_inv hf_inv hrel hz)
  have hfd_rel : ∀ {g₁ g₂ : SL(2, ℤ)}, g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma N →
      ∀ z : ℂ, 0 < z.im → fderiv ℝ (u g₂) z = fderiv ℝ (u g₁) z := fun hrel z hz =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => hu_rel hrel w hw)
  have hP_rel : ∀ {g₁ g₂ : SL(2, ℤ)}, g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma N →
      ∀ z : ℂ, 0 < z.im → P g₂ z = P g₁ z := fun hrel z hz => by
    dsimp only [P, uy]; rw [hu_rel hrel z hz, hfd_rel hrel z hz]
  have hQ_rel : ∀ {g₁ g₂ : SL(2, ℤ)}, g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma N →
      ∀ z : ℂ, 0 < z.im → Q g₂ z = Q g₁ z := fun hrel z hz => by
    dsimp only [Q, ux]; rw [hu_rel hrel z hz, hfd_rel hrel z hz]
  have hgreen_q : ∀ g : SL(2, ℤ),
      (∫ p in truncFD Y,
        ((ux g ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 + uy g ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2) -
         lam * (u g ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2))) =
      (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P g ((x : ℂ) + (Y : ℂ) * I)) +
      (∫ y in (Real.sqrt 3 / 2 : ℝ)..Y,
        (Q g (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) - Q g (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) -
      (∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        (Real.cos θ * Q g ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
         Real.sin θ * P g ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))) := by
    intro g
    have hcongr : (∫ p in truncFD Y,
        ((ux g ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 + uy g ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2) -
         lam * (u g ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2))) =
        ∫ p in truncFD Y, (Px g ((p.1 : ℂ) + (p.2 : ℂ) * I) + Qy g ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
      refine setIntegral_congr_fun (measurableSet_truncFD Y) fun p hp => ?_
      have hy : 0 < p.2 := lt_trans (by positivity) hp.1.2.1
      have him : ((p.1 : ℂ) + (p.2 : ℂ) * I).im = p.2 := by simp
      rw [hdiv_eq g _ (by simp [hy]), him]
    rw [hcongr]
    exact green_identity_domain_real
      ((hu_smooth g).continuousOn.mul (huy_smooth g).continuousOn)
      ((hu_smooth g).continuousOn.mul (hux_smooth g).continuousOn)
      (((hux_smooth g).continuousOn.pow 2).add ((hu_smooth g).continuousOn.mul (huxx_cont g)))
      (((huy_smooth g).continuousOn.pow 2).add ((hu_smooth g).continuousOn.mul (huyy_cont g)))
      (fun x y hy => ((hdu_x g x y hy).mul (hdux_x g x y hy)).congr_deriv
        (by dsimp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply]; ring))
      (fun x y hy => ((hdu_y g x y hy).mul (hduy_y g x y hy)).congr_deriv
        (by dsimp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply]; ring))
      hY
  have hside_zero : ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫ y in (Real.sqrt 3 / 2 : ℝ)..Y,
        (Q (Quotient.out q) (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) -
         Q (Quotient.out q) (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) = 0 := by
    have hsq3_pos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    have hsq3_ltY : Real.sqrt 3 / 2 < Y := by
      have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h1 : Real.sqrt 3 < 2 := (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq h4
      linarith
    have hQ_T : ∀ g : SL(2, ℤ), ∀ y : ℝ, 0 < y →
        Q g (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) =
        Q (g * ModularGroup.T) (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) := by
      intro g y hy
      have hz : 0 < (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I).im := by simp [hy]
      have huT : ∀ z : ℂ, 0 < z.im → u (g * ModularGroup.T) z = u g (z + 1) := fun z hz' => by
        dsimp only [u]; rw [mobiusC_mul g ModularGroup.T hz', mobiusC_T]
      have h12 : (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) + 1 = ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by
        push_cast; ring
      have hfdT : fderiv ℝ (u (g * ModularGroup.T)) (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) 1 =
          fderiv ℝ (u g) (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) 1 := by
        have hev : u (g * ModularGroup.T) =ᶠ[𝓝 (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)]
            fun z => u g (z + 1) :=
          Filter.eventually_of_mem (hopen.mem_nhds hz) fun z hz' => huT z hz'
        rw [hev.fderiv_eq]
        have hdu := (((hu_smooth g).contDiffAt (hopen.mem_nhds (show (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) ∈ {z : ℂ | 0 < z.im} by simp [hy]))).differentiableAt (by simp)).hasFDerivAt
        rw [← h12] at hdu
        have hfd_add : HasFDerivAt (fun z : ℂ => u g (z + 1))
            (fderiv ℝ (u g) (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))
            (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) := by
          have h1 := hdu.comp (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
            ((hasFDerivAt_id _).add_const (1 : ℂ))
          rw [ContinuousLinearMap.comp_id, h12] at h1
          exact h1
        rw [hfd_add.fderiv]
      dsimp only [Q, ux]; rw [hfdT, huT _ hz, h12]
    have hsplit : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        (∫ y in (Real.sqrt 3 / 2 : ℝ)..Y,
          (Q (Quotient.out q) (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) -
           Q (Quotient.out q) (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) =
        (∫ y in (Real.sqrt 3 / 2 : ℝ)..Y, Q (Quotient.out q) (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) -
        (∫ y in (Real.sqrt 3 / 2 : ℝ)..Y, Q (Quotient.out q) (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      intro q
      have hc : ∀ x0 : ℝ, IntervalIntegrable
          (fun y : ℝ => Q (Quotient.out q) ((x0 : ℂ) + (y : ℂ) * I))
          volume (Real.sqrt 3 / 2 : ℝ) Y := fun x0 =>
        (((hu_smooth _).continuousOn.mul (hux_smooth _).continuousOn).comp
          (by fun_prop : Continuous fun y : ℝ => (x0 : ℂ) + (y : ℂ) * I).continuousOn fun y hy => by
            rw [Set.uIcc_of_le hsq3_ltY.le] at hy; simp; linarith [hy.1, hsq3_pos]).intervalIntegrable
      exact intervalIntegral.integral_sub (hc (1 / 2)) (hc (-1 / 2))
    simp_rw [hsplit, Finset.sum_sub_distrib]
    let _ : (CongruenceSubgroup.Gamma N).Normal := CongruenceSubgroup.Gamma_normal N
    let eT : (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) ≃ (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) :=
      Equiv.mulRight (QuotientGroup.mk ModularGroup.T)
    have hbij : Function.Bijective
        (fun q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N =>
          (QuotientGroup.mk ((Quotient.out q) * ModularGroup.T) :
            SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)) := by
      have heq : (fun q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N =>
          (QuotientGroup.mk ((Quotient.out q) * ModularGroup.T) :
            SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)) = eT := by
        ext q
        rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']; rfl
      rw [heq]; exact eT.bijective
    have hreidx : ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        (∫ y in (Real.sqrt 3 / 2 : ℝ)..Y, Q (Quotient.out q) (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) =
        ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        (∫ y in (Real.sqrt 3 / 2 : ℝ)..Y, Q (Quotient.out q) (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      refine Fintype.sum_bijective _ hbij _ _ fun q => ?_
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hsq3_ltY.le] at hy
      have hypos : 0 < y := lt_of_lt_of_le hsq3_pos hy.1
      rw [hQ_T (Quotient.out q) y hypos]
      have hrel : ((Quotient.out q) * ModularGroup.T)⁻¹ *
          Quotient.out (QuotientGroup.mk ((Quotient.out q) * ModularGroup.T) :
            SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) ∈ CongruenceSubgroup.Gamma N := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      exact (hQ_rel hrel _ (by simp [hypos])).symm
    rw [hreidx, sub_self]
  have harc_zero : ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
        (Real.cos θ * Q (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
         Real.sin θ * P (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)) = 0 := by
    have harc_S : ∀ (g : SL(2, ℤ)) (θ : ℝ), 0 < Real.sin θ →
        Real.cos θ * Q (g * ModularGroup.S) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
        Real.sin θ * P (g * ModularGroup.S) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) =
        -(Real.cos (π - θ) * Q g ((Real.cos (π - θ) : ℂ) + (Real.sin (π - θ) : ℂ) * I) +
          Real.sin (π - θ) * P g ((Real.cos (π - θ) : ℂ) + (Real.sin (π - θ) : ℂ) * I)) := by
      intro g θ hsin
      set eθ : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I
      set eπθ : ℂ := (Real.cos (π - θ) : ℂ) + (Real.sin (π - θ) : ℂ) * I
      have heθ_im : 0 < eθ.im := by
        simp only [eθ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]; exact hsin
      have heπθ_im : 0 < eπθ.im := by
        simp only [eπθ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
          Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add, Real.sin_pi_sub]; exact hsin
      have hmobS_ray : ∀ r : ℝ, 0 < r →
          mobiusC ModularGroup.S ((r : ℂ) * eθ) = ((r⁻¹ : ℝ) : ℂ) * eπθ := by
        intro r hr
        rw [mobiusC_S]
        have hnorm : eθ * (-eπθ) = 1 := by
          simp only [eθ, eπθ, Real.cos_pi_sub, Real.sin_pi_sub]
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im,
              Complex.neg_im, Complex.one_re, mul_zero, mul_one, sub_zero, add_zero, zero_add,
              neg_neg]
            linarith [Real.sin_sq_add_cos_sq θ]
          · simp only [Complex.mul_im, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.add_im,
              Complex.neg_im, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
              neg_neg]
            ring
        have heθ_ne : eθ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hnorm; exact zero_ne_one hnorm
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        rw [div_eq_iff (mul_ne_zero hr_ne heθ_ne)]
        calc -(1 : ℂ) = -(eθ * (-eπθ)) := by rw [hnorm]
          _ = ((r : ℂ)⁻¹ * (r : ℂ)) * (eπθ * eθ) := by rw [inv_mul_cancel₀ hr_ne, one_mul]; ring
          _ = ((r⁻¹ : ℝ) : ℂ) * eπθ * ((r : ℂ) * eθ) := by push_cast; ring
      have hu_ray_ev : (fun r : ℝ => u (g * ModularGroup.S) ((r : ℂ) * eθ)) =ᶠ[𝓝 (1 : ℝ)]
          (fun r : ℝ => u g (((r⁻¹ : ℝ) : ℂ) * eπθ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with r hr
        have hrim : 0 < ((r : ℂ) * eθ).im := by
          simp only [eθ, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, zero_mul]
          exact mul_pos hr hsin
        dsimp only [u]; rw [mobiusC_mul g ModularGroup.S hrim, hmobS_ray r hr]
      have hu_eq : u (g * ModularGroup.S) eθ = u g eπθ := by simpa using hu_ray_ev.self_of_nhds
      have hd1 : HasDerivAt (fun r : ℝ => u (g * ModularGroup.S) ((r : ℂ) * eθ))
          (fderiv ℝ (u (g * ModularGroup.S)) eθ eθ) (1 : ℝ) := by
        have hfd : HasFDerivAt (u (g * ModularGroup.S))
            (fderiv ℝ (u (g * ModularGroup.S)) eθ) (((1 : ℝ) : ℂ) * eθ) := by
          simpa using (((hu_smooth (g * ModularGroup.S)).contDiffAt (hopen.mem_nhds heθ_im)).differentiableAt (by simp)).hasFDerivAt
        have hline : HasDerivAt (fun r : ℝ => (r : ℂ) * eθ) eθ (1 : ℝ) := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const eθ
        exact HasFDerivAt.comp_hasDerivAt (l := u (g * ModularGroup.S)) (1 : ℝ) hfd hline
      have hd2 : HasDerivAt (fun r : ℝ => u g (((r⁻¹ : ℝ) : ℂ) * eπθ))
          (-(fderiv ℝ (u g) eπθ eπθ)) (1 : ℝ) := by
        have hfd : HasFDerivAt (u g) (fderiv ℝ (u g) eπθ) ((((1 : ℝ)⁻¹ : ℝ) : ℂ) * eπθ) := by
          simpa using (((hu_smooth g).contDiffAt (hopen.mem_nhds heπθ_im)).differentiableAt (by simp)).hasFDerivAt
        have hline : HasDerivAt (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * eπθ) (-eπθ) (1 : ℝ) := by
          have hinv : HasDerivAt (fun r : ℝ => r⁻¹) (-1) (1 : ℝ) := by
            simpa using hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)
          have hclm : HasDerivAt (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ)) (-1 : ℂ) (1 : ℝ) :=
            (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hinv).congr_deriv (by simp)
          exact (hclm.mul_const eπθ).congr_deriv (by ring)
        exact (HasFDerivAt.comp_hasDerivAt (l := u g) (1 : ℝ) hfd hline).congr_deriv (by simp [map_neg])
      have hfd_neg : fderiv ℝ (u (g * ModularGroup.S)) eθ eθ = -(fderiv ℝ (u g) eπθ eπθ) :=
        (hd1.congr_of_eventuallyEq hu_ray_ev.symm).unique hd2
      have hlin : ∀ (h : SL(2, ℤ)) (φ : ℝ),
          fderiv ℝ (u h) ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I)
            ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I) =
          Real.cos φ * ux h ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I) +
          Real.sin φ * uy h ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I) := by
        intro h φ
        have hv : (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I =
            Real.cos φ • (1 : ℂ) + Real.sin φ • I := by simp [Complex.real_smul]
        conv_lhs => arg 2; rw [hv]
        rw [map_add, map_smul, map_smul]; rfl
      rw [hlin (g * ModularGroup.S) θ, hlin g (π - θ)] at hfd_neg
      dsimp only [Q, P]
      change Real.cos θ * (u (g * ModularGroup.S) eθ * ux (g * ModularGroup.S) eθ) +
          Real.sin θ * (u (g * ModularGroup.S) eθ * uy (g * ModularGroup.S) eθ) =
        -(Real.cos (π - θ) * (u g eπθ * ux g eπθ) + Real.sin (π - θ) * (u g eπθ * uy g eπθ))
      rw [hu_eq]
      linear_combination u g eπθ * hfd_neg
    have hS_int : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        (∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
          (Real.cos θ * Q (Quotient.out (QuotientGroup.mk ((Quotient.out q) * ModularGroup.S) :
              SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
           Real.sin θ * P (Quotient.out (QuotientGroup.mk ((Quotient.out q) * ModularGroup.S) :
              SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))) =
        -(∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
          (Real.cos θ * Q (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
           Real.sin θ * P (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))) := by
      intro q
      have hrel : ((Quotient.out q) * ModularGroup.S)⁻¹ *
          Quotient.out (QuotientGroup.mk ((Quotient.out q) * ModularGroup.S) :
            SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) ∈ CongruenceSubgroup.Gamma N := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      have hstep1 : (∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
          (Real.cos θ * Q (Quotient.out (QuotientGroup.mk ((Quotient.out q) * ModularGroup.S) :
              SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
           Real.sin θ * P (Quotient.out (QuotientGroup.mk ((Quotient.out q) * ModularGroup.S) :
              SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))) =
          -(∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
            (Real.cos (π - θ) * Q (Quotient.out q) ((Real.cos (π - θ) : ℂ) + (Real.sin (π - θ) : ℂ) * I) +
             Real.sin (π - θ) * P (Quotient.out q) ((Real.cos (π - θ) : ℂ) + (Real.sin (π - θ) : ℂ) * I))) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have hsin : 0 < Real.sin θ :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hθ.1]) (by linarith [Real.pi_pos, hθ.2])
        have him_θ : 0 < ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I).im := by
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one,
            Complex.ofReal_re, Complex.I_re, mul_zero, add_zero, zero_add]; exact hsin
        rw [hQ_rel hrel _ him_θ, hP_rel hrel _ him_θ, harc_S (Quotient.out q) θ hsin]
      rw [hstep1]; congr 1
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun φ : ℝ => Real.cos φ * Q (Quotient.out q) ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I) +
          Real.sin φ * P (Quotient.out q) ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I))
        π (a := π / 3) (b := 2 * π / 3)
      rw [show π - 2 * π / 3 = π / 3 by ring, show π - π / 3 = 2 * π / 3 by ring] at hsub
      exact hsub
    let _ : (CongruenceSubgroup.Gamma N).Normal := CongruenceSubgroup.Gamma_normal N
    let eS : (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) ≃ (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) :=
      Equiv.mulRight (QuotientGroup.mk ModularGroup.S)
    have hbij : Function.Bijective
        (fun q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N =>
          (QuotientGroup.mk ((Quotient.out q) * ModularGroup.S) :
            SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)) := by
      have heq : (fun q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N =>
          (QuotientGroup.mk ((Quotient.out q) * ModularGroup.S) :
            SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)) = eS := by
        ext q
        rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']; rfl
      rw [heq]; exact eS.bijective
    have hsum_neg : (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
          (Real.cos θ * Q (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
           Real.sin θ * P (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))) =
        -(∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
          (Real.cos θ * Q (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
           Real.sin θ * P (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))) := by
      rw [← Finset.sum_neg_distrib]
      exact (Fintype.sum_bijective _ hbij _ _ fun q => (hS_int q).symm).symm
    linarith
  have hsum_eq : ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N, ∫ p in truncFD Y,
          ((ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
            uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2) -
           lam * (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)) =
        (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) +
        (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N, ∫ y in (Real.sqrt 3 / 2 : ℝ)..Y,
          (Q (Quotient.out q) (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) -
           Q (Quotient.out q) (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I))) -
        (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N, ∫ θ in (π / 3 : ℝ)..(2 * π / 3 : ℝ),
          (Real.cos θ * Q (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) +
           Real.sin θ * P (Quotient.out q) ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I))) := by
    simp_rw [hgreen_q, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  exact hsum_eq.trans (by rw [hside_zero, harc_zero, add_zero, sub_zero])

private lemma global_energy_trunc_bound {N : ℕ} [NeZero N]
    [Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)]
    {f : ℂ → ℂ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_inv : ∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hf_L2 : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (hf_eig : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = lam • f (z : ℂ))
    {R : ℝ} (hR : 2 ≤ R) :
    let u : SL(2, ℤ) → ℂ → ℝ := fun g z => (f (mobiusC g z)).re
    let ux : SL(2, ℤ) → ℂ → ℝ := fun g z => fderiv ℝ (u g) z 1
    let uy : SL(2, ℤ) → ℂ → ℝ := fun g z => fderiv ℝ (u g) z I
    ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      (∫ p in truncFD R,
        (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
         uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) ≤
    lam * (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      (∫⁻ τ in ModularGroup.fd,
        ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ)).toReal) +
      120 * ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        (∫⁻ p in (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi R),
          ENNReal.ofReal (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)).toReal := by
  intro u ux uy
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let P : SL(2, ℤ) → ℂ → ℝ := fun g z => u g z * uy g z
  have hu_smooth : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (u g) {z : ℂ | 0 < z.im} := fun g =>
    Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_comp_mobiusC hf_smooth g)
  have hux_smooth : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (ux g) {z : ℂ | 0 < z.im} := fun g => by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (u g)) {z : ℂ | 0 < z.im} :=
      fun z hz => (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ) : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hfd
  have huy_smooth : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (uy g) {z : ℂ | 0 < z.im} := fun g => by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (u g)) {z : ℂ | 0 < z.im} :=
      fun z hz => (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ I : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hfd
  have hdu_y : ∀ g : SL(2, ℤ), ∀ x y : ℝ, 0 < y →
      HasDerivAt (fun t : ℝ => u g ((x : ℂ) + (t : ℂ) * I)) (uy g ((x : ℂ) + (y : ℂ) * I)) y := fun g x y hy => by
    have hz : ((x : ℂ) + (y : ℂ) * I) ∈ {z : ℂ | 0 < z.im} := by simp [hy]
    have hfd : HasFDerivAt (u g) (fderiv ℝ (u g) ((x : ℂ) + (y : ℂ) * I)) ((x : ℂ) + (y : ℂ) * I) :=
      (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I y := by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (x : ℂ)
    exact HasFDerivAt.comp_hasDerivAt (l := u g) y hfd hline
  let E : ℝ → ℝ := fun Y =>
    ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), u (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I) ^ 2
  have hE_deriv : ∀ Y : ℝ, 0 < Y →
      HasDerivAt E (2 * ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) Y := by
    intro Y hY
    rw [Finset.mul_sum]
    refine HasDerivAt.fun_sum fun q _ => ?_
    let ε : ℝ := Y / 2
    have hε_def : ε = Y / 2 := rfl
    have hε : 0 < ε := by positivity
    have hF'cont : ContinuousOn (fun p : ℝ × ℝ => 2 * P (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Y - ε) (Y + ε)) :=
      (continuousOn_const.mul ((hu_smooth _).continuousOn.mul (huy_smooth _).continuousOn)).comp
        (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I).continuousOn
        fun p hp => by simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.I_im, mul_one, Complex.ofReal_re, Complex.I_re, mul_zero,
          add_zero, zero_add]; linarith [hp.2.1, hε_def]
    obtain ⟨M_bd, hM_bd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'cont
    have hparam := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (E := ℝ) (μ := volume) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (x₀ := Y)
      (s := Metric.ball Y ε)
      (F := fun y x => u (Quotient.out q) ((x : ℂ) + (y : ℂ) * I) ^ 2)
      (F' := fun y x => 2 * P (Quotient.out q) ((x : ℂ) + (y : ℂ) * I))
      (bound := fun _ => max M_bd 0)
      (Metric.ball_mem_nhds Y hε)
      (by
        filter_upwards [Metric.ball_mem_nhds Y hε] with y hy
        have hypos : 0 < y := by
          have := Metric.mem_ball.mp hy; rw [Real.dist_eq, abs_lt] at this; linarith [hε_def]
        exact (((hu_smooth _).continuousOn.pow 2).comp
          (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * I).continuousOn
          fun _ _ => by simp [hypos]).aestronglyMeasurable measurableSet_uIoc)
      ((((hu_smooth _).continuousOn.pow 2).comp
        (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
        fun _ _ => by simp [hY]).intervalIntegrable)
      (((continuousOn_const.mul ((hu_smooth _).continuousOn.mul (huy_smooth _).continuousOn)).comp
        (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (Y : ℂ) * I).continuousOn
        fun _ _ => by simp [hY]).aestronglyMeasurable measurableSet_uIoc)
      (by
        filter_upwards with x hx y hy
        have hx' : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
          rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hx
          exact Set.Ioc_subset_Icc_self hx
        have hy' : y ∈ Set.Icc (Y - ε) (Y + ε) := by
          have := Metric.mem_ball.mp hy; rw [Real.dist_eq, abs_lt] at this
          exact ⟨by linarith, by linarith⟩
        exact (hM_bd (x, y) ⟨hx', hy'⟩).trans (le_max_left _ _))
      intervalIntegrable_const
      (by
        filter_upwards with x _ y hy
        have hypos : 0 < y := by
          have := Metric.mem_ball.mp hy; rw [Real.dist_eq, abs_lt] at this; linarith [hε_def]
        exact ((hdu_y (Quotient.out q) x y hypos).pow 2).congr_deriv (by dsimp only [P]; ring))).2
    simpa [intervalIntegral.integral_const_mul] using hparam
  have hM_fin : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫⁻ τ in ModularGroup.fd,
        ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ) < ⊤ := by
    intro q
    have h1 := (hf_L2 (Quotient.out q)).2
    rw [HasFiniteIntegral] at h1
    refine lt_of_le_of_lt ?_ h1
    refine setLIntegral_mono' measurableSet_fd fun τ _ => ?_
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [u]; rw [mobiusC_eq_smul]
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  let M_real : ℝ := ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
    (∫⁻ τ in ModularGroup.fd,
      ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ)).toReal
  have hcont_param : ∀ (G : ℂ → ℝ) (hG : ContinuousOn G {z : ℂ | 0 < z.im}) {R₀ : ℝ} (hR₀ : 2 ≤ R₀),
      ContinuousOn (fun Y : ℝ => ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G ((x : ℂ) + (Y : ℂ) * I))
        (Set.Icc R₀ (2 * R₀)) := by
    intro G hG R₀ hR₀
    refine continuousOn_of_forall_continuousAt fun Y hY => ?_
    have hYpos : 0 < Y := by linarith [hY.1]
    have hG2 : ContinuousOn (fun p : ℝ × ℝ => G ((p.1 : ℂ) + (p.2 : ℂ) * I))
        (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Y / 2) (Y + 1)) :=
      hG.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I).continuousOn
        fun p hp => by simp; linarith [hp.2.1, hYpos]
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG2
    have hball : Metric.ball Y (min (Y / 2) 1) ∈ 𝓝 Y :=
      Metric.ball_mem_nhds Y (lt_min (by positivity) zero_lt_one)
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ => max B 0) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hball] with y hy
      have hypos : 0 < y := by
        have := Metric.mem_ball.mp hy; rw [Real.dist_eq, abs_lt] at this
        linarith [min_le_left (Y / 2) 1]
      exact (hG.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * I).continuousOn
        fun _ _ => by simp [hypos]).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hball] with y hy
      filter_upwards with x hx
      rw [Set.uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hx
      have hd := Metric.mem_ball.mp hy; rw [Real.dist_eq, abs_lt] at hd
      have hy_mem : y ∈ Set.Icc (Y / 2) (Y + 1) :=
        ⟨by linarith [min_le_left (Y / 2) 1], by linarith [min_le_right (Y / 2) 1]⟩
      exact (hB (x, y) ⟨Set.Ioc_subset_Icc_self hx, hy_mem⟩).trans (le_max_left _ _)
    · filter_upwards with x _
      have hz : ((x : ℂ) + (Y : ℂ) * I) ∈ {z : ℂ | 0 < z.im} := by simp [hYpos]
      exact ContinuousAt.comp (f := fun y : ℝ => (x : ℂ) + (y : ℂ) * I)
        (hG.continuousAt (hopen.mem_nhds hz))
        (by fun_prop : Continuous fun y : ℝ => (x : ℂ) + (y : ℂ) * I).continuousAt
  change ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      (∫ p in truncFD R,
        (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
         uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) ≤
    lam * M_real +
      120 * ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        (∫⁻ p in (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi R),
          ENNReal.ofReal (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)).toReal
  have hRpos : 0 < R := by linarith
  have hR_le : R ≤ 2 * R := by linarith
  have hwt_int : (∫ Y in R..(2 * R), R⁻¹ * bumpCutoff (Y / R)) = 1 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div bumpCutoff hRpos.ne',
      div_self hRpos.ne', mul_div_cancel_right₀ 2 hRpos.ne', integral_bumpCutoff, smul_eq_mul,
      mul_one, inv_mul_cancel₀ hRpos.ne']
  have hE_cont : ContinuousOn E (Set.Icc R (2 * R)) :=
    continuousOn_finsetSum _ fun q _ => hcont_param _ ((hu_smooth _).continuousOn.pow 2) hR
  have hPsum_cont : ContinuousOn (fun Y : ℝ => ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I))
      (Set.Icc R (2 * R)) :=
    continuousOn_finsetSum _ fun q _ =>
      hcont_param _ ((hu_smooth _).continuousOn.mul (huy_smooth _).continuousOn) hR
  have hibp : (∫ Y in R..(2 * R), (R⁻¹ * bumpCutoff (Y / R)) *
      (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I))) =
      -(1 / (2 * R ^ 2)) * ∫ Y in R..(2 * R), bumpCutoffDeriv (Y / R) * E Y := by
    have hbcD_cont : Continuous (fun Y : ℝ => (2 * R ^ 2)⁻¹ * bumpCutoffDeriv (Y / R)) := by
      unfold bumpCutoffDeriv; fun_prop
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := R) (b := 2 * R)
      (u := fun Y => (2 * R)⁻¹ * bumpCutoff (Y / R))
      (u' := fun Y => (2 * R ^ 2)⁻¹ * bumpCutoffDeriv (Y / R))
      (v := E)
      (v' := fun Y => 2 * ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
          P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I))
      (fun Y _ => by
        have h := ((hasDerivAt_bumpCutoff (Y / R)).comp Y ((hasDerivAt_id Y).div_const R)).const_mul (2 * R)⁻¹
        exact h.congr_deriv (by field_simp [hRpos.ne']))
      (fun Y hY => hE_deriv Y (by rw [Set.uIcc_of_le hR_le] at hY; linarith [hY.1]))
      (hbcD_cont.intervalIntegrable R (2 * R))
      (((continuousOn_const.mul hPsum_cont).mono (by rw [Set.uIcc_of_le hR_le])).intervalIntegrable)
    rw [div_self hRpos.ne', mul_div_cancel_right₀ 2 hRpos.ne', bumpCutoff_one, bumpCutoff_two] at h1
    simp only [mul_zero, zero_mul, sub_zero] at h1
    have hlhs : (∫ Y in R..(2 * R), ((2 * R)⁻¹ * bumpCutoff (Y / R)) *
        (2 * ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I))) =
        ∫ Y in R..(2 * R), (R⁻¹ * bumpCutoff (Y / R)) *
          (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
            ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) :=
      intervalIntegral.integral_congr fun _ _ => by field_simp [hRpos.ne']
    rw [hlhs] at h1
    rw [h1]
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    ring
  have htail_bd : -(1 / (2 * R ^ 2)) * ∫ Y in R..(2 * R), bumpCutoffDeriv (Y / R) * E Y ≤
      120 * ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        (∫⁻ p in (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi R),
          ENNReal.ofReal (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)).toReal := by
    have h1 : -(1 / (2 * R ^ 2)) * ∫ Y in R..(2 * R), bumpCutoffDeriv (Y / R) * E Y ≤
        (1 / (2 * R ^ 2)) * ∫ Y in R..(2 * R), 60 * E Y := by
      have hstep : -(∫ Y in R..(2 * R), bumpCutoffDeriv (Y / R) * E Y) ≤
          ∫ Y in R..(2 * R), 60 * E Y := by
        rw [← intervalIntegral.integral_neg]
        have hbcD_c : Continuous (fun Y : ℝ => bumpCutoffDeriv (Y / R)) := by
          unfold bumpCutoffDeriv; fun_prop
        refine intervalIntegral.integral_mono_on hR_le
          (((hbcD_c.continuousOn.mul hE_cont).mono (by rw [Set.uIcc_of_le hR_le])).intervalIntegrable.neg)
          (((continuousOn_const.mul hE_cont).mono (by rw [Set.uIcc_of_le hR_le])).intervalIntegrable)
          fun Y hY => ?_
        have hE_nn : 0 ≤ E Y := Finset.sum_nonneg fun _ _ =>
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
        have hbd : |bumpCutoffDeriv (Y / R)| ≤ 60 :=
          abs_bumpCutoffDeriv_le ((one_le_div hRpos).mpr hY.1)
            ((div_le_iff₀ hRpos).mpr (by linarith [hY.2]))
        have hneg : -bumpCutoffDeriv (Y / R) ≤ 60 := (neg_le_abs _).trans hbd
        nlinarith
      have hpos : 0 ≤ 1 / (2 * R ^ 2) := by positivity
      nlinarith
    have h2 : (1 / (2 * R ^ 2)) * ∫ Y in R..(2 * R), 60 * E Y ≤
        120 * ∫ Y in R..(2 * R), E Y / Y ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
      have hmono : (∫ Y in R..(2 * R), E Y) ≤ ∫ Y in R..(2 * R), (4 * R ^ 2) * (E Y / Y ^ 2) := by
        refine intervalIntegral.integral_mono_on hR_le
          ((hE_cont.mono (by rw [Set.uIcc_of_le hR_le])).intervalIntegrable)
          (((continuousOn_const.mul (hE_cont.div (continuousOn_pow 2)
            fun Y hY => pow_ne_zero 2 (by linarith [hY.1]))).mono (by rw [Set.uIcc_of_le hR_le])).intervalIntegrable)
          fun Y hY => ?_
        have hE_nn : 0 ≤ E Y := Finset.sum_nonneg fun _ _ =>
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
        have hYpos : 0 < Y := by linarith [hY.1]
        have hY2 : Y ^ 2 ≤ 4 * R ^ 2 := by nlinarith [hY.1, hY.2]
        rw [mul_div_assoc', le_div_iff₀ (pow_pos hYpos 2)]
        nlinarith
      rw [intervalIntegral.integral_const_mul] at hmono
      have hpos : 0 ≤ 1 / (2 * R ^ 2) := by positivity
      calc (1 / (2 * R ^ 2)) * (60 * ∫ Y in R..(2 * R), E Y)
          ≤ (1 / (2 * R ^ 2)) * (60 * ((4 * R ^ 2) * ∫ Y in R..(2 * R), E Y / Y ^ 2)) := by nlinarith
        _ = 120 * ∫ Y in R..(2 * R), E Y / Y ^ 2 := by field_simp [hRpos.ne']; ring
    have h3 : (∫ Y in R..(2 * R), E Y / Y ^ 2) ≤
        ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          (∫⁻ p in (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi R),
            ENNReal.ofReal (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)).toReal := by
      have hsum_eq : (∫ Y in R..(2 * R), E Y / Y ^ 2) =
          ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
            ∫ Y in R..(2 * R),
              (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), u (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I) ^ 2) / Y ^ 2 := by
        simp_rw [E, Finset.sum_div]
        refine intervalIntegral.integral_finsetSum fun q _ => ?_
        have hc := hcont_param _ ((hu_smooth (Quotient.out q)).continuousOn.pow 2) hR
        exact ((hc.div (continuousOn_pow 2) fun Y hY => pow_ne_zero 2 (by linarith [hY.1])).mono
          (by rw [Set.uIcc_of_le hR_le])).intervalIntegrable
      rw [hsum_eq]
      refine Finset.sum_le_sum fun q _ => ?_
      let box := Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc R (2 * R)
      have hbox_int : IntegrableOn (fun p : ℝ × ℝ => u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)
          box volume :=
        ((((hu_smooth _).continuousOn.pow 2).comp
          (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I).continuousOn
          fun p hp => by simp; linarith [hp.2.1]).div (continuousOn_snd.pow 2)
          fun p hp => pow_ne_zero 2 (by linarith [hp.2.1])).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc) |>.mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      have hfub : (∫ Y in R..(2 * R),
          (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), u (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I) ^ 2) / Y ^ 2) =
          ∫ p in box, u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2 := by
        have hprod : (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))).prod
            (volume.restrict (Set.Ioc R (2 * R))) = volume.restrict box := Measure.prod_restrict _ _
        rw [← hprod, MeasureTheory.integral_prod_symm _ (hprod.symm ▸ hbox_int),
          intervalIntegral.integral_of_le hR_le]
        refine setIntegral_congr_fun measurableSet_Ioc fun Y _ => ?_
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), ← integral_div]
      rw [hfub, integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
        hbox_int.aestronglyMeasurable]
      have hsub : box ⊆ Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi R :=
        Set.prod_mono Subset.rfl (fun _ hy => hy.1)
      have hsub_fd : Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi R ⊆
          (Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) '' ModularGroup.fd := by
        rw [fd_prod_image]
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        have hy2 : 2 < y := lt_of_le_of_lt hR hy
        have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hsq3 : Real.sqrt 3 / 2 ≤ y := by
          have h1 : Real.sqrt 3 < 2 := (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq h4
          linarith
        exact ⟨hx.1.le, hx.2, hsq3, by nlinarith [sq_nonneg x]⟩
      have hlt_top : ∫⁻ p in (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi R),
          ENNReal.ofReal (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2) < ⊤ := by
        refine lt_of_le_of_lt (lintegral_mono_set hsub_fd) ?_
        have hmeas_u : Measurable (fun τ : ℍ => ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2)) :=
          Measurable.ennreal_ofReal ((((hu_smooth _).continuousOn.pow 2).comp_continuous
            UpperHalfPlane.continuous_coe fun τ => τ.im_pos).measurable)
        rw [← setLIntegral_uhp_eq_prod (F := fun z : ℂ => u (Quotient.out q) z ^ 2) measurableSet_fd hmeas_u]
        exact hM_fin q
      exact ENNReal.toReal_mono hlt_top.ne (lintegral_mono_set hsub)
    exact h1.trans (h2.trans (by linarith))
  have hlhs_ge : (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫ p in truncFD R,
          (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
           uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) - lam * M_real ≤
      ∫ Y in R..(2 * R), (R⁻¹ * bumpCutoff (Y / R)) *
        (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), P (Quotient.out q) ((x : ℂ) + (Y : ℂ) * I)) := by
      have hbc_c : Continuous (fun Y : ℝ => R⁻¹ * bumpCutoff (Y / R)) := by
        unfold bumpCutoff; fun_prop
      have hconst : ((∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
            ∫ p in truncFD R,
              (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
               uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) - lam * M_real) =
          ∫ Y in R..(2 * R), (R⁻¹ * bumpCutoff (Y / R)) *
            ((∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
              ∫ p in truncFD R,
                (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
                 uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) - lam * M_real) := by
        rw [intervalIntegral.integral_mul_const, hwt_int, one_mul]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hR_le
        ((hbc_c.mul continuous_const).intervalIntegrable R (2 * R))
        (((hbc_c.continuousOn.mul hPsum_cont).mono (by rw [Set.uIcc_of_le hR_le])).intervalIntegrable)
        fun Y hY => ?_
      have hY1 : 1 < Y := by linarith [hY.1]
      rw [← energy_green_sum hf_smooth hf_inv hf_eig hY1]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (inv_nonneg.mpr hRpos.le) (bumpCutoff_nonneg _))
      have hterm : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          (∫ p in truncFD R,
            (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
             uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) -
          lam * (∫⁻ τ in ModularGroup.fd,
            ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ)).toReal ≤
          ∫ p in truncFD Y,
            ((ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
              uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2) -
             lam * (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)) := by
        intro q
        have hcompact_sub : truncFD Y ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2 : ℝ) Y :=
          fun p hp => ⟨Set.Ioc_subset_Icc_self hp.1.1, Set.Ioc_subset_Icc_self hp.1.2⟩
        have hgrad_intY : IntegrableOn (fun p : ℝ × ℝ =>
            ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
            uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2) (truncFD Y) volume :=
          ((((hux_smooth _).continuousOn.pow 2).add ((huy_smooth _).continuousOn.pow 2)).comp
            (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I).continuousOn
            fun p hp => by simp; linarith [hp.2.1, (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)]).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc) |>.mono_set hcompact_sub
        have hu_intY : IntegrableOn (fun p : ℝ × ℝ =>
            u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2) (truncFD Y) volume :=
          ((((hu_smooth _).continuousOn.pow 2).comp
            (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I).continuousOn
            fun p hp => by simp; linarith [hp.2.1, (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)]).div
            (continuousOn_snd.pow 2) fun p hp =>
              pow_ne_zero 2 (by linarith [hp.2.1, (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)])).integrableOn_compact
            (isCompact_Icc.prod isCompact_Icc) |>.mono_set hcompact_sub
        rw [integral_sub hgrad_intY (hu_intY.const_mul lam), integral_const_mul]
        have hsubRY : truncFD R ⊆ truncFD Y := fun p hp => ⟨⟨hp.1.1, ⟨hp.1.2.1, hp.1.2.2.trans hY.1⟩⟩, hp.2⟩
        have hgrad_mono : (∫ p in truncFD R,
            (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
             uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) ≤
            ∫ p in truncFD Y,
              (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
               uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2) :=
          setIntegral_mono_set hgrad_intY
            (Filter.Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
            (Filter.Eventually.of_forall hsubRY)
        have hu_le : (∫ p in truncFD Y, u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2) ≤
            (∫⁻ τ in ModularGroup.fd,
              ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ)).toReal := by
          rw [integral_eq_lintegral_of_nonneg_ae
            (Filter.Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
            hu_intY.aestronglyMeasurable]
          have hmeas_u : Measurable (fun τ : ℍ => ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2)) :=
            Measurable.ennreal_ofReal ((((hu_smooth _).continuousOn.pow 2).comp_continuous
              UpperHalfPlane.continuous_coe fun τ => τ.im_pos).measurable)
          rw [setLIntegral_uhp_eq_prod (F := fun z : ℂ => u (Quotient.out q) z ^ 2) measurableSet_fd hmeas_u]
          have hsub_fd : truncFD Y ⊆ (Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) '' ModularGroup.fd := by
            rw [fd_prod_image]
            exact fun p hp => ⟨hp.1.1.1.le, hp.1.1.2, hp.1.2.1.le, hp.2⟩
          exact ENNReal.toReal_mono
            (by rw [← setLIntegral_uhp_eq_prod (F := fun z : ℂ => u (Quotient.out q) z ^ 2) measurableSet_fd hmeas_u]; exact (hM_fin q).ne)
            (lintegral_mono_set hsub_fd)
        nlinarith
      have hsum_le := Finset.sum_le_sum
        (s := (Finset.univ : Finset (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N))) fun q _ => hterm q
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
      exact hsum_le
  linarith

private lemma global_energy_bound {N : ℕ} [NeZero N]
    [Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)]
    {f : ℂ → ℂ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_inv : ∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hf_L2 : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (hf_eig : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = lam • f (z : ℂ)) :
    ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫⁻ τ in ModularGroup.fd,
        ENNReal.ofReal (τ.im ^ 2 *
          ((fderiv ℝ (fun z => (f (mobiusC (Quotient.out q) z)).re) (τ : ℂ) 1) ^ 2 +
           (fderiv ℝ (fun z => (f (mobiusC (Quotient.out q) z)).re) (τ : ℂ) I) ^ 2))
        ∂(volume : Measure ℍ) ≤
    ENNReal.ofReal lam *
      ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫⁻ τ in ModularGroup.fd,
          ENNReal.ofReal ((f (mobiusC (Quotient.out q) (τ : ℂ))).re ^ 2)
          ∂(volume : Measure ℍ) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let u : SL(2, ℤ) → ℂ → ℝ := fun g z => (f (mobiusC g z)).re
  let ux : SL(2, ℤ) → ℂ → ℝ := fun g z => fderiv ℝ (u g) z 1
  let uy : SL(2, ℤ) → ℂ → ℝ := fun g z => fderiv ℝ (u g) z I
  have hu_smooth : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (u g) {z : ℂ | 0 < z.im} := fun g =>
    Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_comp_mobiusC hf_smooth g)
  have hux_smooth : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (ux g) {z : ℂ | 0 < z.im} := fun g => by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (u g)) {z : ℂ | 0 < z.im} :=
      fun z hz => (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ) : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hfd
  have huy_smooth : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (uy g) {z : ℂ | 0 < z.im} := fun g => by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (u g)) {z : ℂ | 0 < z.im} :=
      fun z hz => (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ I : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hfd
  have hM_fin : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫⁻ τ in ModularGroup.fd,
        ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ) < ⊤ := by
    intro q
    have h1 := (hf_L2 (Quotient.out q)).2
    rw [HasFiniteIntegral] at h1
    refine lt_of_le_of_lt ?_ h1
    refine setLIntegral_mono' measurableSet_fd fun τ _ => ?_
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [u]; rw [mobiusC_eq_smul]
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  let M_real : ℝ := ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
    (∫⁻ τ in ModularGroup.fd,
      ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ)).toReal
  have hM_enn : ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫⁻ τ in ModularGroup.fd,
        ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ) =
      ENNReal.ofReal M_real := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    exact Finset.sum_congr rfl fun q _ => (ENNReal.ofReal_toReal (hM_fin q).ne).symm
  have htrunc_bd : ∀ R : ℝ, 2 ≤ R →
      ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        (∫ p in truncFD R,
          (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
           uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) ≤
      lam * M_real +
        120 * ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          (∫⁻ p in (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi R),
            ENNReal.ofReal (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)).toReal :=
    fun _ hR => global_energy_trunc_bound hlam hf_smooth hf_inv hf_L2 hf_eig hR
  -- Pass `n → ∞` using monotone convergence on `truncFD (n + 2)` and dominated convergence on the tail
  have htail_zero : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      Tendsto (fun n : ℕ =>
        (∫⁻ p in (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi ((n : ℝ) + 2)),
          ENNReal.ofReal (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)).toReal)
        atTop (𝓝 0) := by
    intro q
    let S_n : ℕ → Set (ℝ × ℝ) := fun n => Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi ((n : ℝ) + 2)
    let g_p : ℝ × ℝ → ENNReal := fun p =>
      ENNReal.ofReal (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)
    have hfin0 : ∫⁻ p in S_n 0, g_p p ≠ ⊤ := by
      have hsub_fd : S_n 0 ⊆ (Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) '' ModularGroup.fd := by
        rw [fd_prod_image]
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        have hy2 : (2 : ℝ) < y := by simpa [S_n] using hy
        have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hsq3 : Real.sqrt 3 / 2 ≤ y := by
          have h1 : Real.sqrt 3 < 2 := (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq h4
          linarith
        exact ⟨hx.1.le, hx.2, hsq3, by nlinarith [sq_nonneg x]⟩
      have hmeas_u : Measurable (fun τ : ℍ => ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2)) :=
        Measurable.ennreal_ofReal ((((hu_smooth _).continuousOn.pow 2).comp_continuous
          UpperHalfPlane.continuous_coe fun τ => τ.im_pos).measurable)
      refine (lt_of_le_of_lt (lintegral_mono_set hsub_fd) ?_).ne
      dsimp only [g_p]
      rw [← setLIntegral_uhp_eq_prod (F := fun z : ℂ => u (Quotient.out q) z ^ 2) measurableSet_fd hmeas_u]
      exact hM_fin q
    have hanti : Antitone (fun n : ℕ => (S_n n).indicator g_p) := by
      intro m n hmn p
      by_cases hp : p ∈ S_n n
      · have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
        have hp' : p ∈ S_n m := ⟨hp.1, lt_of_le_of_lt hle hp.2⟩
        simp [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
      · simp [Set.indicator_of_notMem hp]
    have hpt : ∀ p : ℝ × ℝ, Tendsto (fun n : ℕ => (S_n n).indicator g_p p) atTop (𝓝 0) := by
      intro p
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (max p.2 0)) fun n hn => ?_
      have hnot : p ∉ S_n n := by
        rintro ⟨_, hy⟩
        rw [Set.mem_Ioi] at hy
        have h1 : p.2 ≤ (n : ℝ) := (le_max_left p.2 0).trans ((Nat.le_ceil _).trans (by exact_mod_cast hn))
        linarith
      exact Set.indicator_of_notMem hnot _
    have hU_open : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have hg_contU : ContinuousOn g_p {p : ℝ × ℝ | 0 < p.2} :=
      ENNReal.continuous_ofReal.comp_continuousOn <|
        (((hu_smooth _).continuousOn.pow 2).comp
          (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I).continuousOn
          fun p hp => by simpa using hp).div
          (continuousOn_snd.pow 2) fun p hp => pow_ne_zero 2 (Set.mem_ofPred.mp hp).ne'
    have hmeas_gU : Measurable ({p : ℝ × ℝ | 0 < p.2}.indicator g_p) := by
      classical
      refine measurable_of_isOpen fun t ht => ?_
      have heq : ({p : ℝ × ℝ | 0 < p.2}.indicator g_p) ⁻¹' t =
          ({p : ℝ × ℝ | 0 < p.2} ∩ g_p ⁻¹' t) ∪
            (if (0 : ENNReal) ∈ t then {p : ℝ × ℝ | 0 < p.2}ᶜ else ∅) := by
        ext p; by_cases hp : p ∈ {p : ℝ × ℝ | 0 < p.2} <;> simp [Set.indicator, hp]
      rw [heq]
      refine (hg_contU.isOpen_inter_preimage hU_open ht).measurableSet.union ?_
      split_ifs
      · exact hU_open.isClosed_compl.measurableSet
      · exact MeasurableSet.empty
    have hmeas_g : ∀ n : ℕ, Measurable ((S_n n).indicator g_p) := fun n => by
      have hS_meas : MeasurableSet (S_n n) := measurableSet_Ioc.prod measurableSet_Ioi
      have heq : (S_n n).indicator g_p = (S_n n).indicator ({p : ℝ × ℝ | 0 < p.2}.indicator g_p) := by
        ext p; by_cases hp : p ∈ S_n n
        · have hpos : p ∈ {p : ℝ × ℝ | 0 < p.2} := by
            have hy : (n : ℝ) + 2 < p.2 := hp.2
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            change 0 < p.2; linarith
          simp [Set.indicator_of_mem hp, Set.indicator_of_mem hpos]
        · simp [Set.indicator_of_notMem hp]
      rw [heq]
      exact hmeas_gU.indicator hS_meas
    have htend_enn : Tendsto (fun n : ℕ => ∫⁻ p in S_n n, g_p p) atTop (𝓝 0) := by
      have h1 : ∀ n : ℕ, (∫⁻ p in S_n n, g_p p) = ∫⁻ p, (S_n n).indicator g_p p :=
        fun n => (lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi) g_p).symm
      simp_rw [h1]
      have h0 : ∫⁻ _ : ℝ × ℝ, (0 : ENNReal) = 0 := by simp
      rw [← h0]
      exact tendsto_lintegral_of_dominated_convergence ((S_n 0).indicator g_p) hmeas_g
        (fun n => Filter.Eventually.of_forall fun p => hanti (Nat.zero_le n) p)
        (by rw [lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioi)]; exact hfin0)
        (Filter.Eventually.of_forall hpt)
    have htoReal := (ENNReal.continuousAt_toReal (by simp : (0 : ENNReal) ≠ ⊤)).tendsto.comp htend_enn
    simpa only [Function.comp_def, ENNReal.toReal_zero] using htoReal
  -- Rewrite LHS as `⨆ n, ∑ q, ∫⁻ p in truncFD (n + 2), ofReal (|∇ u_q|^2)`
  have hgrad_step : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫⁻ τ in ModularGroup.fd,
        ENNReal.ofReal (τ.im ^ 2 * (ux (Quotient.out q) (τ : ℂ) ^ 2 + uy (Quotient.out q) (τ : ℂ) ^ 2))
        ∂(volume : Measure ℍ) =
      ⨆ n : ℕ, ∫⁻ p in truncFD ((n : ℝ) + 2),
        ENNReal.ofReal (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
          uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2) := by
    intro q
    have hmeas_q : Measurable (fun τ : ℍ =>
        ENNReal.ofReal ((τ : ℂ).im ^ 2 * (ux (Quotient.out q) (τ : ℂ) ^ 2 + uy (Quotient.out q) (τ : ℂ) ^ 2))) :=
      Measurable.ennreal_ofReal ((UpperHalfPlane.continuous_im.pow 2).mul
        ((((hux_smooth _).continuousOn.pow 2).add ((huy_smooth _).continuousOn.pow 2)).comp_continuous
          UpperHalfPlane.continuous_coe fun τ => τ.im_pos)).measurable
    change ∫⁻ τ in ModularGroup.fd,
        ENNReal.ofReal ((τ : ℂ).im ^ 2 * (ux (Quotient.out q) (τ : ℂ) ^ 2 + uy (Quotient.out q) (τ : ℂ) ^ 2))
        ∂(volume : Measure ℍ) = _
    rw [setLIntegral_uhp_eq_prod
      (F := fun z : ℂ => z.im ^ 2 * (ux (Quotient.out q) z ^ 2 + uy (Quotient.out q) z ^ 2))
      measurableSet_fd hmeas_q]
    have hcongr_fd : ∫⁻ p in ((Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) '' ModularGroup.fd),
        ENNReal.ofReal ((((p.1 : ℂ) + (p.2 : ℂ) * I).im ^ 2 *
          (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
           uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) / p.2 ^ 2) =
        ∫⁻ p in ((Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) '' ModularGroup.fd),
        ENNReal.ofReal (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
          uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2) := by
      have hmeas_im : MeasurableSet ((Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) '' ModularGroup.fd) := by
        rw [Set.image_comp]
        exact Complex.measurableEquivRealProd.measurableEmbedding.measurableSet_image.mpr
          (UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr measurableSet_fd)
      refine setLIntegral_congr_fun hmeas_im fun p hp => ?_
      rw [fd_prod_image] at hp
      have hy : 0 < p.2 := lt_of_lt_of_le (by positivity) hp.2.2.1
      have him : ((p.1 : ℂ) + (p.2 : ℂ) * I).im = p.2 := by simp
      rw [him, mul_div_cancel_left₀ _ (pow_ne_zero 2 hy.ne')]
    rw [hcongr_fd]
    have hae_eq : ((Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) '' ModularGroup.fd : Set (ℝ × ℝ))
        =ᵐ[volume] ⋃ n : ℕ, truncFD ((n : ℝ) + 2) := by
      refine MeasureTheory.ae_eq_set.mpr ⟨fd_prod_diff_iUnion_null, ?_⟩
      refine measure_mono_null ?_ measure_empty
      intro p hp
      exfalso
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp.1
      apply hp.2
      rw [fd_prod_image]
      exact ⟨hn.1.1.1.le, hn.1.1.2, hn.1.2.1.le, hn.2⟩
    rw [setLIntegral_congr hae_eq]
    let F_q : ℝ × ℝ → ENNReal := fun p =>
      ENNReal.ofReal (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
        uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)
    have hmono : Monotone (fun n : ℕ => truncFD ((n : ℝ) + 2)) := fun m n hmn p hp =>
      ⟨⟨hp.1.1, ⟨hp.1.2.1, hp.1.2.2.trans (by exact_mod_cast Nat.add_le_add_right hmn 2)⟩⟩, hp.2⟩
    have hU_open2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
    have hF_contU : ContinuousOn F_q {p : ℝ × ℝ | 0 < p.2} :=
      ENNReal.continuous_ofReal.comp_continuousOn <|
        ((((hux_smooth _).continuousOn.pow 2).add ((huy_smooth _).continuousOn.pow 2)).comp
          (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I).continuousOn
          fun p hp => by simpa using hp)
    have hmeas_FU : Measurable ({p : ℝ × ℝ | 0 < p.2}.indicator F_q) := by
      classical
      refine measurable_of_isOpen fun t ht => ?_
      have heq : ({p : ℝ × ℝ | 0 < p.2}.indicator F_q) ⁻¹' t =
          ({p : ℝ × ℝ | 0 < p.2} ∩ F_q ⁻¹' t) ∪
            (if (0 : ENNReal) ∈ t then {p : ℝ × ℝ | 0 < p.2}ᶜ else ∅) := by
        ext p; by_cases hp : p ∈ {p : ℝ × ℝ | 0 < p.2} <;> simp [Set.indicator, hp]
      rw [heq]
      refine (hF_contU.isOpen_inter_preimage hU_open2 ht).measurableSet.union ?_
      split_ifs
      · exact hU_open2.isClosed_compl.measurableSet
      · exact MeasurableSet.empty
    have hind_meas : ∀ n : ℕ, Measurable ((truncFD ((n : ℝ) + 2)).indicator F_q) := fun n => by
      have hS_m := measurableSet_truncFD ((n : ℝ) + 2)
      have heq : (truncFD ((n : ℝ) + 2)).indicator F_q =
          (truncFD ((n : ℝ) + 2)).indicator ({p : ℝ × ℝ | 0 < p.2}.indicator F_q) := by
        ext p; by_cases hp : p ∈ truncFD ((n : ℝ) + 2)
        · have hpos : p ∈ {p : ℝ × ℝ | 0 < p.2} := lt_trans (by positivity) hp.1.2.1
          simp [Set.indicator_of_mem hp, Set.indicator_of_mem hpos]
        · simp [Set.indicator_of_notMem hp]
      rw [heq]
      exact hmeas_FU.indicator hS_m
    have hind_eq : (⋃ n : ℕ, truncFD ((n : ℝ) + 2)).indicator F_q =
        fun p => ⨆ n : ℕ, (truncFD ((n : ℝ) + 2)).indicator F_q p := by
      ext p
      by_cases hp : p ∈ ⋃ n : ℕ, truncFD ((n : ℝ) + 2)
      · rw [Set.indicator_of_mem hp]
        obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hp
        refine le_antisymm ?_ (iSup_le fun n => by
          by_cases h : p ∈ truncFD ((n : ℝ) + 2)
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h])
        exact le_iSup_of_le n₀ (by simp [Set.indicator_of_mem hn₀])
      · rw [Set.indicator_of_notMem hp]
        exact (le_antisymm (iSup_le fun n => by
          rw [Set.indicator_of_notMem (fun hn => hp (Set.mem_iUnion.mpr ⟨n, hn⟩))]
          exact le_rfl) bot_le).symm
    have hind_mono : Monotone fun n : ℕ => (truncFD ((n : ℝ) + 2)).indicator F_q :=
      fun m n hmn p => by
        by_cases hm : p ∈ truncFD ((m : ℝ) + 2)
        · simp [Set.indicator_of_mem hm, Set.indicator_of_mem (hmono hmn hm)]
        · simp [Set.indicator_of_notMem hm]
    calc ∫⁻ p in ⋃ n : ℕ, truncFD ((n : ℝ) + 2), F_q p
        = ∫⁻ p, (⋃ n : ℕ, truncFD ((n : ℝ) + 2)).indicator F_q p :=
          (lintegral_indicator (MeasurableSet.iUnion fun n => measurableSet_truncFD _) _).symm
      _ = ∫⁻ p, ⨆ n : ℕ, (truncFD ((n : ℝ) + 2)).indicator F_q p := by rw [hind_eq]
      _ = ⨆ n : ℕ, ∫⁻ p, (truncFD ((n : ℝ) + 2)).indicator F_q p :=
          lintegral_iSup hind_meas hind_mono
      _ = ⨆ n : ℕ, ∫⁻ p in truncFD ((n : ℝ) + 2), F_q p :=
          iSup_congr fun n => lintegral_indicator (measurableSet_truncFD _) _
  change ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫⁻ τ in ModularGroup.fd,
        ENNReal.ofReal (τ.im ^ 2 * (ux (Quotient.out q) (τ : ℂ) ^ 2 + uy (Quotient.out q) (τ : ℂ) ^ 2))
        ∂(volume : Measure ℍ) ≤
    ENNReal.ofReal lam *
      ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫⁻ τ in ModularGroup.fd, ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ)
  simp_rw [hgrad_step]
  rw [hM_enn, ← ENNReal.ofReal_mul hlam]
  have hsum_iSup : (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ⨆ n : ℕ, ∫⁻ p in truncFD ((n : ℝ) + 2),
        ENNReal.ofReal (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
          uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) ≤
      ⨆ n : ℕ, ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫⁻ p in truncFD ((n : ℝ) + 2),
          ENNReal.ofReal (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
            uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2) := by
    have hmono_q : ∀ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N, Monotone (fun n : ℕ =>
        ∫⁻ p in truncFD ((n : ℝ) + 2),
          ENNReal.ofReal (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
            uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) := fun q m n hmn =>
      lintegral_mono_set fun p hp =>
        ⟨⟨hp.1.1, ⟨hp.1.2.1, hp.1.2.2.trans (by exact_mod_cast Nat.add_le_add_right hmn 2)⟩⟩, hp.2⟩
    have hfin_iSup : ∀ (s : Finset (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)),
        (∑ q ∈ s, ⨆ n : ℕ, ∫⁻ p in truncFD ((n : ℝ) + 2),
          ENNReal.ofReal (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
            uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) ≤
        ⨆ n : ℕ, ∑ q ∈ s, ∫⁻ p in truncFD ((n : ℝ) + 2),
          ENNReal.ofReal (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
            uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact bot_le
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha]
        refine (add_le_add le_rfl ih).trans ?_
        rw [ENNReal.iSup_add_iSup_of_monotone (hmono_q a)
          (fun m n hmn => Finset.sum_le_sum fun q _ => hmono_q q hmn)]
        refine iSup_mono fun n => ?_
        rw [Finset.sum_insert ha]
    exact hfin_iSup Finset.univ
  refine hsum_iSup.trans (iSup_le fun n => ?_)
  have hle_all : ∀ m : ℕ, n ≤ m →
      (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫⁻ p in truncFD ((n : ℝ) + 2),
          ENNReal.ofReal (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
            uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) ≤
      ENNReal.ofReal (lam * M_real +
        120 * ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          (∫⁻ p in (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi ((m : ℝ) + 2)),
            ENNReal.ofReal (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)).toReal) := by
    intro m hnm
    have hm2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hsub_nm : truncFD ((n : ℝ) + 2) ⊆ truncFD ((m : ℝ) + 2) := fun p hp =>
      ⟨⟨hp.1.1, ⟨hp.1.2.1, hp.1.2.2.trans (by exact_mod_cast Nat.add_le_add_right hnm 2)⟩⟩, hp.2⟩
    have hconv : (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫⁻ p in truncFD ((m : ℝ) + 2),
          ENNReal.ofReal (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
            uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) =
        ENNReal.ofReal (∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          ∫ p in truncFD ((m : ℝ) + 2),
            (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
             uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun q _ =>
        setIntegral_nonneg (measurableSet_truncFD _) fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hcompact_sub : truncFD ((m : ℝ) + 2) ⊆
          Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2 : ℝ) ((m : ℝ) + 2) :=
        fun p hp => ⟨Set.Ioc_subset_Icc_self hp.1.1, Set.Ioc_subset_Icc_self hp.1.2⟩
      have hgrad_int : IntegrableOn (fun p : ℝ × ℝ =>
          ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
          uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2) (truncFD ((m : ℝ) + 2)) volume :=
        ((((hux_smooth _).continuousOn.pow 2).add ((huy_smooth _).continuousOn.pow 2)).comp
          (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I).continuousOn
          fun p hp => by simp; linarith [hp.2.1, (by positivity : (0 : ℝ) < Real.sqrt 3 / 2)]).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc) |>.mono_set hcompact_sub
      exact (ofReal_integral_eq_lintegral_ofReal hgrad_int
        (Filter.Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).symm
    calc ∑ q, ∫⁻ p in truncFD ((n : ℝ) + 2),
            ENNReal.ofReal (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
              uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)
        ≤ ∑ q, ∫⁻ p in truncFD ((m : ℝ) + 2),
            ENNReal.ofReal (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
              uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2) :=
          Finset.sum_le_sum fun _ _ => lintegral_mono_set hsub_nm
      _ = ENNReal.ofReal (∑ q, ∫ p in truncFD ((m : ℝ) + 2),
            (ux (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
             uy (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) := hconv
      _ ≤ ENNReal.ofReal _ := ENNReal.ofReal_le_ofReal (htrunc_bd ((m : ℝ) + 2) hm2)
  have htend_rhs : Tendsto (fun m : ℕ =>
      ENNReal.ofReal (lam * M_real +
        120 * ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          (∫⁻ p in (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi ((m : ℝ) + 2)),
            ENNReal.ofReal (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)).toReal))
      atTop (𝓝 (ENNReal.ofReal (lam * M_real))) := by
    have hsum0 : Tendsto (fun m : ℕ => ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        (∫⁻ p in (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi ((m : ℝ) + 2)),
          ENNReal.ofReal (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)).toReal)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N))
        fun q _ => htail_zero q
    have hr : Tendsto (fun m : ℕ => lam * M_real +
        120 * ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          (∫⁻ p in (Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioi ((m : ℝ) + 2)),
            ENNReal.ofReal (u (Quotient.out q) ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2)).toReal)
        atTop (𝓝 (lam * M_real)) := by
      simpa using tendsto_const_nhds.add (hsum0.const_mul 120)
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  exact ge_of_tendsto htend_rhs (Filter.eventually_atTop.mpr ⟨n, hle_all⟩)

/- Section 5: 1D Wirtinger-Parseval inequality on `[a, b]` -/

private lemma wirtinger_interval {a b : ℝ} (hab : a < b) {g g' : ℝ → ℝ}
    (hg_deriv : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g' x) x)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg'_cont : ContinuousOn g' (Set.Icc a b))
    (hper : g b = g a)
    (hmean : ∫ x in a..b, g x = 0) :
    (4 * π ^ 2 / (b - a) ^ 2) * (∫ x in a..b, g x ^ 2) ≤ ∫ x in a..b, g' x ^ 2 := by
  have hTpos : 0 < b - a := sub_pos.mpr hab
  let φ : ℝ → ℂ := fun x => (g x : ℂ)
  let φ' : ℝ → ℂ := fun x => (g' x : ℂ)
  have hφ_L2 : MemLp φ 2 (volume.restrict (Set.Ioc a b)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn hg_cont)
    exact MemLp.of_bound
      (((Complex.continuous_ofReal.comp_continuousOn hg_cont).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      C (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Set.Ioc_subset_Icc_self hx))
  have hφ'_L2 : MemLp φ' 2 (volume.restrict (Set.Ioc a b)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn hg'_cont)
    exact MemLp.of_bound
      (((Complex.continuous_ofReal.comp_continuousOn hg'_cont).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      C (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Set.Ioc_subset_Icc_self hx))
  have hpars := hasSum_sq_fourierCoeffOn hab hφ_L2
  have hpars' := hasSum_sq_fourierCoeffOn hab hφ'_L2
  have hcoeff0 : fourierCoeffOn hab φ 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, φ]
    have hcr : (∫ x in a..b, (g x : ℂ)) = ((∫ x in a..b, g x : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm ((Set.uIcc_of_le hab.le ▸ hg_cont).intervalIntegrable)
    rw [hcr, hmean, Complex.ofReal_zero, smul_zero]
  have hcoeff_deriv : ∀ n : ℤ,
      fourierCoeffOn hab φ' n =
        ((2 * π * I * (n : ℂ) / ((b - a : ℝ) : ℂ)) : ℂ) * fourierCoeffOn hab φ n := by
    intro n
    rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
    simp only [smul_eq_mul, fourier_coe_apply]
    let c : ℂ := -(2 * π * I * (n : ℂ) / ((b - a : ℝ) : ℂ))
    have hexp_eq : ∀ x : ℝ,
        Complex.exp (2 * π * I * ((-n : ℤ) : ℂ) * (x : ℂ) / ((b - a : ℝ) : ℂ)) =
        Complex.exp (c * (x : ℂ)) := fun x => by
      congr 1; simp only [c, Int.cast_neg]; ring
    simp_rw [hexp_eq]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := a) (b := b)
      (u := fun x : ℝ => Complex.exp (c * (x : ℂ)))
      (u' := fun x : ℝ => c * Complex.exp (c * (x : ℂ)))
      (v := φ) (v' := φ')
      (fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
          simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
        simpa [mul_comm] using h1.cexp)
      (fun x hx => (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hg_deriv x hx)).congr_deriv (by simp [φ']))
      ((by fun_prop : Continuous fun x : ℝ => c * Complex.exp (c * (x : ℂ))).intervalIntegrable a b)
      ((Complex.continuous_ofReal.comp_continuousOn (Set.uIcc_of_le hab.le ▸ hg'_cont)).intervalIntegrable)
    have hbdry : Complex.exp (c * (b : ℂ)) * φ b - Complex.exp (c * (a : ℂ)) * φ a = 0 := by
      have hexp_ba : Complex.exp (c * (b : ℂ)) = Complex.exp (c * (a : ℂ)) := by
        have hdiff : c * (b : ℂ) = c * (a : ℂ) + (-(n : ℤ) : ℤ) * (2 * π * I) := by
          simp only [c, Int.cast_neg]
          have hba : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hTpos.ne'
          field_simp [hba]
          push_cast; ring
        rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simp only [φ, hper, hexp_ba, sub_self]
    rw [hbdry, zero_sub] at hibp
    have hmul_c : (∫ x in a..b, c * Complex.exp (c * (x : ℂ)) * φ x) =
        c * ∫ x in a..b, Complex.exp (c * (x : ℂ)) * φ x := by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul c _
    rw [hmul_c] at hibp
    rw [hibp]
    simp only [c, Complex.real_smul]
    ring
  have hterm_le : ∀ n : ℤ,
      (4 * π ^ 2 / (b - a) ^ 2) * ‖fourierCoeffOn hab φ n‖ ^ 2 ≤ ‖fourierCoeffOn hab φ' n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · rw [hn, hcoeff0, norm_zero, zero_pow two_ne_zero, mul_zero]
      exact sq_nonneg _
    · rw [hcoeff_deriv n, norm_mul, mul_pow]
      have hnc : ‖(2 * π * I * (n : ℂ) / ((b - a : ℝ) : ℂ))‖ ^ 2 =
          (4 * π ^ 2 / (b - a) ^ 2) * (n : ℝ) ^ 2 := by
        rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hTpos.le]
        have hsq : (|((n : ℝ))|) ^ 2 = (n : ℝ) ^ 2 := sq_abs _
        rw [div_pow, mul_pow, mul_pow, mul_pow, hsq]; ring
      rw [hnc]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : (1 : ℤ) ≤ n ^ 2 := by
          have : 0 < n ^ 2 := sq_pos_of_ne_zero hn
          omega
        exact_mod_cast h1
      have hfac_nn : 0 ≤ (4 * π ^ 2 / (b - a) ^ 2) * ‖fourierCoeffOn hab φ n‖ ^ 2 := by positivity
      calc (4 * π ^ 2 / (b - a) ^ 2) * ‖fourierCoeffOn hab φ n‖ ^ 2
          = ((4 * π ^ 2 / (b - a) ^ 2) * ‖fourierCoeffOn hab φ n‖ ^ 2) * 1 := (mul_one _).symm
        _ ≤ ((4 * π ^ 2 / (b - a) ^ 2) * ‖fourierCoeffOn hab φ n‖ ^ 2) * (n : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hn1 hfac_nn
        _ = (4 * π ^ 2 / (b - a) ^ 2) * (n : ℝ) ^ 2 * ‖fourierCoeffOn hab φ n‖ ^ 2 := by ring
  have hsum_le := hasSum_le hterm_le (hpars.mul_left (4 * π ^ 2 / (b - a) ^ 2)) hpars'
  simp only [smul_eq_mul, φ, φ', Complex.norm_real, Real.norm_eq_abs, sq_abs] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le hTpos.le
  have hcancel : (b - a) * ((b - a)⁻¹ * ∫ x in a..b, g' x ^ 2) = ∫ x in a..b, g' x ^ 2 := by
    rw [← mul_assoc, mul_inv_cancel₀ hTpos.ne', one_mul]
  have hcancel' : (b - a) * (4 * π ^ 2 / (b - a) ^ 2 * ((b - a)⁻¹ * ∫ x in a..b, g x ^ 2)) =
      4 * π ^ 2 / (b - a) ^ 2 * ∫ x in a..b, g x ^ 2 := by
    field_simp [hTpos.ne']
  linarith

/- Section 6: 4-fold SL(2, ℤ) covering and Roelcke-Huxley spectral gap theorem -/

private lemma strip_subset_four_fd :
    {z : ℍ | -1 / 2 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 / 2 ∧ Real.sqrt 3 / 2 ≤ z.im} ⊆
      ModularGroup.fd ∪
      (ModularGroup.S • ModularGroup.fd) ∪
      ((ModularGroup.S * ModularGroup.T) • ModularGroup.fd) ∪
      ((ModularGroup.S * ModularGroup.T⁻¹) • ModularGroup.fd) := by
  intro z ⟨hx1, hx2, hy3⟩
  set x : ℝ := (z : ℂ).re
  set y : ℝ := (z : ℂ).im
  have hypos : 0 < y := z.im_pos
  have hy3' : Real.sqrt 3 / 2 ≤ y := hy3
  have hsq3_nn : (0 : ℝ) ≤ Real.sqrt 3 / 2 := by positivity
  have hsq3_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hnorm_ge : 3 / 4 ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg x, hy3', hsq3_nn, hsq3_sq]
  have hnsq : Complex.normSq (z : ℂ) = x ^ 2 + y ^ 2 := by rw [Complex.normSq_apply]; ring
  by_cases h1 : 1 ≤ Complex.normSq (z : ℂ)
  · exact Or.inl (Or.inl (Or.inl ⟨h1, abs_le.mpr ⟨by linarith [show z.re = x from rfl], hx2⟩⟩))
  · push Not at h1
    let w : ℍ := ModularGroup.S • z
    have hS_inv : ModularGroup.S • w = z := by
      dsimp only [w]
      rw [← mul_smul]
      have hS2 : ModularGroup.S * ModularGroup.S = -1 := by
        ext i j
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
          Matrix.neg_apply, Matrix.one_apply]
        fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]
      rw [hS2]
      apply UpperHalfPlane.ext
      rw [← mobiusC_eq_smul]
      simp [mobiusC]
    have hw_coe : (w : ℂ) = -(1 : ℂ) / (z : ℂ) := by
      dsimp only [w]; rw [← mobiusC_eq_smul, mobiusC_S]
    have hw_re : (w : ℂ).re = -x / (x ^ 2 + y ^ 2) := by
      rw [hw_coe, Complex.div_re, Complex.neg_re, Complex.one_re, Complex.neg_im,
        Complex.one_im, neg_zero, zero_mul, zero_div, add_zero, hnsq]; ring
    have hw_im : (w : ℂ).im = y / (x ^ 2 + y ^ 2) := by
      rw [hw_coe, Complex.div_im, Complex.neg_re, Complex.one_re, Complex.neg_im,
        Complex.one_im, neg_zero, zero_mul, zero_div, zero_sub, hnsq]; ring
    have hw_nsq : Complex.normSq (w : ℂ) = 1 / (x ^ 2 + y ^ 2) := by
      rw [Complex.normSq_apply, hw_re, hw_im]
      field_simp [(by linarith : x ^ 2 + y ^ 2 ≠ 0)]
    have hw_ge1 : 1 ≤ Complex.normSq (w : ℂ) := by
      rw [hw_nsq, one_le_div (by linarith)]; exact hnsq ▸ h1.le
    have hw_re_bd : |(w : ℂ).re| ≤ 2 / 3 := by
      rw [hw_re, abs_div, abs_neg, abs_of_pos (by linarith : 0 < x ^ 2 + y ^ 2),
        div_le_iff₀ (by linarith : 0 < x ^ 2 + y ^ 2)]
      have habs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hx2⟩
      nlinarith
    by_cases hw_in : |(w : ℂ).re| ≤ 1 / 2
    · exact Or.inl (Or.inl (Or.inr ⟨w, ⟨hw_ge1, hw_in⟩, hS_inv⟩))
    · push Not at hw_in
      by_cases hpos : 0 < (w : ℂ).re
      · have hw_gt : 1 / 2 < (w : ℂ).re := by rwa [abs_of_pos hpos] at hw_in
        have hw_le : (w : ℂ).re ≤ 2 / 3 := by rwa [abs_of_pos hpos] at hw_re_bd
        let w' : ℍ := ModularGroup.T⁻¹ • w
        have hw'_coe : (w' : ℂ) = (w : ℂ) - 1 := by
          have hTw' : ((ModularGroup.T • w' : ℍ) : ℂ) = (w : ℂ) := by
            dsimp only [w']; rw [smul_inv_smul]
          rw [← mobiusC_eq_smul, mobiusC_T] at hTw'
          linear_combination hTw'
        have hw'_re : (w' : ℂ).re = (w : ℂ).re - 1 := by rw [hw'_coe]; simp
        have hw'_im : (w' : ℂ).im = (w : ℂ).im := by rw [hw'_coe]; simp
        have hw'_abs : |(w' : ℂ).re| ≤ 1 / 2 := by
          rw [hw'_re, abs_le]; constructor <;> linarith
        have hw'_nsq : 1 ≤ Complex.normSq (w' : ℂ) := by
          rw [Complex.normSq_apply, hw'_re, hw'_im, hw_re, hw_im]
          have hden : 0 < x ^ 2 + y ^ 2 := by linarith
          have hnum : (x ^ 2 + y ^ 2) ^ 2 ≤ (-x - (x ^ 2 + y ^ 2)) ^ 2 + y ^ 2 := by
            nlinarith [hx1]
          have hEq : (-x / (x ^ 2 + y ^ 2) - 1) * (-x / (x ^ 2 + y ^ 2) - 1) +
              y / (x ^ 2 + y ^ 2) * (y / (x ^ 2 + y ^ 2)) =
              ((-x - (x ^ 2 + y ^ 2)) ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 := by
            rw [div_sub_one hden.ne', div_mul_div_comm, div_mul_div_comm, ← add_div]
            ring
          rw [hEq, one_le_div (pow_pos hden 2)]; exact hnum
        refine Or.inl (Or.inr ⟨w', ⟨hw'_nsq, hw'_abs⟩, ?_⟩)
        change (ModularGroup.S * ModularGroup.T) • w' = z
        rw [mul_smul]; dsimp only [w']; rw [smul_inv_smul]; exact hS_inv
      · have hw_lt : (w : ℂ).re < -1 / 2 := by
          have hnp : (w : ℂ).re ≤ 0 := not_lt.mp hpos
          rw [abs_of_nonpos hnp] at hw_in; linarith
        have hw_ge : -(2 / 3) ≤ (w : ℂ).re := by
          have hnp : (w : ℂ).re ≤ 0 := not_lt.mp hpos
          rw [abs_of_nonpos hnp] at hw_re_bd; linarith
        let w' : ℍ := ModularGroup.T • w
        have hw'_coe : (w' : ℂ) = (w : ℂ) + 1 := by
          dsimp only [w']; rw [← mobiusC_eq_smul, mobiusC_T]
        have hw'_re : (w' : ℂ).re = (w : ℂ).re + 1 := by rw [hw'_coe]; simp
        have hw'_im : (w' : ℂ).im = (w : ℂ).im := by rw [hw'_coe]; simp
        have hw'_abs : |(w' : ℂ).re| ≤ 1 / 2 := by
          rw [hw'_re, abs_le]; constructor <;> linarith
        have hw'_nsq : 1 ≤ Complex.normSq (w' : ℂ) := by
          rw [Complex.normSq_apply, hw'_re, hw'_im, hw_re, hw_im]
          have hden : 0 < x ^ 2 + y ^ 2 := by linarith
          have hnum : (x ^ 2 + y ^ 2) ^ 2 ≤ (-x + (x ^ 2 + y ^ 2)) ^ 2 + y ^ 2 := by
            nlinarith [hx2]
          have hEq : (-x / (x ^ 2 + y ^ 2) + 1) * (-x / (x ^ 2 + y ^ 2) + 1) +
              y / (x ^ 2 + y ^ 2) * (y / (x ^ 2 + y ^ 2)) =
              ((-x + (x ^ 2 + y ^ 2)) ^ 2 + y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 := by
            rw [div_add_one hden.ne', div_mul_div_comm, div_mul_div_comm, ← add_div]
            ring
          rw [hEq, one_le_div (pow_pos hden 2)]; exact hnum
        refine Or.inr ⟨w', ⟨hw'_nsq, hw'_abs⟩, ?_⟩
        change (ModularGroup.S * ModularGroup.T⁻¹) • w' = z
        rw [mul_smul]; dsimp only [w']; rw [inv_smul_smul]; exact hS_inv

private theorem roelcke_huxley_spectral_gap {N : ℕ} (hN : N ≠ 0)
    {f : ℂ → ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_real : ∀ z : ℂ, 0 < z.im → (f z).im = 0)
    (hf_ne : ∃ z : ℍ, f (z : ℂ) ≠ 0)
    (hf_inv : ∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hf_L2 : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (hf_eig : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = lam • f (z : ℂ))
    (hf_cusp : ∀ (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      ∫ x in (0 : ℝ)..(N : ℝ), f (mobiusC g ((x : ℂ) + (y : ℂ) * I)) = 0) :
    3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2) ≤ lam := by
  let _ : NeZero N := ⟨hN⟩
  let _ : Finite (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) := finite_quotient_gamma N
  let _ : Fintype (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) := Fintype.ofFinite _
  let _ : (CongruenceSubgroup.Gamma N).Normal := CongruenceSubgroup.Gamma_normal N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  let u : SL(2, ℤ) → ℂ → ℝ := fun g z => (f (mobiusC g z)).re
  let ux : SL(2, ℤ) → ℂ → ℝ := fun g z => fderiv ℝ (u g) z 1
  let uy : SL(2, ℤ) → ℂ → ℝ := fun g z => fderiv ℝ (u g) z I
  have hu_smooth : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (u g) {z : ℂ | 0 < z.im} := fun g =>
    Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_comp_mobiusC hf_smooth g)
  have hux_smooth : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (ux g) {z : ℂ | 0 < z.im} := fun g => by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (u g)) {z : ℂ | 0 < z.im} :=
      fun z hz => (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ) : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hfd
  have huy_smooth : ∀ g : SL(2, ℤ), ContDiffOn ℝ ∞ (uy g) {z : ℂ | 0 < z.im} := fun g => by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (u g)) {z : ℂ | 0 < z.im} :=
      fun z hz => (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).contDiffWithinAt
    exact (ContinuousLinearMap.apply ℝ ℝ I : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ).contDiff.comp_contDiffOn hfd
  have hu_rel : ∀ {g₁ g₂ : SL(2, ℤ)}, g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma N →
      ∀ z : ℂ, 0 < z.im → u g₂ z = u g₁ z := fun hrel _ hz =>
    congrArg Complex.re (gamma_right_mul_inv hf_inv hrel hz)
  have hfd_rel : ∀ {g₁ g₂ : SL(2, ℤ)}, g₁⁻¹ * g₂ ∈ CongruenceSubgroup.Gamma N →
      ∀ z : ℂ, 0 < z.im → fderiv ℝ (u g₂) z = fderiv ℝ (u g₁) z := fun hrel z hz =>
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw => hu_rel hrel w hw)
  -- Right multiplication bijection on `SL(2, ℤ) ⧸ Γ(N)`
  have hbij_right : ∀ h : SL(2, ℤ), Function.Bijective
      (fun q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N =>
        (QuotientGroup.mk ((Quotient.out q) * h) : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)) := by
    intro h
    let eH : (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) ≃ (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) :=
      Equiv.mulRight (QuotientGroup.mk h)
    have heq : (fun q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N =>
        (QuotientGroup.mk ((Quotient.out q) * h) : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N)) = eH := by
      ext q
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']; rfl
    rw [heq]; exact eH.bijective
  -- Total `L²` norm `M` and total Dirichlet energy `E_tot`
  let M : ENNReal := ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
    ∫⁻ τ in ModularGroup.fd, ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ)
  let E_tot : ENNReal := ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
    ∫⁻ τ in ModularGroup.fd,
      ENNReal.ofReal (τ.im ^ 2 * (ux (Quotient.out q) (τ : ℂ) ^ 2 + uy (Quotient.out q) (τ : ℂ) ^ 2))
      ∂(volume : Measure ℍ)
  have hE_le : E_tot ≤ ENNReal.ofReal lam * M :=
    global_energy_bound hlam.le hf_smooth hf_inv hf_L2 hf_eig
  -- `0 < M < ⊤`
  have hM_lt_top : M < ⊤ := by
    refine ENNReal.sum_lt_top.mpr fun q _ => ?_
    have h1 := (hf_L2 (Quotient.out q)).2
    rw [HasFiniteIntegral] at h1
    refine lt_of_le_of_lt ?_ h1
    refine setLIntegral_mono' measurableSet_fd fun τ _ => ?_
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [u]; rw [mobiusC_eq_smul]
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  have hM_pos : 0 < M := by
    obtain ⟨z₀, hz₀⟩ := hf_ne
    have hre₀ : (f (z₀ : ℂ)).re ≠ 0 := by
      intro hr0; exact hz₀ (Complex.ext hr0 (hf_real (z₀ : ℂ) z₀.im_pos))
    obtain ⟨g₀, hg₀⟩ := ModularGroup.exists_smul_mem_fd z₀
    let τ₀ : ℍ := g₀ • z₀
    let q₀ : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N := QuotientGroup.mk g₀⁻¹
    have hu_q₀ : u (Quotient.out q₀) (τ₀ : ℂ) ≠ 0 := by
      have hrel : g₀⁻¹⁻¹ * Quotient.out q₀ ∈ CongruenceSubgroup.Gamma N := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      rw [hu_rel hrel (τ₀ : ℂ) τ₀.im_pos]
      dsimp only [u, τ₀]
      rw [mobiusC_eq_smul, inv_smul_smul]
      exact hre₀
    have hcont_u : Continuous (fun τ : ℍ => u (Quotient.out q₀) (τ : ℂ) ^ 2) :=
      ((hu_smooth _).continuousOn.pow 2).comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
    have hpos_val : 0 < u (Quotient.out q₀) (τ₀ : ℂ) ^ 2 := sq_pos_of_ne_zero hu_q₀
    let U : Set ℍ := {τ : ℍ | u (Quotient.out q₀) (τ : ℂ) ^ 2 > u (Quotient.out q₀) (τ₀ : ℂ) ^ 2 / 2}
    have hU_open : IsOpen U := isOpen_lt continuous_const hcont_u
    have hτ₀_U : τ₀ ∈ U := by change u _ _ ^ 2 / 2 < u _ _ ^ 2; linarith
    have hU_inter_fdo : (U ∩ ModularGroup.fdo).Nonempty := by
      have hcl : τ₀ ∈ closure ModularGroup.fdo := by
        rw [← ModularGroup.fd_eq_closure_fdo]; exact hg₀
      exact mem_closure_iff.mp hcl U hU_open hτ₀_U
    have hopen_inter : IsOpen (U ∩ ModularGroup.fdo) := hU_open.inter ModularGroup.isOpen_fdo
    have hvol_pos : 0 < volume (U ∩ ModularGroup.fdo) := by
      have hne_img : (UpperHalfPlane.coe '' (U ∩ ModularGroup.fdo)).Nonempty :=
        hU_inter_fdo.image UpperHalfPlane.coe
      have hopen_img : IsOpen (UpperHalfPlane.coe '' (U ∩ ModularGroup.fdo)) :=
        UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ hopen_inter
      rw [UpperHalfPlane.volume_eq_lintegral]
      obtain ⟨w, hw⟩ := hne_img
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_img w hw
      have hball_pos : 0 < volume (Metric.ball w r) := Metric.measure_ball_pos volume w hr
      have hmeas_int : MeasurableSet (UpperHalfPlane.coe '' (U ∩ ModularGroup.fdo)) := hopen_img.measurableSet
      have hpos_ae : ∀ z ∈ UpperHalfPlane.coe '' (U ∩ ModularGroup.fdo),
          (0 : ENNReal) < (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ENNReal) := by
        rintro _ ⟨τ, _, rfl⟩
        rw [ENNReal.coe_pos]
        exact pow_pos (div_pos one_pos (by simp [τ.im_pos.ne'])) 2
      have hlt_int : (0 : ENNReal) < ∫⁻ z in UpperHalfPlane.coe '' (U ∩ ModularGroup.fdo),
          (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ENNReal) := by
        rw [lintegral_pos_iff_support (by
          refine Measurable.coe_nnreal_ennreal (Measurable.pow_const ?_ 2)
          exact measurable_const.div (Complex.continuous_im.measurable.nnnorm))]
        rw [Measure.restrict_apply' hmeas_int]
        have hsub : Metric.ball w r ⊆
            Function.support (fun z : ℂ => (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ENNReal)) ∩
              (UpperHalfPlane.coe '' (U ∩ ModularGroup.fdo)) := by
          intro z hz
          have hz_mem := hball hz
          exact ⟨(hpos_ae z hz_mem).ne', hz_mem⟩
        exact lt_of_lt_of_le hball_pos (measure_mono hsub)
      exact hlt_int
    have hq₀_pos : 0 < ∫⁻ τ in ModularGroup.fd,
        ENNReal.ofReal (u (Quotient.out q₀) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ) := by
      have hsub : U ∩ ModularGroup.fdo ⊆ ModularGroup.fd :=
        Set.inter_subset_right.trans ModularGroup.fdo_subset_fd
      calc (0 : ENNReal) < ENNReal.ofReal (u (Quotient.out q₀) (τ₀ : ℂ) ^ 2 / 2) *
              volume (U ∩ ModularGroup.fdo) :=
            ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hvol_pos.ne'
        _ = ∫⁻ _ in U ∩ ModularGroup.fdo, ENNReal.ofReal (u (Quotient.out q₀) (τ₀ : ℂ) ^ 2 / 2)
              ∂(volume : Measure ℍ) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ τ in U ∩ ModularGroup.fdo, ENNReal.ofReal (u (Quotient.out q₀) (τ : ℂ) ^ 2)
              ∂(volume : Measure ℍ) :=
            setLIntegral_mono' hopen_inter.measurableSet fun τ hτ =>
              ENNReal.ofReal_le_ofReal hτ.1.le
        _ ≤ ∫⁻ τ in ModularGroup.fd, ENNReal.ofReal (u (Quotient.out q₀) (τ : ℂ) ^ 2)
              ∂(volume : Measure ℍ) :=
            lintegral_mono_set hsub
    exact lt_of_lt_of_le hq₀_pos
      (Finset.single_le_sum
        (f := fun q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N =>
          ∫⁻ τ in ModularGroup.fd, ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ))
        (fun _ _ => zero_le) (Finset.mem_univ q₀))
  -- Change of variables under `SL(2, ℤ)` action on `ℍ` (conformal invariance!)
  have hsmul_grad : ∀ (g h : SL(2, ℤ)) (S : Set ℍ), MeasurableSet S →
      ∫⁻ τ in h • S, ENNReal.ofReal (τ.im ^ 2 * (ux g (τ : ℂ) ^ 2 + uy g (τ : ℂ) ^ 2))
        ∂(volume : Measure ℍ) =
      ∫⁻ τ in S, ENNReal.ofReal (τ.im ^ 2 * (ux (g * h) (τ : ℂ) ^ 2 + uy (g * h) (τ : ℂ) ^ 2))
        ∂(volume : Measure ℍ) := by
    intro g h S hS
    have hmp : MeasurePreserving (fun τ : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ h) • τ)
        (volume : Measure ℍ) (volume : Measure ℍ) :=
      MeasureTheory.measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ h) (volume : Measure ℍ)
    have himg : (fun τ : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ h) • τ) '' S = h • S := rfl
    have hemb : MeasurableEmbedding (fun τ : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ h) • τ) :=
      (Homeomorph.smul (Matrix.SpecialLinearGroup.mapGL ℝ h)).measurableEmbedding
    rw [← himg, ← hmp.setLIntegral_comp_emb hemb]
    refine setLIntegral_congr_fun hS fun τ _ => ?_
    congr 1
    have hconf := conformal_grad_sq (hu_smooth g) h τ
    have heq_fn : (fun w => u g (mobiusC h w)) =ᶠ[𝓝 (τ : ℂ)] u (g * h) :=
      Filter.eventually_of_mem (hopen.mem_nhds τ.im_pos) fun w hw => by
        dsimp only [u]; rw [mobiusC_mul g h hw]
    rw [heq_fn.fderiv_eq] at hconf
    exact hconf.symm
  have hsmul_u : ∀ (g h : SL(2, ℤ)) (S : Set ℍ), MeasurableSet S →
      ∫⁻ τ in h • S, ENNReal.ofReal (u g (τ : ℂ) ^ 2) ∂(volume : Measure ℍ) =
      ∫⁻ τ in S, ENNReal.ofReal (u (g * h) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ) := by
    intro g h S hS
    have hmp : MeasurePreserving (fun τ : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ h) • τ)
        (volume : Measure ℍ) (volume : Measure ℍ) :=
      MeasureTheory.measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ h) (volume : Measure ℍ)
    have himg : (fun τ : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ h) • τ) '' S = h • S := rfl
    have hemb : MeasurableEmbedding (fun τ : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ h) • τ) :=
      (Homeomorph.smul (Matrix.SpecialLinearGroup.mapGL ℝ h)).measurableEmbedding
    rw [← himg, ← hmp.setLIntegral_comp_emb hemb]
    refine setLIntegral_congr_fun hS fun τ _ => ?_
    dsimp only [u]; congr 2
    change (f (mobiusC g ((h • τ : ℍ) : ℂ))).re = (f (mobiusC (g * h) (τ : ℂ))).re
    rw [← mobiusC_eq_smul h τ, mobiusC_mul g h τ.im_pos]
  -- Define the strip `StripN := (-1/2, N - 1/2] × [√3/2, ∞)` in `ℍ`
  let Strip1 : Set ℍ := {z : ℍ | -1 / 2 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 / 2 ∧ Real.sqrt 3 / 2 ≤ z.im}
  let StripN : Set ℍ :=
    {z : ℍ | -1 / 2 < (z : ℂ).re ∧ (z : ℂ).re ≤ (N : ℝ) - 1 / 2 ∧ Real.sqrt 3 / 2 ≤ z.im}
  have hStripN_meas : MeasurableSet StripN := by
    have h1 : MeasurableSet {z : ℍ | -1 / 2 < (z : ℂ).re} :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp UpperHalfPlane.continuous_coe)).measurableSet
    have h2 : MeasurableSet {z : ℍ | (z : ℂ).re ≤ (N : ℝ) - 1 / 2} :=
      (isClosed_le (Complex.continuous_re.comp UpperHalfPlane.continuous_coe) continuous_const).measurableSet
    have h3 : MeasurableSet {z : ℍ | Real.sqrt 3 / 2 ≤ z.im} :=
      (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
    have heq : StripN = ({z : ℍ | -1 / 2 < (z : ℂ).re} ∩ {z : ℍ | (z : ℂ).re ≤ (N : ℝ) - 1 / 2}) ∩
        {z : ℍ | Real.sqrt 3 / 2 ≤ z.im} := by
      ext z; simp [StripN, and_assoc]
    rw [heq]; exact (h1.inter h2).inter h3
  have hStripN_img : (Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe) '' StripN =
      Set.Ioc (-1 / 2 : ℝ) ((N : ℝ) - 1 / 2) ×ˢ Set.Ici (Real.sqrt 3 / 2 : ℝ) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Function.comp_apply, Set.mem_prod, Set.mem_Ioc, Set.mem_Ici, StripN,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨τ, ⟨hx1, hx2, hy3⟩, hEq⟩
      have hx : (τ : ℂ).re = x := by simpa using congrArg Prod.fst hEq
      have hy : (τ : ℂ).im = y := by simpa using congrArg Prod.snd hEq
      exact ⟨⟨hx ▸ hx1, hx ▸ hx2⟩, hy ▸ hy3⟩
    · rintro ⟨⟨hx1, hx2⟩, hy3⟩
      have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy3
      let τ : ℍ := ⟨(x : ℂ) + (y : ℂ) * I, by simp [hypos]⟩
      exact ⟨τ, ⟨by simpa [τ] using hx1, by simpa [τ] using hx2, by simpa [τ] using hy3⟩, by ext <;> simp [τ]⟩
  -- UPPER BOUND: `∑ q, ∫⁻_{StripN} y^2 |∇ u_q|^2 dμ_ℍ ≤ 4 * N * E_tot`
  have hupper : ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
      ∫⁻ τ in StripN,
        ENNReal.ofReal (τ.im ^ 2 * (ux (Quotient.out q) (τ : ℂ) ^ 2 + uy (Quotient.out q) (τ : ℂ) ^ 2))
        ∂(volume : Measure ℍ) ≤
      (4 : ENNReal) * (N : ENNReal) * E_tot := by
    have hcovN : StripN ⊆ ⋃ k ∈ Finset.range N, (ModularGroup.T ^ k) • Strip1 := by
      intro z ⟨hx1, hx2, hy3⟩
      simp only [Set.mem_iUnion, Finset.mem_range]
      let k : ℕ := Nat.ceil ((z : ℂ).re - 1 / 2)
      have hk_def : k = Nat.ceil ((z : ℂ).re - 1 / 2) := rfl
      have hk_ge : (z : ℂ).re - 1 / 2 ≤ (k : ℝ) := Nat.le_ceil _
      have hk_lt : (k : ℝ) < (z : ℂ).re + 1 / 2 := by
        by_cases h0 : (z : ℂ).re - 1 / 2 ≤ 0
        · have hk0 : k = 0 := Nat.ceil_eq_zero.mpr h0
          rw [hk0, Nat.cast_zero]; linarith
        · have hlt := Nat.ceil_lt_add_one (le_of_not_ge h0)
          rw [← hk_def] at hlt
          linarith
      have hk_bound : k < N := by
        have h1 : (k : ℝ) < (N : ℝ) := by linarith
        exact_mod_cast h1
      refine ⟨k, hk_bound, (ModularGroup.T ^ k)⁻¹ • z, ?_, smul_inv_smul _ z⟩
      have hzk : (((ModularGroup.T ^ k)⁻¹ • z : ℍ) : ℂ) = (z : ℂ) - (k : ℂ) := by
        have h1 : (((ModularGroup.T ^ k) • ((ModularGroup.T ^ k)⁻¹ • z) : ℍ) : ℂ) = (z : ℂ) := by
          rw [smul_inv_smul]
        rw [← mobiusC_eq_smul, mobiusC_T_pow] at h1
        linear_combination h1
      have hzre : z.re = (z : ℂ).re := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hzk]; simp; linarith [hzre]
      · rw [hzk]; simp; linarith [hzre]
      · change Real.sqrt 3 / 2 ≤ (((ModularGroup.T ^ k)⁻¹ • z : ℍ) : ℂ).im
        rw [hzk]; simp; exact hy3
    have hStrip1_bd : ∀ g : SL(2, ℤ),
        ∫⁻ τ in Strip1, ENNReal.ofReal (τ.im ^ 2 * (ux g (τ : ℂ) ^ 2 + uy g (τ : ℂ) ^ 2))
          ∂(volume : Measure ℍ) ≤
        (∫⁻ τ in ModularGroup.fd,
          ENNReal.ofReal (τ.im ^ 2 * (ux (g * 1) (τ : ℂ) ^ 2 + uy (g * 1) (τ : ℂ) ^ 2))
          ∂(volume : Measure ℍ)) +
        (∫⁻ τ in ModularGroup.fd,
          ENNReal.ofReal (τ.im ^ 2 * (ux (g * ModularGroup.S) (τ : ℂ) ^ 2 + uy (g * ModularGroup.S) (τ : ℂ) ^ 2))
          ∂(volume : Measure ℍ)) +
        (∫⁻ τ in ModularGroup.fd,
          ENNReal.ofReal (τ.im ^ 2 * (ux (g * (ModularGroup.S * ModularGroup.T)) (τ : ℂ) ^ 2 +
            uy (g * (ModularGroup.S * ModularGroup.T)) (τ : ℂ) ^ 2))
          ∂(volume : Measure ℍ)) +
        (∫⁻ τ in ModularGroup.fd,
          ENNReal.ofReal (τ.im ^ 2 * (ux (g * (ModularGroup.S * ModularGroup.T⁻¹)) (τ : ℂ) ^ 2 +
            uy (g * (ModularGroup.S * ModularGroup.T⁻¹)) (τ : ℂ) ^ 2))
          ∂(volume : Measure ℍ)) := by
      intro g
      have h4 : ∫⁻ τ in Strip1, ENNReal.ofReal (τ.im ^ 2 * (ux g (τ : ℂ) ^ 2 + uy g (τ : ℂ) ^ 2))
            ∂(volume : Measure ℍ) ≤
          (∫⁻ τ in ModularGroup.fd,
            ENNReal.ofReal (τ.im ^ 2 * (ux g (τ : ℂ) ^ 2 + uy g (τ : ℂ) ^ 2)) ∂(volume : Measure ℍ)) +
          (∫⁻ τ in ModularGroup.S • ModularGroup.fd,
            ENNReal.ofReal (τ.im ^ 2 * (ux g (τ : ℂ) ^ 2 + uy g (τ : ℂ) ^ 2)) ∂(volume : Measure ℍ)) +
          (∫⁻ τ in (ModularGroup.S * ModularGroup.T) • ModularGroup.fd,
            ENNReal.ofReal (τ.im ^ 2 * (ux g (τ : ℂ) ^ 2 + uy g (τ : ℂ) ^ 2)) ∂(volume : Measure ℍ)) +
          (∫⁻ τ in (ModularGroup.S * ModularGroup.T⁻¹) • ModularGroup.fd,
            ENNReal.ofReal (τ.im ^ 2 * (ux g (τ : ℂ) ^ 2 + uy g (τ : ℂ) ^ 2)) ∂(volume : Measure ℍ)) :=
        (lintegral_mono_set strip_subset_four_fd).trans
          ((lintegral_union_le _ _ _).trans (add_le_add
            ((lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _) le_rfl)) le_rfl))
      rw [hsmul_grad g ModularGroup.S ModularGroup.fd measurableSet_fd,
        hsmul_grad g (ModularGroup.S * ModularGroup.T) ModularGroup.fd measurableSet_fd,
        hsmul_grad g (ModularGroup.S * ModularGroup.T⁻¹) ModularGroup.fd measurableSet_fd] at h4
      simpa only [mul_one] using h4
    have hStrip1_meas : MeasurableSet Strip1 := by
      have h1 : MeasurableSet {z : ℍ | -1 / 2 ≤ (z : ℂ).re} :=
        (isClosed_le continuous_const (Complex.continuous_re.comp UpperHalfPlane.continuous_coe)).measurableSet
      have h2 : MeasurableSet {z : ℍ | (z : ℂ).re ≤ 1 / 2} :=
        (isClosed_le (Complex.continuous_re.comp UpperHalfPlane.continuous_coe) continuous_const).measurableSet
      have h3 : MeasurableSet {z : ℍ | Real.sqrt 3 / 2 ≤ z.im} :=
        (isClosed_le continuous_const UpperHalfPlane.continuous_im).measurableSet
      have heq : Strip1 = ({z : ℍ | -1 / 2 ≤ (z : ℂ).re} ∩ {z : ℍ | (z : ℂ).re ≤ 1 / 2}) ∩
          {z : ℍ | Real.sqrt 3 / 2 ≤ z.im} := by
        ext z; simp [Strip1, and_assoc]
      rw [heq]; exact (h1.inter h2).inter h3
    have hsum_h : ∀ h : SL(2, ℤ),
        ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          ∫⁻ τ in ModularGroup.fd,
            ENNReal.ofReal (τ.im ^ 2 * (ux ((Quotient.out q) * h) (τ : ℂ) ^ 2 +
              uy ((Quotient.out q) * h) (τ : ℂ) ^ 2)) ∂(volume : Measure ℍ) = E_tot := by
      intro h
      refine Fintype.sum_bijective _ (hbij_right h) _ _ fun q => ?_
      refine setLIntegral_congr_fun measurableSet_fd fun τ _ => ?_
      have hrel : ((Quotient.out q) * h)⁻¹ *
          Quotient.out (QuotientGroup.mk ((Quotient.out q) * h) :
            SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) ∈ CongruenceSubgroup.Gamma N := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      dsimp only [ux, uy]
      rw [hfd_rel hrel (τ : ℂ) τ.im_pos]
    have hbiU_le : ∀ (g : SL(2, ℤ)) (s : Finset ℕ),
        ∫⁻ τ in ⋃ k ∈ s, (ModularGroup.T ^ k) • Strip1,
          ENNReal.ofReal (τ.im ^ 2 * (ux g (τ : ℂ) ^ 2 + uy g (τ : ℂ) ^ 2)) ∂(volume : Measure ℍ) ≤
        ∑ k ∈ s, ∫⁻ τ in (ModularGroup.T ^ k) • Strip1,
          ENNReal.ofReal (τ.im ^ 2 * (ux g (τ : ℂ) ^ 2 + uy g (τ : ℂ) ^ 2)) ∂(volume : Measure ℍ) := by
      classical
      intro g s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
    calc ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
            ∫⁻ τ in StripN,
              ENNReal.ofReal (τ.im ^ 2 * (ux (Quotient.out q) (τ : ℂ) ^ 2 + uy (Quotient.out q) (τ : ℂ) ^ 2))
              ∂(volume : Measure ℍ)
        ≤ ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
            ∑ k ∈ Finset.range N,
              ∫⁻ τ in (ModularGroup.T ^ k) • Strip1,
                ENNReal.ofReal (τ.im ^ 2 * (ux (Quotient.out q) (τ : ℂ) ^ 2 + uy (Quotient.out q) (τ : ℂ) ^ 2))
                ∂(volume : Measure ℍ) :=
          Finset.sum_le_sum fun q _ => (lintegral_mono_set hcovN).trans (hbiU_le _ _)
      _ = ∑ k ∈ Finset.range N, ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
            ∫⁻ τ in Strip1,
              ENNReal.ofReal (τ.im ^ 2 * (ux ((Quotient.out q) * ModularGroup.T ^ k) (τ : ℂ) ^ 2 +
                uy ((Quotient.out q) * ModularGroup.T ^ k) (τ : ℂ) ^ 2)) ∂(volume : Measure ℍ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => ?_
          exact hsmul_grad (Quotient.out q) (ModularGroup.T ^ k) Strip1 hStrip1_meas
      _ ≤ ∑ k ∈ Finset.range N, (E_tot + E_tot + E_tot + E_tot) := by
          refine Finset.sum_le_sum fun k _ => ?_
          refine (Finset.sum_le_sum fun q _ => hStrip1_bd ((Quotient.out q) * ModularGroup.T ^ k)).trans_eq ?_
          simp only [Finset.sum_add_distrib, mul_assoc]
          exact congrArg₂ (· + ·)
            (congrArg₂ (· + ·)
              (congrArg₂ (· + ·)
                (hsum_h (ModularGroup.T ^ k * 1))
                (hsum_h (ModularGroup.T ^ k * ModularGroup.S)))
              (hsum_h (ModularGroup.T ^ k * (ModularGroup.S * ModularGroup.T))))
            (hsum_h (ModularGroup.T ^ k * (ModularGroup.S * ModularGroup.T⁻¹)))
      _ = (4 : ENNReal) * (N : ENNReal) * E_tot := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have h4E : E_tot + E_tot + E_tot + E_tot = (4 : ENNReal) * E_tot := by ring
          rw [h4E]; ring
  -- LOWER BOUND: Wirtinger on each horizontal slice of `StripN`, plus `N` disjoint copies of `fdHalf`
  have hlower_slice : ∀ g : SL(2, ℤ),
      ENNReal.ofReal (3 * Real.pi ^ 2 / (N : ℝ) ^ 2) *
        (∫⁻ τ in StripN, ENNReal.ofReal (u g (τ : ℂ) ^ 2) ∂(volume : Measure ℍ)) ≤
      ∫⁻ τ in StripN, ENNReal.ofReal (τ.im ^ 2 * (ux g (τ : ℂ) ^ 2 + uy g (τ : ℂ) ^ 2))
        ∂(volume : Measure ℍ) := by
    intro g
    have hmeas_u : Measurable (fun τ : ℍ => ENNReal.ofReal (u g (τ : ℂ) ^ 2)) :=
      Measurable.ennreal_ofReal ((((hu_smooth g).continuousOn.pow 2).comp_continuous
        UpperHalfPlane.continuous_coe fun τ => τ.im_pos).measurable)
    have hmeas_g : Measurable (fun τ : ℍ =>
        ENNReal.ofReal ((τ : ℂ).im ^ 2 * (ux g (τ : ℂ) ^ 2 + uy g (τ : ℂ) ^ 2))) :=
      Measurable.ennreal_ofReal ((UpperHalfPlane.continuous_im.pow 2).mul
        ((((hux_smooth g).continuousOn.pow 2).add ((huy_smooth g).continuousOn.pow 2)).comp_continuous
          UpperHalfPlane.continuous_coe fun τ => τ.im_pos)).measurable
    change ENNReal.ofReal (3 * Real.pi ^ 2 / (N : ℝ) ^ 2) *
        (∫⁻ τ in StripN, ENNReal.ofReal (u g (τ : ℂ) ^ 2) ∂(volume : Measure ℍ)) ≤
      ∫⁻ τ in StripN, ENNReal.ofReal ((τ : ℂ).im ^ 2 * (ux g (τ : ℂ) ^ 2 + uy g (τ : ℂ) ^ 2))
        ∂(volume : Measure ℍ)
    rw [setLIntegral_uhp_eq_prod (F := fun z : ℂ => u g z ^ 2) hStripN_meas hmeas_u,
      setLIntegral_uhp_eq_prod (F := fun z : ℂ => z.im ^ 2 * (ux g z ^ 2 + uy g z ^ 2)) hStripN_meas hmeas_g,
      hStripN_img]
    let μx : Measure ℝ := volume.restrict (Set.Ioc (-1 / 2 : ℝ) ((N : ℝ) - 1 / 2))
    let μy : Measure ℝ := volume.restrict (Set.Ici (Real.sqrt 3 / 2 : ℝ))
    have hprod : μx.prod μy = volume.restrict (Set.Ioc (-1 / 2 : ℝ) ((N : ℝ) - 1 / 2) ×ˢ Set.Ici (Real.sqrt 3 / 2 : ℝ)) :=
      Measure.prod_restrict _ _
    have hstep_ux : ∫⁻ p in (Set.Ioc (-1 / 2 : ℝ) ((N : ℝ) - 1 / 2) ×ˢ Set.Ici (Real.sqrt 3 / 2 : ℝ)),
          ENNReal.ofReal (ux g ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2) ≤
        ∫⁻ p in (Set.Ioc (-1 / 2 : ℝ) ((N : ℝ) - 1 / 2) ×ˢ Set.Ici (Real.sqrt 3 / 2 : ℝ)),
          ENNReal.ofReal ((((p.1 : ℂ) + (p.2 : ℂ) * I).im ^ 2 *
            (ux g ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 + uy g ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)) / p.2 ^ 2) := by
      refine setLIntegral_mono' (measurableSet_Ioc.prod measurableSet_Ici) fun p hp => ?_
      have hy : 0 < p.2 := lt_of_lt_of_le (by positivity) hp.2
      have him : ((p.1 : ℂ) + (p.2 : ℂ) * I).im = p.2 := by simp
      rw [him, mul_div_cancel_left₀ _ (pow_ne_zero 2 hy.ne')]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _))
    refine le_trans ?_ hstep_ux
    rw [← hprod]
    have hmeas_ux2 : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (ux g ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2))
        (μx.prod μy) := by
      rw [hprod]
      exact (ENNReal.continuous_ofReal.comp_continuousOn
        (((hux_smooth g).continuousOn.pow 2).comp
          (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I).continuousOn
          fun p hp => by simp; exact lt_of_lt_of_le (by positivity) hp.2)).aemeasurable
        (measurableSet_Ioc.prod measurableSet_Ici)
    have hmeas_u2 : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (u g ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 / p.2 ^ 2))
        (μx.prod μy) := by
      rw [hprod]
      exact (ENNReal.continuous_ofReal.comp_continuousOn
        ((((hu_smooth g).continuousOn.pow 2).comp
          (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I).continuousOn
          fun p hp => by simp; exact lt_of_lt_of_le (by positivity) hp.2).div
          (continuousOn_snd.pow 2)
          fun p hp => pow_ne_zero 2 (lt_of_lt_of_le (by positivity) hp.2).ne')).aemeasurable
        (measurableSet_Ioc.prod measurableSet_Ici)
    rw [lintegral_prod_symm _ hmeas_u2, lintegral_prod_symm _ hmeas_ux2, ← lintegral_const_mul'']
    · refine setLIntegral_mono' measurableSet_Ici fun y hy => ?_
      have hypos : 0 < y := lt_of_lt_of_le (by positivity) hy
      have hab : (-1 / 2 : ℝ) < (N : ℝ) - 1 / 2 := by linarith
      have hper_u : Function.Periodic (fun x : ℝ => u g ((x : ℂ) + (y : ℂ) * I)) (N : ℝ) := fun x =>
        congrArg Complex.re (periodic_of_gamma_inv hf_inv g y hypos x)
      have hmean_0 : ∫ x in (0 : ℝ)..(N : ℝ), u g ((x : ℂ) + (y : ℂ) * I) = 0 := by
        have hint : IntervalIntegrable (fun x : ℝ => f (mobiusC g ((x : ℂ) + (y : ℂ) * I)))
            volume (0 : ℝ) (N : ℝ) :=
          ((contDiffOn_comp_mobiusC hf_smooth g).continuousOn.comp_continuous
            (by fun_prop) fun _ => by simp [hypos]).intervalIntegrable _ _
        have hre := Complex.reCLM.intervalIntegral_comp_comm hint
        change (∫ x in (0 : ℝ)..(N : ℝ), u g ((x : ℂ) + (y : ℂ) * I)) =
          (∫ x in (0 : ℝ)..(N : ℝ), f (mobiusC g ((x : ℂ) + (y : ℂ) * I))).re at hre
        rw [hre, hf_cusp g y hypos, Complex.zero_re]
      have hmean_shift : ∫ x in (-1 / 2 : ℝ)..((N : ℝ) - 1 / 2), u g ((x : ℂ) + (y : ℂ) * I) = 0 := by
        have h1 := hper_u.intervalIntegral_add_eq (-1 / 2 : ℝ) (0 : ℝ)
        rw [show (-1 / 2 : ℝ) + (N : ℝ) = (N : ℝ) - 1 / 2 by ring, zero_add] at h1
        rw [h1, hmean_0]
      have hdu_x : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) ((N : ℝ) - 1 / 2),
          HasDerivAt (fun t : ℝ => u g ((t : ℂ) + (y : ℂ) * I)) (ux g ((x : ℂ) + (y : ℂ) * I)) x := fun x _ => by
        have hz : ((x : ℂ) + (y : ℂ) * I) ∈ {z : ℂ | 0 < z.im} := by simp [hypos]
        have hfd := (((hu_smooth g).contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
        have hline : HasDerivAt (fun t : ℝ => (t : ℂ) + (y : ℂ) * I) 1 x := by
          simpa using Complex.ofRealCLM.hasDerivAt.add_const ((y : ℂ) * I)
        exact HasFDerivAt.comp_hasDerivAt (l := u g) x hfd hline
      have hwirt := wirtinger_interval hab hdu_x
        ((hu_smooth g).continuousOn.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * I).continuousOn
          fun _ _ => by simp [hypos])
        ((hux_smooth g).continuousOn.comp (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * I).continuousOn
          fun _ _ => by simp [hypos])
        (by
          have h := hper_u (-1 / 2 : ℝ)
          rwa [show (-1 / 2 : ℝ) + (N : ℝ) = (N : ℝ) - 1 / 2 by ring] at h)
        hmean_shift
      rw [show ((N : ℝ) - 1 / 2) - (-1 / 2 : ℝ) = (N : ℝ) by ring] at hwirt
      have hsq3_nn : (0 : ℝ) ≤ Real.sqrt 3 / 2 := by positivity
      have hsq3_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have hy' : Real.sqrt 3 / 2 ≤ y := hy
      have hy2_ge : 3 / 4 ≤ y ^ 2 := by nlinarith [hy', hsq3_nn, hsq3_sq]
      have hinv_le : (3 / 4 : ℝ) / y ^ 2 ≤ 1 := (div_le_one (pow_pos hypos 2)).mpr hy2_ge
      have hreal_ineq : (3 * Real.pi ^ 2 / (N : ℝ) ^ 2) *
          (∫ x in (-1 / 2 : ℝ)..((N : ℝ) - 1 / 2), u g ((x : ℂ) + (y : ℂ) * I) ^ 2 / y ^ 2) ≤
          ∫ x in (-1 / 2 : ℝ)..((N : ℝ) - 1 / 2), ux g ((x : ℂ) + (y : ℂ) * I) ^ 2 := by
        rw [intervalIntegral.integral_div]
        have hu_nn : 0 ≤ ∫ x in (-1 / 2 : ℝ)..((N : ℝ) - 1 / 2), u g ((x : ℂ) + (y : ℂ) * I) ^ 2 :=
          intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
        have h1 : (3 * Real.pi ^ 2 / (N : ℝ) ^ 2) *
            ((∫ x in (-1 / 2 : ℝ)..((N : ℝ) - 1 / 2), u g ((x : ℂ) + (y : ℂ) * I) ^ 2) / y ^ 2) =
            ((3 / 4 : ℝ) / y ^ 2) * ((4 * Real.pi ^ 2 / (N : ℝ) ^ 2) *
              ∫ x in (-1 / 2 : ℝ)..((N : ℝ) - 1 / 2), u g ((x : ℂ) + (y : ℂ) * I) ^ 2) := by
          field_simp [hNpos.ne', hypos.ne']
        rw [h1]
        have h2 : 0 ≤ (4 * Real.pi ^ 2 / (N : ℝ) ^ 2) *
            ∫ x in (-1 / 2 : ℝ)..((N : ℝ) - 1 / 2), u g ((x : ℂ) + (y : ℂ) * I) ^ 2 := by
          exact mul_nonneg (by positivity) hu_nn
        calc ((3 / 4 : ℝ) / y ^ 2) * ((4 * Real.pi ^ 2 / (N : ℝ) ^ 2) *
                ∫ x in (-1 / 2 : ℝ)..((N : ℝ) - 1 / 2), u g ((x : ℂ) + (y : ℂ) * I) ^ 2)
            ≤ 1 * ((4 * Real.pi ^ 2 / (N : ℝ) ^ 2) *
                ∫ x in (-1 / 2 : ℝ)..((N : ℝ) - 1 / 2), u g ((x : ℂ) + (y : ℂ) * I) ^ 2) :=
              mul_le_mul_of_nonneg_right hinv_le h2
          _ ≤ ∫ x in (-1 / 2 : ℝ)..((N : ℝ) - 1 / 2), ux g ((x : ℂ) + (y : ℂ) * I) ^ 2 := by
              rw [one_mul]; exact hwirt
      have hint_u : IntegrableOn (fun x : ℝ => u g ((x : ℂ) + (y : ℂ) * I) ^ 2 / y ^ 2)
          (Set.Ioc (-1 / 2 : ℝ) ((N : ℝ) - 1 / 2)) volume :=
        ((((hu_smooth g).continuousOn.pow 2).comp
          (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * I).continuousOn
          fun _ _ => by simp [hypos]).div_const (y ^ 2)).integrableOn_compact isCompact_Icc |>.mono_set
          Set.Ioc_subset_Icc_self
      have hint_ux : IntegrableOn (fun x : ℝ => ux g ((x : ℂ) + (y : ℂ) * I) ^ 2)
          (Set.Ioc (-1 / 2 : ℝ) ((N : ℝ) - 1 / 2)) volume :=
        (((hux_smooth g).continuousOn.pow 2).comp
          (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + (y : ℂ) * I).continuousOn
          fun _ _ => by simp [hypos]).integrableOn_compact isCompact_Icc |>.mono_set
          Set.Ioc_subset_Icc_self
      dsimp only [μx]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u
            (Filter.Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) (sq_nonneg _)),
          ← ofReal_integral_eq_lintegral_ofReal hint_ux
            (Filter.Eventually.of_forall fun _ => sq_nonneg _),
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * Real.pi ^ 2 / (N : ℝ) ^ 2),
          ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hab.le]
      exact ENNReal.ofReal_le_ofReal hreal_ineq
    · exact hmeas_u2.lintegral_prod_left'
  -- Disjoint translates `T^k • fdHalf ⊆ StripN` give `∑ q, ∫⁻_{StripN} u_q^2 dμ_ℍ ≥ N * M`
  let fdHalf : Set ℍ := {z : ℍ | -1 / 2 < (z : ℂ).re ∧ (z : ℂ).re ≤ 1 / 2 ∧ 1 ≤ Complex.normSq (z : ℂ)}
  have hfdHalf_meas : MeasurableSet fdHalf := by
    have h1 : MeasurableSet {z : ℍ | -1 / 2 < (z : ℂ).re} :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp UpperHalfPlane.continuous_coe)).measurableSet
    have h2 : MeasurableSet {z : ℍ | (z : ℂ).re ≤ 1 / 2} :=
      (isClosed_le (Complex.continuous_re.comp UpperHalfPlane.continuous_coe) continuous_const).measurableSet
    have h3 : MeasurableSet {z : ℍ | 1 ≤ Complex.normSq (z : ℂ)} :=
      (isClosed_le continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)).measurableSet
    have heq : fdHalf = ({z : ℍ | -1 / 2 < (z : ℂ).re} ∩ {z : ℍ | (z : ℂ).re ≤ 1 / 2}) ∩
        {z : ℍ | 1 ≤ Complex.normSq (z : ℂ)} := by
      ext z; simp [fdHalf, and_assoc]
    rw [heq]; exact (h1.inter h2).inter h3
  have hfd_ae_fdHalf : (ModularGroup.fd : Set ℍ) =ᵐ[volume] fdHalf := by
    refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
    · have hsub : ModularGroup.fd \ fdHalf ⊆ {z : ℍ | (z : ℂ).re = -1 / 2} := by
        intro z ⟨hfd, hnh⟩
        have habs := abs_le.mp hfd.2
        by_contra hne
        exact hnh ⟨lt_of_le_of_ne (by linarith [habs.1, show z.re = (z : ℂ).re from rfl]) (Ne.symm hne),
          habs.2, hfd.1⟩
      refine measure_mono_null hsub ?_
      rw [UpperHalfPlane.volume_eq_lintegral]
      have hnull_C : volume (UpperHalfPlane.coe '' {z : ℍ | (z : ℂ).re = -1 / 2}) = 0 := by
        have hmp : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
          Complex.volume_preserving_equiv_real_prod
        have hsub2 : Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' {z : ℍ | (z : ℂ).re = -1 / 2}) ⊆
            ({(-1 / 2 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ) := by
          rintro p ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
          exact ⟨by simpa using hτ, trivial⟩
        have hvol0 : volume (({(-1 / 2 : ℝ)} : Set ℝ) ×ˢ (Set.univ : Set ℝ)) = 0 := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
        have hvol1 : volume (Complex.measurableEquivRealProd ''
            (UpperHalfPlane.coe '' {z : ℍ | (z : ℂ).re = -1 / 2})) = 0 :=
          measure_mono_null hsub2 hvol0
        rwa [← hmp.measure_preimage_emb Complex.measurableEquivRealProd.measurableEmbedding,
          Set.preimage_image_eq _ Complex.measurableEquivRealProd.injective] at hvol1
      exact setLIntegral_measure_zero _ _ hnull_C
    · refine measure_mono_null ?_ measure_empty
      intro z ⟨hh, hnf⟩
      exact hnf ⟨hh.2.2, abs_le.mpr ⟨by linarith [hh.1, show z.re = (z : ℂ).re from rfl], hh.2.1⟩⟩
  have hlower_M : (N : ENNReal) * M ≤
      ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
        ∫⁻ τ in StripN, ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) (fun k => (ModularGroup.T ^ k) • fdHalf) := by
      intro k _ j _ hkj
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro z ⟨τ₁, hτ₁, rfl⟩ ⟨τ₂, hτ₂, hEq⟩
      have hre1 : (((ModularGroup.T ^ k : SL(2, ℤ)) • τ₁ : ℍ) : ℂ).re = (τ₁ : ℂ).re + (k : ℝ) := by
        rw [← mobiusC_eq_smul, mobiusC_T_pow]; simp
      have hre2 : (((ModularGroup.T ^ j : SL(2, ℤ)) • τ₂ : ℍ) : ℂ).re = (τ₂ : ℂ).re + (j : ℝ) := by
        rw [← mobiusC_eq_smul, mobiusC_T_pow]; simp
      have hre_eq : (τ₁ : ℂ).re + (k : ℝ) = (τ₂ : ℂ).re + (j : ℝ) := by
        dsimp only at hEq
        rw [← hre1, ← hre2, hEq]
      have hlt : |(k : ℝ) - (j : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith [hτ₁.1, hτ₁.2.1, hτ₂.1, hτ₂.2.1]
      have hne : (1 : ℝ) ≤ |(k : ℝ) - (j : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |(k : ℤ) - (j : ℤ)| := by
          rcases lt_or_gt_of_ne (show (k : ℤ) ≠ (j : ℤ) by exact_mod_cast hkj) with hlt' | hgt'
          · rw [abs_of_neg (by omega)]; omega
          · rw [abs_of_pos (by omega)]; omega
        exact_mod_cast h1
      linarith
    have hsubN : (⋃ k ∈ Finset.range N, (ModularGroup.T ^ k) • fdHalf) ⊆ StripN := by
      rintro z hz
      simp only [Set.mem_iUnion, Finset.mem_range] at hz
      obtain ⟨k, hk, τ, hτ, rfl⟩ := hz
      have hre : (((ModularGroup.T ^ k : SL(2, ℤ)) • τ : ℍ) : ℂ).re = (τ : ℂ).re + (k : ℝ) := by
        rw [← mobiusC_eq_smul, mobiusC_T_pow]; simp
      have him : (((ModularGroup.T ^ k : SL(2, ℤ)) • τ : ℍ) : ℂ).im = (τ : ℂ).im := by
        rw [← mobiusC_eq_smul, mobiusC_T_pow]; simp
      have hsq3 : Real.sqrt 3 / 2 ≤ τ.im := by
        have h1 : 3 / 4 ≤ τ.im ^ 2 := by
          have hn := hτ.2.2; rw [Complex.normSq_apply] at hn
          have hτim : τ.im = (τ : ℂ).im := rfl
          rw [hτim]
          nlinarith [hτ.1, hτ.2.1, hn]
        have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have h2 : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
          rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), h4]
        rw [← h2, ← Real.sqrt_sq τ.im_pos.le]
        exact Real.sqrt_le_sqrt h1
      have hk_le : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
      refine ⟨by rw [hre]; linarith [hτ.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)],
        by rw [hre]; linarith [hτ.2.1, hk_le], by change Real.sqrt 3 / 2 ≤ (((ModularGroup.T ^ k : SL(2, ℤ)) • τ : ℍ) : ℂ).im; rw [him]; exact hsq3⟩
    have hsum_u_k : ∀ k : ℕ,
        ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
          ∫⁻ τ in ModularGroup.fd, ENNReal.ofReal (u ((Quotient.out q) * ModularGroup.T ^ k) (τ : ℂ) ^ 2)
            ∂(volume : Measure ℍ) = M := by
      intro k
      refine Fintype.sum_bijective _ (hbij_right (ModularGroup.T ^ k)) _ _ fun q => ?_
      refine setLIntegral_congr_fun measurableSet_fd fun τ _ => ?_
      have hrel : ((Quotient.out q) * ModularGroup.T ^ k)⁻¹ *
          Quotient.out (QuotientGroup.mk ((Quotient.out q) * ModularGroup.T ^ k) :
            SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N) ∈ CongruenceSubgroup.Gamma N := by
        rw [← QuotientGroup.eq, QuotientGroup.out_eq']
      rw [hu_rel hrel (τ : ℂ) τ.im_pos]
    calc (N : ENNReal) * M
        = ∑ _k ∈ Finset.range N, M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ k ∈ Finset.range N, ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
            ∫⁻ τ in ModularGroup.fd,
              ENNReal.ofReal (u ((Quotient.out q) * ModularGroup.T ^ k) (τ : ℂ) ^ 2)
              ∂(volume : Measure ℍ) := Finset.sum_congr rfl fun k _ => (hsum_u_k k).symm
      _ = ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N, ∑ k ∈ Finset.range N,
            ∫⁻ τ in (ModularGroup.T ^ k) • fdHalf,
              ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hsmul_u (Quotient.out q) (ModularGroup.T ^ k) fdHalf hfdHalf_meas,
            setLIntegral_congr hfd_ae_fdHalf]
      _ = ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
            ∫⁻ τ in ⋃ k ∈ Finset.range N, (ModularGroup.T ^ k) • fdHalf,
              ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          symm
          exact lintegral_biUnion_finset hdisj
            (fun k _ => (Homeomorph.smul (Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ k))).measurableEmbedding.measurableSet_image.mpr hfdHalf_meas) _
      _ ≤ ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
            ∫⁻ τ in StripN, ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ) :=
          Finset.sum_le_sum fun _ _ => lintegral_mono_set hsubN
  -- Combine lower bound, upper bound, and global energy bound!
  have hchain : ENNReal.ofReal (3 * Real.pi ^ 2 / (N : ℝ) ^ 2) * ((N : ENNReal) * M) ≤
      (4 : ENNReal) * (N : ENNReal) * (ENNReal.ofReal lam * M) := by
    calc ENNReal.ofReal (3 * Real.pi ^ 2 / (N : ℝ) ^ 2) * ((N : ENNReal) * M)
        ≤ ENNReal.ofReal (3 * Real.pi ^ 2 / (N : ℝ) ^ 2) *
            ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
              ∫⁻ τ in StripN, ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ) :=
          mul_le_mul' le_rfl hlower_M
      _ = ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
            ENNReal.ofReal (3 * Real.pi ^ 2 / (N : ℝ) ^ 2) *
              ∫⁻ τ in StripN, ENNReal.ofReal (u (Quotient.out q) (τ : ℂ) ^ 2) ∂(volume : Measure ℍ) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ q : SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma N,
            ∫⁻ τ in StripN,
              ENNReal.ofReal (τ.im ^ 2 * (ux (Quotient.out q) (τ : ℂ) ^ 2 + uy (Quotient.out q) (τ : ℂ) ^ 2))
              ∂(volume : Measure ℍ) :=
          Finset.sum_le_sum fun q _ => hlower_slice (Quotient.out q)
      _ ≤ (4 : ENNReal) * (N : ENNReal) * E_tot := hupper
      _ ≤ (4 : ENNReal) * (N : ENNReal) * (ENNReal.ofReal lam * M) := mul_le_mul' le_rfl hE_le
  have hNM_ne0 : (N : ENNReal) * M ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hN) hM_pos.ne'
  have hNM_top : (N : ENNReal) * M ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hM_lt_top.ne
  have h4eq : (4 : ENNReal) * (N : ENNReal) * (ENNReal.ofReal lam * M) =
      ENNReal.ofReal (4 * lam) * ((N : ENNReal) * M) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), show ENNReal.ofReal (4 : ℝ) = (4 : ENNReal) by norm_num]
    ring
  rw [h4eq] at hchain
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNM_top) hchain
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 3 * Real.pi ^ 2 / (N : ℝ) ^ 2),
    ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ 4 * lam)] at htr
  have hNM_pos : 0 < (N : ENNReal).toReal * M.toReal := by
    rw [← ENNReal.toReal_mul]; exact ENNReal.toReal_pos hNM_ne0 hNM_top
  have hreal : 3 * Real.pi ^ 2 / (N : ℝ) ^ 2 ≤ 4 * lam := by nlinarith
  have hdiv : 3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2) = (3 * Real.pi ^ 2 / (N : ℝ) ^ 2) / 4 := by
    field_simp [hNpos.ne']
  linarith


private lemma level_ge_two_of_ne_top {Γ : Subgroup SL(2, ℤ)} (hne : Γ ≠ ⊤)
    {N : ℕ} (hN : N ≠ 0) (hle : CongruenceSubgroup.Gamma N ≤ Γ) : 2 ≤ N := by
  by_contra hlt
  have hN1 : N = 1 := by omega
  subst hN1
  apply hne
  rw [eq_top_iff]
  intro g _
  refine hle ?_
  rw [CongruenceSubgroup.Gamma_mem]
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private lemma exists_real_maass_form {N : ℕ} {f : ℂ → ℂ} {lam : ℝ}
    (hf_smooth : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hf_ne : ∃ z : ℍ, f (z : ℂ) ≠ 0)
    (hf_inv : ∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ))
    (hf_L2 : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (hf_eig : ∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = lam • f (z : ℂ)) :
    ∃ h : ℂ → ℂ,
      ContDiffOn ℝ ∞ h {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → (h z).im = 0) ∧
      (∃ z : ℍ, h (z : ℂ) ≠ 0) ∧
      (∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
        h (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = h (z : ℂ)) ∧
      (∀ g : SL(2, ℤ),
        IntegrableOn (fun z : ℍ => ‖h ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) ∧
      (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian h (z : ℂ) = lam • h (z : ℂ)) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hproj : ∀ (L : ℂ →L[ℝ] ℂ), (∀ w : ℂ, (L w).im = 0) → (∀ w : ℂ, ‖L w‖ ≤ ‖w‖) →
      ContDiffOn ℝ ∞ (fun z => L (f z)) {z : ℂ | 0 < z.im} ∧
      (∀ z : ℂ, 0 < z.im → (L (f z)).im = 0) ∧
      (∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
        L (f (((g : SL(2, ℤ)) • z : ℍ) : ℂ)) = L (f (z : ℂ))) ∧
      (∀ g : SL(2, ℤ),
        IntegrableOn (fun z : ℍ => ‖L (f ((g • z : ℍ) : ℂ))‖ ^ 2) ModularGroup.fd) ∧
      (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian (fun w => L (f w)) (z : ℂ) =
        lam • L (f (z : ℂ))) := by
    intro L hLim hLnorm
    refine ⟨L.contDiff.comp_contDiffOn hf_smooth, fun z _ => hLim (f z),
      fun g z => congrArg L (hf_inv g z), ?_, ?_⟩
    · intro g
      have hcont_f : Continuous (fun z : ℍ => f ((g • z : ℍ) : ℂ)) :=
        hf_smooth.continuousOn.comp_continuous
          (UpperHalfPlane.continuous_coe.comp (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)))
          (fun z => (g • z).im_pos)
      have hcont_n : Continuous (fun z : ℍ => ‖L (f ((g • z : ℍ) : ℂ))‖ ^ 2) :=
        (L.continuous.comp hcont_f).norm.pow 2
      refine (hf_L2 g).mono' hcont_n.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hLnorm _) 2
    · intro z
      have hfat : ContDiffAt ℝ 2 f (z : ℂ) :=
        (hf_smooth.contDiffAt (hopen.mem_nhds z.im_pos)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [laplacian_clm_comp hfat, ← L.map_smul, hf_eig z, L.map_smul]
  obtain ⟨z₀, hz₀⟩ := hf_ne
  let Lre : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM
  let Lim : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM
  by_cases hre0 : (f (z₀ : ℂ)).re ≠ 0
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hproj Lre (fun w => by simp [Lre])
      (fun w => by simpa [Lre, Complex.norm_real] using Complex.abs_re_le_norm w)
    exact ⟨fun z => Lre (f z), h1, h2, ⟨z₀, by simpa [Lre] using hre0⟩, h3, h4, h5⟩
  · push Not at hre0
    have him0 : (f (z₀ : ℂ)).im ≠ 0 := by
      intro h; exact hz₀ (Complex.ext hre0 h)
    obtain ⟨h1, h2, h3, h4, h5⟩ := hproj Lim (fun w => by simp [Lim])
      (fun w => by simpa [Lim, Complex.norm_real] using Complex.abs_im_le_norm w)
    exact ⟨fun z => Lim (f z), h1, h2, ⟨z₀, by simpa [Lim] using him0⟩, h3, h4, h5⟩

private lemma roelcke_level_le_five_false {N : ℕ} (hN : N ≠ 0) (hN5 : N ≤ 5)
    {eigenvalue : ℝ} (hlt : eigenvalue < 1 / 4)
    (hgap : 3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2) ≤ eigenvalue) : False := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hN_le : (N : ℝ) ≤ 5 := by exact_mod_cast hN5
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have h4N2 : 4 * (N : ℝ) ^ 2 ≤ 100 := by nlinarith
  have h27 : (27 : ℝ) < 3 * Real.pi ^ 2 := by nlinarith
  have h14 : (1 / 4 : ℝ) < 3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) (by positivity)]
    nlinarith
  linarith

def H1 : Prop :=
  ∀ (N : ℕ), 2 ≤ N →
  ∀ (f : ℂ → ℂ) (eigenvalue : ℝ), 0 < eigenvalue → eigenvalue < 6 / 25 →
    ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∀ z : ℂ, 0 < z.im → (f z).im = 0) →
    (∃ z : ℍ, f (z : ℂ) ≠ 0) →
    (∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ)) →
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) →
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) →
    (∃ (g : SL(2, ℤ)) (y : ℝ), 0 < y ∧
      ∫ x in (0 : ℝ)..(N : ℝ),
        f ((((g 0 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 0 1 : ℤ) : ℂ)) /
          (((g 1 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 1 1 : ℤ) : ℂ))) ≠ 0) →
    False

def H2 : Prop :=
  ∀ (N : ℕ), 6 ≤ N →
  ∀ (f : ℂ → ℂ) (eigenvalue : ℝ),
    3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2) ≤ eigenvalue → eigenvalue ≤ 3 / 16 →
    ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∀ z : ℂ, 0 < z.im → (f z).im = 0) →
    (∃ z : ℍ, f (z : ℂ) ≠ 0) →
    (∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ)) →
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) →
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) →
    (∀ (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      ∫ x in (0 : ℝ)..(N : ℝ),
        f ((((g 0 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 0 1 : ℤ) : ℂ)) /
          (((g 1 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 1 1 : ℤ) : ℂ))) = 0) →
    False

def H3 : Prop :=
  ∀ (N : ℕ), 6 ≤ N →
  ∀ (f : ℂ → ℂ) (eigenvalue : ℝ),
    3 / 16 < eigenvalue → eigenvalue ≤ 975 / 4096 →
    ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∀ z : ℂ, 0 < z.im → (f z).im = 0) →
    (∃ z : ℍ, f (z : ℂ) ≠ 0) →
    (∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ)) →
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) →
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) →
    (∀ (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      ∫ x in (0 : ℝ)..(N : ℝ),
        f ((((g 0 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 0 1 : ℤ) : ℂ)) /
          (((g 1 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 1 1 : ℤ) : ℂ))) = 0) →
    False

def H4 : Prop :=
  ∀ (N : ℕ), 6 ≤ N →
  ∀ (f : ℂ → ℂ) (eigenvalue : ℝ),
    975 / 4096 < eigenvalue → eigenvalue < 6 / 25 →
    ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im} →
    (∀ z : ℂ, 0 < z.im → (f z).im = 0) →
    (∃ z : ℍ, f (z : ℂ) ≠ 0) →
    (∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ)) →
    (∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd) →
    (∀ z : ℍ, (-(z.im ^ 2)) • Laplacian.laplacian f (z : ℂ) = eigenvalue • f (z : ℂ)) →
    (∀ (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      ∫ x in (0 : ℝ)..(N : ℝ),
        f ((((g 0 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 0 1 : ℤ) : ℂ)) /
          (((g 1 0 : ℤ) : ℂ) * ((x : ℂ) + (y : ℂ) * I) + ((g 1 1 : ℤ) : ℂ))) = 0) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_selberg_s_1_4_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 Γ hne_top hΓ _hne_top2 f eigenvalue hpos h625 hsmooth hne hinv hL2 heig
  obtain ⟨N, hN0, hle⟩ := hΓ
  have hN2 : 2 ≤ N := level_ge_two_of_ne_top hne_top hN0 hle
  have hinvN : ∀ (g : CongruenceSubgroup.Gamma N) (z : ℍ),
      f (((g : SL(2, ℤ)) • z : ℍ) : ℂ) = f (z : ℂ) :=
    fun g z => hinv ⟨(g : SL(2, ℤ)), hle g.2⟩ z
  obtain ⟨h, hh_smooth, hh_real, hh_ne, hh_inv, hh_L2, hh_eig⟩ :=
    exists_real_maass_form hsmooth hne hinvN hL2 heig
  by_cases hcusp : ∀ (g : SL(2, ℤ)) (y : ℝ), 0 < y →
      ∫ x in (0 : ℝ)..(N : ℝ), h (mobiusC g ((x : ℂ) + (y : ℂ) * I)) = 0
  · have hgap : 3 * Real.pi ^ 2 / (4 * (N : ℝ) ^ 2) ≤ eigenvalue :=
      roelcke_huxley_spectral_gap hN0 hpos hh_smooth hh_real hh_ne hh_inv hh_L2 hh_eig hcusp
    by_cases hN5 : N ≤ 5
    · exact roelcke_level_le_five_false hN0 hN5 (by linarith) hgap
    · have hN6 : 6 ≤ N := by omega
      by_cases h316 : eigenvalue ≤ 3 / 16
      · exact h2 N hN6 h eigenvalue hgap h316 hh_smooth hh_real hh_ne hh_inv hh_L2 hh_eig hcusp
      · push Not at h316
        by_cases hks : eigenvalue ≤ 975 / 4096
        · exact h3 N hN6 h eigenvalue h316 hks hh_smooth hh_real hh_ne hh_inv hh_L2 hh_eig hcusp
        · push Not at hks
          exact h4 N hN6 h eigenvalue hks h625 hh_smooth hh_real hh_ne hh_inv hh_L2 hh_eig hcusp
  · push Not at hcusp
    exact h1 N hN2 h eigenvalue hpos h625 hh_smooth hh_real hh_ne hh_inv hh_L2 hh_eig hcusp

end OMA.R_wp_selberg_s_1_4_conjecture_R2_H2_R1_H2_R1
