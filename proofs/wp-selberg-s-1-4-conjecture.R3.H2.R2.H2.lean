import OMAReductions.R_wp_selberg_s_1_4_conjecture_R3_H2_R2
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra)
-- The change of variables and strip lemmas below are due to Xavier Butler.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ef35be8977476aff8d34c10b436c5785d4622acf/proofs/wp-selberg-s-1-4-conjecture.R3.H1.lean (via LTS Wiki)
-- The last step extracts good heights by Tonelli, without using the eigenfunction equation.

namespace SparseCusps
open scoped Real ContDiff MatrixGroups UpperHalfPlane
open Complex Filter MeasureTheory Topology Set

/-- Möbius action of `g : SL(2, ℤ)` as a function `ℂ → ℂ`. -/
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

private lemma contDiffOn_mobiusC (g : SL(2, ℤ)) :
    ContDiffOn ℂ ∞ (mobiusC g) {z : ℂ | 0 < z.im} := by
  have h1 : ContDiffOn ℂ ∞ (fun z : ℂ => ((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ))
      {z : ℂ | 0 < z.im} := (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  have h2 : ContDiffOn ℂ ∞ (fun z : ℂ => ((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ))
      {z : ℂ | 0 < z.im} := (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  exact h1.div h2 fun z hz => mobiusC_denom_ne_zero g hz

private lemma contDiffOn_comp_mobiusC {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (g : SL(2, ℤ)) :
    ContDiffOn ℝ ∞ (fun z : ℂ => f (mobiusC g z)) {z : ℂ | 0 < z.im} := by
  have hgR : ContDiffOn ℝ ∞ (mobiusC g) {z : ℂ | 0 < z.im} :=
    (contDiffOn_mobiusC g).restrict_scalars ℝ
  exact hf.comp hgR fun z hz => mobiusC_im_pos g hz

private lemma mobiusC_mul (g₁ g₂ : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    mobiusC (g₁ * g₂) z = mobiusC g₁ (mobiusC g₂ z) := by
  let τ : ℍ := ⟨z, hz⟩
  have h1 : mobiusC (g₁ * g₂) (τ : ℂ) = (((g₁ * g₂) • τ : ℍ) : ℂ) := mobiusC_eq_smul (g₁ * g₂) τ
  have h2 : mobiusC g₁ (mobiusC g₂ (τ : ℂ)) = ((g₁ • (g₂ • τ) : ℍ) : ℂ) := by
    rw [mobiusC_eq_smul g₂ τ, mobiusC_eq_smul g₁ (g₂ • τ)]
  rw [h1, h2, mul_smul]

private lemma lintegral_strip_lt_top {f : ℂ → ℂ} (hf : ContinuousOn f {z : ℂ | 0 < z.im})
    (hL2 : IntegrableOn (fun z : ℍ => ‖f (z : ℂ)‖ ^ 2) ModularGroup.fd) :
    ∫⁻ p : ℝ × ℝ in (Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioi (1 : ℝ)),
      ENNReal.ofReal (‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) < ⊤ := by
  let S : Set (ℝ × ℝ) := Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Ioi (1 : ℝ)
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Ioi
  let e : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd
  have he_symm : ∀ p : ℝ × ℝ, e.symm p = (p.1 : ℂ) + (p.2 : ℂ) * I := fun p => by
    apply Complex.ext <;> simp [e]
  have hmp : MeasurePreserving e.symm volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  have hsub : e.symm '' S ⊆ UpperHalfPlane.coe '' ModularGroup.fd := by
    rintro z ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hy0 : 0 < y := lt_trans zero_lt_one hy
    have hz_eq : e.symm (x, y) = (x : ℂ) + (y : ℂ) * I := he_symm (x, y)
    let τ : ℍ := ⟨e.symm (x, y), by rw [hz_eq]; simp [hy0]⟩
    refine ⟨τ, ?_, rfl⟩
    change 1 ≤ Complex.normSq (τ : ℂ) ∧ |(τ : ℂ).re| ≤ 1 / 2
    have hre : (τ : ℂ).re = x := by simp [τ, hz_eq]
    have him : (τ : ℂ).im = y := by simp [τ, hz_eq]
    refine ⟨?_, ?_⟩
    · rw [Complex.normSq_apply, hre, him]
      have hy1 : 1 < y := hy
      nlinarith [sq_nonneg x, hy1.le]
    · rw [hre, abs_le]
      exact hx
  have hmp_coe : MeasurePreserving UpperHalfPlane.coe
      (volume.comap UpperHalfPlane.coe) (volume.restrict (Set.range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have hfd_meas : MeasurableSet ModularGroup.fd := by
    have h1 : IsClosed {z : ℍ | 1 ≤ Complex.normSq (z : ℂ)} :=
      isClosed_le continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)
    have h2 : IsClosed {z : ℍ | |(z : ℂ).re| ≤ 1 / 2} :=
      isClosed_le (continuous_abs.comp (Complex.continuous_re.comp UpperHalfPlane.continuous_coe))
        continuous_const
    exact (h1.inter h2).measurableSet
  let gC : ℂ → ENNReal := fun z => ENNReal.ofReal (‖f z‖ ^ 2 / z.im ^ 2)
  have hstep1 : ∫⁻ p in S, ENNReal.ofReal (‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) =
      ∫⁻ z in e.symm '' S, gC z := by
    have hcongr : ∫⁻ p in S, ENNReal.ofReal (‖f ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 / p.2 ^ 2) =
        ∫⁻ p in S, gC (e.symm p) := by
      refine setLIntegral_congr_fun hS_meas fun p _ => ?_
      simp [gC, he_symm p]
    rw [hcongr, ← hmp.setLIntegral_comp_emb e.symm.measurableEmbedding]
  have hstep2 : ∫⁻ z in e.symm '' S, gC z ≤ ∫⁻ z in UpperHalfPlane.coe '' ModularGroup.fd, gC z :=
    lintegral_mono_set hsub
  have hstep3 : ∫⁻ z in UpperHalfPlane.coe '' ModularGroup.fd, gC z =
      ∫⁻ τ in ModularGroup.fd, ENNReal.ofReal (‖f (τ : ℂ)‖ ^ 2) ∂(volume : Measure ℍ) := by
    have hdens : (volume : Measure ℍ) = (volume.comap UpperHalfPlane.coe).withDensity
        fun z => (((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 : NNReal) : ENNReal) :=
      UpperHalfPlane.volume_def
    have hdens_meas : Measurable
        (fun z : ℍ => (((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2 : NNReal) : ENNReal)) := by
      refine Measurable.coe_nnreal_ennreal ?_
      refine Measurable.pow_const ?_ 2
      exact measurable_const.div (UpperHalfPlane.continuous_im.measurable.subtype_mk)
    have hfn_meas : Measurable (fun τ : ℍ => ENNReal.ofReal (‖f (τ : ℂ)‖ ^ 2)) := by
      refine Measurable.ennreal_ofReal ?_
      have hcomp : Continuous (fun τ : ℍ => f (τ : ℂ)) :=
        hf.comp_continuous UpperHalfPlane.continuous_coe fun τ => τ.im_pos
      exact ((hcomp.norm).pow 2).measurable
    rw [hdens, setLIntegral_withDensity_eq_setLIntegral_mul _ hdens_meas hfn_meas hfd_meas]
    have hsub_rng : UpperHalfPlane.coe '' ModularGroup.fd ⊆ Set.range UpperHalfPlane.coe :=
      Set.image_subset_range _ _
    rw [← Set.inter_eq_self_of_subset_left hsub_rng, ← Measure.restrict_restrict'
      UpperHalfPlane.measurableEmbedding_coe.measurableSet_range,
      ← hmp_coe.setLIntegral_comp_emb UpperHalfPlane.measurableEmbedding_coe]
    refine setLIntegral_congr_fun hfd_meas fun τ _ => ?_
    simp only [gC, div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _), Pi.mul_apply]
    rw [mul_comm]
    congr 1
    rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (sq_nonneg _))]
    congr 1
    ext
    simp [sq]
  have hlt : ∫⁻ τ in ModularGroup.fd, ENNReal.ofReal (‖f (τ : ℂ)‖ ^ 2) ∂(volume : Measure ℍ) < ⊤ := by
    have h1 := hL2.2
    rw [HasFiniteIntegral] at h1
    refine lt_of_le_of_lt (le_of_eq ?_) h1
    refine setLIntegral_congr_fun hfd_meas fun τ _ => ?_
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  rw [hstep1]
  exact lt_of_le_of_lt (hstep2.trans_eq hstep3) hlt

private lemma mobiusC_T_pow (k : ℕ) (z : ℂ) : mobiusC (ModularGroup.T ^ k) z = z + (k : ℂ) := by
  induction k with
  | zero => simp [mobiusC]
  | succ k ih =>
    have hpow : (ModularGroup.T ^ (k + 1) : SL(2, ℤ)) = ModularGroup.T ^ k * ModularGroup.T :=
      pow_succ _ _
    have h00 : ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 ∧
        ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = (k : ℤ) ∧
        ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 ∧
        ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
      clear ih hpow
      induction k with
      | zero => simp
      | succ m ihm =>
        have hm : ∀ i j : Fin 2,
            ((ModularGroup.T ^ (m + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j =
            ((ModularGroup.T ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 0 *
              (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
            ((ModularGroup.T ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 1 *
              (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 j := by
          intro i j; rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hm 0 0, ihm.1, ihm.2.1]; simp [ModularGroup.T]
        · rw [hm 0 1, ihm.1, ihm.2.1]; simp [ModularGroup.T]; ring
        · rw [hm 1 0, ihm.2.2.1, ihm.2.2.2]; simp [ModularGroup.T]
        · rw [hm 1 1, ihm.2.2.1, ihm.2.2.2]; simp [ModularGroup.T]
    have hm : ∀ i j : Fin 2,
        ((ModularGroup.T ^ (k + 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j =
        ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 0 *
          (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
        ((ModularGroup.T ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i 1 *
          (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 j := by
      intro i j; rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    unfold mobiusC
    rw [hm 0 0, hm 0 1, hm 1 0, hm 1 1, h00.1, h00.2.1, h00.2.2.1, h00.2.2.2]
    simp [ModularGroup.T]
    ring

private lemma lintegral_period_strip_lt_top {N : ℕ} {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {z : ℂ | 0 < z.im})
    (hL2 : ∀ g : SL(2, ℤ),
      IntegrableOn (fun z : ℍ => ‖f ((g • z : ℍ) : ℂ)‖ ^ 2) ModularGroup.fd)
    (g : SL(2, ℤ)) :
    ∫⁻ p : ℝ × ℝ in (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioi (1 : ℝ)),
      ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2) < ⊤ := by
  have hstrip_k : ∀ k : ℕ,
      ∫⁻ p : ℝ × ℝ in (Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ)),
        ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2) < ⊤ := by
    intro k
    let gk : SL(2, ℤ) := g * ModularGroup.T ^ k
    have hL2k : IntegrableOn (fun z : ℍ => ‖f (mobiusC gk (z : ℂ))‖ ^ 2) ModularGroup.fd := by
      refine (hL2 gk).congr_fun (fun z _ => ?_) (by
        have h1 : IsClosed {z : ℍ | 1 ≤ Complex.normSq (z : ℂ)} :=
          isClosed_le continuous_const (Complex.continuous_normSq.comp UpperHalfPlane.continuous_coe)
        have h2 : IsClosed {z : ℍ | |(z : ℂ).re| ≤ 1 / 2} :=
          isClosed_le (continuous_abs.comp (Complex.continuous_re.comp UpperHalfPlane.continuous_coe))
            continuous_const
        exact (h1.inter h2).measurableSet)
      rw [mobiusC_eq_smul]
    have hfin := lintegral_strip_lt_top (contDiffOn_comp_mobiusC hf gk).continuousOn hL2k
    have hshift_mob : ∀ (x y : ℝ), 0 < y →
        f (mobiusC gk ((x : ℂ) + (y : ℂ) * I)) =
          f (mobiusC g (((x + (k : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) := by
      intro x y hy
      have hz_im : 0 < ((x : ℂ) + (y : ℂ) * I).im := by simp [hy]
      rw [mobiusC_mul g (ModularGroup.T ^ k) hz_im, mobiusC_T_pow]
      congr 2; push_cast; ring
    let sh : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.addRight (k : ℝ)).prodCongr (MeasurableEquiv.refl ℝ)
    have hsh : ∀ p : ℝ × ℝ, sh p = (p.1 + (k : ℝ), p.2) := fun _ => rfl
    have hmp : MeasurePreserving sh volume volume :=
      (measurePreserving_add_right volume (k : ℝ)).prod (MeasurePreserving.id volume)
    have himg : sh '' (Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ×ˢ Set.Ioi (1 : ℝ)) =
        Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ) := by
      ext ⟨a, b⟩
      simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, Set.mem_Ioi, hsh, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨⟨hx1, hx2⟩, hy⟩, rfl, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩, hy⟩
      · rintro ⟨⟨ha1, ha2⟩, hb⟩
        exact ⟨(a - (k : ℝ), b), ⟨⟨by linarith, by linarith⟩, hb⟩, by ring, rfl⟩
    rw [← himg, ← hmp.setLIntegral_comp_emb sh.measurableEmbedding]
    refine lt_of_le_of_lt (le_of_eq ?_) hfin
    refine setLIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioi) fun p hp => ?_
    have hy : 0 < p.2 := lt_trans zero_lt_one hp.2
    rw [hsh p, ← hshift_mob p.1 p.2 hy]
  have hcov : Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioi (1 : ℝ) ⊆
      ⋃ k ∈ Finset.range (N + 1), Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ) := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hxN⟩, hy⟩
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_prod, Set.mem_Icc, Set.mem_Ioi]
    let k : ℕ := Nat.floor (x + 1 / 2)
    have hk_le : (k : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
    have hk_lt : x + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (x + 1 / 2)
    have hk_bound : k < N + 1 := by
      have h1 : (k : ℝ) < (N : ℝ) + 1 := by linarith
      exact_mod_cast h1
    exact ⟨k, hk_bound, ⟨by linarith, by linarith⟩, hy⟩
  have hbiUnion_le : ∀ (S : Finset ℕ),
      ∫⁻ p in ⋃ k ∈ S, Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ),
        ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2) ≤
      ∑ k ∈ S, ∫⁻ p in Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ),
        ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
      exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
  calc ∫⁻ p in (Set.Icc (0 : ℝ) (N : ℝ) ×ˢ Set.Ioi (1 : ℝ)),
          ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2)
      ≤ ∫⁻ p in ⋃ k ∈ Finset.range (N + 1),
          Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ),
          ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2) :=
        lintegral_mono_set hcov
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          ∫⁻ p in Set.Icc ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ×ˢ Set.Ioi (1 : ℝ),
            ENNReal.ofReal (‖f (mobiusC g ((p.1 : ℂ) + (p.2 : ℂ) * I))‖ ^ 2 / p.2 ^ 2) :=
        hbiUnion_le _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun k _ => hstrip_k k


theorem good_heights {N : ℕ} {F : ℝ → ℝ → ℂ}
    (hc : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) {p | 0 < p.2})
    (hint : ∫⁻ p : ℝ × ℝ in (Icc (0:ℝ) N ×ˢ Ioi (1:ℝ)),
      ENNReal.ofReal (‖F p.1 p.2‖^2/p.2^2) < ⊤) :
    ∃ᶠ y : ℝ in atTop, (∫ x in (0:ℝ)..N, ‖F x y‖^2) ≤ y^2 := by
  let G (p : ℝ × ℝ) := ENNReal.ofReal (‖F p.1 p.2‖^2/p.2^2)
  have hm : AEMeasurable G
      ((volume.restrict (Icc (0:ℝ) N)).prod (volume.restrict (Ioi (1:ℝ)))) := by
    rw [Measure.prod_restrict]
    have hG : ContinuousOn G (Icc (0:ℝ) N ×ˢ Ioi (1:ℝ)) := by
      have hf := hc.mono (show Icc (0:ℝ) N ×ˢ Ioi (1:ℝ) ⊆ {p : ℝ × ℝ | 0 < p.2} from
        fun p hp => (show 0 < p.2 from lt_trans zero_lt_one hp.2))
      exact ENNReal.continuous_ofReal.comp_continuousOn ((hf.norm.pow 2).div (continuous_snd.continuousOn.pow 2) (fun p hp =>
        pow_ne_zero _ (show 0 < p.2 from lt_trans zero_lt_one hp.2).ne'))
    exact hG.aemeasurable (measurableSet_Icc.prod measurableSet_Ioi)
  change ∫⁻ p, G p ∂((volume.prod volume).restrict (Icc (0:ℝ) N ×ˢ Ioi (1:ℝ))) < ⊤ at hint
  rw [← Measure.prod_restrict,lintegral_prod_symm G hm] at hint
  by_contra h
  rw [Filter.Frequently] at h
  obtain ⟨A,hA⟩ := eventually_atTop.1 (not_not.mp h)
  have he (y : ℝ) (hy : max 1 A < y) : 1 ≤ ∫⁻ x in Icc (0:ℝ) N, G (x,y) := by
    have hp := zero_lt_one.trans ((le_max_left _ _).trans_lt hy)
    have hx : Continuous fun x : ℝ => F x y :=
      hc.comp_continuous (f := fun x => (x,y)) (by fun_prop) (fun _ => hp)
    have hb : y^2 ≤ ∫ x in (0:ℝ)..N, ‖F x y‖^2 :=
      (not_le.mp (hA y ((le_max_right _ _).trans hy.le))).le
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg N),← integral_Icc_eq_integral_Ioc] at hb
    have hv : IntegrableOn (fun x : ℝ => ‖F x y‖^2/y^2) (Icc (0:ℝ) N) :=
      ((hx.norm.pow 2).div_const _).integrableOn_Icc
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal hv (Eventually.of_forall (fun _ => by positivity)),
      integral_div]
    simpa using ENNReal.ofReal_le_ofReal ((one_le_div (by positivity)).mpr hb)
  have htop : ⊤ ≤ ∫⁻ y in Ioi (1:ℝ), ∫⁻ x in Icc (0:ℝ) N, G (x,y) := by
    calc
      ⊤ = ∫⁻ _ : ℝ in Ioi (max 1 A), (1:ENNReal) := by simp [Real.volume_Ioi]
      _ ≤ ∫⁻ y in Ioi (max 1 A), ∫⁻ x in Icc (0:ℝ) N, G (x,y) :=
        setLIntegral_mono' measurableSet_Ioi he
      _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi (le_max_left _ _))
  exact (not_le.mpr hint) htop

end SparseCusps

open SparseCusps MeasureTheory Filter Complex Set in
theorem OMA.solution : OMA.R_wp_selberg_s_1_4_conjecture_R3_H2_R2.H2 := by
  intro N f hs hL g
  have hh := lintegral_period_strip_lt_top (N := N) hs hL g
  have good := good_heights (F := fun x y : ℝ => f (mobiusC g (x + y * I))) (N := N)
    ((contDiffOn_comp_mobiusC hs g).continuousOn.comp
      (show Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) by fun_prop).continuousOn
      (by intro p hp; simpa using hp)) hh
  refine (good.and_eventually (eventually_gt_atTop 0)).mono fun y hy => ?_
  refine le_of_eq_of_le (intervalIntegral.integral_congr fun x _ => ?_) hy.1
  rw [← mobiusC_eq_smul,UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hy.2)]
