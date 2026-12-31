import OMAReductions.R_mo_514660_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Descent: F(tau) = A(tau/2), built from CuspForm.translate by diag(1,2).

open UpperHalfPlane CongruenceSubgroup ModularForm
open scoped Manifold MatrixGroups

namespace OMA.P_mo_514660_R1_H4
open OMA.S_mo_514660



noncomputable def δQ : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 0, 2] (by norm_num [Matrix.det_fin_two])

noncomputable def δ : GL (Fin 2) ℝ := δQ.map (Rat.castHom ℝ)

noncomputable def U (m : ℤ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (m:ℝ)/2; 0, 1] (by norm_num [Matrix.det_fin_two])

lemma δ_coe : (δ : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [δ, δQ, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.GeneralLinearGroup.map_apply]

lemma U_coe (m : ℤ) : (U m : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (m:ℝ)/2; 0, 1] := by
  simp [U, Matrix.GeneralLinearGroup.mkOfDetNeZero]

lemma δ_det : (δ.det : ℝ) = 2 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, δ_coe]; norm_num [Matrix.det_fin_two]

lemma U_det (m : ℤ) : ((U m).det : ℝ) = 1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, U_coe]; norm_num [Matrix.det_fin_two]

lemma δ_smul (τ : ℍ) : ((δ • τ : ℍ) : ℂ) = (τ : ℂ) / 2 := by
  rw [coe_smul_of_det_pos (by rw [δ_det]; norm_num)]
  simp [num, denom, δ_coe]

lemma U_smul (m : ℤ) (τ : ℍ) : ((U m • τ : ℍ) : ℂ) = (τ : ℂ) + (m : ℂ) / 2 := by
  rw [coe_smul_of_det_pos (by rw [U_det]; norm_num)]
  simp [num, denom, U_coe]

lemma periodic {f : ℍ → ℂ} {b : ℕ → ℂ} (hA : IsFourierExpansion f b)
    (hodd : ∀ n : ℕ, b (2 * n + 1) = 0) (m : ℤ) (τ : ℍ) : f (U m • τ) = f τ := by
  have h1 := hA (U m • τ)
  rw [U_smul] at h1
  refine h1.unique ?_
  convert hA τ using 1
  funext n
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · congr 1
    have : 2 * ↑Real.pi * Complex.I * ((2 * t : ℕ) : ℂ) * ((τ : ℂ) + (m : ℂ) / 2) =
        2 * ↑Real.pi * Complex.I * ((2 * t : ℕ) : ℂ) * (τ : ℂ) + ((t * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · simp [hodd t]

lemma slash_U {f : ℍ → ℂ} {b : ℕ → ℂ} (hA : IsFourierExpansion f b)
    (hodd : ∀ n : ℕ, b (2 * n + 1) = 0) (w : ℤ) (m : ℤ) : f ∣[w] U m = f := by
  funext τ
  rw [slash_apply, periodic hA hodd]
  have hσ : σ (U m) = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold σ; rw [if_pos (by rw [U_det]; norm_num)]
  simp [hσ, U_det, denom, U_coe]

lemma parity (a b c d : ℤ) (h : a * d - b * c = 1) :
    ∃ i j e : ℤ, 2 * e = b + i * d + j * (a + i * c) := by
  have key : ∀ x y z u : ZMod 2, x * u - y * z = 1 → ∃ i j : ZMod 2, y + i * u + j * (x + i * z) = 0 := by
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
      intro x; fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    intro x y z u h
    rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl <;>
      rcases h01 z with rfl | rfl <;> rcases h01 u with rfl | rfl <;>
      first
        | exact absurd h (by decide)
        | exact ⟨0, 0, by decide⟩
        | exact ⟨1, 0, by decide⟩
        | exact ⟨0, 1, by decide⟩
        | exact ⟨1, 1, by decide⟩
  have h2 : (a : ZMod 2) * d - b * c = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 2) h
  obtain ⟨i, j, hij⟩ := key _ _ _ _ h2
  refine ⟨(i.val : ℤ), (j.val : ℤ), ?_⟩
  have : ((b + (i.val : ℤ) * d + (j.val : ℤ) * (a + (i.val : ℤ) * c) : ℤ) : ZMod 2) = 0 := by
    push_cast; simpa using hij
  obtain ⟨e, he⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
  exact ⟨e, by rw [he]; ring⟩

lemma mat_id (γ0 : SL(2, ℤ)) (i j e : ℤ) (he : 2 * e = γ0 0 1 + i * γ0 1 1 + j * (γ0 0 0 + i * γ0 1 0))
    (γ1 : SL(2, ℤ)) (h00 : γ1 0 0 = γ0 0 0 + i * γ0 1 0) (h01 : γ1 0 1 = e)
    (h10 : γ1 1 0 = 2 * γ0 1 0) (h11 : γ1 1 1 = γ0 1 0 * j + γ0 1 1) :
    δ * Matrix.SpecialLinearGroup.mapGL ℝ γ0 = U (-i) * Matrix.SpecialLinearGroup.mapGL ℝ γ1 * U (-j) * δ := by
  have he' : (2 * e : ℝ) = γ0 0 1 + i * γ0 1 1 + j * (γ0 0 0 + i * γ0 1 0) := by exact_mod_cast he
  apply Units.ext
  simp only [Units.val_mul, δ_coe, U_coe, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]
  rw [Matrix.eta_fin_two ((γ0 : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ)),
    Matrix.eta_fin_two ((γ1 : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ))]
  simp only [Matrix.mul_fin_two, Matrix.map_apply, h00, h01, h10, h11]
  ext p q
  fin_cases p <;> fin_cases q <;> simp <;> push_cast <;>
    first | linear_combination he' | linear_combination -he' | linear_combination (0:ℝ) * he'

theorem descent (M : ℕ) (hM : 0 < M) (w : ℤ) (A : CuspForm (Gamma0 (2 * M)) w) (b : ℕ → ℂ)
    (hA : IsFourierExpansion A b) (hodd : ∀ n : ℕ, b (2 * n + 1) = 0) :
    ∃ F : CuspForm (Gamma0 M) w, IsFourierExpansion F (fun n => b (2 * n)) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  haveI : NeZero (2 * M) := ⟨by omega⟩
  let G := (2 : ℂ) • CuspForm.translate A δ
  have hGfun : (⇑G : ℍ → ℂ) = (2 : ℂ) • (⇑A ∣[w] δ) := rfl
  have hG : ∀ τ : ℍ, G τ = A (δ • τ) := by
    intro τ
    rw [hGfun, Pi.smul_apply, slash_apply]
    have hσ : σ δ = ContinuousAlgEquiv.refl ℝ ℂ := by
      unfold σ; rw [if_pos (by rw [δ_det]; norm_num)]
    have hd : denom δ (τ : ℂ) = 2 := by simp [denom, δ_coe]
    rw [hσ, hd, δ_det]
    simp only [ContinuousAlgEquiv.refl_apply, smul_eq_mul]
    rw [abs_of_pos (by norm_num : (0:ℝ) < 2)]
    push_cast
    rw [zpow_sub₀ (by norm_num), zpow_neg, zpow_one]
    field_simp
  refine ⟨{ toFun := G, slash_action_eq' := ?_, holo' := G.holo', zero_at_cusps' := ?_ }, ?_⟩
  · intro γ hγ
    obtain ⟨γ0, hγ0, rfl⟩ := Subgroup.mem_map.mp hγ
    have hdet : γ0 0 0 * γ0 1 1 - γ0 0 1 * γ0 1 0 = 1 := by
      have := γ0.det_coe; rwa [Matrix.det_fin_two] at this
    obtain ⟨i, j, e, he⟩ := parity _ _ _ _ hdet
    let γ1 : SL(2, ℤ) := ⟨!![γ0 0 0 + i * γ0 1 0, e; 2 * γ0 1 0, γ0 1 0 * j + γ0 1 1], by
      rw [Matrix.det_fin_two_of]; linear_combination hdet - γ0 1 0 * he⟩
    have hγ1 : γ1 ∈ Gamma0 (2 * M) := by
      rw [Gamma0_mem] at hγ0 ⊢
      have h1 : (M : ℤ) ∣ γ0 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hγ0
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * M)).mpr
      simp only [γ1, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
        Matrix.head_cons]
      push_cast
      exact mul_dvd_mul_left 2 h1
    have hid := mat_id γ0 i j e he γ1 rfl rfl rfl rfl
    have hAγ1 : ⇑A ∣[w] Matrix.SpecialLinearGroup.mapGL ℝ γ1 = ⇑A :=
      SlashInvariantForm.slash_action_eqn A _ (Subgroup.mem_map.mpr ⟨γ1, hγ1, rfl⟩)
    have key : (⇑A ∣[w] δ) ∣[w] γ0 = ⇑A ∣[w] δ := by
      change (⇑A ∣[w] δ) ∣[w] (Matrix.SpecialLinearGroup.mapGL ℝ γ0) = _
      rw [← SlashAction.slash_mul, hid]
      simp only [SlashAction.slash_mul, slash_U hA hodd, hAγ1]
    change (⇑G) ∣[w] γ0 = ⇑G
    rw [hGfun, SL_smul_slash, key]
  · intro c hc
    apply G.zero_at_cusps'
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff] at hc
    obtain ⟨q, rfl⟩ := hc
    have h2 : IsCusp (δ • OnePoint.map (Rat.castHom ℝ) q) (Gamma0 (2 * M) : Subgroup (GL (Fin 2) ℝ)) := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff]
      exact ⟨δQ • q, by rw [← Rat.coe_castHom, OnePoint.map_smul]; rfl⟩
    have h3 := h2.smul δ⁻¹
    rwa [inv_smul_smul] at h3
  · intro τ
    change HasSum _ (G τ)
    rw [hG]
    have h := hA (δ • τ)
    rw [δ_smul] at h
    rw [← (mul_right_injective₀ (two_ne_zero : (2:ℕ) ≠ 0)).hasSum_iff] at h
    · convert h using 1
      funext n
      simp only [Function.comp_apply]
      push_cast
      ring_nf
    · intro x hx
      rcases Nat.even_or_odd' x with ⟨t, rfl | rfl⟩
      · exact absurd ⟨t, rfl⟩ hx
      · simp [hodd t]

end OMA.P_mo_514660_R1_H4

theorem OMA.solution : OMA.R_mo_514660_R1.H4 := by
  intro M hM w A b hA hodd
  exact OMA.P_mo_514660_R1_H4.descent M hM w A b hA hodd
