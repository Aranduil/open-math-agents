import OMAStatements.S_mo_250944
import Mathlib

namespace OMA.Aux250944

lemma part3 : ¬ ∃ x : Fin 3 → ℝ, x ≠ 0 ∧
      ∀ y : Fin 3 → ℝ, (∑ i, y i) = 0 → ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖ := by
  rintro ⟨x, hx, h⟩
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
    by_contra hh; push Not at hh; exact hx (funext hh)
  set y : Fin 3 → ℝ := fun i => if i = k then -2 else 1 with hy
  have hsum : ∑ i, y i = 0 := by
    fin_cases k <;> simp [hy, Fin.sum_univ_three] <;> norm_num
  have hB : 0 < 1 + ∑ i, (x i)^2 := by positivity
  set B := 1 + ∑ i, (x i)^2 with hBdef
  have hxi : ∀ i, (x i)^2 ≤ B - 1 := by
    intro i
    have := Finset.single_le_sum (f := fun i => (x i)^2) (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i)
    linarith
  set δ : ℝ := 1 / (2 * B) with hδ
  have hδ0 : 0 < δ := by positivity
  have hy2 : (2:ℝ) ≤ ‖y‖ := by
    have := norm_le_pi_norm y k
    simpa [hy] using this
  have hlt : ‖y + (δ * x k) • x‖ < 2 := by
    rw [pi_norm_lt_iff (by norm_num)]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, hy]
    have hxk2 : 0 < (x k)^2 := by positivity
    have hd : δ * B = 1 / 2 := by rw [hδ]; field_simp
    by_cases hik : i = k
    · subst hik
      simp only [if_true]
      rw [abs_lt]
      have : δ * (x i)^2 ≤ δ * (B - 1) := mul_le_mul_of_nonneg_left (hxi i) hδ0.le
      constructor <;> nlinarith [mul_pos hδ0 hxk2]
    · simp only [hik, if_false]
      rw [abs_lt]
      have h1 : δ * (x k)^2 ≤ δ * (B-1) := mul_le_mul_of_nonneg_left (hxi k) hδ0.le
      have h2 : δ * (x i)^2 ≤ δ * (B-1) := mul_le_mul_of_nonneg_left (hxi i) hδ0.le
      constructor <;> nlinarith [sq_nonneg (x i - x k), sq_nonneg (x i + x k)]
  have := h y hsum (δ * x k)
  linarith

lemma part2 (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      (E : Submodule ℝ X) [FiniteDimensional ℝ E] (hE : E ≠ ⊤) :
      ∃ x : X, x ∉ E ∧ ∀ y ∈ E, ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖ := by
  have : Eᗮ ≠ ⊥ := by
    intro h
    exact hE (Submodule.orthogonal_eq_bot_iff.1 h)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  refine ⟨x, ?_, ?_⟩
  · intro hxE
    have := (Submodule.mem_orthogonal' E x).1 hx x hxE
    exact hx0 (inner_self_eq_zero.1 this)
  · intro y hy a
    have hperp : inner ℝ y (a • x) = 0 := by
      rw [inner_smul_right, real_inner_comm, (Submodule.mem_orthogonal' E x).1 hx y hy]; simp
    have := norm_add_sq_real y (a • x)
    have h2 : ‖y‖ ^ 2 ≤ ‖y + a • x‖ ^ 2 := by
      rw [this, hperp]; nlinarith [sq_nonneg ‖a • x‖]
    exact le_of_sq_le_sq h2 (norm_nonneg _)


lemma part1 (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (E : Submodule ℝ X) :
    (∃ x : X, x ∉ E ∧ ∀ y ∈ E, ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖) ↔
        ∃ (F : Submodule ℝ X) (hEF : E ≤ F), F ≠ E ∧
          ∃ P : F →ₗ[ℝ] E, (∀ y : E, P (Submodule.inclusion hEF y) = y) ∧
            ∀ z : F, ‖P z‖ ≤ ‖z‖ := by
  constructor
  · rintro ⟨x, hxE, hx⟩
    let ℓ : (E × ℝ) →ₗ[ℝ] X := LinearMap.coprod E.subtype (LinearMap.toSpanSingleton ℝ X x)
    have hℓ : ∀ p : E × ℝ, ℓ p = (p.1 : X) + p.2 • x := fun p => rfl
    have hinj : Function.Injective ℓ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨e, a⟩ h
      rw [hℓ] at h
      simp only at h
      by_cases ha : a = 0
      · subst ha; simp at h; simp [h]
      · exfalso
        apply hxE
        have : x = (-(a⁻¹)) • (e : X) := by
          have h' : a • x = -(e : X) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
          calc x = a⁻¹ • (a • x) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
            _ = _ := by rw [h', smul_neg, neg_smul]
        rw [this]; exact E.smul_mem _ e.2
    let e := LinearEquiv.ofInjective ℓ hinj
    have hEF : E ≤ LinearMap.range ℓ := fun y hy => ⟨(⟨y, hy⟩, 0), by simp [hℓ]⟩
    refine ⟨LinearMap.range ℓ, hEF, ?_, LinearMap.fst ℝ E ℝ ∘ₗ e.symm.toLinearMap, ?_, ?_⟩
    · intro h
      have : x ∈ LinearMap.range ℓ := ⟨(0, 1), by simp [hℓ]⟩
      rw [h] at this; exact hxE this
    · intro y
      have : Submodule.inclusion hEF y = e (y, 0) := by
        apply Subtype.ext; simp [e, hℓ]
      rw [this]; simp
    · intro z
      obtain ⟨p, hp⟩ : ∃ p, e p = z := ⟨e.symm z, by simp⟩
      subst hp
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        LinearMap.fst_apply]
      have := hx p.1 p.1.2 p.2
      simpa [e, hℓ] using this
  · rintro ⟨F, hEF, hne, P, hP, hn⟩
    obtain ⟨z, hzF, hzE⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hEF hne.symm)
    set z' : F := ⟨z, hzF⟩
    refine ⟨z - (P z' : X), ?_, ?_⟩
    · intro h
      apply hzE
      have := E.add_mem h (P z').2
      simpa using this
    · intro y hy a
      have hxF : z - (P z' : X) ∈ F := F.sub_mem hzF (hEF (P z').2)
      have hw : (⟨y + a • (z - (P z' : X)), F.add_mem (hEF hy) (F.smul_mem _ hxF)⟩ : F) =
          Submodule.inclusion hEF ⟨y, hy⟩ + a • (z' - Submodule.inclusion hEF (P z')) := by
        apply Subtype.ext; simp [z', Submodule.inclusion]
      have := hn ⟨y + a • (z - (P z' : X)), F.add_mem (hEF hy) (F.smul_mem _ hxF)⟩
      rw [hw, map_add, map_smul, map_sub, hP, hP] at this
      simpa [← hw] using this


theorem mainaux :
    (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (E : Submodule ℝ X),
      (∃ x : X, x ∉ E ∧ ∀ y ∈ E, ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖) ↔
        ∃ (F : Submodule ℝ X) (hEF : E ≤ F), F ≠ E ∧
          ∃ P : F →ₗ[ℝ] E, (∀ y : E, P (Submodule.inclusion hEF y) = y) ∧
            ∀ z : F, ‖P z‖ ≤ ‖z‖) ∧
    (∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
      (E : Submodule ℝ X) [FiniteDimensional ℝ E], E ≠ ⊤ →
      ∃ x : X, x ∉ E ∧ ∀ y ∈ E, ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖) ∧
    ¬ ∃ x : Fin 3 → ℝ, x ≠ 0 ∧
      ∀ y : Fin 3 → ℝ, (∑ i, y i) = 0 → ∀ a : ℝ, ‖y‖ ≤ ‖y + a • x‖ :=
  ⟨fun X _ _ E => part1 X E, fun X _ _ E _ h => part2 X E h, part3⟩

end OMA.Aux250944

theorem OMA.solution : type_of% @OMA.S_mo_250944.main := OMA.Aux250944.mainaux
