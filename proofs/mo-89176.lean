import OMAStatements.S_mo_89176

open OMA.S_mo_89176

private lemma abs_sum_le_two_norm (u : Fin 3 → ℝ) (hu : u 0 + u 1 + u 2 = 0) :
    |u 0| + |u 1| + |u 2| ≤ 2 * ‖u‖ := by
  have h0 : |u 0| ≤ ‖u‖ := norm_le_pi_norm u 0
  have h1 : |u 1| ≤ ‖u‖ := norm_le_pi_norm u 1
  have h2 : |u 2| ≤ ‖u‖ := norm_le_pi_norm u 2
  simp only [abs_le] at h0 h1 h2
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

set_option maxHeartbeats 1400000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_89176.main) := by
  intro hmain
  let U : Submodule ℝ (Fin 3 → ℝ) :=
    { carrier := {x | x 0 + x 1 + x 2 = 0}
      zero_mem' := by simp
      add_mem' := fun hx hy => by simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; linarith
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at *
        linear_combination c * hx
    }
  let S : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun x y => ‖x‖ * ‖y‖
  have hS : IsSymmetricBisublinear S :=
    { symm := fun x y => mul_comm ‖x‖ ‖y‖
      nonneg := fun x y => mul_nonneg (norm_nonneg x) (norm_nonneg y)
      even_left := fun x y => by simp [S]
      pos_hom_left := fun c hc x y => by simp [S, norm_smul, Real.norm_of_nonneg hc, mul_assoc]
      subadd_left := fun x y z => by
        simp only [S, ← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _) }
  let T : U →ₗ[ℝ] U →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun u v : U => (1 / 2 : ℝ) * (u.1 0 * v.1 0 + u.1 1 * v.1 1 + u.1 2 * v.1 2))
      (by intros; simp; ring) (by intros; simp; ring)
      (by intros; simp; ring) (by intros; simp; ring)
  obtain ⟨B, ext, dom⟩ := hmain (Fin 3 → ℝ) U S hS (by dsimp [S]; fun_prop) T
    (by intro u v; simp only [T, LinearMap.mk₂_apply]; ring)
    (by
      have hc (i : Fin 3) : Continuous (fun x : U => x.1 i) :=
        (continuous_apply i).comp continuous_subtype_val
      have hm (i : Fin 3) := ((hc i).comp (continuous_fst (Y := U))).mul ((hc i).comp continuous_snd)
      exact continuous_const.mul (((hm 0).add (hm 1)).add (hm 2))) (by
      intro u v
      have h (i : Fin 3) : u.1 i * v.1 i ≤ |u.1 i| * ‖v.1‖ :=
        (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact norm_le_pi_norm v.1 i)
      simp only [T, LinearMap.mk₂_apply, S]
      linarith only [h 0,h 1,h 2,mul_le_mul_of_nonneg_right (abs_sum_le_two_norm u.1 u.2) (norm_nonneg v.1)])
  let a : Fin 3 → ℝ := ![1, 1, -1]
  let b : Fin 3 → ℝ := ![1, -1, 1]
  let c : Fin 3 → ℝ := ![-1, 1, 1]
  have upper (x : Fin 3 → ℝ) (h : ‖x‖ ≤ 1) : B x x ≤ 1 :=
    (dom x x).trans (by dsimp [S]; exact mul_le_one₀ h (norm_nonneg _) h)
  have bounds : B a a ≤ 1 ∧ B b b ≤ 1 ∧ B c c ≤ 1 ∧ -1 ≤ B (a+b+c) (a+b+c) := by
    refine ⟨upper a ?_, upper b ?_, upper c ?_, ?_⟩
    case refine_4 =>
      have h : ‖a+b+c‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; fin_cases i <;> norm_num [a,b,c]
      have he := dom (-(a+b+c)) (a+b+c)
      simp only [map_neg, LinearMap.neg_apply, S, norm_neg] at he
      linarith only [he,mul_le_one₀ h (norm_nonneg _) h]
    all_goals rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> norm_num [a,b,c]
  have hv2 (x y z : ℝ) : (![x,y,z] : Fin 3 → ℝ) 2 = z := rfl
  have vals : B (a-b) (a-b) = 4 ∧ B (a-c) (a-c) = 4 ∧ B (b-c) (b-c) = 4 := by
    have step (x : Fin 3 → ℝ) (hx : x 0+x 1+x 2=0) (hy : x 0*x 0+x 1*x 1+x 2*x 2=8) : B x x = 4 := by
      rw [show B x x = T ⟨x,hx⟩ ⟨x,hx⟩ from ext ⟨x,hx⟩ ⟨x,hx⟩]
      simp only [T,LinearMap.mk₂_apply,hy]
      norm_num
    refine ⟨step _ ?_ ?_,step _ ?_ ?_,step _ ?_ ?_⟩ <;> norm_num [a,b,c,hv2]
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply] at bounds vals
  linarith
