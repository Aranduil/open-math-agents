import OMAStatements.S_mo_389412

namespace ProofMo389412

open OMA.S_mo_389412

private def M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; -1, 0, 0]

private lemma M_mem_orth : M ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, Matrix.mul_apply, Fin.sum_univ_three]

private def U : Matrix.orthogonalGroup (Fin 3) ℝ := ⟨M, M_mem_orth⟩

private lemma M_pow_six : (M ^ 6 : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
  have h3 : M ^ 3 = -1 := by
    rw [pow_succ, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_three]
  calc M ^ 6 = (M ^ 3) ^ 2 := by rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul]
    _ = (-1) ^ 2 := by rw [h3]
    _ = 1 := by simp

private lemma U_pow_coe (k : ℕ) :
    ((U ^ k : Matrix.orthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = M ^ k := by
  rfl

private lemma U_pow_six : U ^ 6 = 1 := by
  ext i j
  rw [U_pow_coe 6, M_pow_six]
  rfl

private def G : Subgroup (Matrix.orthogonalGroup (Fin 3) ℝ) := Subgroup.zpowers U

private lemma fin : IsOfFinOrder U :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by decide, U_pow_six⟩

private lemma G_finite : Finite G := (finite_zpowers.mpr fin).to_subtype

private def x0 : Fin 3 → ℝ := ![1, 2, 3]
private def u1 : Fin 3 → ℝ := ![2, 3, -1]
private def w0 : Fin 3 → ℝ := ![3, -1, -2]
private def c0 : Fin 3 → ℝ := ![5, 0, 2]

private lemma cycle3 : M.mulVec x0 = u1 ∧ M.mulVec u1 = w0 ∧ M.mulVec w0 = -x0 := by
  refine ⟨?_,?_,?_⟩ <;> ext i <;> fin_cases i <;>
    simp [M, x0, u1, w0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma u1_mem_orb : u1 ∈ orb 3 G x0 := ⟨U, Subgroup.mem_zpowers U, cycle3.1⟩

private lemma x0_mem_orb : x0 ∈ orb 3 G x0 := by
  refine ⟨1, G.one_mem, ?_⟩
  simp

private lemma w0_mem_orb : w0 ∈ orb 3 G x0 := by
  refine ⟨U ^ 2, Subgroup.pow_mem _ (Subgroup.mem_zpowers U) 2, ?_⟩
  rw [U_pow_coe, pow_two, ← Matrix.mulVec_mulVec, cycle3.1, cycle3.2.1]

private lemma orb_cases {y : Fin 3 → ℝ} (hy : y ∈ orb 3 G x0) :
    y = x0 ∨ y = u1 ∨ y = w0 ∨ y = -x0 ∨ y = -u1 ∨ y = -w0 := by
  obtain ⟨T, hTG, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := fin.mem_powers_iff_mem_zpowers.mpr hTG
  clear hTG
  rw [U_pow_coe]
  obtain ⟨h₁,h₂,h₃⟩ := cycle3
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rcases ih with a|a|a|a|a|a <;> rw [a] <;> simp [Matrix.mulVec_neg,h₁,h₂,h₃]

private def lFun : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  { toFun := fun y => c0 ⬝ᵥ y
    map_add' := fun a b => dotProduct_add c0 a b
    map_smul' := fun r a => by simp [dotProduct_smul]
    cont := by
      simp only [dotProduct]
      fun_prop }

private lemma lFun_x0 : lFun x0 = 11 := by
  simp [lFun, c0, x0, dotProduct, Fin.sum_univ_three]; norm_num

private lemma lFun_w0 : lFun w0 = 11 := by
  simp [lFun, c0, w0, dotProduct, Fin.sum_univ_three]; norm_num

private lemma lFun_u1 : lFun u1 = 8 := by
  simp [lFun, c0, u1, dotProduct, Fin.sum_univ_three]; norm_num

end ProofMo389412

open ProofMo389412 OMA.S_mo_389412 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389412.main) := by
  intro hmain
  have hiff := hmain 3 G G_finite
    x0 x0 w0
    x0_mem_orb w0_mem_orb (by
      intro heq
      have h0 := congrArg (fun f => f 0) heq
      norm_num [x0, w0] at h0)
  have hexp : IsExposed ℝ (convexHull ℝ (orb 3 G x0))
      (segment ℝ x0 w0) := by
    intro _
    refine ⟨lFun, ?_⟩
    let S₁ : Set (Fin 3 → ℝ) :=
      {z | lFun z ≤ 11 ∧
        (lFun z = 11 → z ∈ segment ℝ x0 w0)}
    have hS₁_conv : Convex ℝ S₁ := by
      intro a ha b hb s t hs ht hst
      refine ⟨?_, ?_⟩
      · simp only [map_add, map_smul, smul_eq_mul]
        nlinarith [ha.1, hb.1]
      · intro heq
        simp only [map_add, map_smul, smul_eq_mul] at heq
        by_cases hs0 : s = 0
        · subst hs0
          have ht1 : t = 1 := by linarith
          subst ht1
          simp only [zero_smul, one_smul, zero_add, zero_mul, one_mul] at heq ⊢
          exact hb.2 heq
        · by_cases ht0 : t = 0
          · subst ht0
            have hs1 : s = 1 := by linarith
            subst hs1
            simp only [zero_smul, one_smul, add_zero, zero_mul, one_mul] at heq ⊢
            exact ha.2 heq
          · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
            have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
            have h1 : lFun a = 11 := by nlinarith [ha.1, hb.1]
            have h2 : lFun b = 11 := by nlinarith [ha.1, hb.1]
            exact (convex_segment x0 w0) (ha.2 h1) (hb.2 h2) hs ht hst
    have horb_sub : orb 3 G x0 ⊆ S₁ := by
      intro y hy
      rcases orb_cases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by linarith [lFun_x0], fun _ => left_mem_segment ℝ _ _⟩
      · exact ⟨by linarith [lFun_u1], fun h => by linarith [lFun_u1]⟩
      · exact ⟨by linarith [lFun_w0], fun _ => right_mem_segment ℝ _ _⟩
      all_goals norm_num [S₁, lFun_x0, lFun_u1, lFun_w0]
    have hconv_sub : convexHull ℝ (orb 3 G x0) ⊆ S₁ :=
      convexHull_min horb_sub hS₁_conv
    ext z
    constructor
    · intro hz
      have hseg_sub : segment ℝ x0 w0 ⊆
          convexHull ℝ (orb 3 G x0) :=
        (convex_convexHull ℝ _).segment_subset
          (subset_convexHull ℝ _ x0_mem_orb)
          (subset_convexHull ℝ _ w0_mem_orb)
      refine ⟨hseg_sub hz, ?_⟩
      obtain ⟨t, ht, rfl⟩ := (segment_eq_image ℝ x0 w0 ▸ hz)
      have hz_val : lFun ((1 - t) • x0 + t • w0) = 11 := by
        simp [lFun_x0, lFun_w0]; ring
      intro y hy
      calc lFun y ≤ 11 := (hconv_sub hy).1
        _ = lFun ((1 - t) • x0 + t • w0) := hz_val.symm
    · rintro ⟨hz, hmax⟩
      have hx0_hull : x0 ∈
          convexHull ℝ (orb 3 G x0) :=
        subset_convexHull ℝ _ x0_mem_orb
      have hle : lFun z ≤ 11 := (hconv_sub hz).1
      have hge : 11 ≤ lFun z := by
        simpa [lFun_x0] using hmax x0 hx0_hull
      exact (hconv_sub hz).2 (le_antisymm hle hge)
  have hset := hiff.mp hexp
  have hx : x0 ∈ ({x0,w0} : Set (Fin 3 → ℝ)) := Set.mem_insert _ _
  rw [← hset] at hx
  have hle := hx.2 u1 u1_mem_orb
  simp [x0,w0,u1,dotProduct,Fin.sum_univ_three] at hle
  norm_num at hle
