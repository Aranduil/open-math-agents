import OMAStatements.S_mo_262348
import Mathlib

namespace OMA.P262348

theorem key (g : Matrix (Fin 2) (Fin 2) ℂ) (hdet : g.det = 1) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hfix : g.mulVec v = v) (n : ℕ) (hn : 1 ≤ n) (hpow : g ^ n = 1) : g = 1 := by
  set N := g - 1 with hN
  have h0 : N.mulVec v = 0 := by
    rw [hN, Matrix.sub_mulVec, hfix, Matrix.one_mulVec, sub_self]
  have hd : N.det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, h0⟩
  rw [Matrix.det_fin_two] at hdet hd
  have htr : g 0 0 + g 1 1 = 2 := by
    simp only [hN, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), sub_zero] at hd
    linear_combination hdet - hd
  have hN2 : N * N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hN, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      first
      | linear_combination (g 0 1) * htr
      | linear_combination (g 1 0) * htr
      | linear_combination -hdet + (g 0 0 - 1) * htr
      | linear_combination -hdet + (g 1 1 - 1) * htr
      | linear_combination (g 0 0) * htr - hdet
      | linear_combination (g 1 1) * htr - hdet
      | skip
  have hg : g = 1 + N := by rw [hN]; abel
  have hpowN : ∀ k : ℕ, g ^ k = 1 + (k : ℂ) • N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, hg]
      rw [add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hN2, smul_zero, add_zero]
      push_cast
      rw [add_smul, one_smul]
      abel
  rw [hpowN n] at hpow
  have : (n : ℂ) • N = 0 := by
    have := congrArg (fun M => M - 1) hpow
    simpa using this
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hN0 : N = 0 := (smul_eq_zero.1 this).resolve_left hn0
  rw [hg, hN0, add_zero]

end OMA.P262348

open OMA.S_mo_262348 in
theorem OMA.solution : type_of% @OMA.S_mo_262348.main := by
  intro G hG hne ⟨S, hS, hcl⟩
  apply hne
  have hSe : S ⊆ ((⊥ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ)) : Set _) := by
    intro s hs
    exfalso
    obtain ⟨hs1, v, hv, hfix⟩ := hS s hs
    have hsG : s ∈ G := hcl ▸ Subgroup.subset_closure hs
    set t : G := ⟨s, hsG⟩
    have hfin : IsOfFinOrder t := isOfFinOrder_of_finite t
    have hpos := hfin.orderOf_pos
    have hp : t ^ orderOf t = 1 := pow_orderOf_eq_one t
    have hp' : s ^ orderOf t = 1 := by
      have := congrArg Subtype.val hp
      simpa [t] using this
    have hm : (s : Matrix (Fin 2) (Fin 2) ℂ) ^ orderOf t = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_pow, hp']; rfl
    apply hs1
    apply Subtype.ext
    exact OMA.P262348.key _ s.2 v hv hfix _ hpos hm
  rw [← hcl]
  exact (Subgroup.closure_le _).2 hSe |> le_bot_iff.1
