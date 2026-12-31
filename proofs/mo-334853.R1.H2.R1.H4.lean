import OMAReductions.R_mo_334853_R1_H2_R1
import Mathlib

/-!
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

Use the actual trace to split the vector space, then transport a finite
basis. No finiteness hypothesis on the larger space is required.
-/

theorem OMA.solution : OMA.R_mo_334853_R1_H2_R1.H4 := by
  intro V W _ _ _ _ I T w left tw hw ker n b
  classical
  let f : V × ℚ →ₗ[ℚ] W := {
    toFun x := I x.1 + x.2 • w
    map_add' x y := by
      simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
      abel
    map_smul' r x := by simp [smul_add,smul_smul] }
  have inj : Function.Injective f := by
    intro x y eq
    change I x.1 + x.2 • w = I y.1 + y.2 • w at eq
    have h := congrArg T eq
    simp only [map_add, left, map_smul, tw, smul_zero, add_zero] at h
    have one : x.1 = y.1 := smul_right_injective V (by norm_num : (2:ℚ) ≠ 0) h
    rw [one] at eq
    exact Prod.ext one (smul_left_injective ℚ hw (add_left_cancel eq))
  have surj : Function.Surjective f := by
    intro y
    let x := (1/2:ℚ) • T y
    have he : T (y-I x) = 0 := by
      rw [map_sub,left]
      simp [x,smul_smul]
    obtain ⟨a,ha⟩ := ker _ he
    exact ⟨(x,a), (eq_add_of_sub_eq' ha).symm⟩
  let e := LinearEquiv.ofBijective f ⟨inj,surj⟩
  obtain ⟨b⟩ := b
  let _ : Module.Finite ℚ V := Module.Finite.of_basis b
  let _ : Module.Finite ℚ W := Module.Finite.equiv e
  have dim : Module.finrank ℚ W = n+1 := by
    rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self,
        Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact ⟨Module.finBasisOfFinrankEq ℚ W dim⟩
