import OMAReductions.R_mo_334853_R1_H2_R1
import Mathlib

/-!
Credit: @mjkang-estrella (Codex, gpt-6.3-astra).

A rational vector in the kernel need not initially be represented by a
point of integral trace zero. Clear its denominator, then kill its torsion
trace before applying the hypothesis on the integral kernel.
-/

open scoped TensorProduct nonZeroDivisors

theorem OMA.solution : OMA.R_mo_334853_R1_H2_R1.H3 := by
  intro M N _ _ i t P left tp inf ker
  let I := i.toIntLinearMap.baseChange ℚ
  let T := t.toIntLinearMap.baseChange ℚ
  let j := TensorProduct.mk ℤ ℚ N 1
  let f := TensorProduct.mk ℤ ℚ M 1
  change (∀ x, T (I x) = (2:ℚ) • x) ∧ T (j P) = 0 ∧ j P ≠ 0 ∧
    ∀ y, T y = 0 → ∃ a : ℚ, y = a • j P
  have tmap (Q : N) : T (j Q) = f (t Q) := by
    simp [T,j,f,LinearMap.baseChange_tmul]
  refine ⟨?_,by rw [tmap,tp,map_zero],?_,?_⟩
  · intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]
    | tmul q x =>
      simp [T,I,LinearMap.baseChange_tmul,left,two_smul,TensorProduct.tmul_add]
  · intro hp
    obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff ℤ⁰ j).mp hp
    exact inf s.val (nonZeroDivisors.coe_ne_zero s) hs
  · intro y hy
    obtain ⟨⟨Q,s⟩,hs⟩ := IsLocalizedModule.surj ℤ⁰ j y
    have rep : (s.val : ℚ) • y = j Q := by
      rw [Int.cast_smul_eq_zsmul]
      exact hs
    have ht : f (t Q) = 0 := by rw [← tmap,← rep,map_smul,hy,smul_zero]
    obtain ⟨d,hd⟩ := (IsLocalizedModule.eq_zero_iff ℤ⁰ f).mp ht
    have hz : t (d.val • Q) = 0 := by
      rw [map_zsmul]
      exact hd
    obtain ⟨a,b,ha,he⟩ := ker _ hz
    let c := (a:ℚ) * d.val * s.val
    have hc : c ≠ 0 := by
      have h₁ := nonZeroDivisors.coe_ne_zero d
      have h₂ := nonZeroDivisors.coe_ne_zero s
      unfold c
      exact mul_ne_zero (mul_ne_zero (by exact_mod_cast ha) (by exact_mod_cast h₁))
        (by exact_mod_cast h₂)
    have eq : c • y = (b:ℚ) • j P := by
      rw [show c = (a:ℚ) * d.val * s.val from rfl, mul_smul, rep,
        mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
        Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_zsmul, he, map_zsmul]
    refine ⟨c⁻¹ * b, ?_⟩
    rw [mul_smul,← eq,inv_smul_smul₀ hc]
