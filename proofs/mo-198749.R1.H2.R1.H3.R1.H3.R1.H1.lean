import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @TurtlesMaster1

-- Credit: @bigdegenenergy

namespace OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1

private lemma perm_pow_apply {α : Type*} (g : Equiv.Perm α) (k : ℕ) (x : α) :
    (g ^ k) x = g^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]

private lemma iterate_congr {α : Type*} {f g : α → α} (h : ∀ x, f x = g x) (k : ℕ) :
    ∀ x, f^[k] x = g^[k] x := by
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x, h]

end OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro n fa fb hfa2 hfb3 hfab7 hcomm10
  let a : Equiv.Perm (Fin n) :=
    { toFun := fa
      invFun := fa
      left_inv := hfa2
      right_inv := hfa2 }
  let b : Equiv.Perm (Fin n) :=
    { toFun := fb
      invFun := fun y => fb (fb y)
      left_inv := hfb3
      right_inv := hfb3 }
  refine ⟨a, b, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · exact Equiv.ext fun i => by
      rw [OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1.perm_pow_apply]
      exact hfa2 i
  · exact Equiv.ext fun i => by
      rw [OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1.perm_pow_apply]
      exact hfb3 i
  · exact Equiv.ext fun i => by
      rw [OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1.perm_pow_apply]
      have hstep : ∀ y : Fin n, (a * b) y = fa (fb y) := fun _ => rfl
      rw [OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1.iterate_congr hstep 7 i]
      exact hfab7 i
  · exact Equiv.ext fun i => by
      rw [OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1.perm_pow_apply]
      have hstep : ∀ y : Fin n, (a * b⁻¹ * a * b) y = fa (fb (fb (fa (fb y)))) := by
        intro y
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        rfl
      rw [OMA.P_mo_198749_R1_H2_R1_H3_R1_H3_R1_H1.iterate_congr hstep 10 i]
      exact hcomm10 i
