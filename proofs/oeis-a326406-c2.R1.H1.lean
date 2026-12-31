import OMAReductions.R_oeis_a326406_c2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Each cell lies strictly after the triangular number for its
antidiagonal and no later than the next triangular number. -/

open OMA.S_oeis_a326406_c2

theorem OMA.solution : OMA.R_oeis_a326406_c2_R1.H1 := by
  intro r c
  have hd : diag (val r c) = r + c := by
    let d := r + c
    have hv : val r c = d * (d + 1) / 2 + (if d % 2 = 1 then r else c) + 1 := rfl
    have hk : (if d % 2 = 1 then r else c) ≤ d := by
      unfold d
      split <;> omega
    have hbase : 2 * d ≤ d * (d + 1) := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) d]
    change diag (val r c) = d
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨by omega, fun _ => ?_, ?_⟩
    · omega
    · intro j hj _ hlt
      have hstep : d * (d + 1) + 2 * (d + 1) ≤ j * (j + 1) := by
        calc
          _ = (d + 1) * (d + 1 + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul hj (Nat.succ_le_succ hj)
      omega
  unfold col row pos
  rw [hd]
  unfold val
  split <;> constructor <;> omega
