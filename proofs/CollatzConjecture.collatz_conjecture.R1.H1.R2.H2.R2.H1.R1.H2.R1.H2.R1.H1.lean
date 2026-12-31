import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The two admissible starts both reach smaller numbers coprime to three. -/

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hm h9 _ _
  rw [Nat.mod_eq_of_lt (show n < 4608 by omega)] at hm
  have isolate {l : List ℕ} (mem : n ∈ l)
      (ok : l.all (fun x => decide (300 < x → x ≤ 600 → x % 9 ≠ 1 →
        x = 511 ∨ x = 583)) = true) : n = 511 ∨ n = 583 :=
    of_decide_eq_true (List.all_eq_true.mp ok n mem) hlo hhi h9
  right
  rcases isolate hm (by decide +kernel) with rfl | rfl
  · exact ⟨346, 29, 0, by decide +kernel⟩
  · exact ⟨416, 16, 0, by decide +kernel⟩
