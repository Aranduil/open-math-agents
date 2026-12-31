import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/- All 22 allowed residues are odd. Reduction modulo 8192 preserves parity. -/

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro n k b o e c heven _ hmem
  have oddResidue {l : List ℕ} (hm : n % 8192 ∈ l)
      (h : l.all (fun x => decide (x % 2 = 1)) = true) : n % 8192 % 2 = 1 :=
    of_decide_eq_true (List.all_eq_true.mp h _ hm)
  have ho := oddResidue hmem (by decide)
  rw [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8192)] at ho
  exact (Nat.zero_ne_one (heven.symm.trans ho)).elim
