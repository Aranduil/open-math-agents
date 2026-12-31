import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Every permitted remainder exceeds the upper bound on the input. -/

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n _ hhi _ hmem
  have lower {l : List ℕ} (hm : n % 262144 ∈ l)
      (hb : l.all (fun x => decide (122495 ≤ x)) = true) : 122495 ≤ n % 262144 :=
    of_decide_eq_true (List.all_eq_true.mp hb _ hm)
  exact (not_le_of_gt (show 1204 < 122495 by decide)
    ((lower hmem (by decide +kernel)).trans ((Nat.mod_le _ _).trans hhi))).elim
