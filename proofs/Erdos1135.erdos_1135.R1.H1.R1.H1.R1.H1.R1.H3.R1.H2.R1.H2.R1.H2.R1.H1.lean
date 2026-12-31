import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Every permitted remainder exceeds the upper bound on the input. -/

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hhi _ hmem
  have lower {l : List ℕ} (hm : n % 262144 ∈ l)
      (hb : l.all (fun x => decide (148251 ≤ x)) = true) : 148251 ≤ n % 262144 :=
    of_decide_eq_true (List.all_eq_true.mp hb _ hm)
  exact (not_le_of_gt (show 1204 < 148251 by decide)
    ((lower hmem (by decide +kernel)).trans ((Nat.mod_le _ _).trans hhi))).elim
