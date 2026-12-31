import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- The two residue conditions leave only 223 in the interval through 301. -/

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n _ _ hhi h27 hmem
  rw [Nat.mod_eq_of_lt (show n < 262144 by omega)] at hmem
  have isolate {l : List ℕ} (hm : n ∈ l)
      (ok : l.all (fun x => decide (x ≤ 301 →
        x % 27 ∈ ([1, 4, 7, 10, 16, 19, 25] : List ℕ) → x = 223)) = true) :
      n = 223 :=
    of_decide_eq_true (List.all_eq_true.mp ok n hm) hhi h27
  have hn := isolate hmem (by decide +kernel)
  subst n
  refine ⟨50, ?_⟩
  decide +kernel
