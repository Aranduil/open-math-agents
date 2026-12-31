import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The permitted residues meet the small interval only at 359. -/

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi _ hmem _
  rw [Nat.mod_eq_of_lt (show n < 16384 by omega)] at hmem
  have isolate {l : List ℕ} (hm : n ∈ l)
      (ok : l.all (fun x => decide (301 < x → x ≤ 602 → x = 359)) = true) :
      n = 359 :=
    of_decide_eq_true (List.all_eq_true.mp ok n hm) hlo hhi
  have hn := isolate hmem (by decide +kernel)
  subst n
  refine ⟨26, ?_⟩
  decide +kernel
