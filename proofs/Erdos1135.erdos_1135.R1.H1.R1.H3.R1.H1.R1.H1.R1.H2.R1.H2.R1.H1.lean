import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The modulus exceeds the interval. Check the intersection with
   the given list, then give an explicit descent time for each input. -/

set_option maxRecDepth 6000 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ hm
  rw [Nat.mod_eq_of_lt (show n < 262144 by omega)] at hm
  have narrow {l : List ℕ} (h : n ∈ l)
      (ok : l.all (fun x => decide (602 < x → x ≤ 1204 → x ∈ ([667, 671, 703, 927, 959] : List ℕ))) = true) :
      n ∈ ([667, 671, 703, 927, 959] : List ℕ) :=
    of_decide_eq_true (List.all_eq_true.mp ok _ h) hlo hhi
  have hn := narrow hm (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact ⟨39, by decide +kernel⟩ -- 667 reaches 572
  · exact ⟨63, by decide +kernel⟩ -- 671 reaches 346
  · exact ⟨132, by decide +kernel⟩ -- 703 reaches 628
  · exact ⟨60, by decide +kernel⟩ -- 927 reaches 637
  · exact ⟨34, by decide +kernel⟩ -- 959 reaches 730
