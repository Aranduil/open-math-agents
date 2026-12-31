import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The modulus exceeds the interval. Check the intersection with
   the given list, then give an explicit descent time for each input. -/

set_option maxRecDepth 6000 in
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ hm _
  rw [Nat.mod_eq_of_lt (show n < 131072 by omega)] at hm
  have narrow {l : List ℕ} (h : n ∈ l)
      (ok : l.all (fun x => decide (602 < x → x ≤ 1204 → x ∈ ([743, 751, 763, 991, 1007, 1023] : List ℕ))) = true) :
      n ∈ ([743, 751, 763, 991, 1007, 1023] : List ℕ) :=
    of_decide_eq_true (List.all_eq_true.mp ok _ h) hlo hhi
  have hn := narrow hm (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨39, by decide +kernel⟩ -- 743 reaches 637
  · exact ⟨34, by decide +kernel⟩ -- 751 reaches 572
  · exact ⟨32, by decide +kernel⟩ -- 763 reaches 388
  · exact ⟨42, by decide +kernel⟩ -- 991 reaches 637
  · exact ⟨34, by decide +kernel⟩ -- 1007 reaches 767
  · exact ⟨29, by decide +kernel⟩ -- 1023 reaches 692
