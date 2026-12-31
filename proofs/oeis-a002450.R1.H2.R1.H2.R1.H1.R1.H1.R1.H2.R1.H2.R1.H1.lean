import OMAReductions.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The modulus exceeds the interval. Check the intersection with
   the given list, then give an explicit descent time for each input. -/

set_option maxRecDepth 6000 in
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _ hm _
  rw [Nat.mod_eq_of_lt (show n < 16384 by omega)] at hm
  have narrow {l : List ℕ} (h : n ∈ l)
      (ok : l.all (fun x => decide (602 < x → x ≤ 1204 → x ∈ ([603, 639, 859, 871, 895] : List ℕ))) = true) :
      n ∈ ([603, 639, 859, 871, 895] : List ℕ) :=
    of_decide_eq_true (List.all_eq_true.mp ok _ h) hlo hhi
  have hn := narrow hm (by decide +kernel)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact ⟨26, by decide +kernel⟩ -- 603 reaches 545
  · exact ⟨37, by decide +kernel⟩ -- 639 reaches 365
  · exact ⟨26, by decide +kernel⟩ -- 859 reaches 776
  · exact ⟨57, by decide +kernel⟩ -- 871 reaches 797
  · exact ⟨39, by decide +kernel⟩ -- 895 reaches 767
