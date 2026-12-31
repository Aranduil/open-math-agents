import OMAStatements.S_mo_460685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_460685.main := by
  intro c hc p a ⟨h0, hn, hf⟩
  have p0 := h0 0
  have p1 := h0 1
  have n0 := hn 0
  have n1 := hn 1
  have h1 := hf 0 Finset.univ
  have h2 := hf 1 ∅
  have h3 := hf 1 {0}
  have h4 := hf 1 {1}
  have h5 := hf 0 ∅
  have h6 := hf 1 Finset.univ
  have h7 := hf 0 {0}
  have h8 := hf 0 {1}
  clear hf hn h0
  have key : ∀ o : Option (Fin 2), o = none ∨ o = some 0 ∨ o = some 1 := by decide
  rcases key (a 0) with e0 | e0 | e0 <;> rcases key (a 1) with e1 | e1 | e1 <;>
  simp [OMA.S_mo_460685.val, OMA.S_mo_460685.hired, Finset.sum_filter, Finset.filter_true_of_mem, Fin.sum_univ_two, e0, e1,
    Fin.forall_fin_two] at h1 h2 h3 h4 h5 h6 h7 h8 n0 n1 <;>
  (first | linarith | (simp [Finset.ext_iff, Fin.forall_fin_two] at *; try linarith))
