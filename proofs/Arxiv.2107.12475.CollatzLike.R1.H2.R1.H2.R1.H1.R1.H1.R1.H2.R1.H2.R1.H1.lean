import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Only two exponents in the interval can have a listed remainder.
   Certify a single ternary digit for each, without the bitmask filter. -/

private lemma hasTwo (x i : ℕ) (h : x / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 x := by
  rw [← Nat.getD_digits x i (by decide : 2 ≤ 3)] at h
  by_cases hi : i < (Nat.digits 3 x).length
  · rw [List.getD_eq_getElem _ _ hi] at h
    exact h ▸ List.getElem_mem hi
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (Nat.digits 3 x).length ≤ i)] at h

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hu hm _
  rw [Nat.mod_eq_of_lt (show n < 39366 by omega)] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  have : n = 864 ∨ n = 1134 := by omega
  rcases this with rfl | rfl
  · exact hasTwo _ 14 (by decide +kernel)
  · exact hasTwo _ 21 (by decide +kernel)
