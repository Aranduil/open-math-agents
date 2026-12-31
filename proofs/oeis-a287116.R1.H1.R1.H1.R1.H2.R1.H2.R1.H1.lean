import OMAReductions.R_oeis_a287116_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A287116
-- The two divisor-exclusion hypotheses are not needed.
-- Our four residue-class proofs use the same progression lemma.

open OMA.S_oeis_a287116

-- A witness at one point gives an infinite progression. Keep a,b,d
-- fixed and increase M by a multiple of a*b.
private theorem progress (n a b M d : ℕ)
    (h : 0 < a ∧ 0 < b ∧ 0 < M ∧ 0 < d ∧ n + d = 4*M ∧ a*b ∣ M ∧ d ∣ a+b) :
    ∀ t : ℕ, Rep (n + 4*(a*b)*t) := by
  intro t
  obtain ⟨ha,hb,hM,hd,eq,mul,add⟩ := h
  refine ⟨a,b,M+a*b*t,d,ha,hb,by omega,hd,?_,dvd_add mul (dvd_mul_right _ _),add⟩
  rw [add_right_comm,eq]
  ring

theorem OMA.solution : OMA.R_oeis_a287116_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi residue nonsquare exclude _ _
  have h400 : n ≠ 400 := fun e => nonsquare ⟨20,by omega⟩
  have cases_n : n = 304 ∨ n = 368 ∨ n = 432 ∨ n = 464 ∨ n = 496 ∨ n = 528 ∨ n = 560 ∨ n = 592 := by omega
  rcases cases_n with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact progress 304 1 7 77 4 (by decide) 0
  · exact progress 368 1 3 93 4 (by decide) 0
  · exact progress 432 2 14 112 16 (by decide) 0
  · exact progress 464 1 3 117 4 (by decide) 0
  · exact progress 496 1 7 126 8 (by decide) 0
  · exact progress 528 1 7 133 4 (by decide) 0
  · exact progress 560 1 3 141 4 (by decide) 0
  · exact progress 592 1 15 150 8 (by decide) 0
