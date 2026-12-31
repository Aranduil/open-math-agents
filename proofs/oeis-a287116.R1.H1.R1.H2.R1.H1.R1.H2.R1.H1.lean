import OMAReductions.R_oeis_a287116_R1_H1_R1_H2_R1_H1_R1_H2_R1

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

theorem OMA.solution : OMA.R_oeis_a287116_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi residue nonsquare _ _
  have h324 : n ≠ 324 := fun e => nonsquare ⟨18,by omega⟩
  have cases_n : n = 388 ∨ n = 452 ∨ n = 516 ∨ n = 580 := by omega
  rcases cases_n with rfl|rfl|rfl|rfl
  · exact progress 388 1 7 98 4 (by decide) 0
  · exact progress 452 1 3 114 4 (by decide) 0
  · exact progress 516 1 11 132 12 (by decide) 0
  · exact progress 580 1 7 147 8 (by decide) 0
