import OMAStatements.S_oeis_a320099
set_option maxHeartbeats 2000000 in
section
set_option maxRecDepth 4000 in
section
open Fin

open Finset Matrix OMA.S_oeis_a320099

lemma state_recurrence (k : ℕ) :
    state (k + 11) = (103 : ℤ) • state (k + 10) + (1063 : ℤ) • state (k + 9)
      - (1873 : ℤ) • state (k + 8) - (20274 : ℤ) • state (k + 7)
      + (44071 : ℤ) • state (k + 6) - (10365 : ℤ) • state (k + 5)
      - (20208 : ℤ) • state (k + 4) + (5959 : ℤ) • state (k + 3)
      + (2300 : ℤ) • state (k + 2) - (500 : ℤ) • state (k + 1) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    change transfer *ᵥ state (k + 11) = _
    conv_lhs => rw [ih]
    simp only [mulVec_add, mulVec_sub, mulVec_smul]
    rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a320099.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa (disch := decide) [a, Nat.add_sub_assoc, zsmul_eq_mul] using congrFun (state_recurrence k) 0
