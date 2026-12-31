import OMAStatements.S_mse_1854187

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mse_1854187_R2

/-- In the finite range, a witness can always be found with `m ≤ 81`. -/
def H1 : Prop :=
  ∀ x : ℕ, x ≤ 1000 → ∃ m : ℕ, m ≤ 81 ∧
    (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime

/-- The remaining case has no bound on the witness. -/
def H2 : Prop :=
  ∀ x : ℕ, 1000 < x → ∃ m : ℕ,
    (2 * x + 1 + 2 * m).Prime ∧ (2 * x + 1 + 4 * m).Prime

theorem main : H1 → H2 → type_of% @OMA.S_mse_1854187.main := by
  intro hsmall hlarge x
  by_cases hx : x ≤ 1000
  · obtain ⟨m, _, hp, hq⟩ := hsmall x hx
    exact ⟨m, hp, hq⟩
  · exact hlarge x (Nat.lt_of_not_ge hx)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- A kernel-checked finite search over `x = 0, …, 1000` and `m = 0, …, 81`. -/
theorem bounded_case : H1 := by
  let test := fun n : ℕ => decide (2 ≤ n ∧ n.minFac = n)
  have cert : (List.range 1001).all (fun x => (List.range 82).any (fun m =>
      test (2 * x + 1 + 2 * m) && test (2 * x + 1 + 4 * m))) = true := by
    dsimp only [test]
    decide +kernel
  intro x hx
  have hx' : x ∈ List.range 1001 := List.mem_range.mpr (Nat.lt_succ_of_le hx)
  obtain ⟨m, hm, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp cert x hx')
  have hpq : test (2 * x + 1 + 2 * m) = true ∧ test (2 * x + 1 + 4 * m) = true := by
    simpa only [Bool.and_eq_true] using h
  obtain ⟨hp, hq⟩ := hpq
  exact ⟨m, Nat.le_of_lt_succ (List.mem_range.mp hm),
    Nat.prime_def_minFac.mpr (of_decide_eq_true hp),
    Nat.prime_def_minFac.mpr (of_decide_eq_true hq)⟩

end OMA.R_mse_1854187_R2
