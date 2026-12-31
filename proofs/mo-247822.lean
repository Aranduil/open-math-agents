import OMAStatements.S_mo_247822

open Cardinal

/-- Cantor's theorem forces strict cardinal descent for a parameter with at least two elements.
The empty parameter has an alternating tower, and a singleton has a constant singleton tower. -/
theorem OMA.solution : type_of% @OMA.S_mo_247822.main := by
  intro S
  constructor
  · rintro ⟨X, hX⟩
    apply Cardinal.le_one_iff_subsingleton.mp
    by_contra! hS
    apply not_strictAnti_of_wellFoundedLT (fun n => #(X n))
    apply strictAnti_nat_of_succ_lt
    intro n
    obtain ⟨e⟩ := hX n
    rw [e.cardinal_eq, ← Cardinal.power_def]
    exact Cardinal.cantor' _ hS
  · intro hS
    classical
    rcases isEmpty_or_nonempty S with h | h
    · refine ⟨fun n => if Even n then PEmpty else PUnit, fun n => ?_⟩
      by_cases hn : Even n
      · simp [Nat.even_add_one, hn]
        exact ⟨Equiv.equivOfIsEmpty _ _⟩
      · simp [Nat.even_add_one, hn]
        exact ⟨(Equiv.arrowPUnitOfIsEmpty _ S).symm⟩
    · let : Unique S := uniqueOfSubsingleton (Classical.choice h)
      exact ⟨fun _ => PUnit, fun _ => ⟨Equiv.ofUnique _ _⟩⟩
