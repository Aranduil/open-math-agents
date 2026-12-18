import OMAStatements.S_mo_76941

-- Problem: Gauss-Seidel and red-black ordering
-- Upstream: formal-conjectures statements/mo-76941.lean:0 (declaration OMA.S_mo_76941.main)
-- Credit: @bufoproover (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    have hend : n - 1 + 1 = n := by omega
    have hlast := h (n - 1) (by omega)
    rw [hend, Nat.mod_self, Nat.zero_mod] at hlast
    omega
  · intro he i hi
    by_cases hnext : i + 1 < n
    · rw [Nat.mod_eq_of_lt hnext]
      omega
    · have hend : i + 1 = n := by omega
      rw [hend, Nat.mod_self, Nat.zero_mod]
      omega
