import OMAStatements.S_mo_138287

theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w huv hvw
  cases v
  · have hu : u = true := by
      cases u <;> simp_all
    have hw : w = true := by
      cases w <;> simp_all
    rw [hu, hw]
    change a + b + a ≤ max (2 * a + b) (a + 2 * b)
    rw [show a + b + a = 2 * a + b by ring]
    exact le_max_left _ _
  · have hu : u = false := by
      cases u <;> simp_all
    have hw : w = false := by
      cases w <;> simp_all
    rw [hu, hw]
    change b + a + b ≤ max (2 * a + b) (a + 2 * b)
    rw [show b + a + b = a + 2 * b by ring]
    exact le_max_right _ _
