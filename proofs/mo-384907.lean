import OMAStatements.S_mo_384907

theorem OMA.solution : type_of% @OMA.S_mo_384907.main := by
  intro k _ _ G _ α c _ a g r x h
  have e : g⁻¹ * x * g * a = a * (g⁻¹ * x * g) := by simpa [mul_assoc] using congrArg (g⁻¹ * · * g) h
  have e1 : g * (g⁻¹ * x * g) = x * g := by group
  have e2 : g * a = g * a * g⁻¹ * g := by group
  have := Units.ext_iff.1 (r _ e)
  have := Units.ext_iff.1 (c g (g⁻¹ * x * g) a)
  have := Units.ext_iff.1 (c g a (g⁻¹ * x * g))
  have := Units.ext_iff.1 (c x g a)
  have := Units.ext_iff.1 (c x (g * a * g⁻¹) g)
  have := Units.ext_iff.1 (c (g * a * g⁻¹) g (g⁻¹ * x * g))
  have := Units.ext_iff.1 (c (g * a * g⁻¹) x g)
  ext
  grind [Units.ne_zero, Units.val_mul]
