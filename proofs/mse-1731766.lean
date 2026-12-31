import OMAStatements.S_mse_1731766

open OMA.S_mse_1731766

-- Robert Wilms notes the integer-time obstruction at https://math.stackexchange.com/a/3612145.
-- Choose the unit-speed runner. The other two speeds, 2 and 3, are coprime,
-- so each joint return puts this runner exactly n laps from the start.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_1731766.main) := by
  intro h
  specialize h 3 (by decide) ![1, 2, 3] (by decide) (by decide) (by decide) 0
  norm_num [distToStart, show returnTime ![1, 2, 3] 0 = 1 / ↑(1:ℕ) from rfl, round_natCast] at h
