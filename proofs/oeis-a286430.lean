import OMAStatements.S_oeis_a286430

namespace OMA.W_oeis_a286430
open OMA.S_oeis_a286430

end OMA.W_oeis_a286430

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286430.main) := by
  rintro ⟨h1, h2, h3⟩
  have e4 := h1 4 (by norm_num)
  have e5 := h1 5 (by norm_num)
  have e6 := h1 6 (by norm_num)
  have r6 := h2 6 (by norm_num)
  have r5 := h2 5 (by norm_num)
  have r4 := h2 4 (by norm_num)
  have r3 := h2 3 (by norm_num)
  norm_num at e4 e5 e6 r6 r5 r4 r3
  have c := congrArg (PowerSeries.constantCoeff (R := ℤ)) h3
  simp [OMA.S_oeis_a286430.series] at c
  omega
