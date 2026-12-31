import OMAStatements.S_oeis_a004767

-- Original proof: @xor2k. The ascender conditions reduce to residues modulo four.
theorem OMA.solution : type_of% @OMA.S_oeis_a004767.main := by
  intro m h
  unfold S_oeis_a004767.a
  exact ⟨fun _ => ⟨m / 4, by grind⟩, by grind⟩
