import OMAStatements.S_mo_466606

theorem OMA.solution : type_of% @OMA.S_mo_466606.main :=
  Class.ext fun x =>
    ⟨fun _ => ZFSet.exists_mem_vonNeumann x,
      fun ⟨o, hx⟩ => ⟨ZFSet.vonNeumann o, hx⟩⟩
