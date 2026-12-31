import OMAStatements.S_mo_27217_c2

-- Credit: @bigdegenenergy
-- Source: https://mathoverflow.net/questions/27217
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27217_c2.main) := by
  intro h
  refine (h 2 ![![0,2,1,0,0], ![0,0,0,2,1], ![0,0,0,0,1], ![0,0,1,0,0], ![1,0,0,0,0]]
    {0,1} ?_ ?_ ?_ ?_ 0 1 ?_).mp ?_ ?_ <;> decide
