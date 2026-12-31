import OMAStatements.S_mo_330509

open OMA.S_mo_330509

theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  intro n G h
  classical
  have hsum : ∑ v : Fin n, vertexDegree G v = 2 * edgeCount G := by
    simpa only [vertexDegree, edgeCount] using
      (SimpleGraph.sum_degrees_eq_twice_card_edges G)
  simp_rw [h] at hsum
  simpa using hsum.symm
