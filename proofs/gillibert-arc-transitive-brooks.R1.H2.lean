import OMAReductions.R_gillibert_arc_transitive_brooks_R1

theorem OMA.solution : OMA.R_gillibert_arc_transitive_brooks_R1.H2 := by
  intro V _ G _ d hne hconn
  exact False.elim (hne hconn.nonempty)
