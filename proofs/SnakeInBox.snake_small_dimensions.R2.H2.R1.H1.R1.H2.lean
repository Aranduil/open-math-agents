import OMAReductions.R_SnakeInBox_snake_small_dimensions_R2_H2_R1_H1_R1

-- Credit: @s618392
-- Vacuous: 150 < k and k < 9 cannot both hold.

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R2_H2_R1_H1_R1.H2 := by
  intro k h1 h2 h3
  omega
