import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_MathOverflow434111_restricted_prime_number_theorem_R3_H1_R1_H2_R1.H1 :=
  fun _ hlt hgt => False.elim (lt_asymm hlt hgt)
