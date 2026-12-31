import OMAReductions.R_oeis_a263613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Proof oeis-a263613.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1:
-- Vacuous: r ≤ 1200 implies (Nat.digits 4 r).length ≤ 6 (since 4^6 = 4096 > 1200),
-- contradicting 21 < (Nat.digits 4 r).length.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution :
    OMA.R_oeis_a263613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r n _ hlo hhi hlen _ h21
  have hr0 : r ≠ 0 := by omega
  have hlog : Nat.log 4 r < 6 := Nat.log_lt_of_lt_pow hr0 (by norm_num; omega)
  have hd : (Nat.digits 4 r).length = Nat.log 4 r + 1 :=
    Nat.length_digits 4 r (by decide) hr0
  omega
