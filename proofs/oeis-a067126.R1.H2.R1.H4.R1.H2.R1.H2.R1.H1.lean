import OMAReductions.R_oeis_a067126_R1_H2_R1_H4_R1_H2_R1_H2_R1

-- Proof oeis-a067126.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1:
-- Vacuous: p ≤ 1200 and 32 * q < p^2 imply p * q ≤ 1200 * 45000 = 5.4 × 10^7,
-- contradicting 70500000000000^2 ≤ a < p * q.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution :
    OMA.R_oeis_a067126_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro p q a _ _ hphi _ _ _ _ hq ha _ _ hapq
  have h1 : p ^ 2 ≤ 1200 ^ 2 := by nlinarith
  have h2 : q < 45000 := by omega
  have h3 : p * q < 1200 * 45000 := by nlinarith
  have h4 : (1200 : ℕ) * 45000 < 70500000000000 ^ 2 := by norm_num
  omega
