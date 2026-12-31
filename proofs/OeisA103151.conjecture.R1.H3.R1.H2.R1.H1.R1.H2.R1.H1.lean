import OMAReductions.R_OeisA103151_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Step OeisA103151.conjecture.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1: the primes 300 < p <= 600, checked one by one.
-- For each prime p, t = (p^2 - 1)/12 and an explicit split t = i + j with 6i+1 and 12j+5 prime is given.

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA103151_conjecture_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1
  intro p t h1 h2 hp ht _ _
  interval_cases p
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 7854 := by omega
    exact ⟨2, 7852, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 8060 := by omega
    exact ⟨12, 8048, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · obtain rfl : t = 8164 := by omega
    exact ⟨11, 8153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 8374 := by omega
    exact ⟨2, 8372, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 9130 := by omega
    exact ⟨2, 9128, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 9464 := by omega
    exact ⟨3, 9461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 10034 := by omega
    exact ⟨10, 10024, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · obtain rfl : t = 10150 := by omega
    exact ⟨7, 10143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 10384 := by omega
    exact ⟨3, 10381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 10740 := by omega
    exact ⟨2, 10738, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 11224 := by omega
    exact ⟨2, 11222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 11594 := by omega
    exact ⟨2, 11592, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 11970 := by omega
    exact ⟨3, 11967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 12224 := by omega
    exact ⟨2, 12222, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 12610 := by omega
    exact ⟨3, 12607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 13134 := by omega
    exact ⟨13, 13121, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 13400 := by omega
    exact ⟨2, 13398, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 13940 := by omega
    exact ⟨2, 13938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 14630 := by omega
    exact ⟨6, 14624, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · obtain rfl : t = 14770 := by omega
    exact ⟨3, 14767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 15480 := by omega
    exact ⟨6, 15474, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · obtain rfl : t = 15624 := by omega
    exact ⟨2, 15622, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 16060 := by omega
    exact ⟨12, 16048, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 16354 := by omega
    exact ⟨5, 16349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 16800 := by omega
    exact ⟨2, 16798, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 17404 := by omega
    exact ⟨11, 17393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 17710 := by omega
    exact ⟨2, 17708, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · obtain rfl : t = 17864 := by omega
    exact ⟨32, 17832, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 18174 := by omega
    exact ⟨2, 18172, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 19120 := by omega
    exact ⟨3, 19117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 19764 := by omega
    exact ⟨3, 19761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 20090 := by omega
    exact ⟨2, 20088, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 20750 := by omega
    exact ⟨2, 20748, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 21084 := by omega
    exact ⟨10, 21074, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 21590 := by omega
    exact ⟨7, 21583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 22620 := by omega
    exact ⟨3, 22617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · obtain rfl : t = 22794 := by omega
    exact ⟨5, 22789, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 24390 := by omega
    exact ⟨2, 24388, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 24934 := by omega
    exact ⟨23, 24911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 25854 := by omega
    exact ⟨2, 25852, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 26414 := by omega
    exact ⟨3, 26411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 26980 := by omega
    exact ⟨18, 26962, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · obtain rfl : t = 27170 := by omega
    exact ⟨12, 27158, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 27744 := by omega
    exact ⟨5, 27739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 28714 := by omega
    exact ⟨10, 28704, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 29304 := by omega
    exact ⟨13, 29291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · obtain rfl : t = 29900 := by omega
    exact ⟨3, 29897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hp
