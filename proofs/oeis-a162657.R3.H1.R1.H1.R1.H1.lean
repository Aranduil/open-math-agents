import OMAReductions.R_oeis_a162657_R3_H1_R1_H1_R1

-- Credit: @vavo

open ArithmeticFunction

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a162657_R3_H1_R1_H1_R1.H1 := by
  intro n lo hi hc hf
  interval_cases n
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨1, 2, by decide⟩).elim
  · exact (hf ⟨1, 3, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨1, 5, by decide⟩).elim
  · exact (hf ⟨3, 2, by decide⟩).elim
  · exact (hf ⟨1, 7, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨5, 2, by decide⟩).elim
  · exact (hf ⟨1, 11, by decide⟩).elim
  · exact (hf ⟨4, 3, by decide⟩).elim
  · exact (hf ⟨1, 13, by decide⟩).elim
  · exact (hf ⟨7, 2, by decide⟩).elim
  · exact (hf ⟨5, 3, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨1, 17, by decide⟩).elim
  · exact (hf ⟨9, 2, by decide⟩).elim
  · exact (hf ⟨1, 19, by decide⟩).elim
  · exact (hf ⟨4, 5, by decide⟩).elim
  · exact (hf ⟨7, 3, by decide⟩).elim
  · exact (hf ⟨11, 2, by decide⟩).elim
  · exact (hf ⟨1, 23, by decide⟩).elim
  · exact (hf ⟨8, 3, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨13, 2, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨4, 7, by decide⟩).elim
  · exact (hf ⟨1, 29, by decide⟩).elim
  · exact (hf ⟨15, 2, by decide⟩).elim
  · exact (hf ⟨1, 31, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨11, 3, by decide⟩).elim
  · exact (hf ⟨17, 2, by decide⟩).elim
  · exact (hf ⟨7, 5, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨1, 37, by decide⟩).elim
  · exact (hf ⟨19, 2, by decide⟩).elim
  · exact (hf ⟨13, 3, by decide⟩).elim
  · exact (hf ⟨8, 5, by decide⟩).elim
  · exact (hf ⟨1, 41, by decide⟩).elim
  · exact (hf ⟨21, 2, by decide⟩).elim
  · exact (hf ⟨1, 43, by decide⟩).elim
  · exact (hf ⟨4, 11, by decide⟩).elim
  · exact (hf ⟨9, 5, by decide⟩).elim
  · exact (hf ⟨23, 2, by decide⟩).elim
  · exact (hf ⟨1, 47, by decide⟩).elim
  · exact (hf ⟨16, 3, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨25, 2, by decide⟩).elim
  · exact (hf ⟨17, 3, by decide⟩).elim
  · exact (hf ⟨4, 13, by decide⟩).elim
  · exact (hf ⟨1, 53, by decide⟩).elim
  · exact (hf ⟨27, 2, by decide⟩).elim
  · exact (hf ⟨11, 5, by decide⟩).elim
  · exact (hf ⟨8, 7, by decide⟩).elim
  · exact (hf ⟨19, 3, by decide⟩).elim
  · exact (hf ⟨29, 2, by decide⟩).elim
  · exact (hf ⟨1, 59, by decide⟩).elim
  · exact (hf ⟨20, 3, by decide⟩).elim
  · exact (hf ⟨1, 61, by decide⟩).elim
  · exact (hf ⟨31, 2, by decide⟩).elim
  · exact (hf ⟨9, 7, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨13, 5, by decide⟩).elim
  · exact (hf ⟨33, 2, by decide⟩).elim
  · exact (hf ⟨1, 67, by decide⟩).elim
  · exact (hf ⟨4, 17, by decide⟩).elim
  · exact (hf ⟨23, 3, by decide⟩).elim
  · exact (hf ⟨35, 2, by decide⟩).elim
  · exact (hf ⟨1, 71, by decide⟩).elim
  · intro _
    refine ⟨26, 217, by decide, ?_, by decide⟩
    change sigma 1 (16 * (9 * (13))) = 26 * 217
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 117)]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 9 13)]
    simp only [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨1, 73, by decide⟩).elim
  · exact (hf ⟨37, 2, by decide⟩).elim
  · exact (hf ⟨25, 3, by decide⟩).elim
  · exact (hf ⟨4, 19, by decide⟩).elim
  · exact (hf ⟨11, 7, by decide⟩).elim
  · exact (hf ⟨39, 2, by decide⟩).elim
  · exact (hf ⟨1, 79, by decide⟩).elim
  · exact (hf ⟨16, 5, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨41, 2, by decide⟩).elim
  · exact (hf ⟨1, 83, by decide⟩).elim
  · exact (hf ⟨28, 3, by decide⟩).elim
  · exact (hf ⟨17, 5, by decide⟩).elim
  · exact (hf ⟨43, 2, by decide⟩).elim
  · exact (hf ⟨29, 3, by decide⟩).elim
  · exact (hf ⟨8, 11, by decide⟩).elim
  · exact (hf ⟨1, 89, by decide⟩).elim
  · exact (hf ⟨45, 2, by decide⟩).elim
  · exact (hf ⟨13, 7, by decide⟩).elim
  · exact (hf ⟨4, 23, by decide⟩).elim
  · exact (hf ⟨31, 3, by decide⟩).elim
  · exact (hf ⟨47, 2, by decide⟩).elim
  · exact (hf ⟨19, 5, by decide⟩).elim
  · exact (hf ⟨32, 3, by decide⟩).elim
  · exact (hf ⟨1, 97, by decide⟩).elim
  · exact (hf ⟨49, 2, by decide⟩).elim
  · exact (hf ⟨9, 11, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨1, 101, by decide⟩).elim
  · exact (hf ⟨51, 2, by decide⟩).elim
  · exact (hf ⟨1, 103, by decide⟩).elim
  · exact (hf ⟨8, 13, by decide⟩).elim
  · exact (hf ⟨35, 3, by decide⟩).elim
  · exact (hf ⟨53, 2, by decide⟩).elim
  · exact (hf ⟨1, 107, by decide⟩).elim
  · intro _
    refine ⟨132, 341, by decide, ?_, by decide⟩
    change sigma 1 (16 * (81 * (11))) = 132 * 341
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 16 891)]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 81 11)]
    simp only [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨1, 109, by decide⟩).elim
  · exact (hf ⟨55, 2, by decide⟩).elim
  · exact (hf ⟨37, 3, by decide⟩).elim
  · exact (hf ⟨16, 7, by decide⟩).elim
  · exact (hf ⟨1, 113, by decide⟩).elim
  · exact (hf ⟨57, 2, by decide⟩).elim
  · exact (hf ⟨23, 5, by decide⟩).elim
  · exact (hf ⟨4, 29, by decide⟩).elim
  · exact (hf ⟨9, 13, by decide⟩).elim
  · exact (hf ⟨59, 2, by decide⟩).elim
  · exact (hf ⟨17, 7, by decide⟩).elim
  · exact (hf ⟨40, 3, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨61, 2, by decide⟩).elim
  · exact (hf ⟨41, 3, by decide⟩).elim
  · exact (hf ⟨4, 31, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨63, 2, by decide⟩).elim
  · exact (hf ⟨1, 127, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨43, 3, by decide⟩).elim
  · exact (hf ⟨65, 2, by decide⟩).elim
  · exact (hf ⟨1, 131, by decide⟩).elim
  · exact (hf ⟨44, 3, by decide⟩).elim
  · exact (hf ⟨19, 7, by decide⟩).elim
  · exact (hf ⟨67, 2, by decide⟩).elim
  · exact (hf ⟨27, 5, by decide⟩).elim
  · exact (hf ⟨8, 17, by decide⟩).elim
  · exact (hf ⟨1, 137, by decide⟩).elim
  · exact (hf ⟨69, 2, by decide⟩).elim
  · exact (hf ⟨1, 139, by decide⟩).elim
  · exact (hf ⟨28, 5, by decide⟩).elim
  · exact (hf ⟨47, 3, by decide⟩).elim
  · exact (hf ⟨71, 2, by decide⟩).elim
  · exact (hf ⟨13, 11, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨29, 5, by decide⟩).elim
  · exact (hf ⟨73, 2, by decide⟩).elim
  · exact (hf ⟨49, 3, by decide⟩).elim
  · exact (hf ⟨4, 37, by decide⟩).elim
  · exact (hf ⟨1, 149, by decide⟩).elim
  · exact (hf ⟨75, 2, by decide⟩).elim
