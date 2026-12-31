import OMAReductions.R_oeis_a162657_R3_H1_R1_H1_R1

-- Credit: @vavo

open ArithmeticFunction

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a162657_R3_H1_R1_H1_R1.H2 := by
  intro n lo hi hc hf
  interval_cases n
  · exact (hf ⟨1, 151, by decide⟩).elim
  · exact (hf ⟨8, 19, by decide⟩).elim
  · exact (hf ⟨9, 17, by decide⟩).elim
  · exact (hf ⟨77, 2, by decide⟩).elim
  · exact (hf ⟨31, 5, by decide⟩).elim
  · exact (hf ⟨52, 3, by decide⟩).elim
  · exact (hf ⟨1, 157, by decide⟩).elim
  · exact (hf ⟨79, 2, by decide⟩).elim
  · exact (hf ⟨53, 3, by decide⟩).elim
  · exact (hf ⟨32, 5, by decide⟩).elim
  · exact (hf ⟨23, 7, by decide⟩).elim
  · exact (hf ⟨81, 2, by decide⟩).elim
  · exact (hf ⟨1, 163, by decide⟩).elim
  · exact (hf ⟨4, 41, by decide⟩).elim
  · exact (hf ⟨55, 3, by decide⟩).elim
  · exact (hf ⟨83, 2, by decide⟩).elim
  · exact (hf ⟨1, 167, by decide⟩).elim
  · exact (hf ⟨56, 3, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨85, 2, by decide⟩).elim
  · exact (hf ⟨9, 19, by decide⟩).elim
  · exact (hf ⟨4, 43, by decide⟩).elim
  · exact (hf ⟨1, 173, by decide⟩).elim
  · exact (hf ⟨87, 2, by decide⟩).elim
  · exact (hf ⟨25, 7, by decide⟩).elim
  · exact (hf ⟨16, 11, by decide⟩).elim
  · exact (hf ⟨59, 3, by decide⟩).elim
  · exact (hf ⟨89, 2, by decide⟩).elim
  · exact (hf ⟨1, 179, by decide⟩).elim
  · exact (hf ⟨36, 5, by decide⟩).elim
  · exact (hf ⟨1, 181, by decide⟩).elim
  · exact (hf ⟨91, 2, by decide⟩).elim
  · exact (hf ⟨61, 3, by decide⟩).elim
  · exact (hf ⟨8, 23, by decide⟩).elim
  · exact (hf ⟨37, 5, by decide⟩).elim
  · exact (hf ⟨93, 2, by decide⟩).elim
  · exact (hf ⟨17, 11, by decide⟩).elim
  · exact (hf ⟨4, 47, by decide⟩).elim
  · exact (hf ⟨27, 7, by decide⟩).elim
  · exact (hf ⟨95, 2, by decide⟩).elim
  · exact (hf ⟨1, 191, by decide⟩).elim
  · exact (hf ⟨64, 3, by decide⟩).elim
  · exact (hf ⟨1, 193, by decide⟩).elim
  · exact (hf ⟨97, 2, by decide⟩).elim
  · exact (hf ⟨65, 3, by decide⟩).elim
  · intro _
    refine ⟨10, 513, by decide, ?_, by decide⟩
    change sigma 1 (8 * (5 * (49))) = 10 * 513
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 245)]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 5 49)]
    simp only [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨1, 197, by decide⟩).elim
  · exact (hf ⟨99, 2, by decide⟩).elim
  · exact (hf ⟨1, 199, by decide⟩).elim
  · intro _
    refine ⟨12, 651, by decide, ?_, by decide⟩
    change sigma 1 (32 * (3 * (25))) = 12 * 651
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 32 75)]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 3 25)]
    simp only [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨67, 3, by decide⟩).elim
  · exact (hf ⟨101, 2, by decide⟩).elim
  · exact (hf ⟨29, 7, by decide⟩).elim
  · exact (hf ⟨68, 3, by decide⟩).elim
  · exact (hf ⟨41, 5, by decide⟩).elim
  · exact (hf ⟨103, 2, by decide⟩).elim
  · exact (hf ⟨9, 23, by decide⟩).elim
  · exact (hf ⟨16, 13, by decide⟩).elim
  · exact (hf ⟨19, 11, by decide⟩).elim
  · exact (hf ⟨105, 2, by decide⟩).elim
  · exact (hf ⟨1, 211, by decide⟩).elim
  · exact (hf ⟨4, 53, by decide⟩).elim
  · exact (hf ⟨71, 3, by decide⟩).elim
  · exact (hf ⟨107, 2, by decide⟩).elim
  · exact (hf ⟨43, 5, by decide⟩).elim
  · intro _
    refine ⟨3, 605, by decide, ?_, by decide⟩
    change sigma 1 (8 * (81)) = 3 * 605
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 8 81)]
    simp only [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨31, 7, by decide⟩).elim
  · exact (hf ⟨109, 2, by decide⟩).elim
  · exact (hf ⟨73, 3, by decide⟩).elim
  · exact (hf ⟨44, 5, by decide⟩).elim
  · exact (hf ⟨17, 13, by decide⟩).elim
  · exact (hf ⟨111, 2, by decide⟩).elim
  · exact (hf ⟨1, 223, by decide⟩).elim
  · exact (hf ⟨32, 7, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨113, 2, by decide⟩).elim
  · exact (hf ⟨1, 227, by decide⟩).elim
  · exact (hf ⟨76, 3, by decide⟩).elim
  · exact (hf ⟨1, 229, by decide⟩).elim
  · exact (hf ⟨115, 2, by decide⟩).elim
  · exact (hf ⟨77, 3, by decide⟩).elim
  · exact (hf ⟨8, 29, by decide⟩).elim
  · exact (hf ⟨1, 233, by decide⟩).elim
  · exact (hf ⟨117, 2, by decide⟩).elim
  · exact (hf ⟨47, 5, by decide⟩).elim
  · exact (hf ⟨4, 59, by decide⟩).elim
  · exact (hf ⟨79, 3, by decide⟩).elim
  · exact (hf ⟨119, 2, by decide⟩).elim
  · exact (hf ⟨1, 239, by decide⟩).elim
  · exact (hf ⟨80, 3, by decide⟩).elim
  · exact (hf ⟨1, 241, by decide⟩).elim
  · exact (hf ⟨121, 2, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨4, 61, by decide⟩).elim
  · exact (hf ⟨49, 5, by decide⟩).elim
  · exact (hf ⟨123, 2, by decide⟩).elim
  · exact (hf ⟨19, 13, by decide⟩).elim
  · exact (hf ⟨8, 31, by decide⟩).elim
  · exact (hf ⟨83, 3, by decide⟩).elim
  · exact (hf ⟨125, 2, by decide⟩).elim
  · exact (hf ⟨1, 251, by decide⟩).elim
  · exact (hf ⟨36, 7, by decide⟩).elim
  · exact (hf ⟨23, 11, by decide⟩).elim
  · exact (hf ⟨127, 2, by decide⟩).elim
  · exact (hf ⟨85, 3, by decide⟩).elim
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨1, 257, by decide⟩).elim
  · exact (hf ⟨129, 2, by decide⟩).elim
  · exact (hf ⟨37, 7, by decide⟩).elim
  · exact (hf ⟨52, 5, by decide⟩).elim
  · exact (hf ⟨9, 29, by decide⟩).elim
  · exact (hf ⟨131, 2, by decide⟩).elim
  · exact (hf ⟨1, 263, by decide⟩).elim
  · exact (hf ⟨88, 3, by decide⟩).elim
  · exact (hf ⟨53, 5, by decide⟩).elim
  · exact (hf ⟨133, 2, by decide⟩).elim
  · exact (hf ⟨89, 3, by decide⟩).elim
  · exact (hf ⟨4, 67, by decide⟩).elim
  · exact (hf ⟨1, 269, by decide⟩).elim
  · exact (hf ⟨135, 2, by decide⟩).elim
  · exact (hf ⟨1, 271, by decide⟩).elim
  · exact (hf ⟨16, 17, by decide⟩).elim
  · exact (hf ⟨91, 3, by decide⟩).elim
  · exact (hf ⟨137, 2, by decide⟩).elim
  · exact (hf ⟨25, 11, by decide⟩).elim
  · exact (hf ⟨92, 3, by decide⟩).elim
  · exact (hf ⟨1, 277, by decide⟩).elim
  · exact (hf ⟨139, 2, by decide⟩).elim
  · exact (hf ⟨9, 31, by decide⟩).elim
  · exact (hf ⟨56, 5, by decide⟩).elim
  · exact (hf ⟨1, 281, by decide⟩).elim
  · exact (hf ⟨141, 2, by decide⟩).elim
  · exact (hf ⟨1, 283, by decide⟩).elim
  · exact (hf ⟨4, 71, by decide⟩).elim
  · exact (hf ⟨95, 3, by decide⟩).elim
  · exact (hf ⟨143, 2, by decide⟩).elim
  · exact (hf ⟨41, 7, by decide⟩).elim
  · intro _
    refine ⟨9, 847, by decide, ?_, by decide⟩
    change sigma 1 (32 * (81)) = 9 * 847
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime 32 81)]
    simp only [sigma_one_apply]
    decide +kernel
  · apply False.elim
    apply hc
    rw [sigma_one_apply]
    decide +kernel
  · exact (hf ⟨145, 2, by decide⟩).elim
  · exact (hf ⟨97, 3, by decide⟩).elim
  · exact (hf ⟨4, 73, by decide⟩).elim
  · exact (hf ⟨1, 293, by decide⟩).elim
  · exact (hf ⟨147, 2, by decide⟩).elim
  · exact (hf ⟨59, 5, by decide⟩).elim
  · exact (hf ⟨8, 37, by decide⟩).elim
  · exact (hf ⟨27, 11, by decide⟩).elim
  · exact (hf ⟨149, 2, by decide⟩).elim
  · exact (hf ⟨23, 13, by decide⟩).elim
  · exact (hf ⟨100, 3, by decide⟩).elim
