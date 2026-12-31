import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

private lemma has_prime_step29 (m : ℕ) (hlo : 150 < m) (hhi : m ≤ 300) :
    ∃ p : ℕ, p.Prime ∧ m < p ∧ p ≤ m + 29 := by
  by_cases h1 : m < 179
  · exact ⟨179, by norm_num, h1, by omega⟩
  · by_cases h2 : m < 199
    · exact ⟨199, by norm_num, h2, by omega⟩
    · by_cases h3 : m < 227
      · exact ⟨227, by norm_num, h3, by omega⟩
      · by_cases h4 : m < 251
        · exact ⟨251, by norm_num, h4, by omega⟩
        · by_cases h5 : m < 277
          · exact ⟨277, by norm_num, h5, by omega⟩
          · by_cases h6 : m < 283
            · exact ⟨283, by norm_num, h6, by omega⟩
            · exact ⟨307, by norm_num, by omega, by omega⟩

theorem OMA.solution :
    OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro m n k hlo hhi hk hmn _ hp
  obtain ⟨p, hpp, hmp, hpmk⟩ := has_prime_step29 m hlo hhi
  have hdvd : p ∣ Finset.lcmInterval m k :=
    Finset.dvd_lcm (f := id) (Finset.mem_Ioc.mpr ⟨hmp, by omega⟩)
  have hle := hp p hpp hdvd
  omega
