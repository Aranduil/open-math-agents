import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

private lemma has_prime_step29 (m : ℕ) (hlo : 29 ≤ m) (hhi : m ≤ 150) :
    ∃ p : ℕ, p.Prime ∧ m < p ∧ p ≤ m + 29 := by
  by_cases h1 : m < 53
  · exact ⟨53, by norm_num, h1, by omega⟩
  · by_cases h2 : m < 79
    · exact ⟨79, by norm_num, h2, by omega⟩
    · by_cases h3 : m < 107
      · exact ⟨107, by norm_num, h3, by omega⟩
      · by_cases h4 : m < 131
        · exact ⟨131, by norm_num, h4, by omega⟩
        · exact ⟨157, by norm_num, by omega, by omega⟩

theorem OMA.solution :
    OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro m n k hm hk hmn _ hp
  obtain ⟨p, hpp, hmp, hpmk⟩ := has_prime_step29 m (by omega) hm
  have hdvd : p ∣ Finset.lcmInterval m k :=
    Finset.dvd_lcm (f := id) (Finset.mem_Ioc.mpr ⟨hmp, by omega⟩)
  have hle := hp p hpp hdvd
  omega
