import OMAReductions.R_Erdos364_erdos_364_R2_H1_R1

private lemma not_powerful_of_prime {a p : ℕ} (hp : p.Prime) (hd : p ∣ a)
    (hnd : ¬ p ^ 2 ∣ a) (ha : a ≠ 0) : ¬ Nat.Powerful a :=
  fun h => hnd (h p (Nat.mem_primeFactors.mpr ⟨hp, hd, ha⟩))

theorem OMA.solution : OMA.R_Erdos364_erdos_364_R2_H1_R1.H1 := by
  intro n hle hmod _ ⟨h0, h1, _⟩
  have hcases :
      n = 7 ∨ n = 27 ∨ n = 35 ∨ n = 43 ∨ n = 63 ∨ n = 71 ∨ n = 79 ∨ n = 99 ∨
      n = 107 ∨ n = 115 ∨ n = 135 ∨ n = 143 ∨ n = 151 ∨ n = 171 ∨ n = 179 ∨
      n = 187 ∨ n = 207 ∨ n = 215 ∨ n = 223 ∨ n = 243 ∨ n = 251 ∨ n = 259 ∨
      n = 279 ∨ n = 287 ∨ n = 295 := by omega
  rcases hcases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  · exact not_powerful_of_prime (p := 7) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 7) (by norm_num) (by norm_num) (by norm_num) (by omega) h1
  · exact not_powerful_of_prime (p := 5) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 43) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 7) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 71) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 79) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 11) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 107) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 5) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 5) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 11) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 151) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 19) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 179) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 11) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 23) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 5) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 223) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 61) (by norm_num) (by norm_num) (by norm_num) (by omega) h1
  · exact not_powerful_of_prime (p := 251) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 7) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 31) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 7) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
  · exact not_powerful_of_prime (p := 5) (by norm_num) (by norm_num) (by norm_num) (by omega) h0
