import OMAReductions.R_mse_437110_R1

theorem OMA.solution : OMA.R_mse_437110_R1.H2 := by
  intro x hodd hdig
  rcases hodd with ⟨k, hk⟩
  have hne : x ^ 2 ≠ 0 := by rw [hk]; positivity
  have hmod4 : x ^ 2 % 4 = 1 := by
    rw [hk]
    have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    omega
  have hd0_mem : x ^ 2 % 10 ∈ Nat.digits 10 (x ^ 2) := by
    rw [Nat.digits_eq_cons_digits_div (by norm_num) hne]
    simp
  have hd0 := hdig _ hd0_mem
  have hd0_eq : x ^ 2 % 10 = 1 := by omega
  have hd1_eq : (x ^ 2 / 10) % 10 = 0 := by
    by_cases hq : x ^ 2 / 10 = 0
    · rw [hq]
    · have hd1_mem : (x ^ 2 / 10) % 10 ∈ Nat.digits 10 (x ^ 2) := by
        rw [Nat.digits_eq_cons_digits_div (by norm_num) hne]
        apply List.mem_cons_of_mem
        rw [Nat.digits_eq_cons_digits_div (by norm_num) hq]
        exact List.mem_cons_self ..
      have hd1 := hdig _ hd1_mem
      rcases hd1 with h0 | h1
      · exact h0
      · exfalso
        have h100 : x ^ 2 % 100 = 11 := by omega
        omega
  have h100 : x ^ 2 % 100 = 1 := by omega
  have h50 : (x % 50) * (x % 50) % 50 = 1 := by
    have : x ^ 2 % 50 = 1 := by omega
    rwa [sq, Nat.mul_mod] at this
  have hlt : x % 50 < 50 := Nat.mod_lt x (by norm_num)
  generalize hm : x % 50 = m at h50 hlt
  interval_cases m <;> omega
