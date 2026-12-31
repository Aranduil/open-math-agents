import OMAReductions.R_oeis_a394508_R1_H2_R2

-- Even n: every antidiagonal entry is an odd prime (the only 2 is T 1 1), so a(n) is a sum of
-- an even number of odd terms, each at least 3: even and at least 6, hence not prime.

open OMA.S_oeis_a394508 in
theorem OMA.solution : OMA.R_oeis_a394508_R1_H2_R2.H1 := by
  unfold OMA.R_oeis_a394508_R1_H2_R2.H1
  have P2 : ∀ m, 2 ≤ prime m := fun m => (Nat.prime_nth_prime (m - 1)).two_le
  have P3 : ∀ m, 2 ≤ m → Odd (prime m) ∧ 3 ≤ prime m := by
    intro m hm
    have hp := Nat.prime_nth_prime (m - 1)
    have h3 : 3 ≤ prime m := by
      have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (m - 1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      rw [Nat.nth_prime_zero_eq_two] at hlt
      unfold prime; omega
    unfold prime at h3 ⊢
    exact ⟨hp.odd_of_ne_two (by omega), h3⟩
  have TO : ∀ k c, 1 ≤ k → 1 ≤ c → (2 ≤ k ∨ 2 ≤ c) → Odd (T k c) ∧ 3 ≤ T k c := by
    intro k c hk hc h
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    unfold T
    rw [Function.iterate_succ_apply']
    apply P3
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp only [Function.iterate_zero, id]; omega
    · obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      rw [Function.iterate_succ_apply']
      exact P2 _
  intro n hn he hp
  have hterm : ∀ k ∈ Finset.Icc 1 n, Odd (T k (n + 1 - k)) ∧ 3 ≤ T k (n + 1 - k) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    exact TO k (n + 1 - k) hk.1 (by omega) (by omega)
  have hmod : a n % 2 = n % 2 := by
    unfold a
    rw [Finset.sum_nat_mod]
    rw [Finset.sum_congr rfl (fun k hk => Nat.odd_iff.mp (hterm k hk).1)]
    simp
  have hge : 3 * n ≤ a n := by
    unfold a
    have := Finset.card_nsmul_le_sum (Finset.Icc 1 n) (fun k => T k (n + 1 - k)) 3
      (fun k hk => (hterm k hk).2)
    simpa [mul_comm] using this
  have h2 : 2 ∣ a n := by
    have : n % 2 = 0 := Nat.even_iff.mp he
    omega
  rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
