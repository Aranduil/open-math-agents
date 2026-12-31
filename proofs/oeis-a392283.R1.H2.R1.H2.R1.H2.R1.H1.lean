import OMAReductions.R_oeis_a392283_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Qnia28. See OEIS A392283 and A039777.
-- As in the previous interval by @qwe75983, use divisibility by p-1.
-- Three distinct odd primes force m = 5 mod 8, leaving only 77 candidates.

private theorem eight_dvd {m : ℕ} (ho : Odd m) (hc : 3 ≤ m.primeFactors.card) :
    8 ∣ m.totient := by
  have h : (∏ _p ∈ m.primeFactors, (2 : ℕ)) ∣ ∏ p ∈ m.primeFactors, (p - 1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    rcases pr.eq_two_or_odd with rfl | h
    · obtain ⟨j, hj⟩ := ho
      omega
    · omega
  rw [Finset.prod_const] at h
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact ((pow_dvd_pow 2 hc).trans h).trans (dvd_mul_left _ _)

private theorem sieve : ∀ i : Fin 77,
    let m := 621 + 8 * i.val
    3 ≤ m.primeFactors.card → (∀ p ∈ m.primeFactors, p - 1 ∣ m + 3) → m = 765 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a392283_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi hc ho _ h
  have he := (eight_dvd ho hc).trans h
  have only : m = 765 := by
    obtain ⟨i, rfl⟩ : ∃ i : Fin 77, m = 621 + 8 * i.val :=
      ⟨⟨(m - 621) / 8, by omega⟩, by simp only; omega⟩
    apply sieve i hc
    intro p hp
    obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    rw [← Nat.totient_prime pr]
    exact (Nat.totient_dvd_of_dvd hd).trans h
  subst m
  unfold OMA.S_oeis_a392283.satisfiesA039777
  rw [Nat.totient_eq_div_primeFactors_mul]
  decide +kernel
