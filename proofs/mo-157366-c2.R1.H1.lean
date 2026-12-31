import OMAReductions.R_mo_157366_c2_R1

open OMA.S_mo_157366_c2

theorem OMA.solution : OMA.R_mo_157366_c2_R1.H1 := by
  intro M
  induction M with
  | zero => simp [primorial']
  | succ k ih =>
    have hstep : primorial' (k + 1) = primorial' k * Nat.nth Nat.Prime k := by
      simp [primorial', Finset.prod_range_succ]
    have hp : (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
    have hcop : Nat.Coprime (primorial' k) (Nat.nth Nat.Prime k) := by
      rw [Nat.coprime_comm]
      refine hp.coprime_iff_not_dvd.mpr ?_
      intro hdvd
      have hex : ∃ i ∈ Finset.range k, Nat.nth Nat.Prime k ∣ Nat.nth Nat.Prime i := by
        unfold primorial' at hdvd
        exact hp.prime.exists_mem_finset_dvd hdvd
      obtain ⟨i, hi, hpi⟩ := hex
      have hqi : (Nat.nth Nat.Prime i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
      have heq : Nat.nth Nat.Prime k = Nat.nth Nat.Prime i :=
        (Nat.prime_dvd_prime_iff_eq hp hqi).mp hpi
      have hinj : k = i := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq
      have hlt : i < k := Finset.mem_range.mp hi
      omega
    rw [hstep, Nat.Coprime.card_divisors_mul hcop, ih, hp.divisors,
        Finset.card_pair hp.ne_one.symm, pow_succ]
