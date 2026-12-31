import OMAStatements.S_oeis_a308707_c2

-- Credit: @pankajarm

open OMA.S_oeis_a308707_c2
open ArithmeticFunction

private lemma dvd_paired_sum {d p : ℕ} (hp : d ∣ 1 + p) (k : ℕ) :
    d ∣ ∑ j ∈ Finset.range (2 * k), p ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc,
      show p ^ (2 * k) + p ^ (2 * k + 1) = p ^ (2 * k) * (1 + p) by
        rw [pow_succ, Nat.mul_add, Nat.mul_one]]
    exact dvd_add ih (dvd_mul_of_dvd_right hp _)

private lemma dvd_sigma_of_odd_exp {d p n : ℕ}
    (hn : n ≠ 0) (hp : d ∣ 1 + p) (he : Odd (n.factorization p)) :
    d ∣ sigma 1 n := by
  have hm : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    obtain ⟨k, hk⟩ := he
    omega
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hm)
  obtain ⟨k, hk⟩ := he
  rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
  simpa only [Nat.mul_one] using dvd_paired_sum hp (k + 1)

theorem OMA.solution : type_of% @OMA.S_oeis_a308707_c2.main := by
  constructor
  · intro m hm ha
    let n := m - 1
    change a n = 1 at ha
    have hmn : m = n + 1 := by dsimp [n]; have := hm.two_le; omega
    have hn : n ≠ 0 := by have := hm.two_le; omega
    by_cases hm2 : m = 2
    · exact ⟨1, by omega⟩
    have hne : 2 ∣ n := by
      obtain ⟨k, hk⟩ := hm.eq_two_or_odd'.resolve_left hm2
      exact ⟨k, by omega⟩
    have hn3 : 2 < n := by
      by_contra! h
      have hh : n = 2 := by
        obtain ⟨k, hk⟩ := hne
        omega
      rw [hh] at ha
      exact (by decide : a 2 ≠ 1) ha
    have hphi : 2 ∣ Nat.totient n := (Nat.totient_even hn3).two_dvd
    have hodd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
        Even (n.factorization p) := by
      by_contra he
      have hdp : 2 ∣ 1 + p := by
        obtain ⟨k, hk⟩ := hp.eq_two_or_odd'.resolve_left hp2
        exact ⟨k + 1, by omega⟩
      have hs := dvd_sigma_of_odd_exp hn hdp (Nat.not_even_iff_odd.mp he)
      have h : 2 ∣ a n := Nat.dvd_gcd hne (dvd_add hphi hs)
      rw [ha] at h
      exact (by decide : ¬ 2 ∣ (1 : ℕ)) h
    let i := n.factorization.prod fun p e => p ^ (e / 2)
    have hfac : n = 2 ^ (n.factorization 2 % 2) * i ^ 2 := by
      have hpow : i ^ 2 = n.factorization.prod (fun p e => p ^ (e / 2 * 2)) := by
        simp [i, Finsupp.prod, Finset.prod_pow, pow_mul]
      have hrem :
          n.factorization.prod (fun p e => if p = 2 then 2 ^ (e % 2) else 1) =
            2 ^ (n.factorization 2 % 2) := by
        rw [Finsupp.prod_ite_eq' (b := fun _ e => 2 ^ (e % 2))]
        split_ifs with h
        · rfl
        · rw [Finsupp.notMem_support_iff.mp h]
          decide
      calc
        n = n.factorization.prod (fun p e => p ^ e) :=
          (Nat.prod_factorization_pow_eq_self hn).symm
        _ = n.factorization.prod (fun p e =>
            (if p = 2 then 2 ^ (e % 2) else 1) * p ^ (e / 2 * 2)) := by
          apply Finsupp.prod_congr
          intro p hp
          by_cases h : p = 2
          · subst p
            rw [if_pos rfl, ← pow_add]
            congr 1
            omega
          · rw [if_neg h, one_mul]
            congr 1
            obtain ⟨k, hk⟩ := hodd p (Nat.prime_of_mem_primeFactors hp) h
            omega
        _ = _ := by rw [Finsupp.prod_mul, hrem, ← hpow]
    by_cases h2 : n.factorization 2 % 2 = 0
    · exact ⟨i, hmn.trans (congrArg (· + 1) (by simpa only [h2, pow_zero, one_mul] using hfac))⟩
    have h2' : n.factorization 2 % 2 = 1 := by omega
    have hns : n = 2 * i ^ 2 := by simpa only [h2', pow_one] using hfac
    have hi : 3 ∣ i := by
      by_contra h
      have hs : 3 ∣ m := by
        apply Nat.dvd_iff_mod_eq_zero.mpr
        rw [hmn, hns, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
        have hh : i % 3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using h
        have hb : i % 3 < 3 := Nat.mod_lt _ (by decide)
        interval_cases (i % 3) <;> norm_num at *
      have hh := (Nat.dvd_prime hm).mp hs
      omega
    have hd : 9 ∣ n := by
      obtain ⟨j, hj⟩ := hi
      exact ⟨2 * j ^ 2, by rw [hns, hj]; ring⟩
    have ht : 3 ∣ Nat.totient n :=
      dvd_trans (by decide : 3 ∣ Nat.totient 9) (Nat.totient_dvd_of_dvd hd)
    have hs : 3 ∣ sigma 1 n :=
      dvd_sigma_of_odd_exp hn (by decide : 3 ∣ 1 + 2) (Nat.odd_iff.mpr h2')
    have h : 3 ∣ a n := Nat.dvd_gcd (dvd_trans (by decide : 3 ∣ 9) hd) (dvd_add ht hs)
    rw [ha] at h
    exact ((by decide : ¬ 3 ∣ (1 : ℕ)) h).elim
  · have h : a (14 ^ 2) = 7 := by decide
    exact ⟨h, fun h' => by have := h' 14 (by decide); omega⟩
