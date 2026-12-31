import OMAStatements.S_oeis_a385478

open OMA.S_oeis_a385478

private lemma first_power : ∀ q : Fin 12, (149 * q.1 - 1).Prime → 149 * q.1 - 1 = 1489 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private lemma higher_power :
    ∀ (p : Fin 43) (e : Fin 11), p.1.Prime → 2 ≤ e.1 → p.1 ^ e.1 < 1787 →
      ¬ 149 ∣ ∑ j ∈ Finset.range (e.1 + 1), p.1 ^ j := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a385478.main) := by
  classical
  intro h
  have s1787 : sigma 1787 = 1788 := by rw [sigma, (by norm_num : Nat.Prime 1787).divisors]; norm_num
  have s1489 : sigma 1489 = 1490 := by rw [sigma, (by norm_num : Nat.Prime 1489).divisors]; norm_num
  have miff {d n : ℕ} : d ∈ freshDivisors n ↔ d ∈ (sigma n).divisors ∧ ∀ k ∈ Finset.Ico 1 n, ¬ d ∣ sigma k :=
    @Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _
  have fw (d : ℕ) (hnew : d ∣ 1788) (hmul : 149 ∣ d) (hold : ¬ d ∣ 1490) : d ∈ freshDivisors 1787 := by
    refine miff.mpr ⟨by rw [s1787]; exact Nat.mem_divisors.mpr ⟨hnew, by decide⟩, fun k hk hd => ?_⟩
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    have hsf : sigma k = ∏ p ∈ k.primeFactors, ∑ j ∈ Finset.range (k.factorization p + 1), p ^ j := by
      simpa only [sigma, ArithmeticFunction.sigma_apply, pow_one, Nat.mul_one] using
        ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) (by omega)
    have hd149 := hmul.trans hd; rw [hsf] at hd149
    obtain ⟨p, hp, hsum⟩ := ((by decide : Nat.Prime 149).prime.dvd_finsetProd_iff _).mp hd149
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    let e := k.factorization p
    have hpos : 0 < e := hprime.factorization_pos_of_dvd (by omega) hpd
    have hpow : p ^ e < 1787 := (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p)).trans_lt hk2
    change 149 ∣ ∑ j ∈ Finset.range (e + 1), p ^ j at hsum
    by_cases he : e = 1
    · obtain ⟨q, hq⟩ : 149 ∣ p + 1 := by simpa [he, Finset.sum_range_succ, add_comm] using hsum
      have := Nat.le_of_dvd (by omega) hpd
      have hpEq : 149 * q - 1 = p := by omega
      have hpVal : p = 1489 := hpEq.symm.trans (first_power ⟨q, by omega⟩ (hpEq ▸ hprime))
      rw [hpVal] at hpd; obtain ⟨v, hv⟩ := hpd
      have hk1489 : k = 1489 := by omega
      exact hold (by simpa only [hk1489, s1489] using hd)
    · have hpS : p < 43 := by by_contra! hc; have := Nat.pow_le_pow_left hc 2; have := Nat.pow_le_pow_right hprime.pos (show 2 ≤ e by omega); omega
      have heS : e < 11 := by by_contra! hc; have := Nat.pow_le_pow_left hprime.two_le e; have := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hc; omega
      exact higher_power ⟨p, hpS⟩ ⟨e, heS⟩ hprime (show 2 ≤ e by omega) hpow hsum
  have h1 := fw 447 (by decide) (by decide) (by decide)
  have h2 := fw 596 (by decide) (by decide) (by decide)
  have hm : term 1787 ∈ freshDivisors 1787 := by unfold term; rw [dif_pos ⟨447, h1⟩]; exact Finset.min'_mem _ _
  have hd : term 1787 ∣ 149 := Nat.dvd_gcd (h 1787 (by decide) 447 h1) (h 1787 (by decide) 596 h2)
  exact (miff.mp hm).2 1489 (Finset.mem_Ico.mpr ⟨by decide, by decide⟩) (hd.trans (by rw [s1489]; decide))
