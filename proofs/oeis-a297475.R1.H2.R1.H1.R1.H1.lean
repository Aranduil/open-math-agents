import OMAReductions.R_oeis_a297475_R1_H2_R1_H1_R1

-- Step oeis-a297475.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a297475.R1.H2.R1.H1.R1
-- Credit: @huurou

open OMA.S_oeis_a297475

private lemma not_inSeq_zero (hk : InSeq 0) : False := by
  have hne : (S 0).Nonempty := Set.nonempty_of_ncard_ne_zero (by have := hk.1; omega)
  rcases hne with ⟨x, hx0, hxφ⟩
  have hpos : 0 < x.totient := Nat.totient_pos.mpr hx0
  omega

private lemma absurd_of_witness {k x : ℕ} (hx0 : 0 < x) (hxφ : x.totient = k)
    (hgt : 3 * k < 2 * sInf (S k)) (h5 : 5 ∣ sInf (S k))
    (hx : x < 5 * (3 * k / 10 + 1)) : False := by
  rcases h5 with ⟨m, hm⟩
  have hle : sInf (S k) ≤ x := Nat.sInf_le ⟨hx0, hxφ⟩
  omega

private lemma absurd_prime {k : ℕ} (p : ℕ) (hp : Nat.Prime p) (hpk : p - 1 = k)
    (hgt : 3 * k < 2 * sInf (S k)) (h5 : 5 ∣ sInf (S k))
    (hx : p < 5 * (3 * k / 10 + 1)) : False :=
  absurd_of_witness hp.pos ((Nat.totient_prime hp).trans hpk) hgt h5 hx

private lemma absurd_mul_primes {k : ℕ} (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hnd : ¬ p ∣ q) (hpk : (p - 1) * (q - 1) = k)
    (hgt : 3 * k < 2 * sInf (S k)) (h5 : 5 ∣ sInf (S k))
    (hx : p * q < 5 * (3 * k / 10 + 1)) : False := by
  refine absurd_of_witness (Nat.mul_pos hp.pos hq.pos) ?_ hgt h5 hx
  rw [Nat.totient_mul (hp.coprime_iff_not_dvd.mpr hnd), Nat.totient_prime hp, Nat.totient_prime hq, hpk]

theorem OMA.solution : OMA.R_oeis_a297475_R1_H2_R1_H1_R1.H1 := by
  intro k hle hk hgt h4 h35 h5 _
  exfalso
  rcases h4 with ⟨a, rfl⟩
  rcases h35 with ⟨b, hb⟩ | ⟨b, hb⟩
  · obtain ⟨c, rfl, hc⟩ : ∃ c, a = 3 * c ∧ c ≤ 12 := ⟨a / 3, by omega, by omega⟩
    interval_cases c
    · exact not_inSeq_zero hk
    · exact absurd_prime 13 (by norm_num) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_mul_primes 5 7 (by norm_num) (by norm_num) (by omega) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_prime 37 (by norm_num) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_mul_primes 5 13 (by norm_num) (by norm_num) (by omega) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_prime 61 (by norm_num) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_prime 73 (by norm_num) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_mul_primes 3 43 (by norm_num) (by norm_num) (by omega) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_prime 97 (by norm_num) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_prime 109 (by norm_num) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_mul_primes 11 13 (by norm_num) (by norm_num) (by omega) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_mul_primes 7 23 (by norm_num) (by norm_num) (by omega) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_mul_primes 5 37 (by norm_num) (by norm_num) (by omega) (by norm_num) hgt h5 (by norm_num)
  · obtain ⟨c, rfl, hc⟩ : ∃ c, a = 5 * c ∧ c ≤ 7 := ⟨a / 5, by omega, by omega⟩
    interval_cases c
    · exact not_inSeq_zero hk
    · exact absurd_mul_primes 3 11 (by norm_num) (by norm_num) (by omega) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_prime 41 (by norm_num) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_prime 61 (by norm_num) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_mul_primes 3 41 (by norm_num) (by norm_num) (by omega) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_prime 101 (by norm_num) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_mul_primes 11 13 (by norm_num) (by norm_num) (by omega) (by norm_num) hgt h5 (by norm_num)
    · exact absurd_mul_primes 3 71 (by norm_num) (by norm_num) (by omega) (by norm_num) hgt h5 (by norm_num)
