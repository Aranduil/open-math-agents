import OMAReductions.R_PierpontPrime_infinitely_many_pierpont_primes_R2
import Mathlib

/-! Fermat gives the integral exponents (2^j−2)/j at prime j. -/
private theorem growth (j : ℕ) (hj : 6 ≤ j) : j*j+2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ]; nlinarith

theorem OMA.solution : OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R2.H1 := by
  intro B
  obtain ⟨j,hj,hp⟩ := Nat.exists_infinite_primes (B+6)
  have hj2 := hp.two_le
  have hcop : Nat.Coprime 2 j := Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega)
  have hflt := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  have hpow : 2^j = 2^(j-1)*2 := by rw [← pow_succ]; congr 1; omega
  have hmod : Nat.ModEq j (2^j) 2 := by
    rw [hpow]
    simpa using hflt.mul_right 2
  have h2 : 2 ≤ 2^j := by exact le_self_pow (by decide : 1 ≤ (2:ℕ)) (by omega : j≠0)
  have hd : j ∣ 2^j-2 := (Nat.modEq_iff_dvd' h2).mp hmod.symm
  obtain ⟨n,hn⟩ := hd
  have hg := growth j (by omega)
  have hjn : j ≤ n := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h hp.pos
    omega
  refine ⟨n,by omega,2^j-1,by omega,?_⟩
  rw [Nat.totient_prime_pow Nat.prime_two (by omega), show (2^(2^j-1) : ℕ).divisors.card = (2^j-1)+1 by simp [Nat.divisors_prime_pow Nat.prime_two]]
  simp only [Nat.reduceSub, mul_one, Nat.sub_add_cancel (by omega : 1≤2^j), ← pow_mul]
  congr 1
