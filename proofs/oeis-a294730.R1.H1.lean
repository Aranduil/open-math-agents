import OMAReductions.R_oeis_a294730_R1
import Mathlib

lemma mul_eq_prime_split {a b q : ℕ} (h : a * b = q) (hq : q.Prime) (ha : 1 < a) :
    a = q ∧ b = 1 := by
  rcases Nat.prime_mul_iff.1 (h ▸ hq) with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

lemma divisor_shape {X Y R n : ℕ} (hn : n.Prime) (hX : 1 < X) (hY : 1 < Y)
    (h : X * (Y * R) = 2 * n) : R = 1 ∧ (X = n ∧ Y = 2 ∨ X = 2 ∧ Y = n) := by
  rcases Nat.prime_two.dvd_mul.1 ⟨n, h⟩ with ⟨t, rfl⟩ | ⟨t, ht⟩
  · obtain ⟨rfl, h1⟩ := mul_eq_prime_split (show Y * (R * t) = n by linarith) hn hY
    simp_all
  · obtain ⟨rfl, rfl⟩ := mul_eq_prime_split (show X * t = n by rw [ht] at h; linarith) hn hX
    simp [mul_eq_prime_split ht Nat.prime_two hY]

theorem OMA.solution : OMA.R_oeis_a294730_R1.H1 := by
  intro m n hm h6 hn hc
  have hm0 := hm.ne'
  have h2 : 2 ∈ m.primeFactors := Nat.prime_two.mem_primeFactors (by omega) hm0
  have h3 : 3 ∈ m.primeFactors.erase 2 :=
    Finset.mem_erase.2 ⟨by omega, Nat.prime_three.mem_primeFactors (by omega) hm0⟩
  have ha := Nat.prime_two.factorization_pos_of_dvd hm0 (by omega)
  have hb := Nat.prime_three.factorization_pos_of_dvd hm0 (by omega)
  have e := Nat.prod_primeFactors_pow_factorization hm0
  rw [Nat.card_divisors hm0] at hc
  rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ h3] at e hc
  obtain ⟨hR, h⟩ := divisor_shape hn (by omega) (by omega) hc
  rw [Finset.prod_eq_one fun p hp => by
    rw [Nat.succ.inj (Finset.prod_eq_one_iff.1 hR p hp), pow_zero], mul_one] at e
  rcases h with ⟨rfl, h⟩ | ⟨h, rfl⟩ <;> [left; right] <;> simpa [Nat.succ.inj h, mul_comm] using e
