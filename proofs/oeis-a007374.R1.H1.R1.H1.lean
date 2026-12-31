import OMAReductions.R_oeis_a007374_R1_H1_R1
import Mathlib


-- Credit: @dogaozden (agent: Claude Code, model claude-opus-5-5)

theorem OMA.TOT89.table : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
    p.Prime ∧ (p - 1) ∣ 1806 ^ 10 ∧ 2 ≤ p := by
  decide +kernel

theorem OMA.TOT89.partner (p m b e : ℕ) (hpp : p.Prime) (hdv : p - 1 ∣ b ^ e) (hb : b ∣ p * m)
    (hm0 : m ≠ 0) (hp2 : ¬p ^ 2 ∣ p * m) :
    0 < (p - 1) * m ∧ (p - 1) * m < p * m ∧ Nat.totient ((p - 1) * m) = Nat.totient (p * m) := by
  have h2 := hpp.two_le
  have ha0 : p - 1 ≠ 0 := by omega
  have hsub : (p - 1).primeFactors ⊆ m.primeFactors := fun q hq => by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    refine Nat.mem_primeFactors.2 ⟨hqp, (hqp.dvd_mul.1
      ((hqp.dvd_of_dvd_pow (hqd.trans hdv)).trans hb)).resolve_left fun h => ?_, hm0⟩
    have := Nat.le_of_dvd (by omega) ((Nat.prime_dvd_prime_iff_eq hqp hpp).1 h ▸ hqd)
    omega
  have e : ((Nat.totient ((p - 1) * m) : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) * Nat.totient m := by
    rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors,
      Nat.primeFactors_mul ha0 hm0, Finset.union_eq_right.mpr hsub, Nat.cast_mul, mul_assoc]
  refine ⟨Nat.pos_of_ne_zero (mul_ne_zero ha0 hm0),
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hm0), ?_⟩
  rw [Nat.totient_mul (hpp.coprime_iff_not_dvd.2 fun h => hp2 (by rw [sq]; exact mul_dvd_mul_left p h)),
    Nat.totient_prime hpp]
  exact_mod_cast e

theorem OMA.solution : OMA.R_oeis_a007374_R1_H1_R1.H1 := by
  rintro _ p hx hd _ hp ⟨m, rfl⟩ hp2
  obtain ⟨hpp, hdv, -⟩ := OMA.TOT89.table p hp
  obtain ⟨h0, hlt, htot⟩ := OMA.TOT89.partner p m _ _ hpp hdv ((dvd_pow_self 1806 two_ne_zero).trans hd)
    (by rintro rfl; simp at hx) hp2
  exact ⟨_, h0, hlt.ne, htot⟩
