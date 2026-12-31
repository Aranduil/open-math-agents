import OMAReductions.R_mse_419004_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mse_419004_R1_H1

lemma semiprime_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    OMA.S_mse_419004.IsSemiprime (p * q) := by
  unfold OMA.S_mse_419004.IsSemiprime
  have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  rw [hperm.length_eq, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq]
  rfl

end OMA.P_mse_419004_R1_H1

theorem OMA.solution : OMA.R_mse_419004_R1.H1 := by
  intro x hx hx2
  have hpos : (0 : ℤ) < (x : ℤ) := Nat.cast_pos.mpr hx.pos
  refine ⟨by nlinarith, ?_⟩
  have hcast : (x : ℤ) ^ 2 + 2 * (x : ℤ) = ((x * (x + 2) : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcast, Int.toNat_natCast]
  exact OMA.P_mse_419004_R1_H1.semiprime_mul_primes hx hx2
