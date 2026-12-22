import OMAReductions.R_oeis_a327943_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_oeis_a327943_R1_H2_R1.H1 := by
  intro k hk B hB
  let N : ℕ := 2 * k - 1
  let q : ℕ := N.minFac
  have hN1 : N ≠ 1 := by dsimp [N]; omega
  have hqp : q.Prime := Nat.minFac_prime hN1
  have hqdvd : q ∣ N := Nat.minFac_dvd N
  have hq2 : q ≠ 2 := by
    intro h2
    rw [h2] at hqdvd
    dsimp [N] at hqdvd
    omega
  have hq3 : 3 ≤ q := by
    have := hqp.two_le
    omega
  refine ⟨q, q, hqp.pos, Nat.mem_primeFactors.mpr ⟨hqp, dvd_rfl, hqp.ne_zero⟩, by omega, ?_⟩
  intro p hp
  rw [hqp.primeFactors, Finset.mem_singleton] at hp
  subst hp
  simp only [hqp.factorization_self, pow_one, Nat.div_self hqp.pos]
  refine ⟨?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    obtain ⟨c, hc⟩ := hqdvd
    refine ⟨-(c : ℤ), ?_⟩
    have hcast : ((N : ℕ) : ℤ) = 2 * (k : ℤ) - 1 := by
      dsimp [N]
      omega
    have hmul : ((N : ℕ) : ℤ) = (q : ℤ) * (c : ℤ) := by exact_mod_cast hc
    linarith
  · have : Fact q.Prime := ⟨hqp⟩
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    exact ZMod.pow_card _
