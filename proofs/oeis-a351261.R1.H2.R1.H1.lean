import OMAReductions.R_oeis_a351261_R1_H2_R1

/-!
# A common set of five prime multipliers for the arithmetic derivative

A squarefree even M has exactly one factor of 2, so the relevant values
are 4i + 2 with i < 75.  For every squarefree entry, one of the same five
primes works.  The finite check evaluates the original arithmetic derivative,
including its factorization sum, and both primality conditions in the kernel.
-/

namespace PrimeMultipliers

open OMA.S_oeis_a351261

/-- One fixed set suffices for the entire interval. -/
def Covered (m : ℕ) : Prop :=
  ∃ q ∈ [37, 19, 13, 83, 3], Nat.Prime q ∧ ¬ q ∣ m ∧ Nat.Prime (ad m * q + m)

instance (m : ℕ) : Decidable (Covered m) := by
  -- Test primality using the least factor instead of all proper divisors.
  letI fast (p : ℕ) : Decidable p.Prime :=
    decidable_of_iff' _ Nat.prime_def_minFac
  unfold Covered
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem certificate : ∀ i : Fin 75, Squarefree (4 * i.val + 2) → Covered (4 * i.val + 2) := by
  decide +kernel

theorem cover {m : ℕ} (hm : m ≤ 300) (hs : Squarefree m) (he : 2 ∣ m) : Covered m := by
  have h4 : ¬ 4 ∣ m := Nat.squarefree_iff_prime_squarefree.mp hs 2 Nat.prime_two
  have h := certificate ⟨m / 4, by omega⟩
  have eqn : 4 * (m / 4) + 2 = m := by omega
  change Squarefree (4 * (m / 4) + 2) → Covered (4 * (m / 4) + 2) at h
  rw [eqn] at h
  exact h hs

end PrimeMultipliers

theorem OMA.solution : OMA.R_oeis_a351261_R1_H2_R1.H1 := by
  intro m hm hs he
  obtain ⟨q, _, hq⟩ := PrimeMultipliers.cover hm hs he
  exact ⟨q, hq⟩
