import OMAStatements.S_oeis_a071681
import Mathlib

/-!
# Reduction oeis-a071681.R1

The claim is that every prime `p ≥ 5` is the arithmetic mean of two other primes, that is there is
a prime `q < p` with `2 * p - q` prime. `H1` covers the primes `p < 1000`. It is proved below as
`H1_holds`: the kernel finds a witness `q` for each such prime by trial division. `H2` is the open
tail `p ≥ 1000`.
-/

namespace OMA.R_oeis_a071681_R1

/-- The finite range of primes `5 ≤ p < 1000`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p < 1000 →
  ∃ q : ℕ, q < p ∧ q.Prime ∧ (2 * p - q).Prime

/-- The tail of primes `p ≥ 1000`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 1000 ≤ p →
  ∃ q : ℕ, q < p ∧ q.Prime ∧ (2 * p - q).Prime

/-- The kernel witness table, phrased with `Nat.minFac`. -/
lemma table : ∀ p < 1000, 5 ≤ p → p.minFac = p →
    ∃ q < p, 2 ≤ q ∧ q.minFac = q ∧ (2 * p - q).minFac = 2 * p - q := by
  set_option maxRecDepth 100000 in decide +kernel

theorem H1_holds : H1 := by
  intro p hp h5 hlt
  obtain ⟨q, hq, h2, hqm, hrm⟩ := table p hlt h5 hp.minFac_eq
  refine ⟨q, hq, Nat.prime_def_minFac.mpr ⟨h2, hqm⟩, Nat.prime_def_minFac.mpr ⟨by omega, hrm⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071681.main := by
  intro h1 h2 n hn
  have hp : (OMA.S_oeis_a071681.prime n).Prime := Nat.prime_nth_prime (n - 1)
  have hge : n - 1 + 2 ≤ OMA.S_oeis_a071681.prime n := Nat.add_two_le_nth_prime (n - 1)
  have h5 : 5 ≤ OMA.S_oeis_a071681.prime n := by
    rcases Nat.lt_or_ge (OMA.S_oeis_a071681.prime n) 5 with h | h
    · have h4 : OMA.S_oeis_a071681.prime n = 4 := by omega
      rw [h4] at hp
      exact absurd hp (by decide)
    · exact h
  obtain ⟨q, hq, hqp, hrp⟩ : ∃ q : ℕ, q < OMA.S_oeis_a071681.prime n ∧ q.Prime ∧
      (2 * OMA.S_oeis_a071681.prime n - q).Prime := by
    rcases Nat.lt_or_ge (OMA.S_oeis_a071681.prime n) 1000 with h | h
    · exact h1 _ hp h5 h
    · exact h2 _ hp h
  unfold OMA.S_oeis_a071681.a
  apply Finset.card_pos.mpr
  exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hqp, hrp⟩⟩

end OMA.R_oeis_a071681_R1
