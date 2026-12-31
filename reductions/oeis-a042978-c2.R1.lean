import OMAStatements.S_oeis_a042978_c2
import Mathlib

/-!
# Reduction oeis-a042978-c2.R1: completeness of the Stern prime list

Split at `p = 1500`. `H1` says that below `1500` the Stern primes are exactly the eight listed
ones; it is proved below as `H1_holds` by a kernel table (trial division by `d < 39` decides
primality below `1521`, and `q = p - 2 b^2` forces `b < 28`). `H2` is the open statement that no
prime above `1500` is a Stern prime.
-/

namespace OMA.R_oeis_a042978_c2_R1

open OMA.S_oeis_a042978_c2

/-- Below `1500` the Stern primes are exactly the listed ones. -/
def H1 : Prop :=
  ∀ p : ℕ, p ≤ 1500 → (isSternPrime p ↔
    (p = 2 ∨ p = 3 ∨ p = 17 ∨ p = 137 ∨ p = 227 ∨ p = 977 ∨ p = 1187 ∨ p = 1493))

/-- No prime above `1500` is a Stern prime. -/
def H2 : Prop := ∀ p : ℕ, 1500 < p → ¬ isSternPrime p

theorem prime_iff_trial {x : ℕ} (hx : x < 1521) :
    Nat.Prime x ↔ (2 ≤ x ∧ ∀ d < 39, d ≤ 1 ∨ x < d * d ∨ x % d ≠ 0) := by
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d _ => ?_⟩
    by_contra! h
    obtain ⟨h1, h2, h3⟩ := h
    have hdvd : d ∣ x := Nat.dvd_of_mod_eq_zero h3
    rcases hp.eq_one_or_self_of_dvd d hdvd with e | e
    · omega
    · subst e
      nlinarith
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm2 : 2 ≤ x.minFac := (Nat.minFac_prime (by omega)).two_le
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hp
    have hlt : x.minFac < 39 := by nlinarith
    rcases h x.minFac hlt with e | e | e
    · omega
    · nlinarith
    · exact e (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
theorem table : ∀ p < 1501,
    ((p = 2 ∨ p = 3 ∨ p = 17 ∨ p = 137 ∨ p = 227 ∨ p = 977 ∨ p = 1187 ∨ p = 1493) ↔
      ((2 ≤ p ∧ ∀ d < 39, d ≤ 1 ∨ p < d * d ∨ p % d ≠ 0) ∧
        ∀ b < 28, b = 0 ∨ p ≤ 2 * b ^ 2 ∨
          ¬ (2 ≤ p - 2 * b ^ 2 ∧ ∀ d < 39, d ≤ 1 ∨ p - 2 * b ^ 2 < d * d ∨
            (p - 2 * b ^ 2) % d ≠ 0))) := by
  decide +kernel

theorem H1_holds : H1 := by
  intro p hp
  rw [table p (by omega), isSternPrime, prime_iff_trial (by omega)]
  constructor
  · rintro ⟨hpt, hno⟩
    refine ⟨hpt, fun b _ => ?_⟩
    by_cases hb : b = 0
    · exact Or.inl hb
    by_cases hlt : p ≤ 2 * b ^ 2
    · exact Or.inr (Or.inl hlt)
    refine Or.inr (Or.inr fun hq => hno ⟨p - 2 * b ^ 2, b, ?_, by omega, by omega⟩)
    exact (prime_iff_trial (by omega)).mpr hq
  · rintro ⟨hpt, hno⟩
    refine ⟨hpt, ?_⟩
    rintro ⟨q, b, hq, hb, rfl⟩
    have hq2 := hq.two_le
    have hb28 : b < 28 := by nlinarith
    rcases hno b hb28 with h0 | hle | hn
    · omega
    · omega
    · apply hn
      rw [show q + 2 * b ^ 2 - 2 * b ^ 2 = q by omega]
      exact (prime_iff_trial (by omega)).mp hq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a042978_c2.main := by
  intro h1 h2
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases hp : p ≤ 1500
  · exact h1 p hp
  · constructor
    · intro hs
      exact absurd hs (h2 p (by omega))
    · intro h
      omega

end OMA.R_oeis_a042978_c2_R1
