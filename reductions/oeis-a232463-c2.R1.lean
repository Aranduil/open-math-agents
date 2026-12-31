import OMAStatements.S_oeis_a232463_c2
import Mathlib

/-!
# Reduction oeis-a232463-c2.R1 of Sun's conjectures for A232463

The first claim is split at `n = 300`. `H1` is its finite range `3 < n ≤ 300`; it is proved below
as `H1_holds`: for each such `n` the kernel finds an odd prime `q < 102` with
`p = n + π(q) - q` an odd prime (trial division by `d < 18` decides primality below `324`; the
largest least `q` needed is `101`). `H2` is the open tail `300 < n` of the first claim and `H3` is
the second claim, unchanged.
-/

namespace OMA.R_oeis_a232463_c2_R1

open OMA.S_oeis_a232463_c2

/-- The first claim for `3 < n ≤ 300`. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 300 → ∃ v, Represents n v

/-- The first claim for `300 < n`. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → ∃ v, Represents n v

/-- The second claim. -/
def H3 : Prop :=
  ∀ n : ℕ, 0 < n → (∃! v, Represents n v) →
    n ∈ ({4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 28, 35} : Finset ℕ)

theorem prime_iff_trial {x : ℕ} (hx : x < 324) :
    Nat.Prime x ↔ (2 ≤ x ∧ ∀ d < 18, d ≤ 1 ∨ x < d * d ∨ x % d ≠ 0) := by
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
    have hlt : x.minFac < 18 := by nlinarith
    rcases h x.minFac hlt with e | e | e
    · omega
    · nlinarith
    · exact e (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
theorem table : ∀ n < 301, n ≤ 3 ∨ ∃ q < 102, q ≤ n ∧ q ≠ 2 ∧
    (2 ≤ q ∧ ∀ d < 18, d ≤ 1 ∨ q < d * d ∨ q % d ≠ 0) ∧
    Nat.primeCounting q ≤ q ∧ n + Nat.primeCounting q - q ≠ 2 ∧
    (2 ≤ n + Nat.primeCounting q - q ∧ ∀ d < 18, d ≤ 1 ∨ n + Nat.primeCounting q - q < d * d ∨
      (n + Nat.primeCounting q - q) % d ≠ 0) := by
  decide +kernel

theorem H1_holds : H1 := by
  intro n h3 h300
  rcases table n (by omega) with h | ⟨q, -, hqn, hq2, hq, hpi, hp2, hp⟩
  · omega
  · exact ⟨(n + Nat.primeCounting q - q, q), (prime_iff_trial (by omega)).mpr hp,
      (prime_iff_trial (by omega)).mpr hq, hp2, hq2, by omega, hqn, by omega⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a232463_c2.main := by
  intro h1 h2 h3
  refine ⟨fun n hn => ?_, h3⟩
  by_cases h : n ≤ 300
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a232463_c2_R1
