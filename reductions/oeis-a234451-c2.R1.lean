import OMAStatements.S_oeis_a234451_c2
import Mathlib

/-!
# Reduction oeis-a234451-c2.R1 of Sun's conjectures for A234451

Both claims are split at `n = 100`. `H1` and `H3` are the finite ranges; they are proved below as
`H1_holds` and `H3_holds`: for each such `n` the kernel finds `0 < k < n` with
`6 ∣ 3 φ(k) + φ(n - k)` and `2 ^ e + 3`, resp. `2 ^ e - 3`, prime below `4225` for
`e = (3 φ(k) + φ(n - k)) / 6` (trial division by `d < 65`). `H2` and `H4` are the open tails.
-/

namespace OMA.R_oeis_a234451_c2_R1

/-- The first claim for `9 < n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n ≤ 100 → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
    3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

/-- The first claim for `100 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
    3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e + 3).Prime

/-- The second claim for `13 < n ≤ 100`. -/
def H3 : Prop :=
  ∀ n : ℕ, 13 < n → n ≤ 100 → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
    3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e - 3).Prime

/-- The second claim for `100 < n`. -/
def H4 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ k m e : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
    3 * Nat.totient k + Nat.totient m = 6 * e ∧ (2 ^ e - 3).Prime

theorem prime_iff_trial {x : ℕ} (hx : x < 4225) :
    Nat.Prime x ↔ (2 ≤ x ∧ ∀ d < 65, d ≤ 1 ∨ x < d * d ∨ x % d ≠ 0) := by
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
    have hlt : x.minFac < 65 := by nlinarith
    rcases h x.minFac hlt with e | e | e
    · omega
    · nlinarith
    · exact e (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
theorem table1 : ∀ n < 101, n ≤ 9 ∨ ∃ k < 100, 0 < k ∧ k < n ∧
    (3 * Nat.totient k + Nat.totient (n - k)) % 6 = 0 ∧
    2 ^ ((3 * Nat.totient k + Nat.totient (n - k)) / 6) + 3 < 4225 ∧
    (2 ≤ 2 ^ ((3 * Nat.totient k + Nat.totient (n - k)) / 6) + 3 ∧ ∀ d < 65, d ≤ 1 ∨
      2 ^ ((3 * Nat.totient k + Nat.totient (n - k)) / 6) + 3 < d * d ∨
      (2 ^ ((3 * Nat.totient k + Nat.totient (n - k)) / 6) + 3) % d ≠ 0) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
theorem table3 : ∀ n < 101, n ≤ 13 ∨ ∃ k < 100, 0 < k ∧ k < n ∧
    (3 * Nat.totient k + Nat.totient (n - k)) % 6 = 0 ∧
    2 ^ ((3 * Nat.totient k + Nat.totient (n - k)) / 6) - 3 < 4225 ∧
    (2 ≤ 2 ^ ((3 * Nat.totient k + Nat.totient (n - k)) / 6) - 3 ∧ ∀ d < 65, d ≤ 1 ∨
      2 ^ ((3 * Nat.totient k + Nat.totient (n - k)) / 6) - 3 < d * d ∨
      (2 ^ ((3 * Nat.totient k + Nat.totient (n - k)) / 6) - 3) % d ≠ 0) := by
  decide +kernel

theorem H1_holds : H1 := by
  intro n hn h100
  rcases table1 n (by omega) with h | ⟨k, -, hk0, hkn, h6, hlt, hp⟩
  · omega
  · exact ⟨k, n - k, (3 * Nat.totient k + Nat.totient (n - k)) / 6, hk0,
      by omega, by omega, by omega, (prime_iff_trial hlt).mpr hp⟩

theorem H3_holds : H3 := by
  intro n hn h100
  rcases table3 n (by omega) with h | ⟨k, -, hk0, hkn, h6, hlt, hp⟩
  · omega
  · exact ⟨k, n - k, (3 * Nat.totient k + Nat.totient (n - k)) / 6, hk0,
      by omega, by omega, by omega, (prime_iff_trial hlt).mpr hp⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a234451_c2.main := by
  intro h1 h2 h3 h4
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · by_cases h : n ≤ 100
    · exact h1 n hn h
    · exact h2 n (by omega)
  · by_cases h : n ≤ 100
    · exact h3 n hn h
    · exact h4 n (by omega)

end OMA.R_oeis_a234451_c2_R1
