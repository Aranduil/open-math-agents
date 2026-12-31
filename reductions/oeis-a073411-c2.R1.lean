import OMAStatements.S_oeis_a073411_c2
import Mathlib

/-!
# Reduction oeis-a073411-c2.R1 of the conjecture in A073411

For distinct odd primes `p < q`, `x = p q` is an odd semiprime with `x - φ(x) - 1 = p + q - 2`
(`key`); `k = 2, 4` come from `x = 9, 25`. Split at `k = 1000`. `H1` is the finite range
`0 < k ≤ 1000`; it is proved below as `H1_holds`: for each even `6 ≤ k ≤ 1000` the kernel finds
odd primes `p < k + 2 - p` (trial division by `d < 32` decides primality below `1024`). `H2` is
the open tail `1000 < k`.
-/

namespace OMA.R_oeis_a073411_c2_R1

open OMA.S_oeis_a073411_c2

theorem key {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hp2 : p % 2 = 1)
    (hq2 : q % 2 = 1) :
    IsOddSemiprime (p * q) ∧ p * q - Nat.totient (p * q) - 1 = p + q - 2 := by
  refine ⟨⟨Nat.odd_mul.mpr ⟨Nat.odd_iff.mpr hp2, Nat.odd_iff.mpr hq2⟩, p, q, hp, hq, rfl⟩, ?_⟩
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (by omega)
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
  have h : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
  simp only [Nat.add_sub_cancel]
  rw [h]
  omega

theorem prime_iff_trial {x : ℕ} (hx : x < 1024) :
    Nat.Prime x ↔ (2 ≤ x ∧ ∀ d < 32, d ≤ 1 ∨ x < d * d ∨ x % d ≠ 0) := by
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
    have hlt : x.minFac < 32 := by nlinarith
    rcases h x.minFac hlt with e | e | e
    · omega
    · nlinarith
    · exact e (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
theorem table : ∀ k < 1001, k ≤ 4 ∨ k % 2 = 1 ∨ ∃ p < 1001, p % 2 = 1 ∧ p < k + 2 - p ∧
    (2 ≤ p ∧ ∀ d < 32, d ≤ 1 ∨ p < d * d ∨ p % d ≠ 0) ∧
    (k + 2 - p) % 2 = 1 ∧
    (2 ≤ k + 2 - p ∧ ∀ d < 32, d ≤ 1 ∨ k + 2 - p < d * d ∨ (k + 2 - p) % d ≠ 0) := by
  decide +kernel

/-- The finite range `0 < k ≤ 1000`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → Even k → k ≤ 1000 →
    ∃ x : ℕ, IsOddSemiprime x ∧ x - Nat.totient x - 1 = k

/-- The open tail `1000 < k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1000 < k → Even k → ∃ x : ℕ, IsOddSemiprime x ∧ x - Nat.totient x - 1 = k

theorem H1_holds : H1 := by
  intro k hk he h1000
  have he2 := Nat.even_iff.mp he
  rcases table k (by omega) with h | h | ⟨p, -, hp2, hpq, hp, hq2, hq⟩
  · rcases (by omega : k = 2 ∨ k = 4) with rfl | rfl
    · exact ⟨9, ⟨by decide, 3, 3, by norm_num, by norm_num, rfl⟩, by decide⟩
    · exact ⟨25, ⟨by decide, 5, 5, by norm_num, by norm_num, rfl⟩, by decide⟩
  · omega
  · obtain ⟨h1, h2⟩ := key ((prime_iff_trial (by omega)).mpr hp)
      ((prime_iff_trial (by omega)).mpr hq) hpq hp2 hq2
    exact ⟨p * (k + 2 - p), h1, by rw [h2]; omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073411_c2.main := by
  intro h1 h2 k hk he
  by_cases h : k ≤ 1000
  · exact h1 k hk he h
  · exact h2 k (by omega) he

end OMA.R_oeis_a073411_c2_R1
