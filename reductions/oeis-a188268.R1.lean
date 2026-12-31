import OMAStatements.S_oeis_a188268
import Mathlib

/-!
# Reduction oeis-a188268.R1 of Goldbach's conjecture (A188268)

Split at `n = 2000`. `H1` is the finite range `2 < n ≤ 2000`; it is proved below as `H1_holds`:
for every even `n` in range the kernel finds a prime `p < 74` with `n - p` prime (the largest
least `p` needed is `73`). Primality of numbers below `2025 = 45 ^ 2` is certified by trial
division by every `d < 45` (`tp_sound`). `H2` is the open tail `2000 < n`.
-/

namespace OMA.R_oeis_a188268_R1

/-- The finite range `2 < n ≤ 2000`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 2 < n → n ≤ 2000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

/-- The open tail `2000 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 2000 < n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

/-- Trial division by every `d < 45` certifies primality below `2025`. -/
theorem tp_sound {x : ℕ} (hx : x < 2025) (h2 : 2 ≤ x)
    (hd : ∀ d < 45, d < 2 ∨ x % d ≠ 0 ∨ x = d) : Nat.Prime x := by
  by_contra hp
  have hm := Nat.minFac_sq_le_self (by omega : 0 < x) hp
  have hmp := Nat.minFac_prime (by omega : x ≠ 1)
  have hge := hmp.two_le
  have hlt : Nat.minFac x < 45 := by nlinarith
  rcases hd _ hlt with h1 | h1 | h1
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))
  · exact hp (h1 ▸ hmp)

theorem table : ∀ n < 2001, n % 2 = 1 ∨ n ≤ 2 ∨
    ∃ p < 74, 2 ≤ p ∧ p + 2 ≤ n ∧ (∀ d < 45, d < 2 ∨ p % d ≠ 0 ∨ p = d) ∧
      (∀ d < 45, d < 2 ∨ (n - p) % d ≠ 0 ∨ n - p = d) := by
  decide +kernel

theorem H1_holds : H1 := by
  intro n hev h2 hle
  rcases table n (by omega) with ho | hs | ⟨p, hp74, hp2, hpn, hp, hq⟩
  · rcases hev with ⟨k, hk⟩
    omega
  · omega
  · exact ⟨p, n - p, tp_sound (by omega) hp2 hp, tp_sound (by omega) (by omega) hq, by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a188268.main := by
  intro h1 h2 n hev h2n
  by_cases h : n ≤ 2000
  · exact h1 n hev h2n h
  · exact h2 n hev (by omega)

end OMA.R_oeis_a188268_R1
