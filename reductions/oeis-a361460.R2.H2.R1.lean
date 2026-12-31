import OMAReductions.R_oeis_a361460_R2

-- Reduction oeis-a361460.R2.H2.R1 of step oeis-a361460.R2.H2
-- Credit: @Deathtr0yer

/-!
# Decoupling the higher prime-power checkpoints from A135504

For `p = 2`, every odd index step `n = 2j + 2` contributes a factor of `2` to
`x (n + 1)` because `b n ∣ n + 1` is odd, so `2 ^ k ∣ x (2k + 1) ∣ x (2^(k+1) - 1)`
holds unconditionally for all `k ≥ 2`.

For every prime `q ≥ 5`, `x (q - 2)` is even (`q - 2 ≥ 3` and `x 3 = 6`), so no
earlier multiplier `1 + b i` can be divisible by `q`; hence `b (q - 1) = q` and
`x q = x (q - 1) * (q + 1)` unconditionally. Consequently, for odd primes `p ≥ 3`,
the checkpoint implication `p ∣ x (p^2 - 1) → ∀ k ≥ 2, p^k ∣ x (p^(k+1) - 1)`
follows by induction from the existence of a prime `q ≡ -1 (mod p)` in each
interval `(p^s, p^(s+1))` for `s ≥ 2`, split here into `s = 2`, `s = 3`, and `s ≥ 4`.
-/

namespace OMA.R_oeis_a361460_R2_H2_R1

open OMA.S_oeis_a361460
open OMA.R_oeis_a361460_R2 (x_step x_dvd_later b_eq b_dvd b_mul_gcd source_factor)

private theorem two_dvd_x {n : ℕ} (hn : 3 ≤ n) : 2 ∣ x n := by
  have hx3 : x 3 = 6 := by decide
  have h3 : 2 ∣ x 3 := ⟨3, by rw [hx3]⟩
  exact h3.trans (x_dvd_later (by omega) hn)

private theorem odd_step_even (j : ℕ) : 2 ^ (j + 1) ∣ x (2 * j + 3) := by
  induction j with
  | zero =>
    simpa using two_dvd_x (n := 3) (by omega)
  | succ j ih =>
    have hodd : ¬ 2 ∣ b (2 * j + 4) := by
      intro hd
      have h := hd.trans (b_dvd (2 * j + 4) (by omega))
      omega
    have hadd : 2 ∣ 1 + b (2 * j + 4) := by omega
    have hstep : x (2 * (j + 1) + 3) = x (2 * j + 4) * (1 + b (2 * j + 4)) := by
      have hs := x_step (2 * j + 4) (by omega)
      rw [show 2 * j + 4 + 1 = 2 * (j + 1) + 3 by omega] at hs
      exact hs
    rw [hstep, pow_succ]
    exact Nat.mul_dvd_mul (ih.trans (x_dvd_later (by omega) (by omega))) hadd

private theorem lin_le_pow (k : ℕ) (hk : 2 ≤ k) : 2 * k + 1 ≤ 2 ^ (k + 1) - 1 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ]
    omega

private theorem two_case (k : ℕ) (hk : 2 ≤ k) : 2 ^ k ∣ x (2 ^ (k + 1) - 1) := by
  have h := odd_step_even (k - 1)
  rw [show k - 1 + 1 = k by omega, show 2 * (k - 1) + 3 = 2 * k + 1 by omega] at h
  exact h.trans (x_dvd_later (by omega) (lin_le_pow k hk))

private theorem prime_step_mul {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    x q = x (q - 1) * (q + 1) := by
  have hndvd : ¬ q ∣ x (q - 1) := by
    intro hd
    obtain ⟨i, hi, hiq, hdiv⟩ := source_factor hq hd
    have hble : b i ≤ i + 1 := Nat.le_of_dvd (by omega) (b_dvd i hi)
    have hqle : q ≤ 1 + b i := Nat.le_of_dvd (by omega) hdiv
    have hbi : b i = q - 1 := by omega
    have hieq : i = q - 2 := by omega
    subst i
    have h2x : 2 ∣ x (q - 2) := two_dvd_x (by omega)
    have h2q : 2 ∣ q - 2 + 1 := by
      rcases hq.eq_two_or_odd with h2 | hodd <;> omega
    have h2g : 2 ∣ Nat.gcd (x (q - 2)) (q - 2 + 1) := Nat.dvd_gcd h2x h2q
    have hg2 : 2 ≤ Nat.gcd (x (q - 2)) (q - 2 + 1) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) h2g
    have hmul := b_mul_gcd (q - 2) (by omega)
    rw [hbi] at hmul
    have hle : (q - 1) * 2 ≤ (q - 1) * Nat.gcd (x (q - 2)) (q - 2 + 1) :=
      Nat.mul_le_mul_left _ hg2
    omega
  have hcop : Nat.Coprime q (x (q - 1)) := hq.coprime_iff_not_dvd.mpr hndvd
  have hb : b (q - 1) = q := by
    rw [b_eq (q - 1) (by omega), Nat.sub_add_cancel (by omega), Nat.gcd_comm, hcop.gcd_eq_one,
      Nat.div_one]
  have hx := x_step (q - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega), hb, add_comm 1 q] at hx
  exact hx

/-- Every odd prime `p` has a prime `q ≡ -1 (mod p)` in `(p^2, p^3)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → ∃ q : ℕ, q.Prime ∧ p ^ 2 < q ∧ q < p ^ 3 ∧ p ∣ q + 1

/-- Every odd prime `p` has a prime `q ≡ -1 (mod p)` in `(p^3, p^4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → ∃ q : ℕ, q.Prime ∧ p ^ 3 < q ∧ q < p ^ 4 ∧ p ∣ q + 1

/-- Every odd prime `p` and exponent `s ≥ 4` has a prime `q ≡ -1 (mod p)` in `(p^s, p^(s+1))`. -/
def H3 : Prop :=
  ∀ p s : ℕ, p.Prime → 3 ≤ p → 4 ≤ s → ∃ q : ℕ, q.Prime ∧ p ^ s < q ∧ q < p ^ (s + 1) ∧ p ∣ q + 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a361460_R2.H2 := by
  intro h1 h2 h3 p k hp hk hsq
  by_cases hp2 : p = 2
  · subst p
    exact two_case k hk
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hall : ∀ s : ℕ, 2 ≤ s → ∃ q : ℕ, q.Prime ∧ p ^ s < q ∧ q < p ^ (s + 1) ∧ p ∣ q + 1 := by
    intro s hs
    by_cases hs2 : s = 2
    · subst s
      exact h1 p hp hp3
    by_cases hs3 : s = 3
    · subst s
      exact h2 p hp hp3
    exact h3 p s hp hp3 (by omega)
  have hstep : ∀ m : ℕ, 1 ≤ m → p ^ m ∣ x (p ^ (m + 1) - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simpa using hsq
    | succ m hm ih =>
      have hs : 2 ≤ m + 1 := by omega
      obtain ⟨q, hq, hlo, hhi, hd⟩ := hall (m + 1) hs
      have hps : 9 ≤ p ^ (m + 1) :=
        calc
          9 = 3 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
          _ ≤ p ^ (m + 1) := Nat.pow_le_pow_right (by omega) hs
      have hq5 : 5 ≤ q := by omega
      have hx : p ^ (m + 1) ∣ x q := by
        rw [prime_step_mul hq hq5, pow_succ]
        exact Nat.mul_dvd_mul (ih.trans (x_dvd_later (by omega) (by omega))) hd
      exact hx.trans (x_dvd_later (by omega) (by omega))
  exact hstep k (by omega)

end OMA.R_oeis_a361460_R2_H2_R1
