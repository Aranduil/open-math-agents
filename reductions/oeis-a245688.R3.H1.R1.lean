import OMAReductions.R_oeis_a245688_R3
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Fib.Zeckendorf
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# OEIS A245688 — Number-Theoretic Filtering on `R3.H1`

Reduces `OMA.R_oeis_a245688_R3.H1` (`n^2 + 1 = F_i * F_j * F_k`, `1 < F_i < F_j < F_k`, `i ≠ 5`)
by unconditionally enforcing the elementary quadratic-residue and 2-adic obstructions of
`n^2 + 1`:
1. `¬ 4 ∣ n^2 + 1`, so at most one of `i, j, k` is divisible by `3` (since `2 = F_3 ∣ F_m` whenever
   `3 ∣ m`) and none of `i, j, k` is divisible by `6` (since `8 = F_6 ∣ F_m`).
2. For every prime `p ≡ 3 (mod 4)`, `¬ p ∣ n^2 + 1`, so no such prime divides any of `F_i, F_j, F_k`.
   In particular, none of `i, j, k` is divisible by `4` (`3 ∣ F_4`), `10` (`11 ∣ F_10`), or
   `22` (`199 ∣ F_22`).
3. Consequently, `i` is either `3` (`F_i = 2`), odd with `7 ≤ i`, or even with `14 ≤ i` and
   `i % 12 = 2 ∨ i % 12 = 10` (since `4 ∤ i`, `6 ∤ i`, `10 ∤ i` exclude `i ∈ {4, 6, 8, 10, 12}`).

The remaining strictly smaller open cases are split into `H1` (`i = 3`), `H2` (odd `i ≥ 7`),
and `H3` (even `i ≥ 14`).
-/

open OMA.S_oeis_a245688

namespace OMA.R_oeis_a245688_R3_H1_R1

private theorem no_prime_three_mod_four_dvd_sq_add_one {n p : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) : ¬ p ∣ n ^ 2 + 1 := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hzero : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  push_cast at hzero
  have hsq : IsSquare (-1 : ZMod p) := ⟨(n : ZMod p), by
    have : (n : ZMod p) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hzero
    simpa [pow_two] using this.symm⟩
  have hiff := ZMod.exists_sq_eq_neg_one_iff (p := p)
  obtain ⟨x, hx⟩ := hsq
  have hne : p % 4 ≠ 3 := hiff.mp ⟨x, by simpa [pow_two] using hx⟩
  exact hne hp4

private theorem no_four_dvd_sq_add_one (n : ℕ) : ¬ 4 ∣ n ^ 2 + 1 := by
  intro ⟨q, hq⟩
  have hsq : (n ^ 2 + 1) % 4 = ((n % 4) * (n % 4) + 1) % 4 := by
    rw [pow_two, Nat.add_mod, Nat.mul_mod]; omega
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;> rw [h] at hsq <;> omega

private theorem no_dvd_of_fib_prime_factor {n m d p : ℕ}
    (hdvd_prod : Nat.fib m ∣ n ^ 2 + 1) (hp : p.Prime) (hp4 : p % 4 = 3)
    (hpf : p ∣ Nat.fib d) : ¬ d ∣ m := by
  intro hdm
  have hf : Nat.fib d ∣ Nat.fib m := Nat.fib_dvd d m hdm
  exact no_prime_three_mod_four_dvd_sq_add_one hp hp4 (hpf.trans (hf.trans hdvd_prod))

private theorem no_dvd_6_of_fib_dvd {n m : ℕ} (hdvd_prod : Nat.fib m ∣ n ^ 2 + 1) : ¬ 6 ∣ m := by
  intro h6
  have hf : Nat.fib 6 ∣ Nat.fib m := Nat.fib_dvd 6 m h6
  have h4 : 4 ∣ Nat.fib 6 := by decide
  exact no_four_dvd_sq_add_one n (h4.trans (hf.trans hdvd_prod))

private theorem no_two_dvd_3 {n a b : ℕ}
    (hdvd : Nat.fib a * Nat.fib b ∣ n ^ 2 + 1) : ¬ (3 ∣ a ∧ 3 ∣ b) := by
  rintro ⟨ha, hb⟩
  have hfa : 2 ∣ Nat.fib a := (show Nat.fib 3 = 2 by decide) ▸ Nat.fib_dvd 3 a ha
  have hfb : 2 ∣ Nat.fib b := (show Nat.fib 3 = 2 by decide) ▸ Nat.fib_dvd 3 b hb
  have h4 : 4 ∣ Nat.fib a * Nat.fib b := by simpa using mul_dvd_mul hfa hfb
  exact no_four_dvd_sq_add_one n (h4.trans hdvd)

private theorem index_filters {n m : ℕ} (hdvd_prod : Nat.fib m ∣ n ^ 2 + 1) :
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Nat.fib m) ∧
    m % 4 ≠ 0 ∧ m % 6 ≠ 0 ∧ m % 10 ≠ 0 ∧ m % 22 ≠ 0 := by
  refine ⟨fun p hp hp4 hpm => no_prime_three_mod_four_dvd_sq_add_one hp hp4 (hpm.trans hdvd_prod),
    ?_, ?_, ?_, ?_⟩
  · intro h
    exact no_dvd_of_fib_prime_factor hdvd_prod (by norm_num : Nat.Prime 3) (by decide)
      (by decide : 3 ∣ Nat.fib 4) (Nat.dvd_of_mod_eq_zero h)
  · intro h
    exact no_dvd_6_of_fib_dvd hdvd_prod (Nat.dvd_of_mod_eq_zero h)
  · intro h
    exact no_dvd_of_fib_prime_factor hdvd_prod (by norm_num : Nat.Prime 11) (by decide)
      (by decide : 11 ∣ Nat.fib 10) (Nat.dvd_of_mod_eq_zero h)
  · intro h
    exact no_dvd_of_fib_prime_factor hdvd_prod (by norm_num : Nat.Prime 199) (by decide)
      (by decide : 199 ∣ Nat.fib 22) (Nat.dvd_of_mod_eq_zero h)

private theorem three_le_of_one_lt_fib {i : ℕ} (hi : 1 < Nat.fib i) : 3 ≤ i := by
  by_contra! h
  have hf := Nat.fib_mono (Nat.lt_succ_iff.mp h)
  have h2 : Nat.fib 2 = 1 := by decide
  omega

/-- Filtered `R3.H1` with smallest index `i = 3` (`F_3 = 2`), so `3 ∤ j` and `3 ∤ k`. -/
def H1 : Prop :=
  ∀ n j k : ℕ, 0 < n → 2 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 2 * Nat.fib j * Nat.fib k →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Nat.fib j ∧ ¬ p ∣ Nat.fib k) →
    j % 3 ≠ 0 → k % 3 ≠ 0 →
    j % 4 ≠ 0 → j % 10 ≠ 0 → j % 22 ≠ 0 →
    k % 4 ≠ 0 → k % 10 ≠ 0 → k % 22 ≠ 0 →
    n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

/-- Filtered `R3.H1` with odd smallest index `i ≥ 7`. -/
def H2 : Prop :=
  ∀ n i j k : ℕ, 0 < n → 7 ≤ i → i % 2 = 1 →
    Nat.fib i < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = Nat.fib i * Nat.fib j * Nat.fib k →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Nat.fib i ∧ ¬ p ∣ Nat.fib j ∧ ¬ p ∣ Nat.fib k) →
    ¬ (3 ∣ i ∧ 3 ∣ j) → ¬ (3 ∣ i ∧ 3 ∣ k) → ¬ (3 ∣ j ∧ 3 ∣ k) →
    i % 6 ≠ 0 → j % 4 ≠ 0 → j % 6 ≠ 0 → j % 10 ≠ 0 → j % 22 ≠ 0 →
    k % 4 ≠ 0 → k % 6 ≠ 0 → k % 10 ≠ 0 → k % 22 ≠ 0 →
    n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

/-- Filtered `R3.H1` with even smallest index `i ≥ 14` (`i % 12 = 2 ∨ i % 12 = 10`). -/
def H3 : Prop :=
  ∀ n i j k : ℕ, 0 < n → 14 ≤ i → (i % 12 = 2 ∨ i % 12 = 10) →
    i % 10 ≠ 0 → i % 22 ≠ 0 →
    Nat.fib i < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = Nat.fib i * Nat.fib j * Nat.fib k →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Nat.fib i ∧ ¬ p ∣ Nat.fib j ∧ ¬ p ∣ Nat.fib k) →
    ¬ (3 ∣ j ∧ 3 ∣ k) →
    j % 4 ≠ 0 → j % 6 ≠ 0 → j % 10 ≠ 0 → j % 22 ≠ 0 →
    k % 4 ≠ 0 → k % 6 ≠ 0 → k % 10 ≠ 0 → k % 22 ≠ 0 →
    n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a245688_R3.H1 := by
  intro h1 h2 h3 n i j k hn hi hij hjk hprod h5 h99 h15075
  have hdi : Nat.fib i ∣ n ^ 2 + 1 := ⟨Nat.fib j * Nat.fib k, by rw [hprod]; ring⟩
  have hdj : Nat.fib j ∣ n ^ 2 + 1 := ⟨Nat.fib i * Nat.fib k, by rw [hprod]; ring⟩
  have hdk : Nat.fib k ∣ n ^ 2 + 1 := ⟨Nat.fib i * Nat.fib j, by rw [hprod]; ring⟩
  have hfi := index_filters hdi
  have hfj := index_filters hdj
  have hfk := index_filters hdk
  have h3ij : ¬ (3 ∣ i ∧ 3 ∣ j) := no_two_dvd_3 ⟨Nat.fib k, by rw [hprod]⟩
  have h3ik : ¬ (3 ∣ i ∧ 3 ∣ k) := no_two_dvd_3 ⟨Nat.fib j, by rw [hprod]; ring⟩
  have h3jk : ¬ (3 ∣ j ∧ 3 ∣ k) := no_two_dvd_3 ⟨Nat.fib i, by rw [hprod]; ring⟩
  have hi3 : 3 ≤ i := three_le_of_one_lt_fib hi
  by_cases hi_eq3 : i = 3
  · subst i
    have hF3 : Nat.fib 3 = 2 := by decide
    rw [hF3] at hij hprod
    exact h1 n j k hn hij hjk hprod
      (fun p hp hp4 => ⟨hfj.1 p hp hp4, hfk.1 p hp hp4⟩)
      (fun hj3 => h3ij ⟨dvd_refl 3, Nat.dvd_of_mod_eq_zero hj3⟩)
      (fun hk3 => h3ik ⟨dvd_refl 3, Nat.dvd_of_mod_eq_zero hk3⟩)
      hfj.2.1 hfj.2.2.2.1 hfj.2.2.2.2
      hfk.2.1 hfk.2.2.2.1 hfk.2.2.2.2
      h99 h15075
  · have hi7 : 7 ≤ i := by omega
    by_cases hpar : i % 2 = 1
    · exact h2 n i j k hn hi7 hpar hij hjk hprod
        (fun p hp hp4 => ⟨hfi.1 p hp hp4, hfj.1 p hp hp4, hfk.1 p hp hp4⟩)
        h3ij h3ik h3jk
        hfi.2.2.1 hfj.2.1 hfj.2.2.1 hfj.2.2.2.1 hfj.2.2.2.2
        hfk.2.1 hfk.2.2.1 hfk.2.2.2.1 hfk.2.2.2.2
        h99 h15075
    · have hi14 : 14 ≤ i := by omega
      have hi12 : i % 12 = 2 ∨ i % 12 = 10 := by omega
      exact h3 n i j k hn hi14 hi12 hfi.2.2.2.1 hfi.2.2.2.2 hij hjk hprod
        (fun p hp hp4 => ⟨hfi.1 p hp hp4, hfj.1 p hp hp4, hfk.1 p hp hp4⟩)
        h3jk
        hfj.2.1 hfj.2.2.1 hfj.2.2.2.1 hfj.2.2.2.2
        hfk.2.1 hfk.2.2.1 hfk.2.2.2.1 hfk.2.2.2.2
        h99 h15075

end OMA.R_oeis_a245688_R3_H1_R1
