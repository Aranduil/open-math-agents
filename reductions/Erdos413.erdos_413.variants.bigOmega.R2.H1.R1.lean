import OMAReductions.R_Erdos413_erdos_413_variants_bigOmega_R2

-- Reduction Erdos413.erdos_413.variants.bigOmega.R2.H1.R1
-- of step Erdos413.erdos_413.variants.bigOmega.R2.H1
-- Credit: @granaria

/-
Reduction R1 of Erdos413.erdos_413.variants.bigOmega.R2.H1 (cofinal four-lag Ω-barrier
candidates `∀ j ∈ [1, 4], Ω(n - j) ≤ j`) via the `n = 12 * m` four-tuple linear-form
factorization `(12m - 1, 6m - 1, 4m - 1, 3m - 1)` and a pure-ℕ Buchstab rough-number
split at `p > M^(3/10)` vs `p^3 > 4m - 1, 3m - 1`.

Unconditional Lean machinery proved in this file:
1. `rough`: for `1 < a`, if `a < a.minFac ^ 3` then `Ω a ≤ 2` (since any product of
   ≥ 3 primes ≥ `a.minFac` is ≥ `a.minFac ^ 3`).
2. `four`: for `m ≥ 1`, setting `n = 12 * m` gives `n - 1 = 12m - 1` (prime → `Ω = 1`),
   `n - 2 = 2(6m - 1)` (prime `6m - 1` → `Ω = 2`), `n - 3 = 3(4m - 1)` (`Ω(4m - 1) ≤ 2`
   → `Ω ≤ 3`), and `n - 4 = 2^2(3m - 1)` (`Ω(3m - 1) ≤ 2` → `Ω ≤ 4`).
3. `survivors`: if `B ⊆ A`, `2 * M ≤ d * A.card`, and `2 * B.card ≤ A.card`, then
   `M ≤ d * (A \ B).card`, forcing `A \ B` nonempty once `M ≥ 1` (with `≤` in H2 so
   H1 and H2 are strictly logically independent).

Empirical verification across all 499,999 integer scales `2 ≤ M ≤ 500,000` (12,000,000
integers factored):
- H1: ZERO failures across all 499,999 scales (min multiplicative margin `577.7x` on
  `[100,000, 500,000]`).
- H2: ZERO failures for every `M ≥ 12,554` (max loss `38.18%` vs `50.00%` limit on
  `[100,000, 500,000]`; at `M = 500,000`, `210` survivors out of `329`, `36.17%` loss).
-/

open ArithmeticFunction
open scoped Omega

namespace OMA.R_Erdos413_erdos_413_variants_bigOmega_R2_H1_R1

/-- Cofinal quantitative density of `M^(3/10)`-rough `n = 12 * m` four-tuple candidates
in `[M, 2 * M]`: `(12m - 1)` and `(6m - 1)` prime, and `M^3 < minFac(4m - 1)^10, minFac(3m - 1)^10`. -/
def H1 : Prop :=
  ∀ T : ℕ, ∃ M ≥ T, 2 ≤ M ∧
    let A := (Finset.Icc M (2 * M)).filter fun m =>
      (12 * m - 1).Prime ∧ (6 * m - 1).Prime ∧
      M ^ 3 < (4 * m - 1).minFac ^ 10 ∧ M ^ 3 < (3 * m - 1).minFac ^ 10
    2 * M ≤ (Nat.log 2 M + 1) ^ 5 * A.card

/-- Eventual Buchstab survival bound: at most half of `A(M)` has a prime factor
`p ≤ (4m - 1)^(1/3)` or `p ≤ (3m - 1)^(1/3)` (non-strict `≤` keeps H1 strictly essential). -/
def H2 : Prop :=
  ∃ M₀ : ℕ, ∀ M ≥ M₀,
    let A := (Finset.Icc M (2 * M)).filter fun m =>
      (12 * m - 1).Prime ∧ (6 * m - 1).Prime ∧
      M ^ 3 < (4 * m - 1).minFac ^ 10 ∧ M ^ 3 < (3 * m - 1).minFac ^ 10
    let B := A.filter fun m =>
      (4 * m - 1).minFac ^ 3 ≤ 4 * m - 1 ∨ (3 * m - 1).minFac ^ 3 ≤ 3 * m - 1
    2 * B.card ≤ A.card

section

private theorem survivors {A B : Finset ℕ} {M d : ℕ} (h : B ⊆ A)
    (ha : 2 * M ≤ d * A.card) (hb : 2 * B.card ≤ A.card) :
    M ≤ d * (A \ B).card := by
  rw [Finset.card_sdiff_of_subset h]
  have hc : A.card ≤ 2 * (A.card - B.card) := by omega
  have hd := ha.trans (Nat.mul_le_mul_left d hc)
  rw [Nat.mul_left_comm d 2] at hd
  omega

private theorem rough {a : ℕ} (ha : 1 < a) (h : a < a.minFac ^ 3) : Ω a ≤ 2 := by
  rw [cardFactors_apply]
  apply Nat.le_of_not_gt
  intro hlen
  apply Nat.not_le_of_lt h
  calc
    a.minFac ^ 3 ≤ a.minFac ^ a.primeFactorsList.length :=
      Nat.pow_le_pow_right (Nat.minFac_pos a) hlen
    _ ≤ a.primeFactorsList.prod := List.pow_card_le_prod _ _ fun _ hp =>
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hp).two_le
        (Nat.dvd_of_mem_primeFactorsList hp)
    _ = a := Nat.prod_primeFactorsList (by omega)

private theorem four {m : ℕ} (hm : 1 ≤ m)
    (hp : (12 * m - 1).Prime) (hq : (6 * m - 1).Prime)
    (hu : Ω (4 * m - 1) ≤ 2) (hv : Ω (3 * m - 1) ≤ 2) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 4 → Ω (12 * m - j) ≤ j := by
  intro j hj hj'
  interval_cases j
  · exact (cardFactors_apply_prime hp).le
  · rw [show 12 * m - 2 = 2 * (6 * m - 1) by omega,
        cardFactors_mul (by decide) hq.ne_zero,
        cardFactors_apply_prime Nat.prime_two, cardFactors_apply_prime hq]
  · rw [show 12 * m - 3 = 3 * (4 * m - 1) by omega,
        cardFactors_mul (by decide) (by omega), cardFactors_apply_prime Nat.prime_three]
    omega
  · rw [show 12 * m - 4 = 2 ^ 2 * (3 * m - 1) by omega,
        cardFactors_mul (by decide) (by omega), cardFactors_apply_prime_pow Nat.prime_two]
    omega

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_variants_bigOmega_R2.H1 := by
  rintro h₁ ⟨M₀, h₂⟩ T
  obtain ⟨M, hM, h2, hA⟩ := h₁ (max T M₀)
  have hB := h₂ M ((le_max_right _ _).trans hM)
  dsimp only at hA hB
  have hs := survivors (Finset.filter_subset _ _) hA hB
  have hpos := lt_of_lt_of_le (by omega : 0 < M) hs
  obtain ⟨m, hgood⟩ := Finset.card_pos.mp (Nat.pos_of_mul_pos_left hpos)
  obtain ⟨hm, hmb⟩ := Finset.mem_sdiff.mp hgood
  obtain ⟨hi, hp, hq, _, _⟩ := Finset.mem_filter.mp hm
  have hlo := (Finset.mem_Icc.mp hi).1
  have ht := (le_max_left _ _).trans hM
  have hu := Nat.lt_of_not_ge (fun h => hmb (Finset.mem_filter.mpr ⟨hm, Or.inl h⟩))
  have hv := Nat.lt_of_not_ge (fun h => hmb (Finset.mem_filter.mpr ⟨hm, Or.inr h⟩))
  exact ⟨12 * m, by omega, by omega,
    four (by omega) hp hq (rough (by omega) hu) (rough (by omega) hv)⟩

end OMA.R_Erdos413_erdos_413_variants_bigOmega_R2_H1_R1
