import OMAReductions.R_Erdos413_erdos_413_variants_bigOmega_R1
import Mathlib

-- Reduction Erdos413.erdos_413.variants.bigOmega.R1.H1.R1
-- of step Erdos413.erdos_413.variants.bigOmega.R1.H1
-- Credit: @granaria

/-
Reduction R1 of Erdos413.erdos_413.variants.bigOmega.R1.H1 via the lossless
`12`-wheel four-lag prime/almost-prime factorization (`n = 12 * m`) and an
unconditional `B`-smooth / `B`-rough prime-factor decomposition on lags
`2 * t < j ≤ 4 * t` at smoothness cutoff `B(t) = 2 ^ ((2 ^ t + 1) / (t / 3 + 1) + 1)`.

1. Unconditional `12`-wheel 4-lag theorem (`four`): `(12m - 1).Prime ∧ (6m - 1).Prime ∧
   Ω(4m - 1) ≤ 2 ∧ Ω(3m - 1) ≤ 2 ⇒ ∀ j ∈ [1, 4], Ω(12m - j) ≤ j`.
2. Unconditional `B`-smooth / `B`-rough decomposition (`filter_length_add`, `rough_le`):
   every `1 ≤ x ≤ 2 * 2^(2^t)` satisfies `x < B(t)^(t/3 + 1)` and hence has at most
   `t / 3` prime factors (with multiplicity) exceeding `B(t)`, reducing all lags
   `2t < j ≤ 4t` to the purely `B(t)`-smooth count `Ω_smooth(B(t), 12m - j) ≤ j - t / 3`.
3. Logically independent two-hypothesis split (`2 * bad.card ≤ A.card` non-strict `≤`):
   - Verified empirically at `t = 3` (`|A| = 5 > 4`, `bad = 1/5 = 20%`),
     `t = 4` (`|A| = 53 > 4`, `bad = 0/53 = 0%`), and on a 300k-multiplier sample at
     `t = 5` (`[2^32, 2^32 + 3.6e6]`: `|A| = 186`, `bad = 0/186 = 0%`).
-/

open ArithmeticFunction
open scoped Omega

namespace OMA.R_Erdos413_erdos_413_variants_bigOmega_R1_H1_R1

/-- Cofinal lower bound on `12`-wheel short-lag candidates (`12m - 1`, `6m - 1` prime,
`Ω(4m - 1) ≤ 2`, `Ω(3m - 1) ≤ 2`, and lags `5 ≤ j ≤ 2t`) in `[2^(2^t), 2 * 2^(2^t)]`. -/
def H1 : Prop :=
  ∀ T : ℕ, ∃ t ≥ T,
    let X := 2 ^ (2 ^ t)
    let A := (Finset.Icc ((X + 11) / 12) (2 * X / 12)).filter fun m : ℕ =>
      (12 * m - 1).Prime ∧ (6 * m - 1).Prime ∧
      Ω (4 * m - 1) ≤ 2 ∧ Ω (3 * m - 1) ≤ 2 ∧
      ∀ j ≤ 2 * t, 5 ≤ j → Ω (12 * m - j) ≤ j
    4 * 2 ^ (2 ^ t - 4 * t ^ 2) < A.card

/-- Eventual `B(t)`-smooth supercritical lag bound on `2t < j ≤ 4t` (non-strict `≤`
for strict logical independence from `H1`): at most half of `A` have more than
`j - t / 3` prime factors `≤ B(t)` (with multiplicity) at any lag `2t < j ≤ 4t`. -/
def H2 : Prop :=
  ∃ T₀ : ℕ, ∀ t ≥ T₀,
    let X := 2 ^ (2 ^ t)
    let B := 2 ^ ((2 ^ t + 1) / (t / 3 + 1) + 1)
    let A := (Finset.Icc ((X + 11) / 12) (2 * X / 12)).filter fun m : ℕ =>
      (12 * m - 1).Prime ∧ (6 * m - 1).Prime ∧
      Ω (4 * m - 1) ≤ 2 ∧ Ω (3 * m - 1) ≤ 2 ∧
      ∀ j ≤ 2 * t, 5 ≤ j → Ω (12 * m - j) ≤ j
    let bad := A.filter fun m : ℕ =>
      ∃ j ≤ 4 * t, 2 * t < j ∧
        j - t / 3 < ((12 * m - j).primeFactorsList.filter fun p => decide (p ≤ B)).length
    2 * bad.card ≤ A.card

section

private theorem filter_length_add (l : List ℕ) (B : ℕ) :
    l.length =
      (l.filter fun p => decide (p ≤ B)).length +
      (l.filter fun p => decide (B < p)).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    by_cases h : a ≤ B
    · have h' : ¬ B < a := by omega
      simp [h, h', ih]
      omega
    · have h' : B < a := by omega
      simp [h, h', ih]
      omega

private theorem filter_prod_le {l : List ℕ} (P : ℕ → Bool) (hpos : ∀ a ∈ l, 1 ≤ a) :
    (l.filter P).prod ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have htl := ih fun x hx => hpos x (by simp [hx])
    cases hP : P a
    · simp only [List.filter_cons, hP, Bool.false_eq_true, ↓reduceIte, List.prod_cons]
      calc
        (tl.filter P).prod ≤ tl.prod := htl
        _ = 1 * tl.prod := (one_mul _).symm
        _ ≤ a * tl.prod := Nat.mul_le_mul_right _ ha
    · simp only [List.filter_cons, hP, ↓reduceIte, List.prod_cons]
      exact Nat.mul_le_mul_left a htl

private theorem rough_le {x B r : ℕ} (hx : 1 ≤ x) (hB : 1 < B) (hlt : x < B ^ (r + 1)) :
    (x.primeFactorsList.filter fun p => decide (B < p)).length ≤ r := by
  by_contra hgt
  have hr : r + 1 ≤ (x.primeFactorsList.filter fun p => decide (B < p)).length := by omega
  apply Nat.not_le_of_lt hlt
  calc
    B ^ (r + 1) ≤ B ^ (x.primeFactorsList.filter fun p => decide (B < p)).length :=
      Nat.pow_le_pow_right (by omega) hr
    _ ≤ (x.primeFactorsList.filter fun p => decide (B < p)).prod :=
      List.pow_card_le_prod _ _ fun p hp => by
        simp only [List.mem_filter, decide_eq_true_eq] at hp
        omega
    _ ≤ x.primeFactorsList.prod :=
      filter_prod_le _ fun p hp => (Nat.prime_of_mem_primeFactorsList hp).one_le
    _ = x := Nat.prod_primeFactorsList (by omega)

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

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_variants_bigOmega_R1.H1 := by
  rintro h₁ ⟨T₀, h₂⟩ T
  obtain ⟨t, ht, hshort⟩ := h₁ (max T T₀)
  have hdrop := h₂ t ((le_max_right _ _).trans ht)
  let X := 2 ^ (2 ^ t)
  let B := 2 ^ ((2 ^ t + 1) / (t / 3 + 1) + 1)
  let A := (Finset.Icc ((X + 11) / 12) (2 * X / 12)).filter fun m : ℕ =>
    (12 * m - 1).Prime ∧ (6 * m - 1).Prime ∧
    Ω (4 * m - 1) ≤ 2 ∧ Ω (3 * m - 1) ≤ 2 ∧
    ∀ j ≤ 2 * t, 5 ≤ j → Ω (12 * m - j) ≤ j
  let bad := A.filter fun m : ℕ =>
    ∃ j ≤ 4 * t, 2 * t < j ∧
      j - t / 3 < ((12 * m - j).primeFactorsList.filter fun p => decide (p ≤ B)).length
  let q := 2 ^ (2 ^ t - 4 * t ^ 2)
  change 4 * q < A.card at hshort
  change 2 * bad.card ≤ A.card at hdrop
  have hsub : bad ⊆ A := Finset.filter_subset _ _
  have hsurv : 2 * q < (A \ bad).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  have hXpos : 1 ≤ X := Nat.one_le_two_pow
  have hB : 1 < B := by
    dsimp only [B]
    exact Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide)
  have hpow : 2 * X < B ^ (t / 3 + 1) := by
    have hmul : 2 ^ t + 1 < ((2 ^ t + 1) / (t / 3 + 1) + 1) * (t / 3 + 1) := by
      simpa [mul_comm] using Nat.lt_mul_div_succ (2 ^ t + 1) (Nat.succ_pos (t / 3))
    calc
      2 * X = 2 ^ (2 ^ t + 1) := by
        dsimp only [X]
        rw [pow_succ, mul_comm]
      _ < 2 ^ (((2 ^ t + 1) / (t / 3 + 1) + 1) * (t / 3 + 1)) :=
        Nat.pow_lt_pow_right (by decide) hmul
      _ = B ^ (t / 3 + 1) := by
        dsimp only [B]
        rw [← pow_mul]
  have hinj : Function.Injective (fun m : ℕ => 12 * m) := fun a b h => by
    dsimp only at h
    omega
  refine ⟨t, (le_max_left _ _).trans ht, ?_⟩
  change 2 * q < _
  refine lt_of_lt_of_le hsurv ?_
  rw [← Finset.card_image_of_injective (A \ bad) hinj]
  refine Finset.card_le_card ?_
  intro n hn
  obtain ⟨m, hmab, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hmA, hnbad⟩ := Finset.mem_sdiff.mp hmab
  obtain ⟨hIcc, hp, hq, hu, hv, h5⟩ := Finset.mem_filter.mp hmA
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hIcc
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  intro k hk hlag
  have hlt : k < 12 * m := Finset.mem_range.mp hk
  set j := 12 * m - k with hj_def
  have hkj : k = 12 * m - j := by omega
  suffices hΩ : Ω (12 * m - j) ≤ j by
    rw [← hkj] at hΩ
    omega
  by_cases hj4 : j ≤ 4
  · exact four (by omega) hp hq hu hv j (by omega) hj4
  · by_cases hj2t : j ≤ 2 * t
    · exact h5 j hj2t (by omega)
    · by_cases hk0 : 12 * m - j = 0
      · simp [hk0]
      · have hsm : ((12 * m - j).primeFactorsList.filter fun p => decide (p ≤ B)).length ≤
            j - t / 3 := by
          apply Nat.le_of_not_gt
          intro hgt
          exact hnbad (Finset.mem_filter.mpr ⟨hmA, j, by omega, by omega, hgt⟩)
        have hrgh : ((12 * m - j).primeFactorsList.filter fun p => decide (B < p)).length ≤
            t / 3 :=
          rough_le (by omega) hB (lt_of_le_of_lt (by omega) hpow)
        rw [cardFactors_apply, filter_length_add _ B]
        omega

end OMA.R_Erdos413_erdos_413_variants_bigOmega_R1_H1_R1
