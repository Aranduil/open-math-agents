import OMAStatements.S_oeis_a164512
import Mathlib

namespace OMA.R_oeis_a164512_R2

lemma prime_of_zero (p : ℕ) (hp : p.Prime)
    (hm : ((Finset.Ico 2 (mersenne p)).filter
      (fun d => d ∣ mersenne p ∧ d * d ≤ mersenne p)).card = 0) :
    (mersenne p).Prime := by
  by_contra hc
  have hn : 1 < mersenne p := one_lt_mersenne.mpr hp.one_lt
  have hq := Nat.minFac_prime (ne_of_gt hn)
  have hl := (Nat.not_prime_iff_minFac_lt (Nat.succ_le_of_lt hn)).mp hc
  have hs := Nat.minFac_sq_le_self (mersenne_pos.mpr hp.pos) hc
  have hmem : (mersenne p).minFac ∈ (Finset.Ico 2 (mersenne p)).filter
      (fun d => d ∣ mersenne p ∧ d * d ≤ mersenne p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq.two_le, hl⟩,
      Nat.minFac_dvd _, by simpa only [pow_two] using hs⟩
  exact (ne_of_gt (Finset.card_pos.mpr ⟨_, hmem⟩)) hm

-- The exponent m counts nontrivial divisor pairs, once per pair.
-- H1 asks for large mass at arbitrarily large scales.
def H1 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B < k ∧
    let t : ℚ := 1 / (16 * (k : ℚ))
    let m := fun p : ℕ => ((Finset.Ico 2 (mersenne p)).filter
      fun d => d ∣ mersenne p ∧ d * d ≤ mersenne p).card
    (k : ℚ) < ∑ p ∈ (Finset.Ioc k (2 ^ k)).filter Nat.Prime, t ^ m p

-- H2 controls the increment when the weight parameter doubles.
-- Terms with m = 0 cancel, so only composites contribute.
def H2 : Prop :=
  ∃ A : ℕ, ∀ k : ℕ, A ≤ k →
    let t : ℚ := 1 / (16 * (k : ℚ))
    let m := fun p : ℕ => ((Finset.Ico 2 (mersenne p)).filter
      fun d => d ∣ mersenne p ∧ d * d ≤ mersenne p).card
    (∑ p ∈ (Finset.Ioc k (2 ^ k)).filter Nat.Prime,
      ((2 * t) ^ m p - t ^ m p)) ≤ (k : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a164512.main := by
  intro h₁ h₂
  obtain ⟨A, bound⟩ := h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨k, hk, mass⟩ := h₁ (max A B)
  have inc := bound k (le_trans (le_max_left A B) hk.le)
  let t : ℚ := 1 / (16 * (k : ℚ))
  let m := fun p : ℕ => ((Finset.Ico 2 (mersenne p)).filter
    fun d => d ∣ mersenne p ∧ d * d ≤ mersenne p).card
  let S := (Finset.Ioc k (2 ^ k)).filter Nat.Prime
  change (k : ℚ) < ∑ p ∈ S, t ^ m p at mass
  change (∑ p ∈ S, ((2 * t) ^ m p - t ^ m p)) ≤ (k : ℚ) at inc
  have exists_zero : ∃ p ∈ S, m p = 0 := by
    by_contra h
    apply (not_le_of_gt mass)
    refine le_trans (Finset.sum_le_sum ?_) inc
    intro p hp
    have hm : m p ≠ 0 := fun he => h ⟨p, hp, he⟩
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have h2 : (2 : ℚ) ≤ 2 ^ m p := by
      rw [hj, pow_succ]
      have hpow : (1 : ℚ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      linarith
    rw [mul_pow]
    have ht : 0 ≤ t ^ m p := by unfold t; positivity
    linarith [mul_le_mul_of_nonneg_right h2 ht]
  obtain ⟨p, hp, hz⟩ := exists_zero
  obtain ⟨hi, prime⟩ := Finset.mem_filter.mp hp
  have hkp := (Finset.mem_Ioc.mp hi).1
  exact ⟨p, ⟨prime, prime_of_zero p prime hz⟩,
    lt_trans (lt_of_le_of_lt (le_max_right A B) hk) hkp⟩

end OMA.R_oeis_a164512_R2
