import OMAStatements.S_oeis_a159082_c2

-- Reduction oeis-a159082-c2.R1
-- Credit: @Rahpaka
-- Source: https://oeis.org/A159082 (comment 2)

/-!
For X = 8^k we sieve the inputs in [X, 2X) at B = 2·4^k.
Every surviving value is a prime or a product of two distinct primes.
The counting identity below is unconditional. The two estimates are open.
-/

namespace OMA.R_oeis_a159082_c2_R1

open Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f1ef6d260398f7d9c58deab14404e5ff7c55943/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

/-- On arbitrarily large scales the sieve leaves more than X/(4k) inputs. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K, 8 ^ k < 4 * k *
    #((Ico (8 ^ k) (2 * 8 ^ k)).filter fun n : ℕ => 2 * 4 ^ k ≤ (n ^ 2 + 5040).minFac)

/-- Eventually at most X/(4k) inputs give a product of two distinct large primes. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, 4 * k *
    #((Ico (8 ^ k) (2 * 8 ^ k)).filter fun n : ℕ =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4 ^ k ≤ p ∧ p < q ∧ n ^ 2 + 5040 = p * q)
      ≤ 8 ^ k

lemma below_cube (k n : ℕ) (hk : 4 ≤ k) (hu : n < 2 * 8 ^ k) :
    n ^ 2 + 5040 < (2 * 4 ^ k) ^ 3 := by
  have hX : 4096 ≤ 8 ^ k := (Nat.pow_le_pow_right (by decide : 0 < 8) hk)
  have he : (4 ^ k) ^ 3 = (8 ^ k) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm k 3, pow_mul, ← pow_mul 8, Nat.mul_comm k 2, pow_mul]
    rfl
  rw [mul_pow, he]
  nlinarith [Nat.pow_le_pow_left hu.le 2, Nat.pow_le_pow_left hX 2]

lemma between_squares (n : ℕ) (hn : 2520 ≤ n) : n ^ 2 + 5040 < (n + 1) ^ 2 := by
  nlinarith

lemma factor_pair (n B : ℕ) (hn : 2520 ≤ n) (hB : B ≤ (n ^ 2 + 5040).minFac)
    (h : n ^ 2 + 5040 < B ^ 3) (hc : ¬ (n ^ 2 + 5040).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ B ≤ p ∧ p < q ∧ n ^ 2 + 5040 = p * q := by
  obtain ⟨q, hq, hle, he⟩ := semiprime_of_rough_composite (by omega) hc
    (h.trans_le (Nat.pow_le_pow_left hB 3))
  refine ⟨_, q, Nat.minFac_prime (by omega), hq, hB, hle.lt_of_ne ?_, he⟩
  intro heq
  rw [heq, ← pow_two] at he
  by_cases hqn : q ≤ n
  · have := Nat.pow_le_pow_left hqn 2
    omega
  · exact (between_squares n hn).not_ge
      ((Nat.pow_le_pow_left (show n + 1 ≤ q by omega) 2).trans_eq he.symm)

/-- An exact count, including every prime in the interval and no square products. -/
lemma count_split (k : ℕ) (hk : 4 ≤ k) :
    #((Ico (8 ^ k) (2 * 8 ^ k)).filter fun n : ℕ => (n ^ 2 + 5040).Prime) +
    #((Ico (8 ^ k) (2 * 8 ^ k)).filter fun n : ℕ =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4 ^ k ≤ p ∧ p < q ∧ n ^ 2 + 5040 = p * q) =
    #((Ico (8 ^ k) (2 * 8 ^ k)).filter fun n : ℕ => 2 * 4 ^ k ≤ (n ^ 2 + 5040).minFac) := by
  let I := Ico (8 ^ k) (2 * 8 ^ k)
  let R (n : ℕ) := 2 * 4 ^ k ≤ (n ^ 2 + 5040).minFac
  let P (n : ℕ) := (n ^ 2 + 5040).Prime
  let D (n : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4 ^ k ≤ p ∧ p < q ∧ n ^ 2 + 5040 = p * q
  have hl {n : ℕ} (hn : n ∈ I) : 2520 ≤ n :=
    le_trans (by decide : 2520 ≤ 8 ^ 4)
      ((Nat.pow_le_pow_right (by decide : 0 < 8) hk).trans (mem_Ico.mp hn).1)
  have hp : (I.filter R).filter P = I.filter P := by
    rw [filter_filter]
    refine filter_congr fun n hn => and_iff_right_of_imp fun h => ?_
    unfold R
    rw [Nat.Prime.minFac_eq h]
    have hx := (Nat.pow_le_pow_left (by decide : 4 ≤ 8) k).trans (mem_Ico.mp hn).1
    nlinarith [hl hn]
  have hd : (I.filter R).filter (fun n => ¬ P n) = I.filter D := by
    rw [filter_filter]
    apply filter_congr
    intro n hn
    constructor
    · rintro ⟨hr, hc⟩
      exact factor_pair n _ (hl hn) hr (below_cube k n hk (mem_Ico.mp hn).2) hc
    · rintro ⟨p, q, a, b, hB, hpq, he⟩
      unfold R P
      rw [he]
      refine ⟨?_, Nat.not_prime_mul a.ne_one b.ne_one⟩
      have hprod : p * q ≠ 1 := by nlinarith [a.two_le, b.two_le]
      refine (Nat.le_minFac.mpr ?_).resolve_left hprod
      intro r hr hdvd
      rcases hr.dvd_mul.mp hdvd with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hr a).mp h ▸ hB
      · exact (Nat.prime_dvd_prime_iff_eq hr b).mp h ▸ hB.trans hpq.le
  have h := Finset.card_filter_add_card_filter_not (s := I.filter R) P
  rw [hp, hd] at h
  exact h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a159082_c2.main := by
  rintro lower ⟨K, upper⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k, hk, hmany⟩ := lower (max 4 (max K N))
  have he := count_split k (by omega)
  have hfew := upper k (by omega)
  rw [← he, Nat.mul_add] at hmany
  have hpos : 0 < #((Ico (8 ^ k) (2 * 8 ^ k)).filter fun n : ℕ => (n ^ 2 + 5040).Prime) := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero, zero_add] at hmany
    exact hfew.not_gt hmany
  obtain ⟨n, hn⟩ := card_pos.mp hpos
  obtain ⟨hi, hp⟩ := mem_filter.mp hn
  have hgt : N < n :=
    lt_of_le_of_lt (show N ≤ k by omega)
      ((show k < 8 ^ k from Nat.lt_pow_self (by decide)).trans_le (mem_Ico.mp hi).1)
  exact ⟨n, ⟨by omega, by simpa only [show Nat.factorial 7 = 5040 by decide] using hp⟩, hgt⟩

end OMA.R_oeis_a159082_c2_R1
