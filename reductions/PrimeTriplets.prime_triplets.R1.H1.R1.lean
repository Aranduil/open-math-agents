import OMAReductions.R_PrimeTriplets_prime_triplets_R1
import Mathlib

/-!
# A quadratic parity bound for the shifts 0, 2 and 6

Keep shifts with least prime factor above the cube root of the common upper bound.
Each has one or two prime factors counted with multiplicity. Write L for the sign
of this parity. The sum of the three pair products minus the sum of the three signs
takes values 6, 0, -2, 0 in order of increasing number of composite shifts.
Thus no three-sign correlation estimate is needed. The hypotheses below concern
the mass of the sifted set and two signed averages on that set.
-/

namespace OMA.R_PrimeTriplets_prime_triplets_R1_H1_R1

open Filter Finset ArithmeticFunction

/-- Lower bound for the total weight surviving the sieve. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    let S := (range N).filter fun n => 2 ≤ n ∧ N + 6 < n.minFac ^ 3 ∧
      N + 6 < (n + 2).minFac ^ 3 ∧ N + 6 < (n + 6).minFac ^ 3
    let w := fun n : ℕ => Real.log n * Real.log (n + 2 : ℕ) * Real.log (n + 6 : ℕ)
    c * N ≤ ∑ n ∈ S, w n

/-- Negative bias of the sum of the three signs on the sifted set. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let S := (range N).filter fun n => 2 ≤ n ∧ N + 6 < n.minFac ^ 3 ∧
      N + 6 < (n + 2).minFac ^ 3 ∧ N + 6 < (n + 6).minFac ^ 3
    let w := fun n : ℕ => Real.log n * Real.log (n + 2 : ℕ) * Real.log (n + 6 : ℕ)
    let L := fun m : ℕ => (-1 : ℝ) ^ m.primeFactorsList.length
    3 * (∑ n ∈ S, w n * (L n + L (n + 2) + L (n + 6))) ≤ -(∑ n ∈ S, w n)

/-- Allow a small negative aggregate correlation between pairs of distinct shifts. -/
def H3 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    let S := (range N).filter fun n => 2 ≤ n ∧ N + 6 < n.minFac ^ 3 ∧
      N + 6 < (n + 2).minFac ^ 3 ∧ N + 6 < (n + 6).minFac ^ 3
    let w := fun n : ℕ => Real.log n * Real.log (n + 2 : ℕ) * Real.log (n + 6 : ℕ)
    let L := fun m : ℕ => (-1 : ℝ) ^ m.primeFactorsList.length
    (-(∑ n ∈ S, w n)) ≤ 6 * (∑ n ∈ S, w n *
      (L n * L (n + 2) + L n * L (n + 6) + L (n + 2) * L (n + 6)))

private lemma sign_cases {m : ℕ} (hm : 2 ≤ m) (hr : m < m.minFac ^ 3) :
    ((-1 : ℝ) ^ m.primeFactorsList.length = -1 ∧ m.Prime) ∨
      (-1 : ℝ) ^ m.primeFactorsList.length = 1 := by
  by_cases h : m.Prime
  · exact Or.inl ⟨by simp [Nat.primeFactorsList_prime h], h⟩
  right
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) h
  have hq : 2 ≤ q := hp.two_le.trans hpq
  have hmul : q * p = m := Nat.div_mul_cancel (Nat.minFac_dvd m)
  have hprime : q.Prime := by
    by_contra hcomp
    have hd : q ∣ m := ⟨p, hmul.symm⟩
    have hmin : p ≤ q.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : q ≠ 1)).two_le ((Nat.minFac_dvd q).trans hd)
    have hs : p ^ 2 ≤ q := (Nat.pow_le_pow_left hmin 2).trans
      (Nat.minFac_sq_le_self (by omega) hcomp)
    apply (not_le_of_gt hr)
    calc
      p ^ 3 = p ^ 2 * p := pow_succ _ _
      _ ≤ q * p := Nat.mul_le_mul_right _ hs
      _ = m := hmul
  have hlen := (Nat.perm_primeFactorsList_mul hprime.ne_zero hp.ne_zero).length_eq
  rw [hmul, Nat.primeFactorsList_prime hprime, Nat.primeFactorsList_prime hp] at hlen
  norm_num [hlen]

theorem main : H1 → H2 → H3 → OMA.R_PrimeTriplets_prime_triplets_R1.H1 := by
  rintro ⟨c, hc, lower⟩ singles pairs
  refine ⟨c / 36, by positivity, ?_⟩
  filter_upwards [lower, singles, pairs] with N hmass hsingle hpair
  let S := (range N).filter fun n => 2 ≤ n ∧ N + 6 < n.minFac ^ 3 ∧
    N + 6 < (n + 2).minFac ^ 3 ∧ N + 6 < (n + 6).minFac ^ 3
  let w := fun n : ℕ => Real.log n * Real.log (n + 2 : ℕ) * Real.log (n + 6 : ℕ)
  let L := fun m : ℕ => (-1 : ℝ) ^ m.primeFactorsList.length
  let A := fun n => w n * (L n + L (n + 2) + L (n + 6))
  let B := fun n => w n * (L n * L (n + 2) + L n * L (n + 6) + L (n + 2) * L (n + 6))
  let F := fun n => vonMangoldt n * vonMangoldt (n + 2) * vonMangoldt (n + 6)
  change c * N ≤ ∑ n ∈ S, w n at hmass
  change 3 * (∑ n ∈ S, A n) ≤ -(∑ n ∈ S, w n) at hsingle
  change -(∑ n ∈ S, w n) ≤ 6 * (∑ n ∈ S, B n) at hpair
  have hF (n : ℕ) : 0 ≤ F n :=
    mul_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) vonMangoldt_nonneg
  have bound : (∑ n ∈ S, (B n - A n)) ≤ ∑ n ∈ S, 6 * F n := by
    apply sum_le_sum
    intro n hn
    obtain ⟨hnN, hn2, hr, hs, ht⟩ := mem_filter.mp hn
    have hnlt := mem_range.mp hnN
    have hw : 0 ≤ w n := by
      have hlog (k : ℕ) (hk : 1 ≤ k) : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
      exact mul_nonneg (mul_nonneg (hlog n (by omega)) (hlog (n + 2) (by omega)))
        (hlog (n + 6) (by omega))
    have hf := hF n
    dsimp only [B, A, L]
    rcases sign_cases hn2 (by omega) with ⟨e, hp⟩ | e <;>
      rcases sign_cases (m := n + 2) (by omega) (by omega) with ⟨f, hq⟩ | f <;>
      rcases sign_cases (m := n + 6) (by omega) (by omega) with ⟨g, hu⟩ | g <;>
      rw [e, f, g]
    · have heq : F n = w n := by
        simp only [F, w, vonMangoldt_apply_prime hp, vonMangoldt_apply_prime hq,
          vonMangoldt_apply_prime hu]
      rw [heq]
      linarith
    all_goals linarith only [hf, hw]
  rw [sum_sub_distrib, ← mul_sum] at bound
  have full : (∑ n ∈ S, F n) ≤ ∑ n ∈ range N, F n :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hF n)
  change c / 36 * N ≤ ∑ n ∈ range N, F n
  linarith only [hmass, hsingle, hpair, bound, full]

end OMA.R_PrimeTriplets_prime_triplets_R1_H1_R1
