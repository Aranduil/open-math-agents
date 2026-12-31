import OMAStatements.S_oeis_a212223
import Mathlib

-- Reduction oeis-a212223.R2 of A212223 (equal digit sums in prime bases).
-- Credit: @thatoneguy006
-- Source: Stanislav Sykora, OEIS A212223. Statement by @max-otc.
-- The divisibility filter is motivated by @perturbedmuffin's desk note.
-- Unlike the small-index split in PR 315102, these are finite counting and
-- moment problems at each cutoff. They are sufficient conditions only.

namespace OMA.R_oeis_a212223_R2

open Finset
open scoped Classical

/-- Find the first n relaxed brackets. At odd y the binary deficit is
the same at y-1 and y. Each other prime is allowed to put its target
anywhere between the two factorial valuations, including a skipped value.
At most two carries in total are allowed over the selected primes. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
  let P := (Finset.range (Nat.nth Nat.Prime (n - 1) + 1)).filter Nat.Prime
  let D (y : ℕ) := (Nat.factorial y).factorization 2
  let V (y : ℕ) := ∑ p ∈ P, y.factorization p
  let B (N : ℕ) := (Finset.range N).filter fun y =>
    3 ≤ y ∧ Odd y ∧ V y ≤ 2 ∧ ∀ p ∈ P,
      (p - 1) ∣ D y ∧
      (Nat.factorial (y-1)).factorization p ≤ D y / (p-1) ∧
      D y / (p-1) ≤ (Nat.factorial y).factorization p
  ∃ N : ℕ, (B N).card = n

/-- Exclude a simultaneous tie of the two first moments on those brackets.
Here V counts the carries, E the excess above the target on the right.
Equivalently either the mean right excess or the mean left deficit is < 1. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
  let P := (Finset.range (Nat.nth Nat.Prime (n - 1) + 1)).filter Nat.Prime
  let D (y : ℕ) := (Nat.factorial y).factorization 2
  let V (y : ℕ) := ∑ p ∈ P, y.factorization p
  let B (N : ℕ) := (Finset.range N).filter fun y =>
    3 ≤ y ∧ Odd y ∧ V y ≤ 2 ∧ ∀ p ∈ P,
      (p - 1) ∣ D y ∧
      (Nat.factorial (y-1)).factorization p ≤ D y / (p-1) ∧
      D y / (p-1) ≤ (Nat.factorial y).factorization p
  let E (y : ℕ) := ∑ p ∈ P, ((Nat.factorial y).factorization p - D y / (p-1))
  ∀ N : ℕ, (B N).card = n →
    (∑ y ∈ B N, V y) ≠ 2*n ∨ (∑ y ∈ B N, E y) ≠ n

lemma carry_jump (p y : ℕ) (hy : 3 ≤ y) :
    (Nat.factorial y).factorization p =
      y.factorization p + (Nat.factorial (y-1)).factorization p := by
  cases y with
  | zero => omega
  | succ y =>
    simp only [Nat.succ_sub_one, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero y) (Nat.factorial_ne_zero y),
      Finsupp.add_apply]

/-- The two nonnegative endpoint costs partition all carries. -/
lemma costs (P : Finset ℕ) (y D : ℕ) (hy : 3 ≤ y)
    (hb : ∀ p ∈ P, (p - 1) ∣ D ∧
      (Nat.factorial (y-1)).factorization p ≤ D / (p-1) ∧
      D / (p-1) ≤ (Nat.factorial y).factorization p) :
    (∑ p ∈ P, ((Nat.factorial y).factorization p - D / (p-1))) +
    (∑ p ∈ P, (D / (p-1) - (Nat.factorial (y-1)).factorization p)) =
      ∑ p ∈ P, y.factorization p := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨_, hlo, hhi⟩ := hb p hp
  have hj := carry_jump p y hy
  omega

lemma endpoint (P : Finset ℕ) (D m : ℕ) (hm : 1 < m)
    (hd : ∀ p ∈ P, (p-1) ∣ D)
    (he : ∀ p ∈ P, (Nat.factorial m).factorization p = D / (p-1)) :
    ∃ x : ℕ, 1 < x ∧ ∀ p ∈ P, p.Prime → (Nat.digits p x).sum = x - D := by
  refine ⟨m, hm, ?_⟩
  intro p hp hp'
  have h := Nat.sub_one_mul_factorization_factorial (n := m) hp'
  rw [he p hp, Nat.mul_div_cancel' (hd p hp)] at h
  have hle := Nat.digit_sum_le p m
  omega

/-- If neither endpoint works, all the carry budget is spent, with
one unit of discrepancy on either side. This handles two simultaneous
single carries as well as a double carry at one prime. -/
lemma obstruction (P : Finset ℕ) (y D : ℕ) (hy : 3 ≤ y)
    (hv : (∑ p ∈ P, y.factorization p) ≤ 2)
    (hb : ∀ p ∈ P, (p - 1) ∣ D ∧
      (Nat.factorial (y-1)).factorization p ≤ D / (p-1) ∧
      D / (p-1) ≤ (Nat.factorial y).factorization p)
    (bad : ¬ ∃ x : ℕ, 1 < x ∧ ∀ p ∈ P, p.Prime → (Nat.digits p x).sum = x - D) :
    (∑ p ∈ P, y.factorization p) = 2 ∧
    (∑ p ∈ P, ((Nat.factorial y).factorization p - D / (p-1))) = 1 := by
  have hd : ∀ p ∈ P, (p-1) ∣ D := fun p hp => (hb p hp).1
  have hright : 0 < ∑ p ∈ P, ((Nat.factorial y).factorization p - D / (p-1)) := by
    by_contra! h
    apply bad
    apply endpoint P D y (by omega) hd
    intro p hp
    have hle := single_le_sum (f := fun q : ℕ => (Nat.factorial y).factorization q - D / (q-1))
      (fun i _ => Nat.zero_le _) hp
    have hlo := (hb p hp).2.2
    omega
  have hleft : 0 < ∑ p ∈ P, (D / (p-1) - (Nat.factorial (y-1)).factorization p) := by
    by_contra! h
    apply bad
    apply endpoint P D (y-1) (by omega) hd
    intro p hp
    have hle := single_le_sum (f := fun q : ℕ => D / (q-1) - (Nat.factorial (y-1)).factorization q)
      (fun i _ => Nat.zero_le _) hp
    have hhi := (hb p hp).2.1
    omega
  have h := costs P y D hy hb
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212223.main := by
  intro many moments n hn
  let P := (Finset.range (Nat.nth Nat.Prime (n - 1) + 1)).filter Nat.Prime
  let D (y : ℕ) := (Nat.factorial y).factorization 2
  let V (y : ℕ) := ∑ p ∈ P, y.factorization p
  let B (N : ℕ) := (Finset.range N).filter fun y =>
    3 ≤ y ∧ Odd y ∧ V y ≤ 2 ∧ ∀ p ∈ P,
      (p - 1) ∣ D y ∧
      (Nat.factorial (y-1)).factorization p ≤ D y / (p-1) ∧
      D y / (p-1) ≤ (Nat.factorial y).factorization p
  let E (y : ℕ) := ∑ p ∈ P, ((Nat.factorial y).factorization p - D y / (p-1))
  obtain ⟨N, hN⟩ := many n hn
  change (B N).card = n at hN
  have hmoment : (∑ y ∈ B N, V y) ≠ 2*n ∨ (∑ y ∈ B N, E y) ≠ n :=
    moments n hn N hN
  by_contra bad
  have forced (y : ℕ) (hy : y ∈ B N) : V y = 2 ∧ E y = 1 := by
    obtain ⟨_, hy3, _, hv, hb⟩ := mem_filter.mp hy
    apply obstruction P y (D y) hy3 hv hb
    rintro ⟨x, hx, hxP⟩
    apply bad
    refine ⟨x, hx, ?_⟩
    intro p q hp hq hpn hqn
    have hpm : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpn), hp⟩
    have hqm : q ∈ P := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hqn), hq⟩
    exact (hxP p hpm hp).trans (hxP q hqm hq).symm
  rcases hmoment with h | h
  · apply h
    calc
      _ = ∑ _y ∈ B N, (2 : ℕ) := sum_congr rfl (fun y hy => (forced y hy).1)
      _ = 2*n := by simp [hN, Nat.mul_comm]
  · apply h
    calc
      _ = ∑ _y ∈ B N, (1 : ℕ) := sum_congr rfl (fun y hy => (forced y hy).2)
      _ = n := by simp [hN]

end OMA.R_oeis_a212223_R2
