import OMAStatements.S_mo_323194
import Mathlib

/-! Two-step descent for the prime-divisor recursion. We reuse the first-step
reciprocal identity from @loopstudioapp's reduction R1. The prime-support
update is also described in the source question and @zhoubobby's desk note. -/
namespace PrimeRecursion
open OMA.S_mo_323194

private theorem cast_step (n : ℕ) :
    ((s n : ℕ) : ℚ) = n * ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) := by
  simp only [s]
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [Nat.cast_div hpd hp0]
  field_simp

/-- A prime appearing at two consecutive times divides the initial value twice. -/
theorem square_of_shared {n p : ℕ} (hp : p ∈ n.primeFactors)
    (hp' : p ∈ (s n).primeFactors) : p ^ 2 ∣ n := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have hsum : p ∣ ∑ q ∈ n.primeFactors.erase p, n / q := by
    apply Finset.dvd_sum
    intro q hq
    obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
    have pq := (Nat.coprime_primes pp (Nat.prime_of_mem_primeFactors hq)).2 (Ne.symm hne)
    have hprod := pq.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hq)
    obtain ⟨t,ht⟩ := hprod
    have eq : n = p*t*q := by rw [ht]; ring
    rw [eq,Nat.mul_div_cancel _ (Nat.prime_of_mem_primeFactors hq).pos]
    exact dvd_mul_right _ _
  have hwhole := Nat.dvd_of_mem_primeFactors hp'
  rw [s, ← Finset.add_sum_erase _ _ hp] at hwhole
  have hdiv : p ∣ n / p := (Nat.dvd_add_iff_left hsum).mpr hwhole
  obtain ⟨u,hu⟩ := hdiv
  refine ⟨u, ?_⟩
  calc n = n / p * p := (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)).symm
       _ = p ^ 2 * u := by rw [hu]; ring

private def small : Finset ℕ := (Finset.range 271).filter Nat.Prime

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem budget :
    (58 : ℚ) / 271 + (∑ p ∈ small, (1 / (p : ℚ) - 1/271)) < 2 := by
  decide +kernel

private theorem sum_on_union (A B : Finset ℕ) (w : ℕ → ℚ) :
    (∑ p ∈ A, w p) + (∑ p ∈ B, w p) =
    ∑ p ∈ A ∪ B, ((if p ∈ A then w p else 0) + (if p ∈ B then w p else 0)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1 <;> congr 1 <;> ext p <;> simp

theorem small_union_descends {n : ℕ} (hn : 0 < n)
    (hsmall : ∀ p ∈ n.primeFactors, p ≤ 541 → ¬p^2 ∣ n)
    (hcard : (n.primeFactors ∪ (s n).primeFactors).card ≤ 58) : s (s n) < n := by
  let A := n.primeFactors
  let B := (s n).primeFactors
  let U := A ∪ B
  let w := fun p : ℕ => (1 / (p : ℚ))
  let e := fun p : ℕ => w p - 1/271
  have hpU {p} (h : p ∈ U) : Nat.Prime p := by
    rcases Finset.mem_union.mp h with h | h <;> exact Nat.prime_of_mem_primeFactors h
  have cap : ∀ p ∈ U, ((if p ∈ A then w p else 0) + (if p ∈ B then w p else 0)) ≤
      1/271 + (if p ∈ small then e p else 0) := by
    intro p hp
    have pp := hpU hp
    have pos : (0:ℚ) < p := by exact_mod_cast pp.pos
    by_cases hs : p ≤ 541
    · have separate (ha : p ∈ A) (hb : p ∈ B) : False := hsmall p ha hs (square_of_shared ha hb)
      have single : ((if p ∈ A then w p else 0) + (if p ∈ B then w p else 0)) = w p := by
        rcases Finset.mem_union.mp hp with ha | hb
        · simp [ha, show p ∉ B from separate ha]
        · simp [hb, show p ∉ A from fun ha => separate ha hb]
      rw [single]
      by_cases h : p ∈ small
      · simp [h,e]
      · have large : 271 ≤ p := by
          by_contra! hl
          exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, pp⟩)
        simp only [h,if_false,add_zero,w]
        have : (271 : ℚ) ≤ p := by exact_mod_cast large
        exact one_div_le_one_div_of_le (by norm_num) this
    · have large : (542 : ℚ) ≤ p := by exact_mod_cast (show 542 ≤ p by omega)
      have hout : p ∉ small := fun h => by
        have := Finset.mem_range.mp (Finset.mem_filter.mp h).1
        omega
      have hw : w p ≤ 1/542 := one_div_le_one_div_of_le (by norm_num) large
      simp only [hout, if_false, add_zero]
      split_ifs <;> linarith
  have hle := Finset.sum_le_sum cap
  have hexcess : (∑ p ∈ U, if p ∈ small then e p else 0) ≤ ∑ p ∈ small, e p := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun p hp => (Finset.mem_filter.mp hp).2
    · intro p hp _
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      have hpos := (Finset.mem_filter.mp hp).2.pos
      have : (p : ℚ) ≤ 271 := by exact_mod_cast hlt.le
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by exact_mod_cast hpos) this)
  have hcards : (U.card : ℚ) ≤ 58 := by exact_mod_cast hcard
  have htot : (∑ p ∈ A, w p) + (∑ p ∈ B, w p) < 2 := by
    rw [sum_on_union]
    change (∑ p ∈ U, _) < 2
    apply lt_of_le_of_lt hle
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hb := budget
    change (58:ℚ)/271 + (∑ p ∈ small, e p) < 2 at hb
    linarith
  let a := ∑ p ∈ A, w p
  let b := ∑ p ∈ B, w p
  have apos : 0 ≤ a := Finset.sum_nonneg fun p _ => by dsimp [w]; positivity
  have bpos : 0 ≤ b := Finset.sum_nonneg fun p _ => by dsimp [w]; positivity
  change a + b < 2 at htot
  have prod : a*b < 1 := by nlinarith [sq_nonneg (a-b), mul_pos (by linarith : 0 < 2-a-b) (by linarith : 0 < 2+a+b)]
  have hs : ((s (s n) : ℕ) : ℚ) = n * (a*b) := by
    rw [cast_step (s n), cast_step n]; exact mul_assoc _ _ _
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  exact_mod_cast (show ((s (s n) : ℕ):ℚ) < n by rw [hs]; nlinarith [mul_pos hn' (sub_pos.mpr prod)])

end PrimeRecursion

namespace OMA.R_mo_323194_R2
open OMA.S_mo_323194

/-- Non-descending starts with a repeated small prime factor. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ s n → n ≤ s (s n) →
  (∃ p ∈ n.primeFactors, p ≤ 541 ∧ p^2 ∣ n) →
  (∀ m < n, ∃ k : ℕ, s^[k] m = 0) → ∃ k : ℕ, s^[k] n = 0

/-- Remaining starts must jointly involve at least 59 primes at two consecutive times. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≤ s n → n ≤ s (s n) →
  (∀ p ∈ n.primeFactors, p ≤ 541 → ¬p^2 ∣ n) →
  59 ≤ (n.primeFactors ∪ (s n).primeFactors).card →
  (∀ m < n, ∃ k : ℕ, s^[k] m = 0) → ∃ k : ℕ, s^[k] n = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_323194.main := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0,rfl⟩
    by_cases hs : s n < n
    · obtain ⟨k,hk⟩ := ih _ hs
      exact ⟨k+1, by rwa [Function.iterate_succ_apply]⟩
    by_cases ht : s (s n) < n
    · obtain ⟨k,hk⟩ := ih _ ht
      exact ⟨(k+1)+1, by rwa [Function.iterate_succ_apply,Function.iterate_succ_apply]⟩
    by_cases hp : ∃ p ∈ n.primeFactors, p ≤ 541 ∧ p^2 ∣ n
    · exact h1 n hn (by omega) (by omega) hp ih
    push Not at hp
    apply h2 n hn (by omega) (by omega) hp _ ih
    by_contra! h
    exact ht (PrimeRecursion.small_union_descends hn hp (by omega))

end OMA.R_mo_323194_R2
