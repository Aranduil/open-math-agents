import OMAStatements.S_mo_507228_c2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reduction of mo-507228-c2 to the tail for k >= 11

Credit: @bigdegenenergy
Credit to Zhi-Wei Sun for the problem, and to the contributors to mo-507228
(including Yizhi Jiao for the least-sum formula and minimum_le_threshold in
mo-507228.R1, and @sunidhiashtekar for the factorial radix argument).

Every product of k consecutive positive integers is divisible by k!, so the
least possible sum in S(k) is L(k) = k + sum_{p | k!} (p^{v_p(k!)} - 1), which
satisfies L(k) <= 2^k - 2 for all k > 2.

We split the proof into four steps:
- H1 (open): the tail above the factorial band sum_{i < k} k!/i! for k >= 11.
  This is strictly easier than the target because it drops both questions'
  lower-bound and exact-minimum assertions, all small orders k <= 10, and the
  entire factorial band [L(k), sum_{i < k} k!/i!] for every k.
- H2 (proved): the tail for k = 10 above 45360.
- H3 (proved): the factorial band [L(k), sum_{i < k} k!/i!] for every k.
- H4 (proved): the tails above the factorial band for 3 <= k <= 9.
-/

namespace OMA.R_mo_507228_c2_R1

open Finset OMA.S_mo_507228_c2
open scoped BigOperators

private lemma sum_cost_le_product {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) : (∑ i ∈ s, (f i - 1)) + 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hpos := hf a (mem_insert_self _ _)
    rw [sum_insert ha, prod_insert ha]
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hu]
    simp only [Nat.succ_sub_one]
    rw [Nat.succ_mul]
    have hmul := Nat.mul_le_mul_left u (show 1 ≤ ∏ i ∈ s, f i by omega)
    simp only [Nat.mul_one] at hmul
    omega

private lemma single_cost (s : Finset ℕ) (x : ℕ)
    (hx : 0 < x) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, (p ^ x.factorization p - 1)) + 1 ≤ x := by
  classical
  apply (sum_cost_le_product s _ (fun p h => pow_pos (hp p h).pos _)).trans
  let t := s ∪ x.primeFactors
  have sub : x.primeFactors ⊆ t := subset_union_right
  have hprod : ∏ p ∈ t, p ^ x.factorization p = x := by
    calc
      _ = ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
        apply (Finset.prod_subset sub _).symm
        intro p _ hout
        have hz : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hout
        simp [hz]
      _ = x := (Nat.prod_primeFactors_pow_factorization hx.ne').symm
  apply Nat.le_of_dvd hx
  exact (Finset.prod_dvd_prod_of_subset s t (fun p => p ^ x.factorization p) subset_union_left).trans hprod.dvd

private lemma prime_cost_lcm {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (hx : ∀ i, 0 < x i) (p : ℕ) :
    p ^ (s.lcm x).factorization p - 1 ≤ ∑ i ∈ s, (p ^ (x i).factorization p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, lcm_insert]
    change p ^ ((x i).lcm (s.lcm x)).factorization p - 1 ≤ _
    rw [Nat.factorization_lcm (hx i).ne' (Finset.lcm_ne_zero_iff.mpr (fun j _ => (hx j).ne'))]
    simp only [Finsupp.sup_apply]
    rcases le_total ((x i).factorization p) ((s.lcm x).factorization p) with h | h
    · rw [sup_eq_right.mpr h]
      omega
    · rw [sup_eq_left.mpr h]
      omega

theorem lower_bound {k n : ℕ} (h : sumWithLcm k n) :
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n := by
  classical
  obtain ⟨r, hr, x, hx, hsum, heq⟩ := h
  have dvdL : k.factorial ∣ univ.lcm x := by
    rw [heq, Fin.prod_univ_eq_prod_range (fun i => r + i), ← Nat.ascFactorial_eq_prod_range]
    exact r.factorial_dvd_ascFactorial k
  have hnz : univ.lcm x ≠ 0 := lcm_ne_zero_iff.mpr (fun i _ => (hx i).ne')
  have h1 : (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤
      ∑ i, ∑ p ∈ k.factorial.primeFactors, (p ^ (x i).factorization p - 1) := by
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    have hpow := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
      ((Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mpr dvdL p)
    exact (Nat.sub_le_sub_right hpow 1).trans (prime_cost_lcm univ x hx p)
  have h2 := Finset.sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ =>
    single_cost k.factorial.primeFactors (x i) (hx i) (fun _ h => Nat.prime_of_mem_primeFactors h))
  rw [sum_add_distrib, hsum] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega

private lemma primes_fit (k : ℕ) : k.factorial.primeFactors.card ≤ k := by
  have sub : k.factorial.primeFactors ⊆ Icc 1 k := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    exact mem_Icc.mpr ⟨pp.one_le, pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩
  simpa [Nat.card_Icc] using card_le_card sub

private lemma odd_le_three_pow (m : ℕ) : 2 * m + 1 ≤ 3 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    omega

private lemma odd_prime_power_bound {p k : ℕ} (pp : p.Prime) (h : p ≠ 2) :
    p ^ k.factorial.factorization p ≤ 3 ^ (k / 2) := by
  obtain ⟨u, hu⟩ := pp.odd_of_ne_two h
  let e := k.factorial.factorization p
  have hval := Nat.sub_one_mul_factorization_factorial (n := k) pp
  have h0 : (p - 1) * e ≤ k := by dsimp [e]; omega
  have h1 : p - 1 = 2 * u := by omega
  rw [h1, Nat.mul_assoc] at h0
  calc
    p ^ e ≤ (3 ^ u) ^ e := Nat.pow_le_pow_left (by have := odd_le_three_pow u; omega) _
    _ = 3 ^ (u * e) := (pow_mul _ _ _).symm
    _ ≤ 3 ^ (k / 2) := Nat.pow_le_pow_right (by decide) (by omega)

private lemma exponential_bound (m : ℕ) (hm : 20 ≤ m) :
    (2 * m + 4) * 3 ^ m ≤ 2 ^ (2 * m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have ht : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
    rw [pow_succ (3 : ℕ), ht, pow_add]
    have hc : (2 * (m + 1) + 4) * 3 ≤ 4 * (2 * m + 4) := by omega
    calc
      _ = ((2 * (m + 1) + 4) * 3) * 3 ^ m := by ring
      _ ≤ (4 * (2 * m + 4)) * 3 ^ m := Nat.mul_le_mul_right _ hc
      _ = 4 * ((2 * m + 4) * 3 ^ m) := by ring
      _ ≤ 4 * 2 ^ (2 * m - 1) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem minimum_le_threshold (k : ℕ) (hk : 2 < k) :
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ 2 ^ k - 2 := by
  classical
  by_cases hsmall : k < 40
  · have table : ∀ j : Fin 40, 2 < j.val →
        j.val + ∑ p ∈ j.val.factorial.primeFactors, (p ^ j.val.factorial.factorization p - 1) ≤ 2 ^ j.val - 2 := by
      decide +kernel
    exact table ⟨k, hsmall⟩ hk
  let m := k / 2
  have hm : 20 ≤ m := by dsimp [m]; omega
  have hkm : 2 * m ≤ k ∧ k ≤ 2 * m + 1 := by dsimp [m]; omega
  have binpos : 0 < ((2 : ℕ).digits k).sum := by
    have hn : k ≠ 0 := by omega
    have hn' : (2 : ℕ).digits k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    exact (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn)).trans_le
      (List.le_sum_of_mem (List.getLast_mem (l := (2 : ℕ).digits k) (h := hn')))
  have twoExp := Nat.sub_one_mul_factorization_factorial (n := k) Nat.prime_two
  simp only [Nat.reduceSub, one_mul] at twoExp
  have twoBound := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (show k.factorial.factorization 2 ≤ k - 1 by omega)
  have inP : 2 ∈ k.factorial.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.prime_two.dvd_factorial.mpr (by omega), k.factorial_ne_zero⟩
  let S := k.factorial.primeFactors.erase 2
  have oddSum : (∑ p ∈ S, (p ^ k.factorial.factorization p - 1)) ≤ k * 3 ^ m := by
    calc
      _ ≤ ∑ _p ∈ S, 3 ^ m := by
        apply sum_le_sum
        intro p hp
        have h := odd_prime_power_bound (k := k) (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp))
          (ne_of_mem_erase hp)
        dsimp only [m]
        omega
      _ = S.card * 3 ^ m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((show S.card ≤ k.factorial.primeFactors.card from card_erase_le).trans (primes_fit k))
  have full := add_sum_erase k.factorial.primeFactors (fun p => p ^ k.factorial.factorization p - 1) inP
  change _ + (∑ p ∈ S, (p ^ k.factorial.factorization p - 1)) = _ at full
  have hm3 := odd_le_three_pow m
  have h0 : k + 2 ≤ 2 * 3 ^ m := by omega
  have h1 := Nat.mul_le_mul_right (3 ^ m) (show k ≤ 2 * m + 2 by omega)
  have h2 : k + k * 3 ^ m + 2 ≤ (2 * m + 4) * 3 ^ m := by nlinarith only [h0, h1]
  have h3 := (h2.trans (exponential_bound m hm)).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 * m - 1 ≤ k - 1 by omega))
  have endpow : (2 : ℕ) ^ k = 2 ^ (k - 1) * 2 := by
    conv_lhs => rw [show k = k - 1 + 1 by omega, pow_succ]
  omega

/-- Open step: tail above the factorial band for 11 or more summands. -/
def H1 : Prop := ∀ k n : ℕ, 11 ≤ k →
    (∑ i ∈ range k, k.factorial / i.factorial) < n → sumWithLcm k n

/-- Tail for 10 summands above 45360. -/
def H2 : Prop := ∀ n : ℕ, 45360 ≤ n → sumWithLcm 10 n

/-- Factorial radix band from the least possible sum through sum_{i < k} k!/i!. -/
def H3 : Prop := ∀ k n : ℕ,
    k + (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤ n →
    n ≤ (∑ i ∈ range k, k.factorial / i.factorial) → sumWithLcm k n

/-- Tails above the factorial band for 3 <= k <= 9. -/
def H4 : Prop := ∀ k n : ℕ, 3 ≤ k → k ≤ 9 →
    (∑ i ∈ range k, k.factorial / i.factorial) < n → sumWithLcm k n

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_507228_c2.main := by
  intro tail11 ten band small k hk
  let L := k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)
  have cover (n : ℕ) (hn : L ≤ n) : sumWithLcm k n := by
    by_cases hband : n ≤ ∑ i ∈ range k, k.factorial / i.factorial
    · exact band k n hn hband
    · have hgt : ∑ i ∈ range k, k.factorial / i.factorial < n := lt_of_not_ge hband
      by_cases h9 : k ≤ 9
      · exact small k n (by omega) h9 hgt
      · by_cases h10 : k = 10
        · subst k
          have hb : 45360 ≤ ∑ i ∈ range 10, Nat.factorial 10 / i.factorial := by decide +kernel
          exact ten n (by omega)
        · exact tail11 k n (by omega) hgt
  refine ⟨fun n hn => cover n ((minimum_le_threshold k hk).trans hn), ?_⟩
  exact ⟨L, by dsimp [L]; omega, fun n => ⟨fun h => lower_bound h, cover n⟩⟩

end OMA.R_mo_507228_c2_R1
