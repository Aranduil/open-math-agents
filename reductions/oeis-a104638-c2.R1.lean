import OMAStatements.S_oeis_a104638_c2

-- Reduction oeis-a104638-c2.R1
-- Credit: @Rahpaka
-- Source: https://oeis.org/A104638

/-!
Selberg's identity on a decimal digit set.

Take X = 10^(2k) and restrict to numbers in [10^k, X) coprime to 10 with
exactly two odd digits. The difference between the two sums below is the
sum of Λ(n) log n. We bound the entire contribution of proper prime powers
by k · 25^k · log X for k ≥ 8. Hence the proposed gap forces a prime.
Both estimates on the digit set remain open.
-/

namespace OMA.R_oeis_a104638_c2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6797873adecb8fb8fa0ce766016140bf75a06b4a/reductions/oeis-a020700.R1.H1.R1.lean#L54-L94 (via LTS Wiki)
lemma second_mangoldt (n : ℕ) :
    (∑ d ∈ n.divisors, (moebius d : ℝ) * Real.log ((n/d : ℕ) : ℝ)^2) =
      vonMangoldt n * Real.log n + (vonMangoldt * vonMangoldt) n := by
  let L : ArithmeticFunction ℝ :=
    ⟨fun m => Λ m * Real.log m + (Λ * Λ) m, by simp⟩
  have hsum (n : ℕ) : (L * (↑zeta : ArithmeticFunction ℝ)) n =
      Real.log n ^ 2 := by
    have hsplit : (L * (↑zeta : ArithmeticFunction ℝ)) n =
        (∑ d ∈ n.divisors, Λ d * Real.log d) + ((Λ * Λ) * (↑zeta : ArithmeticFunction ℝ)) n := by
      rw [coe_mul_zeta_apply, coe_mul_zeta_apply, ← Finset.sum_add_distrib]
      rfl
    rw [hsplit, mul_assoc, vonMangoldt_mul_zeta, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun i j => Λ i * log j), ← Finset.sum_add_distrib]
    calc
      _ = ∑ d ∈ n.divisors, Λ d * Real.log n := by
        apply Finset.sum_congr rfl
        intro d hd
        obtain ⟨hn, hn0⟩ := Nat.mem_divisors.mp hd
        have hm : d * (n/d) = n := Nat.mul_div_cancel' hn
        have h1 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
        have h2 : ((n/d : ℕ) : ℝ) ≠ 0 := by
          have : n/d ≠ 0 := fun h => hn0 (by rw [← hm, h, mul_zero])
          exact_mod_cast this
        have hl := Real.log_mul h1 h2
        rw [← Nat.cast_mul, hm] at hl
        rw [log_apply, ← mul_add, ← hl]
      _ = _ := by rw [← Finset.sum_mul, vonMangoldt_sum, sq]
  have hz : (↑zeta : ArithmeticFunction ℝ) * (↑moebius : ArithmeticFunction ℝ) = 1 := by
    have hcast : (↑(↑zeta : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) =
        (↑zeta : ArithmeticFunction ℝ) := by
      ext j
      rw [intCoe_apply, natCoe_apply, natCoe_apply, Int.cast_natCast]
    rw [← hcast, ← intCoe_mul, coe_zeta_mul_moebius, intCoe_one]
  have h : (↑moebius : ArithmeticFunction ℝ) * (L * (↑zeta : ArithmeticFunction ℝ)) =
      L := by rw [mul_comm, mul_assoc, hz, mul_one]
  have ht := congrArg (fun g : ArithmeticFunction ℝ => g n) h
  change ((↑moebius : ArithmeticFunction ℝ) * (L * (↑zeta : ArithmeticFunction ℝ))) n = _ at ht
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun i j => (↑moebius : ArithmeticFunction ℝ) i * (L * (↑zeta : ArithmeticFunction ℝ)) j)] at ht
  simp only [intCoe_apply, hsum] at ht
  exact ht

/-- A lower estimate for the Möbius transform of the squared logarithm. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    let X : ℕ := 10 ^ (2 * k)
    let S := (Ico (10 ^ k) X).filter fun n =>
      n.Coprime 10 ∧ ((Nat.digits 10 n).filter fun d => d % 2 = 1).length = 2
    11 * ((k : ℝ) * 25 ^ k * Real.log X) <
      2 * ∑ n ∈ S, ∑ d ∈ n.divisors, (moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) ^ 2

/-- An upper estimate for the convolution of two von Mangoldt functions. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let X : ℕ := 10 ^ (2 * k)
    let S := (Ico (10 ^ k) X).filter fun n =>
      n.Coprime 10 ∧ ((Nat.digits 10 n).filter fun d => d % 2 = 1).length = 2
    2 * (∑ n ∈ S, (vonMangoldt * vonMangoldt) n) ≤
      9 * ((k : ℝ) * 25 ^ k * Real.log X)

/-- Count all possible bases and exponents, allowing multiple representations. -/
lemma power_count {k : ℕ} {S : Finset ℕ} (hs : ∀ n ∈ S, n < 10 ^ (2 * k)) :
    #(S.filter fun n => IsPrimePow n ∧ ¬n.Prime) ≤ 10 ^ k * (8 * k) := by
  let B := range (10 ^ k) ×ˢ range (8 * k)
  have sub : (S.filter fun n => IsPrimePow n ∧ ¬n.Prime) ⊆
      B.image (fun a => a.1 ^ a.2) := by
    intro n hn
    obtain ⟨hS, hpp, hc⟩ := mem_filter.mp hn
    obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
    have hlt := hs _ hS
    have he2 : 2 ≤ e := by
      by_contra! h
      have he1 : e = 1 := by omega
      exact hc (by simpa only [he1, pow_one] using hp)
    have hl : p < 10 ^ k := by
      by_contra! ht
      apply hlt.not_ge
      rw [Nat.mul_comm 2 k, pow_mul]
      exact (Nat.pow_le_pow_left ht 2).trans (Nat.pow_le_pow_right hp.pos he2)
    have hu : e < 8 * k := by
      by_contra! ht
      apply hlt.not_ge
      calc
        10 ^ (2 * k) = (10 ^ 2) ^ k := pow_mul _ _ _
        _ ≤ (2 ^ 8) ^ k := Nat.pow_le_pow_left (by decide) k
        _ = 2 ^ (8 * k) := (pow_mul _ _ _).symm
        _ ≤ p ^ e := (Nat.pow_le_pow_left hp.two_le _).trans
          (Nat.pow_le_pow_right hp.pos ht)
    exact mem_image.mpr ⟨(p, e), mem_product.mpr ⟨mem_range.mpr hl, mem_range.mpr hu⟩, rfl⟩
  exact (card_le_card sub).trans (card_image_le.trans (by simp [B]))

lemma scale_bound (k : ℕ) (hk : 8 ≤ k) : 144 * k * 10 ^ k ≤ 25 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    calc
      _ = (144 * (k + 1) * 10) * 10 ^ k := by ring
      _ ≤ (144 * k * 25) * 10 ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = 144 * k * 10 ^ k * 25 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

lemma log_cap (k : ℕ) : Real.log ((10 ^ (2 * k) : ℕ) : ℝ) ≤ 18 * k := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k)]

/-- Uniformly over all sets in the interval, absence of primes bounds the weight. -/
lemma weight_without_primes (k : ℕ) (hk : 8 ≤ k) (S : Finset ℕ)
    (hs : ∀ n ∈ S, n < 10 ^ (2 * k)) (hnp : ∀ n ∈ S, ¬ n.Prime) :
    (∑ n ∈ S, vonMangoldt n * Real.log n) ≤
      (k : ℝ) * 25 ^ k * Real.log ((10 ^ (2 * k) : ℕ) : ℝ) := by
  let L := Real.log ((10 ^ (2 * k) : ℕ) : ℝ)
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  let T := S.filter fun n => IsPrimePow n ∧ ¬ n.Prime
  have hcard : (#T : ℝ) ≤ 10 ^ k * (8 * (k : ℝ)) := by
    exact_mod_cast power_count hs
  have hscale : 144 * (k : ℝ) * 10 ^ k ≤ 25 ^ k := by exact_mod_cast scale_bound k hk
  calc
    _ = ∑ n ∈ T, vonMangoldt n * Real.log n := by
      symm
      apply sum_subset (filter_subset _ _)
      intro n hn hnt
      have hpp : ¬ IsPrimePow n := fun h => hnt (mem_filter.mpr ⟨hn, h, hnp n hn⟩)
      rw [vonMangoldt_eq_zero_iff.mpr hpp, zero_mul]
    _ ≤ ∑ _n ∈ T, L * L := by
      refine sum_le_sum fun n hn => ?_
      have hpos : 0 < n := IsPrimePow.pos (mem_filter.mp hn).2.1
      have hlog : Real.log n ≤ L := Real.log_le_log (by positivity)
        (by exact_mod_cast (hs n (mem_filter.mp hn).1).le)
      exact mul_le_mul (vonMangoldt_le_log.trans hlog) hlog (Real.log_natCast_nonneg n) hL
    _ = (#T : ℝ) * (L * L) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (10 ^ k * (8 * (k : ℝ))) * (L * L) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg hL hL)
    _ ≤ (10 ^ k * (8 * (k : ℝ))) * ((18 * k) * L) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (log_cap k) hL) (by positivity)
    _ = (k : ℝ) * (144 * k * 10 ^ k) * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by positivity)) hL

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a104638_c2.main := by
  rintro lower ⟨K, upper⟩
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k, hk, hmany⟩ := lower (max 8 (max K (Nat.nth Nat.Prime N)))
  have hfew := upper k (by omega)
  let X : ℕ := 10 ^ (2 * k)
  let S := (Ico (10 ^ k) X).filter fun n =>
    n.Coprime 10 ∧ ((Nat.digits 10 n).filter fun d => d % 2 = 1).length = 2
  let W : ℝ := (k : ℝ) * 25 ^ k * Real.log X
  change 11 * W < 2 * ∑ n ∈ S, ∑ d ∈ n.divisors,
    (moebius d : ℝ) * Real.log ((n / d : ℕ) : ℝ) ^ 2 at hmany
  change 2 * (∑ n ∈ S, (vonMangoldt * vonMangoldt) n) ≤ 9 * W at hfew
  simp_rw [second_mangoldt] at hmany
  rw [sum_add_distrib] at hmany
  have hex : ∃ p ∈ S, Nat.Prime p := by
    by_contra! hnp
    have hw := weight_without_primes k (by omega) S
      (fun n hn => (mem_Ico.mp (mem_filter.mp hn).1).2) hnp
    change (∑ n ∈ S, vonMangoldt n * Real.log n) ≤ W at hw
    linarith
  obtain ⟨p, hp, hpr⟩ := hex
  obtain ⟨hi, _, hdigits⟩ := mem_filter.mp hp
  have hgt : Nat.nth Nat.Prime N < p :=
    lt_of_le_of_lt (show Nat.nth Nat.Prime N ≤ k by omega)
      ((show k < 10 ^ k from Nat.lt_pow_self (by decide)).trans_le (mem_Ico.mp hi).1)
  have hidx : N < Nat.count Nat.Prime p := by
    apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp
    rwa [Nat.nth_count hpr]
  refine ⟨Nat.count Nat.Prime p + 1, ⟨by omega, ?_⟩, by omega⟩
  simpa only [OMA.S_oeis_a104638_c2.a, Nat.add_sub_cancel, Nat.nth_count hpr] using hdigits

end OMA.R_oeis_a104638_c2_R1
