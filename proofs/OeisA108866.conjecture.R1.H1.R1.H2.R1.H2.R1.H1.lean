import OMAReductions.R_OeisA108866_conjecture_R1_H1_R1_H2_R1_H2_R1

-- Step OeisA108866.conjecture.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA108866.conjecture.R1.H1.R1.H2.R1.H2.R1
-- Credit: @huurou

/-
For every prime `p` with `300 < p ≤ 600`, we show `v_p(H_{p-1}) < 3`, so the hypothesis
`3 ≤ padicValRat p (∑ i ∈ Finset.range (p - 1), 1 / ((i + 1 : ℕ) : ℚ))` is vacuous.

Writing `p = 2 * h + 1` and pairing `k + 1` with `p - (k + 1)` gives
`H_{p-1} = p * ∑_{k=0}^{h-1} 1 / ((k + 1) * (p - (k + 1)))`.
Since `p` does not divide the common denominator `∏_{k=0}^{h-1} (k + 1) * (p - (k + 1))`,
the condition `v_p(H_{p-1}) ≥ 3` forces `p ^ 2` to divide the numerator of the paired sum.
A modular computation modulo `p * p` verified in the kernel rules out all 47 primes in `(300, 600]`.
-/

namespace OMA.Sol_OeisA108866_300_600

private lemma harmonic_pair_sum (h : ℕ) :
    (∑ i ∈ Finset.range (2 * h), (1 : ℚ) / ((i + 1 : ℕ) : ℚ)) =
      ((2 * h + 1 : ℕ) : ℚ) *
        ∑ k ∈ Finset.range h, (1 : ℚ) / (((k + 1) * (2 * h + 1 - (k + 1)) : ℕ) : ℚ) := by
  rw [two_mul, Finset.sum_range_add]
  have hrefl :
      (∑ i ∈ Finset.range h, (1 : ℚ) / ((h + i + 1 : ℕ) : ℚ)) =
        ∑ k ∈ Finset.range h, (1 : ℚ) / ((2 * h + 1 - (k + 1) : ℕ) : ℚ) := by
    rw [← Finset.sum_range_reflect (fun i => (1 : ℚ) / ((h + i + 1 : ℕ) : ℚ)) h]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have hidx : h + (h - 1 - k) + 1 = 2 * h + 1 - (k + 1) := by omega
    rw [hidx]
  rw [hrefl, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have ha : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hb : ((2 * h + 1 - (k + 1) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show 2 * h + 1 - (k + 1) ≠ 0 by omega)
  have hsum : ((2 * h + 1 - (k + 1) : ℕ) : ℚ) + ((k + 1 : ℕ) : ℚ) = ((2 * h + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel (show k + 1 ≤ 2 * h + 1 by omega)
  rw [div_add_div _ _ ha hb, one_mul, mul_one, hsum, mul_one_div, Nat.cast_mul, two_mul]

private def pairFrac (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | n + 1 =>
    let d := (n + 1) * (p - (n + 1))
    ((pairFrac p n).1 * d + (pairFrac p n).2, (pairFrac p n).2 * d)

private lemma pairFrac_den_not_dvd {p : ℕ} (hpp : p.Prime) :
    ∀ n : ℕ, n < p → ¬ p ∣ (pairFrac p n).2
  | 0, _ => hpp.not_dvd_one
  | n + 1, hn => by
    simp only [pairFrac]
    intro hd
    rcases hpp.dvd_mul.mp hd with h1 | h2
    · exact pairFrac_den_not_dvd hpp n (by omega) h1
    · rcases hpp.dvd_mul.mp h2 with h3 | h4
      · exact (Nat.le_of_dvd (by omega) h3).not_gt hn
      · exact (Nat.le_of_dvd (by omega) h4).not_gt (by omega)

private lemma pairFrac_den_ne_zero {p : ℕ} :
    ∀ n : ℕ, n < p → (pairFrac p n).2 ≠ 0
  | 0, _ => by simp [pairFrac]
  | n + 1, hn => by
    simp only [pairFrac]
    exact Nat.mul_ne_zero (pairFrac_den_ne_zero n (by omega))
      (Nat.mul_ne_zero (by omega) (by omega))

private lemma pairFrac_sum (p : ℕ) :
    ∀ n : ℕ, n < p →
      (∑ k ∈ Finset.range n, (1 : ℚ) / (((k + 1) * (p - (k + 1)) : ℕ) : ℚ)) =
        ((pairFrac p n).1 : ℚ) / ((pairFrac p n).2 : ℚ)
  | 0, _ => by simp [pairFrac]
  | n + 1, hn => by
    rw [Finset.sum_range_succ, pairFrac_sum p n (by omega)]
    have hB : ((pairFrac p n).2 : ℚ) ≠ 0 := by exact_mod_cast pairFrac_den_ne_zero n (by omega)
    have hd : (((n + 1) * (p - (n + 1)) : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.mul_ne_zero (by omega : n + 1 ≠ 0) (by omega : p - (n + 1) ≠ 0)
    rw [div_add_div _ _ hB hd, mul_one]
    simp only [pairFrac, Nat.cast_add, Nat.cast_mul]

private def strictNat (x : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.casesOn x (f 0) (fun n => f (n + 1))

private lemma strictNat_eq (x : ℕ) (f : ℕ → ℕ) : strictNat x f = f x := by
  cases x <;> rfl

private def pairMod (p m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, a, _ => a
  | n + 1, k, a, b =>
    strictNat (k + 1) fun k' =>
    strictNat (k' * (p - k')) fun d =>
    strictNat ((a * d + b) % m) fun a' =>
    strictNat ((b * d) % m) fun b' =>
      pairMod p m n k' a' b'

private lemma pairMod_eq (p m : ℕ) : ∀ n k : ℕ,
    pairMod p m n k ((pairFrac p k).1 % m) ((pairFrac p k).2 % m) = (pairFrac p (k + n)).1 % m
  | 0, _ => rfl
  | n + 1, k => by
    rw [pairMod, strictNat_eq, strictNat_eq, strictNat_eq, strictNat_eq]
    have h1 :
        ((pairFrac p k).1 % m * ((k + 1) * (p - (k + 1))) + (pairFrac p k).2 % m) % m =
          (pairFrac p (k + 1)).1 % m :=
      ((Nat.mod_modEq (pairFrac p k).1 m).mul_right _).add (Nat.mod_modEq (pairFrac p k).2 m)
    have h2 :
        ((pairFrac p k).2 % m * ((k + 1) * (p - (k + 1)))) % m =
          (pairFrac p (k + 1)).2 % m :=
      (Nat.mod_modEq (pairFrac p k).2 m).mul_right _
    have h3 : k + 1 + n = k + (n + 1) := by omega
    rw [h1, h2, pairMod_eq p m n (k + 1), h3]

private def hasSmallFactor (p : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23].any (fun q => p % q == 0)

private def checkPrime (p : ℕ) : Bool :=
  hasSmallFactor p || (strictNat (p * p) (fun m => pairMod p m (p / 2) 0 (0 % m) (1 % m)) != 0)

set_option maxRecDepth 10000 in
private lemma all_check_300_600 :
    (List.range 300).all (fun i => checkPrime (i + 301)) = true := by
  decide +kernel

end OMA.Sol_OeisA108866_300_600

open OMA.Sol_OeisA108866_300_600 in
theorem OMA.solution : OMA.R_OeisA108866_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p h300 h600 hpp _ hv
  exfalso
  have : Fact p.Prime := ⟨hpp⟩
  have hodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  set h := p / 2
  have hp_eq : p = 2 * h + 1 := by omega
  have hp_sub : p - 1 = 2 * h := by omega
  have hh_lt : h < p := by omega
  have hc : checkPrime p = true := by
    have hmem : p - 301 ∈ List.range 300 := List.mem_range.mpr (by omega)
    have h1 := List.all_eq_true.mp all_check_300_600 (p - 301) hmem
    rwa [show p - 301 + 301 = p by omega] at h1
  have hsf : hasSmallFactor p = false := by
    unfold hasSmallFactor
    rw [List.any_eq_false]
    intro q hq
    simp only [beq_iff_eq]
    intro hmod
    rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with hq1 | hqp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
  unfold checkPrime at hc
  rw [hsf, Bool.false_or, strictNat_eq, bne_iff_ne] at hc
  have hmod : (pairFrac p h).1 % (p * p) ≠ 0 := by
    have heq := pairMod_eq p (p * p) h 0
    rw [Nat.zero_add] at heq
    exact heq ▸ hc
  have hA : (pairFrac p h).1 ≠ 0 := by
    intro h0
    exact hmod (by rw [h0, Nat.zero_mod])
  have hB : (pairFrac p h).2 ≠ 0 := pairFrac_den_ne_zero h hh_lt
  have hBv : padicValNat p (pairFrac p h).2 = 0 :=
    padicValNat.eq_zero_of_not_dvd (pairFrac_den_not_dvd hpp h hh_lt)
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hAq : ((pairFrac p h).1 : ℚ) ≠ 0 := by exact_mod_cast hA
  have hBq : ((pairFrac p h).2 : ℚ) ≠ 0 := by exact_mod_cast hB
  rw [hp_sub, harmonic_pair_sum h, ← hp_eq, pairFrac_sum p h hh_lt,
    padicValRat.mul hpq (div_ne_zero hAq hBq), padicValRat.self hpp.one_lt,
    padicValRat.div hAq hBq, padicValRat.of_nat, padicValRat.of_nat, hBv] at hv
  have h2 : 2 ≤ padicValNat p (pairFrac p h).1 := by omega
  have hdvd : p * p ∣ (pairFrac p h).1 := by
    rw [← sq]
    exact (pow_dvd_pow p h2).trans pow_padicValNat_dvd
  exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
