import OMAStatements.S_oeis_a179873
import Mathlib
open Nat (totient)

namespace OMA.A179873Proof

open Finset ArithmeticFunction
open OMA.S_oeis_a179873

/-- Sum of the Moebius function over the divisors. -/
theorem sum_mu (n : ℕ) (_hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (moebius d : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply] at h
  rw [h, one_apply]

/-- Reindexing the multiples of d up to h. -/
theorem sum_multiples (f : ℕ → ℤ) (h d : ℕ) (hd : 0 < d) :
    ∑ k ∈ (Icc 1 h).filter (fun k => d ∣ k), f k = ∑ j ∈ Icc 1 (h / d), f (d * j) := by
  symm
  apply sum_bij (fun j _ => d * j)
  · intro j hj
    rw [mem_Icc] at hj
    rw [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos hd (by omega), ?_⟩, dvd_mul_right d j⟩
    exact (Nat.mul_le_mul_left d hj.2).trans (Nat.mul_div_le h d)
  · exact fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hd
  · intro k hk
    rw [mem_filter, mem_Icc] at hk
    obtain ⟨⟨hk1, hk2⟩, j, rfl⟩ := hk
    exact ⟨j, mem_Icc.2 ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hk1), (Nat.le_div_iff_mul_le hd).2 (by linarith)⟩, rfl⟩
  · intro j _
    rfl

/-- Moebius sieve for sums over the residues coprime to h. -/
theorem sieve (f : ℕ → ℤ) (h : ℕ) (hh : 0 < h) :
    ∑ k ∈ (Icc 1 h).filter (fun k => Nat.gcd k h = 1), f k
      = ∑ d ∈ h.divisors, (moebius d : ℤ) * ∑ j ∈ Icc 1 (h / d), f (d * j) := by
  have e1 : ∀ k ∈ Icc 1 h, (if Nat.gcd k h = 1 then f k else 0)
      = ∑ d ∈ h.divisors, if d ∣ k then (moebius d : ℤ) * f k else 0 := by
    intro k hk
    rw [mem_Icc] at hk
    have hg : Nat.gcd k h ≠ 0 := (Nat.gcd_pos_of_pos_left _ (by omega)).ne'
    have hdiv : h.divisors.filter (fun d => d ∣ k) = (Nat.gcd k h).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨⟨h2, h1⟩, hg⟩, fun ⟨⟨h2, h1⟩, _⟩ => ⟨⟨h1, by omega⟩, h2⟩⟩
    rw [← sum_filter, hdiv, ← sum_mul, sum_mu _ hg]
    split_ifs <;> simp
  rw [sum_filter, sum_congr rfl e1, sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter, ← mul_sum, sum_multiples f h d (Nat.pos_of_mem_divisors hd)]

theorem sum_id (e : ℕ) : 2 * ∑ j ∈ Icc 1 e, (j : ℤ) = e * (e + 1) := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

theorem sum_sq (e : ℕ) : 6 * ∑ j ∈ Icc 1 e, (j : ℤ) ^ 2 = e * (e + 1) * (2 * e + 1) := by
  induction e with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih]
    push_cast
    ring

/-- The sum of mu(d) * d over the divisors. -/
def P (h : ℕ) : ℤ := ∑ d ∈ h.divisors, (moebius d : ℤ) * (d : ℤ)

/-- The sum of mu(d) * (h/d) over the divisors, which is the totient. -/
theorem sum_mu_div (h : ℕ) (hh : 0 < h) :
    ∑ d ∈ h.divisors, (moebius d : ℤ) * ((h / d : ℕ) : ℤ) = (totient h : ℤ) := by
  have key := (sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := fun n => (totient n : ℤ))
    (g := fun n => (n : ℤ))).1 (fun n _ => by exact_mod_cast Nat.sum_totient n) h hh
  rw [← key]
  exact (Nat.sum_divisorsAntidiagonal (fun i j => (moebius i : ℤ) * (j : ℤ))).symm

theorem S1_formula (h : ℕ) (hh : 2 ≤ h) : 2 * (S1 h : ℤ) = h * totient h := by
  have e : (S1 h : ℤ) = ∑ k ∈ (Icc 1 h).filter (fun k => Nat.gcd k h = 1), (k : ℤ) := by
    unfold S1
    push_cast
    rfl
  rw [e, sieve (fun k => (k : ℤ)) h (by omega), mul_sum, ← sum_mu_div h (by omega),
    mul_sum]
  have : ∀ d ∈ h.divisors, 2 * ((moebius d : ℤ) * ∑ j ∈ Icc 1 (h / d), ((d * j : ℕ) : ℤ))
      = (h : ℤ) * ((moebius d : ℤ) * ((h / d : ℕ) : ℤ)) + (h : ℤ) * (moebius d : ℤ) := by
    intro d hd
    have hde : (d : ℤ) * ((h / d : ℕ) : ℤ) = h := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have s := sum_id (h / d)
    generalize ((h / d : ℕ) : ℤ) = E at *
    push_cast
    rw [← mul_sum]
    generalize ∑ j ∈ Icc 1 (h / d), (j : ℤ) = T at *
    rw [← hde]
    linear_combination (moebius d : ℤ) * (d : ℤ) * s
  rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← mul_sum, sum_mu h (by omega), if_neg (by omega)]
  ring

theorem S2_formula (h : ℕ) (hh : 2 ≤ h) :
    6 * (S2 h : ℤ) = 2 * h ^ 2 * totient h + h * P h := by
  have e : (S2 h : ℤ) = ∑ k ∈ (Icc 1 h).filter (fun k => Nat.gcd k h = 1), (k : ℤ) ^ 2 := by
    unfold S2
    push_cast
    rfl
  rw [e, sieve (fun k => (k : ℤ) ^ 2) h (by omega), mul_sum, ← sum_mu_div h (by omega),
    P, mul_sum, mul_sum]
  have : ∀ d ∈ h.divisors, 6 * ((moebius d : ℤ) * ∑ j ∈ Icc 1 (h / d), ((d * j : ℕ) : ℤ) ^ 2)
      = 2 * (h : ℤ) ^ 2 * ((moebius d : ℤ) * ((h / d : ℕ) : ℤ))
        + (h : ℤ) * ((moebius d : ℤ) * (d : ℤ)) + 3 * (h : ℤ) ^ 2 * (moebius d : ℤ) := by
    intro d hd
    have hde : (d : ℤ) * ((h / d : ℕ) : ℤ) = h := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    have s := sum_sq (h / d)
    generalize ((h / d : ℕ) : ℤ) = E at *
    push_cast
    simp only [mul_pow]
    rw [← mul_sum]
    generalize ∑ j ∈ Icc 1 (h / d), (j : ℤ) ^ 2 = T at *
    rw [← hde]
    linear_combination (moebius d : ℤ) * (d : ℤ) ^ 2 * s
  rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, sum_mu h (by omega), if_neg (by omega)]
  ring

/-- P(h) = product over the prime factors of (1 - p). -/
theorem P_eq (h : ℕ) (hh : 0 < h) : P h = ∏ p ∈ h.primeFactors, (1 - (p : ℤ)) := by
  set r : ℕ := ∏ p ∈ h.primeFactors, p with hr
  have hrdvd : r ∣ h := Nat.prod_primeFactors_dvd h
  have hrsq : Squarefree r := by
    rw [hr, ← Nat.radical_eq_prod_primeFactors]
    exact UniqueFactorizationMonoid.squarefree_radical
  have hrpf : r.primeFactors = h.primeFactors :=
    Nat.primeFactors_prod_primeFactors h
  have key := IsMultiplicative.prodPrimeFactors_one_sub_of_squarefree
    (R := ℤ) ((ArithmeticFunction.id : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)
    (isMultiplicative_id.natCast) hrsq
  simp only [natCoe_apply, id_apply] at key
  rw [hrpf] at key
  rw [key, P]
  symm
  apply sum_subset (Nat.divisors_subset_of_dvd hh.ne' hrdvd)
  intro d hd hd'
  have hdh : d ∣ h := Nat.dvd_of_mem_divisors hd
  have hnsq : ¬ Squarefree d := by
    intro hsq
    apply hd'
    rw [Nat.mem_divisors]
    refine ⟨?_, hrsq.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq, hr]
    exact prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hdh hh.ne')
  rw [moebius_eq_zero_of_not_squarefree hnsq]
  simp

/-- For h ≥ 1 with integer antiharmonic mean v, 3v - 2h = ±1. -/
theorem key3 (h : ℕ) (hh : 1 ≤ h) (v : ℕ) (hv : v * S1 h = S2 h) :
    (3 * v : ℤ) - 2 * h = 1 ∨ (3 * v : ℤ) - 2 * h = -1 := by
  rcases Nat.lt_or_ge h 2 with h1 | h2
  · have : h = 1 := by omega
    subst this
    have a1 : S1 1 = 1 := by decide
    have a2 : S2 1 = 1 := by decide
    rw [a1, a2] at hv
    left
    have : v = 1 := by omega
    subst this
    norm_num
  · have f1 := S1_formula h h2
    have f2 := S2_formula h h2
    have hvz : (v : ℤ) * (S1 h : ℤ) = (S2 h : ℤ) := mod_cast hv
    rw [P_eq h (by omega)] at f2
    set Q : ℕ := ∏ p ∈ h.primeFactors, (p - 1) with hQ
    set m : ℕ := h / ∏ p ∈ h.primeFactors, p with hm
    have hphi : totient h = m * Q := Nat.totient_eq_div_primeFactors_mul h
    have hQpos : 0 < Q := by
      apply prod_pos
      intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    have hprod : ∏ p ∈ h.primeFactors, (1 - (p : ℤ)) = (-1) ^ h.primeFactors.card * (Q : ℤ) := by
      rw [hQ, Nat.cast_prod, ← prod_const, ← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      have := (Nat.prime_of_mem_primeFactors hp).one_le
      push_cast [this]
      ring
    rw [hprod, hphi] at f2
    rw [hphi] at f1
    push_cast at f1 f2
    have hh0 : (h : ℤ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    have hQ0 : (Q : ℤ) ≠ 0 := by exact_mod_cast hQpos.ne'
    have key : (m : ℤ) * (3 * v - 2 * h) = (-1) ^ h.primeFactors.card := by
      apply mul_left_cancel₀ hQ0
      apply mul_left_cancel₀ hh0
      linear_combination -(3 * (v : ℤ)) * f1 + f2 + 6 * hvz
    rcases neg_one_pow_eq_or ℤ h.primeFactors.card with e | e
    · rw [e] at key
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' key with k | k
      · left; exact k.2
      · right; exact k.2
    · rw [e] at key
      have key' : (m : ℤ) * (-(3 * v - 2 * h)) = 1 := by linarith
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' key' with k | k
      · right; linarith [k.2]
      · left; linarith [k.2]

theorem S1_pos (h : ℕ) (hh : 1 ≤ h) : 0 < S1 h := by
  have hm : 1 ∈ (Icc 1 h).filter (fun k => Nat.gcd k h = 1) := by
    simp [hh]
  unfold S1
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, hm, Nat.one_pos⟩

theorem prime_mem (p : ℕ) (hp : p.Prime) (hp3 : p % 3 = 2) : p ∈ H := by
  refine ⟨hp.one_le, ⟨(2 * p - 1) / 3, ?_⟩⟩
  have hv3 : 3 * (((2 * p - 1) / 3 : ℕ) : ℤ) = 2 * p - 1 := by
    have : 3 * ((2 * p - 1) / 3) + 1 = 2 * p := by omega
    have : (3 : ℤ) * ((2 * p - 1) / 3 : ℕ) + 1 = 2 * p := mod_cast this
    linarith
  generalize (2 * p - 1) / 3 = v at hv3
  have f1 := S1_formula p hp.two_le
  have f2 := S2_formula p hp.two_le
  rw [P_eq p hp.pos, hp.primeFactors, prod_singleton] at f2
  rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le] at f1 f2
  push_cast at f1 f2
  have : (6 : ℤ) * ((v : ℤ) * (S1 p : ℤ)) = 6 * (S2 p : ℤ) := by
    linear_combination (3 * (v : ℤ)) * f1 - f2 + (p : ℤ) * ((p : ℤ) - 1) * hv3
  have : (v : ℤ) * (S1 p : ℤ) = (S2 p : ℤ) := by linarith
  have : v * S1 p = S2 p := mod_cast this
  rw [← this, mul_comm]

theorem H_infinite : H.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p, hpN, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (3 * N + 3) (q := 3) (a := 2)
    (by norm_num) (by norm_num)
  exact ⟨p, prime_mem p hp hmod, by omega⟩

/-- The term a(n) satisfies 3 a(n) - 2 h(n) = ±1. -/
theorem term (n : ℕ) : (3 * a n : ℤ) - 2 * h n = 1 ∨ (3 * a n : ℤ) - 2 * h n = -1 := by
  have hm : h n ∈ H := Nat.nth_mem_of_infinite H_infinite (n - 1)
  obtain ⟨h1, c, hc⟩ := hm
  have hpos := S1_pos (h n) h1
  have ha : a n = c := by
    unfold a
    rw [hc, Nat.mul_div_cancel_left _ hpos]
  rw [ha]
  exact key3 (h n) h1 c (by rw [hc, mul_comm])

end OMA.A179873Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a179873.main := by
  intro n hn
  have t1 := OMA.A179873Proof.term n
  have t2 := OMA.A179873Proof.term (n + 1)
  have hlt : OMA.S_oeis_a179873.h n < OMA.S_oeis_a179873.h (n + 1) := by
    unfold OMA.S_oeis_a179873.h
    apply Nat.nth_strictMono OMA.A179873Proof.H_infinite
    omega
  have hlt' : (OMA.S_oeis_a179873.h n : ℤ) < OMA.S_oeis_a179873.h (n + 1) :=
    mod_cast hlt
  refine ⟨?_, ?_⟩
  · have : (OMA.S_oeis_a179873.a n : ℤ) ≤ OMA.S_oeis_a179873.a (n + 1) := by omega
    exact_mod_cast this
  · rw [Nat.odd_iff]
    omega
