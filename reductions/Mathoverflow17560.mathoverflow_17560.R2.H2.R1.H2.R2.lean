import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1
import Mathlib

-- Reduction Mathoverflow17560.mathoverflow_17560.R2.H2.R1.H2.R2 of step Mathoverflow17560.mathoverflow_17560.R2.H2.R1.H2
-- Credit: @Rahpaka
-- Source: https://mathoverflow.net/questions/17560 (question 3)

/-!
# An integer test for simultaneous powers

The finite part uses two rational cuts for each possible m. The remaining
obstructions are simultaneous visits to thin integer windows above or below
a common index. The index p approximates q times the common exponent.
The two tests use only natural arithmetic. They do not ask for any estimate
on how large a denominator must be before the visits stop.
-/

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R2

open Real

/-- Exponents approaching a common rational from above. -/
def H1 : Prop :=
  ∀ n m : ℕ, 729 < n → ¬ 3 ∣ n → 64 < m →
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ p : ℕ,
      3^(p*q) < n^(q*q) → n^(q*q) < 3^(p*q+1) →
      2^(p*q) < m^(q*q) → m^(q*q) < 2^(p*q+1) → False

/-- Exponents approaching a common rational from below. -/
def H2 : Prop :=
  ∀ n m : ℕ, 729 < n → ¬ 3 ∣ n → 64 < m →
    ∃ B : ℕ, ∀ q : ℕ, B < q → ∀ p : ℕ,
      n^(q*q) < 3^(p*q) → 3^(p*q) < 3 * n^(q*q) →
      m^(q*q) < 2^(p*q) → 2^(p*q) < 2 * m^(q*q) → False

private lemma powers {x : ℝ} {b m : ℕ} (hb : 1 < (b : ℝ)) (hm : (b : ℝ) ^ x = m)
    (p q : ℕ) :
    (m ^ q < b ^ p ↔ x * q < p) ∧ (b ^ p < m ^ q ↔ (p : ℝ) < x * q) := by
  have eq : (b : ℝ) ^ (x * q) = (m : ℝ) ^ q := by
    rw [Real.rpow_mul_natCast (by positivity), hm]
  constructor
  · rw [← Real.rpow_lt_rpow_left_iff hb, eq, Real.rpow_natCast]
    norm_cast
  · rw [← Real.rpow_lt_rpow_left_iff hb, eq, Real.rpow_natCast]
    norm_cast

private lemma comparePow {x : ℝ} {m n : ℕ} (hm : (2 : ℝ) ^ x = m)
    (hn : (3 : ℝ) ^ x = n) (p q : ℕ) :
    (m ^ q < 2 ^ p ↔ n ^ q < 3 ^ p) ∧ (2 ^ p < m ^ q ↔ 3 ^ p < n ^ q) := by
  have a := powers (b := 2) (by norm_num) (by simpa using hm : ((2 : ℕ) : ℝ) ^ x = m) p q
  have b := powers (b := 3) (by norm_num) (by simpa using hn : ((3 : ℕ) : ℝ) ^ x = n) p q
  exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

/-- The lower cut forces L < n, while the upper cut forces n < L+1. -/
private lemma squeezeGap {x : ℝ} {m n : ℕ} (hm : (2 : ℝ) ^ x = m)
    (hn : (3 : ℝ) ^ x = n) (L a b c d : ℕ)
    (cert : L^b < 3^a ∧ 2^a < m^b ∧ m^d < 2^c ∧ 3^c < (L+1)^d) : False := by
  obtain ⟨hl, ha, hc, hu⟩ := cert
  have low := hl.trans ((comparePow hm hn a b).2.mp ha)
  have high := ((comparePow hm hn c d).1.mp hc).trans hu
  rcases le_or_gt n L with h | h
  · exact (not_lt_of_ge (Nat.pow_le_pow_left h b)) low
  · exact (not_lt_of_ge (Nat.pow_le_pow_left h d)) high

/-- No simultaneous pair lies strictly between the fifth and sixth powers of three. -/
lemma finiteGap {x : ℝ} {m n : ℕ} (hm : (2 : ℝ) ^ x = m)
    (hn : (3 : ℝ) ^ x = n) (lo : 243 < n) (hi : n < 729) : False := by
  have l : 32 < m := by simpa using (comparePow hm hn 5 1).2.mpr (by simpa using lo)
  have u : m < 64 := by simpa using (comparePow hm hn 6 1).1.mpr (by simpa using hi)
  interval_cases m
  · exact squeezeGap hm hn 255 343 68 111 22 (by decide +kernel)
  · exact squeezeGap hm hn 267 117 23 173 34 (by decide +kernel)
  · exact squeezeGap hm hn 280 159 31 118 23 (by decide +kernel)
  · exact squeezeGap hm hn 292 274 53 243 47 (by decide +kernel)
  · exact squeezeGap hm hn 305 125 24 323 62 (by decide +kernel)
  · exact squeezeGap hm hn 319 572 109 21 4 (by decide +kernel)
  · exact squeezeGap hm hn 332 465 88 37 7 (by decide +kernel)
  · exact squeezeGap hm hn 346 463 87 165 31 (by decide +kernel)
  · exact squeezeGap hm hn 359 75 14 659 123 (by decide +kernel)
  · exact squeezeGap hm hn 373 124 23 426 79 (by decide +kernel)
  · exact squeezeGap hm hn 388 331 61 369 68 (by decide +kernel)
  · exact squeezeGap hm hn 402 131 24 202 37 (by decide +kernel)
  · exact squeezeGap hm hn 417 335 61 346 63 (by decide +kernel)
  · exact squeezeGap hm hn 431 127 23 1171 212 (by decide +kernel)
  · exact squeezeGap hm hn 446 261 47 661 119 (by decide +kernel)
  · exact squeezeGap hm hn 462 296 53 162 29 (by decide +kernel)
  · exact squeezeGap hm hn 477 320 57 73 13 (by decide +kernel)
  · exact squeezeGap hm hn 492 79 14 745 132 (by decide +kernel)
  · exact squeezeGap hm hn 508 329 58 312 55 (by decide +kernel)
  · exact squeezeGap hm hn 524 57 10 496 87 (by decide +kernel)
  · exact squeezeGap hm hn 540 63 11 464 81 (by decide +kernel)
  · exact squeezeGap hm hn 556 305 53 587 102 (by decide +kernel)
  · exact squeezeGap hm hn 573 185 32 318 55 (by decide +kernel)
  · exact squeezeGap hm hn 589 180 31 784 135 (by decide +kernel)
  · exact squeezeGap hm hn 606 659 113 2199 377 (by decide +kernel)
  · exact squeezeGap hm hn 623 41 7 662 113 (by decide +kernel)
  · exact squeezeGap hm hn 640 100 17 653 111 (by decide +kernel)
  · exact squeezeGap hm hn 658 697 118 254 43 (by decide +kernel)
  · exact squeezeGap hm hn 675 255 43 172 29 (by decide +kernel)
  · exact squeezeGap hm hn 693 518 87 131 22 (by decide +kernel)
  · exact squeezeGap hm hn 711 263 44 269 45 (by decide +kernel)

/-- A multiple of the exponent cannot be integral, by divisibility by three. -/
private lemma nonintegral {x : ℝ} {n : ℕ} (hx : 1 < x)
    (hn : (3 : ℝ) ^ x = n) (nd : ¬ 3 ∣ n) (q : ℕ) (hq : 0 < q) (p : ℕ) :
    (q : ℝ) * x ≠ p := by
  intro h
  have hp : 0 < p := by
    have : (0 : ℝ) < p := h ▸ mul_pos (by positivity) (by linarith)
    exact_mod_cast this
  have e : n^q = 3^p := by
    have e' := congrArg (fun t : ℝ => (3 : ℝ)^t) h
    rw [mul_comm, Real.rpow_mul_natCast (by norm_num), hn, Real.rpow_natCast] at e'
    exact_mod_cast e'
  exact nd (Nat.prime_three.dvd_of_dvd_pow (e.symm ▸ dvd_pow_self 3 hp.ne'))

/-- Dirichlet's theorem with a prescribed lower bound on the denominator. -/
private lemma near {x : ℝ} (hx : 1 < x)
    (h : ∀ q : ℕ, 0 < q → ∀ p : ℕ, (q : ℝ) * x ≠ p) (B : ℕ) :
    ∃ q p : ℕ, B < q ∧ |(q : ℝ) * x - p| * q < 1 := by
  let err (q : ℕ) := |(q : ℝ) * x - ↑(round ((q : ℝ) * x))|
  have cast (q : ℕ) (hq : 0 < q) :
      ((round ((q : ℝ) * x)).toNat : ℝ) = ↑(round ((q : ℝ) * x)) := by
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have lo := (abs_le.mp (abs_sub_round ((q : ℝ) * x))).2
    have pos : (0 : ℝ) ≤ ↑(round ((q : ℝ) * x)) := by nlinarith
    have hi : 0 ≤ round ((q : ℝ) * x) := by exact_mod_cast pos
    exact_mod_cast Int.toNat_of_nonneg hi
  obtain ⟨i, hi, least⟩ := Finset.exists_min_image (Finset.Icc 1 (B+1)) err
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hpos : 0 < err i := by
    have ip := (Finset.mem_Icc.mp hi).1
    exact abs_pos.mpr (sub_ne_zero.mpr (by rw [← cast i ip]; exact h i ip _))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / err i)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  obtain ⟨q, hq, le, close⟩ :=
    Real.exists_nat_abs_mul_sub_round_le x (Nat.cast_pos.mp hN0)
  have ep : err q ≤ 1 / ((N : ℝ) + 1) := close
  have lt : err q < err i :=
    ep.trans_lt ((div_lt_iff₀ (by positivity : (0 : ℝ) < N + 1)).mpr (by
      have := (div_lt_iff₀ hpos).mp hN
      nlinarith))
  have large : B < q := by
    by_contra! hqB
    exact (not_le.mpr lt) (least q (Finset.mem_Icc.mpr ⟨hq, by omega⟩))
  refine ⟨q, (round ((q : ℝ) * x)).toNat, large, ?_⟩
  rw [cast q hq]
  have t := (le_div_iff₀ (by positivity : (0 : ℝ) < N + 1)).mp ep
  have step : (q : ℝ) < N + 1 := by exact_mod_cast Nat.lt_succ_of_le le
  have eqpos : 0 < err q :=
    abs_pos.mpr (sub_ne_zero.mpr (by rw [← cast q hq]; exact h q hq _))
  exact (mul_lt_mul_of_pos_left step eqpos).trans_le t

private lemma shift {x : ℝ} {b m : ℕ} (hb : 1 < (b : ℝ)) (hm : (b : ℝ) ^ x = m)
    (p q : ℕ) (lt : (p : ℝ) < 1 + x * q) : b^p < b * m^q := by
  have h := Real.rpow_lt_rpow_of_exponent_lt hb lt
  rw [Real.rpow_natCast, Real.rpow_add (by linarith : 0 < (b : ℝ)), Real.rpow_one,
    Real.rpow_mul_natCast (by positivity), hm] at h
  exact_mod_cast h

theorem main : H1 → H2 → OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1.H2 := by
  intro above below n lo nd m hm
  let x := Real.log n / Real.log 3
  change (2 : ℝ) ^ x = m at hm
  have hn : (3 : ℝ) ^ x = n :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  have hn' : 729 < n := by
    rcases lt_trichotomy n 729 with h | h | h
    · exact (finiteGap hm hn (by omega) h).elim
    · exact (nd (by rw [h]; decide)).elim
    · exact h
  have hm' : 64 < m := by simpa using (comparePow hm hn 6 1).2.mpr (by simpa using hn')
  have a : ((2 : ℕ) : ℝ) ^ x = m := by simpa using hm
  have b : ((3 : ℕ) : ℝ) ^ x = n := by simpa using hn
  have hx : 1 < x := by
    simpa using (powers (b := 3) (by norm_num) b 1 1).2.mp (by simpa using (show 3 < n by omega))
  obtain ⟨A, ha⟩ := above n m hn' nd hm'
  obtain ⟨B, hb⟩ := below n m hn' nd hm'
  have ne := nonintegral hx hn nd
  obtain ⟨q, p, hq, close⟩ := near hx ne (max A B)
  have qpos : 0 < q := by omega
  have pos : (0 : ℝ) < q := by exact_mod_cast qpos
  have c : |(q : ℝ) * x * q - p * (q : ℝ)| < 1 := by
    rw [← sub_mul, abs_mul, abs_of_pos pos]
    exact close
  obtain ⟨left, right⟩ := abs_lt.mp c
  have bm := powers (b := 2) (by norm_num) a (p*q) (q*q)
  have bn := powers (b := 3) (by norm_num) b (p*q) (q*q)
  rcases lt_or_gt_of_ne (ne q qpos p) with l | g
  · have u : x * ↑(q*q) < (↑(p*q) : ℝ) := by
      push_cast
      linarith [mul_lt_mul_of_pos_right l pos]
    have v : (↑(p*q) : ℝ) < 1 + x * ↑(q*q) := by push_cast; linarith
    exact hb q (by omega) p (bn.1.mpr u) (shift (by norm_num) b _ _ v)
      (bm.1.mpr u) (shift (by norm_num) a _ _ v)
  · have u : (↑(p*q) : ℝ) < x * ↑(q*q) := by
      push_cast
      linarith [mul_lt_mul_of_pos_right g pos]
    have v : x * ↑(q*q) < (↑(p*q+1) : ℝ) := by push_cast; linarith
    exact ha q (by omega) p (bn.2.mpr u)
      ((powers (by norm_num) b (p*q+1) (q*q)).1.mpr v) (bm.2.mpr u)
      ((powers (by norm_num) a (p*q+1) (q*q)).1.mpr v)

end OMA.R_Mathoverflow17560_mathoverflow_17560_R2_H2_R1_H2_R2
