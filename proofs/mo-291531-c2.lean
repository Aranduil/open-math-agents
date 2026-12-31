import OMAStatements.S_mo_291531_c2
import Mathlib

/-!
Proof of the corrected edition of mo-291531.

Outline. Let `h = (p-1)/2`. In `F_p`, `1/j = -2 C(p, 2j)/p` for `1 ≤ j ≤ h`, so the difference of
the two sums is `-2 (e_1 - e_3)`, where `p e_t` is the sum of `C(p, 2j)` over `j ≡ t (mod 5)`.
These binomial sums are read off from `(1 + η)^p + (1 - η)^p` for the four primitive fifth roots
of unity `η`, in the ring `(ℤ/p²)[ζ]` (ζ a root of the fifth cyclotomic polynomial).
Both powers are computed modulo `p²`:
`1 + η = η³ (η² + η³)`, `(1 - η)⁴ = 5 η² (η + η⁴)²`, the two numbers `η + η⁴`, `η² + η³` are
roots of `x² + x = 1`, and `x^p = F_p x - F_(p-1)` for such a root. Comparing with
`x^p ≡ x` or `-1 - x` modulo `p` gives `p ∣ F_(p ∓ 1)` and `F_p ≡ ±1`, and Cassini's identity
gives `F_p` modulo `p²`. The fourth root is taken through the unit `(1 - η^p)⁴`.
The long polynomial cofactors of the last step were found by computer algebra (division by
`1 + ζ + ζ² + ζ³ + ζ⁴`); Lean checks them with `ring`.
No table of Lerch-type identities is used.
-/

open Finset

namespace Mo291531

section generic
variable {S : Type} [CommRing S]

theorem root_five (η : S) (hN : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 = 0) : η ^ 5 = 1 := by
  linear_combination (η - 1) * hN

theorem root_two (η : S) (hN : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 = 0) :
    1 + η ^ 2 + (η ^ 2) ^ 2 + (η ^ 2) ^ 3 + (η ^ 2) ^ 4 = 0 := by
  linear_combination (η^4 - η^3 + η^2 - η + 1) * hN

theorem root_three (η : S) (hN : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 = 0) :
    1 + η ^ 3 + (η ^ 3) ^ 2 + (η ^ 3) ^ 3 + (η ^ 3) ^ 4 = 0 := by
  linear_combination (η^8 - η^7 + η^5 - η^4 + η^3 - η + 1) * hN

theorem root_four (η : S) (hN : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 = 0) :
    1 + η ^ 4 + (η ^ 4) ^ 2 + (η ^ 4) ^ 3 + (η ^ 4) ^ 4 = 0 := by
  linear_combination (η^12 - η^11 + η^8 - η^6 + η^4 - η + 1) * hN

theorem gold_one (η : S) (hN : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 = 0) :
    (η + η ^ 4) ^ 2 + (η + η ^ 4) = 1 := by
  linear_combination (2 + η ^ 3) * root_five η hN + hN

theorem gold_two (η : S) (hN : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 = 0) :
    (η ^ 2 + η ^ 3) ^ 2 + (η ^ 2 + η ^ 3) = 1 := by
  linear_combination (2 + η) * root_five η hN + hN

theorem quart (η : S) (hN : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 = 0) :
    (1 - η) ^ 4 = 5 * η ^ 2 * (η + η ^ 4) ^ 2 := by
  linear_combination (-5*η^6 + 5*η^5 - 10*η^3 + 10*η^2 - 5*η + 1) * hN

/-- Odd powers of a root of `x ^ 2 + x = 1` through Fibonacci numbers. -/
theorem fib_pow_aux (x : S) (hx : x ^ 2 + x = 1) (n : ℕ) :
    x ^ (2 * n + 1) = (Nat.fib (2 * n + 1) : S) * x - (Nat.fib (2 * n) : S) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have f2 : Nat.fib (2 * n + 2) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := Nat.fib_add_two
    have f3 : Nat.fib (2 * n + 1 + 2) = Nat.fib (2 * n + 1) + Nat.fib (2 * n + 2) := Nat.fib_add_two
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, show 2 * (n + 1) = 2 * n + 2 by ring, pow_add,
      ih, f3, f2]
    push_cast
    linear_combination ((Nat.fib (2 * n + 1) : S) * x - (Nat.fib (2 * n) : S) - (Nat.fib (2 * n + 1) : S)) * hx

theorem fib_pow (x : S) (hx : x ^ 2 + x = 1) (n : ℕ) (hn : n % 2 = 1) :
    x ^ n = (Nat.fib n : S) * x - (Nat.fib (n - 1) : S) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  simpa using fib_pow_aux x hx m

theorem sum_range_two_mul (f : ℕ → S) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

/-- The even part of the binomial expansion, sorted by the residue of the index mod 5. -/
theorem binom_split (η : S) (h5 : η ^ 5 = 1) (h : ℕ) :
    (1 + η) ^ (2 * h + 1) + (1 - η) ^ (2 * h + 1) =
      2 + 2 * ∑ t ∈ range 5,
        ((∑ j ∈ (Icc 1 h).filter (fun j => j % 5 = t), (2 * h + 1).choose (2 * j) : ℕ) : S) *
          η ^ (2 * t) := by
  have e1 : (1 + η) ^ (2 * h + 1) + (1 - η) ^ (2 * h + 1) =
      ∑ m ∈ range (2 * (h + 1)), (η ^ m + (-η) ^ m) * ((2 * h + 1).choose m : S) := by
    rw [show (1 : S) + η = η + 1 by ring, show (1 : S) - η = -η + 1 by ring, add_pow, add_pow,
      ← sum_add_distrib, show 2 * h + 1 + 1 = 2 * (h + 1) by ring]
    refine sum_congr rfl fun m _ => ?_
    simp only [one_pow, mul_one]; ring
  have e2 : ∀ j, (η ^ (2 * j) + (-η) ^ (2 * j)) * ((2 * h + 1).choose (2 * j) : S) +
      (η ^ (2 * j + 1) + (-η) ^ (2 * j + 1)) * ((2 * h + 1).choose (2 * j + 1) : S) =
      2 * (((2 * h + 1).choose (2 * j) : S) * η ^ (2 * j)) := by
    intro j
    rw [Even.neg_pow (even_two_mul j), Odd.neg_pow (odd_two_mul_add_one j)]; ring
  have h25 : (η ^ 2) ^ 5 = 1 := by rw [← pow_mul, mul_comm, pow_mul, h5, one_pow]
  rw [e1, sum_range_two_mul]
  simp only [e2]
  rw [← mul_sum, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), Ico_add_one_right_eq_Icc]
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_zero, pow_zero, mul_one, zero_add]
  rw [← sum_fiberwise_of_maps_to (g := fun j => j % 5) (t := range 5)
    (fun j _ => mem_range.2 (Nat.mod_lt _ (by norm_num)))]
  have e3 : ∀ t ∈ range 5, ∑ j ∈ (Icc 1 h).filter (fun j => j % 5 = t),
      ((2 * h + 1).choose (2 * j) : S) * η ^ (2 * j) =
      ((∑ j ∈ (Icc 1 h).filter (fun j => j % 5 = t), (2 * h + 1).choose (2 * j) : ℕ) : S) *
          η ^ (2 * t) := by
    intro t _
    rw [Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    rw [pow_mul, pow_eq_pow_mod j h25, (mem_filter.1 hj).2, ← pow_mul]
  rw [sum_congr rfl e3]
  ring

end generic

section powers
variable {S : Type} [CommRing S]

theorem int_dvd_of_sq_dvd_mul (p k : ℤ) (hp : p ≠ 0) (h : p ^ 2 ∣ p * k) : p ∣ k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, mul_left_cancel₀ hp (by linear_combination hc)⟩

theorem cassini (n : ℕ) :
    ((Nat.fib (n + 1) : ℤ)) ^ 2 - Nat.fib (n + 1) * Nat.fib n - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 by ring, Nat.fib_add_two, pow_succ]
    push_cast
    linear_combination -ih

theorem frob (p : ℕ) (hp : p.Prime) (a b : S) :
    ∃ μ, (a + b) ^ p = a ^ p + b ^ p + (p : S) * μ := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp a b
  exact ⟨a * b * r, by rw [hr]; ring⟩

/-- Fibonacci facts for `p ≡ ±1 (mod 5)`, read off from `(ζ + ζ⁴) ^ p` modulo `p`. -/
theorem fib_plus (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (ζ : S)
    (hN : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hP : (p : S) ^ 2 = 0)
    (hE : ∀ a b c d : ℤ, (a : S) + b * ζ + c * ζ ^ 2 + d * ζ ^ 3 = 0 →
      (p : ℤ) ^ 2 ∣ a ∧ (p : ℤ) ^ 2 ∣ c)
    (hr : ζ ^ p = ζ ∨ ζ ^ p = ζ ^ 4) :
    p ∣ Nat.fib (p - 1) ∧ ∀ x : S, x ^ 2 + x = 1 →
      2 * x ^ p = x * (2 - (p : S) * ((Nat.fib (p - 1) / p : ℕ) : S) * (1 + 2 * x)) := by
  have z5 := root_five ζ hN
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨μ, hμ⟩ := frob p hp ζ (ζ ^ 4)
  have hk : ζ ^ p + (ζ ^ 4) ^ p = ζ + ζ ^ 4 := by
    have e : (ζ ^ 4) ^ p = (ζ ^ p) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [e]
    rcases hr with h | h
    · rw [h]
    · rw [h]; linear_combination (ζ ^ 11 + ζ ^ 6 + ζ) * z5
  have eq1 : (Nat.fib p : S) * (ζ + ζ ^ 4) - (Nat.fib (p - 1) : S) = ζ + ζ ^ 4 + (p : S) * μ := by
    rw [← fib_pow _ (gold_one ζ hN) p hodd, hμ, hk]
  have hx := hE (-((p : ℤ) * (Nat.fib p - 1)) - p * Nat.fib (p - 1)) 0
    (-((p : ℤ) * (Nat.fib p - 1))) (-((p : ℤ) * (Nat.fib p - 1)))
    (by push_cast; linear_combination (p : S) * eq1 + μ * hP - (p : S) * ((Nat.fib p : S) - 1) * hN)
  have d1 : (p : ℤ) ∣ Nat.fib p - 1 := by
    apply int_dvd_of_sq_dvd_mul _ _ hp0
    have := hx.2
    rwa [dvd_neg] at this
  have d2 : (p : ℤ) ∣ Nat.fib (p - 1) := by
    have h1 : (p : ℤ) ∣ (Nat.fib p - 1) + Nat.fib (p - 1) := by
      apply int_dvd_of_sq_dvd_mul _ _ hp0
      have := hx.1
      rw [show -((p : ℤ) * (Nat.fib p - 1)) - p * Nat.fib (p - 1) =
        -(p * ((Nat.fib p - 1) + Nat.fib (p - 1))) by ring, dvd_neg] at this
      exact this
    exact (dvd_add_right d1).1 h1
  have d3 : p ∣ Nat.fib (p - 1) := Int.natCast_dvd_natCast.1 d2
  refine ⟨d3, fun x hx2 => ?_⟩
  obtain ⟨c, hc⟩ := d1
  have hΦ : Nat.fib (p - 1) = p * (Nat.fib (p - 1) / p) := (Nat.mul_div_cancel' d3).symm
  generalize Nat.fib (p - 1) / p = Φ at hΦ ⊢
  have cas := cassini (p - 1)
  have hF : (Nat.fib p : ℤ) = 1 + p * c := by linear_combination hc
  rw [show p - 1 + 1 = p by have := hp.two_le; omega, hΦ,
    Even.neg_one_pow (by rw [Nat.even_iff]; omega), hF] at cas
  push_cast at cas
  have hc2 : (2 * c - Φ : ℤ) = -(p : ℤ) * (c ^ 2 - c * Φ - Φ ^ 2) :=
    mul_left_cancel₀ hp0 (by linear_combination cas)
  have hFS : (Nat.fib p : S) = 1 + (p : S) * (c : S) := by
    have := congrArg (Int.cast : ℤ → S) hF
    push_cast at this
    exact this
  have hc2S : (2 * (c : S) - (Φ : S)) = -(p : S) * ((c : S) ^ 2 - c * Φ - (Φ : S) ^ 2) := by
    have := congrArg (Int.cast : ℤ → S) hc2
    push_cast at this
    exact this
  have hΦS : (Nat.fib (p - 1) : S) = (p : S) * (Φ : S) := by rw [hΦ]; push_cast; ring
  rw [fib_pow x hx2 p hodd, hΦS, hFS]
  linear_combination (p : S) * x * hc2S - x * ((c : S) ^ 2 - c * Φ - (Φ : S) ^ 2) * hP +
    2 * (p : S) * Φ * hx2

/-- Fibonacci facts for `p ≡ ±2 (mod 5)`. -/
theorem fib_minus (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (ζ : S)
    (hN : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hP : (p : S) ^ 2 = 0)
    (hE : ∀ a b c d : ℤ, (a : S) + b * ζ + c * ζ ^ 2 + d * ζ ^ 3 = 0 →
      (p : ℤ) ^ 2 ∣ a ∧ (p : ℤ) ^ 2 ∣ c)
    (hr : ζ ^ p = ζ ^ 2 ∨ ζ ^ p = ζ ^ 3) :
    p ∣ Nat.fib (p + 1) ∧ ∀ x : S, x ^ 2 + x = 1 →
      2 * x ^ p = (-1 - x) *
        (2 - (p : S) * ((Nat.fib (p + 1) / p : ℕ) : S) * (1 + 2 * (-1 - x))) := by
  have z5 := root_five ζ hN
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨μ, hμ⟩ := frob p hp ζ (ζ ^ 4)
  have hk : ζ ^ p + (ζ ^ 4) ^ p = ζ ^ 2 + ζ ^ 3 := by
    have e : (ζ ^ 4) ^ p = (ζ ^ p) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]
    rw [e]
    rcases hr with h | h
    · rw [h]; linear_combination ζ ^ 3 * z5
    · rw [h]; linear_combination (ζ ^ 7 + ζ ^ 2) * z5
  have eq1 : (Nat.fib p : S) * (ζ + ζ ^ 4) - (Nat.fib (p - 1) : S) =
      ζ ^ 2 + ζ ^ 3 + (p : S) * μ := by
    rw [← fib_pow _ (gold_one ζ hN) p hodd, hμ, hk]
  have hx := hE (-((p : ℤ) * (Nat.fib p + Nat.fib (p - 1)))) 0
    (-((p : ℤ) * (Nat.fib p + 1))) (-((p : ℤ) * (Nat.fib p + 1)))
    (by push_cast; linear_combination (p : S) * eq1 + μ * hP - (p : S) * (Nat.fib p : S) * hN)
  have d1 : (p : ℤ) ∣ Nat.fib p + 1 := by
    apply int_dvd_of_sq_dvd_mul _ _ hp0
    have := hx.2
    rwa [dvd_neg] at this
  have hsum : Nat.fib (p + 1) = Nat.fib (p - 1) + Nat.fib p := by
    have := Nat.fib_add_two (n := p - 1)
    rwa [show p - 1 + 2 = p + 1 by have := hp.two_le; omega,
      show p - 1 + 1 = p by have := hp.two_le; omega] at this
  have d2 : (p : ℤ) ∣ Nat.fib (p + 1) := by
    apply int_dvd_of_sq_dvd_mul _ _ hp0
    have := hx.1
    rw [dvd_neg] at this
    rw [hsum]; push_cast
    rwa [add_comm] at this
  have d3 : p ∣ Nat.fib (p + 1) := Int.natCast_dvd_natCast.1 d2
  refine ⟨d3, fun x hx2 => ?_⟩
  obtain ⟨c, hc⟩ := d1
  have hΦ : Nat.fib (p + 1) = p * (Nat.fib (p + 1) / p) := (Nat.mul_div_cancel' d3).symm
  generalize Nat.fib (p + 1) / p = Φ at hΦ ⊢
  have hF : (Nat.fib p : ℤ) = -1 + p * c := by linear_combination hc
  have hF' : (Nat.fib (p - 1) : ℤ) = p * Φ - Nat.fib p := by
    have := congrArg (Nat.cast : ℕ → ℤ) (hsum.symm.trans hΦ)
    push_cast at this
    linear_combination this
  have cas := cassini (p - 1)
  rw [show p - 1 + 1 = p by have := hp.two_le; omega, hF',
    Even.neg_one_pow (by rw [Nat.even_iff]; omega), hF] at cas
  have hc2 : (2 * c + Φ : ℤ) = (p : ℤ) * (c ^ 2 + c * Φ - Φ ^ 2) :=
    mul_left_cancel₀ hp0 (by linear_combination -cas)
  have hFS : (Nat.fib p : S) = -1 + (p : S) * (c : S) := by
    have := congrArg (Int.cast : ℤ → S) hF
    push_cast at this
    exact this
  have hF'S : (Nat.fib (p - 1) : S) = (p : S) * (Φ : S) - (Nat.fib p : S) := by
    have := congrArg (Int.cast : ℤ → S) hF'
    push_cast at this
    exact this
  have hc2S : (2 * (c : S) + (Φ : S)) = (p : S) * ((c : S) ^ 2 + c * Φ - (Φ : S) ^ 2) := by
    have := congrArg (Int.cast : ℤ → S) hc2
    push_cast at this
    exact this
  rw [fib_pow x hx2 p hodd, hF'S, hFS]
  linear_combination (p : S) * (x + 1) * hc2S + (x + 1) * ((c : S) ^ 2 + c * Φ - (Φ : S) ^ 2) * hP +
    2 * (p : S) * Φ * hx2

/-- The two `p`-th powers modulo `p ^ 2`, for a fifth root of unity `η` with `η ^ p = κ`. -/
theorem H_gen (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (η κ Q Φ i5 : S)
    (hN : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 = 0) (hNκ : 1 + κ + κ ^ 2 + κ ^ 3 + κ ^ 4 = 0)
    (hκ : η ^ p = κ) (hP : (p : S) ^ 2 = 0) (h5 : (5 : S) ^ p = 5 * (1 + p * Q))
    (hi : 5 * i5 = 1)
    (h1 : 2 * (η + η ^ 4) ^ p = (κ + κ ^ 4) * (2 - p * Φ * (1 + 2 * (κ + κ ^ 4))))
    (h2 : 2 * (η ^ 2 + η ^ 3) ^ p = (κ ^ 2 + κ ^ 3) * (2 - p * Φ * (1 + 2 * (κ ^ 2 + κ ^ 3)))) :
    16 * ((1 + η) ^ p + (1 - η) ^ p) =
      32 + 4 * p * (Q * (1 - κ) + Φ * (1 + 2 * κ + 2 * κ ^ 4) * (1 + 3 * κ)) := by
  have z5 := root_five η hN
  have k5 := root_five κ hNκ
  have e1 : (1 + η) ^ p = κ ^ 3 * (η ^ 2 + η ^ 3) ^ p := by
    have : (1 : S) + η = η ^ 3 * (η ^ 2 + η ^ 3) := by linear_combination (-(1 + η)) * z5
    rw [this, mul_pow, ← pow_mul, mul_comm 3 p, pow_mul, hκ]
  have e2 : 2 * (1 + η) ^ p = (1 + κ) * (2 - p * Φ * (1 + 2 * (κ ^ 2 + κ ^ 3))) := by
    rw [e1]
    linear_combination κ ^ 3 * h2 + (1 + κ) * (2 - p * Φ * (1 + 2 * (κ ^ 2 + κ ^ 3))) * k5
  obtain ⟨μ, hμ'⟩ := frob p hp 1 (-η)
  have hμ : (1 - η) ^ p = 1 - κ + p * μ := by
    rw [sub_eq_add_neg, hμ', one_pow, Odd.neg_pow (Nat.odd_iff.2 hodd), hκ]; ring
  have t0 : ((1 - η) ^ p) ^ 4 = ((1 - η) ^ 4) ^ p := by rw [← pow_mul, mul_comm, pow_mul]
  have t1 : (η ^ 2) ^ p = κ ^ 2 := by rw [← hκ, ← pow_mul, mul_comm, pow_mul]
  have t2 : ((η + η ^ 4) ^ 2) ^ p = ((η + η ^ 4) ^ p) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  have a4 : 4 * ((1 - η) ^ p) ^ 4 =
      5 * (1 + p * Q) * κ ^ 2 * ((κ + κ ^ 4) * (2 - p * Φ * (1 + 2 * (κ + κ ^ 4)))) ^ 2 := by
    rw [t0, quart η hN, mul_pow, mul_pow, t1, t2, h5, ← h1]; ring
  have b4 := quart κ hNκ
  have a4' : 4 * ((1 - κ) + p * μ) ^ 4 =
      (1 + p * Q) * (1 - κ) ^ 4 * (2 - p * Φ * (1 + 2 * (κ + κ ^ 4))) ^ 2 := by
    rw [← hμ, a4, b4]; ring
  have E1 : 16 * (1 - κ) ^ 3 * p * μ =
      4 * (1 - κ) ^ 4 * p * (Q - Φ * (1 + 2 * (κ + κ ^ 4))) := by
    linear_combination a4' + ((1 - κ)^4*p*Q*(1 + 2 * (κ + κ ^ 4))^2*Φ^2
      - 4*(1 - κ)^4*Q*(1 + 2 * (κ + κ ^ 4))*Φ + (1 - κ)^4*(1 + 2 * (κ + κ ^ 4))^2*Φ^2
      - 24*(1 - κ)^2*μ^2 - 16*(1 - κ)*p*μ^3 - 4*p^2*μ^4) * hP
  have hBu : (1 - κ) ^ 4 * (i5 * κ ^ 3 * (κ + κ ^ 4 + 1) ^ 2) = 1 := by
    linear_combination (i5 * κ ^ 3 * (κ + κ ^ 4 + 1) ^ 2) * b4 +
      κ ^ 5 * ((κ + κ ^ 4) * (κ + κ ^ 4 + 1)) ^ 2 * hi +
      ((κ + κ ^ 4) * (κ + κ ^ 4 + 1)) ^ 2 * k5 +
      ((κ + κ ^ 4) * (κ + κ ^ 4 + 1) + 1) * gold_one κ hNκ
  have E2 : 16 * p * μ = 4 * (1 - κ) * p * (Q - Φ * (1 + 2 * (κ + κ ^ 4))) := by
    linear_combination (i5 * κ ^ 3 * (κ + κ ^ 4 + 1) ^ 2 * (1 - κ)) * E1 -
      (16 * p * μ - 4 * (1 - κ) * p * (Q - Φ * (1 + 2 * (κ + κ ^ 4)))) * hBu
  linear_combination 8 * e2 + 16 * hμ + E2 - 16 * (1 + κ) * p * Φ * hNκ

end powers

/-- Sum of the binomial coefficients `C(p, 2j)` over `1 ≤ j ≤ (p-1)/2`, `j ≡ t (mod 5)`. -/
def Ebin (p t : ℕ) : ℕ :=
  ∑ j ∈ (Icc 1 ((p - 1) / 2)).filter (fun j => j % 5 = t), p.choose (2 * j)

/-- The same sum with every term divided by `p`. -/
def ebin (p t : ℕ) : ℕ :=
  ∑ j ∈ (Icc 1 ((p - 1) / 2)).filter (fun j => j % 5 = t), p.choose (2 * j) / p

section sums
variable {S : Type} [CommRing S]

theorem binom_split' (η : S) (h5 : η ^ 5 = 1) (p : ℕ) (hodd : p % 2 = 1) :
    (1 + η) ^ p + (1 - η) ^ p = 2 + 2 * ∑ t ∈ range 5, (Ebin p t : S) * η ^ (2 * t) := by
  obtain ⟨h, rfl⟩ : ∃ h, p = 2 * h + 1 := ⟨p / 2, by omega⟩
  have e : (2 * h + 1 - 1) / 2 = h := by omega
  unfold Ebin
  rw [e]
  exact binom_split η h5 h

theorem H_one (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (η Q Φ i5 : S)
    (hN : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 = 0) (hη : η ^ p = η) (hP : (p : S) ^ 2 = 0)
    (h5 : (5 : S) ^ p = 5 * (1 + p * Q)) (hi : 5 * i5 = 1)
    (U : ∀ x : S, x ^ 2 + x = 1 → 2 * x ^ p = x * (2 - (p : S) * Φ * (1 + 2 * x))) :
    16 * ((1 + η) ^ p + (1 - η) ^ p) =
      32 + 4 * p * (Q * (1 - η) + Φ * (1 + 2 * η + 2 * η ^ 4) * (1 + 3 * η)) :=
  H_gen p hp hodd η η Q Φ i5 hN hN hη hP h5 hi (U _ (gold_one η hN)) (U _ (gold_two η hN))

theorem H_four (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (η Q Φ i5 : S)
    (hN : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 = 0) (hη : η ^ p = η ^ 4) (hP : (p : S) ^ 2 = 0)
    (h5 : (5 : S) ^ p = 5 * (1 + p * Q)) (hi : 5 * i5 = 1)
    (U : ∀ x : S, x ^ 2 + x = 1 → 2 * x ^ p = x * (2 - (p : S) * Φ * (1 + 2 * x))) :
    16 * ((1 + η) ^ p + (1 - η) ^ p) =
      32 + 4 * p * (Q * (1 - η ^ 4) + Φ * (1 + 2 * η ^ 4 + 2 * (η ^ 4) ^ 4) * (1 + 3 * η ^ 4)) := by
  have z5 := root_five η hN
  have e1 : η ^ 4 + (η ^ 4) ^ 4 = η + η ^ 4 := by linear_combination (η ^ 11 + η ^ 6 + η) * z5
  have e2 : (η ^ 4) ^ 2 + (η ^ 4) ^ 3 = η ^ 2 + η ^ 3 := by
    linear_combination (η ^ 3 + η ^ 7 + η ^ 2) * z5
  refine H_gen p hp hodd η (η ^ 4) Q Φ i5 hN (root_four η hN) hη hP h5 hi ?_ ?_
  · rw [e1]; exact U _ (gold_one η hN)
  · rw [e2]; exact U _ (gold_two η hN)

theorem H_two (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (η Q Φ i5 : S)
    (hN : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 = 0) (hη : η ^ p = η ^ 2) (hP : (p : S) ^ 2 = 0)
    (h5 : (5 : S) ^ p = 5 * (1 + p * Q)) (hi : 5 * i5 = 1)
    (U : ∀ x : S, x ^ 2 + x = 1 →
      2 * x ^ p = (-1 - x) * (2 - (p : S) * Φ * (1 + 2 * (-1 - x)))) :
    16 * ((1 + η) ^ p + (1 - η) ^ p) =
      32 + 4 * p * (Q * (1 - η ^ 2) + Φ * (1 + 2 * η ^ 2 + 2 * (η ^ 2) ^ 4) * (1 + 3 * η ^ 2)) := by
  have z5 := root_five η hN
  have e1 : η ^ 2 + (η ^ 2) ^ 4 = -1 - (η + η ^ 4) := by linear_combination hN + η ^ 3 * z5
  have e2 : (η ^ 2) ^ 2 + (η ^ 2) ^ 3 = -1 - (η ^ 2 + η ^ 3) := by linear_combination hN + η * z5
  refine H_gen p hp hodd η (η ^ 2) Q Φ i5 hN (root_two η hN) hη hP h5 hi ?_ ?_
  · rw [e1]; exact U _ (gold_one η hN)
  · rw [e2]; exact U _ (gold_two η hN)

theorem H_three (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (η Q Φ i5 : S)
    (hN : 1 + η + η ^ 2 + η ^ 3 + η ^ 4 = 0) (hη : η ^ p = η ^ 3) (hP : (p : S) ^ 2 = 0)
    (h5 : (5 : S) ^ p = 5 * (1 + p * Q)) (hi : 5 * i5 = 1)
    (U : ∀ x : S, x ^ 2 + x = 1 →
      2 * x ^ p = (-1 - x) * (2 - (p : S) * Φ * (1 + 2 * (-1 - x)))) :
    16 * ((1 + η) ^ p + (1 - η) ^ p) =
      32 + 4 * p * (Q * (1 - η ^ 3) + Φ * (1 + 2 * η ^ 3 + 2 * (η ^ 3) ^ 4) * (1 + 3 * η ^ 3)) := by
  have z5 := root_five η hN
  have e1 : η ^ 3 + (η ^ 3) ^ 4 = -1 - (η + η ^ 4) := by
    linear_combination hN + (η ^ 7 + η ^ 2) * z5
  have e2 : (η ^ 3) ^ 2 + (η ^ 3) ^ 3 = -1 - (η ^ 2 + η ^ 3) := by
    linear_combination hN + (η + η ^ 4) * z5
  refine H_gen p hp hodd η (η ^ 3) Q Φ i5 hN (root_three η hN) hη hP h5 hi ?_ ?_
  · rw [e1]; exact U _ (gold_one η hN)
  · rw [e2]; exact U _ (gold_two η hN)

theorem key_one (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (ζ Q Φ i5 : S)
    (hN : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hP : (p : S) ^ 2 = 0)
    (h5 : (5 : S) ^ p = 5 * (1 + p * Q)) (hi : 5 * i5 = 1) (hζ : ζ ^ p = ζ)
    (U : ∀ x : S, x ^ 2 + x = 1 → 2 * x ^ p = x * (2 - (p : S) * Φ * (1 + 2 * x))) :
    160 * ((Ebin p 1 : S) - (Ebin p 3 : S)) = 20 * (p : S) * (Q + Φ) := by
  have z5 := root_five ζ hN
  have N2 := root_two ζ hN
  have N3 := root_three ζ hN
  have N4 := root_four ζ hN
  have B1 := binom_split' ζ z5 p hodd
  have B2 := binom_split' (ζ ^ 2) (root_five _ N2) p hodd
  have B3 := binom_split' (ζ ^ 3) (root_five _ N3) p hodd
  have B4 := binom_split' (ζ ^ 4) (root_five _ N4) p hodd
  simp only [sum_range_succ, sum_range_zero, zero_add] at B1 B2 B3 B4
  have H1 := H_one p hp hodd ζ Q Φ i5 hN hζ hP h5 hi U
  have H2 := H_one p hp hodd (ζ ^ 2) Q Φ i5 N2 (by rw [← pow_mul, mul_comm, pow_mul, hζ]) hP h5 hi U
  have H3 := H_one p hp hodd (ζ ^ 3) Q Φ i5 N3 (by rw [← pow_mul, mul_comm, pow_mul, hζ]) hP h5 hi U
  have H4 := H_one p hp hodd (ζ ^ 4) Q Φ i5 N4 (by rw [← pow_mul, mul_comm, pow_mul, hζ]) hP h5 hi U
  linear_combination (ζ ^ 3 - ζ ^ 4) * (H1 - 16 * B1) + (ζ ^ 6 - ζ ^ 8) * (H2 - 16 * B2) +
    (ζ ^ 9 - ζ ^ 12) * (H3 - 16 * B3) + (ζ ^ 12 - ζ ^ 16) * (H4 - 16 * B4) + (
      32*(Ebin p 0 : S)*ζ^12 - 32*(Ebin p 0 : S)*ζ^11 + 32*(Ebin p 0 : S)*ζ^7 - 32*(Ebin p 0 :
      S)*ζ^6 - 32*(Ebin p 0 : S)*ζ^5 + 64*(Ebin p 0 : S)*ζ^4 - 32*(Ebin p 0 : S)*ζ^3 + 32*(Ebin
      p 1 : S)*ζ^20 - 32*(Ebin p 1 : S)*ζ^19 - 32*(Ebin p 1 : S)*ζ^16 + 64*(Ebin p 1 : S)*ζ^15
      - 32*(Ebin p 1 : S)*ζ^13 - 64*(Ebin p 1 : S)*ζ^11 + 96*(Ebin p 1 : S)*ζ^10 - 32*(Ebin p 1
      : S)*ζ^7 - 96*(Ebin p 1 : S)*ζ^6 + 128*(Ebin p 1 : S)*ζ^5 - 160*(Ebin p 1 : S)*ζ +
      160*(Ebin p 1 : S) + 32*(Ebin p 2 : S)*ζ^28 - 32*(Ebin p 2 : S)*ζ^27 - 32*(Ebin p 2 :
      S)*ζ^24 + 64*(Ebin p 2 : S)*ζ^23 - 32*(Ebin p 2 : S)*ζ^22 + 32*(Ebin p 2 : S)*ζ^20 -
      64*(Ebin p 2 : S)*ζ^19 + 64*(Ebin p 2 : S)*ζ^18 - 64*(Ebin p 2 : S)*ζ^17 + 32*(Ebin p 2 :
      S)*ζ^16 + 32*(Ebin p 2 : S)*ζ^15 - 64*(Ebin p 2 : S)*ζ^14 + 64*(Ebin p 2 : S)*ζ^13 -
      32*(Ebin p 2 : S)*ζ^12 - 32*(Ebin p 2 : S)*ζ^9 + 64*(Ebin p 2 : S)*ζ^8 - 32*(Ebin p 2 :
      S)*ζ^7 + 32*(Ebin p 3 : S)*ζ^36 - 32*(Ebin p 3 : S)*ζ^35 - 32*(Ebin p 3 : S)*ζ^32 +
      64*(Ebin p 3 : S)*ζ^31 - 32*(Ebin p 3 : S)*ζ^30 - 32*(Ebin p 3 : S)*ζ^27 + 96*(Ebin p 3 :
      S)*ζ^26 - 64*(Ebin p 3 : S)*ζ^25 - 32*(Ebin p 3 : S)*ζ^23 + 96*(Ebin p 3 : S)*ζ^21 -
      64*(Ebin p 3 : S)*ζ^20 - 32*(Ebin p 3 : S)*ζ^18 + 128*(Ebin p 3 : S)*ζ^16 - 96*(Ebin p 3
      : S)*ζ^15 - 32*(Ebin p 3 : S)*ζ^14 + 128*(Ebin p 3 : S)*ζ^11 - 96*(Ebin p 3 : S)*ζ^10 -
      32*(Ebin p 3 : S)*ζ^9 + 160*(Ebin p 3 : S)*ζ^6 - 160*(Ebin p 3 : S)*ζ^5 + 160*(Ebin p 3 :
      S)*ζ - 160*(Ebin p 3 : S) + 32*(Ebin p 4 : S)*ζ^44 - 32*(Ebin p 4 : S)*ζ^43 - 32*(Ebin p
      4 : S)*ζ^40 + 64*(Ebin p 4 : S)*ζ^39 - 32*(Ebin p 4 : S)*ζ^38 - 32*(Ebin p 4 : S)*ζ^35 +
      64*(Ebin p 4 : S)*ζ^34 - 32*(Ebin p 4 : S)*ζ^33 + 32*(Ebin p 4 : S)*ζ^32 - 32*(Ebin p 4 :
      S)*ζ^31 - 32*(Ebin p 4 : S)*ζ^30 + 32*(Ebin p 4 : S)*ζ^29 + 32*(Ebin p 4 : S)*ζ^27 -
      32*(Ebin p 4 : S)*ζ^26 - 32*(Ebin p 4 : S)*ζ^25 + 32*(Ebin p 4 : S)*ζ^24 + 32*(Ebin p 4 :
      S)*ζ^22 - 32*(Ebin p 4 : S)*ζ^21 - 32*(Ebin p 4 : S)*ζ^18 + 64*(Ebin p 4 : S)*ζ^17 -
      32*(Ebin p 4 : S)*ζ^16 - 32*(Ebin p 4 : S)*ζ^13 + 64*(Ebin p 4 : S)*ζ^12 - 32*(Ebin p 4 :
      S)*ζ^11 + 4*(p : S)*Q*ζ^16 - 4*(p : S)*Q*ζ^15 - 8*(p : S)*Q*ζ^12 + 16*(p : S)*Q*ζ^11 -
      8*(p : S)*Q*ζ^10 - 4*(p : S)*Q*ζ^8 - 4*(p : S)*Q*ζ^7 + 20*(p : S)*Q*ζ^6 - 8*(p : S)*Q*ζ^5
      - 12*(p : S)*Q*ζ^4 + 4*(p : S)*Q*ζ^3 + 20*(p : S)*Q*ζ - 20*(p : S)*Q - 24*(p : S)*Φ*ζ^32
      + 24*(p : S)*Φ*ζ^31 + 16*(p : S)*Φ*ζ^28 - 40*(p : S)*Φ*ζ^27 + 24*(p : S)*Φ*ζ^26 + 8*(p :
      S)*Φ*ζ^24 - 16*(p : S)*Φ*ζ^23 - 16*(p : S)*Φ*ζ^22 + 24*(p : S)*Φ*ζ^21 - 8*(p : S)*Φ*ζ^20
      + 16*(p : S)*Φ*ζ^19 - 16*(p : S)*Φ*ζ^18 - 8*(p : S)*Φ*ζ^17 + 20*(p : S)*Φ*ζ^16 - 12*(p :
      S)*Φ*ζ^15 - 32*(p : S)*Φ*ζ^14 + 32*(p : S)*Φ*ζ^13 + 24*(p : S)*Φ*ζ^12 - 8*(p : S)*Φ*ζ^11
      - 8*(p : S)*Φ*ζ^10 - 40*(p : S)*Φ*ζ^9 + 28*(p : S)*Φ*ζ^8 + 28*(p : S)*Φ*ζ^7 - 4*(p :
      S)*Φ*ζ^6 - 32*(p : S)*Φ*ζ^5 + 12*(p : S)*Φ*ζ^4 + 4*(p : S)*Φ*ζ^3 + 20*(p : S)*Φ*ζ - 20*(p
      : S)*Φ) * hN

theorem key_two (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (ζ Q Φ i5 : S)
    (hN : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hP : (p : S) ^ 2 = 0)
    (h5 : (5 : S) ^ p = 5 * (1 + p * Q)) (hi : 5 * i5 = 1) (hζ : ζ ^ p = ζ ^ 2)
    (U : ∀ x : S, x ^ 2 + x = 1 →
      2 * x ^ p = (-1 - x) * (2 - (p : S) * Φ * (1 + 2 * (-1 - x)))) :
    160 * ((Ebin p 1 : S) - (Ebin p 3 : S)) = 20 * (p : S) * (-(Q - 5 * Φ)) := by
  have z5 := root_five ζ hN
  have N2 := root_two ζ hN
  have N3 := root_three ζ hN
  have N4 := root_four ζ hN
  have B1 := binom_split' ζ z5 p hodd
  have B2 := binom_split' (ζ ^ 2) (root_five _ N2) p hodd
  have B3 := binom_split' (ζ ^ 3) (root_five _ N3) p hodd
  have B4 := binom_split' (ζ ^ 4) (root_five _ N4) p hodd
  simp only [sum_range_succ, sum_range_zero, zero_add] at B1 B2 B3 B4
  have H1 := H_two p hp hodd ζ Q Φ i5 hN hζ hP h5 hi U
  have H2 := H_two p hp hodd (ζ ^ 2) Q Φ i5 N2 (by rw [← pow_mul, mul_comm, pow_mul, hζ]) hP h5 hi U
  have H3 := H_two p hp hodd (ζ ^ 3) Q Φ i5 N3 (by rw [← pow_mul, mul_comm, pow_mul, hζ]; ring) hP h5 hi U
  have H4 := H_two p hp hodd (ζ ^ 4) Q Φ i5 N4 (by rw [← pow_mul, mul_comm, pow_mul, hζ]; ring) hP h5 hi U
  linear_combination (ζ ^ 3 - ζ ^ 4) * (H1 - 16 * B1) + (ζ ^ 6 - ζ ^ 8) * (H2 - 16 * B2) +
    (ζ ^ 9 - ζ ^ 12) * (H3 - 16 * B3) + (ζ ^ 12 - ζ ^ 16) * (H4 - 16 * B4) + (
      32*(Ebin p 0 : S)*ζ^12 - 32*(Ebin p 0 : S)*ζ^11 + 32*(Ebin p 0 : S)*ζ^7 - 32*(Ebin p 0 :
      S)*ζ^6 - 32*(Ebin p 0 : S)*ζ^5 + 64*(Ebin p 0 : S)*ζ^4 - 32*(Ebin p 0 : S)*ζ^3 + 32*(Ebin
      p 1 : S)*ζ^20 - 32*(Ebin p 1 : S)*ζ^19 - 32*(Ebin p 1 : S)*ζ^16 + 64*(Ebin p 1 : S)*ζ^15
      - 32*(Ebin p 1 : S)*ζ^13 - 64*(Ebin p 1 : S)*ζ^11 + 96*(Ebin p 1 : S)*ζ^10 - 32*(Ebin p 1
      : S)*ζ^7 - 96*(Ebin p 1 : S)*ζ^6 + 128*(Ebin p 1 : S)*ζ^5 - 160*(Ebin p 1 : S)*ζ +
      160*(Ebin p 1 : S) + 32*(Ebin p 2 : S)*ζ^28 - 32*(Ebin p 2 : S)*ζ^27 - 32*(Ebin p 2 :
      S)*ζ^24 + 64*(Ebin p 2 : S)*ζ^23 - 32*(Ebin p 2 : S)*ζ^22 + 32*(Ebin p 2 : S)*ζ^20 -
      64*(Ebin p 2 : S)*ζ^19 + 64*(Ebin p 2 : S)*ζ^18 - 64*(Ebin p 2 : S)*ζ^17 + 32*(Ebin p 2 :
      S)*ζ^16 + 32*(Ebin p 2 : S)*ζ^15 - 64*(Ebin p 2 : S)*ζ^14 + 64*(Ebin p 2 : S)*ζ^13 -
      32*(Ebin p 2 : S)*ζ^12 - 32*(Ebin p 2 : S)*ζ^9 + 64*(Ebin p 2 : S)*ζ^8 - 32*(Ebin p 2 :
      S)*ζ^7 + 32*(Ebin p 3 : S)*ζ^36 - 32*(Ebin p 3 : S)*ζ^35 - 32*(Ebin p 3 : S)*ζ^32 +
      64*(Ebin p 3 : S)*ζ^31 - 32*(Ebin p 3 : S)*ζ^30 - 32*(Ebin p 3 : S)*ζ^27 + 96*(Ebin p 3 :
      S)*ζ^26 - 64*(Ebin p 3 : S)*ζ^25 - 32*(Ebin p 3 : S)*ζ^23 + 96*(Ebin p 3 : S)*ζ^21 -
      64*(Ebin p 3 : S)*ζ^20 - 32*(Ebin p 3 : S)*ζ^18 + 128*(Ebin p 3 : S)*ζ^16 - 96*(Ebin p 3
      : S)*ζ^15 - 32*(Ebin p 3 : S)*ζ^14 + 128*(Ebin p 3 : S)*ζ^11 - 96*(Ebin p 3 : S)*ζ^10 -
      32*(Ebin p 3 : S)*ζ^9 + 160*(Ebin p 3 : S)*ζ^6 - 160*(Ebin p 3 : S)*ζ^5 + 160*(Ebin p 3 :
      S)*ζ - 160*(Ebin p 3 : S) + 32*(Ebin p 4 : S)*ζ^44 - 32*(Ebin p 4 : S)*ζ^43 - 32*(Ebin p
      4 : S)*ζ^40 + 64*(Ebin p 4 : S)*ζ^39 - 32*(Ebin p 4 : S)*ζ^38 - 32*(Ebin p 4 : S)*ζ^35 +
      64*(Ebin p 4 : S)*ζ^34 - 32*(Ebin p 4 : S)*ζ^33 + 32*(Ebin p 4 : S)*ζ^32 - 32*(Ebin p 4 :
      S)*ζ^31 - 32*(Ebin p 4 : S)*ζ^30 + 32*(Ebin p 4 : S)*ζ^29 + 32*(Ebin p 4 : S)*ζ^27 -
      32*(Ebin p 4 : S)*ζ^26 - 32*(Ebin p 4 : S)*ζ^25 + 32*(Ebin p 4 : S)*ζ^24 + 32*(Ebin p 4 :
      S)*ζ^22 - 32*(Ebin p 4 : S)*ζ^21 - 32*(Ebin p 4 : S)*ζ^18 + 64*(Ebin p 4 : S)*ζ^17 -
      32*(Ebin p 4 : S)*ζ^16 - 32*(Ebin p 4 : S)*ζ^13 + 64*(Ebin p 4 : S)*ζ^12 - 32*(Ebin p 4 :
      S)*ζ^11 + 4*(p : S)*Q*ζ^20 - 4*(p : S)*Q*ζ^19 - 4*(p : S)*Q*ζ^16 + 8*(p : S)*Q*ζ^15 -
      4*(p : S)*Q*ζ^13 - 4*(p : S)*Q*ζ^12 - 4*(p : S)*Q*ζ^11 + 12*(p : S)*Q*ζ^10 - 8*(p :
      S)*Q*ζ^7 - 8*(p : S)*Q*ζ^6 + 20*(p : S)*Q*ζ^5 - 8*(p : S)*Q*ζ^4 + 4*(p : S)*Q*ζ^3 - 20*(p
      : S)*Q*ζ + 20*(p : S)*Q - 24*(p : S)*Φ*ζ^52 + 24*(p : S)*Φ*ζ^51 + 24*(p : S)*Φ*ζ^48 -
      48*(p : S)*Φ*ζ^47 + 24*(p : S)*Φ*ζ^46 - 8*(p : S)*Φ*ζ^44 + 32*(p : S)*Φ*ζ^43 - 48*(p :
      S)*Φ*ζ^42 + 24*(p : S)*Φ*ζ^41 + 8*(p : S)*Φ*ζ^40 - 16*(p : S)*Φ*ζ^39 + 8*(p : S)*Φ*ζ^38 -
      24*(p : S)*Φ*ζ^37 + 24*(p : S)*Φ*ζ^36 + 32*(p : S)*Φ*ζ^35 - 40*(p : S)*Φ*ζ^34 + 8*(p :
      S)*Φ*ζ^33 - 32*(p : S)*Φ*ζ^32 + 32*(p : S)*Φ*ζ^31 + 32*(p : S)*Φ*ζ^30 - 32*(p : S)*Φ*ζ^29
      - 24*(p : S)*Φ*ζ^28 - 8*(p : S)*Φ*ζ^27 + 32*(p : S)*Φ*ζ^26 + 32*(p : S)*Φ*ζ^25 - 32*(p :
      S)*Φ*ζ^24 - 24*(p : S)*Φ*ζ^23 + 16*(p : S)*Φ*ζ^22 + 8*(p : S)*Φ*ζ^21 - 20*(p : S)*Φ*ζ^20
      + 20*(p : S)*Φ*ζ^19 - 16*(p : S)*Φ*ζ^18 + 32*(p : S)*Φ*ζ^17 + 4*(p : S)*Φ*ζ^16 - 40*(p :
      S)*Φ*ζ^15 + 4*(p : S)*Φ*ζ^13 + 4*(p : S)*Φ*ζ^12 + 52*(p : S)*Φ*ζ^11 - 60*(p : S)*Φ*ζ^10 +
      24*(p : S)*Φ*ζ^9 - 48*(p : S)*Φ*ζ^8 + 40*(p : S)*Φ*ζ^7 + 64*(p : S)*Φ*ζ^6 - 76*(p :
      S)*Φ*ζ^5 - 8*(p : S)*Φ*ζ^4 + 4*(p : S)*Φ*ζ^3 + 100*(p : S)*Φ*ζ - 100*(p : S)*Φ) * hN

theorem key_three (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (ζ Q Φ i5 : S)
    (hN : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hP : (p : S) ^ 2 = 0)
    (h5 : (5 : S) ^ p = 5 * (1 + p * Q)) (hi : 5 * i5 = 1) (hζ : ζ ^ p = ζ ^ 3)
    (U : ∀ x : S, x ^ 2 + x = 1 →
      2 * x ^ p = (-1 - x) * (2 - (p : S) * Φ * (1 + 2 * (-1 - x)))) :
    160 * ((Ebin p 1 : S) - (Ebin p 3 : S)) = 20 * (p : S) * (-4 * Φ) := by
  have z5 := root_five ζ hN
  have N2 := root_two ζ hN
  have N3 := root_three ζ hN
  have N4 := root_four ζ hN
  have B1 := binom_split' ζ z5 p hodd
  have B2 := binom_split' (ζ ^ 2) (root_five _ N2) p hodd
  have B3 := binom_split' (ζ ^ 3) (root_five _ N3) p hodd
  have B4 := binom_split' (ζ ^ 4) (root_five _ N4) p hodd
  simp only [sum_range_succ, sum_range_zero, zero_add] at B1 B2 B3 B4
  have H1 := H_three p hp hodd ζ Q Φ i5 hN hζ hP h5 hi U
  have H2 := H_three p hp hodd (ζ ^ 2) Q Φ i5 N2 (by rw [← pow_mul, mul_comm, pow_mul, hζ]; ring) hP h5 hi U
  have H3 := H_three p hp hodd (ζ ^ 3) Q Φ i5 N3 (by rw [← pow_mul, mul_comm, pow_mul, hζ]) hP h5 hi U
  have H4 := H_three p hp hodd (ζ ^ 4) Q Φ i5 N4 (by rw [← pow_mul, mul_comm, pow_mul, hζ]; ring) hP h5 hi U
  linear_combination (ζ ^ 3 - ζ ^ 4) * (H1 - 16 * B1) + (ζ ^ 6 - ζ ^ 8) * (H2 - 16 * B2) +
    (ζ ^ 9 - ζ ^ 12) * (H3 - 16 * B3) + (ζ ^ 12 - ζ ^ 16) * (H4 - 16 * B4) + (
      32*(Ebin p 0 : S)*ζ^12 - 32*(Ebin p 0 : S)*ζ^11 + 32*(Ebin p 0 : S)*ζ^7 - 32*(Ebin p 0 :
      S)*ζ^6 - 32*(Ebin p 0 : S)*ζ^5 + 64*(Ebin p 0 : S)*ζ^4 - 32*(Ebin p 0 : S)*ζ^3 + 32*(Ebin
      p 1 : S)*ζ^20 - 32*(Ebin p 1 : S)*ζ^19 - 32*(Ebin p 1 : S)*ζ^16 + 64*(Ebin p 1 : S)*ζ^15
      - 32*(Ebin p 1 : S)*ζ^13 - 64*(Ebin p 1 : S)*ζ^11 + 96*(Ebin p 1 : S)*ζ^10 - 32*(Ebin p 1
      : S)*ζ^7 - 96*(Ebin p 1 : S)*ζ^6 + 128*(Ebin p 1 : S)*ζ^5 - 160*(Ebin p 1 : S)*ζ +
      160*(Ebin p 1 : S) + 32*(Ebin p 2 : S)*ζ^28 - 32*(Ebin p 2 : S)*ζ^27 - 32*(Ebin p 2 :
      S)*ζ^24 + 64*(Ebin p 2 : S)*ζ^23 - 32*(Ebin p 2 : S)*ζ^22 + 32*(Ebin p 2 : S)*ζ^20 -
      64*(Ebin p 2 : S)*ζ^19 + 64*(Ebin p 2 : S)*ζ^18 - 64*(Ebin p 2 : S)*ζ^17 + 32*(Ebin p 2 :
      S)*ζ^16 + 32*(Ebin p 2 : S)*ζ^15 - 64*(Ebin p 2 : S)*ζ^14 + 64*(Ebin p 2 : S)*ζ^13 -
      32*(Ebin p 2 : S)*ζ^12 - 32*(Ebin p 2 : S)*ζ^9 + 64*(Ebin p 2 : S)*ζ^8 - 32*(Ebin p 2 :
      S)*ζ^7 + 32*(Ebin p 3 : S)*ζ^36 - 32*(Ebin p 3 : S)*ζ^35 - 32*(Ebin p 3 : S)*ζ^32 +
      64*(Ebin p 3 : S)*ζ^31 - 32*(Ebin p 3 : S)*ζ^30 - 32*(Ebin p 3 : S)*ζ^27 + 96*(Ebin p 3 :
      S)*ζ^26 - 64*(Ebin p 3 : S)*ζ^25 - 32*(Ebin p 3 : S)*ζ^23 + 96*(Ebin p 3 : S)*ζ^21 -
      64*(Ebin p 3 : S)*ζ^20 - 32*(Ebin p 3 : S)*ζ^18 + 128*(Ebin p 3 : S)*ζ^16 - 96*(Ebin p 3
      : S)*ζ^15 - 32*(Ebin p 3 : S)*ζ^14 + 128*(Ebin p 3 : S)*ζ^11 - 96*(Ebin p 3 : S)*ζ^10 -
      32*(Ebin p 3 : S)*ζ^9 + 160*(Ebin p 3 : S)*ζ^6 - 160*(Ebin p 3 : S)*ζ^5 + 160*(Ebin p 3 :
      S)*ζ - 160*(Ebin p 3 : S) + 32*(Ebin p 4 : S)*ζ^44 - 32*(Ebin p 4 : S)*ζ^43 - 32*(Ebin p
      4 : S)*ζ^40 + 64*(Ebin p 4 : S)*ζ^39 - 32*(Ebin p 4 : S)*ζ^38 - 32*(Ebin p 4 : S)*ζ^35 +
      64*(Ebin p 4 : S)*ζ^34 - 32*(Ebin p 4 : S)*ζ^33 + 32*(Ebin p 4 : S)*ζ^32 - 32*(Ebin p 4 :
      S)*ζ^31 - 32*(Ebin p 4 : S)*ζ^30 + 32*(Ebin p 4 : S)*ζ^29 + 32*(Ebin p 4 : S)*ζ^27 -
      32*(Ebin p 4 : S)*ζ^26 - 32*(Ebin p 4 : S)*ζ^25 + 32*(Ebin p 4 : S)*ζ^24 + 32*(Ebin p 4 :
      S)*ζ^22 - 32*(Ebin p 4 : S)*ζ^21 - 32*(Ebin p 4 : S)*ζ^18 + 64*(Ebin p 4 : S)*ζ^17 -
      32*(Ebin p 4 : S)*ζ^16 - 32*(Ebin p 4 : S)*ζ^13 + 64*(Ebin p 4 : S)*ζ^12 - 32*(Ebin p 4 :
      S)*ζ^11 + 4*(p : S)*Q*ζ^24 - 4*(p : S)*Q*ζ^23 - 4*(p : S)*Q*ζ^20 + 8*(p : S)*Q*ζ^19 -
      4*(p : S)*Q*ζ^18 + 4*(p : S)*Q*ζ^17 - 4*(p : S)*Q*ζ^16 - 4*(p : S)*Q*ζ^15 + 4*(p :
      S)*Q*ζ^14 - 4*(p : S)*Q*ζ^8 + 4*(p : S)*Q*ζ^7 + 4*(p : S)*Q*ζ^5 - 8*(p : S)*Q*ζ^4 + 4*(p
      : S)*Q*ζ^3 - 24*(p : S)*Φ*ζ^72 + 24*(p : S)*Φ*ζ^71 + 24*(p : S)*Φ*ζ^68 - 48*(p :
      S)*Φ*ζ^67 + 24*(p : S)*Φ*ζ^66 + 24*(p : S)*Φ*ζ^63 - 48*(p : S)*Φ*ζ^62 + 24*(p : S)*Φ*ζ^61
      - 8*(p : S)*Φ*ζ^60 + 8*(p : S)*Φ*ζ^59 + 24*(p : S)*Φ*ζ^58 - 48*(p : S)*Φ*ζ^57 + 32*(p :
      S)*Φ*ζ^56 - 16*(p : S)*Φ*ζ^55 + 8*(p : S)*Φ*ζ^54 - 24*(p : S)*Φ*ζ^52 + 32*(p : S)*Φ*ζ^51
      + 8*(p : S)*Φ*ζ^50 - 16*(p : S)*Φ*ζ^49 - 24*(p : S)*Φ*ζ^47 + 32*(p : S)*Φ*ζ^46 + 8*(p :
      S)*Φ*ζ^45 - 24*(p : S)*Φ*ζ^44 + 8*(p : S)*Φ*ζ^43 - 24*(p : S)*Φ*ζ^42 + 40*(p : S)*Φ*ζ^41
      - 24*(p : S)*Φ*ζ^39 + 8*(p : S)*Φ*ζ^38 - 24*(p : S)*Φ*ζ^37 + 16*(p : S)*Φ*ζ^36 + 24*(p :
      S)*Φ*ζ^35 - 48*(p : S)*Φ*ζ^34 + 32*(p : S)*Φ*ζ^33 + 24*(p : S)*Φ*ζ^32 - 32*(p : S)*Φ*ζ^31
      + 24*(p : S)*Φ*ζ^30 - 48*(p : S)*Φ*ζ^29 + 24*(p : S)*Φ*ζ^28 + 32*(p : S)*Φ*ζ^27 - 48*(p :
      S)*Φ*ζ^26 + 40*(p : S)*Φ*ζ^25 - 68*(p : S)*Φ*ζ^24 + 68*(p : S)*Φ*ζ^23 + 8*(p : S)*Φ*ζ^22
      - 48*(p : S)*Φ*ζ^21 + 60*(p : S)*Φ*ζ^20 - 88*(p : S)*Φ*ζ^19 + 68*(p : S)*Φ*ζ^18 - 12*(p :
      S)*Φ*ζ^17 - 52*(p : S)*Φ*ζ^16 + 60*(p : S)*Φ*ζ^15 + 4*(p : S)*Φ*ζ^14 - 24*(p : S)*Φ*ζ^12
      - 32*(p : S)*Φ*ζ^11 + 32*(p : S)*Φ*ζ^10 + 24*(p : S)*Φ*ζ^9 + 20*(p : S)*Φ*ζ^8 - 44*(p :
      S)*Φ*ζ^7 - 56*(p : S)*Φ*ζ^6 + 84*(p : S)*Φ*ζ^5 - 8*(p : S)*Φ*ζ^4 + 4*(p : S)*Φ*ζ^3 -
      80*(p : S)*Φ*ζ + 80*(p : S)*Φ) * hN

theorem key_four (p : ℕ) (hp : p.Prime) (hodd : p % 2 = 1) (ζ Q Φ i5 : S)
    (hN : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0) (hP : (p : S) ^ 2 = 0)
    (h5 : (5 : S) ^ p = 5 * (1 + p * Q)) (hi : 5 * i5 = 1) (hζ : ζ ^ p = ζ ^ 4)
    (U : ∀ x : S, x ^ 2 + x = 1 → 2 * x ^ p = x * (2 - (p : S) * Φ * (1 + 2 * x))) :
    160 * ((Ebin p 1 : S) - (Ebin p 3 : S)) = 20 * (p : S) * (-2 * Φ) := by
  have z5 := root_five ζ hN
  have N2 := root_two ζ hN
  have N3 := root_three ζ hN
  have N4 := root_four ζ hN
  have B1 := binom_split' ζ z5 p hodd
  have B2 := binom_split' (ζ ^ 2) (root_five _ N2) p hodd
  have B3 := binom_split' (ζ ^ 3) (root_five _ N3) p hodd
  have B4 := binom_split' (ζ ^ 4) (root_five _ N4) p hodd
  simp only [sum_range_succ, sum_range_zero, zero_add] at B1 B2 B3 B4
  have H1 := H_four p hp hodd ζ Q Φ i5 hN hζ hP h5 hi U
  have H2 := H_four p hp hodd (ζ ^ 2) Q Φ i5 N2 (by rw [← pow_mul, mul_comm, pow_mul, hζ]; ring) hP h5 hi U
  have H3 := H_four p hp hodd (ζ ^ 3) Q Φ i5 N3 (by rw [← pow_mul, mul_comm, pow_mul, hζ]; ring) hP h5 hi U
  have H4 := H_four p hp hodd (ζ ^ 4) Q Φ i5 N4 (by rw [← pow_mul, mul_comm, pow_mul, hζ]) hP h5 hi U
  linear_combination (ζ ^ 3 - ζ ^ 4) * (H1 - 16 * B1) + (ζ ^ 6 - ζ ^ 8) * (H2 - 16 * B2) +
    (ζ ^ 9 - ζ ^ 12) * (H3 - 16 * B3) + (ζ ^ 12 - ζ ^ 16) * (H4 - 16 * B4) + (
      32*(Ebin p 0 : S)*ζ^12 - 32*(Ebin p 0 : S)*ζ^11 + 32*(Ebin p 0 : S)*ζ^7 - 32*(Ebin p 0 :
      S)*ζ^6 - 32*(Ebin p 0 : S)*ζ^5 + 64*(Ebin p 0 : S)*ζ^4 - 32*(Ebin p 0 : S)*ζ^3 + 32*(Ebin
      p 1 : S)*ζ^20 - 32*(Ebin p 1 : S)*ζ^19 - 32*(Ebin p 1 : S)*ζ^16 + 64*(Ebin p 1 : S)*ζ^15
      - 32*(Ebin p 1 : S)*ζ^13 - 64*(Ebin p 1 : S)*ζ^11 + 96*(Ebin p 1 : S)*ζ^10 - 32*(Ebin p 1
      : S)*ζ^7 - 96*(Ebin p 1 : S)*ζ^6 + 128*(Ebin p 1 : S)*ζ^5 - 160*(Ebin p 1 : S)*ζ +
      160*(Ebin p 1 : S) + 32*(Ebin p 2 : S)*ζ^28 - 32*(Ebin p 2 : S)*ζ^27 - 32*(Ebin p 2 :
      S)*ζ^24 + 64*(Ebin p 2 : S)*ζ^23 - 32*(Ebin p 2 : S)*ζ^22 + 32*(Ebin p 2 : S)*ζ^20 -
      64*(Ebin p 2 : S)*ζ^19 + 64*(Ebin p 2 : S)*ζ^18 - 64*(Ebin p 2 : S)*ζ^17 + 32*(Ebin p 2 :
      S)*ζ^16 + 32*(Ebin p 2 : S)*ζ^15 - 64*(Ebin p 2 : S)*ζ^14 + 64*(Ebin p 2 : S)*ζ^13 -
      32*(Ebin p 2 : S)*ζ^12 - 32*(Ebin p 2 : S)*ζ^9 + 64*(Ebin p 2 : S)*ζ^8 - 32*(Ebin p 2 :
      S)*ζ^7 + 32*(Ebin p 3 : S)*ζ^36 - 32*(Ebin p 3 : S)*ζ^35 - 32*(Ebin p 3 : S)*ζ^32 +
      64*(Ebin p 3 : S)*ζ^31 - 32*(Ebin p 3 : S)*ζ^30 - 32*(Ebin p 3 : S)*ζ^27 + 96*(Ebin p 3 :
      S)*ζ^26 - 64*(Ebin p 3 : S)*ζ^25 - 32*(Ebin p 3 : S)*ζ^23 + 96*(Ebin p 3 : S)*ζ^21 -
      64*(Ebin p 3 : S)*ζ^20 - 32*(Ebin p 3 : S)*ζ^18 + 128*(Ebin p 3 : S)*ζ^16 - 96*(Ebin p 3
      : S)*ζ^15 - 32*(Ebin p 3 : S)*ζ^14 + 128*(Ebin p 3 : S)*ζ^11 - 96*(Ebin p 3 : S)*ζ^10 -
      32*(Ebin p 3 : S)*ζ^9 + 160*(Ebin p 3 : S)*ζ^6 - 160*(Ebin p 3 : S)*ζ^5 + 160*(Ebin p 3 :
      S)*ζ - 160*(Ebin p 3 : S) + 32*(Ebin p 4 : S)*ζ^44 - 32*(Ebin p 4 : S)*ζ^43 - 32*(Ebin p
      4 : S)*ζ^40 + 64*(Ebin p 4 : S)*ζ^39 - 32*(Ebin p 4 : S)*ζ^38 - 32*(Ebin p 4 : S)*ζ^35 +
      64*(Ebin p 4 : S)*ζ^34 - 32*(Ebin p 4 : S)*ζ^33 + 32*(Ebin p 4 : S)*ζ^32 - 32*(Ebin p 4 :
      S)*ζ^31 - 32*(Ebin p 4 : S)*ζ^30 + 32*(Ebin p 4 : S)*ζ^29 + 32*(Ebin p 4 : S)*ζ^27 -
      32*(Ebin p 4 : S)*ζ^26 - 32*(Ebin p 4 : S)*ζ^25 + 32*(Ebin p 4 : S)*ζ^24 + 32*(Ebin p 4 :
      S)*ζ^22 - 32*(Ebin p 4 : S)*ζ^21 - 32*(Ebin p 4 : S)*ζ^18 + 64*(Ebin p 4 : S)*ζ^17 -
      32*(Ebin p 4 : S)*ζ^16 - 32*(Ebin p 4 : S)*ζ^13 + 64*(Ebin p 4 : S)*ζ^12 - 32*(Ebin p 4 :
      S)*ζ^11 + 4*(p : S)*Q*ζ^28 - 4*(p : S)*Q*ζ^27 - 4*(p : S)*Q*ζ^24 + 8*(p : S)*Q*ζ^23 -
      4*(p : S)*Q*ζ^22 + 4*(p : S)*Q*ζ^20 - 8*(p : S)*Q*ζ^19 + 8*(p : S)*Q*ζ^18 - 8*(p :
      S)*Q*ζ^17 + 4*(p : S)*Q*ζ^16 + 4*(p : S)*Q*ζ^15 - 8*(p : S)*Q*ζ^14 + 8*(p : S)*Q*ζ^13 -
      8*(p : S)*Q*ζ^12 + 4*(p : S)*Q*ζ^11 - 4*(p : S)*Q*ζ^9 + 8*(p : S)*Q*ζ^8 - 8*(p : S)*Q*ζ^7
      + 4*(p : S)*Q*ζ^6 + 4*(p : S)*Q*ζ^5 - 8*(p : S)*Q*ζ^4 + 4*(p : S)*Q*ζ^3 - 24*(p :
      S)*Φ*ζ^92 + 24*(p : S)*Φ*ζ^91 + 24*(p : S)*Φ*ζ^88 - 48*(p : S)*Φ*ζ^87 + 24*(p : S)*Φ*ζ^86
      + 24*(p : S)*Φ*ζ^83 - 48*(p : S)*Φ*ζ^82 + 24*(p : S)*Φ*ζ^81 + 24*(p : S)*Φ*ζ^78 - 48*(p :
      S)*Φ*ζ^77 + 16*(p : S)*Φ*ζ^76 + 8*(p : S)*Φ*ζ^75 + 24*(p : S)*Φ*ζ^73 - 40*(p : S)*Φ*ζ^72
      + 8*(p : S)*Φ*ζ^71 + 8*(p : S)*Φ*ζ^70 - 16*(p : S)*Φ*ζ^67 + 8*(p : S)*Φ*ζ^66 + 32*(p :
      S)*Φ*ζ^65 - 24*(p : S)*Φ*ζ^64 - 16*(p : S)*Φ*ζ^62 + 8*(p : S)*Φ*ζ^61 + 32*(p : S)*Φ*ζ^60
      - 24*(p : S)*Φ*ζ^59 - 16*(p : S)*Φ*ζ^57 + 40*(p : S)*Φ*ζ^55 - 24*(p : S)*Φ*ζ^54 + 8*(p :
      S)*Φ*ζ^53 - 24*(p : S)*Φ*ζ^52 + 40*(p : S)*Φ*ζ^50 - 24*(p : S)*Φ*ζ^49 + 8*(p : S)*Φ*ζ^48
      - 24*(p : S)*Φ*ζ^47 + 40*(p : S)*Φ*ζ^45 - 72*(p : S)*Φ*ζ^44 + 56*(p : S)*Φ*ζ^43 - 24*(p :
      S)*Φ*ζ^41 + 64*(p : S)*Φ*ζ^40 - 96*(p : S)*Φ*ζ^39 + 56*(p : S)*Φ*ζ^38 - 32*(p : S)*Φ*ζ^36
      + 72*(p : S)*Φ*ζ^35 - 88*(p : S)*Φ*ζ^34 + 48*(p : S)*Φ*ζ^33 - 24*(p : S)*Φ*ζ^32 - 8*(p :
      S)*Φ*ζ^31 + 72*(p : S)*Φ*ζ^30 - 64*(p : S)*Φ*ζ^29 + 4*(p : S)*Φ*ζ^28 - 4*(p : S)*Φ*ζ^27 -
      8*(p : S)*Φ*ζ^26 + 72*(p : S)*Φ*ζ^25 - 44*(p : S)*Φ*ζ^24 - 16*(p : S)*Φ*ζ^23 - 4*(p :
      S)*Φ*ζ^22 - 8*(p : S)*Φ*ζ^21 + 4*(p : S)*Φ*ζ^20 + 48*(p : S)*Φ*ζ^19 - 16*(p : S)*Φ*ζ^18 -
      8*(p : S)*Φ*ζ^17 - 36*(p : S)*Φ*ζ^16 + 20*(p : S)*Φ*ζ^15 + 40*(p : S)*Φ*ζ^14 - 16*(p :
      S)*Φ*ζ^13 - 32*(p : S)*Φ*ζ^12 - 12*(p : S)*Φ*ζ^11 + 40*(p : S)*Φ*ζ^10 + 20*(p : S)*Φ*ζ^9
      - 40*(p : S)*Φ*ζ^8 + 16*(p : S)*Φ*ζ^7 - 36*(p : S)*Φ*ζ^6 + 44*(p : S)*Φ*ζ^5 - 8*(p :
      S)*Φ*ζ^4 + 4*(p : S)*Φ*ζ^3 - 40*(p : S)*Φ*ζ + 40*(p : S)*Φ) * hN

end sums

theorem choose_pred (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : m < p) :
    ((p - 1).choose m : ZMod p) = (-1) ^ m := by
  have hp := (Fact.out : p.Prime)
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : p.choose (m + 1) = (p - 1).choose m + (p - 1).choose (m + 1) := by
      have := Nat.choose_succ_succ' (p - 1) m
      rwa [show p - 1 + 1 = p by have := hp.two_le; omega] at this
    have h2 : (p.choose (m + 1) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (hp.dvd_choose_self (by omega) hm)
    rw [h1] at h2
    push_cast at h2
    rw [pow_succ, ← ih (by omega)]
    linear_combination h2

/-- `1/j = -2 C(p, 2j)/p` in `F_p`. -/
theorem inv_half (p : ℕ) [Fact p.Prime] (j : ℕ) (h1 : 1 ≤ j) (h2 : 2 * j < p) :
    ((j : ℕ) : ZMod p)⁻¹ = -2 * ((p.choose (2 * j) / p : ℕ) : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  have hd : p ∣ p.choose (2 * j) := hp.dvd_choose_self (by omega) h2
  have e1 : p.choose (2 * j) = p * (p.choose (2 * j) / p) := (Nat.mul_div_cancel' hd).symm
  generalize p.choose (2 * j) / p = d at e1 ⊢
  have e2 := Nat.add_one_mul_choose_eq (p - 1) (2 * j - 1)
  rw [show p - 1 + 1 = p by omega, show 2 * j - 1 + 1 = 2 * j by omega, e1] at e2
  have e3 : (p - 1).choose (2 * j - 1) = d * (2 * j) :=
    Nat.eq_of_mul_eq_mul_left hp.pos (by rw [e2]; ring)
  have e4 := choose_pred p (2 * j - 1) (by omega)
  rw [e3, Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)] at e4
  push_cast at e4
  apply inv_eq_of_mul_eq_one_right
  linear_combination -e4

theorem Ebin_eq (p : ℕ) (hp : p.Prime) (t : ℕ) : Ebin p t = p * ebin p t := by
  unfold Ebin ebin
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := mem_Icc.1 (mem_filter.1 hj).1
  have := hp.two_le
  exact (Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))).symm

theorem halfSum_eq (p : ℕ) [Fact p.Prime] (t : ℕ) :
    OMA.S_mo_291531_c2.halfSum p t = -2 * (ebin p t : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  unfold OMA.S_mo_291531_c2.halfSum ebin
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have := mem_Icc.1 (mem_filter.1 hj).1
  have := hp.two_le
  exact inv_half p j (by omega) (by omega)

theorem small_ne (p : ℕ) [Fact p.Prime] (n : ℕ) (h0 : 0 < n) (hn : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h0 hn

/-- From the congruence modulo `p ^ 2` for the binomial sums to the sums of inverses. -/
theorem finish (p : ℕ) [Fact p.Prime] (h5 : 5 < p) {S : Type} [CommRing S]
    (hE0 : ∀ a : ℤ, (a : S) = 0 → (p : ℤ) ^ 2 ∣ a) (R : ℤ)
    (K : 160 * ((Ebin p 1 : S) - (Ebin p 3 : S)) = 20 * (p : S) * (R : S)) :
    -4 * (OMA.S_mo_291531_c2.halfSum p 1 - OMA.S_mo_291531_c2.halfSum p 3) = (R : ZMod p) := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 := hE0 (160 * ((Ebin p 1 : ℤ) - Ebin p 3) - 20 * p * R)
    (by push_cast; linear_combination K)
  rw [Ebin_eq p hp 1, Ebin_eq p hp 3] at h1
  have h2 : (p : ℤ) ∣ 160 * ((ebin p 1 : ℤ) - ebin p 3) - 20 * R := by
    apply int_dvd_of_sq_dvd_mul _ _ hp0
    have e : (160 * (((p * ebin p 1 : ℕ) : ℤ) - ((p * ebin p 3 : ℕ) : ℤ)) - 20 * p * R) =
        p * (160 * ((ebin p 1 : ℤ) - ebin p 3) - 20 * R) := by push_cast; ring
    rwa [e] at h1
  have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 h2
  push_cast at h3
  rw [halfSum_eq, halfSum_eq]
  have h20 : (20 : ZMod p) ≠ 0 := by
    have h4 := small_ne p 4 (by norm_num) (by omega)
    have h5' := small_ne p 5 (by norm_num) (by omega)
    have := mul_ne_zero h4 h5'
    norm_num at this
    exact this
  apply mul_left_cancel₀ h20
  linear_combination h3

/-- `p ^ 2` divides `p k` exactly when `k` vanishes in `F_p`; used with `c D = ± k`. -/
theorem iff_fin (p : ℕ) [Fact p.Prime] (c a b : ZMod p) (hc : c ≠ 0) (k z : ℤ)
    (hz : z = p * k) (h : c * (a - b) = (k : ZMod p) ∨ c * (a - b) = -(k : ZMod p)) :
    a ≠ b ↔ ¬ (p : ℤ) ^ 2 ∣ z := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e1 : (p : ℤ) ^ 2 ∣ z ↔ (k : ZMod p) = 0 := by
    rw [hz, pow_two, mul_dvd_mul_iff_left hp0, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e2 : (k : ZMod p) = 0 ↔ a = b := by
    constructor
    · intro hk
      have : c * (a - b) = 0 := by
        rcases h with h | h
        · rw [h, hk]
        · rw [h, hk, neg_zero]
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hc
      · exact sub_eq_zero.1 h'
    · intro hab
      rw [hab, sub_self, mul_zero] at h
      rcases h with h | h
      · exact h.symm
      · exact neg_eq_zero.1 h.symm
  rw [e1, e2]

open Polynomial in
/-- The ring `(ℤ/p²)[ζ]`, `ζ` a primitive fifth root of unity, with what the proof needs. -/
theorem exists_ring (p : ℕ) (hp : p.Prime) (h5 : 5 < p) :
    ∃ (S : Type) (_ : CommRing S) (ζ i5 : S), 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 ∧
      (p : S) ^ 2 = 0 ∧ 5 * i5 = 1 ∧
      ∀ a b c d : ℤ, (a : S) + b * ζ + c * ζ ^ 2 + d * ζ ^ 3 = 0 →
        (p : ℤ) ^ 2 ∣ a ∧ (p : ℤ) ^ 2 ∣ c := by
  have : Fact (1 < p ^ 2) := ⟨by nlinarith [hp.two_le]⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hf : cyclotomic 5 (ZMod (p ^ 2)) = 1 + X + X ^ 2 + X ^ 3 + X ^ 4 := by
    simp [cyclotomic_prime, sum_range_succ]
  have hmon : (cyclotomic 5 (ZMod (p ^ 2))).Monic := cyclotomic.monic 5 _
  have hdeg : (cyclotomic 5 (ZMod (p ^ 2))).natDegree = 4 := by
    rw [natDegree_cyclotomic]; decide
  refine ⟨AdjoinRoot (cyclotomic 5 (ZMod (p ^ 2))), inferInstance, AdjoinRoot.root _,
    AdjoinRoot.of _ ((5 : ZMod (p ^ 2))⁻¹), ?_, ?_, ?_, ?_⟩
  · have h : AdjoinRoot.mk (cyclotomic 5 (ZMod (p ^ 2))) (1 + X + X ^ 2 + X ^ 3 + X ^ 4) = 0 := by
      rw [← hf, AdjoinRoot.mk_self]
    simpa only [map_add, map_pow, map_one, AdjoinRoot.mk_X] using h
  · have h : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self _
    have h2 := congrArg (AdjoinRoot.of (cyclotomic 5 (ZMod (p ^ 2)))) h
    rw [map_natCast, map_zero] at h2
    rw [← Nat.cast_pow]
    exact h2
  · have hc : Nat.Coprime 5 (p ^ 2) :=
      Nat.Coprime.pow_right 2 ((Nat.coprime_primes (by norm_num) hp).2 (by omega))
    have h : (5 : ZMod (p ^ 2)) * (5 : ZMod (p ^ 2))⁻¹ = 1 := by
      exact_mod_cast ZMod.coe_mul_inv_eq_one 5 hc
    have h2 := congrArg (AdjoinRoot.of (cyclotomic 5 (ZMod (p ^ 2)))) h
    rw [map_mul, map_one, map_ofNat] at h2
    exact h2
  · intro a b c d h
    have hg : AdjoinRoot.mk (cyclotomic 5 (ZMod (p ^ 2)))
        (C (a : ZMod (p ^ 2)) + C (b : ZMod (p ^ 2)) * X + C (c : ZMod (p ^ 2)) * X ^ 2 +
          C (d : ZMod (p ^ 2)) * X ^ 3) = 0 := by
      simpa using h
    rw [AdjoinRoot.mk_eq_zero] at hg
    have hz : C (a : ZMod (p ^ 2)) + C (b : ZMod (p ^ 2)) * X + C (c : ZMod (p ^ 2)) * X ^ 2 +
          C (d : ZMod (p ^ 2)) * X ^ 3 = 0 := by
      by_contra hne
      refine hmon.not_dvd_of_natDegree_lt hne ?_ hg
      rw [hdeg]
      exact Nat.lt_of_le_of_lt (by compute_degree) (by norm_num : 3 < 4)
    have ha := congrArg (fun q => q.coeff 0) hz
    have hc := congrArg (fun q => q.coeff 2) hz
    simp only [coeff_add, coeff_C_mul, coeff_C, coeff_X_pow, coeff_X, coeff_zero] at ha hc
    norm_num at ha hc
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hc
    push_cast at ha hc
    exact ⟨ha, hc⟩

end Mo291531

theorem OMA.solution : type_of% @OMA.S_mo_291531_c2.main := by
  refine ⟨⟨by decide +kernel, by decide +kernel⟩, fun p hp h5 => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  have h5ne : ((5 : ℕ) : ZMod p) ≠ 0 := Mo291531.small_ne p 5 (by norm_num) h5
  have h2ne : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast Mo291531.small_ne p 2 (by norm_num) (by omega)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    exact_mod_cast Mo291531.small_ne p 4 (by norm_num) (by omega)
  have hpow1 : 1 ≤ 5 ^ (p - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hfer : p ∣ 5 ^ (p - 1) - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow1]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one (by exact_mod_cast h5ne)]
    simp
  have hQ : 5 ^ (p - 1) - 1 = p * OMA.S_mo_291531_c2.fermatQuot p := (Nat.mul_div_cancel' hfer).symm
  generalize OMA.S_mo_291531_c2.fermatQuot p = Q at hQ ⊢
  have hQ' : 5 ^ p = 5 * (1 + p * Q) := by
    rw [← hQ, Nat.add_sub_cancel' hpow1, ← pow_succ']
    congr 1
    have := hp.two_le
    omega
  have hQz : (5 : ℤ) ^ (p - 1) - 1 = p * Q := by
    have := congrArg (Nat.cast : ℕ → ℤ) hQ
    rw [Nat.cast_sub hpow1] at this
    push_cast at this
    exact this
  obtain ⟨S, _, ζ, i5, hN, hP, hi, hE⟩ := Mo291531.exists_ring p hp h5
  have h5S : (5 : S) ^ p = 5 * (1 + p * (Q : S)) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → S) hQ'
  have hE0 : ∀ a : ℤ, (a : S) = 0 → (p : ℤ) ^ 2 ∣ a :=
    fun a h => (hE a 0 0 0 (by simpa using h)).1
  have z5 := Mo291531.root_five ζ hN
  have hζp : ζ ^ p = ζ ^ (p % 5) := pow_eq_pow_mod p z5
  refine ⟨hfer, fun h10 => ?_, fun h10 => ?_, fun h10 => ?_, fun h10 => ?_⟩
  · rw [show p % 5 = 1 by omega, pow_one] at hζp
    obtain ⟨hd, U⟩ := Mo291531.fib_plus p hp hodd ζ hN hP hE (Or.inl hζp)
    have hΦ : Nat.fib (p - 1) = p * (Nat.fib (p - 1) / p) := (Nat.mul_div_cancel' hd).symm
    generalize Nat.fib (p - 1) / p = Φ at hΦ U ⊢
    have K := Mo291531.key_one p hp hodd ζ (Q : S) (Φ : S) i5 hN hP h5S hi hζp U
    have F := Mo291531.finish p h5 hE0 ((Q : ℤ) + Φ) (by push_cast; linear_combination K)
    push_cast at F
    have V : 4 * (OMA.S_mo_291531_c2.halfSum p 1 - OMA.S_mo_291531_c2.halfSum p 3) = -((Q : ZMod p) + (Φ : ZMod p)) := by
      linear_combination -F
    exact ⟨hd, V, Mo291531.iff_fin p 4 _ _ h4ne ((Q : ℤ) + Φ) _
      (by rw [hQz, hΦ]; push_cast; ring) (Or.inr (by push_cast; exact V))⟩
  · rw [show p % 5 = 3 by omega] at hζp
    obtain ⟨hd, U⟩ := Mo291531.fib_minus p hp hodd ζ hN hP hE (Or.inr hζp)
    have hΦ : Nat.fib (p + 1) = p * (Nat.fib (p + 1) / p) := (Nat.mul_div_cancel' hd).symm
    generalize Nat.fib (p + 1) / p = Φ at hΦ U ⊢
    have K := Mo291531.key_three p hp hodd ζ (Q : S) (Φ : S) i5 hN hP h5S hi hζp U
    have F := Mo291531.finish p h5 hE0 (-4 * (Φ : ℤ)) (by push_cast; linear_combination K)
    push_cast at F
    have V : OMA.S_mo_291531_c2.halfSum p 1 - OMA.S_mo_291531_c2.halfSum p 3 = (Φ : ZMod p) :=
      mul_left_cancel₀ (neg_ne_zero.2 h4ne) F
    exact ⟨hd, V, Mo291531.iff_fin p 1 _ _ one_ne_zero (Φ : ℤ) _
      (by rw [hΦ]; push_cast; ring) (Or.inl (by rw [one_mul]; push_cast; exact V))⟩
  · rw [show p % 5 = 2 by omega] at hζp
    obtain ⟨hd, U⟩ := Mo291531.fib_minus p hp hodd ζ hN hP hE (Or.inl hζp)
    have hΦ : Nat.fib (p + 1) = p * (Nat.fib (p + 1) / p) := (Nat.mul_div_cancel' hd).symm
    generalize Nat.fib (p + 1) / p = Φ at hΦ U ⊢
    have K := Mo291531.key_two p hp hodd ζ (Q : S) (Φ : S) i5 hN hP h5S hi hζp U
    have F := Mo291531.finish p h5 hE0 (-((Q : ℤ) - 5 * Φ)) (by push_cast; linear_combination K)
    push_cast at F
    have V : 4 * (OMA.S_mo_291531_c2.halfSum p 1 - OMA.S_mo_291531_c2.halfSum p 3) = (Q : ZMod p) - 5 * (Φ : ZMod p) := by
      linear_combination -F
    exact ⟨hd, V, Mo291531.iff_fin p 4 _ _ h4ne ((Q : ℤ) - 5 * Φ) _
      (by rw [hQz, hΦ]; push_cast; ring) (Or.inl (by push_cast; exact V))⟩
  · rw [show p % 5 = 4 by omega] at hζp
    obtain ⟨hd, U⟩ := Mo291531.fib_plus p hp hodd ζ hN hP hE (Or.inr hζp)
    have hΦ : Nat.fib (p - 1) = p * (Nat.fib (p - 1) / p) := (Nat.mul_div_cancel' hd).symm
    generalize Nat.fib (p - 1) / p = Φ at hΦ U ⊢
    have K := Mo291531.key_four p hp hodd ζ (Q : S) (Φ : S) i5 hN hP h5S hi hζp U
    have F := Mo291531.finish p h5 hE0 (-2 * (Φ : ℤ)) (by push_cast; linear_combination K)
    push_cast at F
    have V : 2 * (OMA.S_mo_291531_c2.halfSum p 1 - OMA.S_mo_291531_c2.halfSum p 3) = (Φ : ZMod p) :=
      mul_left_cancel₀ (neg_ne_zero.2 h2ne) (by linear_combination F)
    exact ⟨hd, V, Mo291531.iff_fin p 2 _ _ h2ne (Φ : ℤ) _
      (by rw [hΦ]; push_cast; ring) (Or.inl (by push_cast; exact V))⟩
