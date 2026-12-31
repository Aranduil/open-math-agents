import OMAReductions.R_oeis_a228289_R1
import Mathlib

namespace On05A228289

open OMA.S_oeis_a228289 Finset
open scoped Nat

private noncomputable def rf (x : ℂ) : ℂ := (Complex.Gamma (x+1))⁻¹

private noncomputable def hf (x : ℂ) : ℂ := Complex.Gamma (2*x+1) * rf x ^ 4

private lemma rf_succ (x : ℂ) : rf x = (x+1) * rf (x+1) :=
  Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one _

private lemma rf_neg (a b : ℕ) (h : a < b) : rf (a - b) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [rf, show (a:ℂ) - (a+d+1 : ℕ) + 1 = -d by push_cast; ring, Complex.Gamma_neg_nat_eq_zero, inv_zero]

private lemma hf_down (x : ℂ) (h1 : 2*x+1 ≠ 0) : hf x = (x+1)^3/(2*(2*x+1)) * hf (x+1) := by
  rw [hf, hf, rf_succ x, show 2*(x+1)+1 = 2*x+1+1+1 by ring]
  by_cases h2 : x+1 = 0
  · simp [h2]
  · rw [Complex.Gamma_add_one (2*x+1+1) fun e => h2 (by linear_combination e/2), Complex.Gamma_add_one _ h1]
    field_simp
    ring

private def sunSum (n : ℕ) : ℤ :=
  ∑ j ∈ range (n/2+1), (4:ℤ)^(n-2*j) * (((2*j).choose j ^ 2 * (3*j).choose j : ℕ):ℤ) *
    ((n+j).choose (3*j):ℤ)

private noncomputable def Fq (m j : ℕ) : ℂ :=
  4^m * (2*j)! * (m+j)! / (j !^5 * 4^(2*j)) * rf (m - (2*j : ℕ))

private noncomputable def CFq (n j : ℕ) : ℂ :=
  -12 * j^4 * (3*n+4) * (2*j)! * (n+j)! * 4^(n+2) / (j !^5 * 4^(2*j)) * rf ((n+2 : ℕ) - (2*j : ℕ))

private noncomputable def Gq (m i : ℕ) : ℂ := (m !)^2 * hf i * hf (m - i)

private noncomputable def CGq (n i : ℕ) : ℂ :=
  i^3 * (4*i^3 - (18*n+30)*i^2 + (26*n^2+89*n+74)*i - (12*n^3+62*n^2+104*n+56)) /
    ((n+2)^2 * (2*(n+1-i)+1)) * Gq (n+2) i

private noncomputable def Lop (n : ℕ) (u : ℕ → ℂ) : ℂ :=
  (n+2)^3 * u (n+2) - 2*(2*n+3)*(5*n^2+15*n+12) * u (n+1) + 64*(n+1)^3 * u n

private lemma Gq_zero (m i : ℕ) (h : m < i) : Gq m i = 0 := by
  simp [Gq, hf, rf_neg _ _ h]

private lemma F_sum (n : ℕ) : (sunSum n : ℂ) = ∑ j ∈ range (n+1), Fq n j := by
  rw [sunSum, Int.cast_sum, ← sum_subset (range_subset_range.2 (by omega : n/2+1 ≤ n+1))
    fun j _ hj => by rw [Fq, rf_neg _ _ (by simp at hj; omega), mul_zero]]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨d, rfl⟩ : ∃ d, n = 2*j+d := ⟨n-2*j, by simp at hj; omega⟩
  rw [Fq, Nat.add_sub_cancel_left, show ((2*j+d : ℕ):ℂ) - (2*j : ℕ) = d by push_cast; ring, rf,
    Complex.Gamma_nat_eq_factorial, show 2*j+d+j = 3*j+d by omega]
  push_cast [Nat.cast_choose ℂ (show j ≤ 2*j by omega), Nat.cast_choose ℂ (show j ≤ 3*j by omega),
    Nat.cast_add_choose]
  rw [show 2*j-j = j by omega, show 3*j-j = 2*j by omega, pow_add]
  have : ((3*j)! : ℂ) ≠ 0 := mod_cast (3*j).factorial_ne_zero
  field_simp

private lemma G_sum (n : ℕ) : (domb n : ℂ) = ∑ i ∈ range (n+1), Gq n i := by
  have e (k : ℕ) : hf k = (k+k)! / (k ! : ℂ)^4 := by
    rw [hf, rf, two_mul, ← Nat.cast_add, Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial]
    ring
  rw [domb, Int.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨d, rfl⟩ : ∃ d, n = i+d := ⟨n-i, by simp at hi; omega⟩
  rw [Gq, show ((i+d : ℕ):ℂ) - i = d by push_cast; ring, e, e, show 2*(i+d)-2*i = d+d by omega,
    Nat.add_sub_cancel_left, two_mul]
  push_cast [Nat.cast_add_choose]
  ring

private lemma f_zeil (n j : ℕ) : Lop n (Fq · j) = CFq n (j+1) - CFq n j := by
  have : (j ! : ℂ) ≠ 0 := mod_cast j.factorial_ne_zero
  have : (j:ℂ)+1 ≠ 0 := mod_cast j.succ_ne_zero
  simp only [Lop, Fq, CFq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [show (n:ℂ)+2-2*(j+1) = n-2*j by ring, show (n:ℂ)+2-2*j = n-2*j+1+1 by ring,
    show (n:ℂ)+1-2*j = n-2*j+1 by ring, rf_succ (n-2*j), rf_succ (n-2*j+1)]
  simp only [show n+2+j = n+j+1+1 by omega, show n+1+j = n+j+1 by omega, ← add_assoc n j,
    Nat.mul_add, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma g_zeil (n i : ℕ) : Lop n (Gq · i) = CGq n (i+1) - CGq n i := by
  have o (k : ℤ) : 2*(k:ℂ)+1 ≠ 0 := mod_cast (show 2*k+1 ≠ 0 by omega)
  have a := o (n-i)
  have b := o (n-i+1)
  have c := o i
  push_cast at a b c
  have : (n:ℂ)+2 ≠ 0 := mod_cast (n+1).succ_ne_zero
  have : (i:ℂ)+1 ≠ 0 := mod_cast i.succ_ne_zero
  simp only [Lop, CGq, Gq, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [show (n:ℂ)+2-(i+1) = n-i+1 by ring, show (n:ℂ)+2-i = n-i+1+1 by ring,
    show (n:ℂ)+1-(i+1) = n-i by ring, show (n:ℂ)+1-i = n-i+1 by ring,
    hf_down _ a, hf_down _ b, hf_down _ c]
  simp only [Nat.factorial_succ]
  push_cast
  field_simp
  ring

private lemma L_sum (a : ℕ → ℤ) (T : ℕ → ℕ → ℂ) (C : ℕ → ℂ) (n : ℕ)
    (ha : ∀ m, (a m : ℂ) = ∑ j ∈ range (m+1), T m j) (hT : ∀ m j, m < j → T m j = 0)
    (e : ∀ j, Lop n (T · j) = C (j+1) - C j) (h0 : C 0 = 0) (h1 : C (n+3) = 0) :
    Lop n (fun m => a m) = 0 := by
  have s : ∀ m < n+3, (a m : ℂ) = ∑ j ∈ range (n+3), T m j := fun m hm =>
    (ha m).trans (sum_subset (range_subset_range.2 (by omega)) fun j _ hj => hT m j (by simpa using hj))
  have := sum_range_sub C (n+3)
  simp only [← e, h0, h1, sub_zero] at this
  simpa only [Lop, s n (by omega), s (n+1) (by omega), s (n+2) (by omega), sum_add_distrib,
    sum_sub_distrib, ← mul_sum] using this

private lemma key : ∀ n : ℕ, domb n = sunSum n
  | 0 => by decide
  | 1 => by decide
  | n+2 => by
    have a := L_sum sunSum Fq (CFq n) n F_sum
      (fun m j h => by rw [Fq, rf_neg _ _ (by omega), mul_zero]) (f_zeil n) (by simp [CFq])
      (by rw [CFq, rf_neg _ _ (by omega), mul_zero])
    have b := L_sum domb Gq (CGq n) n G_sum Gq_zero (g_zeil n) (by simp [CGq])
      (by rw [CGq, Gq_zero _ _ (by omega), mul_zero])
    simp only [Lop, key n, key (n+1)] at a b
    apply Int.cast_injective (α := ℂ)
    exact mul_left_cancel₀ (show ((n:ℂ)+2)^3 ≠ 0 from mod_cast pow_ne_zero 3 (n+1).succ_ne_zero)
      (by linear_combination b - a)

end On05A228289

theorem OMA.solution : OMA.R_oeis_a228289_R1.H1 := by
  exact On05A228289.key
