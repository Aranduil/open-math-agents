import OMAReductions.R_oeis_a377285_R1_H2_R1

/-
Reduction of the many-hit case of A377285. Credit: @TheBeems.
H1 and H2 are independent filters. H3 is the remaining nonvanishing problem.

For H1, Lucas forces the hit offsets to be multiples of d = 2^a.
The four positive square roots are prime to six, so their span is at
least eight. Their squares agree modulo 8d. For two odd roots one of
their sum and difference has exactly one factor of two, so the roots
lie in at most two classes modulo 4d, up to sign. Two in the same
class force span at least 4d.

For H2, divide the distinct partition product by Euler's product.
Each factor of the ratio is 1 + 2X^j/(1-X^j). Modulo four the cross
terms vanish, and divisor counts are odd precisely at squares.
Euler's pentagonal signs are read off from the roots modulo twelve.
-/

namespace OMA.R_oeis_a377285_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a377285
open scoped BigOperators

/-- A spacing bound for every power of two dividing the order. -/
def H1 : Prop := ∀ n s : ℕ, 0 < n →
  let hits := (range (n+1)).filter fun k => Odd (n.choose k) ∧
    (24*(s+k)+1).sqrt ^ 2 = 24*(s+k)+1
  4 ≤ hits.card → ∀ a : ℕ, 2^a ∣ n →
    ((24*s+1).sqrt + max 8 (4*2^a))^2 ≤ 24*(s+n)+1

/-- A coefficientwise mod-four formula independent of the order. -/
def H2 : Prop :=
  let E := fun j : ℕ =>
    let u := (24*j+1).sqrt
    if u^2 = 24*j+1 then (if u%12 = 1 ∨ u%12 = 11 then (1 : ℤ) else -1) else 0
  let g := fun j : ℕ => E j + 2 * ∑ h ∈ Icc 1 j.sqrt, E (j - h^2)
  ∀ j : ℕ, (4 : ℤ) ∣ (q j : ℤ) - g j

/-- Residual collisions passing both the spacing and the mod-four test. -/
def H3 : Prop :=
  let E := fun j : ℕ =>
    let u := (24*j+1).sqrt
    if u^2 = 24*j+1 then (if u%12 = 1 ∨ u%12 = 11 then (1 : ℤ) else -1) else 0
  let g := fun j : ℕ => E j + 2 * ∑ h ∈ Icc 1 j.sqrt, E (j - h^2)
  ∀ n s : ℕ, 12 < n → 2*s ≤ n*(3*n-1) →
  let hits := (range (n+1)).filter fun k => Odd (n.choose k) ∧
    (24*(s+k)+1).sqrt ^ 2 = 24*(s+k)+1
  let w := fun k : ℕ => (-1 : ℤ)^(n-k) * (n.choose k : ℤ)
  4 ≤ hits.card → Even hits.card →
  (∀ a : ℕ, 2^a ∣ n → ((24*s+1).sqrt + max 8 (4*2^a))^2 ≤ 24*(s+n)+1) →
  (4 : ℤ) ∣ (∑ k ∈ range (n+1), w k * g (s+k)) →
  (∑ k ∈ range (n+1), w k * (q (s+k) : ℤ)) ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a377285_R1_H2_R1.H2 := by
  intro hspace hcoeff hrest
  simp only [OMA.R_oeis_a377285_R1_H2_R1.H2]
  intro n s hn hs hmany heven hzero
  let E := fun j : ℕ =>
    let u := (24*j+1).sqrt
    if u^2 = 24*j+1 then (if u%12 = 1 ∨ u%12 = 11 then (1 : ℤ) else -1) else 0
  let g := fun j : ℕ => E j + 2 * ∑ h ∈ Icc 1 j.sqrt, E (j - h^2)
  let w := fun k : ℕ => (-1 : ℤ)^(n-k) * (n.choose k : ℤ)
  have hc : ∀ j : ℕ, (4 : ℤ) ∣ (q j : ℤ) - g j := hcoeff
  have hz : (∑ k ∈ range (n+1), w k * (q (s+k) : ℤ)) = 0 := hzero
  have hdiv : (4 : ℤ) ∣
      ∑ k ∈ range (n+1), w k * ((q (s+k) : ℤ) - g (s+k)) :=
    Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (hc (s+k)) (w k)
  simp only [mul_sub, Finset.sum_sub_distrib, hz, zero_sub, dvd_neg] at hdiv
  exact hrest n s hn hs hmany heven (hspace n s (by omega) hmany) hdiv hz

end OMA.R_oeis_a377285_R1_H2_R1_H2_R1