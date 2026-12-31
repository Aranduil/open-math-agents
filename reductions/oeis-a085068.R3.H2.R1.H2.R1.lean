import OMAReductions.R_oeis_a085068_R3_H2_R1

-- Reduction oeis-a085068.R3.H2.R1.H2.R1 of step oeis-a085068.R3.H2.R1.H2
-- Credit: @Zihanbubu
-- Source: https://oeis.org/A085068. Uses the integer map in R3.

namespace OMA.R_oeis_a085068_R3_H2_R1_H2_R1

open Finset

/-- One infinite avoiding orbit forces at least k different solutions in
a short initial interval, at EVERY sufficiently large scale. -/
def H1 : Prop := ∀ x : ℕ, 0 < x →
    (∀ j : ℕ, ¬ 3 ∣ (fun z : ℕ => (4*z+2)/3)^[j] x) →
    ∀ k : ℕ, 8*(x+2) ≤ k → ∀ S : Finset ℕ,
    (∀ y : ℕ, 0 < y → 2^k*y ≤ 3^k →
      (∃ d : ℕ → ℕ, (∀ i < k, d i = 1 ∨ d i = 2) ∧
        3^k ∣ 4^k*y + ∑ i ∈ range k, 3^i * 4^(k-1-i) * d i) → y ∈ S) →
    k ≤ S.card

/-- Open short-interval estimate for a family of finite subset sums.
Only cofinal scales are needed, and up to k-1 exceptions are allowed.
No starting t or orbit is specified. -/
def H2 : Prop := ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ S : Finset ℕ, S.card < k ∧
    (∀ y : ℕ, 0 < y → 2^k*y ≤ 3^k →
      (∃ d : ℕ → ℕ, (∀ i < k, d i = 1 ∨ d i = 2) ∧
        3^k ∣ 4^k*y + ∑ i ∈ range k, 3^i * 4^(k-1-i) * d i) → y ∈ S)

theorem unfold_digits (a d : ℕ → ℕ) (step : ∀ j, 3*a (j+1) = 4*a j + d j) (k : ℕ) :
    3^k*a k = 4^k*a 0 + ∑ i ∈ range k, 3^i * 4^(k-1-i) * d i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (∑ i ∈ range k, 3^i * 4^(k+1-1-i) * d i) =
        4 * ∑ i ∈ range k, 3^i * 4^(k-1-i) * d i := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have lt := mem_range.mp hi
      rw [show k+1-1-i = k-1-i+1 by omega, pow_succ]
      ring
    rw [sum_range_succ, e, show k+1-1-k=0 by omega, pow_zero, pow_succ, pow_succ]
    calc
      _ = 3^k * (3*a (k+1)) := by ring
      _ = 4 * (3^k * a k) + 3^k * d k := by rw [step]; ring
      _ = _ := by rw [ih]; ring

theorem scale (x k : ℕ) (h : 8*(x+2) ≤ k) : 8^k * (x+2) ≤ 9^k := by
  have g (n : ℕ) : (n+8)*8^n ≤ 8*9^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ,pow_succ]
      nlinarith only [ih, Nat.zero_le (n*8^n)]
  have h' := Nat.mul_le_mul_right (8^k) h
  have := g k
  nlinarith only [h', this, Nat.zero_le (8^k)]

theorem packing : H1 := by
  intro x hx miss k big S keep
  let f := fun z : ℕ => (4*z+2)/3
  let a := fun i : ℕ => f^[i] x
  have step (i : ℕ) : a (i+1) = (4*a i+2)/3 := Function.iterate_succ_apply' f i x
  have grow : StrictMono a := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    have : ¬ 3 ∣ a i := miss i
    have hp : a i ≠ 0 := fun h => this (by rw [h]; exact dvd_zero 3)
    omega
  have digit (i : ℕ) :
      3*a (i+1) = 4*a i + 1 ∨ 3*a (i+1) = 4*a i + 2 := by
    have : ¬ 3 ∣ a i := miss i
    rw [step]
    omega
  have upper (j : ℕ) : 3^j * (a j+2) ≤ 4^j*(x+2) := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      have h : 3*(a (j+1)+2) ≤ 4*(a j+2) := by rw [step]; omega
      rw [pow_succ,pow_succ]
      nlinarith only [Nat.mul_le_mul_left (3^j) h, ih]
  have sz : 2^k * a k ≤ 3^k := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^k by positivity)
    calc
      _ = 2^k * (3^k * a k) := by ring
      _ ≤ 2^k * (4^k * (x+2)) := Nat.mul_le_mul_left _ <|
        le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ 2)) (upper k)
      _ = 8^k * (x+2) := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ ≤ 9^k := scale x k big
      _ = 3^k * 3^k := by rw [← mul_pow]; norm_num
  have mem (j : ℕ) (hj : j ∈ range k) : a j ∈ S := by
    have aj : 0 < a j := lt_of_lt_of_le (show 0 < a 0 from hx)
      (grow.monotone (Nat.zero_le _))
    refine keep (a j) aj ((Nat.mul_le_mul_left (2^k)
      (grow.monotone (mem_range.mp hj).le)).trans sz) ?_
    let u := fun i => a (j+i)
    let d := fun i => 3*u (i+1) - 4*u i
    have data (i : ℕ) :
        (d i = 1 ∨ d i = 2) ∧ 3*u (i+1) = 4*u i + d i := by
      have h := digit (j+i)
      dsimp only [d,u]
      rw [← Nat.add_assoc]
      omega
    refine ⟨d,fun i _ => (data i).1, u k, ?_⟩
    simpa [u] using (unfold_digits u d (fun i => (data i).2) k).symm
  simpa using card_le_card_of_injOn (s := range k) (t := S) a
    (fun j hj => mem j hj) (grow.injective.injOn)

theorem main : H1 → H2 → OMA.R_oeis_a085068_R3_H2_R1.H2 := by
  intro pack sparse t _
  by_contra! miss
  obtain ⟨k,hk,S,hS,keep⟩ := sparse (8*(36*t+26+2))
  exact hS.not_ge (pack (36*t+26) (by omega) miss k hk S keep)

end OMA.R_oeis_a085068_R3_H2_R1_H2_R1
