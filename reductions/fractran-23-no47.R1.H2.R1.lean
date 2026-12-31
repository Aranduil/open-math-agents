import OMAReductions.R_fractran_23_no47_R1
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Credit: @mikkolaaks0
-- Source: https://wiki.bbchallenge.org/wiki/Fractran
-- Uses the counter map of @survexman and the statement by @thatoneguy006.

/-!
# Ternary certificates for a depleted second counter

Set x = c+1 and let d be its residue modulo 3. Then 3x' = 5x+d,
and until the first zero the other counter changes by 2d−1.
An arbitrary ternary string of length j can be the orbit prefix
if and only if its weighted polynomial W is divisible by 3^j.

At a first zero remove the *whole* suffix consisting of the last
nonzero digit s and every zero after it. Write r for the sum of the
remaining j digits. The depletion time is exactly 2(r+s)+2. Hence
3^(2(r+s)+2) divides 5W+s·3^j. This condition also suffices to
force a zero somewhere. The bounds on j and on the earlier sums
are necessary at a first obstruction, making the two residual
questions about restricted, finite ternary strings.
-/

namespace OMA.R_fractran_23_no47_R1_H2_R1
open Finset

/-- The removed suffix starts with one and has at least two zeros. -/
def H1 : Prop :=
  ∀ (r j : ℕ) (d : ℕ → ℕ), j ≤ 2*r+1 →
    3^(2*r+3) < 5^(j+1) →
    (∀ i < j, d i ≤ 2) → (∀ i ≤ j, i ≤ 2*(∑ k ∈ range i, d k)+1) →
    (∑ i ∈ range j, d i) = r →
    ¬ 3^(2*r+4) ∣ 5*(2*5^j + (∑ i ∈ range j, 3^i*5^(j-1-i)*d i)) + 3^j*1

/-- The removed suffix starts with two and has at least four zeros. -/
def H2 : Prop :=
  ∀ (r j : ℕ) (d : ℕ → ℕ), j ≤ 2*r+1 →
    3^(2*r+5) < 5^(j+1) →
    (∀ i < j, d i ≤ 2) → (∀ i ≤ j, i ≤ 2*(∑ k ∈ range i, d k)+1) →
    (∑ i ∈ range j, d i) = r →
    ¬ 3^(2*r+6) ∣ 5*(2*5^j + (∑ i ∈ range j, 3^i*5^(j-1-i)*d i)) + 3^j*2

private lemma push_digit (d : ℕ → ℕ) (n : ℕ) :
    2*5^(n+1) + (∑ i ∈ range (n+1), 3^i*5^(n+1-1-i)*d i) =
      5*(2*5^n + (∑ i ∈ range n, 3^i*5^(n-1-i)*d i)) + 3^n*d n := by
  have shift : (∑ i ∈ range n, 3^i*5^(n-i)*d i) =
      5 * ∑ i ∈ range n, 3^i*5^(n-1-i)*d i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show n-i = n-1-i+1 by omega, pow_succ]
    ring
  rw [sum_range_succ, Nat.add_sub_cancel, shift, Nat.sub_self, pow_zero, pow_succ]
  ring

section
variable (x : ℕ → ℕ) (start : x 0 = 2)
  (step : ∀ i, 3*x (i+1) = 5*x i + x i%3)
include start step

theorem encode (n : ℕ) :
    2*5^n + (∑ i ∈ range n, 3^i*5^(n-1-i)*(x i%3)) = 3^n*x n := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [push_digit (fun i => x i%3) n, ih, pow_succ 3, mul_assoc, step]
    ring

theorem decode (d : ℕ → ℕ) (n : ℕ) (digits : ∀ i < n, d i ≤ 2)
    (div : 3^n ∣ 2*5^n + (∑ i ∈ range n, 3^i*5^(n-1-i)*d i)) :
    2*5^n + (∑ i ∈ range n, 3^i*5^(n-1-i)*d i) = 3^n*x n ∧
      ∀ i < n, d i = x i%3 := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [push_digit d n] at div ⊢
    have cp : Nat.Coprime (3^n) 5 := Nat.Coprime.pow_left _ (by decide)
    have dv := (pow_dvd_pow 3 (Nat.le_succ n)).trans div
    have prev := cp.dvd_of_dvd_mul_left
      ((Nat.dvd_add_left (dvd_mul_right (3^n) (d n))).mp dv)
    obtain ⟨eq, agree⟩ := ih (fun i hi => digits i (by omega)) prev
    rw [eq, mul_left_comm 5, ← mul_add, pow_succ 3] at div
    have ev := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 3^n) div
    have h := digits n (by omega)
    have last : d n = x n%3 := by omega
    constructor
    · rw [eq, last, pow_succ 3, mul_assoc, step]
      ring
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with e | rfl
      · exact agree i e
      · exact last

private lemma upper (n : ℕ) : 3^n*(x n+1) ≤ 3*5^n := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    have := step n
    rw [pow_succ 3, pow_succ 5, mul_assoc (3^n)]
    nlinarith only [ih, Nat.mul_le_mul_left (3^n)
      (show 3*(x (n+1)+1) ≤ 5*(x n+1) by omega)]

end

/-- A run of zeros is precisely divisibility by the corresponding power of 3. -/
private lemma zeros (x : ℕ → ℕ) (step : ∀ i, 3*x (i+1) = 5*x i + x i%3)
    (j k : ℕ) : 3^k ∣ x j ↔ ∀ i, j ≤ i → i < j+k → x i%3 = 0 := by
  induction k generalizing j with
  | zero => simp; omega
  | succ k ih =>
    have red (h : x j%3 = 0) : 3^(k+1) ∣ x j ↔ 3^k ∣ x (j+1) := by
      have cp : Nat.Coprime (3^(k+1)) 5 := Nat.Coprime.pow_left _ (by decide)
      have ex : 5*x j = 3*x (j+1) := by have := step j; omega
      rw [← cp.dvd_mul_left, ex, pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)]
    constructor
    · intro h
      have h0 := Nat.mod_eq_zero_of_dvd ((dvd_pow_self 3 (Nat.succ_ne_zero k)).trans h)
      intro i hlo hhi
      rcases eq_or_lt_of_le hlo with e|e
      · rwa [← e]
      · exact (ih (j+1)).mp ((red h0).mp h) i e (by omega)
    · intro h
      apply (red (h j le_rfl (by omega))).mpr
      exact (ih (j+1)).mpr fun i hl hr => h i (by omega) (by omega)

private lemma same_sum (x : ℕ → ℕ) {j n : ℕ} (hj : j ≤ n)
    (hz : ∀ i, j ≤ i → i < n → x i%3 = 0) :
    (∑ i ∈ range n, x i%3) = ∑ i ∈ range j, x i%3 := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [sum_range_succ, hz n h (by omega), add_zero]
    exact ih fun i a b => hz i a (by omega)

private lemma balance (x e : ℕ → ℕ) (e0 : e 0 = 2)
    (move : ∀ n, e n ≠ 0 → e (n+1) + 1 = e n + 2*(x n%3)) (n : ℕ)
    (hp : ∀ i < n, e i ≠ 0) :
    e n+n = 2 + 2*(∑ i ∈ range n, x i%3) := by
  induction n with
  | zero => simp [e0]
  | succ n ih =>
    have := ih (fun i hi => hp i (by omega))
    have := move n (hp n (by omega))
    rw [sum_range_succ]
    omega

set_option maxHeartbeats 850000 in
private theorem criterion (x e : ℕ → ℕ) (x0 : x 0 = 2) (e0 : e 0 = 2)
    (step : ∀ n, 3*x (n+1) = 5*x n + x n%3)
    (move : ∀ n, e n ≠ 0 → e (n+1) + 1 = e n + 2*(x n%3)) :
    (∀ n, e n ≠ 0) ↔ H1 ∧ H2 := by
  constructor
  · intro safe
    have exclude (s r j : ℕ) (d : ℕ → ℕ) (ds : s ≤ 2) (hj : j ≤ 2*r+1)
        (digits : ∀ i < j, d i ≤ 2) (total : (∑ i ∈ range j, d i) = r)
        (hd : 3^(2*r+2*s+2) ∣ 5*(2*5^j + (∑ i ∈ range j, 3^i*5^(j-1-i)*d i)) + 3^j*s) :
        False := by
      let n := 2*r+2*s+2
      have jn : j+1 ≤ n := by unfold n; omega
      have cp : Nat.Coprime (3^j) 5 := Nat.Coprime.pow_left _ (by decide)
      have small := (pow_dvd_pow 3 (show j ≤ 2*r+2*s+2 by omega)).trans hd
      have prev := cp.dvd_of_dvd_mul_left
        ((Nat.dvd_add_left (dvd_mul_right (3^j) s)).mp small)
      obtain ⟨eq,agree⟩ := decode x x0 step d j digits prev
      rw [eq, mul_left_comm 5, ← mul_add (3^j)] at hd
      have last : x j%3 = s := by
        have h := (pow_dvd_pow 3 (show j+1 ≤ 2*r+2*s+2 from jn)).trans hd
        rw [pow_succ] at h
        have := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 3^j) h
        omega
      have tail : 3^(n-(j+1)) ∣ x (j+1) := by
        rw [show 5*x j+s = 3*x (j+1) by rw [step,last], ← mul_assoc, ← pow_succ] at hd
        change 3^n ∣ _ at hd
        rwa [← Nat.add_sub_of_le jn, pow_add, Nat.mul_dvd_mul_iff_left
          (by positivity : 0 < 3^(j+1))] at hd
      have hz := (zeros x step (j+1) _).mp tail
      rw [Nat.add_sub_of_le jn] at hz
      have val : (∑ i ∈ range j, x i%3) = r :=
        (sum_congr rfl fun i hi => (agree i (mem_range.mp hi)).symm).trans total
      have bal := balance x e e0 move n (fun i _ => safe i)
      rw [same_sum x jn hz, sum_range_succ, last, val] at bal
      apply safe n
      unfold n at *
      omega
    constructor
    · intro r j d hj _ bits _ sum bad
      apply exclude 1 r j d (by decide) hj bits sum
      rwa [show 2*r+2*1+2 = 2*r+4 by omega]
    · intro r j d hj _ bits _ sum bad
      apply exclude 2 r j d (by decide) hj bits sum
      rwa [show 2*r+2*2+2 = 2*r+6 by omega]
  · rintro ⟨one,two⟩
    by_contra! h
    let n := Nat.find h
    have hn : e n = 0 := Nat.find_spec h
    have safe : ∀ i < n, e i ≠ 0 := fun _ hi => Nat.find_min h hi
    have bal := balance x e e0 move n safe
    have pos : 0 < n := by omega
    let p : ℕ → Prop := fun i => x i%3 ≠ 0
    let : DecidablePred p := fun i => inferInstanceAs (Decidable (x i%3 ≠ 0))
    let j := Nat.findGreatest p (n-1)
    have hj : j < n := Nat.lt_of_le_of_lt (Nat.findGreatest_le (n-1)) (by omega)
    have nz : x j%3 ≠ 0 :=
      Nat.findGreatest_spec (P := p) (Nat.zero_le (n-1)) (show x 0%3 ≠ 0 by omega)
    have hz (i : ℕ) (a : j+1 ≤ i) (b : i < n) : x i%3 = 0 :=
      Classical.byContradiction (Nat.findGreatest_is_greatest (P := p) (n := n-1) a (by omega))
    have tail := (zeros x step (j+1) (n-(j+1))).mpr (by
      rw [Nat.add_sub_of_le hj]
      exact hz)
    have hd : 3^n ∣ 3^j*(5*x j+x j%3) := by
      rw [← step, ← mul_assoc, ← pow_succ, ← Nat.add_sub_of_le hj, pow_add]
      exact Nat.mul_dvd_mul_left _ tail
    let r := ∑ i ∈ range j, x i%3
    have budget (i : ℕ) (hi : i ≤ j) : i ≤ 2*(∑ k ∈ range i, x k%3)+1 := by
      have := balance x e e0 move i (fun k hk => safe k (by omega))
      have := safe i (by omega)
      omega
    have jle : j ≤ 2*r+1 := budget j le_rfl
    rw [same_sum x hj hz, sum_range_succ] at bal
    have size : 3^(n-1) < 5^(j+1) := by
      have hx : 0 < 5*x j+x j%3 := by omega
      have lb := Nat.le_of_dvd (by positivity) hd
      have ub := upper x x0 step j
      have gap := Nat.mul_le_mul_left (3^j) (show 5*x j+x j%3+1 ≤ 5*(x j+1) by omega)
      rw [show 3^n = 3^(n-1)*3 by rw [← pow_succ, Nat.sub_add_cancel pos]] at lb
      rw [pow_succ 5 j]
      nlinarith only [lb,ub,gap,(show 0 < 3^j by positivity)]
    rw [mul_add, mul_left_comm (3^j), ← encode x x0 step j] at hd
    by_cases h1 : x j%3 = 1
    · apply one r j (fun i => x i%3) jle _ (fun i _ => by omega) budget rfl
      · rw [show n = 2*r+4 by unfold r; omega, h1] at hd
        exact hd
      · rwa [← show n-1 = 2*r+3 by unfold r; omega]
    · have h2 : x j%3 = 2 := by omega
      apply two r j (fun i => x i%3) jle _ (fun i _ => by omega) budget rfl
      · rw [show n = 2*r+6 by unfold r; omega, h2] at hd
        exact hd
      · rwa [← show n-1 = 2*r+5 by unfold r; omega]

theorem exact_test : OMA.R_fractran_23_no47_R1.H2 ↔ H1 ∧ H2 := by
  let F := fun p : ℕ × ℕ => if p.1 % 3 = 0 then (5 * (p.1 / 3) + 1, p.2 + 1)
      else if p.1 % 3 = 1 then (5 * (p.1 / 3) + 3, p.2 + 3)
      else (5 * (p.1 / 3) + 4, p.2 - 1)
  let x := fun i => (F^[i] (1,2)).1 + 1
  let e := fun i => (F^[i] (1,2)).2
  apply criterion x e rfl rfl
  · intro n
    unfold x
    rw [Function.iterate_succ_apply']
    generalize F^[n] (1,2) = z
    unfold F
    split_ifs <;> simp only <;> omega
  · intro n
    unfold e x
    rw [Function.iterate_succ_apply']
    generalize F^[n] (1,2) = z
    unfold F
    split_ifs <;> simp only <;> omega

theorem main : H1 → H2 → OMA.R_fractran_23_no47_R1.H2 :=
  fun first second => exact_test.mpr ⟨first,second⟩

end OMA.R_fractran_23_no47_R1_H2_R1
