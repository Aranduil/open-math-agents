import OMAStatements.S_oeis_a223084

-- Reduction oeis-a223084.R2 of the trajectory of 80.
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A223084, statement by Sudharsan Rajendiran.
-- Thanks to @Zihanbubu (PR 344892) for the earlier comparison of
-- forward and backward counts. Here both estimates are forward only.

namespace OMA.R_oeis_a223084_R2
open OMA.S_oeis_a223084 Finset

-- Sample at alternate times. A pair of divisions starts at residue 0.
-- Each length need only have one good multiple.
def H1 : Prop :=
  ∀ p : ℕ, 0 < p → ∃ k : ℕ, 0 < k ∧
    8 * (∑ i ∈ range (p*k), if (f^[2*i] 80) % 9 = 0 then 1 else 0) ≤ p*k

-- Two consecutive expansions start in these four classes. This
-- multiple need not be the same as the one used for double divisions.
def H2 : Prop :=
  ∀ p : ℕ, 0 < p → ∃ k : ℕ, 0 < k ∧
    3 * (p*k) ≤ 7 * (∑ i ∈ range (p*k),
      if (f^[2*i] 80) % 9 ∈ ({1,4,5,8} : Finset ℕ) then 1 else 0)

lemma positive (n : ℕ) : 2 ≤ f^[n] 80 := by
  induction n with
  | zero => exact (by decide : 2 ≤ 80)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize f^[n] 80 = x at *
    unfold f
    split_ifs <;> omega

-- At x ≥ 2 each expansion has factor at least 5/4. Thus the factors
-- on the three types of pairs are at least 4/9, 5/6 and 25/16.
-- With base 213/200 the three corresponding integer scores are
-- strictly below those factors after exponentiation.
lemma pair (x : ℕ) (hx : 2 ≤ x) :
    let c : ℚ := 213/200
    (x : ℚ) * c ^ (10 * (if x % 9 ∈ ({1,4,5,8} : Finset ℕ) then 1 else 0 : ℕ)) <
    (f (f x) : ℚ) * c ^ (3 + 10 * (if x % 9 = 0 then 1 else 0 : ℕ)) := by
  have pos : (0:ℚ) < x := by exact_mod_cast (by omega : 0 < x)
  have h (y : ℕ) (hy : 2 ≤ y) :
      2 ≤ f y ∧ (y % 3 = 0 → 3 * f y = 2 * y) ∧ (y % 3 ≠ 0 → 5 * y ≤ 4 * f y) := by
    unfold f
    split_ifs <;> omega
  have ha := h x hx
  have hb := h (f x) ha.1
  have eq : f x = (if x % 3 = 0 then 2*x/3 else
      if x % 3 = 1 then (4*x-1)/3 else (4*x+1)/3) := rfl
  simp only [mem_insert, mem_singleton]
  split_ifs with he hd hd
  · omega
  · have q : 25 * (x:ℚ) ≤ 16 * (f (f x):ℚ) := by
      exact_mod_cast (by split_ifs at eq <;> omega : 25*x ≤ 16*f (f x))
    norm_num
    linarith only [q,pos]
  · have q : 4 * (x:ℚ) ≤ 9 * (f (f x):ℚ) := by
      exact_mod_cast (by split_ifs at eq <;> omega : 4*x ≤ 9*f (f x))
    norm_num
    linarith only [q,pos]
  · have q : 5 * (x:ℚ) ≤ 6 * (f (f x):ℚ) := by
      exact_mod_cast (by split_ifs at eq <;> omega : 5*x ≤ 6*f (f x))
    norm_num
    linarith only [q,pos]

lemma repeated (v : ℕ → ℕ) (p : ℕ) (h : ∀ i, v (i+p) = v i) (k : ℕ) :
    ∑ i ∈ range (p*k), v i = (∑ i ∈ range p, v i) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, add_comm (p*k), sum_range_add]
    simp_rw [add_comm p, h]
    rw [ih, Nat.mul_succ, add_comm]

lemma score (u : ℕ → ℚ) (d e : ℕ → ℕ) (c : ℚ) (hc : 1 < c)
    (h : ∀ i, u i * c ^ (10*e i) < u (i+1) * c ^ (3+10*d i)) (n : ℕ) (hn : 0 < n) :
    u 0 * c ^ (10*∑ i ∈ range n, e i) <
    u n * c ^ (3*n + 10*∑ i ∈ range n, d i) := by
  have cp : 0 < c := by linarith
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      simpa using h 0
    rw [sum_range_succ, sum_range_succ, mul_add, mul_add 10, Nat.mul_succ,
      show 3*n+3+(10*(∑ i ∈ range n, d i)+10*d n) =
        (3*n+10*(∑ i ∈ range n, d i))+(3+10*d n) by omega,
      pow_add, pow_add]
    have a := mul_lt_mul_of_pos_right (ih (by omega)) (pow_pos cp (10*e n))
    have b := mul_lt_mul_of_pos_right (h n) (pow_pos cp (3*n+10*(∑ i ∈ range n, d i)))
    linarith only [a,b]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a223084.main := by
  intro h1 h2 n hn ret
  let p := n-1
  have hp : 0 < p := by unfold p; omega
  have back : f^[p] 80 = 80 := ret
  let x := fun i : ℕ => f^[2*i] 80
  have per (i : ℕ) : x (i+p) = x i := by
    unfold x
    rw [mul_add, two_mul p, Function.iterate_add_apply, Function.iterate_add_apply, back, back]
  let d := fun i : ℕ => if x i % 9 = 0 then 1 else 0
  let e := fun i : ℕ => if x i % 9 ∈ ({1,4,5,8} : Finset ℕ) then 1 else 0
  obtain ⟨k,hk,hD⟩ := h1 p hp
  obtain ⟨l,hl,hE⟩ := h2 p hp
  change 8*(∑ i ∈ range (p*k), d i) ≤ p*k at hD
  change 3*(p*l) ≤ 7*(∑ i ∈ range (p*l), e i) at hE
  rw [repeated d p (fun i => by unfold d; rw [per]), ← mul_assoc] at hD
  rw [repeated e p (fun i => by unfold e; rw [per]), ← mul_assoc, ← mul_assoc] at hE
  have hd := Nat.le_of_mul_le_mul_right hD hk
  have he := Nat.le_of_mul_le_mul_right hE hl
  let c : ℚ := 213/200
  have hc : 1 < c := by norm_num [c]
  have step (i : ℕ) : (x i : ℚ) * c ^ (10*e i) <
      (x (i+1) : ℚ) * c ^ (3+10*d i) := by
    have h : x (i+1) = f (f (x i)) := by
      unfold x
      rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [h]
    exact pair (x i) (positive (2*i))
  have strict := score (fun i => (x i:ℚ)) d e c hc step p hp
  have xp : x p = x 0 := by simpa using per 0
  rw [xp] at strict
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc.le
    (show 3*p + 10*(∑ i ∈ range p, d i) ≤ 10*(∑ i ∈ range p, e i) by omega))
    (Nat.cast_nonneg (x 0)))) strict

end OMA.R_oeis_a223084_R2
