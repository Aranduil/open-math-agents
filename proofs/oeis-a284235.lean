import OMAStatements.S_oeis_a284235

namespace OMA.S_oeis_a284235

open PowerSeries



lemma testBit833 (k : ℕ) : Nat.testBit 833 k = decide (k = 0 ∨ k = 6 ∨ k = 8 ∨ k = 9) := by
  rcases Nat.lt_or_ge k 10 with h | h
  · interval_cases k <;> decide
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num : 833 < 2 ^ 10)
      (Nat.pow_le_pow_right (by norm_num) h))]
    simp; omega

/-- Number of ON neighbors. -/
def nb (P : ℤ → ℤ → Prop) [∀ x y, Decidable (P x y)] (x y : ℤ) : ℕ :=
  (if P (x - 1) y then 1 else 0) + (if P (x + 1) y then 1 else 0) +
    (if P x (y - 1) then 1 else 0) + (if P x (y + 1) then 1 else 0)

/-- Rule 833 in terms of an ON predicate `P` for stage `t`. -/
lemma step (t : ℕ) (P Q : ℤ → ℤ → Prop) [∀ x y, Decidable (P x y)] [∀ x y, Decidable (Q x y)]
    (hP : ∀ x y, state t x y = decide (P x y))
    (hQ : ∀ x y, Q x y ↔ (P x y ∧ nb P x y = 4) ∨
      (¬ P x y ∧ (nb P x y = 0 ∨ nb P x y = 3 ∨ nb P x y = 4))) :
    ∀ x y, state (t + 1) x y = decide (Q x y) := by
  intro x y
  show Nat.testBit 833 _ = _
  rw [testBit833, hP, hP, hP, hP, hP]
  apply Bool.decide_congr
  rw [hQ]
  unfold nb
  by_cases h1 : P x y <;> by_cases h2 : P (x - 1) y <;> by_cases h3 : P (x + 1) y <;>
    by_cases h4 : P x (y - 1) <;> by_cases h5 : P x (y + 1) <;> simp [h1, h2, h3, h4, h5]

abbrev P0 (x y : ℤ) : Prop := x = 0 ∧ y = 0
/-- The OFF cells of stage 1: the diamond of radius 1. -/
abbrev S1 (x y : ℤ) : Prop := x + y ≤ 1 ∧ x - y ≤ 1 ∧ y - x ≤ 1 ∧ -x - y ≤ 1
/-- The checkerboard diamond: `|x| + |y| ≤ t` and `x + y + t` even. -/
abbrev Dm (t : ℕ) (x y : ℤ) : Prop :=
  x + y ≤ t ∧ x - y ≤ t ∧ y - x ≤ t ∧ -x - y ≤ t ∧ (x + y + t) % 2 = 0
/-- The OFF cells of stage 2: `Dm 2` without the origin. -/
abbrev S2 (x y : ℤ) : Prop := Dm 2 x y ∧ ¬ (x = 0 ∧ y = 0)

lemma stage1 : ∀ x y, state 1 x y = decide (¬ S1 x y) := by
  apply step 0 P0 (λ x y ↦ ¬ S1 x y) (λ x y ↦ rfl)
  intro x y
  by_cases h : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3
  · obtain ⟨a,b,c,d⟩ := h
    interval_cases x <;> interval_cases y <;> decide
  · have c : ¬ P0 x y := by unfold P0; omega
    have q : ¬ S1 x y := by unfold S1; omega
    simp (disch := unfold P0; omega) only [nb, if_neg]
    simp [c,q]

lemma stage2 : ∀ x y, state 2 x y = decide (¬ S2 x y) := by
  apply step 1 (λ x y ↦ ¬ S1 x y) (λ x y ↦ ¬ S2 x y) stage1
  intro x y
  by_cases h : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3
  · obtain ⟨a,b,c,d⟩ := h
    interval_cases x <;> interval_cases y <;> decide
  · have c : ¬ S1 x y := by unfold S1; omega
    have q : ¬ S2 x y := by unfold S2 Dm; push_cast; omega
    simp (disch := unfold S1; omega) only [nb, if_pos]
    simp [c,q]

lemma stage3 : ∀ x y, state 3 x y = decide (¬ Dm 3 x y) := by
  apply step 2 (λ x y ↦ ¬ S2 x y) (λ x y ↦ ¬ Dm 3 x y) stage2
  intro x y
  by_cases h : -3 ≤ x ∧ x ≤ 3 ∧ -3 ≤ y ∧ y ≤ 3
  · obtain ⟨a,b,c,d⟩ := h
    interval_cases x <;> interval_cases y <;> decide
  · have c : ¬ S2 x y := by unfold S2 Dm; push_cast; omega
    have q : ¬ Dm 3 x y := by unfold Dm; push_cast; omega
    simp (disch := unfold S2 Dm; push_cast; omega) only [nb, if_pos]
    simp [c,q]

/-- A cell of odd parity has a neighbor in `Dm t` iff it lies in `Dm (t + 1)`. -/
lemma key (t : ℕ) (x y : ℤ) (hp : (x + y + t) % 2 = 1) :
    (Dm t (x - 1) y ∨ Dm t (x + 1) y ∨ Dm t x (y - 1) ∨ Dm t x (y + 1)) ↔ Dm (t + 1) x y := by
  unfold Dm
  push_cast
  constructor
  · rintro (h | h | h | h) <;> omega
  · intro h
    rcases (show 0 < x ∨ x < 0 ∨ (x = 0 ∧ 0 < y) ∨ (x = 0 ∧ y < 0) ∨ (x = 0 ∧ y = 0) by omega)
      with hx | hx | hx | hx | hx
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; omega
    · left; omega

lemma four (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] :
    ¬ (a ∨ b ∨ c ∨ d) ↔ (if ¬a then 1 else 0)+(if ¬b then 1 else 0)+
      (if ¬c then 1 else 0)+(if ¬d then 1 else 0) = 4 := by
  by_cases u : a <;> by_cases v : b <;> by_cases w : c <;> by_cases z : d <;> simp [u,v,w,z]

lemma trans (t : ℕ) (h : ∀ x y, state t x y = decide (¬ Dm t x y)) :
    ∀ x y, state (t + 1) x y = decide (¬ Dm (t + 1) x y) := by
  apply step t (λ x y ↦ ¬ Dm t x y) (λ x y ↦ ¬ Dm (t + 1) x y) h
  intro x y
  rcases Int.emod_two_eq_zero_or_one (x + y + t) with hp | hp
  · have n1 : ¬ Dm t (x - 1) y := by unfold Dm; omega
    have n2 : ¬ Dm t (x + 1) y := by unfold Dm; omega
    have n3 : ¬ Dm t x (y - 1) := by unfold Dm; omega
    have n4 : ¬ Dm t x (y + 1) := by unfold Dm; omega
    have q : ¬ Dm (t + 1) x y := by unfold Dm; push_cast; omega
    unfold nb
    by_cases hc : Dm t x y <;> simp [n1, n2, n3, n4, q, hc]
  · have hc : ¬ Dm t x y := by unfold Dm; omega
    have hk := key t x y hp
    unfold nb
    simp only [hc,← hk,not_false_eq_true,not_true,true_and,false_and,or_false]
    exact four _ _ _ _

lemma pattern (r : ℕ) : ∀ x y, state (r + 3) x y = decide (¬ Dm (r + 3) x y) := by
  induction r with
  | zero => exact stage3
  | succ r ih => exact trans (r + 3) ih

/-- On the negative axis, from stage 3 on: the cell `(-j, 0)`, `j ≤ n`, is ON iff `j + n` is
odd. -/
lemma axis (n j : ℕ) (hn : 3 ≤ n) (hj : j ≤ n) :
    state n (-(j : ℤ)) 0 = decide ((j + n) % 2 = 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 3 := ⟨n - 3, by omega⟩
  rw [pattern r]
  apply Bool.decide_congr
  unfold Dm
  push_cast
  omega

lemma a_zero : a 0 = 1 := by decide
lemma a_one : a 1 = 0 := by decide +kernel
lemma a_two : a 2 = 11 := by decide +kernel

lemma a_form (n : ℕ) (hn : 3 ≤ n) :
    a n = ∑ j ∈ Finset.range (n + 1), if (j + n) % 2 = 1 then 10 ^ j else 0 := by
  unfold a
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [axis n j hn (by omega)]
  simp

/-- Advancing a stage shifts all digits left and inserts the parity bit. -/
lemma digit (n : ℕ) (h : 3 ≤ n) : a (n+1) = 10*a n+(n+1)%2 := by
  rw [a_form _ (by omega),a_form n h,Finset.sum_range_succ',Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl λ j _ ↦ ?_
    rw [pow_succ']
    split_ifs <;> simp_all <;> omega
  · simp
    split <;> omega

lemma recurrence (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
  have h := digit (n-1) (by omega)
  have g := digit (n-3) (by omega)
  rw [show n-1+1=n by omega] at h
  rw [show n-3+1=n-2 by omega] at g
  omega

lemma a_values : a 3 = 101 ∧ a 4 = 1010 ∧ a 5 = 10101 := by
  rw [a_form 3 (by decide),a_form 4 (by decide),a_form 5 (by decide)]
  decide

/-- Wu's g.f. with the denominator multiplied out. -/
lemma gf : mk (λ n ↦ (a n : ℤ)) * ((X - 1) * (X + 1) * (10 * X - 1)) =
    (10 * X ^ 5 - 11 * X ^ 4 + X ^ 3 + 10 * X ^ 2 - 10 * X + 1 : PowerSeries ℤ) := by
  ring_nf
  ext (_|_|_|_|_|_|m) <;>
    simp [a_zero,a_one,a_two,a_values,-eq_intCast,← map_ofNat C,coeff_mul_X_pow',coeff_mul_C,coeff_X]
  have h := recurrence (m+6) (by omega)
  simp [Nat.add_assoc] at h ⊢
  omega

end OMA.S_oeis_a284235

open OMA.S_oeis_a284235 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284235.main := ⟨recurrence,gf⟩
