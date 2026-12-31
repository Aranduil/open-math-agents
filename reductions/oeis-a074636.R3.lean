import OMAStatements.S_oeis_a074636
import Mathlib

/-!
# Squared landing sizes for strict sign changes in A074636

Credit: @mikkolaaks0. Original statement by @Dugongue.
Source: https://oeis.org/A074636.

For two successive nonzero states x,y at time t with |x| ≤ t,
same-sign steps cost at least t units of squared magnitude.
At a strict sign change the cost can instead be charged to y².
Summing gives a lower bound for the squared landing sizes on every
surviving interval. We separate landings from |x| = 1, which have
size t−1, from all other landings. Neither hypothesis bounds the
number of times the orbit can spend far from zero.
-/

namespace OMA.R_oeis_a074636_R3

open OMA.S_oeis_a074636 Finset

/-- An eventual upper bound for the total squared landing size of
sign changes starting at magnitudes at least two. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ N : ℕ, ∀ T : ℕ, N ≤ T →
    (∑ i ∈ range (4*T), if 2 ≤ |b n (T+i)| ∧ b n (T+i) * b n (T+i+1) < 0
      then b n (T+i+1)^2 else 0) ≤ 4 * (T : ℤ)^2

/-- Arbitrarily late intervals [T,5T) free of both unit states. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ N : ℕ, ∃ T : ℕ, N ≤ T ∧
    ∀ i : ℕ, i < 4*T → |b n (T+i)| ≠ 1

lemma next_state (n t : ℕ) (ht : 1 ≤ t) :
    b n (t+1) = b n t - (t : ℤ).fdiv (b n t) := by
  cases t with
  | zero => omega
  | succ t => simp [b]

/-- At time n the orbit still has its initial value. -/
lemma initial (n k : ℕ) (hk : 1 ≤ k) (hle : k ≤ n) : b n k = (n : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [next_state _ _ hk, ih (by omega), Int.fdiv_eq_zero_of_lt (by omega) (by omega),
      sub_zero]

/-- The state at time t≥n belongs to the interval [−t,t]. -/
lemma envelope (n : ℕ) (hn : 1 ≤ n) (t : ℕ) (ht : n ≤ t) :
    -(t : ℤ) ≤ b n t ∧ b n t ≤ t := by
  induction t, ht using Nat.le_induction with
  | base => rw [initial n n hn le_rfl]; omega
  | succ t ht ih =>
    rw [next_state _ _ (by omega)]
    have h := Int.natAbs_fdiv_le_natAbs (t : ℤ) (b n t)
    rcases le_total 0 (b n t) with hp | hm
    · have hq := Int.fdiv_nonneg (show (0 : ℤ) ≤ t by omega) hp
      omega
    · have hq := Int.fdiv_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ t by omega) hm
      omega

/-- The remainder estimate also applies when the divisor is negative. -/
private lemma rounding {t x y : ℤ} (hx : x ≠ 0) (hy : y = x - t.fdiv x) :
    t ≤ x * (x-y) + x - 1 ∨ (x < 0 ∧ t ≤ x * (x-y)) := by
  rw [hy, sub_sub_cancel]
  rcases lt_or_gt_of_ne hx with hn | hp
  · have h := Int.mul_fdiv_self_le (x := -t) (neg_pos.mpr hn)
    rw [Int.neg_fdiv_neg, neg_mul] at h
    exact Or.inr ⟨hn, by omega⟩
  · have h := Int.lt_mul_fdiv_self_add (x := t) hp
    exact Or.inl (by omega)

/-- On either sign branch a nonzero step staying on the branch loses at
least t in squared magnitude. -/
private lemma drop {t x y : ℤ} (ht : 0 < t) (hx : x ≠ 0) (hy : y ≠ 0)
    (bound : x ≤ t) (next : y = x - t.fdiv x) (stay : ¬ x*y < 0) :
    t + y^2 ≤ x^2 := by
  rcases lt_or_gt_of_ne hx with nx | px
  · have ny : y < 0 := by
      by_contra! h
      exact stay (mul_neg_of_neg_of_pos nx (by omega))
    have hu : t ≤ x*(x-y) := by
      rcases rounding hx next with h | h
      · omega
      · exact h.2
    have le : x ≤ y := by
      have h := Int.fdiv_nonpos_of_nonneg_of_nonpos ht.le nx.le
      omega
    linarith only [hu, mul_nonneg_of_nonpos_of_nonpos ny.le (sub_nonpos.mpr le)]
  · have py : 0 < y := by
      by_contra! h
      exact stay (mul_neg_of_pos_of_neg px (by omega))
    have hu : t ≤ x*(x-y)+x-1 := by
      rcases rounding hx next with h | h
      · exact h
      · omega
    have gap : y + 1 ≤ x := by
      by_contra! h
      have hu' := mul_nonpos_of_nonneg_of_nonpos px.le (show x-y ≤ 0 by omega)
      omega
    linarith only [hu, mul_nonneg (show 0 ≤ x-y-1 by omega) (show 0 ≤ y-1 by omega)]

/-- Pointwise energy bound. At a flip, the estimate follows by completing
squares in x+y and x−1. -/
lemma energy {t x y : ℤ} (ht : 0 < t) (hx : x ≠ 0) (hy : y ≠ 0)
    (bound : x ≤ t) (next : y = x - t.fdiv x) :
    2*t + 3*y^2 ≤ 3*x^2 + 5*(if x*y < 0 then y^2 else 0) := by
  split
  · rcases rounding hx next with h | h
    · linarith only [h, sq_nonneg (x+2*y), sq_nonneg (x-2), sq_nonneg y]
    · linarith only [h.2, sq_nonneg (x+y), sq_nonneg y]
  · rename_i h
    linarith only [drop ht hx hy bound next h, ht]

/-- The accumulated lower bound holds for every length L on which
the orbit has survived. It retains both endpoint terms. -/
theorem accumulated (n T : ℕ) (hn : 1 ≤ n) (hT : n ≤ T) (L : ℕ)
    (survives : ∀ i ≤ L, b n (T+i) ≠ 0) :
    2*(T:ℤ)*L + (L:ℤ)*((L:ℤ)-1) + 3*b n (T+L)^2 ≤
      3*b n T^2 + 5*(∑ i ∈ range L, if b n (T+i) * b n (T+i+1) < 0
        then b n (T+i+1)^2 else 0) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have prev := ih (fun i hi => survives i (by omega))
    have endstep := energy (t := (↑(T+L) : ℤ)) (by omega)
      (survives L (by omega)) (survives (L+1) le_rfl)
      (envelope n hn (T+L) (by omega)).2 (next_state n (T+L) (by omega))
    rw [sum_range_succ, Nat.cast_succ, ← Nat.add_assoc T L 1]
    rw [Nat.cast_add, ← Nat.add_assoc T L 1] at endstep
    linarith only [prev, endstep]

/-- Every surviving [T,5T] contributes more than 4T² at strict flips. -/
theorem landing_bound (n T : ℕ) (hn : 1 ≤ n) (hT : n ≤ T) (ht : 5 ≤ T)
    (survives : ∀ i ≤ 4*T, b n (T+i) ≠ 0) :
    4 * (T:ℤ)^2 < ∑ i ∈ range (4*T), if b n (T+i) * b n (T+i+1) < 0
      then b n (T+i+1)^2 else 0 := by
  have acc := accumulated n T hn hT _ survives
  have he := envelope n hn T hT
  have bound : b n T ^ 2 ≤ (T : ℤ)^2 :=
    sq_le_sq' he.1 he.2
  have hm := mul_pos (show (0:ℤ) < T by omega) (show (0:ℤ) < (T:ℤ)-4 by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at acc
  linarith only [acc, bound, hm, sq_nonneg (b n (T+4*T))]

/-- On the outer half of the interval [−t,t] the quotient has
absolute value at most two, also on the negative branch. -/
private lemma slow {t x : ℤ} (ht : 0 < t) (hx : t ≤ 2*|x|) :
    |x| - 2 ≤ |x - t.fdiv x| := by
  rcases le_or_gt 0 x with hp | hn
  · rw [abs_of_nonneg hp] at hx ⊢
    have px : 0 < x := by omega
    have hq : t.fdiv x ≤ 2 := by
      apply (mul_le_mul_iff_right₀ px).mp
      linarith only [Int.mul_fdiv_self_le (x := t) px, hx]
    exact le_trans (by omega : x - 2 ≤ x - t.fdiv x) (le_abs_self _)
  · rw [abs_of_neg hn] at hx ⊢
    have hq : -2 ≤ t.fdiv x := by
      have h := Int.lt_mul_fdiv_self_add (x := -t) (neg_pos.mpr hn)
      rw [Int.neg_fdiv_neg] at h
      by_contra! hbad
      have bad := mul_le_mul_of_nonneg_left
        (show t.fdiv x ≤ -3 by omega) (neg_pos.mpr hn).le
      linarith only [bad, h, hx]
    exact le_trans (by omega : -x - 2 ≤ -(x - t.fdiv x)) (neg_le_abs _)

/-- Every visit to either unit at time t≥10 leaves the next
1+⌊t/5⌋ positions free of units, without assuming either hypothesis. -/
theorem unit_spacing (n t : ℕ) (ht : 10 ≤ t) (unit : |b n t| = 1)
    (i : ℕ) (hi : 5*i ≤ t) : 1 < |b n (t+1+i)| := by
  have lower : (t:ℤ)-1-2*i ≤ |b n (t+1+i)| := by
    induction i with
    | zero =>
      rw [Nat.add_zero, next_state _ _ (by omega), Nat.cast_zero]
      rcases le_or_gt 0 (b n t) with hp | hn
      · rw [abs_of_nonneg hp] at unit
        rw [unit, Int.fdiv_one]
        linarith only [neg_le_abs (1 - (t:ℤ))]
      · rw [abs_of_neg hn] at unit
        have he : b n t = -1 := by omega
        rw [he, Int.fdiv_neg (by decide : (1:ℤ) ≠ 0), if_pos (one_dvd _), Int.fdiv_one]
        linarith only [le_abs_self (-1 - -(t:ℤ))]
    | succ i ih =>
      have prev := ih (by omega)
      rw [← Nat.add_assoc (t+1) i 1, next_state _ _ (by omega)]
      have hs := slow (t := (↑(t+1+i) : ℤ)) (x := b n (t+1+i)) (by omega) (by omega)
      omega
  omega

/-- A shorter, unconditional version of the unit-free windows in H2. -/
theorem short_windows (n N : ℕ) :
    ∃ T : ℕ, N ≤ T ∧ ∀ i : ℕ, 5*i < T → |b n (T+i)| ≠ 1 := by
  by_cases h : ∃ t : ℕ, N+10 ≤ t ∧ |b n t| = 1
  · obtain ⟨t, ht, hu⟩ := h
    exact ⟨t+1, by omega, fun i hi => (unit_spacing n t (by omega) hu i (by omega)).ne'⟩
  · exact ⟨N+10, by omega, fun i _ hu => h ⟨N+10+i, by omega, hu⟩⟩

/-- A non-unit flip lands below half the current time in absolute
value, hence its squared landing size is unaffected by a cap at t²/4. -/
private lemma flip_cap {t x y : ℤ} (ht : 0 < t) (next : y = x - t.fdiv x)
    (h : 2 ≤ |x| ∧ x*y < 0) : x^2 ≤ t ∧ 4*y^2 ≤ (t+1)^2 := by
  obtain ⟨big, flip⟩ := h
  have pair : x^2 ≤ t ∧ -(t+1) ≤ 2*y ∧ 2*y ≤ t+1 := by
    rcases le_or_gt 0 x with hp | hn
    · rw [abs_of_nonneg hp] at big
      have ny : y < 0 := by
        by_contra! h
        exact (not_lt.mpr (mul_nonneg hp h)) flip
      have l : x*(x-y) ≤ t := by
        rw [next, sub_sub_cancel]
        exact Int.mul_fdiv_self_le (by omega)
      have extra := mul_nonneg (show 0 ≤ x-2 by omega) (neg_nonneg.mpr ny.le)
      exact ⟨by linarith only [l, flip], by linarith only [l, extra, sq_nonneg x], by omega⟩
    · rw [abs_of_neg hn] at big
      have py : 0 < y := by
        by_contra! h
        exact (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos hn.le h)) flip
      have l : x*(x-y)+x < t := by
        rw [next, sub_sub_cancel]
        have g := Int.lt_mul_fdiv_self_add (x := -t) (neg_pos.mpr hn)
        rw [Int.neg_fdiv_neg, neg_mul] at g
        omega
      have e := mul_nonneg_of_nonpos_of_nonpos hn.le (show 1-y ≤ 0 by omega)
      have f := mul_nonneg (show 0 ≤ -x-2 by omega) py.le
      have g := mul_nonneg_of_nonpos_of_nonpos hn.le (show x+1 ≤ 0 by omega)
      exact ⟨by linarith only [l, e], by omega, by linarith only [l, f, g]⟩
  exact ⟨pair.1, by linarith only [sq_le_sq' pair.2.1 pair.2.2]⟩

/-- Track the capped quantity min(4x²,t²). It pays the full cost
4y² of a counted flip. Its decrease otherwise is at most 12t:
on the inner half use the rounding inequalities, and on the outer
half use that the quotient has absolute value at most two. -/
lemma capped_step {t x y : ℤ} (ht : 0 < t) (next : y = x - t.fdiv x) :
    4*(if 2 ≤ |x| ∧ x*y < 0 then y^2 else 0) + min (4*x^2) (t^2) ≤
      min (4*y^2) ((t+1)^2) + 12*t := by
  have hx := min_le_left (4*x^2) (t^2)
  have ht' := min_le_right (4*x^2) (t^2)
  split
  · rename_i h
    obtain ⟨small, cap⟩ := flip_cap ht next h
    rw [min_eq_left cap]
    linarith only [hx, small, ht]
  · rw [mul_zero, zero_add, ← sub_le_iff_le_add]
    refine le_min ?_ (by linarith only [ht', ht])
    by_cases large : t ≤ 2*|x|
    · have h := slow ht large
      rw [← next] at h
      have bound := mul_le_mul_of_nonneg_left
        (show t - 2*|y| ≤ 4 by omega) ht.le
      have hsq := sq_nonneg (t - 2*|y|)
      linarith only [ht', bound, hsq, sq_abs y, ht]
    rcases lt_trichotomy 0 x with hp | he | hn
    · have h : x*(x-y) ≤ t := by
        rw [next, sub_sub_cancel]
        exact Int.mul_fdiv_self_le hp
      linarith only [hx, h, sq_nonneg (x-y), ht]
    · subst x
      linarith only [hx, sq_nonneg y, ht]
    · have h : x*(x-y)+x < t := by
        rw [next, sub_sub_cancel]
        have g := Int.lt_mul_fdiv_self_add (x := -t) (neg_pos.mpr hn)
        rw [Int.neg_fdiv_neg, neg_mul] at g
        omega
      rw [abs_of_neg hn] at large
      linarith only [hx, h, sq_nonneg (x-y), large]

/-- Unconditional upper estimate for the sum in H1. On [T,5T)
the final capped quantity is at most 25T². The sum of the 12t
allowances is 144T²−24T. H1 asks to lower the resulting coefficient
169/4 to 4, for sufficiently late windows. -/
theorem landing_upper (n T : ℕ) (ht : 1 ≤ T) :
    4*(∑ i ∈ range (4*T), if 2 ≤ |b n (T+i)| ∧ b n (T+i) * b n (T+i+1) < 0
      then b n (T+i+1)^2 else 0) ≤ 169*(T:ℤ)^2 - 24*T := by
  have acc (L : ℕ) :
      4*(∑ i ∈ range L, if 2 ≤ |b n (T+i)| ∧ b n (T+i) * b n (T+i+1) < 0
        then b n (T+i+1)^2 else 0) + min (4*b n T^2) ((T:ℤ)^2) ≤
      min (4*b n (T+L)^2) (((T:ℤ)+L)^2) + 12*(T:ℤ)*L + 6*(L:ℤ)*((L:ℤ)-1) := by
    induction L with
    | zero => simp
    | succ L ih =>
      have step := capped_step (t := (↑(T+L) : ℤ)) (by omega)
        (next_state n (T+L) (by omega))
      rw [Nat.cast_add] at step
      rw [sum_range_succ, Nat.cast_succ, ← Nat.add_assoc T L 1, ← add_assoc (T:ℤ) (L:ℤ) 1]
      linarith only [ih, step]
  have h := acc (4*T)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  have start : 0 ≤ min (4*b n T^2) ((T:ℤ)^2) :=
    le_min (by positivity) (sq_nonneg _)
  have finish := min_le_right (4*b n (T+4*T)^2) (((T:ℤ)+4*T)^2)
  linarith only [h, start, finish]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074636.main := by
  intro budget gaps n hn
  obtain ⟨N, hN⟩ := budget n hn
  obtain ⟨T, ht, gap⟩ := gaps n hn (N+n+5)
  by_contra! survives
  have many := landing_bound n T hn (by omega) (by omega)
    (fun i _ => survives (T+i) (by omega))
  apply many.not_ge
  refine le_trans (le_of_eq ?_) (hN T (by omega))
  apply sum_congr rfl
  intro i hi
  have noUnit := gap i (mem_range.mp hi)
  have nonzero := survives (T+i) (by omega)
  have big : 2 ≤ |b n (T+i)| := by
    have pos := abs_pos.mpr nonzero
    omega
  simp only [big, true_and]

end OMA.R_oeis_a074636_R3
