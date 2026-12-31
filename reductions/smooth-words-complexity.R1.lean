import OMAStatements.S_smooth_words_complexity
import Mathlib

-- Reduction smooth-words-complexity.R1 of How many smooth words are there?
-- Credit: @thatoneguy006
-- Cassaigne and Henry, arXiv:2603.10733v7, Example 3.11 and Proposition 3.13.
-- Thanks to @Harry-Jing for the inverse-moment approach in the desk notes.

namespace OMA.R_smooth_words_complexity_R1

open OMA.S_smooth_words_complexity

/-- Store one representative starting in 1 and implicitly its complement. At the root
    the representatives coincide. The next generation uses the two possible inputs to
    the primitive operation. The shift by 4 makes the two child lengths add exactly. -/
def H1 : Prop :=
  let branch := fun v w : List ℕ =>
    w.head? = some 1 ∧ (∀ a ∈ w, a = 1 ∨ a = 2) ∧ lengths w = 1 :: (v ++ [1])
  ∃ u : ℕ → ℕ → List ℕ,
    (u 0 0 = [] ∧ ∀ d j : ℕ, j < 2^d →
      branch (u d j) (u (d+1) j) ∧
      branch ((u d j).map fun a => 3-a) (u (d+1) (2^d+j))) ∧
    (∀ d j : ℕ, j < 2^d →
      (((u (d+1) j).length : ℝ) + 4) + (((u (d+1) (2^d+j)).length : ℝ) + 4) =
        3 * (((u d j).length : ℝ) + 4)) ∧
    ∀ n : ℕ, 1 ≤ n →
      (count n : ℝ) ≤ 5 * (n : ℝ) *
        ∑ d ∈ Finset.range n, ∑ j ∈ Finset.range (2^d),
          if (u d j).length < n then (1 : ℝ) else 0

/-- The open estimate is on a single generation at a time, at the critical exponent.
    Only an average over the generation is required, with no pointwise length bound. -/
def H2 : Prop :=
  let branch := fun v w : List ℕ =>
    w.head? = some 1 ∧ (∀ a ∈ w, a = 1 ∨ a = 2) ∧ lengths w = 1 :: (v ++ [1])
  ∀ u : ℕ → ℕ → List ℕ,
    (u 0 0 = [] ∧ ∀ d j : ℕ, j < 2^d →
      branch (u d j) (u (d+1) j) ∧
      branch ((u d j).map fun a => 3-a) (u (d+1) (2^d+j))) →
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℕ,
      (∑ j ∈ Finset.range (2^d),
        (((u d j).length : ℝ) + 4) ^ (-(Real.log 2 / Real.log (3/2)))) ≤ B

lemma pairMass (s x y z : ℝ) (hs : 0 ≤ s) (critical : (3/2 : ℝ)^s = 2)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (bal : x + y = 3*z) :
    z^(-s) ≤ x^(-s) + y^(-s) := by
  have half : ((3/2 : ℝ)*z)^(-s) = z^(-s)/2 := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3/2) hz.le,
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3/2), critical]
    ring
  have amgm : x*y ≤ (3/2*z)*(3/2*z) := by
    rw [show (3/2 : ℝ)*z = (x+y)/2 by linarith]
    nlinarith [sq_nonneg (x-y)]
  have prod := Real.rpow_le_rpow_of_nonpos (mul_pos hx hy) amgm (neg_nonpos.mpr hs)
  rw [Real.mul_rpow hx.le hy.le,
      Real.mul_rpow (by positivity : 0 ≤ (3/2 : ℝ)*z)
        (by positivity : 0 ≤ (3/2 : ℝ)*z), half] at prod
  have sq : (z^(-s))^2 ≤ (x^(-s) + y^(-s))^2 := by
    nlinarith only [prod, sq_nonneg (x^(-s)-y^(-s))]
  exact le_of_sq_le_sq sq (by positivity)

lemma capSum (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ a + b) :
    min 1 c ≤ min 1 a + min 1 b := by
  rcases le_total 1 a with h | h
  · rw [min_eq_left h]
    exact (min_le_left 1 c).trans (le_add_of_nonneg_right (le_min zero_le_one hb))
  rcases le_total 1 b with h' | h'
  · rw [min_eq_left h']
    exact (min_le_left 1 c).trans (le_add_of_nonneg_left (le_min zero_le_one ha))
  rw [min_eq_right h, min_eq_right h']
  exact (min_le_right 1 c).trans hc

lemma treeSum (V W : ℕ → ℕ → ℝ) (hv : ∀ i j, 0 ≤ V i j)
    (step : ∀ i j, j < 2^i →
      V i j + W i j ≤ V (i+1) j + V (i+1) (2^i+j)) :
    ∀ d : ℕ, (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range (2^i), W i j) ≤
      ∑ j ∈ Finset.range (2^d), V d j := by
  intro d
  induction d with
  | zero =>
    rw [Finset.sum_range_zero]
    exact Finset.sum_nonneg fun j _ => hv 0 j
  | succ d ih =>
    rw [Finset.sum_range_succ]
    apply (add_le_add ih (le_refl _)).trans
    rw [← Finset.sum_add_distrib, pow_succ, Nat.mul_two, Finset.sum_range_add,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj => step d j (Finset.mem_range.mp hj)

theorem main : H1 → H2 → type_of% @OMA.S_smooth_words_complexity.main := by
  intro counting moments
  obtain ⟨u, tree, balance, estimate⟩ := counting
  obtain ⟨B, posB, mass⟩ := moments u tree
  let s := Real.log 2 / Real.log (3/2)
  have logpos : 0 < Real.log (3/2) := Real.log_pos (by norm_num)
  have hs : 0 ≤ s := div_nonneg (Real.log_nonneg (by norm_num)) logpos.le
  have critical : (3/2 : ℝ)^s = 2 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 3/2)]
    dsimp only [s]
    rw [mul_div_cancel₀ _ logpos.ne', Real.exp_log (by norm_num : (0:ℝ) < 2)]
  have exponent : Real.log 3 / Real.log (3/2) = s+1 := by
    have eqn : Real.log 3 = Real.log 2 + Real.log (3/2) := by
      rw [Real.log_div (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
      ring
    rw [eqn, add_div, div_self logpos.ne']
  refine ⟨5 * (15:ℝ)^s * B, by positivity, ?_⟩
  intro n hn
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let L := 15 * (n : ℝ)
  have lpos : 0 < L := by dsimp only [L]; positivity
  let g := fun i j : ℕ => ((u i j).length : ℝ) + 4
  have gp (i j : ℕ) : 0 < g i j := by dsimp only [g]; positivity
  let V := fun i j : ℕ => min 1 (L^s * (g i j)^(-s))
  let W := fun i j : ℕ => if (u i j).length < n then (1:ℝ) else 0
  have nonneg (i j : ℕ) : 0 ≤ L^s * (g i j)^(-s) :=
    mul_nonneg (Real.rpow_nonneg lpos.le _) (Real.rpow_nonneg (gp i j).le _)
  have capped (i j : ℕ) (small : g i j ≤ L) : V i j = 1 := by
    apply min_eq_left
    calc
      (1:ℝ) = (g i j)^s * (g i j)^(-s) := by
        rw [← Real.rpow_add (gp i j), add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (gp i j).le small hs)
        (Real.rpow_nonneg (gp i j).le _)
  -- At a short word both children have full capped mass, enough to count
  -- the parent once. At other words the capped mass cannot decrease in total.
  have step (i j : ℕ) (hj : j < 2^i) :
      V i j + W i j ≤ V (i+1) j + V (i+1) (2^i+j) := by
    have bal : g (i+1) j + g (i+1) (2^i+j) = 3 * g i j := balance i j hj
    by_cases short : (u i j).length < n
    · have size : 3 * g i j ≤ L := by
        have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
        have lt : ((u i j).length : ℝ) < n := by exact_mod_cast short
        dsimp only [L, g]
        linarith
      have left : g (i+1) j ≤ L := by linarith only [bal, size, gp (i+1) (2^i+j)]
      have right : g (i+1) (2^i+j) ≤ L := by linarith only [bal, size, gp (i+1) j]
      rw [capped _ _ left, capped _ _ right, show W i j = 1 by simp [W, short]]
      exact add_le_add (min_le_left _ _) le_rfl
    · rw [show W i j = 0 by simp [W, short], add_zero]
      apply capSum _ _ _ (nonneg _ _) (nonneg _ _)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (pairMass s _ _ _ hs critical (gp _ _) (gp _ _) (gp _ _) bal)
        (Real.rpow_nonneg lpos.le _)
  have total := treeSum V W (fun i j => le_min zero_le_one (nonneg i j)) step n
  have last : (∑ j ∈ Finset.range (2^n), V n j) ≤ L^s * B := by
    calc
      _ ≤ ∑ j ∈ Finset.range (2^n), L^s * (g n j)^(-s) :=
        Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (mass n) (Real.rpow_nonneg lpos.le _)
  calc
    _ ≤ 5 * (n:ℝ) * (∑ d ∈ Finset.range n, ∑ j ∈ Finset.range (2^d), W d j) :=
      estimate n hn
    _ ≤ 5 * (n:ℝ) * (L^s * B) := mul_le_mul_of_nonneg_left (total.trans last) (by positivity)
    _ = _ := by
      dsimp only [L]
      rw [exponent, Real.rpow_add_one nn.ne', Real.mul_rpow (by norm_num : (0:ℝ) ≤ 15) nn.le]
      ring

end OMA.R_smooth_words_complexity_R1
