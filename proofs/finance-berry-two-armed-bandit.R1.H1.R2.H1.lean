import OMAReductions.R_finance_berry_two_armed_bandit_R1_H1_R2
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- Proof of the end regions. No use of the midpoint step or a challenge placeholder.
-- Source: https://github.com/Magicalliuning/math-research-supplements/tree/d094b9fb3af658af8e8dbae6e0f5c5e8f3473169/increments/berry/mass
-- Posterior and exchange lemmas below retain their original credits.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/finance-berry-two-armed-bandit.R3.lean
-- The finite range and its dependencies are taken from R3 with the namespace changed.
-- Credit: @JasonZhu314
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- Berry, A Bernoulli two-armed bandit (1972), Conjecture B.
-- This proves the unrestricted-mean theorem for N + 1 pulls whenever
-- N ≤ (c+d) - (a+b) + 4, including every horizon through five pulls.
-- H1 and H2 are needed only to go beyond this theorem.
namespace BerryRayRange

open OMA.S_finance_berry_two_armed_bandit

-- The exchange identity, swap and monotonicity lemmas below are from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/finance-berry-two-armed-bandit.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @TommyMaHaoKun
-- SPDX-License-Identifier: Apache-2.0
lemma swap_value (n : ℕ) (a b c d : ℝ) : value n a b c d = value n c d a b := by
  induction n generalizing a b c d with
  | zero => rfl
  | succ n ih =>
    change max (pullFirst n a b c d) (pullSecond n a b c d) =
      max (pullFirst n c d a b) (pullSecond n c d a b)
    unfold pullFirst pullSecond
    rw [max_comm]
    rw [ih a b (c + 1) d, ih a b c (d + 1), ih (a + 1) b c d, ih a (b + 1) c d]

lemma equal_actions (n : ℕ) (c d : ℝ) :
    pullFirst n c d c d = pullSecond n c d c d := by
  unfold pullFirst pullSecond
  rw [swap_value n (c + 1) d c d, swap_value n c (d + 1) c d]

lemma after_first (n : ℕ) (a b c d : ℝ) :
    value (n + 1) a b c d =
      pullSecond n a b c d + max (pullFirst n a b c d - pullSecond n a b c d) 0 := by
  change max (pullFirst n a b c d) (pullSecond n a b c d) = _
  rcases le_total (pullFirst n a b c d) (pullSecond n a b c d) with hl | hr
  · rw [max_eq_right hl, max_eq_right (sub_nonpos.mpr hl), add_zero]
  · rw [max_eq_left hr, max_eq_left (sub_nonneg.mpr hr)]
    ring

lemma after_second (n : ℕ) (a b c d : ℝ) :
    value (n + 1) a b c d =
      pullFirst n a b c d + max (-(pullFirst n a b c d - pullSecond n a b c d)) 0 := by
  change max (pullFirst n a b c d) (pullSecond n a b c d) = _
  rw [neg_sub]
  rcases le_total (pullFirst n a b c d) (pullSecond n a b c d) with hl | hr
  · rw [max_eq_right hl, max_eq_left (sub_nonneg.mpr hl)]
    ring
  · rw [max_eq_left hr, max_eq_right (sub_nonpos.mpr hr), add_zero]

/-- Compare pulling the two arms once in either order before playing optimally. -/
lemma exchange (n : ℕ) (a b c d : ℝ) (hs : 0 < a + b) (ht : 0 < c + d) :
    let g := fun (i j k l : ℝ) => pullFirst n i j k l - pullSecond n i j k l
    pullFirst (n + 1) a b c d - pullSecond (n + 1) a b c d =
      a / (a + b) * max (g (a + 1) b c d) 0 +
      b / (a + b) * max (g a (b + 1) c d) 0 -
      (c / (c + d) * max (-g a b (c + 1) d) 0 +
       d / (c + d) * max (-g a b c (d + 1)) 0) := by
  have equal :
      a / (a + b) * (1 + pullSecond n (a + 1) b c d) +
      b / (a + b) * pullSecond n a (b + 1) c d =
      c / (c + d) * (1 + pullFirst n a b (c + 1) d) +
      d / (c + d) * pullFirst n a b c (d + 1) := by
    unfold pullFirst pullSecond
    field_simp
    ring
  dsimp only
  rw [pullFirst, pullSecond, after_first n (a + 1) b c d, after_first n a (b + 1) c d,
      after_second n a b (c + 1) d, after_second n a b c (d + 1)]
  linear_combination equal

lemma swap_gap (n : ℕ) (a b c d : ℝ) :
    pullFirst n a b c d - pullSecond n a b c d =
      -(pullFirst n c d a b - pullSecond n c d a b) := by
  unfold pullFirst pullSecond
  rw [swap_value n (a + 1) b c d, swap_value n a (b + 1) c d,
    swap_value n a b (c + 1) d, swap_value n a b c (d + 1)]
  ring

lemma avg_le {p q x y u v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hpq : p ≤ q) (hx : x ≤ u) (hy : y ≤ v) (h : v ≤ u) :
    p * x + (1 - p) * y ≤ q * u + (1 - q) * v := by
  nlinarith only [mul_le_mul_of_nonneg_left hx hp,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp'),
    mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr h)]

/-- The first-arm advantage increases when a success parameter increases or
a failure parameter decreases. -/
lemma monotone_gap (n : ℕ) (a b u v c d : ℝ)
    (ha : 0 < a) (hv : 0 < v) (hc : 0 < c) (hd : 0 < d) (hau : a ≤ u) (hvb : v ≤ b) :
    pullFirst n a b c d - pullSecond n a b c d ≤
    pullFirst n u v c d - pullSecond n u v c d := by
  induction n generalizing a b u v c d with
  | zero =>
    have hs : 0 < a + b := by linarith
    have hr : 0 < u + v := by linarith
    have hab : a / (a + b) ≤ u / (u + v) := by
      rw [div_le_div_iff₀ hs hr]
      nlinarith only [mul_le_mul_of_nonneg_left hvb ha.le,
        mul_le_mul_of_nonneg_right hau (hv.le.trans hvb)]
    simpa [pullFirst, pullSecond, value] using (sub_le_sub hab (le_refl (c / (c + d))))
  | succ n ih =>
    have hs : 0 < a + b := by linarith
    have hr : 0 < u + v := by linarith
    have ht : 0 < c + d := by linarith
    have hab : a / (a + b) ≤ u / (u + v) := by
      rw [div_le_div_iff₀ hs hr]
      nlinarith only [mul_le_mul_of_nonneg_left hvb ha.le,
        mul_le_mul_of_nonneg_right hau (hv.le.trans hvb)]
    rw [exchange n _ _ _ _ hs ht, exchange n _ _ _ _ hr ht]
    dsimp only
    apply sub_le_sub
    · have rb : b / (a + b) = 1 - a / (a + b) := by field_simp; ring
      have rv : v / (u + v) = 1 - u / (u + v) := by field_simp; ring
      rw [rb, rv]
      apply avg_le (by positivity) ((div_le_one hs).mpr (by linarith)) hab
      · apply max_le_max_right
        apply ih <;> linarith
      · apply max_le_max_right
        apply ih <;> linarith
      · apply max_le_max_right
        apply ih <;> linarith
    · apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply max_le_max_right
        apply neg_le_neg
        apply ih <;> linarith
      · apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply max_le_max_right
        apply neg_le_neg
        apply ih <;> linarith

/-- With two pulls left, one failure starting from a weakly smaller
mean forces a nonpositive advantage, regardless of concentrations. -/
lemma lost_one (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : a / (a+b) ≤ c / (c+d)) :
    pullFirst 1 a (b+1) c d - pullSecond 1 a (b+1) c d ≤ 0 := by
  have hs : 0 < a + b := add_pos ha hb
  have ht : 0 < c + d := add_pos hc hd
  have hx : 0 < a + (b + 1) := by linarith
  have hu : max ((a + 1) / (a + 1 + (b + 1)) - c / (c + d)) 0 ≤ 1 / (a + b) := by
    refine max_le ?_ (by positivity)
    have h₁ : (a + 1) / (a + 1 + (b + 1)) ≤ (a + 1) / (a + b) :=
      div_le_div_of_nonneg_left (by positivity) hs (by linarith)
    rw [add_div a 1 (a + b)] at h₁
    linarith
  have hl : a / (a + (b + 1 + 1)) - c / (c + d) ≤ 0 := by
    apply sub_nonpos.mpr
    exact le_trans (div_le_div_of_nonneg_left ha.le hs (by linarith)) h
  have hj (z : ℝ) :
      c / (c + d) - z ≤
        c / (c + d) * max (-(z - (c + 1) / (c + 1 + d))) 0 +
        d / (c + d) * max (-(z - c / (c + (d + 1)))) 0 := by
    calc
      _ = c / (c + d) * (-(z - (c + 1) / (c + 1 + d))) +
          d / (c + d) * (-(z - c / (c + (d + 1)))) := by
            have ht' : 0 < c + (d + 1) := by linarith
            rw [show c + 1 + d = c + (d + 1) by ring]
            field_simp
            ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
  rw [show (1 : ℕ) = 0 + 1 from rfl, exchange 0 a (b + 1) c d hx ht]
  simp only [pullFirst, pullSecond, value, mul_zero, add_zero, mul_one,
    max_eq_right hl]
  apply sub_nonpos.mpr
  calc
    _ ≤ a / (a + (b + 1)) * (1 / (a + b)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = a / (a + b) - a / (a + (b + 1)) := by field_simp; ring
    _ ≤ c / (c + d) - a / (a + (b + 1)) := sub_le_sub h (le_refl _)
    _ ≤ _ := hj _

lemma between_means {a b u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (h : u / (u + v) ≤ a / (a + b)) :
    u / (u + v) ≤ (a+u) / (a+u+(b+v)) ∧ (a+u) / (a+u+(b+v)) ≤ a / (a + b) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> linarith

/-- Apply a history comparison at the empty histories. Split the larger
prior into a copy of the smaller and a positive multiple of that copy. -/
lemma from_comparison (n : ℕ)
    (ih : ∀ (a b c d u v : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < u → 0 < v →
    u / (u + v) ≤ a / (a + b) → u / (u + v) ≤ c / (c + d) →
    c+d+n ≤ a+b+(u+v)+4 → a+b+n ≤ c+d+(u+v)+4 →
    (u / (u + v) = a / (a + b) ∨ c+d+n ≤ a+b+(u+v)+3) →
    (u / (u + v) = c / (c + d) ∨ a+b+n ≤ c+d+(u+v)+3) →
    pullFirst n (a+u) (b+v) c d - pullSecond n (a+u) (b+v) c d ≤
      pullFirst n a b (c+u) (d+v) - pullSecond n a b (c+u) (d+v))
    (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a+b ≤ c+d) (hm : c / (c+d) ≤ a / (a+b)) (hr : a+b+n ≤ c+d+4) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  have hs' : 0 < a + b := by positivity
  have ht : 0 < c + d := by positivity
  let x := c / (c+d) * (a+b)
  let y := d / (c+d) * (a+b)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have he : x + y = a + b := by unfold x y; field_simp
  have hxa : x ≤ a := by
    unfold x
    exact (le_div_iff₀ hs').mp hm
  have hmono := monotone_gap n x y a b c d hx hb hc hd hxa (by linarith)
  suffices h : 0 ≤ pullFirst n x y c d - pullSecond n x y c d by linarith
  rcases hs.eq_or_lt with eq | lt
  · have ex : x = c := by unfold x; rw [eq, div_mul_cancel₀ _ ht.ne']
    have ey : y = d := by linarith
    rw [ex, ey, equal_actions, sub_self]
  have hxc : x < c := by
    calc
      _ < c / (c+d) * (c+d) := mul_lt_mul_of_pos_left lt (by positivity)
      _ = c := div_mul_cancel₀ _ ht.ne'
  have hyd : y < d := by
    calc
      _ < d / (c+d) * (c+d) := mul_lt_mul_of_pos_left lt (by positivity)
      _ = d := div_mul_cancel₀ _ ht.ne'
  have hm' : (c-x) / (c-x+(d-y)) = x / (x+y) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    have hxy : c * y = d * x := by unfold x y; ring
    linarith
  have key := ih x y x y (c-x) (d-y) hx hy hx hy (by linarith) (by linarith)
    hm'.le hm'.le (by linarith) (by linarith) (Or.inl hm') (Or.inl hm')
  rw [show x+(c-x) = c by ring, show y+(d-y) = d by ring] at key
  have sw := swap_gap n c d x y
  linarith

lemma symmetric_exchange (n : ℕ) (a b c d : ℝ) (hs : 0 < a + b) (ht : 0 < c + d) :
    let g := fun (i j k l : ℝ) => pullFirst n i j k l - pullSecond n i j k l
    let j := fun x y z w => x / (x+y) * max (g (x+1) y z w) 0 +
      (1 - x / (x+y)) * max (g x (y+1) z w) 0
    pullFirst (n+1) a b c d - pullSecond (n+1) a b c d = j a b c d - j c d a b := by
  rw [exchange n a b c d hs ht]
  dsimp only
  rw [swap_gap n a b (c+1) d, swap_gap n a b c (d+1), neg_neg, neg_neg,
    show b / (a+b) = 1-a/(a+b) by field_simp; ring,
    show d / (c+d) = 1-c/(c+d) by field_simp; ring]

/-- Compare the expected positive parts from one more observation.
A failure crossing the reference mean is the only child outside the cone. -/
lemma compare_gain (n : ℕ)
    (ih : ∀ (a b c d u v : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < u → 0 < v →
    u / (u + v) ≤ a / (a + b) → u / (u + v) ≤ c / (c + d) →
    c+d+n ≤ a+b+(u+v)+4 → a+b+n ≤ c+d+(u+v)+4 →
    (u / (u + v) = a / (a + b) ∨ c+d+n ≤ a+b+(u+v)+3) →
    (u / (u + v) = c / (c + d) ∨ a+b+n ≤ c+d+(u+v)+3) →
    pullFirst n (a+u) (b+v) c d - pullSecond n (a+u) (b+v) c d ≤
      pullFirst n a b (c+u) (d+v) - pullSecond n a b (c+u) (d+v)) :
    ∀ (a b c d u v : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < u → 0 < v →
    u / (u + v) ≤ a / (a + b) → u / (u + v) ≤ c / (c + d) →
    c+d+(↑n+1) ≤ a+b+(u+v)+4 → a+b+(↑n+1) ≤ c+d+(u+v)+4 →
    (u / (u + v) = a / (a + b) ∨ c+d+(↑n+1) ≤ a+b+(u+v)+3) →
    (u / (u + v) = c / (c + d) ∨ a+b+(↑n+1) ≤ c+d+(u+v)+3) →
    let g := fun (i j k l : ℝ) => pullFirst n i j k l - pullSecond n i j k l
    let j := fun x y z w => x / (x+y) * max (g (x+1) y z w) 0 +
      (1 - x / (x+y)) * max (g x (y+1) z w) 0
    j (a+u) (b+v) c d ≤ j a b (c+u) (d+v) := by
  intro a b c d u v ha hb hc hd hu hv hma hmc hca hac sa sc
  dsimp only
  have hm := between_means ha hb hu hv hma
  have hs : u/(u+v) ≤ (a+1)/(a+1+b) := by
    apply hma.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  apply avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) hm.2
  · rw [show a+u+1 = a+1+u by ring]
    exact max_le_max_right _ (ih (a+1) b c d u v (by positivity) hb hc hd hu hv hs hmc
      (by linarith) (by linarith) (Or.inr (by linarith)) (sc.imp_right (by intro; linarith)))
  · rw [show b+v+1 = b+1+v by ring]
    by_cases stay : u/(u+v) ≤ a/(a+(b+1))
    · exact max_le_max_right _ (ih a (b+1) c d u v ha (by positivity) hc hd hu hv stay hmc
        (by linarith) (by linarith) (Or.inr (by linarith)) (sc.imp_right (by intro; linarith)))
    have low : (a+u)/(a+u+(b+1+v)) ≤ c/(c+d) := by
      have hdrop : a/(a+(b+1)) < u/(u+v) := lt_of_not_ge stay
      rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hdrop
      apply le_trans _ hmc
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    refine max_le (le_trans ?_ (le_max_right _ _)) (le_max_right _ _)
    by_cases ord : c+d ≤ a+u+(b+1+v)
    · have hk := from_comparison n ih c d (a+u) (b+1+v) hc hd (by positivity)
        (by positivity) ord low (by linarith)
      rw [swap_gap]
      linarith
    have nlt : (n : ℝ) < 2 := by linarith
    have nn : n < 2 := by exact_mod_cast nlt
    rcases (show n = 0 ∨ n = 1 by omega) with hn | hn
    · subst n
      simpa [pullFirst, pullSecond, value] using low
    · subst n
      norm_num at sa
      have pre : (a+u)/(a+u+(b+v)) ≤ c/(c+d) := by
        apply hm.2.trans
        rcases sa with h | h
        · exact h.symm.le.trans hmc
        · linarith
      rw [show b+1+v = b+v+1 by ring]
      exact lost_one (a+u) (b+v) c d (by positivity) (by positivity) hc hd pre
  · apply max_le_max_right
    apply monotone_gap <;> linarith

/-- The same observed counts on both sides, with an extra prior (u,v)
on opposite arms. The last two premises reserve one unit of slack once
an arm's empirical mean exceeds the reference level. -/
lemma compare_histories (n : ℕ) :
    ∀ (a b c d u v : ℝ), 0 < a → 0 < b → 0 < c → 0 < d → 0 < u → 0 < v →
    u / (u + v) ≤ a / (a + b) → u / (u + v) ≤ c / (c + d) →
    c+d+n ≤ a+b+(u+v)+4 → a+b+n ≤ c+d+(u+v)+4 →
    (u / (u + v) = a / (a + b) ∨ c+d+n ≤ a+b+(u+v)+3) →
    (u / (u + v) = c / (c + d) ∨ a+b+n ≤ c+d+(u+v)+3) →
    pullFirst n (a+u) (b+v) c d - pullSecond n (a+u) (b+v) c d ≤
      pullFirst n a b (c+u) (d+v) - pullSecond n a b (c+u) (d+v) := by
  induction n with
  | zero =>
    intro a b c d u v ha hb hc hd hu hv hma hmc _ _ _ _
    simpa [pullFirst, pullSecond, value] using
      sub_le_sub (between_means ha hb hu hv hma).2 (between_means hc hd hu hv hmc).2
  | succ n ih =>
    intro a b c d u v ha hb hc hd hu hv hma hmc hca hac sa sc
    push_cast at hca hac sa sc
    rw [symmetric_exchange n _ _ _ _ (by positivity) (by positivity),
      symmetric_exchange n a b (c+u) (d+v) (by positivity) (by positivity)]
    exact sub_le_sub (compare_gain n ih a b c d u v ha hb hc hd hu hv hma hmc hca hac sa sc)
      (compare_gain n ih c d a b u v hc hd ha hb hu hv hmc hma hac hca sc sa)

/-- Berry's conjecture up to and including 5 plus the concentration gap. -/
lemma finite_range (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a+b ≤ c+d) (hm : c / (c+d) ≤ a / (a+b)) (hr : a+b+n ≤ c+d+4) :
    pullSecond n a b c d ≤ pullFirst n a b c d :=
  from_comparison n (compare_histories n) a b c d ha hb hc hd hs hm hr

end BerryRayRange

-- We use weak comparison directly from R3, as for the run specification.
-- Source: https://github.com/Magicalliuning/math-research-supplements/blob/d094b9fb3af658af8e8dbae6e0f5c5e8f3473169/increments/berry/order/RunSpec.lean
-- See also the posterior comparison method of @TommyMaHaoKun.
namespace BerryRayArm
open OMA.S_finance_berry_two_armed_bandit
open BerryRayRange (monotone_gap swap_gap symmetric_exchange)
noncomputable section
abbrev Arm := ℝ × ℝ
def valid (A : Arm) : Prop := 0 < A.1 ∧ 0 < A.2
def mass (A : Arm) := A.1+A.2
def mean (A : Arm) : ℝ := A.1/mass A
def win (A : Arm) : Arm := (A.1+1,A.2)
def fail (A : Arm) : Arm := (A.1,A.2+1)
def gap (k : ℕ) (A B : Arm) : ℝ :=
  pullFirst k A.1 A.2 B.1 B.2 - pullSecond k A.1 A.2 B.1 B.2
def mix (x a b : ℝ) := x*a + (1-x)*b
def bonus (k : ℕ) (A B : Arm) :=
  mix (mean A) (max (gap k (win A) B) 0) (max (gap k (fail A) B) 0)
def improves (A B : Arm) : Prop :=
  A.1 ≤ B.1 ∧ B.2 ≤ A.2 ∧ (A.1 < B.1 ∨ B.2 < A.2)

lemma valid.mass_pos {A : Arm} (ha : valid A) : 0 < mass A := add_pos ha.1 ha.2
lemma valid.mean_pos {A : Arm} (ha : valid A) : 0 < mean A := div_pos ha.1 ha.mass_pos
lemma valid.mean_lt {A : Arm} (ha : valid A) : mean A < 1 :=
  (div_lt_one ha.mass_pos).mpr (lt_add_of_pos_right _ ha.2)
lemma valid.win_ok {A : Arm} (ha : valid A) : valid (win A) :=
  ⟨add_pos ha.1 one_pos,ha.2⟩
lemma valid.fail_ok {A : Arm} (ha : valid A) : valid (fail A) :=
  ⟨ha.1,add_pos ha.2 one_pos⟩
lemma improves.up {A C : Arm} (o : improves A C) : improves (win A) (win C) := by
  simpa [improves,win] using o
lemma improves.down {A C : Arm} (o : improves A C) : improves (fail A) (fail C) := by
  simpa [improves,fail] using o
lemma improves.mean_lt {A C : Arm} (o : improves A C) (ha : valid A) (hc : valid C) :
    mean A < mean C := by
  unfold mean
  rw [div_lt_div_iff₀ ha.mass_pos hc.mass_pos]
  unfold mass
  rcases o with ⟨s,t,e|e⟩
  · linarith only [mul_lt_mul_of_pos_right e ha.2,mul_le_mul_of_nonneg_left t ha.1.le]
  linarith only [mul_lt_mul_of_pos_left e ha.1,mul_le_mul_of_nonneg_right s ha.2.le]
lemma won (A : Arm) : improves A (win A) :=
  ⟨le_add_of_nonneg_right zero_le_one,le_rfl,Or.inl (lt_add_of_pos_right _ one_pos)⟩
lemma win_fail (A : Arm) : improves (fail A) (win A) :=
  ⟨le_add_of_nonneg_right zero_le_one,le_add_of_nonneg_right zero_le_one,
    Or.inl (lt_add_of_pos_right _ one_pos)⟩

lemma gap_neg (n : ℕ) (A B : Arm) : gap n B A = -gap n A B :=
  swap_gap n B.1 B.2 A.1 A.2
lemma gap_zero (A B : Arm) : gap 0 A B = mean A - mean B := by
  simp [gap,mean,mass,pullFirst,pullSecond,value]
lemma gap_self (n : ℕ) (A : Arm) : gap n A A = 0 := by linarith [gap_neg n A A]
lemma gap_mono (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (imp : improves A C) : gap n A B ≤ gap n C B :=
  monotone_gap n _ _ _ _ _ _ ha.1 hc.2 hb.1 hb.2 imp.1 imp.2.1
lemma step (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    gap (n+1) A B = bonus n A B - bonus n B A :=
  symmetric_exchange n A.1 A.2 B.1 B.2 ha.mass_pos hb.mass_pos

lemma weak_at_mass (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (same : mass A = mass C) (o : mean A ≤ mean C) : gap n A B ≤ gap n C B := by
  unfold mean at o
  rw [same] at o
  have h := (div_le_div_iff_of_pos_right hc.mass_pos).mp o
  unfold mass at same
  exact monotone_gap n _ _ _ _ _ _ ha.1 hc.2 hb.1 hb.2 h (by linarith only [same,h])

def prior (p s : ℝ) : Arm := (p*s,(1-p)*s)
lemma prior_ok {p s : ℝ} (p0 : 0 < p) (p1 : p < 1) (s0 : 0 < s) : valid (prior p s) :=
  ⟨mul_pos p0 s0,mul_pos (sub_pos.mpr p1) s0⟩
lemma prior_mass (p s : ℝ) : mass (prior p s) = s := by simp only [mass,prior];ring
lemma prior_mean (p : ℝ) {s : ℝ} (hs : 0 < s) : mean (prior p s)=p := by
  rw [mean,prior_mass];exact mul_div_cancel_right₀ _ hs.ne'
lemma prior_self {A : Arm} (ha : valid A) : prior (mean A) (mass A)=A := by
  have h : mean A*mass A=A.1 := div_mul_cancel₀ _ ha.mass_pos.ne'
  refine Prod.ext h ?_
  change (1-mean A)*mass A=A.2
  rw [sub_mul,one_mul,h]
  exact add_sub_cancel_left _ _
lemma mean_complement {A : Arm} (ha : valid A) : mean A=1-A.2/mass A := by
  rw [mean,eq_sub_iff_add_eq,← add_div]
  exact div_self ha.mass_pos.ne'
lemma win_mass (A : Arm) : mass (win A)=mass A+1 := by simp [mass,win];ring
lemma fail_mass (A : Arm) : mass (fail A)=mass A+1 := by simp [mass,fail,add_assoc]

def post (p s : ℝ) (i d : ℕ) : Arm := (p*s+i-d,(1-p)*s+d)
lemma post_ok {p s : ℝ} {i d : ℕ} (p0 : 0 < p) (p1 : p < 1) (s0 : 0 < s)
    (e : d ≤ i) : valid (post p s i d) := by
  have h : (d:ℝ) ≤ i := by exact_mod_cast e
  exact ⟨by change 0 < p*s+i-d; linarith [mul_pos p0 s0],
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr p1) s0) (Nat.cast_nonneg _)⟩
lemma post_mass (p s : ℝ) (i d : ℕ) : mass (post p s i d)=s+i := by
  simp only [mass,post]
  ring
lemma post_win (p s : ℝ) (i d : ℕ) : win (post p s i d)=post p s (i+1) d := by
  simp [win,post]
  ring
lemma streak {p s t : ℝ} (i : ℕ) (hs : 0 < s) (hst : s ≤ t) (hp : p < 1) :
    mean (post p t i 0) ≤ mean (post p s i 0) := by
  have ht := hs.trans_le hst
  rw [mean,mean,post_mass,post_mass,div_le_div_iff₀ (by positivity) (by positivity)]
  simp only [post,Nat.cast_zero,sub_zero]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i)
    (mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hp.le))]

end
end BerryRayArm

-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- Uses the R3 exchange identity (JasonZhu314, after TommyMaHaoKun).
namespace BerryRayBounds

open OMA.S_finance_berry_two_armed_bandit
open BerryRayRange (symmetric_exchange monotone_gap swap_gap)

lemma linear_avg (a b x r : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a / (a+b) * (x - r * (b / (a+1+b))) +
      (1-a/(a+b)) * (x - r * ((b+1) / (a+(b+1)))) =
        x - r * (b / (a+b)) := by
  rw [show a+1+b = a+(b+1) by ring]
  field_simp
  ring

lemma chord_step {a b x r k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k)
    (hr : 0 ≤ r) (h : r * (b+k) ≤ x * (a+b+k)) :
    0 ≤ x - r * (b/(a+b)) := by
  rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < a+b+k by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ a+b by positivity),
    show 0 ≤ r*a*k by positivity]

theorem chord (n : ℕ) (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : r * (b+n) ≤ d/(c+d) * (a+b+n)) :
    pullFirst n a b c d - pullSecond n a b c d ≤ d/(c+d) - r*(b/(a+b)) := by
  induction n generalizing a b with
  | zero =>
    simp only [pullFirst, pullSecond, value, add_zero, mul_one, mul_zero]
    have h₁ : a/(a+b) + b/(a+b) = 1 := by field_simp
    have h₂ : c/(c+d) + d/(c+d) = 1 := by field_simp
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hr1 (show 0 ≤ b/(a+b) by positivity)]
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have hs : r * (b+n) ≤ d/(c+d) * (a+1+b+n) := by
      rw [show a+1+b+(n : ℝ) = a+b+(n+1 : ℝ) by ring]
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hr) h
    have hf : r * (b+1+n) ≤ d/(c+d) * (a+(b+1)+n) := by
      rwa [show b+1+(n : ℝ) = b+(n+1 : ℝ) by ring,
        show a+(b+1)+(n : ℝ) = a+b+(n+1 : ℝ) by ring]
    rw [symmetric_exchange n a b c d (by positivity) (by positivity)]
    dsimp only
    have hv : 0 ≤ 1-c/(c+d) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    have hu : 0 ≤ 1-a/(a+b) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    refine le_trans (sub_le_self _ (by positivity)) ?_
    rw [← linear_avg a b (d/(c+d)) r ha hb]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (max_le (ih _ _ (by positivity) hb hs)
        (chord_step (by positivity) hb (by positivity) hr hs)) (by positivity))
      (mul_le_mul_of_nonneg_left (max_le (ih _ _ ha (by positivity) hf)
        (chord_step ha (by positivity) (by positivity) hr hf)) hu)

lemma compl_prob (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    1-x/(x+y) = y/(x+y) := by field_simp; ring

lemma cap (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    max (pullFirst n a b c d - pullSecond n a b c d) 0 ≤
      d/(c+d) - (d/(c+d))*(b/(a+b)) := by
  have hr : d/(c+d) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h : d/(c+d) * (b+n) ≤ d/(c+d) * (a+b+n) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine max_le (chord n a b c d _ ha hb hc hd (by positivity) hr h) ?_
  rw [← mul_one_sub]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))

lemma lower (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    d/(c+d) - (1 + n*(c/(c+d))) * (b/(a+b)) ≤
      pullFirst n a b c d - pullSecond n a b c d := by
  induction n generalizing a b with
  | zero =>
    simp only [pullFirst, pullSecond, value, Nat.cast_zero, zero_mul, add_zero,
      mul_one, mul_zero, one_mul]
    linarith [compl_prob a b ha hb, compl_prob c d hc hd]
  | succ n ih =>
    rw [symmetric_exchange n a b c d (by positivity) (by positivity)]
    dsimp only
    have hu : 0 ≤ 1-a/(a+b) := by rw [compl_prob _ _ ha hb]; positivity
    have hv : 0 ≤ 1-c/(c+d) := by rw [compl_prob _ _ hc hd]; positivity
    have lhs := add_le_add
      (mul_le_mul_of_nonneg_left
        ((ih (a+1) b (by positivity) hb).trans (le_max_left _ 0))
        (show 0 ≤ a/(a+b) by positivity))
      (mul_le_mul_of_nonneg_left
        ((ih a (b+1) ha (by positivity)).trans (le_max_left _ 0)) hu)
    have rhs := add_le_add
      (mul_le_mul_of_nonneg_left (cap n (c+1) d a b (by positivity) hd ha hb)
        (show 0 ≤ c/(c+d) by positivity))
      (mul_le_mul_of_nonneg_left (cap n c (d+1) a b hc (by positivity) ha hb) hv)
    rw [linear_avg _ _ _ _ ha hb] at lhs
    rw [linear_avg _ _ _ _ hc hd] at rhs
    refine le_trans (le_of_eq ?_) (sub_le_sub lhs rhs)
    rw [Nat.cast_succ, ← compl_prob c d hc hd]
    ring

lemma scaled_failure (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    b/(a+1+b) = b/(a+b) * ((a+b)/(a+b+1)) := by
  rw [show a+1+b = a+b+1 by ring]
  field_simp

theorem margin (k : ℕ) (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : a/(a+b) = c/(c+d))
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : r*(d+k) ≤ b/(a+b)*(c+d+1+k))
    (prev : pullSecond k a b c d ≤ pullFirst k a b c d) :
    c/(c+d) * (d/(c+d)) * (r*((c+d)/(c+d+1)) -
      (1+k*(c/(c+d)))*((a+b)/(a+b+1))) ≤
      pullFirst (k+1) a b c d - pullSecond (k+1) a b c d := by
  have hprev := monotone_gap k c (d+1) c d a b hc hd ha hb le_rfl (by linarith)
  rw [swap_gap k c d a b] at hprev
  have hstop : pullFirst k c (d+1) a b - pullSecond k c (d+1) a b ≤ 0 := by linarith
  have hlo := lower k (a+1) b c d (by positivity) hb hc hd
  have hup := chord k (c+1) d a b r (by positivity) hd ha hb hr hr1
    (by rwa [show c+1+d+(k : ℝ) = c+d+1+k by ring])
  have hue := chord_step (a := c+1) (b := d) (x := b/(a+b)) (k := (k : ℝ))
    (by positivity) hd (by positivity) hr
    (by rwa [show c+1+d+(k : ℝ) = c+d+1+k by ring])
  have eb : b/(a+b) = d/(c+d) := by
    rw [← compl_prob _ _ ha hb, ← compl_prob _ _ hc hd, he]
  rw [symmetric_exchange k a b c d (by positivity) (by positivity)]
  dsimp only
  rw [max_eq_right hstop, mul_zero, add_zero, he]
  have hp : 0 ≤ c/(c+d) := by positivity
  have hf : 0 ≤ 1-c/(c+d) := by rw [compl_prob _ _ hc hd]; positivity
  refine le_trans (le_of_eq ?_) (sub_le_sub
    ((mul_le_mul_of_nonneg_left (hlo.trans (le_max_left _ 0)) hp).trans
      (le_add_of_nonneg_right (by positivity)))
    (mul_le_mul_of_nonneg_left (max_le hup hue) hp))
  rw [scaled_failure _ _ ha hb, scaled_failure _ _ hc hd, eb]
  ring

lemma extend_back {k a b x r : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k)
    (hx : 0 ≤ x) (h : r*(b+(k+1)) ≤ x*(a+b+(k+1))) :
    r*(b+k) ≤ x*(a+b+k) := by
  rcases le_total x r with hxr | hxr
  · linarith
  · exact (mul_le_mul_of_nonneg_right hxr (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hx)

theorem region (k : ℕ) (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : a/(a+b) = c/(c+d))
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : r*(d+k) ≤ b/(a+b)*(c+d+1+k))
    (hs : (1+k*(c/(c+d)))*((a+b)/(a+b+1)) ≤ r*((c+d)/(c+d+1))) :
    pullSecond (k+1) a b c d ≤ pullFirst (k+1) a b c d := by
  induction k with
  | zero =>
    have prev : pullSecond 0 a b c d ≤ pullFirst 0 a b c d := by
      simpa only [pullFirst, pullSecond, value, mul_zero, add_zero, mul_one] using he.ge
    exact sub_nonneg.mp (le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hs))
      (margin 0 a b c d r ha hb hc hd he hr hr1 h prev))
  | succ k ih =>
    have h' := h
    rw [Nat.cast_succ] at h'
    have z := extend_back (a := c+1) (b := d) (k := (k : ℝ)) (x := b/(a+b))
      (by positivity) hd (by positivity) (by positivity)
      (by rwa [show c+1+d = c+d+1 by ring])
    rw [show c+1+d = c+d+1 by ring] at z
    have hprev := ih z (by
      rw [Nat.cast_succ] at hs
      refine le_trans ?_ hs
      exact mul_le_mul_of_nonneg_right (by linarith [show 0 < c/(c+d) by positivity])
        (by positivity))
    exact sub_nonneg.mp (le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hs))
      (margin _ a b c d r ha hb hc hd he hr hr1 h hprev))

end BerryRayBounds

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- Bellman recursion from the OMA statement. The value of a free
-- observation is used in TommyMaHaoKun's posterior-comparison paper.
namespace BerryInformation
open BerryRayArm
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

abbrev V (n : ℕ) (A B : Arm) := value n A.1 A.2 B.1 B.2
abbrev E (A : Arm) (f : Arm → ℝ) := mean A*f (win A)+(1-mean A)*f (fail A)
abbrev first (n : ℕ) (A B : Arm) := mean A + E A (fun X => V n X B)
abbrev second (n : ℕ) (A B : Arm) := mean B + E B (fun Y => V n A Y)

lemma left_eq (n : ℕ) {A : Arm} (ha : valid A) (B : Arm) :
    pullFirst n A.1 A.2 B.1 B.2 = first n A B := by
  have q : A.2/(A.1+A.2) = 1-mean A := by
    unfold mean mass
    have := add_pos ha.1 ha.2
    field_simp
    ring
  unfold pullFirst first E V
  rw [q]
  unfold mean mass win fail
  dsimp
  ring

lemma right_eq (n : ℕ) (A : Arm) {B : Arm} (hb : valid B) :
    pullSecond n A.1 A.2 B.1 B.2 = second n A B := by
  have q : B.2/(B.1+B.2) = 1-mean B := by
    unfold mean mass
    have := add_pos hb.1 hb.2
    field_simp
    ring
  unfold pullSecond second E V
  rw [q]
  unfold mean mass win fail
  dsimp
  ring

lemma bellman (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    V (n+1) A B = max (first n A B) (second n A B) := by
  rw [← left_eq n ha B,← right_eq n A hb]
  rfl

lemma average (A : Arm) (ha : valid A) : E A mean = mean A := by
  unfold E mean mass
  simp only [win,fail]
  have := add_pos ha.1 ha.2
  rw [show A.1+1+A.2=A.1+A.2+1 by ring,show A.1+(A.2+1)=A.1+A.2+1 by ring]
  field_simp
  ring

lemma expect_le {A : Arm} (ha : valid A) {f g : Arm → ℝ}
    (h : ∀ X, valid X → f X ≤ g X) : E A f ≤ E A g :=
  add_le_add (mul_le_mul_of_nonneg_left (h _ ha.win_ok) ha.mean_pos.le)
    (mul_le_mul_of_nonneg_left (h _ ha.fail_ok) (sub_nonneg.mpr ha.mean_lt.le))

theorem ordered (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (imp : improves A C) : V n A B ≤ V n C B := by
  induction n generalizing A B C with
  | zero => exact le_rfl
  | succ n ih =>
    have hu := (imp.mean_lt ha hc).le
    rw [bellman n ha hb,bellman n hc hb]
    apply max_le_max
    · apply add_le_add hu
      exact BerryRayRange.avg_le ha.mean_pos.le ha.mean_lt.le hu
        (ih ha.win_ok hb hc.win_ok imp.up) (ih ha.fail_ok hb hc.fail_ok imp.down)
        (ih hc.fail_ok hb hc.win_ok (win_fail C))
    exact add_le_add le_rfl (expect_le hb (fun _ hY => ih ha hY hc imp))

end
end BerryInformation

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- The weak exchange comparison used here is from R3.
-- Motivated by first-failure decompositions in that work and LTS note 3251680.
namespace BerryRuns
open BerryRayArm
noncomputable section

/-- Total clipped advantage against successive successes of the opponent.
The horizon N counts all pulls, including the initial decision. -/
def reserve : ℕ → Arm → Arm → ℝ
  | 0, _, _ => 0
  | n+1, A, B => max (gap n A B) 0 + mean B * reserve n A (win B)

/-- Comparison by playing through a run of successes. -/
def score : ℕ → Arm → Arm → ℝ
  | 0, _, _ => 1
  | n+1, A, B => mean A * score n (win A) B + (1-mean A) * reserve n (fail A) B

/-- The part of the score that is common to both assignments. -/
def core (n : ℕ) (A B : Arm) : ℝ := score n A B - reserve n A B

lemma stay (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    (h : 0 < gap n A (win B)) : 0 < gap (n+1) A B := by
  have h' : 0 < gap n A B := by
    have e := gap_mono n hb ha hb.win_ok (won B)
    rw [gap_neg n A B,gap_neg n A (win B)] at e
    linarith
  have hw := h'.trans_le (gap_mono n ha hb ha.win_ok (won A))
  have hf := gap_mono n hb.fail_ok ha hb.win_ok (win_fail B)
  have hn : gap n (win B) A < 0 := by rw [gap_neg]; exact neg_neg_of_pos h
  rw [step n ha hb]
  unfold bonus mix
  rw [max_eq_right hn.le,max_eq_right (hf.trans_lt hn).le,mul_zero,mul_zero,add_zero,
    sub_zero,max_eq_left hw.le]
  exact add_pos_of_pos_of_nonneg (mul_pos ha.mean_pos hw)
    (mul_nonneg (sub_nonneg.mpr ha.mean_lt.le) (le_max_right _ _))

lemma reserve_nn (n : ℕ) (A : Arm) {B : Arm} (hb : valid B) : 0 ≤ reserve n A B := by
  induction n generalizing B with
  | zero => simp [reserve]
  | succ n ih =>
    rw [reserve]
    exact add_nonneg (le_max_right _ _) (mul_nonneg hb.mean_pos.le (ih hb.win_ok))

lemma score_nn (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) : 0 ≤ score n A B := by
  induction n generalizing A with
  | zero => simp [score]
  | succ n ih =>
    rw [score]
    exact add_nonneg (mul_nonneg ha.mean_pos.le (ih ha.win_ok))
      (mul_nonneg (sub_nonneg.mpr ha.mean_lt.le) (reserve_nn _ _ hb))

theorem reserve_pos (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    0 < reserve (n+1) A B ↔ 0 < gap n A B := by
  induction n generalizing B with
  | zero => simp [reserve]
  | succ n ih =>
    rw [reserve]
    constructor
    · intro hg
      by_contra! hle
      have hw : reserve (n+1) A (win B) ≤ 0 :=
        le_of_not_gt (fun h => hle.not_gt (stay n ha hb ((ih hb.win_ok).mp h)))
      rw [max_eq_right hle,zero_add] at hg
      exact hg.not_ge (mul_nonpos_of_nonneg_of_nonpos hb.mean_pos.le hw)
    intro h
    exact add_pos_of_pos_of_nonneg (h.trans_le (le_max_left _ _))
      (mul_nonneg hb.mean_pos.le (reserve_nn _ _ hb.win_ok))

lemma core_rec (n : ℕ) (A B : Arm) :
    core (n+2) A B = bonus n A B - max (gap (n+1) A B) 0 +
      mean B * core (n+1) A (win B) + mean A * core (n+1) (win A) B -
      mean A * mean B * core n (win A) (win B) := by
  unfold core bonus mix
  simp only [score,reserve]
  ring

lemma core_swap (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    core n A B = core n B A := by
  induction n using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    match n with
    | 0 => simp [core,score,reserve]
    | 1 =>
      simp only [core,score,reserve,gap_zero,mul_one,mul_zero,add_zero]
      rcases le_total (mean A) (mean B) with e|e
      · rw [max_eq_right (sub_nonpos.mpr e),max_eq_left (sub_nonneg.mpr e)]; ring
      rw [max_eq_left (sub_nonneg.mpr e),max_eq_right (sub_nonpos.mpr e)]; ring
    | n+2 =>
      rw [core_rec n A B,core_rec n B A,
        ih (n+1) (by omega) ha hb.win_ok,ih (n+1) (by omega) ha.win_ok hb,
        ih n (by omega) ha.win_ok hb.win_ok, gap_neg (n+1) A B]
      have ex := step n ha hb
      rcases le_total 0 (gap (n+1) A B) with e|e
      · rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e)]
        linarith only [ex]
      rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e)]
      linarith only [ex]

lemma score_diff (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score n A B - score n B A = reserve n A B - reserve n B A := by
  have h := core_swap n ha hb
  unfold core at h
  linarith

lemma reserve_zero (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    (h : gap n A B ≤ 0) : reserve (n+1) A B = 0 :=
  le_antisymm (le_of_not_gt (fun e => h.not_gt ((reserve_pos n ha hb).mp e))) (reserve_nn _ _ hb)

theorem score_order (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score (n+1) B A ≤ score (n+1) A B ↔ 0 ≤ gap n A B := by
  rw [← sub_nonneg, score_diff _ ha hb]
  constructor
  · intro h
    by_contra! neg
    have hrev := (reserve_pos n hb ha).mpr (by rw [gap_neg]; exact neg_pos.mpr neg)
    rw [reserve_zero n ha hb neg.le] at h
    linarith
  intro h
  rw [reserve_zero n hb ha (by rw [gap_neg]; exact neg_nonpos.mpr h), sub_zero]
  exact reserve_nn _ _ hb

theorem clipped (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n A B = max (score n A B - score n B A) 0 := by
  rw [score_diff n ha hb]
  cases n with
  | zero => simp [reserve]
  | succ n =>
    rcases le_total (gap n A B) 0 with h | h
    · rw [reserve_zero n ha hb h,max_eq_right (by linarith [reserve_nn (n+1) B ha])]
    rw [reserve_zero n hb ha (by rw [gap_neg]; exact neg_nonpos.mpr h),sub_zero,
      max_eq_left (reserve_nn _ _ hb)]

lemma score_ge (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n A B ≤ score n A B := by
  rw [clipped n ha hb]
  exact max_le (sub_le_self _ (score_nn n hb ha)) (score_nn n ha hb)

lemma reserve_mono (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (imp : improves A C) : reserve n A B ≤ reserve n C B := by
  induction n generalizing B with
  | zero => simp [reserve]
  | succ n ih =>
    rw [reserve,reserve]
    exact add_le_add (max_le_max_right _ (gap_mono n ha hb hc imp))
      (mul_le_mul_of_nonneg_left (ih hb.win_ok) hb.mean_pos.le)

lemma score_win (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n (fail A) B ≤ score n (win A) B :=
  (reserve_mono n ha.fail_ok hb ha.win_ok (win_fail A)).trans (score_ge n ha.win_ok hb)

theorem score_update (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score (n+1) A B = mean A * score n (win A) B +
      (1-mean A) * max (score n (fail A) B - score n B (fail A)) 0 := by
  rw [score,clipped n ha.fail_ok hb]

end
end BerryRuns

namespace BerryAllowance
open BerryRayArm
noncomputable abbrev run (p s : ℝ) (i : ℕ) := post p s i 0
end BerryAllowance
namespace BerryRuns
open BerryRayArm
open BerryAllowance (run)
lemma run_nil (p s : ℝ) : run p s 0 = prior p s := by simp [run,prior,post]

lemma run_step (p s : ℝ) (i : ℕ) : win (run p s i) = run p s (i+1) :=
  post_win p s i 0

lemma step_loss {h : ℕ} {A B C D : Arm}
    (ha : valid A) (hb : valid B) (hc : valid C) (hd : valid D)
    (ho : mean A ≤ mean C)
    (step : score h (win A) B ≤ score h (win C) D)
    (bad : score (h+1) C D < score (h+1) A B) :
    0 < reserve h (fail A) B ∧ reserve h (fail C) D < reserve h (fail A) B ∧
    (mean C-mean A)*(score h (win A) B-reserve h (fail A) B) <
      (1-mean C)*(reserve h (fail A) B-reserve h (fail C) D) := by
  rw [score,score] at bad
  have e : (mean C-mean A)*(score h (win A) B-reserve h (fail A) B) <
      (1-mean C)*(reserve h (fail A) B-reserve h (fail C) D) := by
    linarith only [bad,mul_le_mul_of_nonneg_left step hc.mean_pos.le]
  have u := mul_nonneg (sub_nonneg.mpr ho) (sub_nonneg.mpr (score_win h ha hb))
  have cmp := sub_pos.mp (pos_of_mul_pos_right (u.trans_lt e) (sub_nonneg.mpr hc.mean_lt.le))
  have hz : 0 ≤ reserve h (fail C) D := by
    -- The sign follows from positivity of the second assignment.
    exact reserve_nn _ _ hd
  exact ⟨hz.trans_lt cmp,cmp,e⟩

end BerryRuns

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- The value Lipschitz estimate is also in the posterior-comparisons paper
-- of TommyMaHaoKun. Here the two recursions are compared in centered units.
namespace BerryRuns
open BerryRayArm
open BerryInformation
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

lemma V_swap (n : ℕ) (A B : Arm) : V n A B = V n B A :=
  BerryRayRange.swap_value n A.1 A.2 B.1 B.2

lemma score_le_one (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score n A B ≤ 1 := by
  induction n generalizing A with
  | zero => simp [score]
  | succ n ih =>
    rw [score]
    have h := ih ha.win_ok
    have g := (score_ge n ha.fail_ok hb).trans (ih ha.fail_ok)
    linarith only [mul_le_mul_of_nonneg_left h ha.mean_pos.le,
      mul_le_mul_of_nonneg_left g (sub_nonneg.mpr ha.mean_lt.le)]

/-- Value if arm A is required until its first failure (or exhaustion).
The remaining horizon is then played optimally. -/
def commit : ℕ → Arm → Arm → ℝ
  | 0, _, _ => 0
  | n+1, A, B => mean A*(1+commit n (win A) B) +
      (1-mean A)*V n (fail A) B

theorem regret (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n B A = V n A B - commit n A B := by
  induction n generalizing A with
  | zero => simp [reserve,V,value,commit]
  | succ n ih =>
    rw [reserve,commit,bellman n ha hb, gap_neg n A B,ih ha.win_ok]
    have e : gap n A B = first n A B-second n A B := by
      unfold gap
      rw [left_eq n ha B,right_eq n A hb]
    rw [e]
    have rem : max (first n A B) (second n A B) =
        first n A B + max (-(first n A B-second n A B)) 0 := by
      rcases le_total (first n A B) (second n A B) with h|h
      · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr h))];ring
      rw [max_eq_left h,max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr h)),add_zero]
    rw [rem]
    unfold first E
    ring

lemma commit_bounds (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    commit n A B ≤ V n A B ∧ V n A B ≤ 1+commit n A B := by
  have low := reserve_nn n B ha
  have high := (score_ge n hb ha).trans (score_le_one n hb ha)
  rw [regret n ha hb] at low high
  exact ⟨by linarith,by linarith⟩

lemma passive_order (n : ℕ) {A B D : Arm} (ha : valid A) (hb : valid B) (hd : valid D)
    (h : improves B D) : commit n A B ≤ commit n A D := by
  induction n generalizing A with
  | zero => exact le_rfl
  | succ n ih =>
    rw [commit,commit,V_swap n (fail A) B,V_swap n (fail A) D]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl (ih ha.win_ok)) ha.mean_pos.le)
      (mul_le_mul_of_nonneg_left (ordered n hb ha.fail_ok hd h) (sub_nonneg.mpr ha.mean_lt.le))

lemma active_order (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : commit n A B ≤ commit n C B := by
  induction n generalizing A C with
  | zero => exact le_rfl
  | succ n ih =>
    rw [commit,commit]
    have pair := ordered n hc.fail_ok hb hc.win_ok (win_fail C)
    exact BerryRayRange.avg_le ha.mean_pos.le ha.mean_lt.le
      (h.mean_lt ha hc).le (add_le_add le_rfl (ih ha.win_ok hc.win_ok h.up))
      (ordered n ha.fail_ok hb hc.fail_ok h.down)
      (pair.trans (commit_bounds n hc.win_ok hb).2)

def slack (n : ℕ) (A B : Arm) : ℝ := V n A B - n*mean A
def kept (n : ℕ) (A B : Arm) : ℝ := commit n A B - n*mean A

lemma slack_step (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    slack (n+1) A B = max (E A (fun X => slack n X B))
      (mean B-mean A + E B (fun Y => slack n A Y)) := by
  unfold slack
  rw [bellman n ha hb,← max_sub_sub_right,Nat.cast_succ]
  have e := average A ha
  unfold first second E at *
  congr 1
  · linear_combination (n:ℝ)*e
  ring

lemma kept_step (n : ℕ) {A : Arm} (ha : valid A) (B : Arm) :
    kept (n+1) A B = mean A * kept n (win A) B + (1-mean A)*slack n (fail A) B := by
  unfold kept slack
  rw [commit,Nat.cast_succ]
  have e := average A ha
  unfold E at e
  linear_combination (n:ℝ)*e

lemma decreasing_mix {p q u v w z : ℝ}
    (hp : 0 ≤ p) (hu : p ≤ 1) (hpq : p ≤ q)
    (h₁ : w ≤ u) (h₂ : z ≤ v) (h₃ : w ≤ z) :
    q*w+(1-q)*z ≤ p*u+(1-p)*v := by
  linarith only [mul_le_mul_of_nonneg_left h₁ hp,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu),
    mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr h₃)]

lemma slack_order (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : slack n C B ≤ slack n A B := by
  induction n generalizing A B C with
  | zero => simp [slack,V,value]
  | succ n ih =>
    rw [slack_step n ha hb,slack_step n hc hb]
    have hm := (h.mean_lt ha hc).le
    exact max_le_max
      (decreasing_mix ha.mean_pos.le ha.mean_lt.le hm
        (ih ha.win_ok hb hc.win_ok h.up) (ih ha.fail_ok hb hc.fail_ok h.down)
        (ih hc.fail_ok hb hc.win_ok (win_fail C)))
      (add_le_add (sub_le_sub le_rfl hm) (expect_le hb (fun _ hy => ih ha hy hc h)))

lemma kept_order (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : kept n C B ≤ kept n A B := by
  induction n generalizing A C with
  | zero => simp [kept,commit]
  | succ n ih =>
    rw [kept_step n ha,kept_step n hc]
    refine decreasing_mix ha.mean_pos.le ha.mean_lt.le (h.mean_lt ha hc).le
      (ih ha.win_ok hc.win_ok h.up) (slack_order n ha.fail_ok hb hc.fail_ok h.down) ?_
    apply le_trans _ (slack_order n hc.fail_ok hb hc.win_ok (win_fail C))
    exact sub_le_sub (commit_bounds n hc.win_ok hb).1 le_rfl

lemma V_lip (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : V n C B - V n A B ≤ n*(mean C-mean A) := by
  have e := slack_order n ha hb hc h
  unfold slack at e
  linarith only [e]

lemma commit_lip (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : commit n C B - commit n A B ≤ n*(mean C-mean A) := by
  have e := kept_order n ha hb hc h
  unfold kept at e
  linarith only [e]

end
end BerryRuns

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryRayArm
open BerryInformation
noncomputable section

lemma avg_prior (p r : ℝ) (hp : 0 < p) (hp1 : p < 1) (hr : 0 < r) :
    p*mean (win (prior p r))+(1-p)*mean (fail (prior p r)) = p := by
  have e := average _ (prior_ok hp hp1 hr)
  unfold E at e
  rwa [prior_mean p hr] at e

/-- An upper arm with the larger success parameter and the smaller failure
parameter bounds the effect of either change after a common first draw. -/
lemma fresh_bound (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) :
    let U := (p*t,(1-p)*s)
    valid U ∧ improves (prior p s) U ∧ improves (prior p t) U ∧
    p*mean (win U)+(1-p)*mean (fail U) - p ≤ p*(t-s) := by
  have ht := hs.trans hst
  have hu := sub_pos.mpr hp1
  have e := mul_lt_mul_of_pos_left hst hp
  have f := mul_lt_mul_of_pos_left hst hu
  refine ⟨⟨mul_pos hp ht,mul_pos hu hs⟩,⟨e.le,le_rfl,Or.inl e⟩,
    ⟨le_rfl,f.le,Or.inr f⟩,?_⟩
  have h0 : 0 < p*t+(1-p)*s+1 := by positivity
  rw [mean,mean,win_mass,fail_mass]
  simp only [mass,win,fail]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,sub_le_iff_le_add,div_le_iff₀ h0]
  have w := mul_nonneg (show 0 ≤ p*(t-s) by exact mul_nonneg hp.le (sub_nonneg.mpr hst.le))
    (show 0 ≤ p*t+(1-p)*s by positivity)
  linarith only [w,mul_nonneg hp.le (show 0 ≤ p*(t-s) from
    mul_nonneg hp.le (sub_nonneg.mpr hst.le))]

lemma fresh_V (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) {B : Arm} (hb : valid B) :
    V n (prior p s) B - V n (prior p t) B ≤ (n:ℝ)*(p*(t-s)) := by
  have ht := hs.trans hst
  have hn := sub_pos.mpr hp1
  have hu : 0 ≤ p*(t-s) := mul_nonneg hp.le (sub_nonneg.mpr hst.le)
  obtain ⟨hv,x,y,h⟩ := fresh_bound p s t hp hp1 hs hst
  have a := prior_ok hp hp1 hs
  have b := prior_ok hp hp1 ht
  induction n generalizing B with
  | zero => simp [V,OMA.S_finance_berry_two_armed_bandit.value]
  | succ n ih =>
    have dif : first n (prior p s) B - first n (prior p t) B ≤ n*(p*(t-s)) := by
      have f := ordered n a.win_ok hb hv.win_ok x.up
      have g := ordered n a.fail_ok hb hv.fail_ok x.down
      have u := V_lip n b.win_ok hb hv.win_ok y.up
      have v := V_lip n b.fail_ok hb hv.fail_ok y.down
      unfold first E
      rw [prior_mean p hs,prior_mean p ht]
      linarith only [mul_le_mul_of_nonneg_left u hp.le,mul_le_mul_of_nonneg_left v hn.le,
        mul_le_mul_of_nonneg_left f hp.le,mul_le_mul_of_nonneg_left g hn.le,
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) n),
        congrArg (fun z => (n:ℝ)*z) (avg_prior p t hp hp1 ht)]
    have other : second n (prior p s) B - second n (prior p t) B ≤ n*(p*(t-s)) := by
      unfold second E
      linarith only [mul_le_mul_of_nonneg_left (ih hb.win_ok) hb.mean_pos.le,
        mul_le_mul_of_nonneg_left (ih hb.fail_ok) (sub_nonneg.mpr hb.mean_lt.le)]
    rw [bellman n a hb,bellman n b hb,sub_le_iff_le_add,Nat.cast_succ]
    exact max_le (by linarith only [dif,hu,le_max_left (first n (prior p t) B) (second n (prior p t) B)])
      (by linarith only [other,hu,le_max_right (first n (prior p t) B) (second n (prior p t) B)])

end
end BerryRuns

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryRayArm
open BerryInformation
open BerryAllowance (run)
noncomputable section

lemma lower_wins (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    1-(n:ℝ)*(1-mean A) ≤ score n A B := by
  induction n generalizing A with
  | zero => simp [score]
  | succ n ih =>
    rw [score,Nat.cast_succ]
    have up := (won A).mean_lt ha ha.win_ok
    have d : mean A*(1-mean (win A)) ≤ 1-mean A :=
      (mul_le_mul_of_nonneg_right ha.mean_lt.le (sub_nonneg.mpr ha.win_ok.mean_lt.le)).trans
        (by rw [one_mul];linarith)
    linarith only [mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) n),
      mul_le_mul_of_nonneg_left (ih ha.win_ok) ha.mean_pos.le,
      mul_nonneg (sub_nonneg.mpr ha.mean_lt.le) (reserve_nn n (fail A) hb)]

lemma score_mono (n : ℕ) {A B C : Arm} (ha : valid A) (hb : valid B) (hc : valid C)
    (h : improves A C) : score n A B ≤ score n C B := by
  induction n generalizing A C with
  | zero => exact le_rfl
  | succ n ih =>
    rw [score,score]
    exact BerryRayRange.avg_le ha.mean_pos.le ha.mean_lt.le
      (h.mean_lt ha hc).le (ih ha.win_ok hc.win_ok h.up)
      (reserve_mono n ha.fail_ok hb hc.fail_ok h.down) (score_win n hc hb)

theorem retained (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B)
    (h : 0 < reserve n (fail A) B) :
    score n B (fail A) ≤ score n (win A) B - reserve n (fail A) B := by
  have hc := clipped n ha.fail_ok hb
  have ord : score n (fail A) B ≤ score n (win A) B := by
    exact score_mono n ha.fail_ok hb ha.win_ok (win_fail A)
  have pos : 0 ≤ score n (fail A) B-score n B (fail A) := by
    by_contra! neg
    rw [max_eq_right neg.le] at hc
    exact h.ne' hc
  rw [max_eq_left pos] at hc
  linarith only [hc,ord]

end
end BerryRuns

namespace BerryRuns
open BerryRayArm
open BerryAllowance (run)
lemma probability_shift (p s t : ℝ) (i : ℕ) (hs : 0 < s) (ht : 0 < t) :
    (mean (run p s i)-mean (run p t i)) * (s*(t+i)) =
      (1-mean (run p s i)) * (i*(t-s)) := by
  unfold run mean
  rw [post_mass,post_mass]
  simp only [post,Nat.cast_zero,sub_zero]
  field_simp
  ring

end BerryRuns

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
-- A secant proof for the Bernoulli interpolation in Yaming Yu,
-- Bernoulli 23(4B) (2017), 3685-3710, equation (41).
namespace BerryKernel
noncomputable section

def blend (a x y : ℝ) := a*x+(1-a)*y
def unit (x : ℝ) : Prop := 0 < x ∧ x < 1
def Jensen (f : ℝ → ℝ) : Prop :=
  ∀ x y a : ℝ, unit x → unit y → 0 ≤ a → a ≤ 1 →
    f (blend a x y) ≤ blend a (f x) (f y)
abbrev rise (p s : ℝ) := (p*s+1)/(s+1)
abbrev fall (p s : ℝ) := p*s/(s+1)
def update (s : ℝ) (f : ℝ → ℝ) (p : ℝ) :=
  blend p (f (rise p s)) (f (fall p s))

lemma between {x y a : ℝ} (hx : unit x) (hy : unit y) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    unit (blend a x y) := by
  unfold blend
  rcases le_total x y with e|e
  · have r := mul_nonneg ha (sub_nonneg.mpr e)
    have l := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr e)
    exact ⟨by linarith [hx.1],by linarith [hy.2]⟩
  have r := mul_nonneg ha (sub_nonneg.mpr e)
  have l := mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr e)
  exact ⟨by linarith [hy.1],by linarith [hx.2]⟩

lemma blend_order {x y a u v : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx : x ≤ u) (hy : y ≤ v) :
    blend a x y ≤ blend a u v :=
  add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr ha1))

lemma up {p s : ℝ} (hp : unit p) (hs : 0 < s) : unit (rise p s) := by
  obtain ⟨u,v⟩ := hp
  unfold rise
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by nlinarith)⟩
lemma down {p s : ℝ} (hp : unit p) (hs : 0 < s) : unit (fall p s) := by
  obtain ⟨u,v⟩ := hp
  unfold fall
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by nlinarith)⟩

lemma posterior_mean {p s : ℝ} (hs : 0 < s) : blend p (rise p s) (fall p s) = p := by
  unfold blend rise fall
  field_simp
  ring

lemma secant {f : ℝ → ℝ} (hf : Jensen f) {x y s : ℝ} (hx : unit x) (hy : unit y)
    (hs : 0 < s) (le : x ≤ y) :
    f (rise x s)-f (fall x s) ≤ f (rise y s)-f (fall y s) := by
  let u := fall x s
  let v := rise y s
  have e : u < v := (div_lt_div_iff_of_pos_right (by positivity : 0 < s+1)).mpr (by nlinarith)
  have ht : u ≤ fall y s := (div_le_div_iff_of_pos_right (by positivity : 0 < s+1)).mpr
    (mul_le_mul_of_nonneg_right le hs.le)
  have hu : fall y s ≤ v := (div_le_div_iff_of_pos_right (by positivity : 0 < s+1)).mpr
    (le_add_of_nonneg_right zero_le_one)
  let a := (fall y s-u)/(v-u)
  have d := sub_pos.mpr e
  have h0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht) d.le
  have h1 : a ≤ 1 := (div_le_one d).mpr (by linarith)
  have heq : a*(v-u) = fall y s-u := div_mul_cancel₀ _ d.ne'
  have tot : rise x s + fall y s = v+u := by
    unfold u v rise fall
    ring
  have b1 : blend a v u = fall y s := by unfold blend; linarith only [heq]
  have b2 : blend a u v = rise x s := by unfold blend; linarith only [tot,heq]
  have inU := down hx hs
  have inV := up hy hs
  have i1 := hf v u a inV inU h0 h1
  have i2 := hf u v a inU inV h0 h1
  rw [b1] at i1
  rw [b2] at i2
  unfold blend at i1 i2
  change f (rise x s)-f u ≤ f v-f (fall y s)
  linarith only [i1,i2]

def steeper (f g : ℝ → ℝ) : Prop :=
  ∀ x y, unit x → unit y → x ≤ y → g y - g x ≤ f y - f x

def fork (s : ℝ) (f g : ℝ → ℝ) (p : ℝ) :=
  blend p (f (rise p s)) (g (fall p s))

lemma fork_secant {f g : ℝ → ℝ} (hg : Jensen g) (inc : steeper f g)
    {x y s : ℝ} (hx : unit x) (hy : unit y) (hs : 0 < s) (h : x ≤ y) :
    f (rise x s)-g (fall x s) ≤ f (rise y s)-g (fall y s) := by
  have hxy : rise x s ≤ rise y s :=
    (div_le_div_iff_of_pos_right (by positivity : 0 < s+1)).mpr (by nlinarith)
  linarith only [secant hg hx hy hs h,inc _ _ (up hx hs) (up hy hs) hxy]

theorem fork_jensen {f g : ℝ → ℝ} (hf : Jensen f) (hg : Jensen g) (inc : steeper f g) {s : ℝ} (hs : 0 < s) :
    Jensen (fork s f g) := by
  intro x y a hx hy ha ha1
  have z := between hx hy ha ha1
  have e1 : rise (blend a x y) s = blend a (rise x s) (rise y s) := by
    unfold rise blend; ring
  have e2 : fall (blend a x y) s = blend a (fall x s) (fall y s) := by
    unfold fall blend; ring
  unfold fork
  rw [e1,e2]
  refine (blend_order z.1.le z.2.le
    (hf _ _ _ (up hx hs) (up hy hs) ha ha1)
    (hg _ _ _ (down hx hs) (down hy hs) ha ha1)).trans ?_
  have hz : 0 ≤ (x-y)*((f (rise x s)-g (fall x s))-(f (rise y s)-g (fall y s))) := by
    rcases le_total x y with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (fork_secant hg inc hx hy hs h))
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (fork_secant hg inc hy hx hs h))
  unfold blend
  linarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha1)) hz]

theorem fork_wider {f g : ℝ → ℝ} (hf : Jensen f) (hg : Jensen g) (inc : steeper f g) {p s t : ℝ}
    (hp : unit p) (hs : 0 < s) (hst : s ≤ t) : fork t f g p ≤ fork s f g p := by
  have ht := hs.trans_le hst
  let a := (s+1)/(t+1)
  have h0 : 0 ≤ a := by unfold a; positivity
  have h1 : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have e1 : rise p t = blend a (rise p s) p := by
    unfold rise blend a; field_simp; ring
  have e2 : fall p t = blend a (fall p s) p := by
    unfold fall blend a; field_simp; ring
  have u := hg _ _ p (up hp hs) (down hp hs) hp.1.le hp.2.le
  rw [posterior_mean hs] at u
  have r : p ≤ rise p s := (le_div_iff₀ (by positivity : 0 < s+1)).mpr (by linarith [hp.2])
  have m : blend p (f p) (g p) ≤ blend p (f (rise p s)) (g (fall p s)) := by
    unfold blend at u ⊢
    linarith only [u,mul_le_mul_of_nonneg_left (inc _ _ hp (up hp hs) r) hp.1.le]
  unfold fork
  rw [e1,e2]
  refine (blend_order hp.1.le hp.2.le
    (hf _ _ _ (up hp hs) hp h0 h1) (hg _ _ _ (down hp hs) hp h0 h1)).trans ?_
  unfold blend at m ⊢
  linarith only [mul_le_mul_of_nonneg_left m (sub_nonneg.mpr h1)]

theorem update_jensen {f : ℝ → ℝ} (hf : Jensen f) {s : ℝ} (hs : 0 < s) :
    Jensen (update s f) :=
  fork_jensen hf hf (fun _ _ _ _ _ => le_rfl) hs

theorem wider {f : ℝ → ℝ} (hf : Jensen f) {p s t : ℝ}
    (hp : unit p) (hs : 0 < s) (hst : s ≤ t) : update t f p ≤ update s f p :=
  fork_wider hf hf (fun _ _ _ _ _ => le_rfl) hp hs hst

end
end BerryKernel

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryRayArm
open BerryInformation
noncomputable section

/-- An improved opponent lowers the run score as well as its clipped advantage. -/
theorem opponent (n : ℕ) {A B D : Arm} (ha : valid A) (hb : valid B) (hd : valid D)
    (imp : improves B D) :
    score n A D ≤ score n A B ∧ reserve n A D ≤ reserve n A B := by
  induction n generalizing A with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    have s : score (n+1) A D ≤ score (n+1) A B := by
      rw [score,score]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih ha.win_ok).1 ha.mean_pos.le)
        (mul_le_mul_of_nonneg_left (ih ha.fail_ok).2 (sub_nonneg.mpr ha.mean_lt.le))
    refine ⟨s,?_⟩
    rw [clipped _ ha hd,clipped _ ha hb]
    exact max_le_max (sub_le_sub s (score_mono _ hb ha hd imp)) le_rfl

lemma prior_order {p q s : ℝ} (hs : 0 < s) (h : p < q) :
    improves (prior p s) (prior q s) := by
  have d := mul_lt_mul_of_pos_right h hs
  exact ⟨d.le,by change (1-q)*s ≤ (1-p)*s;linarith only [d],Or.inl d⟩

lemma slopes (n : ℕ) {p q s : ℝ} (hp : 0 < p) (hq : q < 1)
    (hs : 0 < s) (h : p ≤ q) {B : Arm} (hb : valid B) :
    V n (prior q s) B - V n (prior p s) B ≤
      commit n (prior q s) B - commit n (prior p s) B := by
  rcases h.eq_or_lt with e|lt
  · simp [e]
  have a := prior_ok hp (lt.trans hq) hs
  have b := prior_ok (hp.trans lt) hq hs
  have w := (opponent n hb a b (prior_order hs lt)).2
  rw [regret _ b hb,regret _ a hb] at w
  linarith only [w]

end
end BerryRuns

-- Liuning Peng (@Magicalliuning) with OpenAI Codex.
-- For optimal value see Yaming Yu, doi:10.3150/16-BEJ862.
namespace BerryRuns
open BerryRayArm BerryInformation BerryKernel
noncomputable section

abbrev curve (n : ℕ) (s : ℝ) (B : Arm) (p : ℝ) := V n (prior p s) B
abbrev forced (n : ℕ) (s : ℝ) (B : Arm) (p : ℝ) := commit n (prior p s) B

lemma posterior_win (p : ℝ) {s : ℝ} (hs : 0 < s) :
    win (prior p s) = prior (rise p s) (s+1) := by
  unfold win prior rise
  congr 1
  · rw [div_mul_cancel₀ _ (by positivity)]
  simp only [sub_mul,div_mul_cancel₀ _ (show s+1 ≠ 0 by positivity)]
  ring

lemma posterior_fail (p : ℝ) {s : ℝ} (hs : 0 < s) :
    fail (prior p s) = prior (fall p s) (s+1) := by
  unfold fail prior fall
  congr 1
  · rw [div_mul_cancel₀ _ (by positivity)]
  simp only [sub_mul,div_mul_cancel₀ _ (show s+1 ≠ 0 by positivity)]
  ring

lemma one_forced (n : ℕ) (B : Arm) (p : ℝ) {s : ℝ} (hs : 0 < s) :
    forced (n+1) s B p =
      p + fork s (forced n (s+1) B) (curve n (s+1) B) p := by
  unfold forced curve fork blend
  rw [commit,prior_mean p hs,posterior_win p hs,posterior_fail p hs]
  ring

lemma one_active (n : ℕ) (B : Arm) (p : ℝ) {s : ℝ} (hs : 0 < s) :
    first n (prior p s) B = p + update s (curve n (s+1) B) p := by
  unfold first E curve update blend
  rw [prior_mean p hs,posterior_win p hs,posterior_fail p hs]

lemma one_passive (n : ℕ) (B : Arm) (p s : ℝ) :
    second n (prior p s) B = mean B + blend (mean B)
      (curve n s (win B) p) (curve n s (fail B) p) := rfl

lemma forced_steeper (n : ℕ) {s : ℝ} (hs : 0 < s) {B : Arm} (hb : valid B) :
    steeper (forced n s B) (curve n s B) :=
  fun _ _ hx hy h => slopes n hx.1 hy.2 hs h hb

lemma heaviest {f g : ℝ → ℝ} (hf : Jensen f) (hg : Jensen g) :
    Jensen (fun x => max (f x) (g x)) := by
  intro x y a hx hy ha ha'
  exact max_le ((hf _ _ _ hx hy ha ha').trans (blend_order ha ha' (le_max_left _ _) (le_max_left _ _)))
    ((hg _ _ _ hx hy ha ha').trans (blend_order ha ha' (le_max_right _ _) (le_max_right _ _)))

lemma add_mean {f : ℝ → ℝ} (hf : Jensen f) : Jensen (fun p => p+f p) := by
  intro x y a hx hy ha ha'
  have h := hf x y a hx hy ha ha'
  unfold blend at *
  linarith only [h]

lemma add_passive {f g : ℝ → ℝ} (hf : Jensen f) (hg : Jensen g)
    {u : ℝ} (hu : unit u) : Jensen (fun p => u+blend u (f p) (g p)) := by
  intro x y a hx hy ha ha'
  have h := blend_order hu.1.le hu.2.le (hf _ _ _ hx hy ha ha') (hg _ _ _ hx hy ha ha')
  unfold blend at *
  linarith only [h]

theorem curve_jensen (n : ℕ) {s : ℝ} (hs : 0 < s) {B : Arm} (hb : valid B) :
    Jensen (curve n s B) := by
  induction n generalizing s B with
  | zero => intro x y a _ _ _ _; simp [curve,V,OMA.S_finance_berry_two_armed_bandit.value,blend]
  | succ n ih =>
    have x1 := add_mean (update_jensen (ih (show 0 < s+1 by positivity) hb) hs)
    have x2 := add_passive (ih hs hb.win_ok) (ih hs hb.fail_ok)
        (show unit (mean B) from ⟨hb.mean_pos,hb.mean_lt⟩)
    intro x y a hx hy ha ha'
    have h (p : ℝ) (hp : unit p) :
        curve (n+1) s B p = max (p + update s (curve n (s+1) B) p)
          (mean B + blend (mean B) (curve n s (win B) p) (curve n s (fail B) p)) := by
      rw [curve,bellman _ (prior_ok hp.1 hp.2 hs) hb,one_active _ _ _ hs,one_passive]
    rw [h _ hx,h _ hy,h _ (between hx hy ha ha')]
    exact heaviest x1 x2 _ _ _ hx hy ha ha'

theorem forced_jensen (n : ℕ) {s : ℝ} (hs : 0 < s) {B : Arm} (hb : valid B) :
    Jensen (forced n s B) := by
  induction n generalizing s with
  | zero => intro x y a _ _ _ _; simp [forced,commit,blend]
  | succ n ih =>
    have h : 0 < s+1 := by positivity
    intro x y a hx hy ha ha'
    rw [one_forced _ _ x hs,one_forced _ _ y hs,one_forced _ _ _ hs]
    exact add_mean (fork_jensen (ih h) (curve_jensen n h hb)
      (forced_steeper n h hb) hs) _ _ _ hx hy ha ha'

theorem curve_mass (n : ℕ) {s t p : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hp : unit p) {B : Arm} (hb : valid B) : curve n t B p ≤ curve n s B p := by
  induction n generalizing s t p B with
  | zero => exact le_rfl
  | succ n ih =>
    have ht := hs.trans_le hst
    have h : 0 < s+1 := by positivity
    have e : s+1 ≤ t+1 := by linarith
    have hm := wider (curve_jensen n h hb) hp hs hst
    unfold curve
    rw [bellman n (prior_ok hp.1 hp.2 ht) hb,bellman n (prior_ok hp.1 hp.2 hs) hb,
      one_active _ _ _ ht,one_active _ _ _ hs,one_passive,one_passive]
    exact max_le_max (add_le_add le_rfl ((blend_order hp.1.le hp.2.le
      (ih h e (up hp ht) hb) (ih h e (down hp ht) hb)).trans hm))
      (add_le_add le_rfl (blend_order hb.mean_pos.le hb.mean_lt.le
        (ih hs hst hp hb.win_ok) (ih hs hst hp hb.fail_ok)))

theorem forced_mass (n : ℕ) {s t p : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hp : unit p) {B : Arm} (hb : valid B) : forced n t B p ≤ forced n s B p := by
  induction n generalizing s t p with
  | zero => exact le_rfl
  | succ n ih =>
    have ht := hs.trans_le hst
    have h : 0 < s+1 := by positivity
    have e : s+1 ≤ t+1 := by linarith
    have hm := fork_wider (forced_jensen n h hb) (curve_jensen n h hb)
      (forced_steeper n h hb) hp hs hst
    rw [one_forced _ _ _ ht,one_forced _ _ _ hs]
    exact add_le_add le_rfl ((blend_order hp.1.le hp.2.le
      (ih h e (up hp ht)) (curve_mass n h e (down hp ht) hb)).trans hm)

end
end BerryRuns

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryRayArm BerryInformation BerryKernel
open BerryAllowance (run)
noncomputable section

lemma reserve_fresh_sharp (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) {B : Arm} (hb : valid B) :
    reserve n B (prior p s) - reserve n B (prior p t) ≤ n*(p*(t-s)) := by
  rw [regret n (prior_ok hp hp1 hs) hb,regret n (prior_ok hp hp1 (hs.trans hst)) hb]
  have e : commit n (prior p t) B ≤ commit n (prior p s) B :=
    forced_mass n hs hst.le ⟨hp,hp1⟩ hb
  linarith only [fresh_V n p s t hp hp1 hs hst hb,e]

lemma quarter {A Z : Arm} {d : ℝ} (ha : valid A) (hz : valid Z)
    (h : 1 ≤ A.1) (hZ : Z.1=A.1+d) (hz2 : Z.2=A.2) (hd : 0 ≤ d) :
    mean Z-mean A ≤ d/4 := by
  have h1 := ha.mass_pos
  have h2 := hz.mass_pos
  have eq : (mean Z-mean A)*(mass Z*mass A) = d*A.2 := by
    rw [sub_mul,mean,mean,← mul_assoc,div_mul_cancel₀ _ h2.ne',
      mul_comm (mass Z),← mul_assoc,div_mul_cancel₀ _ h1.ne']
    unfold mass
    rw [hZ,hz2]
    ring
  have e : mass A ≤ mass Z := by unfold mass;rw [hZ,hz2];linarith
  have u : 4*A.2 ≤ mass A*mass A := by
    unfold mass
    linarith only [sq_nonneg (A.1-A.2),mul_le_mul_of_nonneg_right h ha.2.le]
  apply le_of_mul_le_mul_right _ (mul_pos h2 h1)
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_right e h1.le)) hd]

theorem right_quarter (n : ℕ) (p s t : ℝ) (i : ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) (hi : 0 < i)
    {B : Arm} (hb : valid B) :
    reserve n (fail (run p t i)) B - reserve n (fail (run p s i)) B ≤
      n*(p*(t-s)/4) := by
  have ht := hs.trans hst
  have hu := sub_pos.mpr hp1
  let Z : Arm := (p*t+i,(1-p)*s+1)
  let A := fail (run p t i)
  let C := fail (run p s i)
  have az : valid Z := ⟨by dsimp [Z]; positivity,by dsimp [Z]; positivity⟩
  have aa : valid A := (post_ok hp hp1 ht (Nat.zero_le i)).fail_ok
  have ac : valid C := (post_ok hp hp1 hs (Nat.zero_le i)).fail_ok
  have x : improves A Z := by
    simp only [improves,A,Z,run,post,fail,Nat.cast_zero,add_zero,sub_zero]
    have m := mul_lt_mul_of_pos_left hst hu
    exact ⟨le_rfl,by linarith,Or.inr (by linarith)⟩
  have y : improves C Z := by
    simp only [improves,C,Z,run,post,fail,Nat.cast_zero,add_zero,sub_zero]
    have m := mul_lt_mul_of_pos_left hst hp
    exact ⟨by linarith,le_rfl,Or.inl (by linarith)⟩
  have hz : mean Z-mean C ≤ p*(t-s)/4 := by
    refine quarter ac az ?_ ?_ ?_ (mul_nonneg hp.le (sub_nonneg.mpr hst.le))
    · simp only [C,fail,run,post,Nat.cast_zero,sub_zero]
      have e : (1:ℝ) ≤ i := by exact_mod_cast hi
      linarith [mul_pos hp hs]
    · simp only [Z,C,fail,run,post,Nat.cast_zero]
      ring
    simp [C,Z,fail,post]
  have hr := reserve_mono n aa hb az x
  have hv := V_lip n ac hb az y
  have hl := passive_order n hb ac az y
  have eqz := regret n hb az
  have eqc := regret n hb ac
  rw [V_swap n B Z] at eqz
  rw [V_swap n B C] at eqc
  change reserve n A B-reserve n C B ≤ _
  linarith only [hr,hv,hl,eqz,eqc,mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) n)]

lemma price (n : ℕ) (p s t : ℝ) (i : ℕ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t) (hi : 0 < i) :
    reserve n (fail (run p t i)) (prior p s) - reserve n (fail (run p s i)) (prior p t) ≤
      5/4*n*(p*(t-s)) := by
  have u := right_quarter n p s t i hp hp1 hs hst hi (prior_ok hp hp1 hs)
  have a : valid (fail (run p s i)) := (post_ok hp hp1 hs (Nat.zero_le i)).fail_ok
  have v := reserve_fresh_sharp n p s t hp hp1 hs hst a
  linarith only [u,v]

/-- After two successes the remaining per-draw failure probability is at most s/2. -/
lemma strong_first (n : ℕ) (p s : ℝ) (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s)
    {B : Arm} (hb : valid B) :
    p*(1-(n:ℝ)*s/2) ≤ score n (prior p s) B := by
  match n with
  | 0 => simpa [score] using hp1.le
  | 1 =>
    rw [score,prior_mean p hs]
    simp [score,reserve]
    nlinarith
  | m+2 =>
    have a := prior_ok hp hp1 hs
    have f : 1-mean (win (prior p s)) ≤ s := by
      rw [mean_complement a.win_ok,win_mass,prior_mass,sub_sub_cancel]
      change (1-p)*s/(s+1) ≤ s
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have g : 1-mean (win (win (prior p s))) ≤ s/2 := by
      rw [mean_complement a.win_ok.win_ok,win_mass,win_mass,prior_mass,sub_sub_cancel]
      change (1-p)*s/(s+1+1) ≤ s/2
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have e : 1-((m:ℝ)+2)*s/2 ≤ score (m+1) (win (prior p s)) B := by
      rw [score]
      have m0 := Nat.cast_nonneg (α:=ℝ) m
      have u := lower_wins m a.win_ok.win_ok hb
      have v := mul_le_mul_of_nonneg_left g m0
      have w := mul_le_mul_of_nonneg_right a.win_ok.mean_lt.le
        (show 0 ≤ (m:ℝ)*(s/2) by positivity)
      linarith only [f,w,mul_le_mul_of_nonneg_left
        (show 1-(m:ℝ)*(s/2) ≤ score m (win (win (prior p s))) B by linarith only [u,v])
        a.win_ok.mean_pos.le, mul_nonneg (sub_nonneg.mpr a.win_ok.mean_lt.le)
          (reserve_nn m (fail (win (prior p s))) hb)]
    rw [score,prior_mean p hs]
    push_cast
    exact (mul_le_mul_of_nonneg_left e hp.le).trans
      (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hp1.le) (reserve_nn _ _ hb)))

end
end BerryRuns

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryRayArm BerryInformation BerryKernel
open BerryAllowance (run)
open OMA.S_finance_berry_two_armed_bandit
noncomputable section

def budget (k p s t : ℝ) : Prop :=
  (5*t+7)*k*s ≤ 4 ∨ s*(p*t+1) ≤ (t-s)*(p*(1-k*s/2))

lemma afford {h k i p s t D F : ℝ}
    (hs : 0 < s) (hst : s < t) (hp : 0 < p) (hi : 1 ≤ i) (hh : 0 ≤ h) (hk : h ≤ k)
    (cost : budget k p s t)
    (low : p*(1-h*s/2) ≤ D) (fee : F ≤ 5/4*h*(p*(t-s))) (cap : (t+i)*F ≤ i*(p*t+1)) :
    s*(t+i)*F ≤ i*(t-s)*D := by
  have ht := hs.trans hst
  have dt := sub_pos.mpr hst
  have it : s*(t+i) ≤ i*(s*(t+1)) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hi) (mul_pos hs ht).le]
  have hI : 0 < i := by linarith
  have lower : p*(1-k*s/2) ≤ D := by
    linarith only [low,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk hs.le) hp.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lower (show 0 ≤ i*(t-s) by positivity))
  rcases cost with c | c
  · have hk0 := hh.trans hk
    have u := mul_le_mul_of_nonneg_left hk (show 0 ≤ 5/4*(p*(t-s)) by positivity)
    apply le_trans (mul_le_mul_of_nonneg_left
      (show F ≤ 5/4*k*(p*(t-s)) by linarith only [fee,u]) (show 0 ≤ s*(t+i) by positivity))
    linarith only [mul_le_mul_of_nonneg_right it (show 0 ≤ 5/4*k*(p*(t-s)) by positivity),
      mul_le_mul_of_nonneg_right c (show 0 ≤ i*p*(t-s) by positivity)]
  linarith only [mul_le_mul_of_nonneg_left cap hs.le,mul_le_mul_of_nonneg_left c hI.le]

lemma score_mean (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    score (n+1) A B ≤ mean A := by
  induction n generalizing A with
  | zero => simp [score,reserve]
  | succ n ih =>
    rw [score]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih ha.win_ok) ha.mean_pos.le)
      (mul_le_mul_of_nonneg_left ((score_ge _ ha.fail_ok hb).trans (ih ha.fail_ok))
        (sub_nonneg.mpr ha.mean_lt.le))).trans_eq (average A ha)

lemma reserve_mean (n : ℕ) {A B : Arm} (ha : valid A) (hb : valid B) :
    reserve n A B ≤ mean A := by
  cases n with
  | zero => exact ha.mean_pos.le
  | succ n => exact (score_ge _ ha hb).trans (score_mean n ha hb)

lemma fee_cap (m i : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (ht : 0 < t) (hi : 0 < i) :
    (t+i) * (reserve m (fail (run p t i)) (prior p s) -
      reserve m (fail (run p s i)) (prior p t)) ≤ i*(p*t+1) := by
  have a : valid (run p t i) := post_ok hp hp1 ht (Nat.zero_le i)
  have u := (sub_le_self (reserve m (fail (run p t i)) (prior p s))
    (reserve_nn m (fail (run p s i)) (prior_ok hp hp1 ht))).trans
    (reserve_mean _ a.fail_ok (prior_ok hp hp1 hs))
  apply le_trans (mul_le_mul_of_nonneg_left u (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right (show t+(i:ℝ) ≤ mass (fail (run p t i)) by
    unfold run
    rw [fail_mass,post_mass]
    linarith) a.fail_ok.mean_pos.le)
  rw [mean,mul_div_cancel₀ _ a.fail_ok.mass_pos.ne']
  simp only [fail,run,post,Nat.cast_zero,sub_zero]
  have iu : (1:ℝ) ≤ i := by exact_mod_cast hi
  linarith only [mul_le_mul_of_nonneg_right iu (mul_pos hp ht).le]

theorem run_budget (k : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) (limit : budget k p s t)
    (m i : ℕ) (hi : 0 < i) (hm : m ≤ k+1) :
    score m (run p t i) (prior p s) ≤ score m (run p s i) (prior p t) := by
  have ht := hs.trans hst
  induction m generalizing i with
  | zero => exact le_rfl
  | succ m ih =>
    have h := ih (i+1) (by omega) (by omega)
    rw [← run_step,← run_step] at h
    have ha : valid (run p t i) := post_ok hp hp1 ht (Nat.zero_le _)
    have hb := prior_ok hp hp1 hs
    have hc : valid (run p s i) := post_ok hp hp1 hs (Nat.zero_le _)
    have hd := prior_ok hp hp1 ht
    have ho : mean (run p t i) ≤ mean (run p s i) := streak i hs hst.le hp1
    by_contra! bad
    obtain ⟨active,_,drop⟩ := step_loss ha hb hc hd ho h bad
    have m' : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
    have i' : (1:ℝ) ≤ i := by exact_mod_cast hi
    have lo := (strong_first m p s hp hp1 hs ha.fail_ok).trans (retained m ha hb active)
    have upper := price m p s t i hp hp1 hs hst hi
    have aux := afford hs hst hp i' (Nat.cast_nonneg (α:=ℝ) m) m' limit lo upper
      (fee_cap m i p s t hp hp1 hs ht hi)
    have eq := probability_shift p s t i hs ht
    have z := mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr hc.mean_lt.le)
    have E := congrArg (fun r => r * (score m (win (run p t i)) (prior p s) -
          reserve m (fail (run p t i)) (prior p s))) eq
    linarith only [z,E,mul_lt_mul_of_pos_left drop (show 0 < s*(t+i) by positivity)]

lemma run_to_gap (n : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (ht : 0 < t)
    (good : ∀ m, m ≤ n → score m (run p t 1) (prior p s) ≤ score m (run p s 1) (prior p t)) :
    0 ≤ gap n (prior p s) (prior p t) := by
  have a := prior_ok hp hp1 hs
  have b := prior_ok hp hp1 ht
  induction n with
  | zero => rw [gap_zero,prior_mean p hs,prior_mean p ht,sub_self]
  | succ k ih =>
    have prev := ih (fun m e => good m (by omega))
    have lose : gap k (fail (prior p t)) (prior p s) ≤ 0 := by
      have x := gap_mono k b.fail_ok a b
        ⟨le_rfl,le_add_of_nonneg_right zero_le_one,Or.inr (lt_add_of_pos_right _ one_pos)⟩
      rw [gap_neg k (prior p s) (prior p t)] at x
      linarith
    have step := good (k+1) le_rfl
    rw [show run p t 1=win (prior p t) by rw [← run_nil p t,run_step],
      show run p s 1=win (prior p s) by rw [← run_nil p s,run_step]] at step
    apply (score_order (k+1) a b).mp
    conv_lhs => rw [score]
    conv_rhs => rw [score]
    rw [reserve_zero _ b.fail_ok a lose,prior_mean p hs,prior_mean p ht,
      mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left step hp.le).trans (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hp1.le) (reserve_nn _ _ b)))

theorem budget_gap (k : ℕ) (p s t : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hst : s < t) (lim : budget k p s t) :
    0 ≤ gap (k+1) (prior p s) (prior p t) :=
  run_to_gap (k+1) p s t hp hp1 hs (hs.trans hst)
    (fun m h => run_budget k p s t hp hp1 hs hst lim m 1 (by decide) h)

end
end BerryRuns

-- Liuning Peng (@Magicalliuning), with OpenAI Codex.
namespace BerryRuns
open BerryRayArm
open OMA.S_finance_berry_two_armed_bandit
open BerryRayBounds (region)
noncomputable section

lemma radial {s r : ℝ} (hs : 0 < s) (hr : 1/6 + 4*s/3 ≤ r) :
    2*s*(1+r) ≤ (3+2*s)*r^2 := by
  let L := 1/6 + 4*s/3
  have h : 0 ≤ r-L := sub_nonneg.mpr hr
  have l : 0 < L := by unfold L; positivity
  have u := mul_nonneg h (show 0 ≤ 3*(r+L)-2*s by unfold L; linarith)
  have v := mul_nonneg h (show 0 ≤ r+L by linarith)
  unfold L at u v
  have w : 1/36+4*s/9 ≤ r^2 := by linarith only [v,sq_nonneg s]
  linarith only [u,mul_le_mul_of_nonneg_left w hs.le,sq_nonneg (128*s-17)]

lemma radial_floor {s t k r : ℝ} (hs : 0 < s) (hst : s < t)
    (eq : r*(t+1)=t-s) (lim : 2*(k+1)*s ≤ 1)
    (outside : 4 < (5*t+7)*k*s) :
    1/6 + 4*s/3 ≤ r := by
  have ht := hs.trans hst
  have hu : 0 < 1-r := by
    apply pos_of_mul_pos_left _ (show 0 ≤ t+1 by positivity)
    linarith only [eq,hs]
  have u := mul_lt_mul_of_pos_left outside hu
  have a : (1-r)*(5*t+7) = 7+5*s-2*r := by linarith only [eq]
  have b : 4*(1-r) < (7+5*s-2*r)*(1/2-s) := by
    rw [← a]
    linarith only [u,mul_le_mul_of_nonneg_left
      (show k*s ≤ 1/2-s by linarith) (show 0 ≤ (1-r)*(5*t+7) by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 3+2*s by positivity)
  linarith only [b,hs,sq_nonneg s]

lemma divide_cases {s t k p : ℝ} (hs : 0 < s) (hst : s < t)
    (hp : 0 < p) (lim : 2*(k+1)*s ≤ 1) :
    (k+1)*s*p ≤ (1-p)*((t-s)/(t+1)) ∨ budget k p s t := by
  have ht := hs.trans hst
  let r := (t-s)/(t+1)
  have hr : 0 < r := div_pos (by linarith) (by positivity)
  have eq : r*(t+1) = t-s := div_mul_cancel₀ _ (by positivity)
  rcases le_total ((k+1)*s*p) ((1-p)*r) with le|rev
  · exact Or.inl le
  right
  rcases le_or_gt ((5*t+7)*k*s) 4 with c|outside
  · exact Or.inl c
  right
  have e := radial hs (radial_floor hs hst eq lim outside)
  have inner : s*(1+r)/2 ≤ r^2*(1-k*s/2) := by
    linarith only [e,mul_le_mul_of_nonneg_left lim (sq_nonneg r)]
  have l : (1-p)*r ≤ p/2 := by
    linarith only [rev,mul_le_mul_of_nonneg_right lim hp.le]
  have m : r*(s*(p*t+1)) ≤ (t+1)*p*(s*(1+r)/2) := by
    linarith only [mul_le_mul_of_nonneg_left l hs.le,congrArg (fun a => p*s*a) eq,
      mul_nonneg hp.le (sq_nonneg s)]
  apply le_of_mul_le_mul_left _ hr
  linarith only [m,mul_le_mul_of_nonneg_left inner (show 0 ≤ (t+1)*p by positivity),
    congrArg (fun a => r*a*(p*(1-k*s/2))) eq]

lemma small_separation (k : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (ht : 0 < t)
    (sep : ((k:ℝ)+1)*s*p ≤ (1-p)*((t-s)/(t+1))) :
    0 ≤ gap (k+1) (prior p s) (prior p t) := by
  have hu := sub_pos.mpr hp1
  have pair (r : ℝ) : p*r+(1-p)*r=r := by ring
  have hm : p*s/(p*s+(1-p)*s) = p*t/(p*t+(1-p)*t) := by
    rw [pair,pair,mul_div_cancel_right₀ _ hs.ne',mul_div_cancel_right₀ _ ht.ne']
  have hd : p*t/(p*t+(1-p)*t) = p := by
    rw [pair,mul_div_cancel_right₀ _ ht.ne']
  apply sub_nonneg.mpr
  apply region k (p*s) ((1-p)*s) (p*t) ((1-p)*t) (1-p) (by positivity) (by positivity)
    (by positivity) (by positivity) hm hu.le (by linarith)
  · rw [pair,pair,mul_div_cancel_right₀ _ hs.ne']
    exact mul_le_mul_of_nonneg_left (by nlinarith) hu.le
  rw [hd,pair,pair]
  field_simp at sep ⊢
  linarith only [sep]

theorem half_gap (k : ℕ) (p s t : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hst : s < t)
    (lim : 2*((k:ℝ)+1)*s ≤ 1) : 0 ≤ gap (k+1) (prior p s) (prior p t) := by
  rcases divide_cases hs hst hp lim with h|h
  · exact small_separation k p s t hp hp1 hs (hs.trans hst) h
  exact budget_gap k p s t hp hp1 hs hst h

theorem half_mass (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hm : a+b ≤ c+d) (he : c/(c+d) ≤ a/(a+b)) (size : 2*(n:ℝ)*(a+b) ≤ 1) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  let X : Arm := (a,b)
  let Y : Arm := (c,d)
  have x : valid X := ⟨ha,hb⟩
  have y : valid Y := ⟨hc,hd⟩
  have prior_le : 0 ≤ gap n (prior (mean Y) (mass X)) Y := by
    rcases hm.eq_or_lt with e|e
    · change 0 ≤ gap n (prior (mean Y) (a+b)) Y
      rw [e,show c+d=mass Y from rfl,prior_self y,gap_self]
    cases n with
    | zero => rw [gap_zero,prior_mean _ x.mass_pos,sub_self]
    | succ k =>
      rw [Nat.cast_succ] at size
      have u := half_gap k (mean Y) (mass X) (mass Y) y.mean_pos y.mean_lt x.mass_pos e size
      rwa [prior_self y] at u
  have g := weak_at_mass n (prior_ok y.mean_pos y.mean_lt x.mass_pos) y x
    (prior_mass ..) (by rw [prior_mean _ x.mass_pos]; exact he)
  exact sub_nonneg.mp (prior_le.trans g)

end
end BerryRuns

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R1_H1_R2.H1 := by
  intro n p r s hp hp1 hr hs whereAt
  have hr0 : 0 < r := by linarith
  have hq := sub_pos.mpr hp1
  have ht := mul_pos hr0 hs
  have pair (z : ℝ) : p*z+(1-p)*z=z := by ring
  have order : p*s+(1-p)*s ≤ p*(r*s)+(1-p)*(r*s) := by
    rw [pair,pair]
    exact le_mul_of_one_le_left hs.le hr
  have hm : p*(r*s)/(p*(r*s)+(1-p)*(r*s)) ≤ p*s/(p*s+(1-p)*s) := by
    rw [pair,pair,mul_div_cancel_right₀ _ ht.ne',mul_div_cancel_right₀ _ hs.ne']
  rcases whereAt with eq|low|large
  · subst r
    rw [one_mul,BerryRayRange.equal_actions]
  · exact BerryRuns.half_mass n _ _ _ _ (by positivity) (by positivity)
      (by positivity) (by positivity) order hm (by rwa [pair])
  exact BerryRayRange.finite_range n _ _ _ _ (by positivity) (by positivity)
    (by positivity) (by positivity) order hm (by rwa [pair,pair])
