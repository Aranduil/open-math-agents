import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R1
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
-- Source: D. A. Berry (1972), Conjecture B
-- https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- The two-success comparison uses @JonRad2001's potential from #405248.
-- Exchange and coordinate comparisons by @JasonZhu314 after @TommyMaHaoKun.
-- https://github.com/Magicalliuning/math-research-supplements/tree/main/increments/berry/posterior

namespace OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3
open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (monotone_gap swap_gap equal_actions exchange)

/-- A negative decision with at most two expected successes in the remaining
pulls forces a single failed-arm comparison. The smaller initial mass
has disappeared. The strict last comparison is between success children. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a+b ≤ c+d → c/(c+d) ≤ a/(a+b) → (n:ℝ)*(c/(c+d)) ≤ 2 →
    pullFirst n a b c d < pullSecond n a b c d →
    ∃ (m : ℕ) (x y u v : ℝ), 0 < m ∧ m < n ∧ 1 < x ∧ 0 < y ∧ 0 < u ∧ 0 < v ∧
      x < u ∧ y+1 < v ∧ x/(x+y) ≤ u/(u+v) ∧
      x/(x+y)*((m:ℝ)+1+(u+v-(x+y))) ≤ 2 ∧
      2 < (x-1)*(y+m-1) ∧
      pullSecond m x (y+1) u v < pullFirst m x (y+1) u v ∧
      pullFirst m x y (u+1) v < pullSecond m x y (u+1) v ∧
      x/(x+y)*(pullFirst m (x+1) y u v - pullSecond m (x+1) y u v) <
        u/(u+v)*(pullSecond m x y (u+1) v - pullFirst m x y (u+1) v)

/-- Pay for a rival success when even a failure leaves the first arm
strictly preferable. Only the part outside the terminal estimate is needed. -/
def H2 : Prop :=
  ∀ (m : ℕ) (x y u v : ℝ), 0 < m → 1 < x → 0 < y → 0 < u → 0 < v →
    x < u → y+1 < v → x/(x+y) ≤ u/(u+v) →
    x/(x+y)*((m:ℝ)+1+(u+v-(x+y))) ≤ 2 →
    2 < (x-1)*(y+m-1) →
    pullSecond m x (y+1) u v < pullFirst m x (y+1) u v →
    pullFirst m x y (u+1) v < pullSecond m x y (u+1) v →
    u/(u+v)*(pullSecond m x y (u+1) v - pullFirst m x y (u+1) v) ≤
      x/(x+y)*(pullFirst m (x+1) y u v - pullSecond m (x+1) y u v)

/-- Above two expected successes only the first possible reversal matters.
The failure contribution is retained with its actual coefficient. -/
def H3 : Prop :=
  ∀ (k : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a/(a+b)=c/(c+d) → a+b < c+d → c+d+4 < a+b+((k:ℝ)+1) →
    2 < ((k:ℝ)+1)*(c/(c+d)) →
    pullSecond k a b c d ≤ pullFirst k a b c d →
    pullFirst k a b (c+1) d < pullSecond k a b (c+1) d →
    a*(pullSecond k a b (c+1) d-pullFirst k a b (c+1) d) ≤
      a*(pullFirst k (a+1) b c d-pullSecond k (a+1) b c d) +
      b*max (pullFirst k a (b+1) c d-pullSecond k a (b+1) c d) 0

lemma first_two (lift : H1) (pay : H2) (n : ℕ) (a b c d : ℝ) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (ord : a+b ≤ c+d)
    (he : c/(c+d) ≤ a/(a+b)) (bound : (n:ℝ)*(c/(c+d)) ≤ 2) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  by_contra! neg
  obtain ⟨m,x,y,u,v,pos,_,hx,hy,hu,hv,s,t,o,h,l,g,f,bad⟩ :=
    lift n a b c d ha hb hc hd ord he bound neg
  exact bad.not_ge (pay m x y u v pos hx hy hu hv s t o h l g f)

lemma restore (lift : H1) (pay : H2) (late : H3) (n : ℕ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : a/(a+b)=c/(c+d)) (ord : a+b < c+d) :
    pullSecond n a b c d ≤ pullFirst n a b c d := by
  induction n with
  | zero => simpa only [pullFirst,pullSecond,value,mul_zero,add_zero,mul_one] using he.ge
  | succ k ih =>
    rcases le_or_gt (((k:ℝ)+1)*(c/(c+d))) 2 with bnd|large
    · exact first_two lift pay _ _ _ _ _ ha hb hc hd ord.le he.ge (by rwa [Nat.cast_succ])
    rcases le_or_gt (a+b+((k:ℝ)+1)) (c+d+4) with close|wide
    · exact OMA.R_finance_berry_two_armed_bandit_R3.finite_range _ _ _ _ _ ha hb hc hd
        ord.le he.ge (by rwa [Nat.cast_succ])
    have good := monotone_gap k a b (a+1) b c d ha hb hc hd
      (le_add_of_nonneg_right zero_le_one) le_rfl
    have left : 0 ≤ pullFirst k (a+1) b c d - pullSecond k (a+1) b c d :=
      (sub_nonneg.mpr ih).trans good
    have down := monotone_gap k c (d+1) c d a b hc hd ha hb le_rfl (le_add_of_nonneg_right zero_le_one)
    rw [swap_gap k c (d+1) a b,swap_gap k c d a b] at down
    have v : -(pullFirst k a b c (d+1)-pullSecond k a b c (d+1)) ≤ 0 :=
      down.trans (neg_nonpos.mpr (sub_nonneg.mpr ih))
    apply sub_nonneg.mp
    rw [exchange k a b c d (add_pos ha hb) (add_pos hc hd)]
    dsimp only
    rw [max_eq_left left,max_eq_right v,mul_zero,add_zero,← he,sub_nonneg]
    rcases le_or_gt (pullSecond k a b (c+1) d) (pullFirst k a b (c+1) d) with nonneg|bad
    · rw [max_eq_right (neg_nonpos.mpr (sub_nonneg.mpr nonneg)),mul_zero]
      exact add_nonneg (mul_nonneg (by positivity) left)
        (mul_nonneg (by positivity) (le_max_right _ _))
    have paid := late k a b c d ha hb hc hd he ord wide large ih bad
    rw [max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr bad.le)),neg_sub,
      div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    exact div_le_div_of_nonneg_right paid (add_pos ha hb).le

theorem main : H1 → H2 → H3 → OMA.R_finance_berry_two_armed_bandit_R3_H2_R1.H2 := by
  intro lift pay late k a b c d ha hb hc hd he ord _ _ _ _
  exact restore lift pay late (k+1) a b c d ha hb hc hd he ord

end OMA.R_finance_berry_two_armed_bandit_R3_H2_R1_H2_R3
