import OMAReductions.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1

-- Step finance-berry-two-armed-bandit.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @theoppositeface
-- Proves Theorem 2 (large second-arm mass regime): no sign change from a tie is possible.

namespace OMA.Proof_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1_H1

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R1_H1_R1 (exchange)
open OMA.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1 (gap_zero)

private noncomputable def gap (k : ℕ) (a b c d : ℝ) : ℝ :=
  pullFirst k a b c d - pullSecond k a b c d

-- If every state within k observations gains from a second pull, so does the k-pull gap.
private lemma reach (k : ℕ) : ∀ {a b c d : ℝ}, 0 < a → 0 < b → 0 < c → 0 < d →
    (∀ u v x y, a ≤ u → b ≤ v → c ≤ x → d ≤ y → u + v ≤ a + b + k → gap 0 u v x y ≤ gap 1 u v x y) →
    gap k a b c d ≤ gap (k + 1) a b c d := by
  induction k with
  | zero => intro a b c d _ _ _ _ h; exact h a b c d le_rfl le_rfl le_rfl le_rfl (by simp)
  | succ k ih =>
    intro a b c d ha hb hc hd h
    push_cast at h
    unfold gap
    rw [exchange k _ _ _ _ (add_pos ha hb) (add_pos hc hd),
      exchange (k + 1) _ _ _ _ (add_pos ha hb) (add_pos hc hd)]
    gcongr (_ / _ * max ?_ 0) + (_ / _ * max ?_ 0) - (_ / _ * max (-?_) 0 + _ / _ * max (-?_) 0)
    all_goals
      exact ih (by linarith) (by linarith) (by linarith) (by linarith) fun u v x y _ _ _ _ _ =>
        h u v x y (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

-- r, z are the two prior means and s, t the two prior masses
private lemma key {r z s t : ℝ} (hr : 0 < r) (hr1 : r < 1) (hrz : r ≤ z) (hs : 0 < s)
    (hst : s ≤ t) (h : (s + 1) * r ≤ t * (1 - r)) :
    (1 - z) * max (z / (t + 1) + r - z) 0 ≤ r * max ((1 - r) / (s + 1) + r - z) 0 := by
  have ht : 0 < t := hs.trans_le hst
  rcases le_or_gt (z / (t + 1) + r - z) 0 with h0 | h0
  · rw [max_eq_right h0, mul_zero]; positivity
  have : z / (t + 1) ≤ (1 - r) / (s + 1) := by
    refine le_trans (b := r / t) ((div_le_div_iff₀ (by linarith) ht).2 ?_)
      ((div_le_div_iff₀ ht (by linarith)).2 (by linarith))
    have := (lt_div_iff₀ (by linarith : 0 < t + 1)).1 (show z - r < z / (t + 1) by linarith)
    linarith
  rw [max_eq_left h0.le, max_eq_left (by linarith)]
  rcases le_total (1 - z) r with h1 | h1
  · exact mul_le_mul h1 (by linarith) h0.le hr.le
  · linear_combination mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sub_nonneg.2 hr1.le)
      (by linarith : 0 < s + 1) (by linarith : s + 1 ≤ t + 1)) hr.le +
      mul_nonneg (mul_nonneg (sub_nonneg.2 hrz) (sub_nonneg.2 (le_sub_comm.1 h1)))
        (sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith : (1:ℝ) ≤ t + 1)))

private lemma delta0 {u v x y : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x) (hy : 0 < y)
    (hW : (u + v + 1) * max (u / v) (v / u) ≤ x + y) : gap 0 u v x y ≤ gap 1 u v x y := by
  have h1 := (mul_le_mul_of_nonneg_left (le_max_left (u / v) (v / u)) (by positivity : 0 ≤ u + v + 1)).trans hW
  have h2 := (mul_le_mul_of_nonneg_left (le_max_right (u / v) (v / u)) (by positivity : 0 ≤ u + v + 1)).trans hW
  rw [mul_div_assoc', div_le_iff₀ hv] at h1
  rw [mul_div_assoc', div_le_iff₀ hu] at h2
  have hst : u + v ≤ x + y := by nlinarith only [h1, h2, add_pos hu hv]
  have h1' := div_le_div_of_nonneg_right h1 (add_pos hu hv).le
  have h2' := div_le_div_of_nonneg_right h2 (add_pos hu hv).le
  simp only [mul_div_assoc] at h1' h2'
  unfold gap
  rw [exchange 0 _ _ _ _ (add_pos hu hv) (add_pos hx hy)]
  simp only [gap_zero]
  set r := u / (u + v) with hr
  set z := x / (x + y) with hz
  obtain ⟨e1, e2, A, B, C, D⟩ : v / (u + v) = 1 - r ∧ y / (x + y) = 1 - z ∧
      (u + 1) / (u + 1 + v) - z = (1 - r) / (u + v + 1) + r - z ∧
      u / (u + (v + 1)) - z = -(r / (u + v + 1) + (1 - r) - (1 - z)) ∧
      r - (x + 1) / (x + 1 + y) = -((1 - z) / (x + y + 1) + (1 - r) - (1 - z)) ∧
      r - x / (x + (y + 1)) = z / (x + y + 1) + r - z := by
    rw [hr, hz]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  rw [e1] at h1' h2' ⊢
  rw [e2, A, B, C, D, neg_neg]
  have hr0 : 0 < r := by positivity
  have hz0 : 0 < z := by positivity
  have hr1 : r < 1 := (div_lt_one (add_pos hu hv)).2 (by linarith)
  have hz1 : z < 1 := (div_lt_one (add_pos hx hy)).2 (by linarith)
  have mB := max_zero_sub_eq_self (r / (u + v + 1) + (1 - r) - (1 - z))
  have mD := max_zero_sub_eq_self (z / (x + y + 1) + r - z)
  rcases le_total r z with h | h
  · have k := key hr0 hr1 h (add_pos hu hv) hst h1'
    have p : 0 ≤ r / (u + v + 1) := by positivity
    have q : 0 ≤ (1 - z) / (x + y + 1) := div_nonneg (by linarith) (by linarith)
    rw [max_eq_right (by linarith : -(r / (u + v + 1) + (1 - r) - (1 - z)) ≤ 0),
      max_eq_left (by linarith : 0 ≤ (1 - z) / (x + y + 1) + (1 - r) - (1 - z))]
    linear_combination k - (1 - z) * mD
  · have k := key (r := 1 - r) (z := 1 - z) (s := u + v) (t := x + y) (by linarith) (by linarith)
      (by linarith) (add_pos hu hv) hst (by rwa [sub_sub_cancel])
    simp only [sub_sub_cancel] at k
    have p : 0 ≤ (1 - r) / (u + v + 1) := div_nonneg (by linarith) (by linarith)
    have q : 0 ≤ z / (x + y + 1) := by positivity
    rw [max_eq_left (by linarith : 0 ≤ (1 - r) / (u + v + 1) + r - z),
      max_eq_right (by linarith : -(z / (x + y + 1) + r - z) ≤ 0)]
    linear_combination k + (1 - r) * mB

private theorem prove_H1 :
    OMA.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro n p s c d _ hp hp1 hs hc hd _ _
  dsimp only
  intro hT htie hneg
  have ha : 0 < p * (s + 1) := by positivity
  have hb : 0 < (1 - p) * (s + 1) := mul_pos (by linarith) (by linarith)
  have := reach (n + 1) ha hb hc hd fun u v x y hu hv hx hy huv => ?_
  · exact absurd this (not_le.2 (by unfold gap; linarith))
  push_cast at huv
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  refine delta0 hu' hv' (by linarith) (by linarith) ?_
  refine (mul_le_mul (by linarith : u + v + 1 ≤ s + 1 + (n + 1) + 1)
    (max_le_max (div_le_div₀ (by positivity) (by linarith : u ≤ p * (s + 1) + (n + 1)) hb hv)
      (div_le_div₀ (by positivity) (by linarith : v ≤ (1 - p) * (s + 1) + (n + 1)) ha hu))
    (by positivity) (by positivity)).trans (hT.trans (by linarith))

end OMA.Proof_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1.H1 :=
  OMA.Proof_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1_H3_R1_H1.prove_H1
