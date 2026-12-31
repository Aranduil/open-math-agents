import OMAReductions.R_finance_berry_two_armed_bandit_R3_H2_R2

-- Step finance-berry-two-armed-bandit.R3.H2.R2.H1: hypothesis H1 of reduction finance-berry-two-armed-bandit.R3.H2.R2
-- Credit: @csjune

namespace BerryRunProof

open OMA.S_finance_berry_two_armed_bandit OMA.R_finance_berry_two_armed_bandit_R3

private noncomputable def R : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0 => fun _ _ _ _ => 1
  | N + 1 => fun a b c d =>
      a / (a + b) * R N (a + 1) b c d +
        (1 - a / (a + b)) * max (R N a (b + 1) c d - R N c d a (b + 1)) 0

private noncomputable def W : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0 => fun _ _ _ _ => 0
  | N + 1 => fun a b c d =>
      a / (a + b) * (1 + W N (a + 1) b c d) + b / (a + b) * value N a (b + 1) c d

private noncomputable def S (N : ℕ) (a b c d : ℝ) : ℝ :=
  W N a b c d - R N a b c d

private lemma R_props (N : ℕ) :
    (∀ a b c d a' b' c' d' : ℝ, 0 < a → 0 < b' → 0 < c' → 0 < d →
      a ≤ a' → b' ≤ b → c' ≤ c → d ≤ d' → R N a b c d ≤ R N a' b' c' d') ∧
    (∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 ≤ R N a b c d ∧
      max (R N a (b + 1) c d - R N c d a (b + 1)) 0 ≤ R N (a + 1) b c d) := by
  induction N with
  | zero => simp [R]
  | succ N ih =>
    obtain ⟨mono, bound⟩ := ih
    have hm : ∀ a b c d a' b' c' d' : ℝ, 0 < a → 0 < b' → 0 < c' → 0 < d →
        a ≤ a' → b' ≤ b → c' ≤ c → d ≤ d' →
        R (N + 1) a b c d ≤ R (N + 1) a' b' c' d' := by
      intro a b c d a' b' c' d' ha hb' hc' hd haa hbb hcc hdd
      have ha' := ha.trans_le haa
      have hb := hb'.trans_le hbb
      have hc := hc'.trans_le hcc
      have hd' := hd.trans_le hdd
      refine avg_le (by positivity) ((div_le_one (by positivity)).mpr (by linarith)) ?_
        (mono _ _ _ _ _ _ _ _ (by positivity) hb' hc' hd (by linarith) hbb hcc hdd)
        (max_le_max_right 0 (sub_le_sub
          (mono _ _ _ _ _ _ _ _ ha (by positivity) hc' hd haa (by linarith) hcc hdd)
          (mono _ _ _ _ _ _ _ _ hc' hd ha (by positivity) hcc hdd haa (by linarith))))
        (bound a' b' c' d' ha' hb' hc' hd').2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hn : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → 0 ≤ R (N + 1) a b c d := by
      intro a b c d ha hb hc hd
      have := (bound (a + 1) b c d (by positivity) hb hc hd).1
      have : 0 ≤ 1 - a / (a + b) :=
        sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
      unfold R
      positivity
    exact ⟨hm, fun a b c d ha hb hc hd => ⟨hn _ _ _ _ ha hb hc hd,
      max_le ((sub_le_self _ (hn _ _ _ _ hc hd ha (by positivity))).trans
        (hm _ _ _ _ _ _ _ _ ha hb hc hd (by linarith) (by linarith) le_rfl le_rfl))
        (hn _ _ _ _ (by positivity) hb hc hd)⟩⟩

private lemma stay_on_winner (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : pullSecond (n + 1) a b c d ≤ pullFirst (n + 1) a b c d) :
    pullSecond n (a + 1) b c d ≤ pullFirst n (a + 1) b c d := by
  by_contra! hlt
  have h2 := monotone_gap n a (b + 1) (a + 1) b c d ha hb hc hd (by linarith) (by linarith)
  have h3 := monotone_gap n a b (a + 1) b (c + 1) d ha hb (by positivity) hd (by linarith) le_rfl
  have h4 := monotone_gap n c d (c + 1) d (a + 1) b hc hd (by positivity) hb (by linarith) le_rfl
  have s3 := swap_gap n (a + 1) b (c + 1) d
  have s4 := swap_gap n (a + 1) b c d
  have g3 : 0 < -(pullFirst n a b (c + 1) d - pullSecond n a b (c + 1) d) := by linarith
  have g1 := sub_neg.mpr hlt
  rw [← sub_nonneg, exchange n a b c d (by positivity) (by positivity)] at h
  dsimp only at h
  rw [max_eq_right g1.le, max_eq_right (h2.trans g1.le), mul_zero, mul_zero, add_zero, zero_sub,
    neg_nonneg] at h
  exact h.not_gt (by positivity)

private lemma pullFirst_swap (n : ℕ) (a b c d : ℝ) :
    pullFirst n c d a b = pullSecond n a b c d := by
  unfold pullFirst pullSecond
  rw [swap_value n (c + 1) d a b, swap_value n c (d + 1) a b]

private lemma W_spec (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    W (n + 1) a b c d ≤ pullFirst n a b c d ∧
      (pullSecond n a b c d ≤ pullFirst n a b c d → W (n + 1) a b c d = pullFirst n a b c d) := by
  induction n generalizing a b c d with
  | zero => simp [W, pullFirst, value]
  | succ n ih =>
    have h1 := ih (a := a + 1) (by positivity) hb hc hd
    refine ⟨?_, fun h => ?_⟩
    · unfold W pullFirst
      gcongr
      exact h1.1.trans (le_max_left _ _)
    · have hs := stay_on_winner n ha hb hc hd h
      unfold W pullFirst
      rw [h1.2 hs,
        show value (n + 1) (a + 1) b c d = pullFirst n (a + 1) b c d from max_eq_left hs]

private lemma W_order (n : ℕ) {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    value (n + 1) a b c d = max (W (n + 1) a b c d) (W (n + 1) c d a b) ∧
      (W (n + 1) c d a b ≤ W (n + 1) a b c d ↔ pullSecond n a b c d ≤ pullFirst n a b c d) := by
  have h1 := W_spec n ha hb hc hd
  have h2 := W_spec n hc hd ha hb
  rw [pullFirst_swap, ← pullFirst_swap n c d a b] at h2
  change max (pullFirst n a b c d) (pullSecond n a b c d) = _ ∧ _
  grind

private lemma S_step (k : ℕ)
    (hSk : ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → S k a b c d = S k c d a b)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    S (k + 1) a b c d =
      a / (a + b) * (1 + S k c d (a + 1) b) + b / (a + b) * W k c d a (b + 1) := by
  have h := hSk a (b + 1) c d ha (by positivity) hc hd
  have hv : value k a (b + 1) c d =
      W k c d a (b + 1) + max (R k a (b + 1) c d - R k c d a (b + 1)) 0 := by
    rw [show R k a (b + 1) c d - R k c d a (b + 1) =
        W k a (b + 1) c d - W k c d a (b + 1) by
        unfold S at h; linarith,
      ← max_add_add_left, add_sub_cancel, add_zero]
    cases k with
    | zero => simp [W, value]
    | succ k => exact (W_order k ha (by positivity) hc hd).1
  rw [← hSk (a + 1) b c d (by positivity) hb hc hd]
  simp only [S, W, R]
  rw [hv, show 1 - a / (a + b) = b / (a + b) by field_simp; ring]
  ring

private lemma S_symm (n : ℕ) :
    ∀ a b c d : ℝ, 0 < a → 0 < b → 0 < c → 0 < d → S n a b c d = S n c d a b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 =>
      intro a b c d _ _ _ _
      simp [S, W, R, value]
    | m + 2 =>
      intro a b c d ha hb hc hd
      have hSm := ih m (by omega)
      have hSm1 := ih (m + 1) (by omega)
      simp (disch := positivity) only [S_step (m + 1) hSm1, S_step m hSm, W]
      rw [hSm (a + 1) b (c + 1) d (by positivity) hb (by positivity) hd,
        swap_value m c (d + 1) a (b + 1)]
      field_simp
      ring

end BerryRunProof

theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R3_H2_R2.H1 := by
  refine ⟨BerryRunProof.R, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl,
    fun N a b c d ha hb hc hd => ?_,
    fun N a b c d ha hb hc hd => ((BerryRunProof.R_props N).2 a b c d ha hb hc hd).2⟩
  have hsym := BerryRunProof.S_symm (N + 1) a b c d ha hb hc hd
  unfold BerryRunProof.S at hsym
  rw [← (BerryRunProof.W_order N ha hb hc hd).2]
  constructor <;> intro h <;> linarith
