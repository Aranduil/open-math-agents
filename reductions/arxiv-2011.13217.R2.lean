import OMAStatements.S_arxiv_2011_13217

-- Reduction arxiv-2011.13217.R2. Credit @PythonProgrammer77.
-- Fixed-density tests suffice. Separate the giant-component regime from
-- convergence of the median and sharpness of the window elsewhere.

namespace OMA.R_arxiv_2011_13217_R2

open Filter Topology Finset OMA.S_arxiv_2011_13217
open scoped Classical

private lemma game_mono {n : ℕ} {E F : Finset (Finset (Fin n))} (h : E ⊆ F)
    (m b t : ℕ) (U V : Finset (Fin n)) :
    makerWins E m b t U V → makerWins F m b t U V := by
  induction t generalizing U V with
  | zero =>
    simp only [makerWins]
    rintro ⟨e, he, hv⟩
    exact ⟨e, h he, hv⟩
  | succ t ih =>
    simp only [makerWins]
    rintro ⟨M, hM, hc, H⟩
    exact ⟨M, hM, hc, fun B hB hb => ih _ _ (H B hB hb)⟩

private lemma expose {α : Type} {S : Finset α} {a : α} (ha : a ∉ S)
    (p : ℝ) (f : Finset α → ℝ) :
    (∑ U ∈ (insert a S : Finset α).powerset,
      p ^ U.card * (1-p) ^ ((insert a S : Finset α).card - U.card) * f U) =
    (1-p) * (∑ U ∈ S.powerset, p ^ U.card * (1-p) ^ (S.card - U.card) * f U) +
    p * (∑ U ∈ S.powerset, p ^ U.card * (1-p) ^ (S.card - U.card) * f (insert a U)) := by
  rw [sum_powerset_insert ha, mul_sum, mul_sum, card_insert_of_notMem ha]
  congr 1
  · apply sum_congr rfl
    intro U hU
    have h := card_le_card (mem_powerset.mp hU)
    rw [show S.card+1-U.card=S.card-U.card+1 by omega, pow_succ]
    ring
  · apply sum_congr rfl
    intro U hU
    have h : a ∉ U := fun h => ha (mem_powerset.mp hU h)
    rw [card_insert_of_notMem h, Nat.add_sub_add_right, pow_succ]
    ring

private lemma increasing {α : Type} (S : Finset α) {p q : ℝ}
    (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
    (f : Finset α → ℝ) (hf : Monotone f) :
    (∑ U ∈ S.powerset, p ^ U.card * (1-p) ^ (S.card - U.card) * f U) ≤
    (∑ U ∈ S.powerset, q ^ U.card * (1-q) ^ (S.card - U.card) * f U) := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a S ha ih =>
    rw [expose ha, expose ha]
    have hpa := ih f hf
    have hpb := ih (fun U => f (insert a U))
      (fun _ _ h => hf (insert_subset_insert a h))
    have hc : (∑ U ∈ S.powerset, q ^ U.card * (1-q) ^ (S.card - U.card) * f U) ≤
        (∑ U ∈ S.powerset, q ^ U.card * (1-q) ^ (S.card - U.card) * f (insert a U)) := by
      apply sum_le_sum
      intro U _
      have := hp.trans hpq
      have := sub_nonneg.mpr hq
      exact mul_le_mul_of_nonneg_left (hf (subset_insert a U)) (by positivity)
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hpa (by linarith : 0 ≤ 1-p))
      (mul_le_mul_of_nonneg_left hpb hp)) ?_
    nlinarith [mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hc)]

private lemma game_prob (n s m b : ℕ) {p q : ℝ}
    (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) :
    0 ≤ winProbability n s m b p ∧ winProbability n s m b p ≤ winProbability n s m b q ∧
    winProbability n s m b q ≤ 1 := by
  classical
  let S := (univ : Finset (Fin n)).powersetCard s
  let W := fun E : Finset (Finset (Fin n)) => makerWins E m b n univ ∅
  let f := fun E => if W E then (1 : ℝ) else 0
  have hf : Monotone f := by
    intro E F h
    by_cases hw : W E
    · have hw' : W F := game_mono h _ _ _ _ _ hw
      simp [f,hw,hw']
    · by_cases hF : W F <;> simp [f,hw,hF]
  have eqn (r : ℝ) : winProbability n s m b r =
      ∑ U ∈ S.powerset, r ^ U.card * (1-r) ^ (S.card - U.card) * f U := by
    change (∑ U ∈ S.powerset.filter W, _) = _
    rw [sum_filter]
    simp [f, W, S, mul_ite]
  rw [eqn, eqn]
  have hq0 := hp.trans hpq
  have hq1 := sub_nonneg.mpr hq
  have hp1 := sub_nonneg.mpr (hpq.trans hq)
  refine ⟨sum_nonneg fun U _ => mul_nonneg (by positivity) (by by_cases h : W U <;> simp [f,h]),
    increasing S hp hq hpq f hf, ?_⟩
  have all : (∑ U ∈ S.powerset, q ^ U.card * (1-q) ^ (S.card - U.card)) = 1 := by
    have e := prod_add (fun _ : Finset (Fin n) => q) (fun _ => 1-q) S
    simp only [show q + (1-q) = 1 by ring, prod_const_one, prod_const] at e
    refine Eq.trans ?_ e.symm
    apply sum_congr rfl
    intro U h
    rw [card_sdiff_of_subset (mem_powerset.mp h)]
  refine le_trans ?_ all.le
  apply sum_le_sum
  intro U _
  unfold f
  split
  · simp
  · rw [mul_zero]
    positivity

-- This transfer also covers ε ≥ C. The lower comparison is always taken
-- at a strictly positive density and small n do not affect the limits.
private lemma transfer (m b s : ℕ) (hs : 2 ≤ s) (C : ℝ) (hC : 0 < C)
    (below : ∀ x : ℝ, 0 < x → x < C →
      Tendsto (fun n : ℕ => winProbability n s m b (x / (n : ℝ) ^ (s-1))) atTop (𝓝 0))
    (above : ∀ x : ℝ, C < x →
      Tendsto (fun n : ℕ => winProbability n s m b (x / (n : ℝ) ^ (s-1))) atTop (𝓝 1))
    (ε : ℝ) (hε : 0 < ε) (p : ℕ → ℝ) (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) :
    ((∀ᶠ n : ℕ in atTop, p n ≤ (C-ε) / (n : ℝ) ^ (s-1)) →
      Tendsto (fun n => winProbability n s m b (p n)) atTop (𝓝 0)) ∧
    ((∀ᶠ n : ℕ in atTop, (C+ε) / (n : ℝ) ^ (s-1) ≤ p n) →
      Tendsto (fun n => winProbability n s m b (p n)) atTop (𝓝 1)) := by
  constructor
  · intro h
    let x := max (C/2) (C-ε)
    have hx : 0 < x := lt_of_lt_of_le (by linarith : 0 < C/2) (le_max_left _ _)
    have hc : x < C := max_lt (by linarith) (by linarith)
    have hn : Tendsto (fun n : ℕ => x / (n : ℝ) ^ (s-1)) atTop (𝓝 0) :=
      ((tendsto_pow_atTop (by omega : s-1 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop x
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (below x hx hc)
    · exact Eventually.of_forall fun n => (game_prob n s m b (hp n).1 (hp n).2 le_rfl).1
    · filter_upwards [h, hn.eventually (ge_mem_nhds zero_lt_one)] with n hpn hxn
      exact (game_prob n s m b (hp n).1 hxn (hpn.trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))).2.1
  · intro h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (above (C+ε) (by linarith)) tendsto_const_nhds
    · filter_upwards [h] with n hpn
      exact (game_prob n s m b (by positivity) (hp n).2 hpn).2.1
    · exact Eventually.of_forall fun n => (game_prob n s m b (hp n).1 (hp n).2 le_rfl).2.2

-- The giant-component constant. The two limits are the fixed-parameter
-- consequence of the path game and incidence-core estimates.
def H1 : Prop :=
  ∀ m b : ℕ, 0 < m → m ≤ b → b < 2*m →
    let F := fun (x : ℝ) (n : ℕ) => winProbability n (m+2) m b (x / (n : ℝ) ^ (m+2-1))
    (∀ x : ℝ, 0 < x → x < (Nat.factorial m : ℝ) → Tendsto (F x) atTop (𝓝 0)) ∧
      (∀ x : ℝ, (Nat.factorial m : ℝ) < x → Tendsto (F x) atTop (𝓝 1))

-- Residual median location only.
def H2 : Prop :=
  ∀ m b s : ℕ, 0 < m → m ≤ b → m+2 ≤ s → (m+2 < s ∨ 2*m ≤ b) →
    let F := fun (x : ℝ) (n : ℕ) => winProbability n s m b (x / (n : ℝ) ^ (s-1))
    ∃ C : ℝ, 0 < C ∧
      (∀ x : ℝ, 0 < x → x < C → ∀ᶠ n in atTop, F x n ≤ 1/2) ∧
      (∀ x : ℝ, C < x → ∀ᶠ n in atTop, 1/2 ≤ F x n)

-- Residual sharpness in a common board size, with no location parameter.
def H3 : Prop :=
  ∀ m b s : ℕ, 0 < m → m ≤ b → m+2 ≤ s → (m+2 < s ∨ 2*m ≤ b) →
    let F := fun (x : ℝ) (n : ℕ) => winProbability n s m b (x / (n : ℝ) ^ (s-1))
    ∀ x y : ℝ, 0 < x → x < y →
      Tendsto (fun n => min (F x n) (1 - F y n)) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2011_13217.main := by
  intro h1 h2 h3 m b s hm hb hs
  by_cases caseR : m+2 < s ∨ 2*m ≤ b
  · obtain ⟨C,hC,low,high⟩ := h2 m b s hm hb hs caseR
    have narrow := h3 m b s hm hb hs caseR
    refine ⟨C,hC,transfer m b s (by omega) C hC ?_ ?_⟩
    · intro x hx hxc
      obtain ⟨y,hxy,hyc⟩ := exists_between hxc
      have h := narrow x y hx hxy
      apply h.congr'
      filter_upwards [low y (hx.trans hxy) hyc, h.eventually (gt_mem_nhds
        (by norm_num : (0 : ℝ) < 1/2))] with n hl hn
      apply min_eq_left
      exact (lt_or_ge _ _).elim le_of_lt (fun hh => by
        simp only [min_eq_right hh] at hn
        linarith)
    · intro y hcy
      obtain ⟨x,hcx,hxy⟩ := exists_between hcy
      have h := narrow x y (hC.trans hcx) hxy
      have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
      rw [sub_zero] at h'
      apply h'.congr'
      filter_upwards [high x hcx, h.eventually (gt_mem_nhds
        (by norm_num : (0 : ℝ) < 1/2))] with n hl hn
      simp only [min_lt_iff] at hn
      have hle := hn.resolve_left (not_lt.mpr hl)
      rw [min_eq_right (hle.le.trans hl), sub_sub_cancel]
  · have es : s = m+2 := by omega
    subst s
    obtain ⟨low,high⟩ := h1 m b hm hb (by omega)
    have hc : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
    exact ⟨_,hc,transfer m b (m+2) (by omega) _ hc low high⟩

end OMA.R_arxiv_2011_13217_R2
