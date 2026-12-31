import OMAStatements.S_mo_483584

-- Based on the proof by @IvanWest33. Test one critical ray per range,
-- then cover the octant by intervals with a single tree on each.
open OMA.S_mo_483584

private lemma lower {R r : ℝ} (H : blocked R r)
    (u k m : ℤ) (hk : 0 < k) (hu : 0 ≤ u) (huk : u ≤ k)
    (test : ∀ a b : ℕ, tree a b → (a:ℝ)^2 + (b:ℝ)^2 ≤ R^2 →
      m ≤ (u * a - k * b)^2) :
    (m : ℝ) ≤ r^2 * ((k:ℝ)^2 + (u:ℝ)^2) := by
  have h : 0 < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨a,b,ht,hn,hd⟩ := H (u/k) (by positivity)
    ((div_le_one h).2 (by exact_mod_cast huk))
  have e : (m:ℝ) ≤ ((u:ℝ)*a - k*b)^2 := by exact_mod_cast test a b ht hn
  field_simp at hd
  linarith

private lemma small {R : ℝ} (N : ℕ) (hn : R^2 < N) (hN : N ≤ 121)
    (u k m : ℤ) (h : ∀ a : ℕ, a < 11 → ∀ b : ℕ, b < 11 →
      tree a b → a^2 + b^2 < N → m ≤ (u*a - k*b)^2)
    (a b : ℕ) (ht : tree a b) (ha : (a:ℝ)^2 + (b:ℝ)^2 ≤ R^2) :
    m ≤ (u*a - k*b)^2 := by
  have e : a^2 + b^2 < N := by exact_mod_cast ha.trans_lt hn
  exact h a (by nlinarith) b (by nlinarith) ht e

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_483584.main := by
  intro R r _ _
  constructor
  · intro H
    obtain ⟨a,b,⟨_,ht⟩,hn,_⟩ := H 0 le_rfl zero_le_one
    have ht' : 2 ≤ a^2+b^2 := by
      rcases ht with h | ⟨_,h,_⟩
      · exact h.two_le
      · nlinarith [h.two_le]
    refine ⟨le_trans (by exact_mod_cast ht') hn, ?_⟩
    unfold criticalSq
    split_ifs with h i j k
    · have e := lower H 0 1 1 (by decide) (by decide) (by decide)
        (small 9 (by norm_num; exact h) (by decide) _ _ _ (by unfold tree; decide +kernel))
      push_cast at e
      linarith
    · have e := lower H 1 5 9 (by decide) (by decide) (by decide)
        (small 17 (by norm_num; exact i) (by decide) _ _ _ (by unfold tree; decide +kernel))
      push_cast at e
      linarith
    · have e := lower H 1 7 9 (by decide) (by decide) (by decide)
        (small 37 (by norm_num; exact j) (by decide) _ _ _ (by unfold tree; decide +kernel))
      push_cast at e
      linarith
    · have e := lower H 1 9 9 (by decide) (by decide) (by decide)
        (small 101 (by norm_num; exact k) (by decide) _ _ _ (by unfold tree; decide +kernel))
      push_cast at e
      linarith
    · have e := lower H 1 3 1 (by decide) (by decide) (by decide) (by
        rintro a b ⟨_,ht⟩ _
        by_contra! h
        have : a = 3*b := by
          have : (a:ℤ) - 3*b = 0 := by
            rcases lt_trichotomy ((a:ℤ)-3*b) 0 with g|g|g <;> nlinarith
          omega
        subst a
        rcases ht with hp|⟨rfl,hp,_⟩
        · have hd : 2 ∣ (3*b)^2+b^2 := ⟨5*b^2, by ring⟩
          have := hp.eq_one_or_self_of_dvd 2 hd
          have : (3*b)^2+b^2 = 10*b^2 := by ring
          omega
        · exact Nat.not_prime_zero hp)
      push_cast at e
      linarith
  · rintro ⟨h,hc⟩ t hl hr
    have splitAt {P : Prop} (x : ℝ) (l : t ≤ x → P) (u : x ≤ t → P) : P :=
      (le_total t x).elim l u
    have cover (a b : ℕ) {l u c : ℝ} (hc : c ≤ r^2) (hl : l ≤ t) (hr : t ≤ u)
        (ht : tree a b) (hs : (a:ℝ)^2+(b:ℝ)^2 ≤ R^2)
        (hd : 0 ≤ (t-l)*(u-t) → ((a:ℝ)*t-b)^2 ≤ c*(1+t^2)) :
        ∃ a b : ℕ, tree a b ∧ (a:ℝ)^2+(b:ℝ)^2 ≤ R^2 ∧ ((a:ℝ)*t-b)^2 ≤ r^2*(1+t^2) :=
      ⟨a,b,ht,hs,(hd (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr))).trans
        (mul_le_mul_of_nonneg_right hc (by positivity))⟩
    unfold criticalSq at hc
    split_ifs at hc with h9 h17 h37 h101
    · refine cover 1 1 hc hl hr ?_ ?_ ?_
      all_goals first | (unfold tree; decide) | (intro g; push_cast; nlinarith) | (norm_num; linarith)
    · refine splitAt (1/5) (fun h => cover 3 0 hc hl h ?_ ?_ ?_) (fun hl =>
        splitAt (1/2) (fun h => cover 2 1 hc hl h ?_ ?_ ?_) (fun hl =>
        cover 1 1 hc hl hr ?_ ?_ ?_))
      all_goals first | (unfold tree; decide) | (intro g; push_cast; nlinarith) | (norm_num; linarith)
    · refine splitAt (1/7) (fun h => cover 3 0 hc hl h ?_ ?_ ?_) (fun hl =>
        splitAt (3/10) (fun h => cover 4 1 hc hl h ?_ ?_ ?_) (fun hl =>
        splitAt (3/5) (fun h => cover 2 1 hc hl h ?_ ?_ ?_) (fun hl =>
        cover 1 1 hc hl hr ?_ ?_ ?_)))
      all_goals first | (unfold tree; decide) | (intro g; push_cast; nlinarith) | (norm_num; linarith)
    · refine splitAt (1/9) (fun h => cover 3 0 hc hl h ?_ ?_ ?_) (fun hl =>
        splitAt (1/5) (fun h => cover 6 1 hc hl h ?_ ?_ ?_) (fun hl =>
        splitAt (1/3) (fun h => cover 4 1 hc hl h ?_ ?_ ?_) (fun hl =>
        splitAt (7/10) (fun h => cover 2 1 hc hl h ?_ ?_ ?_) (fun hl =>
        cover 1 1 hc hl hr ?_ ?_ ?_))))
      all_goals first | (unfold tree; decide) | (intro g; push_cast; nlinarith) | (norm_num; linarith)
    · refine splitAt (1/10) (fun h => cover 3 0 hc hl h ?_ ?_ ?_) (fun hl =>
        splitAt (1/8) (fun h => cover 10 1 hc hl h ?_ ?_ ?_) (fun hl =>
        splitAt (1/5) (fun h => cover 6 1 hc hl h ?_ ?_ ?_) (fun hl =>
        splitAt (1/3) (fun h => cover 4 1 hc hl h ?_ ?_ ?_) (fun hl =>
        splitAt (2/3) (fun h => cover 2 1 hc hl h ?_ ?_ ?_) (fun hl =>
        cover 1 1 hc hl hr ?_ ?_ ?_)))))
      all_goals first | (unfold tree; decide) | (intro g; push_cast; nlinarith) | (norm_num; linarith)
