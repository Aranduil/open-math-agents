import OMAReductions.R_mse_4815847_R2_H2_R1_H2_R1_H2_R1

-- Credit: @yi908478-oss
-- Adapted from @mattdax's proof for slopes in (1,2] (PR 373009).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373009
-- See also the reduction in PR 315009 and the checkTree lemma from PR 249422.
-- Source: https://math.stackexchange.com/questions/4815847

/-!
# Excluding steep equal cuts of Pascal's triangle for rows 307 through 612

For d the floor of the slope, adjacent prefix widths differ by d or d+1
when moving backwards, truncated at zero. We test a relaxation in which
the choice may be made independently at each row.

The last two widths m, p suffice to determine at most two possible values
of d. We use a monotone frontier to enumerate their feasible pairs, then
descend with that fixed d. During a multi-column jump we discard a branch
as soon as twice the current prefix sum is below the residual target.
All transitions and cutoffs are justified before using the finite table.
-/

namespace SteepPascal

open Finset OMA.S_mse_4815847 OMA.R_mse_4815847_R2

private def reject (d : ℕ) : ℕ → ℕ → ℕ → Bool → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, t => t != 0
  | m+1, r, skip, pair, c, w, t =>
    if 2*w < t then true else
    let prev := c*(m+1)/(r-m)
    if 0 < skip then reject d m r (skip-1) pair prev (w-c) t
    else
      (!pair || reject d m r 0 false prev (w-c) t) &&
      (if t < w then true else
       if m+1 ≤ d then t != w else
       let u := c*(m+1)/r
       reject d m (r-1) (d-1) true u ((w+u-c-1)/2) (t-w))

private def branches (r m t : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => t != 0
  | p+1, u, v =>
    if 2*v < t then true else
    let j := m-(p+1)
    (decide (j < 2) || reject j (p+1) r 0 false u v t) &&
    (decide (j < 3) || reject (j-1) (p+1) r 0 false u v t) &&
    branches r m t p (u*(p+1)/(r-p)) (v-u)

private def frontier (N t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, m, p, c, w, u, v =>
    if N-2 ≤ m then true else
    if t < w+v then
      if p = 0 then true else
      frontier N t fuel m (p-1) c w (u*p/(N-p)) (v-u)
    else
      (decide (m < N/2) || branches (N-1) m (t-w) p u v) &&
      let c' := c*(N-m)/(m+1)
      frontier N t fuel (m+1) p c' (w+c') u v

private def test (N : ℕ) : Bool :=
  frontier N (2^N-N-1) (N+N) 0 (N-1) 1 0 1 (2^(N-1)-1)

private def Drops (f : ℕ → ℕ) (d N : ℕ) : Prop :=
  ∀ r < N, f r = f (r+1)-d ∨ f r = f (r+1)-(d+1)

private theorem geometry (N d : ℕ) (hN : 5 ≤ N) (hd : 2 ≤ d) (a b c : ℝ) (hb : b < 0)
    (h1 : 0 ≤ a + d*b) (h2 : a + (d+1:ℝ)*b ≤ 0) (hp : 0 < side a b c (N,N/2))
    (hn : side a b c (N,N-2) < 0) :
    ∃ f : ℕ → ℕ, N/2 ≤ f N ∧ f N < N-2 ∧ (∀ r : ℕ, f r ≤ r) ∧
      (Drops f d N) ∧
      (∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), Nat.choose p.1 p.2) =
        ∑ r ∈ range (N+1), ∑ k ∈ Icc 1 (f r), Nat.choose r k := by
  let s (r : ℕ) := (Ioo 0 r).filter fun k => 0 < side a b c (r,k)
  let f (r : ℕ) := (s r).sup id
  have rowCut (r k : ℕ) :
      (0 < k ∧ k < r) ∧ 0 < side a b c (r,k) ↔ 0 < k ∧ k ≤ f r := by
    constructor
    · intro h
      have hk : k ∈ s r := mem_filter.mpr ⟨mem_Ioo.mpr h.1, h.2⟩
      exact ⟨h.1.1, Finset.le_sup (f := id) hk⟩
    · rintro ⟨hk, hle⟩
      obtain ⟨j, hj, hkj⟩ := (Finset.le_sup_iff (s := s r) (f := id)
        (show (⊥ : ℕ) < k from hk)).mp hle
      change k ≤ j at hkj
      obtain ⟨hj', hs⟩ := mem_filter.mp hj
      refine ⟨⟨hk, hkj.trans_lt (mem_Ioo.mp hj').2⟩, ?_⟩
      have hmul : b * (j : ℝ) ≤ b * k :=
        mul_le_mul_of_nonpos_left (by exact_mod_cast hkj) hb.le
      simp only [side] at hs ⊢
      linarith only [hmul, hs]
  refine ⟨f, ((rowCut N (N/2)).mp ⟨by omega, hp⟩).2, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    exact (not_lt.mpr hn.le) ((rowCut N (N-2)).mpr ⟨by omega, h⟩).2
  · intro r
    exact Finset.sup_le_iff.mpr fun k hk => (mem_Ioo.mp (mem_filter.mp hk).1).2.le
  · intro r hrN
    have hforward : f r ≤ f (r+1)-d := by
      by_cases hr : 0 < f r
      · have hs := ((rowCut r (f r)).mpr ⟨hr, le_rfl⟩).2
        have hnext : 0 < side a b c (r+1, f r+d) := by
          simp only [side, Nat.cast_add, Nat.cast_one] at hs ⊢
          linarith only [hs, h1]
        have hslope : 0 < a+b := by
          have hdb : (d : ℝ) ≥ 2 := by exact_mod_cast hd
          nlinarith only [h1,hdb,hb]
        have hcol : f r + d < r + 1 := by
          by_contra! bad
          have hh : ((r : ℝ)+1) ≤ (f r : ℝ)+d := by exact_mod_cast bad
          have hN' : (r : ℝ)+1 ≤ N := by exact_mod_cast (show r+1 ≤ N by omega)
          have hb' := mul_le_mul_of_nonpos_left hh hb.le
          have ha' := mul_le_mul_of_nonneg_left hN' hslope.le
          simp only [side, Nat.cast_add, Nat.cast_one] at hnext hn
          rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat] at hn
          linarith only [hnext, hn, hb', ha', hb]
        have := ((rowCut (r+1) (f r+d)).mp ⟨by omega, hnext⟩).2
        omega
      · omega
    have hbackward : f (r+1)-(d+1) ≤ f r := by
      by_cases hr : d+1 < f (r+1)
      · let k := f (r+1)-(d+1)
        obtain ⟨⟨_, hlt⟩, hs⟩ := (rowCut (r+1) (k+(d+1))).mpr ⟨by omega, by omega⟩
        have hprev : 0 < side a b c (r,k) := by
          simp only [side, Nat.cast_add, Nat.cast_one] at hs ⊢
          linarith only [hs, h2]
        exact ((rowCut r k).mp ⟨by omega, hprev⟩).2
      · omega
    omega
  · rw [sum_filter, sum_entries_rows]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [mem_filter, mem_Ioo, mem_Icc]
    exact rowCut r k


private def pref (r m : ℕ) : ℕ := ∑ i ∈ Icc 1 m, r.choose i

private lemma pref_zero (r : ℕ) : pref r 0 = 0 := by simp [pref]

private lemma pref_inc (r k : ℕ) : pref r (k+1) = pref r k + r.choose (k+1) :=
  by unfold pref; rw [Finset.sum_Icc_succ_top (by omega)]

private lemma pref_pascal (r k : ℕ) :
    pref (r+1) (k+1) = pref r k + pref r (k+1) + 1 := by
  induction k with
  | zero =>
    rw [pref_inc, pref_zero, pref_zero, pref_inc, pref_zero, Nat.choose_succ_succ',
      Nat.choose_zero_right]
    omega
  | succ k ih =>
    rw [pref_inc (r+1) (k+1), ih, Nat.choose_succ_succ' r (k+1), pref_inc r (k+1)]
    have := pref_inc r k
    omega

private lemma pref_prev (r m : ℕ) (hm : 0 < m) :
    2 * pref r (m-1) ≤ pref (r+1) m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_sub_one, pref_pascal, pref_inc]
  omega

private def mass (f : ℕ → ℕ) (r : ℕ) := ∑ j ∈ range (r+1), pref j (f j)
private lemma mass_succ (f : ℕ → ℕ) (r : ℕ) :
    mass f (r+1) = mass f r + pref (r+1) (f (r+1)) := sum_range_succ _ _

private lemma mass_le (f : ℕ → ℕ)
    {d N : ℕ} (hd : 2 ≤ d) (hs : Drops f d N) (r : ℕ) (hr : r ≤ N) :
    mass f r ≤ 2 * pref r (f r) := by
  induction r with
  | zero => simp [mass]; omega
  | succ r ih =>
    rw [mass_succ]
    have hm : f r ≤ f (r+1) - 1 := by have := hs r (by omega); omega
    have lower := ih (by omega)
    have h : pref r (f r) ≤ pref r (f (r+1)-1) :=
      sum_le_sum_of_subset (Icc_subset_Icc le_rfl hm)
    by_cases h0 : f (r+1) = 0
    · rw [h0] at h ⊢
      simp only [Nat.zero_sub, pref_zero] at h ⊢
      omega
    · have := pref_prev r (f (r+1)) (by omega)
      omega

-- The two predecessor widths use adjacent entries in the previous row.
private lemma backwards (r k : ℕ) (hk : k+2 ≤ r+1) :
    let c := (r+1).choose (k+2)
    let w := pref (r+1) (k+2)
    let u := c*(k+2)/(r+1)
    let v := (w+u-c-1)/2
    u = r.choose (k+1) ∧ v = pref r (k+1) ∧
    u*(k+1)/(r+2-(k+2)) = r.choose k ∧ v-u = pref r k := by
  dsimp only
  have hu : (r+1).choose (k+2) * (k+2) / (r+1) = r.choose (k+1) := by
    rw [← Nat.add_one_mul_choose_eq, Nat.mul_div_cancel_left _ (by omega)]
  rw [hu]
  have hv : (pref (r+1) (k+2) + r.choose (k+1) - (r+1).choose (k+2) - 1) / 2 =
      pref r (k+1) := by
    rw [pref_pascal r (k+1), Nat.choose_succ_succ' r (k+1), pref_inc r (k+1)]
    omega
  rw [hv]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [Nat.choose_succ_right_eq, show r+2-(k+2) = r-k by omega,
      Nat.mul_div_cancel _ (by omega)]
  · rw [pref_inc, Nat.add_sub_cancel]

private lemma forward (r m : ℕ) :
    r.choose m * (r-m) / (m+1) = r.choose (m+1) := by
  rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]

private lemma pred_step {r m : ℕ} (h : m+1 ≤ r) :
    r.choose (m+1)*(m+1)/(r-m) = r.choose m ∧ pref r (m+1) - r.choose (m+1) = pref r m := by
  constructor
  · rw [Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
  · rw [pref_inc, Nat.add_sub_cancel]

private lemma pref_mono {r i j : ℕ} (h : i ≤ j) : pref r i ≤ pref r j :=
  sum_le_sum_of_subset (Icc_subset_Icc le_rfl h)

private lemma pref_end (r : ℕ) : pref r r = 2^r-1 := by
  have hset : range (r+1) = insert 0 (Icc 1 r) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have h := Nat.sum_range_choose r
  rw [hset, sum_insert (by simp), Nat.choose_zero_right] at h
  unfold pref
  omega

/-- The cursor may be above the actual prefix. After skipping the specified columns,
an optional last decrement accounts for the fractional part of the slope. -/
private theorem survives {f : ℕ → ℕ} {N d : ℕ} (hd : 2 ≤ d) (hs : Drops f d N)
    (m r skip : ℕ) (pair : Bool) (hr : r ≤ N) (hm : m ≤ r)
    (hw : f r = m-skip ∨ pair = true ∧ f r = m-skip-1) :
    reject d m r skip pair (r.choose m) (pref r m) (mass f r) = true → False := by
  induction m generalizing r skip pair with
  | zero =>
    have hf : f r = 0 := by omega
    have h := mass_le f hd hs r hr
    rw [hf, pref_zero] at h
    rw [reject, bne_iff_ne]
    omega
  | succ m ih =>
    intro ht
    have h0 := mass_le f hd hs r hr
    have hm' : f r ≤ m+1 := by omega
    have b := pref_mono (r := r) hm'
    have hfar : ¬ 2*pref r (m+1) < mass f r := by omega
    obtain ⟨hc,hp⟩ := pred_step hm
    rw [reject, if_neg hfar] at ht
    dsimp only at ht
    by_cases sk : 0 < skip
    · rw [if_pos sk, hc, hp] at ht
      exact ih r (skip-1) pair hr (by omega)
        (hw.imp (fun h => by omega) (fun h => ⟨h.1,by omega⟩)) ht
    have ez : skip = 0 := by omega
    rw [if_neg sk, Bool.and_eq_true] at ht
    rcases hw with hm1 | ⟨hpair,hm0⟩
    · have he : f r = m+1 := by omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have step := hs j hr
      have hj := mass_le f hd hs j (by omega)
      have total := mass_succ f j
      rw [he] at step total
      have a := ht.2
      rw [if_neg (by omega : ¬ mass f (j+1) < pref (j+1) (m+1))] at a
      by_cases small : m+1 ≤ d
      · have emp : f j = 0 := by omega
        rw [emp, pref_zero] at hj
        rw [if_pos small, bne_iff_ne] at a
        apply a
        exact total.trans (by rw [show mass f j = 0 by omega, Nat.zero_add])
      rw [if_neg small] at a
      have low : mass f (j+1) - pref (j+1) (m+1) = mass f j := by omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      obtain ⟨hu,hv,_⟩ := backwards j k hm
      simp only [Nat.succ_eq_add_one] at a
      simp only [Nat.succ_eq_add_one] at low
      rw [low, Nat.add_sub_cancel, hv, hu] at a
      refine ih j (d-1) true (by omega) (by omega) ?_ a
      rcases step with h|h
      · exact Or.inl (by omega)
      · exact Or.inr ⟨rfl, by omega⟩
    · have a := ht.1
      rw [hpair, Bool.not_true, Bool.false_or, hc, hp] at a
      exact ih r 0 false hr (by omega) (Or.inl (by omega)) a

/-- When the penultimate prefix is positive its difference with the
last prefix determines the only two possible integral slope bands. -/
private theorem branches_sound {f : ℕ → ℕ} {N d r m : ℕ}
    (hd : 2 ≤ d) (hs : Drops f d N) (hr : r+1 ≤ N) (hm : f (r+1) = m)
    (p : ℕ) (hle : f r ≤ p) (hp : p ≤ r) :
    branches r m (mass f r) p (r.choose p) (pref r p) = true → False := by
  have h0 := mass_le f hd hs r (by omega)
  induction p with
  | zero =>
    rw [show f r = 0 by omega, pref_zero] at h0
    rw [branches, bne_iff_ne]
    omega
  | succ p ih =>
    intro h
    have lt0 : ¬ 2 * pref r (p+1) < mass f r :=
      not_lt.mpr (h0.trans (Nat.mul_le_mul_left _ (pref_mono hle)))
    rw [branches, if_neg lt0] at h
    simp only [Bool.and_eq_true] at h
    by_cases hq : f r = p+1
    · have inv := survives hd hs (p+1) r 0 false (by omega) hp (Or.inl (by omega))
      have step := hs r hr
      rw [hm,hq] at step
      rcases step with heq|heq
      · have eq : m-(p+1) = d := by omega
        have ht := h.1.1
        rw [eq, decide_eq_false (by omega : ¬ d < 2), Bool.false_or] at ht
        exact inv ht
      · have eq : m-(p+1) = d+1 := by omega
        have ht := h.1.2
        rw [eq, decide_eq_false (by omega : ¬ d+1 < 3), Bool.false_or, Nat.add_sub_cancel] at ht
        exact inv ht
    · have ht := h.2
      obtain ⟨hc,hw⟩ := pred_step hp
      rw [hc,hw] at ht
      exact ih (by omega) (by omega) ht

private theorem frontier_sound {f : ℕ → ℕ} {N d : ℕ} (hN : 5 ≤ N)
    (hd : 2 ≤ d) (hs : Drops f d N) (hmid : N/2 ≤ f N) (hcut : f N < N-2)
    (fuel m p : ℕ) (hm : m ≤ f N) (hle : f (N-1) ≤ p) (hp : p ≤ N-1) :
    frontier N (mass f N) fuel m p (N.choose m) (pref N m)
      ((N-1).choose p) (pref (N-1) p) = true → False := by
  have prev : N-1+1 = N := by omega
  have mass_eq : mass f N = mass f (N-1) + pref N (f N) := by
    have h := mass_succ f (N-1)
    rw [prev] at h
    exact h
  have pos : pref (N-1) (f (N-1)) ≤ mass f (N-1) := by
    have h := mass_succ f (N-2)
    rw [show N-2+1 = N-1 by omega] at h
    omega
  induction fuel generalizing m p with
  | zero => simp [frontier]
  | succ fuel ih =>
    intro h
    rw [frontier, if_neg (by omega : ¬ N-2 ≤ m)] at h
    by_cases gt : mass f N < pref N m + pref (N-1) p
    · have lower : f (N-1) < p := by
        by_contra! le
        have h₁ := pref_mono (r := N) hm
        have h₂ := pref_mono (r := N-1) le
        omega
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      obtain ⟨hc,hw⟩ := pred_step hp
      rw [if_pos gt, if_neg (by omega : ¬ k+1 = 0), Nat.succ_eq_add_one, Nat.add_sub_cancel,
        show N-(k+1) = N-1-k by omega, hc, hw] at h
      exact ih _ k hm (by omega) (by omega) h
    · rw [if_neg gt, Bool.and_eq_true] at h
      by_cases eq : m = f N
      · subst m
        have h' := h.1
        have sub : mass f N - pref N (f N) = mass f (N-1) := by omega
        rw [decide_eq_false (not_lt.mpr hmid), Bool.false_or, sub] at h'
        exact branches_sound hd hs (le_of_eq prev) (congrArg f prev) p hle hp h'
      · have h' := h.2
        dsimp only at h'
        rw [forward, ← pref_inc] at h'
        exact ih (m+1) p (by omega) hle hp h'

private theorem no_balance (N : ℕ) (hN : 5 ≤ N) (hcheck : test N = true) (a b c : ℝ)
    (hb : b < 0) (h1 : 0 < a+2*b)
    (hv : ∀ p ∈ entries N, side a b c p ≠ 0)
    (hp : 0 < side a b c (N,N/2)) (hn : side a b c (N,N-2) < 0)
    (heq : ∑ p ∈ (entries N).filter (fun p => 0 < side a b c p), p.1.choose p.2 =
      ∑ p ∈ (entries N).filter (fun p => side a b c p < 0), p.1.choose p.2) : False := by
  have hn' : 0 < -b := by linarith
  have slope : 2 < a / (-b) := (lt_div_iff₀ hn').mpr (by linarith)
  let d : ℕ := ⌊a / (-b)⌋₊
  have hd : 2 ≤ d := Nat.le_floor (by push_cast; exact slope.le)
  have hl : 0 ≤ a + d*b := by
    have h : (d : ℝ) ≤ a / (-b) := Nat.floor_le (by linarith)
    linarith only [(le_div_iff₀ hn').mp h]
  have hu : a + (d+1:ℝ)*b ≤ 0 := by
    have h : a / (-b) < (d : ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [(div_lt_iff₀ hn').mp h]
  obtain ⟨f,hmid,hcut,hf,hs,hw⟩ := geometry N d hN hd a b c hb hl hu hp hn
  have he := OMA.R_mse_4815847_R2_H2_R1.eq_half_of_balanced hv heq
  rw [hw] at he
  change mass f N + N + 1 = 2^N at he
  apply frontier_sound hN hd hs hmid hcut (N+N) 0 (N-1) (Nat.zero_le _) (hf _) le_rfl
  rw [pref_zero, Nat.choose_zero_right, Nat.choose_self, pref_end,
    show mass f N = 2^N-N-1 by omega]
  exact hcheck

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249422 (via LTS Wiki)
-- Credit: @NickPlaysCrypto for checkTree and its soundness proof.
private def checkTree (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, i => checkTree f d i && checkTree f d (i + 2 ^ d)

private theorem checkTree_merge (f : ℕ → Bool) (d i : ℕ)
    (h1 : checkTree f d i = true) (h2 : checkTree f d (i + 2 ^ d) = true) :
    checkTree f (d + 1) i = true := by
  unfold checkTree
  rw [h1, h2]
  rfl

private theorem checkTree_sound (f : ℕ → Bool) (d i : ℕ) (h : checkTree f d i = true) :
    ∀ t, i ≤ t → t < i + 2 ^ d → f t = true := by
  induction d generalizing i with
  | zero =>
    intro t h1 h2
    have : t = i := by omega
    subst this; exact h
  | succ d ih =>
    intro t h1 h2
    unfold checkTree at h
    rw [Bool.and_eq_true] at h
    by_cases hmid : t < i + 2 ^ d
    · exact ih i h.1 t h1 hmid
    · exact ih (i + 2 ^ d) h.2 t (by omega) (by rw [Nat.pow_succ] at h2; omega)


private def ok (i : ℕ) : Bool := decide (306 ≤ i) || test (i+307)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_0 : checkTree ok 3 0 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_8 : checkTree ok 3 8 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_16 : checkTree ok 3 16 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_24 : checkTree ok 3 24 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_32 : checkTree ok 3 32 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_40 : checkTree ok 3 40 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_48 : checkTree ok 3 48 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_56 : checkTree ok 3 56 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_64 : checkTree ok 3 64 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_72 : checkTree ok 3 72 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_80 : checkTree ok 3 80 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_88 : checkTree ok 3 88 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_96 : checkTree ok 3 96 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_104 : checkTree ok 3 104 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_112 : checkTree ok 3 112 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_120 : checkTree ok 3 120 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_128 : checkTree ok 3 128 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_136 : checkTree ok 3 136 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_144 : checkTree ok 3 144 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_152 : checkTree ok 3 152 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_160 : checkTree ok 3 160 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_168 : checkTree ok 3 168 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_176 : checkTree ok 3 176 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_184 : checkTree ok 3 184 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_192 : checkTree ok 3 192 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_200 : checkTree ok 3 200 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_208 : checkTree ok 3 208 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_216 : checkTree ok 3 216 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_224 : checkTree ok 3 224 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_232 : checkTree ok 3 232 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_240 : checkTree ok 3 240 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_248 : checkTree ok 3 248 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_256 : checkTree ok 3 256 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_264 : checkTree ok 3 264 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_272 : checkTree ok 3 272 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_280 : checkTree ok 3 280 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_288 : checkTree ok 3 288 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_296 : checkTree ok 3 296 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_304 : checkTree ok 3 304 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_312 : checkTree ok 3 312 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_320 : checkTree ok 3 320 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_328 : checkTree ok 3 328 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_336 : checkTree ok 3 336 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_344 : checkTree ok 3 344 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_352 : checkTree ok 3 352 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_360 : checkTree ok 3 360 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_368 : checkTree ok 3 368 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_376 : checkTree ok 3 376 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_384 : checkTree ok 3 384 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_392 : checkTree ok 3 392 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_400 : checkTree ok 3 400 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_408 : checkTree ok 3 408 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_416 : checkTree ok 3 416 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_424 : checkTree ok 3 424 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_432 : checkTree ok 3 432 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_440 : checkTree ok 3 440 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_448 : checkTree ok 3 448 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_456 : checkTree ok 3 456 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_464 : checkTree ok 3 464 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_472 : checkTree ok 3 472 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_480 : checkTree ok 3 480 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_488 : checkTree ok 3 488 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_496 : checkTree ok 3 496 = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem cert_3_504 : checkTree ok 3 504 = true :=
  by decide +kernel
private theorem cert_4_0 : checkTree ok 4 0 = true :=
  checkTree_merge ok 3 0 cert_3_0 cert_3_8
private theorem cert_4_16 : checkTree ok 4 16 = true :=
  checkTree_merge ok 3 16 cert_3_16 cert_3_24
private theorem cert_4_32 : checkTree ok 4 32 = true :=
  checkTree_merge ok 3 32 cert_3_32 cert_3_40
private theorem cert_4_48 : checkTree ok 4 48 = true :=
  checkTree_merge ok 3 48 cert_3_48 cert_3_56
private theorem cert_4_64 : checkTree ok 4 64 = true :=
  checkTree_merge ok 3 64 cert_3_64 cert_3_72
private theorem cert_4_80 : checkTree ok 4 80 = true :=
  checkTree_merge ok 3 80 cert_3_80 cert_3_88
private theorem cert_4_96 : checkTree ok 4 96 = true :=
  checkTree_merge ok 3 96 cert_3_96 cert_3_104
private theorem cert_4_112 : checkTree ok 4 112 = true :=
  checkTree_merge ok 3 112 cert_3_112 cert_3_120
private theorem cert_4_128 : checkTree ok 4 128 = true :=
  checkTree_merge ok 3 128 cert_3_128 cert_3_136
private theorem cert_4_144 : checkTree ok 4 144 = true :=
  checkTree_merge ok 3 144 cert_3_144 cert_3_152
private theorem cert_4_160 : checkTree ok 4 160 = true :=
  checkTree_merge ok 3 160 cert_3_160 cert_3_168
private theorem cert_4_176 : checkTree ok 4 176 = true :=
  checkTree_merge ok 3 176 cert_3_176 cert_3_184
private theorem cert_4_192 : checkTree ok 4 192 = true :=
  checkTree_merge ok 3 192 cert_3_192 cert_3_200
private theorem cert_4_208 : checkTree ok 4 208 = true :=
  checkTree_merge ok 3 208 cert_3_208 cert_3_216
private theorem cert_4_224 : checkTree ok 4 224 = true :=
  checkTree_merge ok 3 224 cert_3_224 cert_3_232
private theorem cert_4_240 : checkTree ok 4 240 = true :=
  checkTree_merge ok 3 240 cert_3_240 cert_3_248
private theorem cert_4_256 : checkTree ok 4 256 = true :=
  checkTree_merge ok 3 256 cert_3_256 cert_3_264
private theorem cert_4_272 : checkTree ok 4 272 = true :=
  checkTree_merge ok 3 272 cert_3_272 cert_3_280
private theorem cert_4_288 : checkTree ok 4 288 = true :=
  checkTree_merge ok 3 288 cert_3_288 cert_3_296
private theorem cert_4_304 : checkTree ok 4 304 = true :=
  checkTree_merge ok 3 304 cert_3_304 cert_3_312
private theorem cert_4_320 : checkTree ok 4 320 = true :=
  checkTree_merge ok 3 320 cert_3_320 cert_3_328
private theorem cert_4_336 : checkTree ok 4 336 = true :=
  checkTree_merge ok 3 336 cert_3_336 cert_3_344
private theorem cert_4_352 : checkTree ok 4 352 = true :=
  checkTree_merge ok 3 352 cert_3_352 cert_3_360
private theorem cert_4_368 : checkTree ok 4 368 = true :=
  checkTree_merge ok 3 368 cert_3_368 cert_3_376
private theorem cert_4_384 : checkTree ok 4 384 = true :=
  checkTree_merge ok 3 384 cert_3_384 cert_3_392
private theorem cert_4_400 : checkTree ok 4 400 = true :=
  checkTree_merge ok 3 400 cert_3_400 cert_3_408
private theorem cert_4_416 : checkTree ok 4 416 = true :=
  checkTree_merge ok 3 416 cert_3_416 cert_3_424
private theorem cert_4_432 : checkTree ok 4 432 = true :=
  checkTree_merge ok 3 432 cert_3_432 cert_3_440
private theorem cert_4_448 : checkTree ok 4 448 = true :=
  checkTree_merge ok 3 448 cert_3_448 cert_3_456
private theorem cert_4_464 : checkTree ok 4 464 = true :=
  checkTree_merge ok 3 464 cert_3_464 cert_3_472
private theorem cert_4_480 : checkTree ok 4 480 = true :=
  checkTree_merge ok 3 480 cert_3_480 cert_3_488
private theorem cert_4_496 : checkTree ok 4 496 = true :=
  checkTree_merge ok 3 496 cert_3_496 cert_3_504
private theorem cert_5_0 : checkTree ok 5 0 = true :=
  checkTree_merge ok 4 0 cert_4_0 cert_4_16
private theorem cert_5_32 : checkTree ok 5 32 = true :=
  checkTree_merge ok 4 32 cert_4_32 cert_4_48
private theorem cert_5_64 : checkTree ok 5 64 = true :=
  checkTree_merge ok 4 64 cert_4_64 cert_4_80
private theorem cert_5_96 : checkTree ok 5 96 = true :=
  checkTree_merge ok 4 96 cert_4_96 cert_4_112
private theorem cert_5_128 : checkTree ok 5 128 = true :=
  checkTree_merge ok 4 128 cert_4_128 cert_4_144
private theorem cert_5_160 : checkTree ok 5 160 = true :=
  checkTree_merge ok 4 160 cert_4_160 cert_4_176
private theorem cert_5_192 : checkTree ok 5 192 = true :=
  checkTree_merge ok 4 192 cert_4_192 cert_4_208
private theorem cert_5_224 : checkTree ok 5 224 = true :=
  checkTree_merge ok 4 224 cert_4_224 cert_4_240
private theorem cert_5_256 : checkTree ok 5 256 = true :=
  checkTree_merge ok 4 256 cert_4_256 cert_4_272
private theorem cert_5_288 : checkTree ok 5 288 = true :=
  checkTree_merge ok 4 288 cert_4_288 cert_4_304
private theorem cert_5_320 : checkTree ok 5 320 = true :=
  checkTree_merge ok 4 320 cert_4_320 cert_4_336
private theorem cert_5_352 : checkTree ok 5 352 = true :=
  checkTree_merge ok 4 352 cert_4_352 cert_4_368
private theorem cert_5_384 : checkTree ok 5 384 = true :=
  checkTree_merge ok 4 384 cert_4_384 cert_4_400
private theorem cert_5_416 : checkTree ok 5 416 = true :=
  checkTree_merge ok 4 416 cert_4_416 cert_4_432
private theorem cert_5_448 : checkTree ok 5 448 = true :=
  checkTree_merge ok 4 448 cert_4_448 cert_4_464
private theorem cert_5_480 : checkTree ok 5 480 = true :=
  checkTree_merge ok 4 480 cert_4_480 cert_4_496
private theorem cert_6_0 : checkTree ok 6 0 = true :=
  checkTree_merge ok 5 0 cert_5_0 cert_5_32
private theorem cert_6_64 : checkTree ok 6 64 = true :=
  checkTree_merge ok 5 64 cert_5_64 cert_5_96
private theorem cert_6_128 : checkTree ok 6 128 = true :=
  checkTree_merge ok 5 128 cert_5_128 cert_5_160
private theorem cert_6_192 : checkTree ok 6 192 = true :=
  checkTree_merge ok 5 192 cert_5_192 cert_5_224
private theorem cert_6_256 : checkTree ok 6 256 = true :=
  checkTree_merge ok 5 256 cert_5_256 cert_5_288
private theorem cert_6_320 : checkTree ok 6 320 = true :=
  checkTree_merge ok 5 320 cert_5_320 cert_5_352
private theorem cert_6_384 : checkTree ok 6 384 = true :=
  checkTree_merge ok 5 384 cert_5_384 cert_5_416
private theorem cert_6_448 : checkTree ok 6 448 = true :=
  checkTree_merge ok 5 448 cert_5_448 cert_5_480
private theorem cert_7_0 : checkTree ok 7 0 = true :=
  checkTree_merge ok 6 0 cert_6_0 cert_6_64
private theorem cert_7_128 : checkTree ok 7 128 = true :=
  checkTree_merge ok 6 128 cert_6_128 cert_6_192
private theorem cert_7_256 : checkTree ok 7 256 = true :=
  checkTree_merge ok 6 256 cert_6_256 cert_6_320
private theorem cert_7_384 : checkTree ok 7 384 = true :=
  checkTree_merge ok 6 384 cert_6_384 cert_6_448
private theorem cert_8_0 : checkTree ok 8 0 = true :=
  checkTree_merge ok 7 0 cert_7_0 cert_7_128
private theorem cert_8_256 : checkTree ok 8 256 = true :=
  checkTree_merge ok 7 256 cert_7_256 cert_7_384
private theorem cert_9_0 : checkTree ok 9 0 = true :=
  checkTree_merge ok 8 0 cert_8_0 cert_8_256


private theorem complete (N : ℕ) (hl : 307 ≤ N) (hu : N ≤ 612) : test N = true := by
  have h := checkTree_sound ok 9 0 cert_9_0 (N-307) (by omega) (by omega)
  have he : ¬ 306 ≤ N-307 := by omega
  simpa only [ok, he, decide_false, Bool.false_or, Nat.sub_add_cancel hl] using h

end SteepPascal

theorem OMA.solution : OMA.R_mse_4815847_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro N hl hu a b c _ hb h1 _ hv _ hp hn heq
  exact SteepPascal.no_balance N (by omega) (SteepPascal.complete N (by omega) hu)
    a b c hb h1 hv hp hn heq
