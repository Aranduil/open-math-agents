import OMAStatements.S_mo_466205_c2
import Mathlib
namespace OMA.P_mo_466205_c2
noncomputable def D (a b c d : ℝ) : ℝ := if a = c then |b - d| else b + |a - c| + d

lemma D_tri {a b c d e f : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hf : 0 ≤ f) :
    D a b e f ≤ D a b c d + D c d e f := by
  unfold D
  have := abs_sub_le a c e
  have := abs_sub_le b d f
  have := abs_nonneg (a - c)
  have := abs_nonneg (c - e)
  have := le_abs_self (b - d)
  have := neg_le_abs (d - f)
  have : |b - f| ≤ b + f := abs_le.2 ⟨by linarith, by linarith⟩
  split_ifs <;> subst_vars <;> first | contradiction | linarith

lemma D_comm (a b c d : ℝ) : D a b c d = D c d a b := by
  simp [D, abs_sub_comm, eq_comm, add_comm, add_left_comm]

lemma D_zero {a b c d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (h : D a b c d = 0) : (a, b) = (c, d) := by
  unfold D at h
  split_ifs at h with h1
  · rw [h1, sub_eq_zero.1 (abs_eq_zero.1 h)]
  · have := abs_pos.2 (sub_ne_zero.2 h1); linarith

lemma D_leg {u : ℝ} (hu : |u| = 1) (a k l y z : ℝ) : D (a + u * k) y (a + u * l) z = D k y l z := by
  have : u ≠ 0 := by rintro rfl; simp at hu
  simp [D, this, ← mul_sub, abs_mul, hu]

/-- the path from `(0, b)` to a point over `L` -/
noncomputable def Q (b L t : ℝ) : ℝ × ℝ :=
  if t ≤ b then (0, b - t) else if t ≤ b + L then (t - b, 0) else (L, t - b - L)

/-- explicit path -/
noncomputable def P (a b c d t : ℝ) : ℝ × ℝ :=
  if a = c then (a, if b ≤ d then b + t else b - t)
  else (a + (c - a) / |a - c| * (Q b |a - c| t).1, (Q b |a - c| t).2)

lemma Q_iso {b L s t : ℝ} (hL : 0 < L) (h : s ≤ t) :
    D (Q b L s).1 (Q b L s).2 (Q b L t).1 (Q b L t).2 = t - s := by
  unfold Q D
  split_ifs <;> dsimp only at * <;> first
    | contradiction
    | (rw [abs_of_nonpos] <;> linarith)
    | (rw [abs_of_nonneg] <;> linarith)

lemma P_iso {a b c d s t : ℝ} (h : s ≤ t) :
    D (P a b c d s).1 (P a b c d s).2 (P a b c d t).1 (P a b c d t).2 = t - s := by
  unfold P
  split_ifs with hac
  · rw [D, if_pos rfl, abs_eq (sub_nonneg.2 h)]; right; ring
  · rw [D, if_pos rfl, abs_eq (sub_nonneg.2 h)]; left; ring
  · have hL := abs_pos.2 (sub_ne_zero.2 hac)
    rw [D_leg (by rw [abs_div, abs_abs, abs_sub_comm, div_self hL.ne'])]
    exact Q_iso hL h

lemma P_zero {a b c d : ℝ} (hb : 0 ≤ b) : P a b c d 0 = (a, b) := by
  simp [P, Q, hb]

lemma P_end {a b c d : ℝ} (hd : 0 ≤ d) : P a b c d (D a b c d) = (c, d) := by
  unfold P D
  split_ifs with hac h
  · rw [abs_of_nonpos (sub_nonpos.2 h), hac]; ring_nf
  · rw [abs_of_nonneg (by linarith), hac]; ring_nf
  · have hL := abs_pos.2 (sub_ne_zero.2 hac)
    have e : Q b |a - c| (b + |a - c| + d) = (|a - c|, d) := by
      rw [Q, if_neg (by linarith)]
      split_ifs <;> congr 1 <;> linarith
    rw [e, div_mul_cancel₀ _ hL.ne', add_sub_cancel]

lemma P_uniq {a b c d z w : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (h : D a b z w + D z w c d = D a b c d) : P a b c d (D a b z w) = (z, w) := by
  by_cases hz : a = z
  · subst hz
    by_cases hac : a = c
    · subst hac
      simp only [P, D, if_true] at h ⊢
      have := le_abs_self (b - w)
      have := neg_le_abs (b - w)
      split_ifs with hbd
      · rw [abs_of_nonpos (sub_nonpos.2 hbd)] at h
        rw [abs_of_nonpos (a := b - w) (by linarith [neg_le_abs (w - d)])]; ring_nf
      · rw [abs_of_nonneg (show 0 ≤ b - d by linarith)] at h
        rw [abs_of_nonneg (a := b - w) (by linarith [le_abs_self (w - d)])]; ring_nf
    · simp only [D, if_neg hac, if_true] at h ⊢
      have e : |b - w| = b - w := le_antisymm (by linarith) (le_abs_self _)
      simp [P, Q, hac, e, hw]
  · have p := abs_pos.2 (sub_ne_zero.2 hz)
    have hac : a ≠ c := by
      rintro rfl
      simp only [D, if_neg hz, if_neg (Ne.symm hz), if_true] at h
      linarith [abs_nonneg (z - a), (abs_le.2 ⟨by linarith, by linarith⟩ : |b - d| ≤ b + d)]
    have hL := abs_pos.2 (sub_ne_zero.2 hac)
    simp only [D, if_neg hz, if_neg hac] at h ⊢
    have n : ¬ b + |a - z| + w ≤ b := by linarith
    rcases hw.eq_or_lt with rfl | hw0
    · have e : |a - z| + |z - c| = |a - c| := by
        split_ifs at h with hc
        · simp [hc]
        · linarith
      have : (c - a) / |a - c| * |a - z| = z - a := by
        rw [div_mul_eq_mul_div, div_eq_iff hL.ne']
        rcases (abs_add_eq_add_abs_iff (a - z) (z - c)).1 (by rw [sub_add_sub_cancel, e])
          with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1, abs_of_nonneg (show 0 ≤ a - c by linarith)]; ring
        · rw [abs_of_nonpos h1, abs_of_nonpos (show a - c ≤ 0 by linarith)]; ring
      rw [P, if_neg hac, Q, if_neg n, if_pos (by linarith [abs_nonneg (z - c)])]
      simp [this]
    · have : z = c := by
        by_contra hc
        rw [if_neg hc] at h
        linarith [abs_sub_le a z c]
      subst this
      rw [P, if_neg hac, Q, if_neg n, if_neg (by linarith)]
      simp only [div_mul_cancel₀ _ hL.ne']
      ring_nf

/-- the comb: teeth of height `k/n` at `n + k/n²` -/
def X (x y : ℝ) : Prop :=
  y = 0 ∨ ∃ n k : ℕ, 2 ≤ n ∧ k ≤ n ∧ x = n + k / (n : ℝ) ^ 2 ∧ 0 ≤ y ∧ y ≤ k / n

lemma X_nonneg {x y : ℝ} (h : X x y) : 0 ≤ y := by
  rcases h with h | ⟨n, k, -, -, -, h, -⟩
  · exact h.ge
  · exact h

lemma X_down {x y y' : ℝ} (h : X x y) (h0 : 0 ≤ y') (h1 : y' ≤ y) : X x y' := by
  rcases h with h | ⟨n, k, h2, hk, hx, h, h'⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨n, k, h2, hk, hx, h0, h1.trans h'⟩

lemma X_top {n k : ℕ} {y : ℝ} (hn : 2 ≤ n) (hk : k ≤ n) (h : X (n + k / (n : ℝ) ^ 2) y) :
    y ≤ k / n := by
  rcases h with h | ⟨m, j, hm, hj, hx, h, h'⟩
  · rw [h]; positivity
  · have key : ∀ m j : ℕ, 2 ≤ m → j ≤ m → ⌊(m : ℝ) + j / (m : ℝ) ^ 2⌋₊ = m := by
      intro m j hm hj
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      have : (j : ℝ) ≤ m := by exact_mod_cast hj
      rw [Nat.floor_eq_iff (by positivity)]
      refine ⟨le_add_of_nonneg_right (by positivity), add_lt_add_right ?_ _⟩
      rw [div_lt_one (by positivity)]; nlinarith
    obtain rfl : n = m := by rw [← key n k hn hk, hx, key m j hm hj]
    rw [add_right_inj, div_left_inj' (by positivity)] at hx
    rwa [hx]

lemma P_mem {a b c d t : ℝ} (hp : X a b) (hq : X c d) (h0 : 0 ≤ t) (ht : t ≤ D a b c d) :
    X (P a b c d t).1 (P a b c d t).2 := by
  have hb := X_nonneg hp
  have hd := X_nonneg hq
  unfold P
  split_ifs with hac h
  · subst hac
    rw [D, if_pos rfl, abs_of_nonpos (sub_nonpos.2 h)] at ht
    exact X_down hq (add_nonneg hb h0) (by linarith)
  · subst hac
    rw [D, if_pos rfl, abs_of_nonneg (by linarith)] at ht
    exact X_down hp (by linarith) (by linarith)
  · rw [D, if_neg hac] at ht
    unfold Q
    split_ifs
    · simp only [mul_zero, add_zero]
      exact X_down hp (by linarith) (by linarith)
    · exact Or.inl rfl
    · simp only [div_mul_cancel₀ _ (abs_pos.2 (sub_ne_zero.2 hac)).ne', add_sub_cancel]
      exact X_down hq (by linarith) (by linarith)

structure M : Type where
  x : ℝ
  y : ℝ
  mem : X x y

lemma M_ext {p q : M} (h : (p.x, p.y) = (q.x, q.y)) : p = q := by
  cases p; cases q; cases h; rfl

noncomputable instance : MetricSpace M where
  dist p q := D p.x p.y q.x q.y
  dist_self p := by simp [D]
  dist_comm p q := D_comm _ _ _ _
  dist_triangle p q r := D_tri (X_nonneg p.mem) (X_nonneg q.mem) (X_nonneg r.mem)
  eq_of_dist_eq_zero {p q} h := M_ext (D_zero (X_nonneg p.mem) (X_nonneg q.mem) h)

lemma dist_def (p q : M) : dist p q = D p.x p.y q.x q.y := rfl

noncomputable def base (t : ℝ) : M := ⟨t, 0, Or.inl rfl⟩

lemma base_iso : Isometry base := Isometry.of_dist_eq fun s t => by
  simp only [dist_def, base, D, Real.dist_eq]
  split_ifs <;> simp [*]

noncomputable def tooth (n k : ℕ) (h : 2 ≤ n ∧ k ≤ n) (t : Set.Icc (0 : ℝ) (k / n)) : M :=
  ⟨n + k / (n : ℝ) ^ 2, t.1, Or.inr ⟨n, k, h.1, h.2, rfl, t.2.1, t.2.2⟩⟩

lemma tooth_iso (n k : ℕ) (h : 2 ≤ n ∧ k ≤ n) : Isometry (tooth n k h) := by
  refine Isometry.of_dist_eq fun s t => ?_
  rw [dist_def, Subtype.dist_eq, Real.dist_eq]
  simp [tooth, D]

lemma abs_x_le (p q : M) : |p.x - q.x| ≤ dist p q := by
  have := X_nonneg p.mem
  have := X_nonneg q.mem
  rw [dist_def]; unfold D
  split_ifs with h
  · simp [h]
  · linarith

instance : ProperSpace M := by
  refine ⟨fun c r => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (c.x + r)
  have hc : IsCompact (base '' Set.Icc (c.x - r) (c.x + r) ∪
      ⋃ n ∈ Finset.range N, ⋃ k ∈ Finset.range (n + 1), ⋃ h, Set.range (tooth n k h)) :=
    (isCompact_Icc.image base_iso.continuous).union <|
      (Finset.range N).isCompact_biUnion fun n _ =>
        (Finset.range (n + 1)).isCompact_biUnion fun k _ =>
          isCompact_iUnion fun h => isCompact_range (tooth_iso n k h).continuous
  refine hc.of_isClosed_subset Metric.isClosed_closedBall fun p hp => ?_
  have h1 := abs_le.1 ((abs_x_le p c).trans (Metric.mem_closedBall.1 hp))
  obtain ⟨x, y, hm⟩ := p
  rcases id hm with h | ⟨n, k, hn, hk, hx, h, h'⟩
  · exact .inl ⟨x, ⟨by linarith [h1.1], by linarith [h1.2]⟩, M_ext (Prod.ext rfl h.symm)⟩
  · right
    simp only [Set.mem_iUnion, Finset.mem_range]
    have : (n : ℝ) < N := by
      have : (0 : ℝ) ≤ k / (n : ℝ) ^ 2 := by positivity
      have := h1.2
      simp only at this
      linarith
    exact ⟨n, by exact_mod_cast this, k, by omega, ⟨hn, hk⟩, ⟨y, h, h'⟩,
      M_ext (Prod.ext hx.symm rfl)⟩

noncomputable def path (p q : M) (t : Set.Icc (0 : ℝ) (dist p q)) : M :=
  ⟨_, _, P_mem p.mem q.mem t.2.1 t.2.2⟩

lemma path_iso (p q : M) : Isometry (path p q) := by
  refine Isometry.of_dist_eq fun s t => ?_
  rw [Subtype.dist_eq, Real.dist_eq]
  rcases le_total s.1 t.1 with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact P_iso h
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact P_iso h

lemma M_uniq (p q : M) : ∃! γ : Set.Icc (0 : ℝ) (dist p q) → M,
    Isometry γ ∧ γ ⟨0, le_refl 0, dist_nonneg⟩ = p ∧ γ ⟨dist p q, dist_nonneg, le_refl _⟩ = q := by
  have hp := X_nonneg p.mem
  have hq := X_nonneg q.mem
  refine ⟨path p q, ⟨path_iso p q, M_ext (P_zero hp), M_ext (P_end hq)⟩, ?_⟩
  rintro γ ⟨h, h0, h1⟩
  funext t
  have a1 := h.dist_eq ⟨0, le_refl 0, dist_nonneg⟩ t
  have a2 := h.dist_eq t ⟨dist p q, dist_nonneg, le_refl _⟩
  rw [h0, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by simpa using t.2.1)] at a1
  rw [h1, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by simpa using t.2.2)] at a2
  simp at a1 a2
  have e := P_uniq hp hq (X_nonneg (γ t).mem)
    (show dist p (γ t) + dist (γ t) q = dist p q by rw [a1, a2]; ring)
  rw [← dist_def p (γ t), a1] at e
  exact M_ext e.symm

lemma no_set (ε : ℝ) (hε : 0 < ε) (S : Set M)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) (hd : ∀ x : M, ∃ y ∈ S, dist x y ≤ 1 - ε) :
    False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 (5 / ε))
  obtain ⟨hn2, hn5⟩ := max_lt_iff.1 hn
  rw [div_lt_iff₀ hε] at hn5
  have hn2' : 2 ≤ n := by exact_mod_cast hn2.le
  have hn0 : (0 : ℝ) < n := by linarith
  set c : M := base n with hc
  have hne : S.Nonempty := (hd c).imp fun _ => And.left
  set r := Metric.infDist c S
  have hr0 : 0 ≤ r := Metric.infDist_nonneg
  have hr1 : r ≤ 1 - ε := by
    obtain ⟨y, hy, h⟩ := hd c
    exact (Metric.infDist_le_dist_of_mem hy).trans h
  have hi : (0 : ℝ) < 1 / n := by positivity
  obtain ⟨s, hs, hsr⟩ := (Metric.infDist_lt_iff hne).1 (lt_add_of_pos_right r hi)
  -- one tooth
  have main : ∀ k : ℕ, (n : ℝ) * (1 - ε - r) + 1 < k → (k : ℝ) < n * (1 - r) - 2 →
      s.x = n + k / (n : ℝ) ^ 2 := by
    intro k h1 h2
    by_contra hx
    have hkn : (k : ℝ) ≤ n := by nlinarith
    have hkn' : k ≤ n := by exact_mod_cast hkn
    have h1' : 1 - ε - r + 1 / n < k / n := by
      rw [lt_div_iff₀ hn0]; field_simp; linarith
    have h2' : (k : ℝ) / n < 1 - r - 2 * (1 / n) := by
      rw [div_lt_iff₀ hn0]; field_simp; linarith
    have hoff : (k : ℝ) / (n : ℝ) ^ 2 ≤ 1 / n := by
      rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
    have hoff0 : (0 : ℝ) ≤ k / (n : ℝ) ^ 2 := by positivity
    have hk0 : (0 : ℝ) ≤ k / n := by positivity
    set f : M := base (n + k / (n : ℝ) ^ 2) with hf
    have hfc : dist c f ≤ 1 / n := by
      rw [hc, hf, base_iso.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    let p : M := ⟨n + k / (n : ℝ) ^ 2, k / n, Or.inr ⟨n, k, hn2', hkn', rfl, hk0, le_refl _⟩⟩
    obtain ⟨s', hs', hps'⟩ := hd p
    have off : ∀ q : M, ∀ w : M, w.x = n + k / (n : ℝ) ^ 2 → q.x ≠ n + k / (n : ℝ) ^ 2 →
        dist w q = w.y + dist f q := by
      intro q w hw hq
      simp only [dist_def, hf, base, D]
      rw [hw, if_neg (Ne.symm hq), if_neg (Ne.symm hq)]; ring
    by_cases hx' : s'.x = n + k / (n : ℝ) ^ 2
    · have t1 := off s s' hx' hx
      have t2 : s'.y ≤ k / n := X_top hn2' hkn' (hx' ▸ s'.mem)
      have t3 := hS s' hs' s hs (by rintro rfl; exact hx hx')
      have t4 := dist_triangle f c s
      rw [dist_comm f c] at t4
      linarith
    · have t1 := off s' p rfl hx'
      have t2 : r ≤ dist c s' := Metric.infDist_le_dist_of_mem hs'
      have t3 := dist_triangle c f s'
      have t4 : p.y = k / n := rfl
      linarith
  have hA : 0 ≤ (n : ℝ) * (1 - ε - r) + 1 := by
    have : 0 ≤ (n : ℝ) * (1 - ε - r) := mul_nonneg hn0.le (by linarith)
    linarith
  set k := ⌊(n : ℝ) * (1 - ε - r) + 1⌋₊ with hk
  have f1 := Nat.lt_floor_add_one ((n : ℝ) * (1 - ε - r) + 1)
  have f2 := Nat.floor_le hA
  rw [← hk] at f1 f2
  have e1 := main (k + 1) (by push_cast; linarith) (by push_cast; nlinarith)
  have e2 := main (k + 2) (by push_cast; linarith) (by push_cast; nlinarith)
  have := e1.symm.trans e2
  rw [add_right_inj, div_left_inj' (by positivity), Nat.cast_inj] at this
  omega

end OMA.P_mo_466205_c2

theorem OMA.solution : type_of% @OMA.S_mo_466205_c2.main := by
  refine ⟨OMA.P_mo_466205_c2.M, inferInstance, inferInstance, inferInstance,
    OMA.P_mo_466205_c2.M_uniq, ?_⟩
  rintro ⟨ε, hε, S, hS, hd⟩
  exact OMA.P_mo_466205_c2.no_set ε hε S hS hd
