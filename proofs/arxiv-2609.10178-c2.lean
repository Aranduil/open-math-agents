import OMAStatements.S_arxiv_2609_10178_c2
import Mathlib


namespace OMA.QS
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_arxiv_2609_10178_c2
open scoped RealInnerProductSpace


section abs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
  [HasSolidNorm E]

/-- The abstract setting: a positive contraction `P` with fixed unit vector `e`, a positive projection `M`. -/
structure Setup (e : E) (P M : E →L[ℝ] E) (δ θ : ℝ) (m : ℕ) : Prop where
  pos : ∀ f g : E, 0 ≤ f → 0 ≤ g → 0 ≤ ⟪f, g⟫
  smul : ∀ (a : ℝ) (f : E), 0 ≤ a → 0 ≤ f → 0 ≤ a • f
  e0 : 0 ≤ e
  e1 : ‖e‖ = 1
  Pn : ∀ f, ‖P f‖ ≤ ‖f‖
  Pp : ∀ f, 0 ≤ f → 0 ≤ P f
  Pe : P e = e
  Pi : ∀ f, ⟪e, P f⟫ = ⟪e, f⟫
  M0 : ∀ f, 0 ≤ f → 0 ≤ M f
  M1 : ∀ f, 0 ≤ f → M f ≤ f
  Ms : ∀ f g, ⟪M f, g⟫ = ⟪f, M g⟫
  Mi : ∀ f, M (M f) = M f
  Mn : ∀ f, ‖M f‖ ≤ ‖f‖
  de : ‖e - M e‖ ≤ δ
  mix : ∀ f, ⟪e, f⟫ = 0 → ‖(P ^ m) f‖ ≤ θ * ‖f‖
  m1 : 1 ≤ m
  th0 : 0 ≤ θ
  th : θ ≤ 1 / 8
  et : m * δ ≤ 1 / 64

variable {e : E} {P M : E →L[ℝ] E} {δ θ : ℝ} {m : ℕ} (h : Setup e P M δ θ m)
include h

lemma Setup.d0 : 0 ≤ δ := (norm_nonneg _).trans h.de

/-- The absolute value is moved inside a positive operator. -/
lemma abs_op (Q : E →L[ℝ] E) (hQ : ∀ f, 0 ≤ f → 0 ≤ Q f) (f : E) : |Q f| ≤ Q |f| := by
  refine abs_le'.mpr ⟨?_, ?_⟩
  · have := hQ (|f| - f) (sub_nonneg.mpr (le_abs_self f))
    rw [map_sub] at this; exact sub_nonneg.mp this
  · have := hQ (|f| + f) (by have := neg_le_abs f; rw [← sub_neg_eq_add]; exact sub_nonneg.mpr this)
    rw [map_add] at this
    rw [← sub_nonneg, sub_neg_eq_add]; exact this

lemma pow_pos_op (Q : E →L[ℝ] E) (hQ : ∀ f, 0 ≤ f → 0 ≤ Q f) (k : ℕ) (f : E) (hf : 0 ≤ f) : 0 ≤ (Q ^ k) f := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [pow_succ']; exact hQ _ ih

lemma pow_norm_op (Q : E →L[ℝ] E) (hQ : ∀ f, ‖Q f‖ ≤ ‖f‖) (k : ℕ) (f : E) : ‖(Q ^ k) f‖ ≤ ‖f‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ']; exact (hQ _).trans ih

lemma Tp (f : E) (hf : 0 ≤ f) : 0 ≤ (P * M) f := h.Pp _ (h.M0 _ hf)

lemma Tn (f : E) : ‖(P * M) f‖ ≤ ‖f‖ := (h.Pn _).trans (h.Mn _)

lemma mono_op (Q : E →L[ℝ] E) (hQ : ∀ f, 0 ≤ f → 0 ≤ Q f) {f g : E} (hfg : f ≤ g) : Q f ≤ Q g := by
  have := hQ (g - f) (sub_nonneg.mpr hfg)
  rw [map_sub] at this; exact sub_nonneg.mp this

/-- The killed operator is dominated by the free one. -/
lemma dom (k : ℕ) (f : E) (hf : 0 ≤ f) : ((P * M) ^ k) f ≤ (P ^ k) f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    refine (mono_op h P h.Pp (h.M1 _ (pow_pos_op h _ (Tp h) k f hf))).trans ?_
    exact mono_op h P h.Pp ih

lemma Pk (k : ℕ) (f : E) : ⟪e, (P ^ k) f⟫ = ⟪e, f⟫ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ']; exact (h.Pi _).trans ih

lemma inner_le (f : E) : ⟪e, f⟫ ≤ ‖f‖ := by
  have := real_inner_le_norm e f
  rwa [h.e1, one_mul] at this

lemma inner_mono {f g : E} (hfg : f ≤ g) : ⟪e, f⟫ ≤ ⟪e, g⟫ := by
  have := h.pos e (g - f) h.e0 (sub_nonneg.mpr hfg)
  rw [inner_sub_right] at this; linarith

lemma abs_inner_le (f : E) : |⟪e, f⟫| ≤ ⟪e, |f|⟫ := by
  refine abs_le'.mpr ⟨inner_mono h (le_abs_self f), ?_⟩
  rw [← inner_neg_right]; exact inner_mono h (neg_le_abs f)

lemma one_loss (f : E) : ⟪e, f⟫ - δ * ‖f‖ ≤ ⟪e, (P * M) f⟫ := by
  have h1 : ⟪e, (P * M) f⟫ = ⟪M e, f⟫ := (h.Pi _).trans (h.Ms e f).symm
  have h2 : ⟪e, f⟫ - ⟪M e, f⟫ ≤ δ * ‖f‖ := by
    rw [← inner_sub_left]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h.de (norm_nonneg _))
  rw [h1]; linarith

lemma loss (k : ℕ) (f : E) : ⟪e, f⟫ - k * δ * ‖f‖ ≤ ⟪e, ((P * M) ^ k) f⟫ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    have h1 := one_loss h (((P * M) ^ k) f)
    have h2 := mul_le_mul_of_nonneg_left (pow_norm_op h _ (Tn h) k f) h.d0
    change _ ≤ ⟪e, (P * M) (((P * M) ^ k) f)⟫
    rw [Nat.cast_succ]; linarith

/-- The free operator forgets everything but the mean. -/
lemma Pm_le (f : E) : ‖(P ^ m) f‖ ≤ |⟪e, f⟫| + θ * ‖f‖ := by
  set a := ⟪e, f⟫ with ha
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.e1]; norm_num
  have h1 : ⟪e, f - a • e⟫ = 0 := by rw [inner_sub_right, inner_smul_right, hee]; simp [ha]
  have h2 : ‖f - a • e‖ ≤ ‖f‖ := by
    have h3 : ‖f - a • e‖ ^ 2 = ‖f‖ ^ 2 - a ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, ← ha, norm_smul, h.e1, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [h3]; linarith [sq_nonneg a]
  have h4 : (P ^ m) e = e := by
    have : ∀ k : ℕ, (P ^ k) e = e := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ']; change P ((P ^ k) e) = e; rw [ih, h.Pe]
    exact this m
  have h5 : (P ^ m) f = (P ^ m) (f - a • e) + a • e := by rw [map_sub, map_smul, h4]; abel
  calc ‖(P ^ m) f‖ ≤ ‖(P ^ m) (f - a • e)‖ + ‖a • e‖ := by rw [h5]; exact norm_add_le _ _
    _ ≤ θ * ‖f‖ + |a| := by
        rw [norm_smul, h.e1, mul_one, Real.norm_eq_abs]
        exact add_le_add ((h.mix _ h1).trans (mul_le_mul_of_nonneg_left h2 h.th0)) le_rfl
    _ = _ := add_comm _ _

lemma Tm_le (f : E) : ‖((P * M) ^ m) f‖ ≤ ⟪e, |f|⟫ + θ * ‖f‖ := by
  have h1 : |((P * M) ^ m) f| ≤ (P ^ m) |f| :=
    (abs_op h _ (pow_pos_op h _ (Tp h) m) f).trans (dom h m _ (abs_nonneg f))
  have h2 : ‖((P * M) ^ m) f‖ ≤ ‖(P ^ m) |f|‖ :=
    norm_le_norm_of_abs_le_abs (h1.trans (le_abs_self _))
  have h3 := Pm_le h |f|
  rw [abs_of_nonneg (h.pos _ _ h.e0 (abs_nonneg f)), norm_abs_eq_norm] at h3
  exact h2.trans h3

/-- The difference to the free evolution, in the weak norm. -/
lemma diff_le (k : ℕ) (f : E) : ⟪e, |(P ^ k) f - ((P * M) ^ k) f|⟫ ≤ k * δ * ‖f‖ := by
  have h1 : |(P ^ k - (P * M) ^ k) f| ≤ (P ^ k - (P * M) ^ k) |f| :=
    abs_op h _ (fun g hg => sub_nonneg.mpr (dom h k g hg)) f
  have h2 := inner_mono h h1
  have h3 := loss h k |f|
  rw [norm_abs_eq_norm] at h3
  have h4 : ⟪e, (P ^ k - (P * M) ^ k) |f|⟫ = ⟪e, |f|⟫ - ⟪e, ((P * M) ^ k) |f|⟫ := by
    change ⟪e, (P ^ k) |f| - ((P * M) ^ k) |f|⟫ = _
    rw [inner_sub_right, Pk h]
  rw [h4] at h2
  exact h2.trans (by linarith)

/-- The square of the killed evolution contracts mean zero vectors. -/
lemma S_contr (f : E) (hf : ⟪e, f⟫ = 0) : ‖((P * M) ^ (2 * m)) f‖ ≤ (2 * θ + m * δ) * ‖f‖ := by
  have h1 : ((P * M) ^ (2 * m)) f = ((P * M) ^ m) (((P * M) ^ m) f) := by rw [two_mul, pow_add]; rfl
  rw [h1]
  refine (Tm_le h _).trans ?_
  have h2 : ⟪e, |((P * M) ^ m) f|⟫ ≤ θ * ‖f‖ + m * δ * ‖f‖ := by
    have h3 : |((P * M) ^ m) f| ≤ |(P ^ m) f| + |(P ^ m) f - ((P * M) ^ m) f| := by
      refine abs_le'.mpr ⟨?_, ?_⟩
      · have := add_le_add (le_abs_self ((P ^ m) f)) (neg_le_abs ((P ^ m) f - ((P * M) ^ m) f))
        rwa [neg_sub, add_sub_cancel] at this
      · have := add_le_add (neg_le_abs ((P ^ m) f)) (le_abs_self ((P ^ m) f - ((P * M) ^ m) f))
        rwa [neg_add_eq_sub, sub_sub_cancel_left] at this
    have h4 := inner_mono h h3
    rw [inner_add_right] at h4
    have h5 := (inner_le h |(P ^ m) f|).trans ((norm_abs_eq_norm _).le.trans (h.mix f hf))
    linarith [diff_le h m f]
  have h6 := mul_le_mul_of_nonneg_left (pow_norm_op h _ (Tn h) m f) h.th0
  linarith

lemma S_inner (f : E) (hf : ⟪e, f⟫ = 0) (k : ℕ) : |⟪e, ((P * M) ^ k) f⟫| ≤ k * δ * ‖f‖ := by
  have h1 : ⟪e, ((P * M) ^ k) f⟫ = -⟪e, (P ^ k) f - ((P * M) ^ k) f⟫ := by
    rw [inner_sub_right, Pk h, hf]; ring
  rw [h1, abs_neg]
  exact (abs_inner_le h _).trans (diff_le h k f)

lemma S_e (k : ℕ) : ‖((P * M) ^ k) e - e‖ ≤ k * δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : ((P * M) ^ (k + 1)) e - e = (P * M) (((P * M) ^ k) e - e) + P (M e - e) := by
      rw [pow_succ', map_sub, map_sub, h.Pe]
      change (P * M) (((P * M) ^ k) e) - e = (P * M) (((P * M) ^ k) e) - P (M e) + (P (M e) - e)
      abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 := (Tn h _).trans ih
    have h3 := (h.Pn (M e - e)).trans ((norm_sub_rev _ _).le.trans h.de)
    rw [Nat.cast_succ]; linarith


lemma ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.e1]; norm_num

lemma q_le : 2 * θ + m * δ ≤ 17 / 64 := by linarith [h.th, h.et]

/-- Mass left after the killed evolution. -/
lemma s_low (φ : E) (h1 : ⟪e, φ⟫ = 1) (h2 : ‖φ‖ ≤ 2) : 15 / 16 ≤ ⟪e, ((P * M) ^ (2 * m)) φ⟫ := by
  have h3 := loss h (2 * m) φ
  rw [h1] at h3
  have h4 : ((2 * m : ℕ) : ℝ) * δ * ‖φ‖ ≤ 2 * (m * δ) * 2 := by
    have : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) h.d0
    push_cast
    nlinarith [norm_nonneg φ]
  linarith [h.et]

/-- Existence of the eigenvector of the killed evolution. -/
lemma exists_S [CompleteSpace E] : ∃ φ : E, 0 ≤ φ ∧ ⟪e, φ⟫ = 1 ∧ ‖φ - e‖ ≤ 10 * (m * δ) ∧
    ((P * M) ^ (2 * m)) φ = ⟪e, ((P * M) ^ (2 * m)) φ⟫ • φ := by
  set S := (P * M) ^ (2 * m) with hS
  have hη : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) h.d0
  have het := h.et
  have hq := q_le h
  let K : Set E := {φ | 0 ≤ φ ∧ ⟪e, φ⟫ = 1 ∧ ‖φ - e‖ ≤ 1}
  let Φ : E → E := fun φ => (⟪e, S φ⟫)⁻¹ • S φ
  have hKc : IsClosed K := by
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_nonneg
    · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
    · exact isClosed_le (continuous_id.sub continuous_const).norm continuous_const
  have hK2 : ∀ φ ∈ K, ‖φ‖ ≤ 2 := fun φ hφ => by
    have := norm_add_le (φ - e) e
    rw [sub_add_cancel, h.e1] at this; linarith [hφ.2.2]
  have hs : ∀ φ ∈ K, 15 / 16 ≤ ⟪e, S φ⟫ := fun φ hφ => s_low h φ hφ.2.1 (hK2 φ hφ)
  have hSn : ∀ f, ‖S f‖ ≤ ‖f‖ := pow_norm_op h _ (Tn h) _
  have lip : ∀ φ ∈ K, ∀ φ' ∈ K, ‖Φ φ - Φ φ'‖ ≤ 1 / 2 * ‖φ - φ'‖ := by
    intro φ hφ φ' hφ'
    have a1 : ⟪e, φ - φ'⟫ = 0 := by rw [inner_sub_right, hφ.2.1, hφ'.2.1, sub_self]
    have a2 := S_contr h _ a1
    have a3 := S_inner h _ a1 (2 * m)
    rw [← hS] at a2 a3
    set s := ⟪e, S φ⟫ with hsd
    set s' := ⟪e, S φ'⟫ with hsd'
    have b1 : 15 / 16 ≤ s := hs φ hφ
    have b2 : 15 / 16 ≤ s' := hs φ' hφ'
    have a4 : |s - s'| ≤ 2 * (m * δ) * ‖φ - φ'‖ := by
      have : s - s' = ⟪e, S (φ - φ')⟫ := by rw [map_sub, inner_sub_right]
      rw [this]; refine a3.trans (le_of_eq ?_); push_cast; ring
    have a5 : Φ φ - Φ φ' = s⁻¹ • (S (φ - φ') - ((s - s') * s'⁻¹) • S φ') := by
      simp only [Φ]
      rw [← hsd, ← hsd', map_sub, smul_sub, smul_sub, smul_smul, sub_sub, ← add_smul]
      congr 2
      have : s ≠ 0 := by linarith
      have : s' ≠ 0 := by linarith
      field_simp; ring
    have c1 : s⁻¹ ≤ 16 / 15 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    have c2 : s'⁻¹ ≤ 16 / 15 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    have c3 : 0 ≤ s⁻¹ := inv_nonneg.mpr (by linarith)
    have c4 : 0 ≤ s'⁻¹ := inv_nonneg.mpr (by linarith)
    have c5 : ‖((s - s') * s'⁻¹) • S φ'‖ ≤ 1 / 15 * ‖φ - φ'‖ := by
      rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg c4]
      calc |s - s'| * s'⁻¹ * ‖S φ'‖ ≤ (2 * (1 / 64) * ‖φ - φ'‖) * (16 / 15) * 2 := by
            gcongr
            · exact a4.trans (by gcongr)
            · exact (hSn φ').trans (hK2 φ' hφ')
        _ = 1 / 15 * ‖φ - φ'‖ := by ring
    rw [a5, norm_smul, Real.norm_eq_abs, abs_of_nonneg c3]
    calc s⁻¹ * ‖S (φ - φ') - ((s - s') * s'⁻¹) • S φ'‖
        ≤ 16 / 15 * (17 / 64 * ‖φ - φ'‖ + 1 / 15 * ‖φ - φ'‖) := by
          gcongr
          refine (norm_sub_le _ _).trans (add_le_add (a2.trans (by gcongr)) c5)
      _ ≤ 1 / 2 * ‖φ - φ'‖ := by linarith [norm_nonneg (φ - φ')]
  have he : e ∈ K := ⟨h.e0, ee h, by simp⟩
  have h0 : ‖Φ e - e‖ ≤ 5 * (m * δ) := by
    set s := ⟪e, S e⟫ with hsd
    have b1 : 15 / 16 ≤ s := hs e he
    have a1 : ‖S e - e‖ ≤ 2 * (m * δ) := (S_e h (2 * m)).trans (le_of_eq (by push_cast; ring))
    have a2 : |s - 1| ≤ 2 * (m * δ) := by
      have : s - 1 = ⟪e, S e - e⟫ := by rw [inner_sub_right, ee h]
      rw [this]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [h.e1, one_mul]; exact a1
    have a3 : Φ e - e = s⁻¹ • ((S e - e) - (s - 1) • e) := by
      simp only [Φ]
      rw [← hsd, sub_smul, one_smul, sub_sub, add_sub_cancel, smul_sub, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
    have c1 : s⁻¹ ≤ 16 / 15 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    have c3 : 0 ≤ s⁻¹ := inv_nonneg.mpr (by linarith)
    rw [a3, norm_smul, Real.norm_eq_abs, abs_of_nonneg c3]
    calc s⁻¹ * ‖(S e - e) - (s - 1) • e‖ ≤ 16 / 15 * (2 * (m * δ) + 2 * (m * δ)) := by
          gcongr
          refine (norm_sub_le _ _).trans (add_le_add a1 ?_)
          rw [norm_smul, h.e1, mul_one, Real.norm_eq_abs]; exact a2
      _ ≤ _ := by linarith
  have hmap : Set.MapsTo Φ K K := by
    intro φ hφ
    have b1 := hs φ hφ
    refine ⟨h.smul _ _ (inv_nonneg.mpr (by linarith)) (pow_pos_op h _ (Tp h) _ _ hφ.1), ?_, ?_⟩
    · simp only [Φ]; rw [inner_smul_right, inv_mul_cancel₀ (by linarith)]
    · have := norm_add_le (Φ φ - Φ e) (Φ e - e)
      rw [sub_add_sub_cancel] at this
      have h1 := lip φ hφ e he
      linarith [hφ.2.2]
  have hcon : ContractingWith (1 / 2) (hmap.restrict Φ K K) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    refine (lip x x.2 y y.2).trans (le_of_eq ?_)
    push_cast; rfl
  obtain ⟨φ, hφK, hφ, -, -⟩ := hcon.exists_fixedPoint' hKc.isComplete hmap he (edist_ne_top _ _)
  have hφ : (⟪e, S φ⟫)⁻¹ • S φ = φ := hφ
  have b1 := hs φ hφK
  refine ⟨φ, hφK.1, hφK.2.1, ?_, ?_⟩
  · have h1 := lip φ hφK e he
    have h2 : Φ φ = φ := hφ
    rw [h2] at h1
    have := norm_add_le (φ - Φ e) (Φ e - e)
    rw [sub_add_sub_cancel] at this
    linarith
  · conv_rhs => rw [← hφ]
    have h3 : ⟪e, S ((⟪e, S φ⟫)⁻¹ • S φ)⟫ = ⟪e, S φ⟫ := by rw [hφ]
    rw [h3, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]

/-- The abstract theorem. -/
theorem abstract_main [CompleteSpace E] : ∃ (φ : E) (s : ℝ), 0 ≤ φ ∧ ⟪e, φ⟫ = 1 ∧ ‖φ - e‖ ≤ 10 * (m * δ) ∧
    P (M φ) = s • φ ∧ s ≤ 1 ∧ 1 - 11 * m * δ ^ 2 ≤ s ∧ 1 / 2 ≤ s ∧
    ∀ (φ' : E) (s' : ℝ), ⟪e, φ'⟫ = 1 → P (M φ') = s' • φ' → 1 - 1 / (8 * m) ≤ s' → φ' = φ := by
  obtain ⟨φ, p0, p1, p2, p3⟩ := exists_S h
  set S := (P * M) ^ (2 * m) with hS
  set Λ := ⟪e, S φ⟫ with hΛ
  have hη : 0 ≤ (m : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) h.d0
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h.m1
  have het := h.et
  have hq := q_le h
  have hn : ‖φ‖ ≤ 2 := by
    have := norm_add_le (φ - e) e
    rw [sub_add_cancel, h.e1] at this; linarith
  have b1 : 15 / 16 ≤ Λ := s_low h φ p1 hn
  set s := ⟪e, (P * M) φ⟫ with hs
  have hT : (P * M) φ = s • φ := by
    have a1 : S ((P * M) φ) = Λ • (P * M) φ := by
      have : S * (P * M) = (P * M) * S := by rw [hS, ← pow_succ, ← pow_succ']
      calc S ((P * M) φ) = (S * (P * M)) φ := rfl
        _ = (P * M) (S φ) := by rw [this]; rfl
        _ = _ := by rw [p3, map_smul]
    have a2 : ⟪e, (P * M) φ - s • φ⟫ = 0 := by rw [inner_sub_right, inner_smul_right, p1, mul_one, ← hs, sub_self]
    have a3 := S_contr h _ a2
    rw [← hS, map_sub, a1, map_smul, p3, smul_comm s, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)] at a3
    have a4 : ‖(P * M) φ - s • φ‖ = 0 := by nlinarith [norm_nonneg ((P * M) φ - s • φ)]
    exact sub_eq_zero.mp (norm_eq_zero.mp a4)
  have hsM : s = 1 - ⟪e - M e, φ⟫ := by
    have : s = ⟪M e, φ⟫ := (h.Pi _).trans (h.Ms e φ).symm
    rw [inner_sub_left, p1, this]; ring
  have hs1 : s ≤ 1 := by
    have := h.pos (e - M e) φ (sub_nonneg.mpr (h.M1 e h.e0)) p0
    linarith
  have hMM : ⟪e - M e, e⟫ = ‖e - M e‖ ^ 2 := by
    have h1 : ⟪e - M e, M e⟫ = 0 := by rw [← h.Ms, map_sub, h.Mi, sub_self, inner_zero_left]
    rw [← real_inner_self_eq_norm_sq, inner_sub_right (e - M e), h1, sub_zero]
  have hδ2 : δ ^ 2 ≤ m * δ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hm
  have hs2 : 1 - 11 * m * δ ^ 2 ≤ s := by
    have h1 : ⟪e - M e, φ⟫ = ⟪e - M e, e⟫ + ⟪e - M e, φ - e⟫ := by rw [← inner_add_right, add_sub_cancel]
    have h2 : ⟪e - M e, φ - e⟫ ≤ δ * (10 * (m * δ)) :=
      (real_inner_le_norm _ _).trans (mul_le_mul h.de p2 (norm_nonneg _) h.d0)
    have h3 : ‖e - M e‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h.de 2
    rw [hsM, h1, hMM]; nlinarith
  have hδ1 : δ ≤ 1 / 64 := (le_mul_of_one_le_left h.d0 hm).trans het
  have hs3 : 1 / 2 ≤ s := by nlinarith [h.d0]
  refine ⟨φ, s, p0, p1, p2, hT, hs1, hs2, hs3, fun φ' s' q1 q2 q3 => ?_⟩
  have q2 : (P * M) φ' = s' • φ' := q2
  have r1 : ∀ k : ℕ, ((P * M) ^ k) φ' = s' ^ k • φ' := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']; change (P * M) (((P * M) ^ k) φ') = _
      rw [ih, map_smul, q2, smul_smul, pow_succ]
  have r2 : S φ' = s' ^ (2 * m) • φ' := r1 _
  set Λ' := s' ^ (2 * m) with hΛ'
  have r3 : 3 / 4 ≤ Λ' := by
    have h8 : 1 / (8 * (m : ℝ)) ≤ 1 / 8 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    have h1 := one_add_mul_le_pow (a := -(1 / (8 * (m : ℝ)))) (by linarith) (2 * m)
    have h2 : 1 + ((2 * m : ℕ) : ℝ) * -(1 / (8 * (m : ℝ))) = 3 / 4 := by
      push_cast; field_simp; norm_num
    rw [h2] at h1
    exact h1.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  have r4 : ⟪e, φ - φ'⟫ = 0 := by rw [inner_sub_right, p1, q1, sub_self]
  have r5 := S_contr h _ r4
  have r6 := S_inner h _ r4 (2 * m)
  rw [← hS] at r5 r6
  have r7 : S (φ - φ') = Λ' • (φ - φ') + (Λ - Λ') • φ := by
    rw [map_sub, p3, r2, smul_sub, sub_smul]; abel
  have r8 : ⟪e, S (φ - φ')⟫ = Λ - Λ' := by
    rw [r7, inner_add_right, inner_smul_right, inner_smul_right, r4, p1]; ring
  rw [r8] at r6
  have r9 : Λ' * ‖φ - φ'‖ ≤ ‖S (φ - φ')‖ + |Λ - Λ'| * 2 := by
    have h1 : Λ' • (φ - φ') = S (φ - φ') - (Λ - Λ') • φ := by rw [r7, add_sub_cancel_right]
    have h2 : ‖Λ' • (φ - φ')‖ = Λ' * ‖φ - φ'‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [← h2, h1]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
  have r10 : ((2 * m : ℕ) : ℝ) * δ * ‖φ - φ'‖ ≤ 1 / 32 * ‖φ - φ'‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _); push_cast; linarith
  have r11 : (2 * θ + m * δ) * ‖φ - φ'‖ ≤ 17 / 64 * ‖φ - φ'‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg _)
  have r12 : 3 / 4 * ‖φ - φ'‖ ≤ Λ' * ‖φ - φ'‖ := mul_le_mul_of_nonneg_right r3 (norm_nonneg _)
  have r13 : ‖φ - φ'‖ = 0 := by linarith [norm_nonneg (φ - φ')]
  exact (sub_eq_zero.mp (norm_eq_zero.mp r13)).symm
end abs


section koop
variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel Ω Ω} [IsMarkovKernel κ] {π : Measure Ω} [IsProbabilityMeasure π]

lemma inv_lint (hi : κ.Invariant π) {g : Ω → ENNReal} (hg : AEMeasurable g π) :
    ∫⁻ x, ∫⁻ y, g y ∂κ x ∂π = ∫⁻ x, g x ∂π := by
  conv_rhs => rw [← hi.def]
  rw [Measure.lintegral_bind κ.aemeasurable (by rwa [hi.def])]

lemma inv_ae (hi : κ.Invariant π) {p : Ω → Prop} (h : ∀ᵐ x ∂π, p x) : ∀ᵐ x ∂π, ∀ᵐ y ∂κ x, p y :=
  Measure.ae_ae_of_ae_bind κ.aemeasurable (by rwa [hi.def])

lemma sec_memLp (hi : κ.Invariant π) {f : Ω → ℝ} (hf : MemLp f 2 π) : ∀ᵐ x ∂π, MemLp f 2 (κ x) := by
  set g := hf.1.mk f with hg
  have hgm : StronglyMeasurable g := hf.1.stronglyMeasurable_mk
  have hfg : f =ᵐ[π] g := hf.1.ae_eq_mk
  have hg2 : MemLp g 2 π := hf.ae_eq hfg
  have hgm' : Measurable fun y => ‖g y‖ₑ ^ (2 : ℝ) := hgm.enorm.pow_const _
  have h1 : ∫⁻ x, ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂κ x ∂π ≠ ⊤ := by
    rw [inv_lint hi hgm'.aemeasurable]
    exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hg2.2).ne
  filter_upwards [ae_lt_top hgm'.lintegral_kernel h1, inv_ae hi hfg] with x hx hx3
  refine MemLp.ae_eq (f := g) (Filter.EventuallyEq.symm hx3) ⟨hgm.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top]
  simpa using hx

lemma kf_aesm (hi : κ.Invariant π) {f : Ω → ℝ} (hf : AEStronglyMeasurable f π) :
    AEStronglyMeasurable (fun x => ∫ y, f y ∂κ x) π := by
  refine ⟨fun x => ∫ y, hf.mk f y ∂κ x, hf.stronglyMeasurable_mk.integral_kernel, ?_⟩
  filter_upwards [inv_ae hi hf.ae_eq_mk] with x hx
  exact integral_congr_ae hx

/-- Jensen for one kernel section. -/
lemma jensen {f : Ω → ℝ} {ρ : Measure Ω} [IsProbabilityMeasure ρ] (hf : MemLp f 2 ρ) :
    (∫ y, f y ∂ρ) ^ 2 ≤ ∫ y, f y ^ 2 ∂ρ := by
  have h1 := hf.integrable (by norm_num)
  have h2 := hf.integrable_sq
  have h3 : 0 ≤ ∫ y, (f y - ∫ z, f z ∂ρ) ^ 2 ∂ρ := integral_nonneg fun _ => sq_nonneg _
  have h4 : ∫ y, (f y - ∫ z, f z ∂ρ) ^ 2 ∂ρ = ∫ y, f y ^ 2 ∂ρ - (∫ z, f z ∂ρ) ^ 2 := by
    set a := ∫ z, f z ∂ρ with ha
    have : ∀ y, (f y - a) ^ 2 = f y ^ 2 - 2 * a * f y + a ^ 2 := fun y => by ring
    simp only [this]
    have i1 : Integrable (fun y => f y ^ 2 - 2 * a * f y) ρ := h2.sub (h1.const_mul _)
    rw [integral_add i1 (integrable_const _), integral_sub h2 (h1.const_mul _),
      integral_const_mul, ← ha]
    simp; ring
  linarith

lemma ofReal_sq_int {f : Ω → ℝ} {ρ : Measure Ω} (hf : MemLp f 2 ρ) :
    ENNReal.ofReal (∫ y, f y ^ 2 ∂ρ) = ∫⁻ y, ENNReal.ofReal (f y ^ 2) ∂ρ :=
  ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _)

lemma kf_lint (hi : κ.Invariant π) {f : Ω → ℝ} (hf : MemLp f 2 π) :
    ∫⁻ x, ENNReal.ofReal ((∫ y, f y ∂κ x) ^ 2) ∂π ≤ ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂π := by
  rw [← inv_lint hi (hf.1.aemeasurable.pow_const 2).ennreal_ofReal]
  refine lintegral_mono_ae ?_
  filter_upwards [sec_memLp hi hf] with x hx
  rw [← ofReal_sq_int hx]
  exact ENNReal.ofReal_le_ofReal (jensen hx)

lemma memLp_of_lint {f : Ω → ℝ} {ρ : Measure Ω} (hf : AEStronglyMeasurable f ρ)
    (h : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ρ < ⊤) : MemLp f 2 ρ := by
  rw [memLp_two_iff_integrable_sq hf]
  refine ⟨(hf.aemeasurable.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)]
  exact h

lemma lint_lt {f : Ω → ℝ} {ρ : Measure Ω} (hf : MemLp f 2 ρ) : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ρ < ⊤ := by
  rw [← ofReal_sq_int hf]; exact ENNReal.ofReal_lt_top

lemma kf_memLp (hi : κ.Invariant π) {f : Ω → ℝ} (hf : MemLp f 2 π) : MemLp (fun x => ∫ y, f y ∂κ x) 2 π :=
  memLp_of_lint (kf_aesm hi hf.1) ((kf_lint hi hf).trans_lt (lint_lt hf))

lemma kf_sq (hi : κ.Invariant π) {f : Ω → ℝ} (hf : MemLp f 2 π) :
    ∫ x, (∫ y, f y ∂κ x) ^ 2 ∂π ≤ ∫ x, f x ^ 2 ∂π := by
  have h := kf_lint hi hf
  rw [← ofReal_sq_int hf, ← ofReal_sq_int (kf_memLp hi hf)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp h

lemma bind_int (ρ : Measure Ω) {f : Ω → ℝ} (hf : Integrable f (ρ.bind κ)) :
    ∫ x, f x ∂(ρ.bind κ) = ∫ x, ∫ y, f y ∂κ x ∂ρ := by
  have h := Kernel.integral_comp (η := κ) (κ := Kernel.const Unit ρ) (a := ()) (f := f)
    (by rwa [Kernel.comp_apply, Kernel.const_apply])
  rwa [Kernel.comp_apply, Kernel.const_apply] at h

lemma kf_mean (hi : κ.Invariant π) {f : Ω → ℝ} (hf : Integrable f π) : ∫ x, ∫ y, f y ∂κ x ∂π = ∫ x, f x ∂π := by
  have h := bind_int (κ := κ) π (f := f) (by rwa [hi.def])
  rw [hi.def] at h
  exact h.symm

/-- The norm in `L²` through integrals of squares. -/
lemma Lp_norm_sq (f : Lp ℝ 2 π) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂π := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [sq]

lemma toLp_norm_sq {f : Ω → ℝ} (hf : MemLp f 2 π) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂π := by
  rw [Lp_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx; rw [hx]

/-- The operator `f ↦ ∫ f(y) κ(x, dy)` on `L²(π)`. -/
noncomputable def Kop (κ : Kernel Ω Ω) [IsMarkovKernel κ] (π : Measure Ω) [IsProbabilityMeasure π] (hi : κ.Invariant π) :
    Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π :=
  LinearMap.mkContinuous
    { toFun := fun f => (kf_memLp hi (Lp.memLp f)).toLp (fun x => ∫ y, f y ∂κ x)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [inv_ae hi (Lp.coeFn_add f g), sec_memLp hi (Lp.memLp f), sec_memLp hi (Lp.memLp g)] with x h1 h2 h3
        rw [integral_congr_ae h1]
        exact integral_add (h2.integrable (by norm_num)) (h3.integrable (by norm_num))
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [inv_ae hi (Lp.coeFn_smul c f)] with x h1
        rw [integral_congr_ae h1]
        exact integral_const_mul _ _ } 1 (fun f => by
      rw [one_mul]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      change ‖(kf_memLp hi (Lp.memLp f)).toLp (fun x => ∫ y, f y ∂κ x)‖ ^ 2 ≤ _
      rw [toLp_norm_sq, Lp_norm_sq]
      exact kf_sq hi (Lp.memLp f))

lemma Kop_coe (hi : κ.Invariant π) (f : Lp ℝ 2 π) : Kop κ π hi f =ᵐ[π] fun x => ∫ y, f y ∂κ x :=
  (kf_memLp hi (Lp.memLp f)).coeFn_toLp

lemma Kop_norm (hi : κ.Invariant π) (f : Lp ℝ 2 π) : ‖Kop κ π hi f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  change ‖(kf_memLp hi (Lp.memLp f)).toLp (fun x => ∫ y, f y ∂κ x)‖ ^ 2 ≤ _
  rw [toLp_norm_sq, Lp_norm_sq]
  exact kf_sq hi (Lp.memLp f)


lemma inner_toLp {f g : Ω → ℝ} (hf : MemLp f 2 π) (hg : MemLp g 2 π) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂π := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]; simp [mul_comm]

lemma inner_Lp (f g : Lp ℝ 2 π) : ⟪f, g⟫ = ∫ x, f x * g x ∂π := by
  rw [L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_comm])

/-- The constant one. -/
noncomputable def on (π : Measure Ω) [IsProbabilityMeasure π] : Lp ℝ 2 π := (memLp_const (1 : ℝ)).toLp (fun _ => 1)

lemma on_coe : on π =ᵐ[π] fun _ => 1 := (memLp_const (1 : ℝ)).coeFn_toLp

lemma inner_on (f : Lp ℝ 2 π) : ⟪on π, f⟫ = ∫ x, f x ∂π := by
  rw [inner_Lp]
  refine integral_congr_ae ?_
  filter_upwards [on_coe (π := π)] with x hx; rw [hx, one_mul]

/-- Multiplication by the indicator of a set. -/
noncomputable def Mop (π : Measure Ω) [IsProbabilityMeasure π] (A : Set Ω) (hA : MeasurableSet A) :
    Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).indicator hA).toLp (A.indicator f)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add f g] with x h1
        have h2 : (f + g : Lp ℝ 2 π) x = f x + g x := h1
        by_cases hx : x ∈ A
        · simp only [Pi.add_apply, Set.indicator_of_mem hx]; exact h2
        · simp [hx]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c f] with x h1
        by_cases hx : x ∈ A <;> simp [hx, h1] } 1 (fun f => by
      rw [one_mul]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [((Lp.memLp f).indicator hA).coeFn_toLp] with x hx
      change ‖(((Lp.memLp f).indicator hA).toLp (A.indicator f)) x‖ ≤ _
      rw [hx]; exact norm_indicator_le_norm_self _ _)

lemma Mop_coe (A : Set Ω) (hA : MeasurableSet A) (f : Lp ℝ 2 π) : Mop π A hA f =ᵐ[π] A.indicator f :=
  ((Lp.memLp f).indicator hA).coeFn_toLp

/-- The transfer operator on densities. -/
noncomputable def Pop (κ : Kernel Ω Ω) [IsMarkovKernel κ] (π : Measure Ω) [IsProbabilityMeasure π] (hi : κ.Invariant π) :
    Lp ℝ 2 π →L[ℝ] Lp ℝ 2 π := ContinuousLinearMap.adjoint (Kop κ π hi)

lemma Pop_inner (hi : κ.Invariant π) (f g : Lp ℝ 2 π) : ⟪Pop κ π hi f, g⟫ = ⟪f, Kop κ π hi g⟫ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

lemma Kop_on (hi : κ.Invariant π) : Kop κ π hi (on π) = on π := by
  refine Lp.ext ?_
  filter_upwards [Kop_coe hi (on π), inv_ae hi (on_coe (π := π)), on_coe (π := π)] with x h1 h2 h3
  rw [h1, h3, integral_congr_ae h2]; simp

lemma Kop_mean (hi : κ.Invariant π) (f : Lp ℝ 2 π) : ⟪on π, Kop κ π hi f⟫ = ⟪on π, f⟫ := by
  rw [inner_on, inner_on, integral_congr_ae (Kop_coe hi f)]
  exact kf_mean hi ((Lp.memLp f).integrable (by norm_num))

lemma Pop_on (hi : κ.Invariant π) : Pop κ π hi (on π) = on π :=
  ext_inner_right ℝ fun g => by rw [Pop_inner, Kop_mean]

lemma Pop_mean (hi : κ.Invariant π) (f : Lp ℝ 2 π) : ⟪on π, Pop κ π hi f⟫ = ⟪on π, f⟫ := by
  rw [real_inner_comm, Pop_inner, Kop_on, real_inner_comm]

/-- The density of the law after one step. -/
lemma Pop_dens (hi : κ.Invariant π) (f : Lp ℝ 2 π) (hf : 0 ≤ f) {A : Set Ω} (hA : MeasurableSet A) :
    ∫ x in A, Pop κ π hi f x ∂π = ∫ x, f x * (κ x).real A ∂π := by
  have hAm : MemLp (A.indicator fun _ => (1 : ℝ)) 2 π := (memLp_const (1 : ℝ)).indicator hA
  have h1 : ⟪Pop κ π hi f, hAm.toLp _⟫ = ∫ x in A, Pop κ π hi f x ∂π := by
    rw [inner_Lp, ← integral_indicator hA]
    refine integral_congr_ae ?_
    filter_upwards [hAm.coeFn_toLp] with x hx
    rw [hx]; by_cases h : x ∈ A <;> simp [h]
  rw [← h1, Pop_inner, inner_Lp]
  refine integral_congr_ae ?_
  filter_upwards [Kop_coe hi (hAm.toLp _), inv_ae hi hAm.coeFn_toLp] with x hx hx2
  rw [hx, integral_congr_ae hx2, integral_indicator hA]; simp [Measure.real]

lemma Pop_pos (hi : κ.Invariant π) (f : Lp ℝ 2 π) (hf : 0 ≤ f) : 0 ≤ Pop κ π hi f := by
  rw [← Lp.coeFn_nonneg]
  refine ae_nonneg_of_forall_setIntegral_nonneg ((Lp.memLp _).integrable (by norm_num)) fun A hA _ => ?_
  rw [Pop_dens hi f hf hA]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(Lp.coeFn_nonneg f).mpr hf] with x hx
  exact mul_nonneg hx measureReal_nonneg

/-- One step of the chain acts on densities as the transfer operator. -/
lemma bind_dens (hi : κ.Invariant π) (f : Lp ℝ 2 π) (hf : 0 ≤ f) :
    (π.withDensity fun x => ENNReal.ofReal (f x)).bind κ = π.withDensity fun x => ENNReal.ofReal (Pop κ π hi f x) := by
  have hf' := (Lp.coeFn_nonneg f).mpr hf
  have hP' := (Lp.coeFn_nonneg _).mpr (Pop_pos hi f hf)
  have hfm : Measurable (fun x => ENNReal.ofReal (f x)) := (Lp.stronglyMeasurable f).measurable.ennreal_ofReal
  refine Measure.ext fun A hA => ?_
  rw [Measure.bind_apply hA κ.aemeasurable, withDensity_apply _ hA,
    lintegral_withDensity_eq_lintegral_mul _ hfm (κ.measurable_coe hA),
    ← ofReal_integral_eq_lintegral_ofReal ((Lp.memLp _).integrable (by norm_num)).integrableOn
      (ae_restrict_of_ae hP'), Pop_dens hi f hf hA, ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_congr_ae ?_
    filter_upwards [hf'] with x hx
    rw [ENNReal.ofReal_mul hx, Pi.mul_apply, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · refine ((Lp.memLp f).integrable (by norm_num)).mul_bdd (c := 1)
      (κ.measurable_coe hA).ennreal_toReal.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  · filter_upwards [hf'] with x hx
    exact mul_nonneg hx measureReal_nonneg

/-- The concrete operators satisfy the abstract hypotheses. -/
lemma setup (hi : κ.Invariant π) {H : Set Ω} (hH : MeasurableSet H) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1 / 8) (hmix : ∀ f : Lp ℝ 2 π, ⟪on π, f⟫ = 0 → ‖((Kop κ π hi) ^ m) f‖ ≤ θ * ‖f‖)
    (hs : m * √(π.real H) ≤ 1 / 64) :
    Setup (on π) (Pop κ π hi) (Mop π Hᶜ hH.compl) (√(π.real H)) θ m where
  pos f g hf hg := by
    rw [inner_Lp]
    refine integral_nonneg_of_ae ?_
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf, (Lp.coeFn_nonneg g).mpr hg] with x h1 h2
    exact mul_nonneg h1 h2
  smul a f ha hf := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf, Lp.coeFn_smul a f] with x h1 h2
    rw [h2]; exact mul_nonneg ha h1
  e0 := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [on_coe (π := π)] with x hx; rw [hx]; exact zero_le_one
  e1 := by
    have : ‖on π‖ ^ 2 = 1 := by
      rw [Lp_norm_sq, integral_congr_ae (g := fun _ => 1)]
      · simp
      · filter_upwards [on_coe (π := π)] with x hx; rw [hx]; norm_num
    nlinarith [norm_nonneg (on π)]
  Pn f := by
    have h1 : ‖Pop κ π hi f‖ * ‖Pop κ π hi f‖ ≤ ‖f‖ * ‖Pop κ π hi f‖ := by
      rw [← real_inner_self_eq_norm_mul_norm, Pop_inner]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (Kop_norm hi _) (norm_nonneg _))
    by_contra hn
    push Not at hn
    have h2 : 0 < ‖Pop κ π hi f‖ := (norm_nonneg _).trans_lt hn
    exact absurd (le_of_mul_le_mul_right h1 h2) (not_le.mpr hn)
  Pp := Pop_pos hi
  Pe := Pop_on hi
  Pi := Pop_mean hi
  M0 f hf := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf, Mop_coe Hᶜ hH.compl f] with x h1 h2
    rw [h2]; exact Set.indicator_apply_nonneg fun _ => h1
  M1 f hf := by
    rw [← Lp.coeFn_le]
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf, Mop_coe Hᶜ hH.compl f] with x h1 h2
    rw [h2]; exact Set.indicator_le_self' (fun _ _ => h1) x
  Ms f g := by
    rw [inner_Lp, inner_Lp]
    refine integral_congr_ae ?_
    filter_upwards [Mop_coe Hᶜ hH.compl f, Mop_coe Hᶜ hH.compl g] with x h1 h2
    rw [h1, h2]; by_cases h : x ∈ Hᶜ <;> simp [h]
  Mi f := by
    refine Lp.ext ?_
    filter_upwards [Mop_coe Hᶜ hH.compl (Mop π Hᶜ hH.compl f), Mop_coe Hᶜ hH.compl f] with x h1 h2
    rw [h1, h2]; by_cases h : x ∈ Hᶜ
    · rw [Set.indicator_of_mem h, h2]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  Mn f := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [Mop_coe Hᶜ hH.compl f] with x hx
    rw [hx]; exact norm_indicator_le_norm_self _ _
  de := by
    refine le_of_eq ((Real.sqrt_eq_iff_mul_self_eq measureReal_nonneg (norm_nonneg _)).mpr ?_).symm
    rw [← sq, Lp_norm_sq, ← integral_indicator_one hH]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (on π) (Mop π Hᶜ hH.compl (on π)), Mop_coe Hᶜ hH.compl (on π), on_coe (π := π)]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    by_cases h : x ∈ H
    · have h' : x ∉ Hᶜ := fun h2 => h2 h
      rw [Set.indicator_of_notMem h', Set.indicator_of_mem h]; simp
    · have h' : x ∈ Hᶜ := h
      rw [Set.indicator_of_mem h', h3, Set.indicator_of_notMem h]; simp
  mix f hf := by
    set K := Kop κ π hi with hK
    have hP : ∀ (k : ℕ) (f g : Lp ℝ 2 π), ⟪(Pop κ π hi ^ k) f, g⟫ = ⟪f, (K ^ k) g⟫ := by
      intro k
      induction k with
      | zero => intro f g; simp
      | succ k ih =>
        intro f g
        rw [pow_succ, pow_succ']
        change ⟪(Pop κ π hi ^ k) (Pop κ π hi f), g⟫ = ⟪f, K ((K ^ k) g)⟫
        rw [ih, Pop_inner]
    have hKe : ∀ k : ℕ, (K ^ k) (on π) = on π := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ']; change K ((K ^ k) (on π)) = _; rw [ih, Kop_on]
    set g := (Pop κ π hi ^ m) f with hg
    have h1 : ⟪on π, g⟫ = 0 := by rw [real_inner_comm, hg, hP, hKe, real_inner_comm, hf]
    have h2 : ‖g‖ * ‖g‖ ≤ (θ * ‖f‖) * ‖g‖ := by
      rw [← real_inner_self_eq_norm_mul_norm]
      conv_lhs => rw [hg, hP]
      refine (real_inner_le_norm _ _).trans ?_
      have := mul_le_mul_of_nonneg_left (hmix g h1) (norm_nonneg f)
      rw [← hg]; linarith
    by_contra hn
    push Not at hn
    have h3 : 0 < ‖g‖ := lt_of_le_of_lt (mul_nonneg h0 (norm_nonneg _)) hn
    exact absurd (le_of_mul_le_mul_right h2 h3) (not_le.mpr hn)
  m1 := hm
  th0 := h0
  th := h1
  et := hs
end koop


section quasi
variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel Ω Ω} [IsMarkovKernel κ] {π : Measure Ω} [IsProbabilityMeasure π]

/-- Move, then remove the mass in the hole. -/
noncomputable def kill (κ : Kernel Ω Ω) (H : Set Ω) (ν : Measure Ω) : Measure Ω := (ν.bind κ).restrict Hᶜ

lemma kill_smul (H : Set Ω) (c : ENNReal) (ν : Measure Ω) : kill κ H (c • ν) = c • kill κ H ν := by
  have h : (c • ν).bind κ = c • ν.bind κ := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.bind_apply hA κ.aemeasurable, Measure.smul_apply, Measure.bind_apply hA κ.aemeasurable,
      lintegral_smul_measure]
  rw [kill, h, Measure.restrict_smul, kill]

lemma kill_iter (H : Set Ω) {c : ℝ} (hc : 0 ≤ c) {ν : Measure Ω} (h : kill κ H ν = ENNReal.ofReal c • ν) (n : ℕ) :
    (kill κ H)^[n] ν = ENNReal.ofReal (c ^ n) • ν := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, kill_smul, h, smul_smul, ← ENNReal.ofReal_mul (pow_nonneg hc n), pow_succ]

lemma wd_restrict {H : Set Ω} (hH : MeasurableSet H) (f : Lp ℝ 2 π) :
    (π.withDensity fun x => ENNReal.ofReal (f x)).restrict Hᶜ =
      π.withDensity fun x => ENNReal.ofReal (Mop π Hᶜ hH.compl f x) := by
  rw [restrict_withDensity hH.compl, ← withDensity_indicator hH.compl]
  refine withDensity_congr_ae ?_
  filter_upwards [Mop_coe Hᶜ hH.compl f] with x hx
  rw [hx]; by_cases h : x ∈ Hᶜ <;> simp [h]

lemma wd_smul {c : ℝ} (hc : 0 ≤ c) (f : Lp ℝ 2 π) :
    π.withDensity (fun x => ENNReal.ofReal ((c • f : Lp ℝ 2 π) x)) =
      ENNReal.ofReal c • π.withDensity fun x => ENNReal.ofReal (f x) := by
  rw [← withDensity_smul _ (Lp.stronglyMeasurable f).measurable.ennreal_ofReal]
  refine withDensity_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with x hx
  rw [hx]; exact ENNReal.ofReal_mul hc

lemma wd_inj {f g : Lp ℝ 2 π} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h : π.withDensity (fun x => ENNReal.ofReal (f x)) = π.withDensity fun x => ENNReal.ofReal (g x)) : f = g := by
  have h1 := (withDensity_eq_iff_of_sigmaFinite (Lp.stronglyMeasurable f).measurable.ennreal_ofReal.aemeasurable
    (Lp.stronglyMeasurable g).measurable.ennreal_ofReal.aemeasurable).mp h
  refine Lp.ext ?_
  filter_upwards [h1, (Lp.coeFn_nonneg f).mpr hf, (Lp.coeFn_nonneg g).mpr hg] with x h2 h3 h4
  exact (ENNReal.ofReal_eq_ofReal_iff h3 h4).mp h2

lemma wd_mass {f : Lp ℝ 2 π} (hf : 0 ≤ f) :
    (π.withDensity fun x => ENNReal.ofReal (f x)) Set.univ = ENNReal.ofReal ⟪on π, f⟫ := by
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, inner_on,
    ofReal_integral_eq_lintegral_ofReal ((Lp.memLp f).integrable (by norm_num)) ((Lp.coeFn_nonneg f).mpr hf)]

lemma dist_on {f : Ω → ℝ} {F : Lp ℝ 2 π} (h : F =ᵐ[π] f) : ∫ x, (f x - 1) ^ 2 ∂π = ‖F - on π‖ ^ 2 := by
  rw [Lp_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [h, on_coe (π := π), Lp.coeFn_sub F (on π)] with x h1 h2 h3
  rw [h3, Pi.sub_apply, h1, h2]

theorem quasi_main (hi : κ.Invariant π) {H : Set Ω} (hH : MeasurableSet H) {m : ℕ} (hm : 1 ≤ m) {θ : ℝ} (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1 / 8) (hmix : ∀ f : Lp ℝ 2 π, ⟪on π, f⟫ = 0 → ‖((Kop κ π hi) ^ m) f‖ ≤ θ * ‖f‖)
    (hs : m * √(π.real H) ≤ 1 / 64) :
    ∃ (s : ℝ) (φ ψ : Ω → ℝ), 1 - 529 * m ^ 2 * π.real H ≤ s ∧ s ≤ 1 ∧
      (Measurable φ ∧ (∀ x, 0 ≤ φ x) ∧
        (IsProbabilityMeasure (π.withDensity fun x => ENNReal.ofReal (φ x)) ∧ 0 < s ∧ ∀ n : ℕ,
          (kill κ H)^[n] (π.withDensity fun x => ENNReal.ofReal (φ x)) =
            ENNReal.ofReal (s ^ n) • π.withDensity fun x => ENNReal.ofReal (φ x)) ∧
        MemLp φ 2 π ∧ ∫ x, (φ x - 1) ^ 2 ∂π ≤ 529 * m ^ 2 * π.real H) ∧
      (∀ (s' : ℝ) (φ' : Ω → ℝ), Measurable φ' → (∀ x, 0 ≤ φ' x) → MemLp φ' 2 π →
        (IsProbabilityMeasure (π.withDensity fun x => ENNReal.ofReal (φ' x)) ∧ 0 < s' ∧ ∀ n : ℕ,
          (kill κ H)^[n] (π.withDensity fun x => ENNReal.ofReal (φ' x)) =
            ENNReal.ofReal (s' ^ n) • π.withDensity fun x => ENNReal.ofReal (φ' x)) →
        1 - 1 / (8 * m) ≤ s' → s' = s ∧ φ' =ᵐ[π] φ) ∧
      (Measurable ψ ∧ (∀ x, 0 ≤ ψ x) ∧ ∫ x, ψ x ∂π = 1 ∧
        ((π.withDensity fun x => ENNReal.ofReal (ψ x)).restrict Hᶜ).bind κ =
          ENNReal.ofReal s • (π.withDensity fun x => ENNReal.ofReal (ψ x)) ∧
        MemLp ψ 2 π ∧ ∫ x, (ψ x - 1) ^ 2 ∂π ≤ 529 * m ^ 2 * π.real H) := by
  have S := setup hi hH hm h0 h1 hmix hs
  obtain ⟨Φ, s, p0, p1, p2, p3, p4, p5, p6, p7⟩ := abstract_main S
  set δ := √(π.real H) with hδ
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ2 : δ ^ 2 = π.real H := Real.sq_sqrt measureReal_nonneg
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs0 : 0 < s := by linarith
  set M := Mop π Hᶜ hH.compl with hM
  set P := Pop κ π hi with hP
  have hδm : δ ≤ m * δ := by nlinarith
  have hMΦ : 0 ≤ M Φ := S.M0 Φ p0
  -- the two functions
  set F : Lp ℝ 2 π := s⁻¹ • M Φ with hF
  have hF0 : 0 ≤ F := S.smul _ _ (inv_nonneg.mpr hs0.le) hMΦ
  have rep : ∀ G : Lp ℝ 2 π, 0 ≤ G → G =ᵐ[π] fun x => max (G x) 0 := fun G hG => by
    filter_upwards [(Lp.coeFn_nonneg G).mpr hG] with x hx
    exact (max_eq_left hx).symm
  have repw : ∀ G : Lp ℝ 2 π, (π.withDensity fun x => ENNReal.ofReal (max (G x) 0)) =
      π.withDensity fun x => ENNReal.ofReal (G x) := fun G => by
    congr 1; funext x
    rcases le_total 0 (G x) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  have hPF : P F = Φ := by rw [hF, map_smul, p3, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  have hsF : s • F = M Φ := by rw [hF, smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  have hkF : kill κ H (π.withDensity fun x => ENNReal.ofReal (F x)) =
      ENNReal.ofReal s • π.withDensity fun x => ENNReal.ofReal (F x) := by
    rw [kill, bind_dens hi F hF0, ← hP, hPF, wd_restrict hH, ← hM, ← hsF, wd_smul hs0.le]
  have hF1 : ⟪on π, F⟫ = 1 := by
    rw [← S.Pi, hPF, p1]
  have hprob : ∀ G : Lp ℝ 2 π, 0 ≤ G → (IsProbabilityMeasure (π.withDensity fun x => ENNReal.ofReal (G x)) ↔ ⟪on π, G⟫ = 1) := by
    intro G hG
    rw [isProbabilityMeasure_iff, wd_mass hG, ← ENNReal.ofReal_one,
      ENNReal.ofReal_eq_ofReal_iff (S.pos _ _ S.e0 hG) zero_le_one]
  have hh0 : 0 ≤ (m : ℝ) ^ 2 * π.real H := mul_nonneg (sq_nonneg _) measureReal_nonneg
  have hnF : ‖F - on π‖ ≤ 23 * (m * δ) := by
    have e1 : F - on π = s⁻¹ • (M (Φ - on π) - (on π - M (on π)) + (1 - s) • on π) := by
      rw [map_sub, hF]
      have : on π = s⁻¹ • (s • on π) := by rw [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
      nth_rw 1 [this]
      rw [← smul_sub, sub_smul, one_smul]; congr 1; abel
    have hinv : s⁻¹ ≤ 2 := by rw [inv_le_comm₀ hs0 two_pos]; linarith
    rw [e1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs0.le)]
    have e2 : ‖M (Φ - on π) - (on π - M (on π)) + (1 - s) • on π‖ ≤ 10 * (m * δ) + δ + 11 * m * δ ^ 2 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((S.Mn _).trans p2) S.de)) ?_)
      rw [norm_smul, S.e1, mul_one, Real.norm_of_nonneg (by linarith)]; linarith
    have e3 : 11 * m * δ ^ 2 ≤ 11 / 64 * (m * δ) := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m) hδ0]
    calc s⁻¹ * _ ≤ 2 * (10 * (m * δ) + δ + 11 * m * δ ^ 2) :=
          mul_le_mul hinv e2 (norm_nonneg _) (by norm_num)
      _ ≤ 23 * (m * δ) := by linarith
  have sqb : ∀ t : ℝ, 0 ≤ t → t ≤ 23 * (m * δ) → t ^ 2 ≤ 529 * m ^ 2 * π.real H := fun t ht h => by
    calc t ^ 2 ≤ (23 * (m * δ)) ^ 2 := pow_le_pow_left₀ ht h 2
      _ = 529 * m ^ 2 * δ ^ 2 := by ring
      _ = _ := by rw [hδ2]
  have hmδ : 0 ≤ m * δ := mul_nonneg (by linarith) hδ0
  refine ⟨s, fun x => max (F x) 0, fun x => max (Φ x) 0, ?_, p4, ⟨?_, fun x => le_max_right _ _, ?_, ?_, ?_⟩, ?_,
    ⟨?_, fun x => le_max_right _ _, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hδ2]
    have : (m : ℝ) * δ ^ 2 ≤ m ^ 2 * δ ^ 2 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m) (sq_nonneg δ)]
    nlinarith [sq_nonneg δ]
  · exact (Lp.stronglyMeasurable F).measurable.max measurable_const
  · rw [repw]
    exact ⟨(hprob F hF0).mpr hF1, hs0, kill_iter H hs0.le hkF⟩
  · exact (Lp.memLp F).ae_eq (rep F hF0)
  · rw [dist_on (rep F hF0)]; exact sqb _ (norm_nonneg _) hnF
  · intro s' φ' g1 g2 g3 g4 g5
    obtain ⟨g4, g6, g7⟩ := g4
    set F' := g3.toLp φ' with hF'
    have hF'0 : 0 ≤ F' := by
      rw [← Lp.coeFn_nonneg]
      filter_upwards [g3.coeFn_toLp] with x hx; rw [hx]; exact g2 x
    have hw : (π.withDensity fun x => ENNReal.ofReal (φ' x)) = π.withDensity fun x => ENNReal.ofReal (F' x) := by
      refine withDensity_congr_ae ?_
      filter_upwards [g3.coeFn_toLp] with x hx; rw [hx]
    rw [hw] at g4 g7
    have k1 := g7 1
    rw [Function.iterate_one, pow_one, kill, bind_dens hi F' hF'0, wd_restrict hH, ← wd_smul g6.le] at k1
    have k2 : M (P F') = s' • F' := wd_inj (S.M0 _ (S.Pp _ hF'0)) (S.smul _ _ g6.le hF'0) k1
    have k3 : ⟪on π, P F'⟫ = 1 := by rw [S.Pi]; exact (hprob F' hF'0).mp g4
    have k4 : P (M (P F')) = s' • P F' := by rw [k2, map_smul]
    have k5 := p7 _ _ k3 k4 g5
    have k6 : s' = s := by
      have := congrArg (fun u => ⟪on π, u⟫) (k4.symm.trans ((congrArg (fun u => P (M u)) k5).trans p3))
      simpa [inner_smul_right, k3, p1] using this
    refine ⟨k6, ?_⟩
    have k7 : F' = F := by rw [hF, ← k5, k2, ← k6, smul_smul, inv_mul_cancel₀ g6.ne', one_smul]
    have k8 : F' =ᵐ[π] φ' := g3.coeFn_toLp
    rw [k7] at k8
    exact k8.symm.trans (rep F hF0)
  · exact (Lp.stronglyMeasurable Φ).measurable.max measurable_const
  · rw [← integral_congr_ae (rep Φ p0), ← inner_on, p1]
  · rw [repw, wd_restrict hH, bind_dens hi _ hMΦ, ← hP, p3, wd_smul hs0.le]
  · exact (Lp.memLp Φ).ae_eq (rep Φ p0)
  · rw [dist_on (rep Φ p0)]; exact sqb _ (norm_nonneg _) (p2.trans (by linarith))
end quasi


section bdd
variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Bounded measurable real functions. -/
def BM (f : Ω → ℝ) : Prop := Measurable f ∧ ∃ B, ∀ x, |f x| ≤ B

lemma BM.memLp {f : Ω → ℝ} (h : BM f) (ρ : Measure Ω) [IsProbabilityMeasure ρ] : MemLp f 2 ρ := by
  obtain ⟨h1, B, h2⟩ := h
  exact MemLp.of_bound h1.aestronglyMeasurable B (Eventually.of_forall h2)

lemma BM.integ {f : Ω → ℝ} (h : BM f) (ρ : Measure Ω) [IsProbabilityMeasure ρ] : Integrable f ρ :=
  (h.memLp ρ).integrable (by norm_num)

lemma BM.sub {f g : Ω → ℝ} (h : BM f) (h' : BM g) : BM fun x => f x - g x := by
  obtain ⟨h1, B, h2⟩ := h
  obtain ⟨h3, B', h4⟩ := h'
  exact ⟨h1.sub h3, B + B', fun x => (abs_sub _ _).trans (add_le_add (h2 x) (h4 x))⟩

lemma BM.sq {f : Ω → ℝ} (h : BM f) : BM fun x => f x ^ 2 := by
  obtain ⟨h1, B, h2⟩ := h
  refine ⟨h1.pow_const 2, B ^ 2, fun x => ?_⟩
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (h2 x) 2

lemma BM.comp {f : Ω → ℝ} (h : BM f) {e : Y → Ω} (he : Measurable e) : BM fun y => f (e y) := by
  obtain ⟨h1, B, h2⟩ := h
  exact ⟨h1.comp he, B, fun y => h2 _⟩

lemma BM.ker {f : Ω × Y → ℝ} (h : BM f) (κ : Kernel Ω Y) [IsMarkovKernel κ] : BM fun x => ∫ y, f (x, y) ∂κ x := by
  obtain ⟨h1, B, h2⟩ := h
  refine ⟨(h1.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable, B, fun x => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := κ x) (f := fun y => f (x, y)) (C := B) (Eventually.of_forall fun y => h2 _)
  simpa using this

lemma BM.right {f : Ω × Y → ℝ} (h : BM f) (ρ : Measure Y) [IsProbabilityMeasure ρ] : BM fun x => ∫ y, f (x, y) ∂ρ := by
  simpa using h.ker (Kernel.const Ω ρ)

lemma swap_int {f : Ω × Y → ℝ} (h : BM f) (ρ : Measure Ω) (σ : Measure Y) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] :
    ∫ x, ∫ y, f (x, y) ∂σ ∂ρ = ∫ y, ∫ x, f (x, y) ∂ρ ∂σ :=
  integral_integral_swap (h.integ (ρ.prod σ))

lemma var_eq {f : Ω → ℝ} {ρ : Measure Ω} [IsProbabilityMeasure ρ] (hf : MemLp f 2 ρ) :
    ∫ y, (f y - ∫ z, f z ∂ρ) ^ 2 ∂ρ = ∫ y, f y ^ 2 ∂ρ - (∫ z, f z ∂ρ) ^ 2 := by
  have h1 := hf.integrable (by norm_num)
  have h2 := hf.integrable_sq
  set a := ∫ z, f z ∂ρ with ha
  have : ∀ y, (f y - a) ^ 2 = f y ^ 2 - 2 * a * f y + a ^ 2 := fun y => by ring
  simp only [this]
  have i1 : Integrable (fun y => f y ^ 2 - 2 * a * f y) ρ := h2.sub (h1.const_mul _)
  rw [integral_add i1 (integrable_const _), integral_sub h2 (h1.const_mul _), integral_const_mul, ← ha]
  simp; ring

/-- Contraction of the variance, for bounded functions. -/
def VB (θ : ℝ) (κ : Ω → Measure Ω) (π : Measure Ω) : Prop :=
  ∀ f : Ω → ℝ, BM f → ∫ x, (∫ y, f y ∂κ x) ^ 2 ∂π ≤ θ ^ 2 * ∫ x, f x ^ 2 ∂π + (1 - θ ^ 2) * (∫ x, f x ∂π) ^ 2

lemma mono_int {f g : Ω → ℝ} (hf : BM f) (hg : BM g) (ρ : Measure Ω) [IsProbabilityMeasure ρ] (h : ∀ x, f x ≤ g x) :
    ∫ x, f x ∂ρ ≤ ∫ x, g x ∂ρ := integral_mono (hf.integ ρ) (hg.integ ρ) h

lemma lin_int {f g : Ω → ℝ} (hf : BM f) (hg : BM g) (ρ : Measure Ω) [IsProbabilityMeasure ρ] (a b : ℝ) :
    ∫ x, (a * f x + b * g x) ∂ρ = a * ∫ x, f x ∂ρ + b * ∫ x, g x ∂ρ := by
  rw [integral_add ((hf.integ ρ).const_mul a) ((hg.integ ρ).const_mul b), integral_const_mul, integral_const_mul]

lemma BM.lin {f g : Ω → ℝ} (hf : BM f) (hg : BM g) (a b : ℝ) : BM fun x => a * f x + b * g x := by
  obtain ⟨h1, B, h2⟩ := hf
  obtain ⟨h3, B', h4⟩ := hg
  refine ⟨(h1.const_mul a).add (h3.const_mul b), |a| * B + |b| * B', fun x => (abs_add_le _ _).trans ?_⟩
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (h2 x) (abs_nonneg _)) (mul_le_mul_of_nonneg_left (h4 x) (abs_nonneg _))

/-- Two independent factors contract the variance as well as one. -/
lemma VB_prod {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) {κ : Kernel Ω Ω} [IsMarkovKernel κ] {π : Measure Ω} [IsProbabilityMeasure π]
    {η : Kernel Y Y} [IsMarkovKernel η] {σ : Measure Y} [IsProbabilityMeasure σ] (h1 : VB θ κ π) (h2 : VB θ η σ) :
    VB θ (fun p : Ω × Y => (κ p.1).prod (η p.2)) (π.prod σ) := by
  intro f hf
  have hθ2 : 0 ≤ 1 - θ ^ 2 := by nlinarith
  have hθ3 : 0 ≤ θ ^ 2 := sq_nonneg _
  -- the second kernel applied
  set v : Ω × Y → ℝ := fun p => ∫ y', f (p.1, y') ∂η p.2 with hv
  have hvB : BM v := by
    have h : BM fun q : (Ω × Y) × Y => f (q.1.1, q.2) := hf.comp (by fun_prop)
    simpa using h.ker (Kernel.prodMkLeft Ω η)
  have sx : ∀ {g : Ω × Y → ℝ}, BM g → ∀ x, BM fun y => g (x, y) := fun hg x => hg.comp (by fun_prop)
  have sy : ∀ {g : Ω × Y → ℝ}, BM g → ∀ y, BM fun x => g (x, y) := fun hg y => hg.comp (by fun_prop)
  have lefti : ∀ {g : Ω × Y → ℝ}, BM g → BM fun y => ∫ x, g (x, y) ∂π := fun {g} hg => by
    have h : BM fun q : Y × Ω => g (q.2, q.1) := hg.comp (by fun_prop)
    exact h.right π
  -- the two conditional means
  set a : Ω → ℝ := fun x => ∫ y, f (x, y) ∂σ with ha
  set b : Y → ℝ := fun y => ∫ x, f (x, y) ∂π with hb
  have haB : BM a := hf.right σ
  have hbB : BM b := lefti hf
  set c := ∫ x, a x ∂π with hc
  have hcb : ∫ y, b y ∂σ = c := (swap_int hf π σ).symm
  set A := ∫ x, ∫ y, f (x, y) ^ 2 ∂σ ∂π with hA
  -- the integral over the product
  have hfin : ∫ p, f p ∂(π.prod σ) = c := integral_prod _ (hf.integ _)
  have hfsq : ∫ p, f p ^ 2 ∂(π.prod σ) = A := integral_prod _ (hf.sq.integ _)
  have hKf : ∀ p : Ω × Y, ∫ q, f q ∂((κ p.1).prod (η p.2)) = ∫ x', v (x', p.2) ∂κ p.1 := fun p =>
    integral_prod _ (hf.integ _)
  have hKB : BM fun p : Ω × Y => ∫ x', v (x', p.2) ∂κ p.1 := by
    have h : BM fun q : (Ω × Y) × Ω => v (q.2, q.1.2) := hvB.comp (by fun_prop)
    simpa using h.ker (Kernel.prodMkRight Y κ)
  simp only [hKf]
  rw [hfin, hfsq, integral_prod _ (hKB.sq.integ _), swap_int hKB.sq π σ]
  -- first inequality
  have s1 : ∀ y, ∫ x, (∫ x', v (x', y) ∂κ x) ^ 2 ∂π ≤ θ ^ 2 * ∫ x, v (x, y) ^ 2 ∂π + (1 - θ ^ 2) * (∫ x, v (x, y) ∂π) ^ 2 :=
    fun y => h1 _ (sy hvB y)
  have t1 := mono_int (lefti hKB.sq) ((lefti hvB.sq).lin (lefti hvB).sq (θ ^ 2) (1 - θ ^ 2)) σ s1
  rw [lin_int (lefti hvB.sq) (lefti hvB).sq] at t1
  -- second
  have s2 : ∀ x, ∫ y, v (x, y) ^ 2 ∂σ ≤ θ ^ 2 * ∫ y, f (x, y) ^ 2 ∂σ + (1 - θ ^ 2) * a x ^ 2 := fun x => h2 _ (sx hf x)
  have t2 := mono_int (hvB.sq.right σ) ((hf.sq.right σ).lin haB.sq (θ ^ 2) (1 - θ ^ 2)) π s2
  rw [lin_int (hf.sq.right σ) haB.sq, swap_int hvB.sq π σ] at t2
  -- third
  have s3 : ∀ y, ∫ x, v (x, y) ∂π = ∫ y', b y' ∂η y := fun y => swap_int hf π (η y)
  have t3 := h2 b hbB
  rw [hcb] at t3
  -- Bessel
  have s4 : ∀ x, (a x - c) ^ 2 ≤ ∫ y, (f (x, y) - b y) ^ 2 ∂σ := fun x => by
    have := jensen (((sx hf x).sub hbB).memLp σ)
    rwa [integral_sub ((sx hf x).integ σ) (hbB.integ σ), hcb] at this
  have hfb : BM fun p : Ω × Y => f p - b p.2 := hf.sub (hbB.comp measurable_snd)
  have hcB : BM fun _ : Ω => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩
  have t4 := mono_int (haB.sub hcB).sq (hfb.sq.right σ) π s4
  rw [var_eq (haB.memLp π), swap_int hfb.sq π σ] at t4
  have s5 : ∀ y, ∫ x, (f (x, y) - b y) ^ 2 ∂π = ∫ x, f (x, y) ^ 2 ∂π - b y ^ 2 := fun y => var_eq ((sy hf y).memLp π)
  simp only [s5] at t4
  rw [integral_sub ((lefti hf.sq).integ σ) (hbB.sq.integ σ), ← swap_int hf.sq π σ, ← hc] at t4
  simp only [s3] at t1
  refine t1.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left t2 hθ3, mul_le_mul_of_nonneg_left t3 hθ2,
    mul_le_mul_of_nonneg_left t4 (mul_nonneg hθ3 hθ2)]
end bdd


section prod
variable {X : Type*} [MeasurableSpace X]

lemma lint_pi : ∀ {N : ℕ} (μ : Fin N → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (g : Fin N → X → ENNReal),
    (∀ i, Measurable (g i)) → ∫⁻ x, ∏ i, g i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ y, g i y ∂μ i := by
  intro N
  induction N with
  | zero => intro μ _ g _; simp
  | succ n ih =>
    intro μ _ g hg
    have h := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← h.map_eq, lintegral_map_equiv, Fin.prod_univ_succ, ← ih (fun i => μ i.succ) (fun i => g i.succ) (fun i => hg _)]
    have hm : Measurable fun x : Fin n → X => ∏ i, g i.succ (x i) :=
      Finset.measurable_prod _ fun i _ => (hg _).comp (measurable_pi_apply i)
    rw [← lintegral_prod_mul (hg 0).aemeasurable hm.aemeasurable]
    refine lintegral_congr fun p => ?_
    rw [Fin.prod_univ_succ]
    simp [MeasurableEquiv.piFinSuccAbove]

/-- `N` independent copies of a kernel. -/
noncomputable def piK (κ : Kernel X X) [IsMarkovKernel κ] (N : ℕ) : Kernel (Fin N → X) (Fin N → X) where
  toFun x := Measure.pi fun i => κ (x i)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
      (isPiSystem_pi) ?_
    rintro _ ⟨s, hs, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => (κ.measurable_coe (hs i (Set.mem_univ i))).comp (measurable_pi_apply i)

lemma piK_apply (κ : Kernel X X) [IsMarkovKernel κ] (N : ℕ) (x : Fin N → X) : piK κ N x = Measure.pi fun i => κ (x i) := rfl

instance (κ : Kernel X X) [IsMarkovKernel κ] (N : ℕ) : IsMarkovKernel (piK κ N) :=
  ⟨fun x => by rw [piK_apply]; infer_instance⟩

lemma pi_bind (κ : Kernel X X) [IsMarkovKernel κ] {N : ℕ} (μ : Fin N → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).bind (piK κ N) = Measure.pi fun i => (μ i).bind κ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.bind_apply (MeasurableSet.univ_pi hs) (piK κ N).aemeasurable]
  simp only [piK_apply, Measure.pi_pi]
  rw [lint_pi μ (fun i y => κ y (s i)) fun i => κ.measurable_coe (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.bind_apply (hs i) κ.aemeasurable]

instance powM (κ : Kernel X X) [IsMarkovKernel κ] (k : ℕ) : IsMarkovKernel (κ ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | succ k ih => rw [pow_succ]; exact inferInstanceAs (IsMarkovKernel ((κ ^ k) ∘ₖ κ))

lemma piK_pow (κ : Kernel X X) [IsMarkovKernel κ] (N k : ℕ) : (piK κ N) ^ k = piK (κ ^ k) N := by
  induction k with
  | zero =>
    refine Kernel.ext fun x => ?_
    rw [piK_apply]
    simp only [pow_zero]
    change Measure.dirac x = Measure.pi fun i => Measure.dirac (x i)
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
    simp only [Measure.dirac_apply' _ (hs _)]
    by_cases h : ∀ i, x i ∈ s i
    · rw [Set.indicator_of_mem (by simpa using h)]
      simp [Set.indicator_of_mem (h _)]
    · have h' : x ∉ Set.univ.pi s := by simpa using h
      push Not at h
      obtain ⟨i, hi⟩ := h
      rw [Set.indicator_of_notMem h']
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  | succ k ih =>
    refine Kernel.ext fun x => ?_
    rw [pow_succ', ih, piK_apply]
    change ((piK κ N) ∘ₖ (piK (κ ^ k) N)) x = _
    rw [Kernel.comp_apply, piK_apply, pi_bind]
    congr 1; funext i
    rw [pow_succ']; exact (Kernel.comp_apply _ _ _).symm

lemma piK_inv {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} [IsProbabilityMeasure π] (hi : κ.Invariant π) (N : ℕ) :
    (piK κ N).Invariant (Measure.pi fun _ : Fin N => π) := by
  change (Measure.pi fun _ : Fin N => π).bind (piK κ N) = _
  rw [pi_bind, hi.def]

lemma VB_pi {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} [IsProbabilityMeasure π]
    (h : VB θ κ π) : ∀ N : ℕ, VB θ (piK κ N) (Measure.pi fun _ : Fin N => π) := by
  intro N
  induction N with
  | zero =>
    intro f hf
    have h1 : ∀ x : Fin 0 → X, f x = f default := fun x => by rw [Subsingleton.elim x default]
    simp only [h1]
    simp
    linarith
  | succ n ih =>
    intro f hf
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0 with he
    have mp : ∀ μ : Fin (n + 1) → Measure X, (∀ i, IsProbabilityMeasure (μ i)) → ∀ g : (Fin (n + 1) → X) → ℝ,
        ∫ x, g x ∂Measure.pi μ = ∫ p, g (e.symm p) ∂((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) := by
      intro μ hμ g
      rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq, integral_map_equiv]
      rfl
    have h2 := VB_prod hθ0 hθ h ih (fun p => f (e.symm p)) (hf.comp e.symm.measurable)
    rw [mp _ (fun _ => inferInstance), mp _ (fun _ => inferInstance), mp _ (fun _ => inferInstance)]
    convert h2 using 4 with p
    rw [piK_apply, mp _ (fun _ => inferInstance)]
    rfl
end prod

section toL2
variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel Ω Ω} [IsMarkovKernel κ] {π : Measure Ω} [IsProbabilityMeasure π]

lemma Kop_pow_bdd (hi : κ.Invariant π) {f : Ω → ℝ} (hf : BM f) (k : ℕ) :
    ((Kop κ π hi) ^ k) ((hf.memLp π).toLp f) =ᵐ[π] fun x => ∫ y, f y ∂(κ ^ k) x := by
  induction k with
  | zero =>
    filter_upwards [(hf.memLp π).coeFn_toLp] with x hx
    rw [pow_zero, pow_zero]
    change (((hf.memLp π).toLp f : Lp ℝ 2 π) : Ω → ℝ) x = ∫ y, f y ∂Measure.dirac x
    rw [integral_dirac' _ _ hf.1.stronglyMeasurable, hx]
  | succ k ih =>
    rw [pow_succ']
    change Kop κ π hi (((Kop κ π hi) ^ k) ((hf.memLp π).toLp f)) =ᵐ[π] _
    filter_upwards [Kop_coe hi (((Kop κ π hi) ^ k) ((hf.memLp π).toLp f)), inv_ae hi ih] with x h1 h2
    rw [h1, integral_congr_ae h2, pow_succ]
    change _ = ∫ y, f y ∂((κ ^ k) ∘ₖ κ) x
    rw [Kernel.integral_comp (hf.integ _)]

/-- Contraction for bounded functions gives contraction on `L²`. -/
lemma mix_of_VB (hi : κ.Invariant π) {θ : ℝ} (h0 : 0 ≤ θ) {m : ℕ} (h : VB θ (κ ^ m) π) (f : Lp ℝ 2 π) (hf : ⟪on π, f⟫ = 0) :
    ‖((Kop κ π hi) ^ m) f‖ ≤ θ * ‖f‖ := by
  have key : ∀ g : Lp ℝ 2 π, ‖((Kop κ π hi) ^ m) g‖ ^ 2 ≤ θ ^ 2 * ‖g‖ ^ 2 + (1 - θ ^ 2) * ⟪on π, g⟫ ^ 2 := by
    intro g
    refine (Lp.simpleFunc.denseRange (E := ℝ) (μ := π) (p := 2) ENNReal.ofNat_ne_top).induction_on
      (p := fun g : Lp ℝ 2 π => ‖((Kop κ π hi) ^ m) g‖ ^ 2 ≤ θ ^ 2 * ‖g‖ ^ 2 + (1 - θ ^ 2) * ⟪on π, g⟫ ^ 2) g ?_ ?_
    · refine isClosed_le ?_ ?_
      · exact (((Kop κ π hi) ^ m).continuous.norm).pow 2
      · exact (continuous_const.mul (continuous_norm.pow 2)).add
          (continuous_const.mul ((continuous_const.inner continuous_id).pow 2))
    · intro g
      set s := Lp.simpleFunc.toSimpleFunc g with hs
      have hb : BM s := ⟨s.measurable, by
        obtain ⟨B, hB⟩ := s.exists_forall_norm_le
        exact ⟨B, hB⟩⟩
      have e1 : (g : Lp ℝ 2 π) = (hb.memLp π).toLp s := by
        refine Lp.ext ?_
        exact (Lp.simpleFunc.toSimpleFunc_eq_toFun g).symm.trans (hb.memLp π).coeFn_toLp.symm
      rw [e1, toLp_norm_sq, inner_on, integral_congr_ae (hb.memLp π).coeFn_toLp, Lp_norm_sq]
      refine le_trans (le_of_eq ?_) (h s hb)
      refine integral_congr_ae ?_
      filter_upwards [Kop_pow_bdd hi hb m] with x hx
      rw [hx]
  have := key f
  rw [hf] at this
  refine le_of_sq_le_sq ?_ (mul_nonneg h0 (norm_nonneg _))
  rw [mul_pow]; linarith

/-- The hypothesis of the paper gives the contraction for bounded functions. -/
lemma VB_of_mixing {C γ : ℝ} (hi : ∀ k : ℕ, (κ ^ k).Invariant π) (h : Mixing κ π C γ) (k : ℕ) : VB (|C * γ ^ k|) (κ ^ k) π := by
  intro f hf
  set c := ∫ x, f x ∂π with hc
  have hcB : BM fun _ : Ω => c := ⟨measurable_const, |c|, fun _ => le_rfl⟩
  have h1 := h k (fun x => f x - c) ((hf.sub hcB).memLp π) (by
    rw [integral_sub (hf.integ π) (hcB.integ π)]; simp [hc])
  have h2 : ∀ x, ∫ y, (f y - c) ∂(κ ^ k) x = ∫ y, f y ∂(κ ^ k) x - c := fun x => by
    rw [integral_sub (hf.integ _) (hcB.integ _)]; simp
  simp only [h2] at h1
  have h3 : ∫ x, ∫ y, f y ∂(κ ^ k) x ∂π = c := kf_mean (hi k) (hf.integ π)
  have hKB : BM fun x => ∫ y, f y ∂(κ ^ k) x := by
    have : BM fun p : Ω × Ω => f p.2 := hf.comp measurable_snd
    exact this.ker _
  have h4 := var_eq (hKB.memLp π)
  have h5 := var_eq (hf.memLp π)
  rw [h3] at h4
  rw [h4, h5] at h1
  rw [sq_abs]; linarith

lemma inv_pow (hi : κ.Invariant π) (k : ℕ) : (κ ^ k).Invariant π := by
  induction k with
  | zero => rw [pow_zero]; exact Measure.bind_dirac
  | succ k ih => rw [pow_succ]; exact ih.comp hi
end toL2


section doeblin
variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel Ω Ω} [IsMarkovKernel κ] {π : Measure Ω} [IsProbabilityMeasure π]

lemma doeblin_pt {c : NNReal} {ρ : Measure Ω} [IsProbabilityMeasure ρ] (hκ : c • π ≤ ρ) {f : Ω → ℝ}
    (hf : MemLp f 2 π) (hf0 : ∫ x, f x ∂π = 0) (hfρ : MemLp f 2 ρ) :
    (∫ y, f y ∂ρ) ^ 2 ≤ (1 - c) * (∫ y, f y ^ 2 ∂ρ - c * ∫ y, f y ^ 2 ∂π) := by
  have ex : ∀ (μ : Measure Ω) [IsProbabilityMeasure μ], MemLp f 2 μ → ∀ l : ℝ,
      ∫ y, (f y - l) ^ 2 ∂μ = ∫ y, f y ^ 2 ∂μ - 2 * l * ∫ y, f y ∂μ + l ^ 2 := by
    intro μ _ h l
    have h1 := h.integrable (by norm_num)
    have h2 := h.integrable_sq
    have : ∀ y, (f y - l) ^ 2 = f y ^ 2 - 2 * l * f y + l ^ 2 := fun y => by ring
    simp only [this]
    have i1 : Integrable (fun y => f y ^ 2 - 2 * l * f y) μ := h2.sub (h1.const_mul _)
    rw [integral_add i1 (integrable_const _), integral_sub h2 (h1.const_mul _), integral_const_mul]
    simp
  have key : ∀ l : ℝ, 0 ≤ (1 - (c : ℝ)) * (l * l) + (-2 * ∫ y, f y ∂ρ) * l + (∫ y, f y ^ 2 ∂ρ - c * ∫ y, f y ^ 2 ∂π) := by
    intro l
    have h1 : ∫ y, (f y - l) ^ 2 ∂(c • π) ≤ ∫ y, (f y - l) ^ 2 ∂ρ :=
      integral_mono_measure hκ (Eventually.of_forall fun _ => sq_nonneg _) ((hfρ.sub (memLp_const l)).integrable_sq)
    rw [integral_smul_nnreal_measure, ex π hf, ex ρ hfρ, hf0, NNReal.smul_def, smul_eq_mul] at h1
    nlinarith
  have := discrim_le_zero key
  rw [discrim] at this
  nlinarith

lemma doeblin_step (hi : κ.Invariant π) {c : NNReal} (hc : c ≤ 1) (hκ : ∀ x, c • π ≤ κ x) {f : Ω → ℝ} (hf : MemLp f 2 π)
    (hf0 : ∫ x, f x ∂π = 0) : ∫ x, (∫ y, f y ∂κ x) ^ 2 ∂π ≤ (1 - c) ^ 2 * ∫ x, f x ^ 2 ∂π := by
  have h1 : ∫ x, (∫ y, f y ∂κ x) ^ 2 ∂π ≤ ∫ x, (1 - (c : ℝ)) * (∫ y, f y ^ 2 ∂κ x - c * ∫ y, f y ^ 2 ∂π) ∂π := by
    have i1 : Integrable (fun x => ∫ y, f y ^ 2 ∂κ x) π := by
      have h := hf.integrable_sq
      have := Integrable.integral_comp (η := κ) (κ := Kernel.const Unit π) (a := ()) (f := fun y => f y ^ 2)
        (by rw [Kernel.comp_apply, Kernel.const_apply, hi.def]; exact h)
      simpa using this
    refine integral_mono_ae (kf_memLp hi hf).integrable_sq ((i1.sub (integrable_const _)).const_mul _) ?_
    filter_upwards [sec_memLp hi hf] with x hx
    exact doeblin_pt (hκ x) hf hf0 hx
  refine h1.trans (le_of_eq ?_)
  have i1 : Integrable (fun x => ∫ y, f y ^ 2 ∂κ x) π := by
    have h := hf.integrable_sq
    have := Integrable.integral_comp (η := κ) (κ := Kernel.const Unit π) (a := ()) (f := fun y => f y ^ 2)
      (by rw [Kernel.comp_apply, Kernel.const_apply, hi.def]; exact h)
    simpa using this
  rw [integral_const_mul, integral_sub i1 (integrable_const _), kf_mean hi hf.integrable_sq]
  simp; ring

lemma doeblin_mixing (hi : κ.Invariant π) {c : NNReal} (hc : c ≤ 1) (hκ : ∀ x, c • π ≤ κ x) :
    Mixing κ π 1 (1 - c) := by
  intro k f hf hf0
  rw [one_mul]
  induction k with
  | zero =>
    have h : ∀ᵐ x ∂π, ∫ y, f y ∂(κ ^ 0) x = f x := by
      filter_upwards [inv_ae (inv_pow hi 0) hf.1.ae_eq_mk, hf.1.ae_eq_mk] with x h1 h2
      rw [integral_congr_ae h1, h2, pow_zero]
      exact integral_dirac' _ _ hf.1.stronglyMeasurable_mk
    refine le_of_eq ?_
    rw [pow_zero (1 - (c : ℝ)), one_pow, one_mul]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx; rw [hx]
  | succ k ih =>
    set g : Ω → ℝ := fun x => ∫ y, f y ∂(κ ^ k) x with hg
    have h1 : ∀ᵐ x ∂π, ∫ y, f y ∂(κ ^ (k + 1)) x = ∫ y, g y ∂κ x := by
      filter_upwards [sec_memLp (inv_pow hi (k + 1)) hf] with x hx
      have h2 := hx.integrable (q := 2) (by norm_num)
      rw [pow_succ] at h2 ⊢
      exact Kernel.integral_comp h2
    have h3 : ∫ x, (∫ y, f y ∂(κ ^ (k + 1)) x) ^ 2 ∂π = ∫ x, (∫ y, g y ∂κ x) ^ 2 ∂π := by
      refine integral_congr_ae ?_
      filter_upwards [h1] with x hx; rw [hx]
    rw [h3]
    have hg2 : MemLp g 2 π := kf_memLp (inv_pow hi k) hf
    have hg0 : ∫ x, g x ∂π = 0 := by
      rw [hg, kf_mean (inv_pow hi k) (hf.integrable (by norm_num)), hf0]
    refine (doeblin_step hi hc hκ hg2 hg0).trans ?_
    have := mul_le_mul_of_nonneg_left ih (sq_nonneg (1 - (c : ℝ)))
    refine this.trans (le_of_eq ?_)
    ring
end doeblin

section final
/-- The part of the statement for one hole. -/
def Good {X : Type} [MeasurableSpace X] (κ : Kernel X X) (π : Measure X) (N : ℕ) (H : Set (Fin N → X)) (D ρ : ℝ)
    [IsProbabilityMeasure π] : Prop :=
  ∃ (s : ℝ) (φ ψ : (Fin N → X) → ℝ),
    1 - D * (Measure.pi fun _ : Fin N => π).real H ≤ s ∧ s ≤ 1 ∧
    (Measurable φ ∧ (∀ x, 0 ≤ φ x) ∧
      IsQuasiStationary κ N H ((Measure.pi fun _ => π).withDensity fun x => ENNReal.ofReal (φ x)) s ∧
      MemLp φ 2 (Measure.pi fun _ => π) ∧
      ∫ x, (φ x - 1) ^ 2 ∂(Measure.pi fun _ => π) ≤ D * (Measure.pi fun _ : Fin N => π).real H) ∧
    (∀ (s' : ℝ) (φ' : (Fin N → X) → ℝ), Measurable φ' → (∀ x, 0 ≤ φ' x) → MemLp φ' 2 (Measure.pi fun _ => π) →
      IsQuasiStationary κ N H ((Measure.pi fun _ => π).withDensity fun x => ENNReal.ofReal (φ' x)) s' →
      ρ ≤ s' → s' = s ∧ φ' =ᵐ[Measure.pi fun _ => π] φ) ∧
    (Measurable ψ ∧ (∀ x, 0 ≤ ψ x) ∧ ∫ x, ψ x ∂(Measure.pi fun _ => π) = 1 ∧
      step κ N (((Measure.pi fun _ => π).withDensity fun x => ENNReal.ofReal (ψ x)).restrict Hᶜ) =
        ENNReal.ofReal s • ((Measure.pi fun _ => π).withDensity fun x => ENNReal.ofReal (ψ x)) ∧
      MemLp ψ 2 (Measure.pi fun _ => π) ∧
      ∫ x, (ψ x - 1) ^ 2 ∂(Measure.pi fun _ => π) ≤ D * (Measure.pi fun _ : Fin N => π).real H)

lemma part1 (C γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) : ∃ δ D ρ : ℝ, 0 < δ ∧ ρ < 1 ∧
    ∀ (X : Type) [MeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ] (π : Measure X) [IsProbabilityMeasure π],
      κ.Invariant π → Mixing κ π C γ →
      ∀ (N : ℕ) (H : Set (Fin N → X)), MeasurableSet H → (Measure.pi fun _ : Fin N => π).real H ≤ δ → Good κ π N H D ρ := by
  have ht : Tendsto (fun k : ℕ => |C * γ ^ k|) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul C).abs
    simpa using this
  obtain ⟨m, hm1, hm⟩ := ((ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num))).and (eventually_ge_atTop 1)).exists
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  refine ⟨(1 / (64 * m)) ^ 2, 529 * m ^ 2, 1 - 1 / (8 * m), by positivity, by
    have : 0 < 1 / (8 * (m : ℝ)) := by positivity
    linarith, ?_⟩
  intro X _ κ _ π _ hi hmix N H hH hδ
  have hs : m * √((Measure.pi fun _ : Fin N => π).real H) ≤ 1 / 64 := by
    have : √((Measure.pi fun _ : Fin N => π).real H) ≤ 1 / (64 * m) := by
      rw [← Real.sqrt_sq (show 0 ≤ 1 / (64 * (m : ℝ)) by positivity)]
      exact Real.sqrt_le_sqrt hδ
    calc m * √((Measure.pi fun _ : Fin N => π).real H) ≤ m * (1 / (64 * m)) := mul_le_mul_of_nonneg_left this hm0.le
      _ = 1 / 64 := by field_simp
  have hVB := VB_pi (abs_nonneg _) (hm1.trans (by norm_num)) (VB_of_mixing (inv_pow hi) hmix m) N
  rw [← piK_pow] at hVB
  exact quasi_main (piK_inv hi N) hH hm (abs_nonneg _) hm1 (mix_of_VB (piK_inv hi N) (abs_nonneg _) hVB) hs

lemma part2 (X : Type) [MeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ] (π : Measure X) [IsProbabilityMeasure π]
    (C γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) (hi : κ.Invariant π) (hmix : Mixing κ π C γ)
    (H : (N : ℕ) → Set (Fin N → X)) (hH : ∀ N, MeasurableSet (H N))
    (ht : Tendsto (fun N => (Measure.pi fun _ : Fin N => π).real (H N)) atTop (𝓝 0)) :
    ∃ (s : ℕ → ℝ) (φ : (N : ℕ) → (Fin N → X) → ℝ),
      (∀ᶠ N in atTop, Measurable (φ N) ∧ (∀ x, 0 ≤ φ N x) ∧
        IsQuasiStationary κ N (H N) ((Measure.pi fun _ => π).withDensity fun x => ENNReal.ofReal (φ N x)) (s N)) ∧
      Tendsto s atTop (𝓝 1) ∧
      Tendsto (fun N => ∫⁻ x, ENNReal.ofReal ((φ N x - 1) ^ 2) ∂(Measure.pi fun _ : Fin N => π)) atTop (𝓝 0) := by
  obtain ⟨δ, D, ρ, hδ, -, hg⟩ := part1 C γ h0 h1
  have hex : ∀ N, ∃ (s : ℝ) (φ : (Fin N → X) → ℝ), (Measure.pi fun _ : Fin N => π).real (H N) ≤ δ →
      1 - D * (Measure.pi fun _ : Fin N => π).real (H N) ≤ s ∧ s ≤ 1 ∧ Measurable φ ∧ (∀ x, 0 ≤ φ x) ∧
      IsQuasiStationary κ N (H N) ((Measure.pi fun _ => π).withDensity fun x => ENNReal.ofReal (φ x)) s ∧
      MemLp φ 2 (Measure.pi fun _ => π) ∧
      ∫ x, (φ x - 1) ^ 2 ∂(Measure.pi fun _ => π) ≤ D * (Measure.pi fun _ : Fin N => π).real (H N) := by
    intro N
    by_cases h : (Measure.pi fun _ : Fin N => π).real (H N) ≤ δ
    · obtain ⟨s, φ, -, a1, a2, ⟨a3, a4, a5, a6, a7⟩, -⟩ := hg X κ π hi hmix N (H N) (hH N) h
      exact ⟨s, φ, fun _ => ⟨a1, a2, a3, a4, a5, a6, a7⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose s φ hsφ using hex
  have hev : ∀ᶠ N in atTop, (Measure.pi fun _ : Fin N => π).real (H N) ≤ δ := ht.eventually (ge_mem_nhds hδ)
  have hD : Tendsto (fun N => D * (Measure.pi fun _ : Fin N => π).real (H N)) atTop (𝓝 0) := by
    simpa using ht.const_mul D
  refine ⟨s, φ, ?_, ?_, ?_⟩
  · filter_upwards [hev] with N hN
    obtain ⟨-, -, a3, a4, a5, -⟩ := hsφ N hN
    exact ⟨a3, a4, a5⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N => 1 - D * (Measure.pi fun _ : Fin N => π).real (H N))
      (h := fun _ => 1) (by simpa using hD.const_sub 1) tendsto_const_nhds ?_ ?_
    · filter_upwards [hev] with N hN; exact (hsφ N hN).1
    · filter_upwards [hev] with N hN; exact (hsφ N hN).2.1
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => 0)
      (h := fun N => ENNReal.ofReal (D * (Measure.pi fun _ : Fin N => π).real (H N))) tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal hD) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hev] with N hN
    obtain ⟨-, -, -, -, -, a6, a7⟩ := hsφ N hN
    rw [← ofReal_sq_int (f := fun x => φ N x - 1) (a6.sub (memLp_const 1))]
    exact ENNReal.ofReal_le_ofReal a7

end final

end OMA.QS


theorem OMA.solution : type_of% @OMA.S_arxiv_2609_10178_c2.main :=
  ⟨fun C γ h0 h1 => OMA.QS.part1 C γ h0 h1,
    fun X _ κ _ π _ C γ h0 h1 hi hmix H hH ht => OMA.QS.part2 X κ π C γ h0 h1 hi hmix H hH ht,
    fun X _ κ _ π _ c _ hc hi hκ => OMA.QS.doeblin_mixing hi hc hκ⟩
