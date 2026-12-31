import OMAReductions.R_local_3d_weinstein_conjecture_isolated_invariant_sets_R1
import Mathlib

-- Credit: @Qwert-ly
-- Source: https://arxiv.org/abs/2611.39584, Conjecture 1.1
-- Preserves upstream credit: @winsid96 (reduction)
-- Credit: @winsid96
-- Source: https://arxiv.org/abs/2611.39584
-- (Umberto Leone Hryniewicz and Patrice Le Calvez, Local 3D Weinstein Conjecture, SIGMA 22 (2026)
-- 120, Conjecture 1.1)
-- Credit: @TurtlesMaster1

open OMA.S_local_3d_weinstein_conjecture_isolated_invariant_sets
open Set Filter Metric
open scoped Topology NNReal

noncomputable section

namespace WeinsteinRegularity

variable {M : Set E7} {A R : E7 → E7} {φ : ℝ → E7 → E7}

private def Flat (z : E7) : Prop :=
  z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 ∧ z 6 = 0

private def axis (j : ℕ) : E7 := fun i => if i.val = j then 1 else 0

private def comb (a b c : ℝ) (p q r : E7) : E7 := a • p + b • q + c • r

private lemma flat_comb {z : E7} (h : Flat z) :
    z = comb (z 0) (z 1) (z 2) (axis 0) (axis 1) (axis 2) := by
  obtain ⟨h3, h4, h5, h6⟩ := h
  funext i
  fin_cases i <;> simp [comb, axis, smul_eq_mul] <;>
    first | rfl | exact h3 | exact h4 | exact h5 | exact h6

private structure Slice (M : Set E7) where
  W : Set E7
  V : Set E7
  f : E7 → E7
  g : E7 → E7
  ow : IsOpen W
  ov : IsOpen V
  cf : ContDiffOn ℝ (⊤ : ℕ∞) f W
  cg : ContDiffOn ℝ (⊤ : ℕ∞) g V
  left : ∀ y ∈ W, f y ∈ V ∧ g (f y) = y
  right : ∀ z ∈ V, g z ∈ W ∧ f (g z) = z
  slice : ∀ y ∈ W, y ∈ M ↔ Flat (f y)

private structure SliceFrame (M : Set E7) (x p q r : E7) : Prop where
  tp : IsTangent M x p
  tq : IsTangent M x q
  tr : IsTangent M x r
  spans : ∀ v, IsTangent M x v → ∃ a b c, v = comb a b c p q r

namespace Slice

variable (s : Slice M) {x : E7}

private def vec (j : ℕ) (y : E7) := fderiv ℝ s.g (s.f y) (axis j)

private lemma tangent (hx : x ∈ M) (hw : x ∈ s.W) {u : E7} (hu : Flat u) :
    IsTangent M x (fderiv ℝ s.g (s.f x) u) := by
  let l : ℝ → E7 := fun t => s.f x + t • u
  have hl : ContDiff ℝ (⊤ : ℕ∞) l :=
    (contDiff_const (c := s.f x)).add (contDiff_smul_const u)
  have h0 : l 0 = s.f x := by simp [l]
  obtain ⟨hv, he⟩ := s.left x hw
  have hmem : l ⁻¹' s.V ∈ 𝓝 (0 : ℝ) :=
    (s.ov.preimage hl.continuous).mem_nhds (by change l 0 ∈ s.V; rwa [h0])
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hmem
  rw [Real.ball_zero_eq_Ioo] at hsub
  refine ⟨ε, s.g ∘ l, hε, s.cg.comp hl.contDiffOn hsub, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨htw, htinv⟩ := s.right (l t) (hsub ht)
    apply (s.slice _ htw).2
    rw [htinv]
    obtain ⟨z3, z4, z5, z6⟩ := (s.slice x hw).1 hx
    obtain ⟨u3, u4, u5, u6⟩ := hu
    simp [Flat, l, z3, z4, z5, z6, u3, u4, u5, u6]
  · exact (congrArg s.g h0).trans he
  · have dl : HasDerivAt l u 0 := by
      simpa only [one_smul, l] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (s.f x))
    have dg : DifferentiableAt ℝ s.g (s.f x) :=
      ((contDiffOn_infty_iff_fderiv_of_isOpen s.ov).mp s.cg).1.differentiableAt
        (s.ov.mem_nhds hv)
    exact dg.hasFDerivAt.comp_hasDerivAt_of_eq 0 dl h0.symm


private lemma spans (hw : x ∈ s.W) (v : E7) (hv : IsTangent M x v) :
    ∃ a b c, v = comb a b c (s.vec 0 x) (s.vec 1 x) (s.vec 2 x) := by
  obtain ⟨ε, γ, hε, _, hM, h0, dγ⟩ := hv
  let w := fderiv ℝ s.f x v
  have df : DifferentiableAt ℝ s.f x :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen s.ow).mp s.cf).1.differentiableAt
      (s.ow.mem_nhds hw)
  have dw : HasDerivAt (s.f ∘ γ) w 0 :=
    df.hasFDerivAt.comp_hasDerivAt_of_eq 0 dγ h0.symm
  have hW : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ s.W :=
    dγ.continuousAt.preimage_mem_nhds (s.ow.mem_nhds (show γ 0 ∈ s.W by rwa [h0]))
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), Flat ((s.f ∘ γ) t) := by
    filter_upwards [hW, Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht ht'
    exact (s.slice _ ht).1 (hM t ht')
  have hz (i : Fin 7) (hi : ∀ z, Flat z → z i = 0) : w i = 0 := by
    have d : HasDerivAt (fun t => (s.f ∘ γ) t i) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (hf.mono fun _ h => hi _ h)
    exact (hasDerivAt_pi.mp dw i).unique d
  have hwf : Flat w :=
    ⟨hz 3 (fun _ h => h.1), hz 4 (fun _ h => h.2.1),
      hz 5 (fun _ h => h.2.2.1), hz 6 (fun _ h => h.2.2.2)⟩
  have dg : DifferentiableAt ℝ s.g (s.f x) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen s.ov).mp s.cg).1.differentiableAt
      (s.ov.mem_nhds (s.left x hw).1)
  have back : HasDerivAt γ (fderiv ℝ s.g (s.f x) w) 0 := by
    apply (dg.hasFDerivAt.comp_hasDerivAt_of_eq 0 dw (congrArg s.f h0.symm)).congr_of_eventuallyEq
    exact hW.mono fun t ht => (s.left (γ t) ht).2.symm
  refine ⟨w 0, w 1, w 2, (dγ.unique back).trans ?_⟩
  exact (congrArg (fderiv ℝ s.g (s.f x)) (flat_comb hwf)).trans (by
    simp only [comb, vec, map_add, map_smul])

private lemma frame (hx : x ∈ M) (hw : x ∈ s.W) :
    SliceFrame M x (s.vec 0 x) (s.vec 1 x) (s.vec 2 x) :=
  ⟨s.tangent hx hw (u := axis 0) (by simp [Flat, axis]),
    s.tangent hx hw (u := axis 1) (by simp [Flat, axis]),
    s.tangent hx hw (u := axis 2) (by simp [Flat, axis]), s.spans hw⟩

private lemma smooth_vec (hw : x ∈ s.W) (j : ℕ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (s.vec j) x := by
  have dg := ((contDiffOn_infty_iff_fderiv_of_isOpen s.ov).mp s.cg).2
  have hc := (dg.contDiffAt (s.ov.mem_nhds (s.left x hw).1)).comp x
    (s.cf.contDiffAt (s.ow.mem_nhds hw))
  exact hc.clm_apply (contDiffAt_const (c := axis j))

end Slice


-- The pairing here is the coordinate sum, independently of the ambient sup norm.
private abbrev twoForm :=
  OMA.S_local_3d_weinstein_conjecture_isolated_invariant_sets.extDeriv

private lemma inner_left (a b c : ℝ) (p q r v : E7) :
    eInner (comb a b c p q r) v = a * eInner p v + b * eInner q v + c * eInner r v := by
  simp only [comb, eInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma inner_right (a b c : ℝ) (p q r v : E7) :
    eInner v (comb a b c p q r) = a * eInner v p + b * eInner v q + c * eInner v r := by
  simp only [comb, eInner, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma two_comb (x : E7) (a b c : ℝ) (p q r v : E7) :
    twoForm A x (comb a b c p q r) v =
      a * twoForm A x p v + b * twoForm A x q v + c * twoForm A x r v := by
  have hm (D : E7 →L[ℝ] E7) :
      D (comb a b c p q r) = comb a b c (D p) (D q) (D r) := by
    simp only [comb, map_add, map_smul]
  unfold twoForm OMA.S_local_3d_weinstein_conjecture_isolated_invariant_sets.extDeriv
  rw [hm, inner_left, inner_right]
  ring

private lemma two_swap (A : E7 → E7) (x p q : E7) :
    twoForm A x p q = -twoForm A x q p := (neg_sub _ _).symm

private lemma two_diag (A : E7 → E7) (x p : E7) :
    twoForm A x p p = 0 := sub_self _

private def volume3 (A : E7 → E7) (x p q r : E7) : ℝ :=
  oneForm A x p * twoForm A x q r + oneForm A x q * twoForm A x r p +
    oneForm A x r * twoForm A x p q

private def localValue (A : E7 → E7) (x p q r : E7) : E7 :=
  comb (twoForm A x q r / volume3 A x p q r)
    (twoForm A x r p / volume3 A x p q r)
    (twoForm A x p q / volume3 A x p q r) p q r

private lemma nontrivial_pair {x p q r : E7} (hc : IsContactForm M A)
    (hx : x ∈ M) (h : SliceFrame M x p q r)
    (hu : twoForm A x q r = 0) (hv : twoForm A x r p = 0)
    (hw : twoForm A x p q = 0) : False := by
  have hpr : twoForm A x p r = 0 := by rw [two_swap, hv, neg_zero]
  have hqp : twoForm A x q p = 0 := by rw [two_swap, hw, neg_zero]
  have hrq : twoForm A x r q = 0 := by rw [two_swap, hu, neg_zero]
  have vanish (u v : E7) (tu : IsTangent M x u) (tv : IsTangent M x v) :
      twoForm A x u v = 0 := by
    obtain ⟨a, b, c, ha⟩ := h.spans u tu
    obtain ⟨d, e, f, hd⟩ := h.spans v tv
    rw [ha, two_comb, two_swap A x p v, two_swap A x q v, two_swap A x r v, hd]
    simp only [two_comb, two_diag, hu, hv, hw, hpr, hqp, hrq, mul_zero, add_zero, neg_zero]
  obtain ⟨u, v, w, tu, tv, tw, hn⟩ := hc.2 x hx
  apply hn
  change volume3 A x u v w = 0
  rw [volume3, vanish v w tv tw, vanish w u tw tu, vanish u v tu tv, mul_zero,
    mul_zero, mul_zero, add_zero, add_zero]

-- Multiply the normalization by each alternating pairing and use the kernel equations.
private lemma coefficients (a b c P Q T u v w : ℝ)
    (h : a * P + b * Q + c * T = 1)
    (hp : a * 0 + b * -w + c * v = 0)
    (hq : a * w + b * 0 + c * -u = 0)
    (hr : a * -v + b * u + c * 0 = 0) :
    u = a * (P * u + Q * v + T * w) ∧
    v = b * (P * u + Q * v + T * w) ∧
    w = c * (P * u + Q * v + T * w) := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination -u * h + Q * hr - T * hq
  · linear_combination -v * h - P * hr + T * hp
  · linear_combination -w * h + P * hq - Q * hp

private lemma formula {x p q r : E7} (hc : IsContactForm M A)
    (hr : IsReebVectorField M A R) (hx : x ∈ M) (h : SliceFrame M x p q r) :
    volume3 A x p q r ≠ 0 ∧ R x = localValue A x p q r := by
  obtain ⟨ht, hn, hk⟩ := hr x hx
  obtain ⟨a, b, c, he⟩ := h.spans _ ht
  have norm : a * oneForm A x p + b * oneForm A x q + c * oneForm A x r = 1 := by
    rw [he] at hn
    exact (inner_right a b c p q r (A x)).symm.trans hn
  change ∀ z, IsTangent M x z → twoForm A x (R x) z = 0 at hk
  have hp := hk p h.tp
  have hq := hk q h.tq
  have hz := hk r h.tr
  rw [he, two_comb, two_diag, two_swap A x q p] at hp
  rw [he, two_comb, two_diag, two_swap A x r q] at hq
  rw [he, two_comb, two_diag, two_swap A x p r] at hz
  obtain ⟨hu, hv, hw⟩ := coefficients a b c _ _ _ (twoForm A x q r)
    (twoForm A x r p) (twoForm A x p q) norm hp hq hz
  have ne : volume3 A x p q r ≠ 0 := by
    intro h0
    unfold volume3 at h0
    rw [h0, mul_zero] at hu hv hw
    exact nontrivial_pair hc hx h hu hv hw
  refine ⟨ne, he.trans ?_⟩
  unfold localValue
  rw [(div_eq_iff ne).2 hu, (div_eq_iff ne).2 hv, (div_eq_iff ne).2 hw]


private lemma smooth_inner {x : E7} {p q : E7 → E7}
    (hp : ContDiffAt ℝ (⊤ : ℕ∞) p x) (hq : ContDiffAt ℝ (⊤ : ℕ∞) q x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => eInner (p y) (q y)) x := by
  unfold eInner
  exact ContDiffAt.sum (f := fun i y => p y i * q y i) (s := Finset.univ)
    fun i _ => (contDiffAt_pi.mp hp i).mul (contDiffAt_pi.mp hq i)

private lemma smooth_two {x : E7} {p q : E7 → E7}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (hp : ContDiffAt ℝ (⊤ : ℕ∞) p x) (hq : ContDiffAt ℝ (⊤ : ℕ∞) q x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => twoForm A y (p y) (q y)) x := by
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ A) x :=
    (contDiff_infty_iff_fderiv.mp hA).2.contDiffAt
  exact (smooth_inner (hd.clm_apply hp) hq).sub (smooth_inner (hd.clm_apply hq) hp)

private lemma smooth_value {x : E7} {p q r : E7 → E7}
    (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (hp : ContDiffAt ℝ (⊤ : ℕ∞) p x) (hq : ContDiffAt ℝ (⊤ : ℕ∞) q x)
    (hr : ContDiffAt ℝ (⊤ : ℕ∞) r x) (hn : volume3 A x (p x) (q x) (r x) ≠ 0) :
    ContDiffAt ℝ 1 (fun y => localValue A y (p y) (q y) (r y)) x := by
  have hu := smooth_two hA hq hr
  have hv := smooth_two hA hr hp
  have hw := smooth_two hA hp hq
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => volume3 A y (p y) (q y) (r y)) x :=
    (((smooth_inner hA.contDiffAt hp).mul hu).add
      ((smooth_inner hA.contDiffAt hq).mul hv)).add ((smooth_inner hA.contDiffAt hr).mul hw)
  have h : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => localValue A y (p y) (q y) (r y)) x :=
    (((hu.div hd hn).smul hp).add ((hv.div hd hn).smul hq)).add ((hw.div hd hn).smul hr)
  simpa only [Nat.cast_one] using contDiffAt_infty.mp h 1

private lemma reeb_local (hm : IsSmooth3Submanifold M) (hc : IsContactForm M A)
    (hr : IsReebVectorField M A R) : LocallyLipschitzOn M R := by
  intro x hx
  obtain ⟨W, V, f, g, ow, ov, hw, _, cf, cg, hf, hg, hs⟩ := hm.2 x hx
  let s : Slice M := ⟨W, V, f, g, ow, ov, cf, cg, hf, hg, hs⟩
  let F := fun y => localValue A y (s.vec 0 y) (s.vec 1 y) (s.vec 2 y)
  have he (y : E7) (hy : y ∈ M) (hy' : y ∈ W) : R y = F y :=
    (formula hc hr hy (s.frame hy hy')).2
  have hd : ContDiffAt ℝ 1 F x :=
    smooth_value hc.1 (s.smooth_vec hw 0) (s.smooth_vec hw 1) (s.smooth_vec hw 2)
      (formula hc hr hx (s.frame hx hw)).1
  obtain ⟨C, U, hU, hC⟩ := hd.exists_lipschitzOnWith
  refine ⟨C, M ∩ (W ∩ U), inter_mem_nhdsWithin M (inter_mem (ow.mem_nhds hw) hU), ?_⟩
  intro y hy z hz
  rw [he y hy.1 hy.2.1, he z hz.1 hz.2.1]
  exact hC hy.2.2 hz.2.2

private lemma ball_bound (hm : IsClosed M) (hl : LocallyLipschitzOn M R) (r : ℝ) :
    ∃ C, LipschitzOnWith C R (M ∩ closedBall (0 : E7) r) :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_closedBall (0 : E7) r).inter_left hm) (hl.mono inter_subset_left)

private lemma trajectory (hf : IsReebFlow M R φ) {x : E7} (hx : x ∈ M) :
    Continuous (fun t => φ t x) :=
  continuous_iff_continuousAt.mpr fun t => (hf.2.2.2 t x hx).continuousAt

private lemma compare_flow (hf : IsReebFlow M R φ) {S : Set E7} {C : ℝ≥0}
    (hl : LipschitzOnWith C R S) {x y : E7} (hx : x ∈ M) (hy : y ∈ M)
    {t B : ℝ} (ht : t ∈ Icc 0 B)
    (hs : ∀ s ∈ Ico 0 t, φ s x ∈ S) (hs' : ∀ s ∈ Ico 0 t, φ s y ∈ S) :
    dist (φ t x) (φ t y) ≤ Real.exp ((C : ℝ) * B) * dist x y := by
  have h := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ => R) (s := fun _ => S) (K := C)
    (f := fun s => φ s x) (g := fun s => φ s y)
    (a := 0) (b := t) (δ := dist x y)
    (fun _ _ => hl) (trajectory hf hx).continuousOn
    (fun s _ => (hf.2.2.2 s x hx).hasDerivWithinAt) hs
    (trajectory hf hy).continuousOn (fun s _ => (hf.2.2.2 s y hy).hasDerivWithinAt) hs'
    (by simp only [hf.1 x hx, hf.1 y hy, le_refl]) t ⟨ht.1, le_rfl⟩
  rw [sub_zero, mul_comm (dist x y)] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 C.coe_nonneg)) dist_nonneg)


-- Enlarge a ball containing the reference trajectory by one. Before the
-- first separation by one, both trajectories are in this compact region.
private lemma nearby (hm : IsClosed M) (hl : LocallyLipschitzOn M R)
    (hf : IsReebFlow M R φ) (B : ℝ) {x : E7} (hx : x ∈ M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y ∈ M, D * dist y x < 1 →
      ∀ t ∈ Icc 0 B, dist (φ t y) (φ t x) ≤ D * dist y x := by
  have hc : IsCompact ((fun t => φ t x) '' Icc 0 B) :=
    isCompact_Icc.image (trajectory hf hx)
  obtain ⟨r, hr⟩ := hc.isBounded.subset_ball (0 : E7)
  obtain ⟨C, hC⟩ := ball_bound hm hl (1 + r)
  let D := Real.exp ((C : ℝ) * B)
  refine ⟨D, (Real.exp_pos _).le, ?_⟩
  intro y hy hd
  have bound (t : ℝ) (ht : t ∈ Icc 0 B)
      (hprev : ∀ s ∈ Ico 0 t, dist (φ s y) (φ s x) < 1) :
      dist (φ t y) (φ t x) ≤ D * dist y x := by
    have hrad (s : ℝ) (hs : s ∈ Ico 0 t) : dist (φ s x) 0 < r :=
      mem_ball.mp (hr ⟨s, ⟨hs.1, hs.2.le.trans ht.2⟩, rfl⟩)
    apply compare_flow hf hC hy hx ht
    · intro s hs
      exact ⟨hf.2.1 s y hy, mem_closedBall.mpr ((dist_triangle _ (φ s x) _).trans
        (add_le_add (hprev s hs).le (hrad s hs).le))⟩
    · intro s hs
      exact ⟨hf.2.1 s x hx, mem_closedBall.mpr
        ((hrad s hs).le.trans (le_add_of_nonneg_left zero_le_one))⟩
  let bad := Icc 0 B ∩ {t : ℝ | 1 ≤ dist (φ t y) (φ t x)}
  have hb : IsCompact bad :=
    isCompact_Icc.inter_right
      (isClosed_le continuous_const ((trajectory hf hy).dist (trajectory hf hx)))
  have empty : ¬ bad.Nonempty := by
    intro hne
    obtain ⟨t, ht, hmin⟩ := hb.exists_isMinOn hne continuousOn_id
    have hsep : 1 ≤ dist (φ t y) (φ t x) := ht.2
    apply hsep.not_gt
    refine (bound t ht.1 ?_).trans_lt hd
    intro s hs
    apply lt_of_not_ge
    intro hge
    exact hs.2.not_ge (hmin (show s ∈ bad from ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, hge⟩))
  intro t ht
  apply bound t ht
  intro s hs
  exact lt_of_not_ge fun hge => empty ⟨s, ⟨hs.1, hs.2.le.trans ht.2⟩, hge⟩

private lemma joint (hm : IsClosed M) (hl : LocallyLipschitzOn M R)
    (hf : IsReebFlow M R φ) (B : ℝ) :
    ContinuousOn (fun q : ℝ × E7 => φ q.1 q.2) (Icc 0 B ×ˢ M) := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨D, _, hd⟩ := nearby hm hl hf B hp.2
  let H : ℝ × E7 → ℝ := fun q =>
    D * dist q.2 p.2 + dist (φ q.1 p.2) (φ p.1 p.2)
  have hH : Continuous H :=
    (continuous_const.mul (continuous_snd.dist continuous_const)).add
      (((trajectory hf hp.2).comp continuous_fst).dist continuous_const)
  have hu : {q | H q < min 1 ε} ∈ 𝓝 p :=
    (isOpen_lt hH continuous_const).mem_nhds
      (show H p < min 1 ε by simpa [H] using (lt_min zero_lt_one hε))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨δ, hδ, ?_⟩
  intro q hq hdist
  have hq' : H q < min 1 ε := hsub (mem_ball.mpr hdist)
  have hsmall : D * dist q.2 p.2 < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right dist_nonneg) (lt_min_iff.mp hq').1
  exact (dist_triangle _ (φ q.1 p.2) _).trans_lt
    ((add_le_add (hd q.2 hq.2 hsmall q.1 hq.1) le_rfl).trans_lt (lt_min_iff.mp hq').2)

-- A compact ball section of M contains all the requested initial data.
-- Its image over the time interval now fits in a second ball section.
private lemma uniform_bound (hm : IsClosed M) (hl : LocallyLipschitzOn M R)
    (hf : IsReebFlow M R φ) (B : ℝ) {K : Set E7} (hk : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 B,
      ∀ x ∈ M, (∃ z ∈ K, dist x z ≤ 2) →
      ∀ y ∈ M, (∃ z ∈ K, dist y z ≤ 2) →
        dist (φ t x) (φ t y) ≤ L * dist x y := by
  obtain ⟨r, hr⟩ := hk.isBounded.subset_ball (0 : E7)
  let S := M ∩ closedBall (0 : E7) (2 + r)
  have hs : IsCompact S := (isCompact_closedBall (0 : E7) (2 + r)).inter_left hm
  have hin (x : E7) (hx : x ∈ M) (h : ∃ z ∈ K, dist x z ≤ 2) : x ∈ S := by
    obtain ⟨z, hz, hdist⟩ := h
    exact ⟨hx, mem_closedBall.mpr ((dist_triangle _ z _).trans
      (add_le_add hdist (mem_ball.mp (hr hz)).le))⟩
  have hc : IsCompact ((fun q : ℝ × E7 => φ q.1 q.2) '' (Icc 0 B ×ˢ S)) :=
    (isCompact_Icc.prod hs).image_of_continuousOn
      ((joint hm hl hf B).mono (fun _ h => ⟨h.1, h.2.1⟩))
  obtain ⟨u, hu⟩ := hc.isBounded.subset_ball (0 : E7)
  obtain ⟨C, hC⟩ := ball_bound hm hl u
  refine ⟨Real.exp ((C : ℝ) * B), (Real.exp_pos _).le, ?_⟩
  intro t ht x hx hnx y hy hny
  have stays (z : E7) (hz : z ∈ S) (s : ℝ) (hs' : s ∈ Ico 0 t) :
      φ s z ∈ M ∩ closedBall (0 : E7) u :=
    ⟨hf.2.1 s z hz.1, ball_subset_closedBall
      (hu ⟨(s, z), ⟨⟨hs'.1, hs'.2.le.trans ht.2⟩, hz⟩, rfl⟩)⟩
  exact compare_flow hf hC hx hy ht (stays x (hin x hx hnx)) (stays y (hin y hy hny))

end WeinsteinRegularity

end

open WeinsteinRegularity

theorem OMA.solution :
    OMA.R_local_3d_weinstein_conjecture_isolated_invariant_sets_R1.H1 := by
  intro M A R φ K hm hc hr hf hk B _
  have hl := reeb_local hm hc hr
  refine ⟨(joint hm.1 hl hf B).mono ?_, uniform_bound hm.1 hl hf B hk.2.1⟩
  intro p hp
  exact ⟨⟨zero_le_one.trans hp.1.1, hp.1.2⟩, hk.1 hp.2⟩
