import OMAStatements.S_mo_231062
import Mathlib

-- Credit: @Qwert-ly
-- Manfred Weis, https://mathoverflow.net/questions/231062

namespace Lens
open Set Real OMA.S_mo_231062
open scoped RealInnerProductSpace
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)

lemma coords {z w : E} (h : z 0 = w 0) (k : z 1 = w 1) : z = w :=
  PiLp.ext (Fin.forall_fin_two.2 ⟨h, k⟩)

lemma ds (z w : E) : dist z w = √((z 0 - w 0)^2 + (z 1 - w 1)^2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

def K : Set E := Metric.closedBall !₂[0, 5] 13 ∩ Metric.closedBall !₂[0, -5] 13

lemma compact : IsCompact K := (isCompact_closedBall _ _).inter (isCompact_closedBall _ _)

lemma mem (z : E) : (z ∈ K ↔ z 0 ^ 2 + (|z 1| + 5)^2 ≤ 169) ∧
    (z ∈ interior K ↔ z 0 ^ 2 + (|z 1| + 5)^2 < 169) := by
  simp [K, interior_closedBall, ds, sqrt_le_left, sqrt_lt']
  cases abs_cases (z 1) <;> norm_num [*, add_sq, sub_sq] <;> grind

lemma ne : (interior K).Nonempty := ⟨0, (mem 0).2.2 (by norm_num)⟩

abbrev I : Set ℝ := Icc (-12) 12
def q (x : ℝ) := √(169 - x^2)

variable {x a : ℝ}

lemma bounds (hx : x ∈ I) : x^2 + q x ^ 2 = 169 ∧ 5 ≤ q x := by
  have h := sq_le_sq' hx.1 hx.2
  exact ⟨by rw [q, sq_sqrt (by linarith)]; ring, le_sqrt_of_sq_le (by linarith)⟩

-- The upper circle is the graph of a concave function.
lemma concave : ConcaveOn ℝ I q :=
  ⟨convex_Icc _ _, fun x hx y hy u v hu hv h => le_sqrt_of_sq_le (by
    obtain rfl := eq_sub_of_add_eq' h
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg hu hv) (add_nonneg (sq_nonneg (x-y)) (sq_nonneg (q x-q y))),
      congrArg (u * ·) (bounds hx).1, congrArg ((1-u) * ·) (bounds hy).1])⟩

-- Squared distances on either arc are affine functions of this score.
def F (a b x : ℝ) := a*x + b*q x

def Peak (f : ℝ → ℝ) (m : ℝ) :=
  ∀ ⦃x y⦄, x ∈ I → y ∈ uIcc x m → f x ≤ f y

lemma peak {b m : ℝ} (hb : 0 ≤ b) (hm : m ∈ I) (h : IsMaxOn (F a b) I m) : Peak (F a b) m :=
  fun x _ hx hy =>
    (((((LinearMap.mulLeft ℝ a).concaveOn concave.1).add (concave.smul hb)).quasiconcaveOn
      (F a b x)).ordConnected.uIcc_subset ⟨hx, le_rfl⟩ ⟨hm, h hx⟩ hy).2

lemma same (ha : a ∈ I) : Peak (F a (q a)) a :=
  peak (sqrt_nonneg _) ha fun x hx => show a*x + q a*q x ≤ a*a + q a*q a by
    nlinarith [(bounds ha).1, (bounds hx).1, sq_nonneg (x-a), sq_nonneg (q x-q a)]

lemma opposite (ha : a ∈ I) : ∃ m ∈ I, Peak (F a (q a - 10)) m := by
  by_cases hb : 0 ≤ q a - 10
  · obtain ⟨m, hm, h⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha⟩
      (show Continuous (F a (q a - 10)) by unfold F q; fun_prop).continuousOn
    exact ⟨m, hm, peak hb hm h⟩
  -- Near an endpoint the linear term dominates the variation of q.
  obtain ⟨e, l⟩ := bounds ha
  have ht : 12/5*(10-q a) ≤ |a| := (le_abs_self _).trans (sq_le_sq.1 (by
    nlinarith [mul_nonneg (sub_nonneg.2 l) (show 0 ≤ 2035-169*q a by linarith)]))
  have mono (c x y : ℝ) (hc : 12/5*(10-q a) ≤ c) (hx : x ∈ I) (hy : y ∈ I) (h : x ≤ y) :
      F c (q a - 10) x ≤ F c (q a - 10) y := by
    have : q y - q x ≤ 12/5*(y-x) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 24 + x + y by linarith [hx.1, hy.1]),
        (bounds hx).1, (bounds hy).1, (bounds hx).2, (bounds hy).2]
    unfold F
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 10-q a by linarith),
      mul_le_mul_of_nonneg_right hc (sub_nonneg.2 h)]
  rcases le_total 0 a with h | h
  · refine ⟨12, by norm_num, fun x y hx hy => ?_⟩
    rw [uIcc_of_le hx.2] at hy
    exact mono a x y (by rwa [abs_of_nonneg h] at ht) hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1
  · refine ⟨-12, by norm_num, fun x y hx hy => ?_⟩
    rw [uIcc_of_ge hx.1] at hy
    simpa [F, q] using mono (-a) (-x) (-y) (by rwa [abs_of_nonpos h] at ht)
      ⟨neg_le_neg hx.2, neg_le.1 hx.1⟩ ⟨neg_le_neg (hy.2.trans hx.2), neg_le.1 hy.1⟩ (neg_le_neg hy.2)

-- The boundary, parametrized by the angle whose cosine gives the first coordinate.
def G (t : ℝ) : E := !₂[12 * cos t, sin t * (144 * |sin t| / (q (12 * cos t) + 5))]

lemma cI (t : ℝ) : 12 * cos t ∈ I := ⟨by linarith [neg_one_le_cos t], by linarith [cos_le_one t]⟩

lemma height (t : ℝ) : |G t 1| = q (12 * cos t) - 5 := by
  obtain ⟨e, l⟩ := bounds (cI t)
  have : 0 < q (12 * cos t) + 5 := by linarith
  simp [G, abs_div, abs_of_pos this, mul_div_assoc', div_eq_iff this.ne']
  nlinarith [sin_sq_add_cos_sq t, abs_mul_abs_self (sin t)]

lemma top {t : ℝ} (h : t ∈ Icc 0 π) : G t = !₂[12 * cos t, q (12 * cos t) - 5] :=
  coords rfl ((abs_of_nonneg (show 0 ≤ G t 1 from
    mul_nonneg (sin_nonneg_of_mem_Icc h) (by unfold q; positivity))).symm.trans (height t))

lemma half (t : ℝ) : G (t+π) = -G t := coords (by simp [G]) (by simp [G, q])

lemma cont : Continuous G := by
  unfold G q
  fun_prop (disch := intro; positivity)

lemma per : Function.Periodic G (2*π) := fun t => by simp [G]

lemma inj : InjOn G (Ico 0 (2*π)) := by
  intro s hs t ht h
  have hc : cos s = cos t := by simpa [G] using congrArg (· 0) h
  have ha : |sin s| = |sin t| := by simp only [abs_sin_eq_sqrt_one_sub_cos_sq, hc]
  have hsin : sin s = sin t := by
    have hy := congrArg (· 1) h
    have := (bounds (cI t)).2
    simp [G, hc, ha] at hy
    grind [abs_eq_zero]
  have := (cos_eq_one_iff_of_lt_of_lt (x := s-t) (by linarith [hs.1, ht.2])
    (by linarith [hs.2, ht.1])).1 (by simp [cos_sub, hc, hsin, ← sq])
  linarith

lemma ang (hx : x ∈ I) : ∃ t ∈ Icc 0 π, 12 * cos t = x :=
  ⟨arccos (x/12), ⟨arccos_nonneg _, arccos_le_pi _⟩, by
    rw [cos_arccos (by linarith [hx.1]) (by linarith [hx.2])]; ring⟩

lemma image : G '' Ico 0 (2*π) = frontier K := by
  have lift (t : ℝ) : G t ∈ G '' Ico 0 (2*π) := by
    obtain ⟨s, hs, e⟩ := per.exists_mem_Ico₀ two_pi_pos t
    exact ⟨s, hs, e.symm⟩
  ext z
  rw [frontier, compact.isClosed.closure_eq, mem_sdiff, (mem z).1, (mem z).2, not_lt,
    ← le_antisymm_iff]
  constructor
  · rintro ⟨t, -, rfl⟩
    rw [height, sub_add_cancel]
    exact (bounds (cI t)).1
  · intro h
    have up (z : E) (h : z 0 ^ 2 + (|z 1| + 5)^2 = 169) (hz : 0 ≤ z 1) : ∃ t, G t = z := by
      rw [abs_of_nonneg hz] at h
      obtain ⟨t, ht, e⟩ := ang (x := z 0)
        (abs_le.1 (abs_le_of_sq_le_sq (by nlinarith) (by norm_num)))
      refine ⟨t, (top ht).trans (coords e ?_)⟩
      show q (12 * cos t) - 5 = z 1
      rw [e, q, show 169 - z 0 ^ 2 = (z 1 + 5)^2 by linarith, sqrt_sq (by linarith),
        add_sub_cancel_right]
    rcases le_total 0 (z 1) with hz | hz
    · obtain ⟨t, rfl⟩ := up z h hz
      exact lift t
    · obtain ⟨t, ht⟩ := up (-z) (by simpa using h) (by simpa using hz)
      rw [← neg_neg z, ← ht, ← half]
      exact lift _

lemma join {β : Type} [Preorder β] {f : ℝ → β} {a b c : ℝ} (u : a ≤ b) (v : b ≤ c)
    (h : MonotoneOn f (Icc a b)) (k : MonotoneOn f (Icc b c)) : MonotoneOn f (Icc a c) :=
  Icc_union_Icc_eq_Icc u v ▸ h.union_right k (isGreatest_Icc u) (isLeast_Icc v)

lemma start {t : ℝ} (ht : t ∈ Icc 0 π) :
    UnimodalOn (fun s => dist (G t) (G (t+s))) 0 (2*π) := by
  obtain ⟨m, hm, hp⟩ := opposite (cI t)
  obtain ⟨μ, hμ, rfl⟩ := ang hm
  have C : AntitoneOn (fun u => 12 * cos u) (Icc 0 π) := fun x hx y hy h =>
    mul_le_mul_of_nonneg_left (antitoneOn_cos hx hy h) (by norm_num)
  have up {u v} (hu : u ∈ Icc 0 π) (hv : v ∈ Icc 0 π) (h : u ∈ uIcc v t) :
      dist (G t) (G u) ≤ dist (G t) (G v) := by
    have H := same (cI t) (cI v) ((C.mono (uIcc_subset_Icc hv ht)).mapsTo_uIcc h)
    rw [top ht, top hu, top hv, ds, ds]
    refine sqrt_le_sqrt ?_
    simp [F] at H ⊢
    linarith [(bounds (cI u)).1, (bounds (cI v)).1]
  have down {u v} (hu : u ∈ Icc 0 π) (hv : v ∈ Icc 0 π) (h : v ∈ uIcc u μ) :
      dist (G t) (G (u+π)) ≤ dist (G t) (G (v+π)) := by
    have H := hp (cI u) ((C.mono (uIcc_subset_Icc hu hμ)).mapsTo_uIcc h)
    rw [half, half, top ht, top hu, top hv, ds, ds]
    refine sqrt_le_sqrt ?_
    simp [F] at H ⊢
    linarith [(bounds (cI u)).1, (bounds (cI v)).1]
  refine ⟨π+μ-t, by grind, join (b := π-t) (by grind) (by grind) ?_ ?_,
    join (β := ℝᵒᵈ) (b := 2*π-t) (by grind) (by grind) ?_ ?_⟩ <;> intro x hx y hy h
  · apply up <;> grind [mem_uIcc]
  · simpa using down (u := t+x-π) (v := t+y-π) (by grind) (by grind) (by grind [mem_uIcc])
  · show dist (G t) (G (t+y)) ≤ dist (G t) (G (t+x))
    simpa using down (u := t+y-π) (v := t+x-π) (by grind) (by grind) (by grind [mem_uIcc])
  · dsimp only
    rw [← per.sub_eq (t+y), ← per.sub_eq (t+x)]
    apply up <;> grind [mem_uIcc]

lemma unimodal : IsUnimodalCurve K := by
  refine ⟨G, 2*π, ⟨two_pi_pos, cont, per, inj, image⟩, fun t => ?_⟩
  have hp : Function.Periodic (fun x s => dist (G x) (G (x+s))) π := fun x => by
    funext s
    simp only [add_right_comm x π s, half, dist_neg_neg]
  obtain ⟨x, hx, h⟩ := hp.exists_mem_Ico₀ pi_pos t
  rw [h]
  exact start (Ico_subset_Icc_self hx)

-- Bound arbitrary projections by compactness. Only the coordinate widths matter.
lemma upper (u : E) (r : ℝ) (h : ∀ z ∈ K, |⟪z, u⟫| ≤ r) : width K u ≤ 2*r := by
  have hn := (ne.mono interior_subset).image (⟪·, u⟫)
  have H z hz := abs_le.1 (h z hz)
  unfold width
  linarith [csSup_le hn (forall_mem_image.2 fun z hz => (H z hz).2),
    le_csInf hn (forall_mem_image.2 fun z hz => (H z hz).1)]

lemma lower (u : E) {z w : E} (hz : z ∈ K) (hw : w ∈ K) : ⟪z, u⟫ - ⟪w, u⟫ ≤ width K u :=
  have h := compact.image (show Continuous (⟪·, u⟫) by fun_prop)
  sub_le_sub (le_csSup h.bddAbove (mem_image_of_mem _ hz))
    (csInf_le h.bddBelow (mem_image_of_mem _ hw))

lemma wide : 24 ≤ maxWidth K := by
  obtain ⟨r, hr⟩ := compact.isBounded.exists_norm_le
  refine le_ciSup_of_le ⟨2*r, forall_mem_range.2 fun u => upper _ r fun z hz =>
    (abs_real_inner_le_norm _ _).trans (by simpa using hr z hz)⟩ ⟨EuclideanSpace.single 0 1, by simp⟩
    (le_trans ?_ (lower _ (z := !₂[12, 0]) (w := !₂[-12, 0]) ((mem _).1.2 (by norm_num))
      ((mem _).1.2 (by norm_num))))
  norm_num [EuclideanSpace.inner_single_right]

lemma narrow : minWidth K ≤ 16 := by
  refine ciInf_le_of_le ⟨0, forall_mem_range.2 fun u => ?_⟩ ⟨EuclideanSpace.single 1 1, by simp⟩
    ((upper _ 8 fun z hz => ?_).trans (by norm_num))
  · obtain ⟨z, hz⟩ := ne.mono interior_subset
    simpa using lower u hz hz
  · have := (mem z).1.1 hz
    simp [EuclideanSpace.inner_single_right]
    nlinarith [sq_nonneg (z 0), abs_nonneg (z 1)]

end
end Lens

open Lens in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231062.main) := by
  intro h
  have b := (div_le_iff₀ (by positivity)).1
    ((h K compact ((convex_closedBall _ _).inter (convex_closedBall _ _)) ne unimodal).trans narrow)
  linarith [wide, Real.sqrt_two_lt_three_halves]
