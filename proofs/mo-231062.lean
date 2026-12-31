import OMAStatements.S_mo_231062
import Mathlib

-- Credit: @Qwert-ly
-- Manfred Weis, https://mathoverflow.net/questions/231062

namespace Lens
open Set Real OMA.S_mo_231062
open scoped RealInnerProductSpace
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 2)
def p (x y : ℝ) : E := !₂[x, y]

@[simp] lemma px (x y : ℝ) : p x y 0 = x := rfl
@[simp] lemma py (x y : ℝ) : p x y 1 = y := rfl

lemma coords {z w : E} (h : z 0 = w 0) (k : z 1 = w 1) : z = w := by
  ext i
  fin_cases i
  exact h
  exact k

lemma ds (z w : E) : dist z w ^ 2 = (z 0 - w 0)^2 + (z 1 - w 1)^2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs]

def K := Metric.closedBall (p 0 5) 13 ∩ Metric.closedBall (p 0 (-5)) 13

lemma compact : IsCompact K := (isCompact_closedBall _ _).inter (isCompact_closedBall _ _)
lemma cv : Convex ℝ K := (convex_closedBall _ _).inter (convex_closedBall _ _)

lemma mem (z : E) : z ∈ K ↔ z 0 ^ 2 + (|z 1| + 5)^2 ≤ 169 := by
  simp only [K, mem_inter_iff, Metric.mem_closedBall,
    ← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 13), ds, px, py]
  rcases le_total 0 (z 1) with h | h
  · rw [abs_of_nonneg h]
    constructor <;> intro H <;> first | constructor <;> nlinarith | nlinarith
  · rw [abs_of_nonpos h]
    constructor <;> intro H <;> first | constructor <;> nlinarith | nlinarith

lemma inside (z : E) : z ∈ interior K ↔ z 0 ^ 2 + (|z 1| + 5)^2 < 169 := by
  rw [K, interior_inter, interior_closedBall _ (by norm_num : (13 : ℝ) ≠ 0),
    interior_closedBall _ (by norm_num : (13 : ℝ) ≠ 0)]
  simp only [mem_inter_iff, Metric.mem_ball,
    ← sq_lt_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 13), ds, px, py]
  rcases le_total 0 (z 1) with h | h
  · rw [abs_of_nonneg h]
    constructor <;> intro H <;> first | constructor <;> nlinarith | nlinarith
  · rw [abs_of_nonpos h]
    constructor <;> intro H <;> first | constructor <;> nlinarith | nlinarith

lemma ne : (interior K).Nonempty := ⟨p 0 0, (inside _).2 (by norm_num)⟩

abbrev I : Set ℝ := Icc (-12) 12
def q (x : ℝ) := √(169 - x^2)
def A (x : ℝ) := p x (q x - 5)

variable {x y a : ℝ}

lemma bounds (hx : x ∈ I) : x^2 + q x ^ 2 = 169 ∧ 5 ≤ q x := by
  have h : x^2 ≤ 144 := by nlinarith [hx.1, hx.2]
  unfold q
  exact ⟨by rw [sq_sqrt (by linarith)]; ring, (le_sqrt (by norm_num) (by linarith)).2 (by linarith)⟩

lemma boundary (z : E) : z ∈ frontier K ↔ ∃ x ∈ I, z = A x ∨ z = -A x := by
  rw [frontier, compact.isClosed.closure_eq, mem_sdiff, mem, inside, not_lt, ← le_antisymm_iff]
  constructor
  · intro h
    have hx : |z 0| ≤ 12 := by
      nlinarith [sq_abs (z 0), abs_nonneg (z 1), sq_nonneg (z 1)]
    have he : q (z 0) = |z 1| + 5 := by
      unfold q
      rw [show 169 - z 0 ^ 2 = (|z 1| + 5)^2 by linarith, sqrt_sq (by positivity)]
    rcases le_total 0 (z 1) with hy | hy
    · rw [abs_of_nonneg hy] at he
      exact ⟨_, abs_le.mp hx, .inl (coords rfl (by simp [A, he]))⟩
    · rw [abs_of_nonpos hy] at he
      refine ⟨-z 0, abs_le.mp (by rwa [abs_neg]), .inr (coords (by simp [A]) ?_)⟩
      simp [A, show q (-z 0) = q (z 0) by simp [q], he]
  · rintro ⟨x, hx, rfl | rfl⟩ <;>
      simp only [A, PiLp.neg_apply, px, py, abs_neg, neg_sq, sub_add_cancel,
        abs_of_nonneg (sub_nonneg.mpr (bounds hx).2), (bounds hx).1]

-- The upper circle is the graph of a concave function.
lemma concave : ConcaveOn ℝ I q := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv huv
  have ball {t : ℝ} (ht : t ∈ I) : p t (q t) ∈ Metric.closedBall (0 : E) 13 := by
    rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 13), ds]
    norm_num [(bounds ht).1]
  have h := convex_closedBall (0 : E) 13 (ball hx) (ball hy) hu hv huv
  rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 13), ds] at h
  simp at h
  change u * q x + v * q y ≤ √(169 - (u*x + v*y)^2)
  exact Real.le_sqrt_of_sq_le (by linarith)

-- Squared distances on either arc are affine functions of this score.
def F (a b x : ℝ) := a*x + b*q x

def Peak (f : ℝ → ℝ) (m : ℝ) :=
  ∀ ⦃x y⦄, x ∈ I → y ∈ uIcc x m → f x ≤ f y

lemma peak {b m : ℝ} (hb : 0 ≤ b) (hm : m ∈ I) (h : IsMaxOn (F a b) I m) :
    Peak (F a b) m := by
  have hc : ConcaveOn ℝ I (F a b) := by
    refine ⟨concave.1, ?_⟩
    intro x hx y hy u v hu hv huv
    have H := mul_le_mul_of_nonneg_left (concave.2 hx hy hu hv huv) hb
    simp only [F, smul_eq_mul] at H ⊢
    linarith
  intro x y hx hy
  have H := (hc.quasiconcaveOn (F a b x)).ordConnected
  exact (H.uIcc_subset ⟨hx, le_rfl⟩ ⟨hm, h hx⟩ hy).2

lemma lip (hx : x ∈ I) (hy : y ∈ I) (h : x ≤ y) :
    |q x - q y| ≤ 12/5 * (y-x) := by
  obtain ⟨ex, lx⟩ := bounds hx
  obtain ⟨ey, ly⟩ := bounds hy
  have he : (q x-q y)*(q x+q y) = (y-x)*(y+x) := by nlinarith
  have hu : |y+x| ≤ 24 := abs_le.2 ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  replace he := congrArg abs he
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ q x+q y by linarith),
    abs_of_nonneg (sub_nonneg.mpr h)] at he
  linarith [mul_le_mul_of_nonneg_left (show 10 ≤ q x+q y by linarith) (abs_nonneg (q x-q y)),
    mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h)]

lemma opposite (ha : a ∈ I) : ∃ m ∈ I, Peak (F a (q a - 10)) m := by
  by_cases hb : 0 ≤ q a - 10
  · have hc : Continuous (F a (q a - 10)) := by unfold F q; fun_prop
    obtain ⟨m, hm, h⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha⟩ hc.continuousOn
    exact ⟨m, hm, peak hb hm h⟩
  -- Near an endpoint the linear term dominates the variation of q.
  obtain ⟨e, l⟩ := bounds ha
  have ht : 12/5*(10-q a) ≤ |a| := by
    apply (sq_le_sq₀ (by linarith) (abs_nonneg a)).mp
    rw [sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 2035-169*q a by linarith)]
  have H {x y} (hx : x ∈ I) (hy : y ∈ I) (h : x ≤ y) :
      |(10-q a)*(q x-q y)| ≤ |a| *(y-x) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 10-q a by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left (lip hx hy h) (show 0 ≤ 10-q a by linarith),
      mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h)]
  rcases le_total 0 a with h | h
  · refine ⟨12, by norm_num [I], ?_⟩
    intro x y hx hy
    rw [uIcc_of_le hx.2] at hy
    have h' := H hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1
    rw [abs_of_nonneg h, abs_le] at h'
    unfold F
    linarith only [h'.1]
  · refine ⟨-12, by norm_num [I], ?_⟩
    intro x y hx hy
    rw [uIcc_of_ge hx.1] at hy
    have h' := H ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2
    rw [abs_of_nonpos h, abs_le] at h'
    unfold F
    linarith only [h'.2]

lemma same (ha : a ∈ I) : Peak (F a (q a)) a := by
  apply peak (sqrt_nonneg _) ha
  intro x hx
  change F a (q a) x ≤ F a (q a) a
  unfold F
  nlinarith [(bounds ha).1, (bounds hx).1, sq_nonneg (x-a), sq_nonneg (q x-q a)]

-- Travel from left to right on the top arc, then along its central reflection.
def arc (t : ℝ) := if t ≤ 24 then A (t-12) else -A (t-36)

lemma seam : A 12 = -A (-12) := by
  apply coords <;> norm_num [A, q, show √(25 : ℝ) = 5 by norm_num]

lemma ends : arc 0 = arc 48 := by
  norm_num [arc]
  simpa using congrArg Neg.neg seam.symm

local instance periodPos : Fact (0 < (48 : ℝ)) := ⟨by norm_num⟩

def G (t : ℝ) := AddCircle.liftIco 48 0 arc (t : AddCircle (48 : ℝ))

lemma cont : Continuous G := by
  have hc : Continuous A := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    · exact (show Continuous q by unfold q; fun_prop).sub continuous_const
  have hd : Continuous arc := by
    unfold arc
    apply Continuous.if_le (hc.comp (continuous_id.sub continuous_const))
      (hc.comp (continuous_id.sub continuous_const)).neg continuous_id continuous_const
    intro t ht
    change t = 24 at ht
    norm_num [ht, seam]
  exact (AddCircle.liftIco_zero_continuous ends hd.continuousOn).comp
    (AddCircle.continuous_mk' _)

lemma per : Function.Periodic G 48 := by
  intro t
  unfold G
  rw [AddCircle.coe_add_period]

lemma arc_eq {t : ℝ} (ht : t ∈ Icc 0 48) : G t = arc t := by
  rcases ht.2.eq_or_lt with rfl | h
  · simpa only [zero_add] using (per 0).trans
      ((AddCircle.liftIco_zero_coe_apply (f := arc) (p := (48 : ℝ)) (x := 0)
        (by norm_num)).trans ends)
  exact AddCircle.liftIco_zero_coe_apply ⟨ht.1, h⟩

lemma top {t : ℝ} (h : t ∈ Icc 0 24) : G t = A (t-12) := by
  rw [arc_eq (by grind), arc, if_pos h.2]

lemma bot {t : ℝ} (h : t ∈ Icc 24 48) : G t = -A (t-36) := by
  rw [arc_eq (by grind), arc]
  split
  · have : t = 24 := by grind
    norm_num [this, seam]
  · rfl

lemma inj : InjOn G (Ico 0 48) := by
  have cross {s t : ℝ} (hs : s ∈ Ico 0 24) (ht : t ∈ Ico 24 48) : G s ≠ G t := by
    rw [top (Ico_subset_Icc_self hs), bot (Ico_subset_Icc_self ht)]
    intro h
    have h₀ := congrArg (fun z : E => z 0) h
    have h₁ := congrArg (fun z : E => z 1) h
    simp [A] at h₀ h₁
    obtain ⟨e, l⟩ := bounds (x := s-12) (by grind)
    have b := (bounds (x := t-36) (by grind)).2
    have : q (s-12) = 5 := by linarith
    rw [this] at e
    nlinarith [hs.2, ht.2, mul_pos (show 0 < s by linarith [ht.2]) (sub_pos.mpr hs.2)]
  intro s hs t ht h
  rcases lt_or_ge s 24 with u | u <;> rcases lt_or_ge t 24 with v | v
  · rw [top ⟨hs.1, u.le⟩, top ⟨ht.1, v.le⟩] at h
    have : s-12 = t-12 := congrArg (fun z : E => z 0) h
    linarith
  · exact (cross ⟨hs.1, u⟩ ⟨v, ht.2⟩ h).elim
  · exact (cross ⟨ht.1, v⟩ ⟨u, hs.2⟩ h.symm).elim
  · rw [bot ⟨u, hs.2.le⟩, bot ⟨v, ht.2.le⟩] at h
    have : s-36 = t-36 := congrArg (fun z : E => z 0) (neg_injective h)
    linarith

lemma image : G '' Ico 0 48 = frontier K := by
  ext z
  rw [boundary]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases le_total t 24 with h | h
    · exact ⟨t-12, by grind, .inl (top ⟨ht.1, h⟩)⟩
    · exact ⟨t-36, by grind, .inr (bot ⟨h, ht.2.le⟩)⟩
  have lift (t : ℝ) : G t ∈ G '' Ico 0 48 := by
    obtain ⟨s, hs, he⟩ := per.exists_mem_Ico₀ (by norm_num) t
    exact ⟨s, hs, he.symm⟩
  rintro ⟨x, hx, rfl | rfl⟩
  · simpa only [top (t := x+12) (by grind), add_sub_cancel_right] using lift (x+12)
  · simpa only [bot (t := x+36) (by grind), add_sub_cancel_right] using lift (x+36)

lemma half (t : ℝ) : G (t+24) = -G t := by
  have hp : Function.Periodic (fun x => (G (x+24), G x)) 48 := by
    intro x
    simp only [add_right_comm x 48 24, per x, per (x+24)]
  obtain ⟨x, hx, he⟩ := hp.exists_mem_Ico₀ (by norm_num) t
  simp only [Prod.mk.injEq] at he
  rw [he.1, he.2]
  rcases le_total x 24 with h | h
  · rw [bot (by grind), top (by grind), show x+24-36 = x-12 by ring]
  · rw [show x+24 = x-24+48 by ring, per, top (by grind), bot (by grind), neg_neg,
      show x-24-12 = x-36 by ring]

lemma join {β : Type} [Preorder β] {f : ℝ → β} {a b c : ℝ} (u : a ≤ b) (v : b ≤ c)
    (h : MonotoneOn f (Icc a b)) (k : MonotoneOn f (Icc b c)) : MonotoneOn f (Icc a c) :=
  Icc_union_Icc_eq_Icc u v ▸ h.union_right k (isGreatest_Icc u) (isLeast_Icc v)

lemma start {t : ℝ} (ht : t ∈ Ico 0 24) :
    UnimodalOn (fun s => dist (G t) (G (t+s))) 0 48 := by
  let a := t-12
  have ha : a ∈ I := by unfold a; grind
  obtain ⟨m, hm, hp⟩ := opposite ha
  have up {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (h : y ∈ uIcc x a) :
      dist (A a) (A y) ≤ dist (A a) (A x) := by
    have H := same ha hx h
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, ds, ds]
    simp only [A, px, py, F] at H ⊢
    linarith only [H, (bounds hx).1, (bounds hy).1]
  have down {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (h : y ∈ uIcc x m) :
      dist (A a) (-A x) ≤ dist (A a) (-A y) := by
    have H := hp hx h
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, ds, ds]
    simp [A, F] at H ⊢
    linarith only [H, (bounds hx).1, (bounds hy).1]
  have ha' : a = t-12 := rfl
  rw [top (Ico_subset_Icc_self ht)]
  refine ⟨m+36-t, by grind, join (b := 24-t) (by grind) (by grind) ?_ ?_,
    join (β := ℝᵒᵈ) (b := 48-t) (by grind) (by grind) ?_ ?_⟩
  · intro x hx y hy h
    change dist (A a) (G (t+x)) ≤ dist (A a) (G (t+y))
    rw [top (by grind), top (by grind)]
    apply up <;> grind only [mem_Icc, mem_Ico, mem_uIcc]
  · intro x hx y hy h
    change dist (A a) (G (t+x)) ≤ dist (A a) (G (t+y))
    rw [bot (by grind), bot (by grind)]
    apply down <;> grind only [mem_Icc, mem_Ico, mem_uIcc]
  · intro x hx y hy h
    change dist (A a) (G (t+y)) ≤ dist (A a) (G (t+x))
    rw [bot (by grind), bot (by grind)]
    apply down <;> grind only [mem_Icc, mem_Ico, mem_uIcc]
  · intro x hx y hy h
    change dist (A a) (G (t+y)) ≤ dist (A a) (G (t+x))
    rw [← per.sub_eq (t+y), ← per.sub_eq (t+x), top (by grind), top (by grind)]
    apply up <;> grind only [mem_Icc, mem_Ico, mem_uIcc]

lemma unimodal : IsUnimodalCurve K := by
  refine ⟨G, 48, ⟨by norm_num, cont, per, inj, image⟩, ?_⟩
  intro t
  have hp : Function.Periodic (fun x s => dist (G x) (G (x+s))) 24 := by
    intro x
    funext s
    dsimp only
    rw [add_right_comm x 24 s, half, half, dist_neg_neg]
  obtain ⟨x, hx, h⟩ := hp.exists_mem_Ico₀ (by norm_num) t
  rw [h]
  exact start hx

-- Bound arbitrary projections by compactness. Only the coordinate widths matter.
abbrev U := Metric.sphere (0 : E) 1

lemma upper (u : E) (r : ℝ) (h : ∀ z ∈ K, |⟪z, u⟫| ≤ r) : width K u ≤ r - -r := by
  have hn := (ne.mono interior_subset).image (fun z => ⟪z, u⟫)
  refine sub_le_sub (csSup_le hn ?_) (le_csInf hn ?_)
  · rintro _ ⟨z, hz, rfl⟩
    exact (abs_le.mp (h z hz)).2
  · rintro _ ⟨z, hz, rfl⟩
    exact (abs_le.mp (h z hz)).1

lemma lower (u : E) {z w : E} (hz : z ∈ K) (hw : w ∈ K) :
    ⟪z, u⟫ - ⟪w, u⟫ ≤ width K u := by
  have h := compact.image (show Continuous (fun x : E => ⟪x, u⟫) by fun_prop)
  exact sub_le_sub (le_csSup h.bddAbove (mem_image_of_mem _ hz))
    (csInf_le h.bddBelow (mem_image_of_mem _ hw))

lemma coords_inner (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

lemma wide : 24 ≤ maxWidth K := by
  obtain ⟨r, hr⟩ := compact.isBounded.exists_norm_le
  let e : U := ⟨p 1 0, by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num⟩
  refine le_trans ?_ (le_ciSup (f := fun u : U => width K u) ⟨r - -r, ?_⟩ e)
  · have h := lower e (z := p 12 0) (w := p (-12) 0)
      ((mem _).2 (by norm_num)) ((mem _).2 (by norm_num))
    norm_num [coords_inner, e] at h
    exact h
  · rintro _ ⟨u, rfl⟩
    apply upper
    intro z hz
    have hu : ‖(u : E)‖ = 1 := by simp
    exact (abs_real_inner_le_norm z u).trans (by rw [hu, mul_one]; exact hr z hz)

lemma narrow : minWidth K ≤ 16 := by
  let e : U := ⟨p 0 1, by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num⟩
  refine (ciInf_le (f := fun u : U => width K u) ⟨0, ?_⟩ e).trans
    ((upper e 8 ?_).trans (by norm_num))
  · rintro _ ⟨u, rfl⟩
    obtain ⟨z, hz⟩ := ne.mono interior_subset
    simpa using lower u hz hz
  · intro z hz
    simp [e, coords_inner]
    nlinarith [(mem z).1 hz, sq_nonneg (z 0), abs_nonneg (z 1)]

end
end Lens

open Lens in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231062.main) := by
  intro h
  have b := (div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).mp
    ((h K compact cv ne unimodal).trans narrow)
  nlinarith [wide, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

