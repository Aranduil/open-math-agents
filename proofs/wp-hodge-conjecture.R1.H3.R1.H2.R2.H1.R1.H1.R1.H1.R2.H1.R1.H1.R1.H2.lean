import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-!
# A barrier for the projective sampling reduction

For the one-dimensional problem in @William7743's moment criterion, integrate
the negative of d(x) = A ((1+2x)/(x+e))^k, where A = 6 M 2^k. The slope
magnitude decreases on the whole half-line, giving global lower support.

Take P(x) = k (1-x) d(x)/(x+e/2) and Q(x) = (1-x) (P(x)-d(x)).
The source term becomes d(x) k (1-x) e/(2x+e). It is large on [0,e].
The half-scale shift in P leaves a strict margin over the curvature of G
after multiplying by (1-x)². Compactness gives one radius at which this
comparison holds around every center. The logarithmic upper support
then follows from the tangent inequality for a concave function.
-/

namespace GreenBarrier

lemma logBound {x h y : ℝ} (hx : x ≤ 1/2) (hh : 0 < h) (hu : h ≤ 1/16)
    (hd : |y-x| ≤ h) :
    Real.log (1-x) - Real.log (1-y) ≤ (y-x)/(1-x) + (y-x)^2/(2*(1-x)*(1-x-h)) := by
  let a := 1 - x
  let b := y - x
  have ha : 0 < a := by dsimp [a]; linarith
  have hah : 0 < a - h := by dsimp [a]; linarith
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : t * b ≤ h :=
    (mul_le_mul_of_nonneg_left (le_trans (le_abs_self b) hd) ht.1).trans
      (mul_le_of_le_one_left hh.le ht.2)
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < a - t * b :=
    hah.trans_le (sub_le_sub_left (hseg t ht) a)
  -- Parametrize the segment so the sign of b drops out of the derivative.
  let F (t : ℝ) := Real.log a - Real.log (a - t * b) - (t * b) / a -
    (t * b)^2 / (2 * a * (a - h))
  let D (t : ℝ) := t * b^2 * (t * b - h) / ((a - t * b) * a * (a - h))
  have diff (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt F (D t) t := by
    have ht' := hpos t ht
    have db : HasDerivAt (fun u : ℝ => u * b) b t := by
      simpa using (hasDerivAt_id' t).mul_const b
    have dlog := ((db.const_sub a).log ht'.ne').const_sub (Real.log a)
    have deq : D t = -(-b / (a - t * b)) - b / a -
        ((2 : ℕ) * (t * b) ^ (2 - 1 : ℕ) * b) / (2 * a * (a - h)) := by
      unfold D
      norm_num
      field_simp
      ring
    rw [deq]
    exact (dlog.sub (db.div_const a)).sub ((db.pow 2).div_const (2 * a * (a - h)))
  have anti : AntitoneOn F (Set.Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := D) (convex_Icc _ _)
      (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (diff t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht'.1 (sq_nonneg b))
        (sub_nonpos.mpr (hseg t ht')))
      (mul_nonneg (mul_nonneg (hpos t ht').le ha.le) hah.le)
  have H : F 1 ≤ F 0 := anti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have eq : a - b = 1 - y := by dsimp [a, b]; ring
  simp only [F, one_mul, eq, zero_mul, sub_zero, sub_self, zero_div,
    zero_pow (by decide : (2 : ℕ) ≠ 0)] at H
  exact sub_le_iff_le_add'.mp (sub_nonpos.mp H)

private lemma tangent (f g j : ℝ → ℝ) (x y : ℝ)
    (hf : ∀ t ∈ Set.uIcc x y, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.uIcc x y, HasDerivAt g (j t) t)
    (hj : ∀ t ∈ Set.uIcc x y, 0 ≤ j t) :
    g x * (y - x) ≤ f y - f x := by
  have cv : Convex ℝ (Set.uIcc x y) := convex_uIcc x y
  have mono : MonotoneOn g (Set.uIcc x y) :=
    monotoneOn_of_hasDerivWithinAt_nonneg cv
      (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => hj t (interior_subset ht))
  have cf : ContinuousOn f (Set.uIcc x y) :=
    fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have df : DifferentiableOn ℝ f (interior (Set.uIcc x y)) :=
    fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
  rcases le_total x y with h | h
  · refine cv.mul_sub_le_image_sub_of_le_deriv cf df ?_ x Set.left_mem_uIcc y
      Set.right_mem_uIcc h
    intro t ht
    have ht' := interior_subset ht
    rw [(hf t ht').deriv]
    exact mono Set.left_mem_uIcc ht' (by rw [Set.uIcc_of_le h] at ht'; exact ht'.1)
  · have bound : f x - f y ≤ g x * (x - y) := by
      refine cv.image_sub_le_mul_sub_of_deriv_le cf df ?_ y Set.right_mem_uIcc x
        Set.left_mem_uIcc h
      intro t ht
      have ht' := interior_subset ht
      rw [(hf t ht').deriv]
      exact mono ht' Set.left_mem_uIcc
        (by rw [Set.uIcc_comm, Set.uIcc_of_le h] at ht'; exact ht'.2)
    linarith

lemma support (d B : ℝ → ℝ) (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt d (-B x) x)
    (hb : ∀ x : ℝ, 0 ≤ x → 0 ≤ B x) :
    ∃ G : ℝ → ℝ, (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → G x - d x * (y-x) ≤ G y) ∧
      ∀ x y P Q : ℝ, 0 ≤ x → x ≤ 1/2 → 0 ≤ y → y ≤ 3/4 → P = d x + Q / (1-x) →
      (∀ t ∈ Set.uIcc x y, (1-t)^2 * B t ≤ Q) →
      G y - G x ≤ -P * (y-x) + Q * (Real.log (1-x) - Real.log (1-y)) := by
  let a : ℝ → ℝ := fun t => -d (max t 0)
  have dc : ContinuousOn d (Set.Ici 0) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have ca : Continuous a :=
    (dc.comp_continuous (continuous_id.max (continuous_const (y := (0 : ℝ))))
      (fun t => le_max_right t 0)).neg
  let G : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, a u
  have dG (t : ℝ) (ht : 0 ≤ t) : HasDerivAt G (-d t) t := by
    have e : a t = -d t := by simp [a, max_eq_left ht]
    rw [← e]
    exact intervalIntegral.integral_hasDerivAt_right (ca.intervalIntegrable _ _)
      ca.aestronglyMeasurable.stronglyMeasurableAtFilter ca.continuousAt
  refine ⟨G, ?_, ?_⟩
  · intro x y hx hy
    have nn (t : ℝ) (ht : t ∈ Set.uIcc x y) : 0 ≤ t :=
      le_trans (le_inf hx hy) ht.1
    have bound := tangent G (-d) B x y (fun t ht => dG t (nn t ht))
      (fun t ht => by simpa only [neg_neg] using (hd t (nn t ht)).neg)
      (fun t ht => hb t (nn t ht))
    simp only [Pi.neg_apply] at bound
    linarith
  · intro x y P Q hx hx' hy hy' hP hQ
    have ht' (t : ℝ) (ht : t ∈ Set.uIcc x y) : 0 ≤ t ∧ 0 < 1-t := by
      have ht3 : t ∈ Set.Icc (0 : ℝ) (3/4) :=
        Set.uIcc_subset_Icc ⟨hx, by linarith⟩ ⟨hy, hy'⟩ ht
      exact ⟨ht3.1, by linarith [ht3.2]⟩
    let f := fun t => -G t - P * t - Q * Real.log (1-t)
    let g := fun t => d t - P + Q / (1-t)
    let j := fun t => -B t + Q / (1-t)^2
    have hf (t : ℝ) (ht : t ∈ Set.uIcc x y) : HasDerivAt f (g t) t := by
      obtain ⟨ht0, ht1⟩ := ht' t ht
      have dl := ((hasDerivAt_id' t).const_sub (1 : ℝ)).log ht1.ne'
      have df := ((dG t ht0).neg.sub ((hasDerivAt_id' t).const_mul P)).sub (dl.const_mul Q)
      change HasDerivAt f (- -d t - P * 1 - Q * (-1 / (1-t))) t at df
      convert df using 1
      dsimp [g]
      ring
    have hg (t : ℝ) (ht : t ∈ Set.uIcc x y) : HasDerivAt g (j t) t := by
      obtain ⟨ht0, ht1⟩ := ht' t ht
      have dr := (hasDerivAt_const t Q).fun_div ((hasDerivAt_id' t).const_sub (1 : ℝ)) ht1.ne'
      have hsum := ((hd t ht0).sub_const P).add dr
      change HasDerivAt g (-B t + (0 * (1-t) - Q * -1) / (1-t)^2) t at hsum
      simpa only [j, zero_mul, mul_neg, mul_one, zero_sub, neg_neg] using hsum
    have hj (t : ℝ) (ht : t ∈ Set.uIcc x y) : 0 ≤ j t := by
      have le : B t ≤ Q / (1-t)^2 :=
        (le_div_iff₀ (pow_pos (ht' t ht).2 2)).mpr (by simpa only [mul_comm] using hQ t ht)
      dsimp [j]
      linarith
    have s := tangent f g j x y hf hg hj
    have gx : g x = 0 := by dsimp [g]; rw [hP]; ring
    rw [gx, zero_mul] at s
    dsimp [f] at s
    linarith

lemma uniform (P Q B : ℝ → ℝ) (hp : ContinuousOn P (Set.Icc 0 (1/2)))
    (hq : ContinuousOn Q (Set.Icc 0 (1/2))) (hb : ContinuousOn B (Set.Icc 0 (3/4)))
    (hgap : ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → (1-x)^2 * B x < Q x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → (P x + Q x)*δ ≤ 1 ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ 3/4 → |y-x| ≤ δ → (1-y)^2 * B y ≤ Q x := by
  let F : ℝ → ℝ := fun t => (1-t)^2 * B t
  have hF : ContinuousOn F (Set.Icc 0 (3/4)) := by
    unfold F
    fun_prop
  have hsub : Set.Icc (0 : ℝ) (1/2) ⊆ Set.Icc 0 (3/4) :=
    Set.Icc_subset_Icc le_rfl (by norm_num)
  have hne : (Set.Icc (0 : ℝ) (1/2)).Nonempty := ⟨0, le_rfl, by norm_num⟩
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hq.sub (hF.mono hsub))
  obtain ⟨b, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (hp.add hq)
  have hpos : 0 < Q a - F a := sub_pos.mpr (hgap a ha.1 ha.2)
  obtain ⟨d, hd, hdF⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hF)
      (Q a - F a) hpos
  let C : ℝ := |P b + Q b| + 1
  have hC : 0 < C := by unfold C; positivity
  let δ := min (d/2) (1/C)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro x hx₀ hx₁
  have hx : x ∈ Set.Icc (0 : ℝ) (1/2) := ⟨hx₀, hx₁⟩
  constructor
  · have hbound : P x + Q x ≤ P b + Q b := hmax hx
    have hle : P x + Q x ≤ C := by
      unfold C
      linarith [le_abs_self (P b + Q b)]
    exact (mul_le_mul_of_nonneg_right hle hδ.le).trans
      ((le_div_iff₀' hC).mp (min_le_right _ _))
  · intro y hy₀ hy₁ hyx
    have hdist : dist y x < d := by
      rw [Real.dist_eq]
      exact (hyx.trans (min_le_left _ _)).trans_lt (half_lt_self hd)
    have hdiff : dist (F y) (F x) < Q a - F a :=
      hdF y ⟨hy₀, hy₁⟩ x (hsub hx) hdist
    rw [Real.dist_eq] at hdiff
    have hm : Q a - F a ≤ Q x - F x := hmin hx
    change F y ≤ Q x
    linarith [(abs_lt.mp hdiff).2]

/-- The rational factor has a particularly simple logarithmic derivative. -/
lemma slope_deriv (A e : ℝ) (k : ℕ) (he : 0 < e) (hk : 2 ≤ k)
    {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t : ℝ => A * ((1+2*t)/(t+e))^k)
      (-(A * ((1+2*x)/(x+e))^k * ((k:ℝ)/(x+e) - 2*k/(1+2*x)))) x := by
  let f := fun t : ℝ => (1+2*t)/(t+e)
  have hf : HasDerivAt f (f x * (2/(1+2*x) - 1/(x+e))) x := by
    have h := ((hasDerivAt_id' x).const_mul 2).const_add 1
    refine (h.div ((hasDerivAt_id' x).add_const e) (by dsimp; positivity)).congr_deriv ?_
    dsimp [f]
    field_simp
  have hpow : f x ^ k = f x ^ (k-1) * f x := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ k by omega)]
  change HasDerivAt (fun t => A * (f t)^k)
    (-(A * f x^k * ((k:ℝ)/(x+e) - 2*k/(1+2*x)))) x
  refine ((hf.pow k).const_mul A).congr_deriv ?_
  rw [hpow]
  ring

/-- The change from e to e/2 in the denominator gives a strict gap, even
at the endpoint k = 2, x = 1/2. -/
lemma curvature_gap {k d e x : ℝ} (hk : 2 ≤ k) (hd : 0 < d)
    (he : 0 < e) (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    (1-x)^2 * (d * (k/(x+e) - 2*k/(1+2*x))) <
      (1-x) * ((1-x) * (k/(x+e/2)) * d - d) := by
  have ha : 0 < 1-x := by linarith
  have h₁ : k / (x+e) < k / (x+e/2) :=
    div_lt_div_of_pos_left (by linarith) (by positivity) (by linarith)
  have h₂ : 1/(1-x) ≤ 2*k/(1+2*x) := by
    rw [div_le_div_iff₀ ha (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) ha.le]
  have hs : k/(x+e) - 2*k/(1+2*x) < k/(x+e/2) - 1/(1-x) := by linarith
  calc
    _ < (1-x)^2 * (d * (k/(x+e/2) - 1/(1-x))) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hs hd) (by positivity)
    _ = _ := by field_simp

/-- The two supporting coefficients produce a positive source on [0,e]. -/
lemma source_bound {k M d e x : ℝ} (hk : 2 ≤ k) (hd : 0 < d)
    (he : 0 < e) (hx : 0 ≤ x) (hu : x ≤ 1/2) (hlarge : x ≤ e → 6*M ≤ d) :
    let P := (1-x) * (k/(x+e/2)) * d
    let Q := (1-x) * (P - d)
    (if x ≤ e then 2*M else 0) ≤ P * (k-(k+1)*x) - Q*k := by
  intro P Q
  have ha : 0 < 1-x := by linarith
  have hid : P * (k-(k+1)*x) - Q*k = d * (k*(1-x)) * e / (2*x+e) := by
    unfold Q P
    field_simp
    ring
  rw [hid]
  split_ifs with h
  · have h₁ : 1 ≤ k*(1-x) := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) ha.le]
    apply le_trans (b := d / 3) (by linarith [hlarge h])
    rw [le_div_iff₀ (by positivity)]
    have h₂ := mul_le_mul_of_nonneg_left (show 2*x+e ≤ 3*e by linarith) hd.le
    have h₃ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hd.le he.le)
    linarith
  · positivity

end GreenBarrier

open GreenBarrier

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H2 := by
  intro k M hk hM
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let A := 6 * M * 2^k
  have ha : 1 ≤ A := by
    have hh : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (by linarith) hh
  have hap : 0 < A := by linarith
  refine ⟨A * 2^k, one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ (by norm_num)), ?_⟩
  intro e he he'
  let d := fun t : ℝ => A * ((1+2*t)/(t+e))^k
  let B := fun t : ℝ => d t * ((k:ℝ)/(t+e) - 2*k/(1+2*t))
  let P := fun t : ℝ => (1-t) * ((k:ℝ)/(t+e/2)) * d t
  let Q := fun t : ℝ => (1-t) * (P t - d t)
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt d (-B x) x :=
    slope_deriv A e k he hk hx
  have hdpos (x : ℝ) (hx : 0 ≤ x) : 0 < d x := by
    unfold d
    positivity
  have hb (x : ℝ) (hx : 0 ≤ x) : 0 ≤ B x := by
    apply mul_nonneg (hdpos x hx).le
    apply sub_nonneg.mpr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (show 0 ≤ 1 - 2 * e by linarith)]
  have gap (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1/2) : (1-x)^2 * B x < Q x :=
    curvature_gap hk' (hdpos x hx) he hx hu
  have cd {b : ℝ} : ContinuousOn d (Set.Icc 0 b) :=
    fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
  have cp : ContinuousOn P (Set.Icc 0 (1/2)) := by
    have hn : ∀ t ∈ Set.Icc (0 : ℝ) (1/2), t+e/2 ≠ 0 := by
      intro t ht
      have := ht.1
      positivity
    exact ((continuousOn_const.sub continuousOn_id).mul
      (continuousOn_const.div (continuousOn_id.add continuousOn_const) hn)).mul cd
  have cq : ContinuousOn Q (Set.Icc 0 (1/2)) :=
    (continuousOn_const.sub continuousOn_id).mul (cp.sub cd)
  have cb : ContinuousOn B (Set.Icc 0 (3/4)) := by
    refine cd.mul ((continuousOn_const.div (continuousOn_id.add continuousOn_const) ?_).sub
      (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_))
    all_goals
      intro t ht
      have := ht.1
      dsimp
      positivity
  obtain ⟨δ, hδ, radius⟩ := uniform P Q B cp cq cb gap
  obtain ⟨G, lower, upper⟩ := support d B hd hb
  refine ⟨δ, hδ, G, d, P, Q, ?_⟩
  intro x hx hu
  have hx' : 0 < 1-x := by linarith
  have hdx := hdpos x hx
  refine ⟨fun y hy => lower x y hx hy, hdx.le, ?_, ?_, ?_, (radius x hx hu).1, ?_, ?_⟩
  · unfold d
    rw [mul_assoc, ← mul_pow]
    apply mul_le_mul_of_nonneg_left _ hap.le
    apply pow_le_pow_left₀ (by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hx (show 0 ≤ 1-2*x by linarith)]
  · unfold P
    positivity
  · exact (lt_of_le_of_lt (mul_nonneg (sq_nonneg _) (hb x hx)) (gap x hx hu)).le
  · have hbig (hle : x ≤ e) : 6 * (M/e^k) ≤ d x := by
      have h₁ : 1 / e ≤ 2 * ((1+2*x)/(x+e)) := by
        rw [← mul_div_assoc, div_le_div_iff₀ he (by positivity)]
        nlinarith [mul_nonneg hx he.le]
      have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ k)
        (show 0 ≤ 6 * M by linarith)
      rw [div_pow, one_pow, mul_pow] at h₂
      unfold d A
      simpa only [div_eq_mul_inv, one_mul, mul_assoc] using h₂
    have hs := source_bound hk' hdx he hx hu hbig
    rw [mul_div_assoc (2:ℝ) M]
    exact hs
  · intro h y hh hu' hδ' hy hxy
    have hy' : y ≤ 3/4 := by linarith [(abs_le.mp hxy).2]
    refine ⟨logBound hu hh hu' hxy, upper x y (P x) (Q x) hx hu hy hy' ?_ ?_⟩
    · unfold Q
      field_simp
      ring
    · intro t ht
      apply (radius x hx hu).2 t
      all_goals
        obtain ⟨hl,hr⟩ := abs_le.mp hxy
        rcases Set.mem_uIcc.mp ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
          first | linarith | (rw [abs_le]; constructor <;> linarith)
