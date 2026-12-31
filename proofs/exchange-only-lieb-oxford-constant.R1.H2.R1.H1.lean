import OMAReductions.R_exchange_only_lieb_oxford_constant_R1_H2_R1
import Mathlib

/-!
Matrix weights of size two in the exchange-only Lieb-Oxford problem

Let B ≥ 0 be a constant for which the scalar lattice inequality of step R1.H2 holds.
Then the matrix inequality holds with the same B for every finite family of positive
semidefinite two by two matrices with sum one.

Scope
This proves H1. It does not settle H2, which concerns matrices of size at least three,
and it does not settle the inequality for general Slater determinants.

Credit
The argument is that of Ye Li, Nearly Tight Lieb-Oxford Bound on the Exchange Energy
(arXiv 2612.19596, December 2026), Section IV and Supplemental Material SII, which proves
the bound with the one-electron constant for all two-electron determinants. That
preprint also proves, for every number of electrons, the bound with a constant larger
by at most 2.3e-5. Here its two-electron argument is carried over to lattice weights,
with matrices that need not have rank one. The lattice step and the comparison of its
scalar constant with the one-electron constant come from the reduction
exchange-only-lieb-oxford-constant.R1.
No priority is claimed.

Outline
Replace the lattice kernel by the larger mean of 1/|x - y| over pairs of unit cubes.
That kernel is positive semidefinite, by writing 1/|x - y| as a mixture of Gaussians.
Write each matrix by its trace t and a direction vector in three-space, and write the
direction as the mean of two unit vectors.
Rotate the coordinates so that the three second moments agree.
The six weights (t/4)(1 ± √3 s)², averaged over the two unit vectors, have mass one each.
Apply the one-electron bound to each. Their quadratic forms add up to three times the
exchange form plus a nonnegative remainder.
A scalar inequality for 8/3 powers bounds the sum of their 4/3 powers.
-/

namespace TwoEl

section

/-- Tangent bound for the power two thirds. -/
lemma pow_tangent {y w : ℝ} (hy : 0 ≤ y) (hw : 0 < w) :
    y ^ (8 / 3 : ℝ) ≤ y ^ 2 * (w ^ 2 / 3 + 2 * y / (3 * w)) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ^ 3 = y :=
    ⟨y ^ (1 / 3 : ℝ), Real.rpow_nonneg hy _, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num⟩
  have h : (u ^ 3) ^ (8 / 3 : ℝ) = (u ^ 3) ^ 2 * u ^ 2 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu]
    norm_num
    ring
  rw [h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : w ^ 2 / 3 + 2 * u ^ 3 / (3 * w) - u ^ 2 = (w - u) ^ 2 * (w + 2 * u) / (3 * w) := by
    field_simp
    ring
  have h2 : 0 ≤ (w - u) ^ 2 * (w + 2 * u) / (3 * w) := by positivity
  linarith

/-- The two powers attached to one coordinate. -/
noncomputable def G (x : ℝ) : ℝ :=
  ((1 + x) / 2) ^ (8 / 3 : ℝ) + (|1 - x| / 2) ^ (8 / 3 : ℝ)

lemma G_split {x w v : ℝ} (hx : 1 ≤ x) (hw : 0 < w) (hv : 0 < v) :
    G x ≤ ((1 + x) / 2) ^ 2 * (w ^ 2 / 3 + 2 * ((1 + x) / 2) / (3 * w)) +
      ((x - 1) / 2) ^ 2 * (v ^ 2 / 3 + 2 * ((x - 1) / 2) / (3 * v)) := by
  unfold G
  rw [abs_of_nonpos (by linarith : 1 - x ≤ 0), neg_sub]
  exact add_le_add (pow_tangent (by linarith) hw) (pow_tangent (by linarith) hv)

lemma G_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : G x ≤ (1 + 2 * x ^ 2) / 3 := by
  unfold G
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 - x)]
  have a := pow_tangent (y := (1 + x) / 2) (by linarith) one_pos
  have b := pow_tangent (y := (1 - x) / 2) (by linarith) one_pos
  nlinarith only [a, b]

/-- Third order expansion at one, an upper bound everywhere. -/
lemma pow_cubic {y : ℝ} (hy : 0 ≤ y) :
    y ^ (8 / 3 : ℝ) ≤ y ^ 2 * (1 + 2 / 3 * (y - 1) - (y - 1) ^ 2 / 9 + 4 / 81 * (y - 1) ^ 3) := by
  obtain ⟨u, hu, rfl⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ^ 3 = y :=
    ⟨y ^ (1 / 3 : ℝ), Real.rpow_nonneg hy _, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num⟩
  have h : (u ^ 3) ^ (8 / 3 : ℝ) = (u ^ 3) ^ 2 * u ^ 2 := by
    rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu]
    norm_num
    ring
  rw [h]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2 : 0 ≤ (1/81: ℝ) * (u - 1) ^ 4 * (4*u^5 + 16*u^4 + 40*u^3 + 59*u^2 + 56*u + 14) ^ 1 := by positivity
  nlinarith only [h2]

/-- A sharper bound near zero. -/
lemma G_zero {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : G x ≤ 0.31499 + 0.7 * x ^ 2 := by
  unfold G
  rw [abs_of_nonneg (by linarith : 0 ≤ 1 - x), Real.div_rpow (by linarith) (by norm_num),
    Real.div_rpow (by linarith) (by norm_num), ← add_div, div_eq_mul_inv]
  have a := pow_cubic (y := 1 + x) (by linarith)
  have b := pow_cubic (y := 1 - x) (by linarith)
  have hc : ((2 : ℝ) ^ (8 / 3 : ℝ))⁻¹ ≤ 0.157492 := by
    have h : (((2 : ℝ) ^ (8 / 3 : ℝ))⁻¹) ^ 3 = 1 / 256 := by
      rw [inv_pow, ← Real.rpow_mul_natCast (by norm_num)]
      norm_num
    by_contra! hh
    have := pow_lt_pow_left₀ hh (by norm_num) (by norm_num : 3 ≠ 0)
    rw [h] at this
    norm_num at this
  have hs : (1 + x) ^ (8 / 3 : ℝ) + (1 - x) ^ (8 / 3 : ℝ) ≤ 2 * (1 + 20 / 9 * x ^ 2) := by
    nlinarith only [a, b, sq_nonneg (x ^ 2)]
  refine (mul_le_mul hs hc (by positivity) (by positivity)).trans ?_
  nlinarith only [sq_nonneg x]

lemma G_mid {x : ℝ} (h0 : 1 ≤ x) (h1 : x ^ 2 ≤ 1.9) : G x ≤ (1 + 2 * x ^ 2) / 3 := by
  have hx : x ≤ 1.3785 := by nlinarith
  rcases le_total x 1.25 with h | h
  · have a := G_split h0 one_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have b := mul_nonneg (sq_nonneg (x - 1)) (sub_nonneg.2 h)
    norm_num at a b
    linarith only [a, b]
  · have a := G_split (w := 1.05) (v := 0.56) h0 (by norm_num) (by norm_num)
    norm_num at a
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hx),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hx)) (sub_nonneg.2 h)]

lemma G_near {x : ℝ} (h0 : 0 ≤ x) (h1 : 1.9 ≤ x ^ 2) (h2 : x ^ 2 ≤ 2) :
    G x ≤ (1 + 2 * x ^ 2) / 3 + 0.001 := by
  have ha : 1.378 ≤ x := by nlinarith
  have hb : x ≤ 1.4143 := by nlinarith
  have a := G_split (x := x) (w := 1.06) (v := 0.58) (by linarith) (by norm_num) (by norm_num)
  norm_num at a
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb),
    mul_nonneg (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)) h0]

lemma G_high {x : ℝ} (h0 : 0 ≤ x) (h1 : 1.9 ≤ x ^ 2) (h2 : x ^ 2 ≤ 3) :
    G x ≤ 3 - (2 * 0.31499 + 0.7 * (3 - x ^ 2)) := by
  have ha : 1.378 ≤ x := by nlinarith
  have hb : x ≤ 1.7321 := by nlinarith
  rcases le_total x 1.55 with h | h
  · have a := G_split (x := x) (w := 1.077) (v := 0.62) (by linarith) (by norm_num) (by norm_num)
    norm_num at a
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h),
      mul_nonneg (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 h)) h0]
  · have a := G_split (x := x) (w := 1.1) (v := 0.69) (by linarith) (by norm_num) (by norm_num)
    norm_num at a
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hb),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hb)) h0]

lemma G_line {x : ℝ} (h0 : 0 ≤ x) (h1 : x ^ 2 ≤ 1.9) : G x ≤ (1 + 2 * x ^ 2) / 3 :=
  (le_total x 1).elim (G_small h0) fun h => G_mid h h1

lemma G_sum_aux {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 3) (h1 : 1.9 ≤ x ^ 2) : G x + G y + G z ≤ 3 := by
  have key {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x ^ 2 + y ^ 2 + z ^ 2 = 3)
      (hy1 : 1 ≤ y) : G x + G y + G z ≤ 3 := by
    have a := G_near hx h1 (by nlinarith)
    have b := G_mid hy1 (by nlinarith)
    have c := G_zero hz (by nlinarith)
    nlinarith
  rcases le_total 1 y with hy1 | hy1
  · exact key hy hz h hy1
  rcases le_total 1 z with hz1 | hz1
  · linarith [key hz hy (by linarith) hz1]
  have a := G_high hx h1 (by nlinarith)
  have b := G_zero hy hy1
  have c := G_zero hz hz1
  nlinarith

/-- The scalar inequality for the six auxiliary weights. -/
lemma G_sum {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 3) : G x + G y + G z ≤ 3 := by
  rcases le_total 1.9 (x ^ 2) with h1 | h1
  · exact G_sum_aux hx hy hz h h1
  rcases le_total 1.9 (y ^ 2) with h2 | h2
  · linarith [G_sum_aux hy hx hz (by linarith) h2]
  rcases le_total 1.9 (z ^ 2) with h3 | h3
  · linarith [G_sum_aux hz hx hy (by linarith) h3]
  linarith [G_line hx h1, G_line hy h2, G_line hz h3]

end

section

section frame
variable {X : Type*} (J : Finset X) (w : X → ℝ)

/-- Weighted second moment. -/
def Q (f : X → ℝ) : ℝ := ∑ x ∈ J, w x * f x ^ 2

/-- Weighted first moment. -/
def L (f : X → ℝ) : ℝ := ∑ x ∈ J, w x * f x

lemma Q_rot (f g : X → ℝ) (c d : ℝ) : Q J w (fun x => c * f x + d * g x) =
    c ^ 2 * Q J w f + 2 * c * d * (∑ x ∈ J, w x * (f x * g x)) + d ^ 2 * Q J w g := by
  unfold Q
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

lemma L_rot (f g : X → ℝ) (c d : ℝ) (hf : L J w f = 0) (hg : L J w g = 0) :
    L J w (fun x => c * f x + d * g x) = 0 := by
  have : L J w (fun x => c * f x + d * g x) = c * L J w f + d * L J w g := by
    unfold L
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [this, hf, hg]; ring

/-- Rotating two coordinates reaches every intermediate second moment. -/
lemma rot (f g : X → ℝ) {m : ℝ} (h1 : Q J w f ≤ m) (h2 : m ≤ Q J w g) :
    ∃ c d : ℝ, c ^ 2 + d ^ 2 = 1 ∧ Q J w (fun x => c * f x + d * g x) = m := by
  let F := fun θ : ℝ => Q J w (fun x => Real.cos θ * f x + Real.sin θ * g x)
  have hF : Continuous F := by
    unfold F Q
    fun_prop
  have a : F 0 = Q J w f := by simp [F]
  have b : F (Real.pi / 2) = Q J w g := by simp [F]
  obtain ⟨θ, _, h⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    hF.continuousOn (show m ∈ Set.Icc (F 0) (F (Real.pi / 2)) by rw [a, b]; exact ⟨h1, h2⟩)
  exact ⟨_, _, Real.cos_sq_add_sin_sq θ, h⟩

/-- Three functions with the same inner products, centred and balanced. -/
def Good (f1 f2 f3 : X → ℝ) (m : ℝ) : Prop :=
  ∃ g1 g2 g3 : X → ℝ,
    (∀ x y, g1 x * g1 y + g2 x * g2 y + g3 x * g3 y = f1 x * f1 y + f2 x * f2 y + f3 x * f3 y) ∧
    (L J w g1 = 0 ∧ L J w g2 = 0 ∧ L J w g3 = 0) ∧
    (Q J w g1 = m ∧ Q J w g2 = m ∧ Q J w g3 = m)

variable {J w}

lemma good_two {f1 f2 f3 : X → ℝ} {m : ℝ} (l1 : L J w f1 = 0) (l2 : L J w f2 = 0)
    (l3 : L J w f3 = 0) (h1 : Q J w f1 = m) (h2 : Q J w f2 ≤ m)
    (hs : Q J w f1 + Q J w f2 + Q J w f3 = 3 * m) : Good J w f1 f2 f3 m := by
  obtain ⟨c, d, hc, h⟩ := rot J w f2 f3 h2 (by linarith)
  refine ⟨f1, _, fun x => (-d) * f2 x + c * f3 x, ?_, ⟨l1, L_rot J w _ _ c d l2 l3,
    L_rot J w _ _ _ _ l2 l3⟩, h1, h, ?_⟩
  · intro x y
    linear_combination (f2 x * f2 y + f3 x * f3 y) * hc
  · rw [Q_rot] at h ⊢
    linear_combination hs - h1 - h + (Q J w f2 + Q J w f3) * hc

lemma good_swap {f1 f2 f3 : X → ℝ} {m : ℝ} (h : Good J w f1 f3 f2 m) : Good J w f1 f2 f3 m := by
  obtain ⟨g1, g2, g3, a, b, c⟩ := h
  exact ⟨g1, g2, g3, fun x y => by linarith [a x y], b, c⟩

lemma good_swap' {f1 f2 f3 : X → ℝ} {m : ℝ} (h : Good J w f2 f1 f3 m) : Good J w f1 f2 f3 m := by
  obtain ⟨g1, g2, g3, a, b, c⟩ := h
  exact ⟨g1, g2, g3, fun x y => by linarith [a x y], b, c⟩

lemma good_one {f1 f2 f3 : X → ℝ} {m : ℝ} (l1 : L J w f1 = 0) (l2 : L J w f2 = 0)
    (l3 : L J w f3 = 0) (h1 : Q J w f1 ≤ m) (h2 : m ≤ Q J w f2)
    (hs : Q J w f1 + Q J w f2 + Q J w f3 = 3 * m) : Good J w f1 f2 f3 m := by
  obtain ⟨c, d, hc, h⟩ := rot J w f1 f2 h1 h2
  have l1' := L_rot J w _ _ c d l1 l2
  have l2' := L_rot J w _ _ (-d) c l1 l2
  have hs' : Q J w (fun x => c * f1 x + d * f2 x) + Q J w (fun x => (-d) * f1 x + c * f2 x) +
      Q J w f3 = 3 * m := by
    rw [Q_rot, Q_rot]
    linear_combination hs + (Q J w f1 + Q J w f2) * hc
  have key : Good J w (fun x => c * f1 x + d * f2 x) (fun x => (-d) * f1 x + c * f2 x) f3 m := by
    rcases le_total (Q J w (fun x => (-d) * f1 x + c * f2 x)) m with h3 | h3
    · exact good_two l1' l2' l3 h h3 hs'
    · exact good_swap (good_two l1' l3 l2' h (by linarith) (by linarith))
  obtain ⟨g1, g2, g3, a, b, e⟩ := key
  refine ⟨g1, g2, g3, fun x y => ?_, b, e⟩
  rw [a]
  linear_combination (f1 x * f1 y + f2 x * f2 y) * hc

lemma good {f1 f2 f3 : X → ℝ} {m : ℝ} (l1 : L J w f1 = 0) (l2 : L J w f2 = 0)
    (l3 : L J w f3 = 0) (hs : Q J w f1 + Q J w f2 + Q J w f3 = 3 * m) :
    Good J w f1 f2 f3 m := by
  rcases le_total (Q J w f1) m with h1 | h1
  · rcases le_total m (Q J w f2) with h2 | h2
    · exact good_one l1 l2 l3 h1 h2 hs
    · exact good_swap (good_one l1 l3 l2 h1 (by linarith) (by linarith))
  · rcases le_total (Q J w f2) m with h2 | h2
    · exact good_swap' (good_one l2 l1 l3 h2 h1 (by linarith))
    · refine good_swap (good_swap' (good_one l3 l1 l2 ?_ h1 (by linarith)))
      linarith

end frame

/-- A point of the unit ball is the midpoint of two unit vectors. -/
lemma two_units (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 ≤ 1) :
    ∃ s1 s2 s3 : Bool → ℝ, (∀ e, s1 e ^ 2 + s2 e ^ 2 + s3 e ^ 2 = 1) ∧
      s1 true + s1 false = 2 * a ∧ s2 true + s2 false = 2 * b ∧ s3 true + s3 false = 2 * c := by
  obtain ⟨x, y, hxy, hp⟩ : ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ a * x + b * y = 0 := by
    by_cases h0 : a ^ 2 + b ^ 2 = 0
    · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact ⟨1, 0, by norm_num, by simp [ha]⟩
    · have hr : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hs := Real.sq_sqrt hr.le
      have hs0 := (Real.sqrt_pos.2 hr).ne'
      refine ⟨-b / √(a ^ 2 + b ^ 2), a / √(a ^ 2 + b ^ 2), ?_, by ring⟩
      rw [div_pow, div_pow, hs]
      field_simp
      ring
  let r := √(1 - (a ^ 2 + b ^ 2 + c ^ 2))
  have hr : r ^ 2 = 1 - (a ^ 2 + b ^ 2 + c ^ 2) := Real.sq_sqrt (by linarith)
  refine ⟨fun e => if e then a + r * x else a - r * x, fun e => if e then b + r * y else b - r * y,
    fun _ => c, ?_, by simp; ring, by simp; ring, by ring⟩
  intro e
  cases e
  · simp only [Bool.false_eq_true, if_false]
    linear_combination hr + r ^ 2 * hxy - 2 * r * hp
  · simp only [if_true]
    linear_combination hr + r ^ 2 * hxy + 2 * r * hp

end

section

open MeasureTheory Set

abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A positive mixture of nonnegative quadratic forms is nonnegative. -/
lemma mix {P : Type*} [MeasurableSpace P] (μ : Measure P) [SFinite μ] (F : V × V → ℝ)
    (k : P → V × V → ℝ) (K : V × V → ℝ)
    (hF : AEStronglyMeasurable F (volume.prod volume))
    (hk : Measurable fun q : (V × V) × P => k q.2 q.1) (hk0 : ∀ p z, 0 ≤ k p z)
    (hK : ∀ᵐ z ∂(volume : Measure V).prod volume, Integrable (fun p => k p z) μ ∧
      ∫ p, k p z ∂μ = K z)
    (hi : Integrable (fun z => F z * K z) (volume.prod volume))
    (hp : ∀ᵐ p ∂μ, 0 ≤ ∫ z, F z * k p z ∂(volume : Measure V).prod volume) :
    0 ≤ ∫ z, F z * K z ∂(volume : Measure V).prod volume := by
  have hm : AEStronglyMeasurable (fun q : (V × V) × P => F q.1 * k q.2 q.1)
      (((volume : Measure V).prod volume).prod μ) := hF.comp_fst.mul hk.aestronglyMeasurable
  have hI : Integrable (fun q : (V × V) × P => F q.1 * k q.2 q.1)
      (((volume : Measure V).prod volume).prod μ) := by
    rw [integrable_prod_iff hm]
    refine ⟨hK.mono fun z hz => hz.1.const_mul (F z), hi.norm.congr (hK.mono fun z hz => ?_)⟩
    simp only [norm_mul, Real.norm_of_nonneg (hk0 _ _)]
    have h0 : 0 ≤ K z := by
      rw [← hz.2]
      exact integral_nonneg fun p => hk0 p z
    rw [integral_const_mul, hz.2, Real.norm_of_nonneg h0]
  have h1 : ∫ z, F z * K z ∂(volume : Measure V).prod volume =
      ∫ z, ∫ p, F z * k p z ∂μ ∂(volume : Measure V).prod volume := by
    refine integral_congr_ae (hK.mono fun z hz => ?_)
    simp only [integral_const_mul, hz.2]
  rw [h1, integral_integral_swap hI]
  exact integral_nonneg_of_ae hp

lemma gauss_pos {b : ℝ} (hb : 0 < b) : 0 < ∫ v : V, Real.exp (-b * ‖v‖ ^ 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  positivity

lemma gauss_int {b : ℝ} (hb : 0 < b) : Integrable fun v : V => Real.exp (-b * ‖v‖ ^ 2) := by
  by_contra h
  exact (gauss_pos hb).ne' (integral_undef h)

lemma gauss_split (s : ℝ) (x y z : V) :
    Real.exp (-(2 * s) * ‖x - z‖ ^ 2) * Real.exp (-(2 * s) * ‖y - z‖ ^ 2) =
      Real.exp (-s * ‖x - y‖ ^ 2) * Real.exp (-(4 * s) * ‖z - (1 / 2 : ℝ) • (x + y)‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Gaussian quadratic forms are nonnegative. -/
lemma gauss_form {f : V → ℝ} (hf : Integrable f) {s : ℝ} (hs : 0 < s) :
    0 ≤ ∫ z : V × V, f z.1 * f z.2 * Real.exp (-s * ‖z.1 - z.2‖ ^ 2)
      ∂(volume : Measure V).prod volume := by
  have hF := hf.mul_prod hf
  have h4 : 0 < 4 * s := by linarith
  let c := ∫ v : V, Real.exp (-(4 * s) * ‖v‖ ^ 2)
  have hc : 0 < c := gauss_pos h4
  have h := mix (volume : Measure V) (fun z : V × V => f z.1 * f z.2)
    (fun p z => Real.exp (-(2 * s) * ‖z.1 - p‖ ^ 2) * Real.exp (-(2 * s) * ‖z.2 - p‖ ^ 2))
    (fun z => Real.exp (-s * ‖z.1 - z.2‖ ^ 2) * c) hF.aestronglyMeasurable
    (by fun_prop) (fun _ _ => by positivity)
    (Filter.Eventually.of_forall fun z => ?_) ?_ (Filter.Eventually.of_forall fun p => ?_)
  · have e : (fun z : V × V => f z.1 * f z.2 * (Real.exp (-s * ‖z.1 - z.2‖ ^ 2) * c)) =
        fun z => f z.1 * f z.2 * Real.exp (-s * ‖z.1 - z.2‖ ^ 2) * c := by
      funext z; ring
    rw [e, integral_mul_const] at h
    exact nonneg_of_mul_nonneg_left h hc
  · simp only [gauss_split]
    refine ⟨((gauss_int h4).comp_sub_right _).const_mul _, ?_⟩
    rw [integral_const_mul]
    congr 1
    exact integral_sub_right_eq_self (fun v : V => Real.exp (-(4 * s) * ‖v‖ ^ 2)) _
  · refine (hF.norm.mul_const c).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact hF.aestronglyMeasurable.mul (by fun_prop : Measurable fun z : V × V =>
        Real.exp (-s * ‖z.1 - z.2‖ ^ 2) * c).aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_left hc.le (Real.exp_le_one_iff.2 ?_)
      have := mul_nonneg hs.le (sq_nonneg ‖z.1 - z.2‖)
      linarith
  · have e : (fun z : V × V => f z.1 * f z.2 * (Real.exp (-(2 * s) * ‖z.1 - p‖ ^ 2) *
        Real.exp (-(2 * s) * ‖z.2 - p‖ ^ 2))) = fun z =>
        (f z.1 * Real.exp (-(2 * s) * ‖z.1 - p‖ ^ 2)) *
          (f z.2 * Real.exp (-(2 * s) * ‖z.2 - p‖ ^ 2)) := by
      funext z; ring
    simp only [e]
    rw [integral_prod_mul (fun x => f x * Real.exp (-(2 * s) * ‖x - p‖ ^ 2))
      (fun x => f x * Real.exp (-(2 * s) * ‖x - p‖ ^ 2))]
    exact mul_self_nonneg _

lemma diag_null : ∀ᵐ z ∂(volume : Measure V).prod volume, z.1 ≠ z.2 := by
  have hm : MeasurableSet {z : V × V | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have : ((volume : Measure V).prod volume) {z : V × V | z.1 = z.2} = 0 := by
    rw [Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun x => ?_
    have : Prod.mk x ⁻¹' {z : V × V | z.1 = z.2} = {x} := by
      ext y; simp [eq_comm]
    change volume (Prod.mk x ⁻¹' {z : V × V | z.1 = z.2}) = 0
    rw [this]; simp
  rw [ae_iff]
  simpa using this

/-- The Coulomb form is nonnegative on signed densities. -/
lemma coulomb_form {f : V → ℝ} (hf : Integrable f)
    (hi : Integrable (fun z : V × V => f z.1 * f z.2 / dist z.1 z.2) (volume.prod volume)) :
    0 ≤ ∫ z : V × V, f z.1 * f z.2 / dist z.1 z.2 ∂(volume : Measure V).prod volume := by
  let c := Real.Gamma (1 / 2)
  have hc : 0 < c := Real.Gamma_pos_of_pos (by norm_num)
  have h := mix (volume.restrict (Ioi (0 : ℝ))) (fun z : V × V => f z.1 * f z.2)
    (fun p z => |p| ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(‖z.1 - z.2‖ ^ 2 * p)))
    (fun z => (dist z.1 z.2)⁻¹ * c) (hf.mul_prod hf).aestronglyMeasurable
    (by fun_prop) (fun _ _ => by positivity)
    (diag_null.mono fun z hz => ?_) ?_ ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun p hp => ?_))
  · have e : (fun z : V × V => f z.1 * f z.2 * ((dist z.1 z.2)⁻¹ * c)) =
        fun z => f z.1 * f z.2 / dist z.1 z.2 * c := by
      funext z; ring
    rw [e, integral_mul_const] at h
    exact nonneg_of_mul_nonneg_left h hc
  · have hr : 0 < ‖z.1 - z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    have hr2 : 0 < ‖z.1 - z.2‖ ^ 2 := by positivity
    have hv : ∫ p in Ioi (0 : ℝ), |p| ^ ((1 / 2 : ℝ) - 1) *
        Real.exp (-(‖z.1 - z.2‖ ^ 2 * p)) = (dist z.1 z.2)⁻¹ * c := by
      have := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hr2
      rw [← Real.sqrt_eq_rpow, one_div (‖z.1 - z.2‖ ^ 2), Real.sqrt_inv, Real.sqrt_sq hr.le] at this
      rw [dist_eq_norm, ← this]
      refine setIntegral_congr_fun measurableSet_Ioi fun p hp => ?_
      simp only [abs_of_pos (mem_Ioi.1 hp)]
    refine ⟨?_, hv⟩
    by_contra hn
    rw [integral_undef hn] at hv
    have : 0 < (dist z.1 z.2)⁻¹ * c := by rw [dist_eq_norm]; positivity
    exact this.ne hv
  · refine (hi.mul_const c).congr (Filter.Eventually.of_forall fun z => ?_)
    simp only
    ring
  · have hg := gauss_form hf (mem_Ioi.1 hp)
    have e : (fun z : V × V => f z.1 * f z.2 * (|p| ^ ((1 / 2 : ℝ) - 1) *
        Real.exp (-(‖z.1 - z.2‖ ^ 2 * p)))) = fun z => |p| ^ ((1 / 2 : ℝ) - 1) *
          (f z.1 * f z.2 * Real.exp (-p * ‖z.1 - z.2‖ ^ 2)) := by
      funext z
      rw [show -(‖z.1 - z.2‖ ^ 2 * p) = -p * ‖z.1 - z.2‖ ^ 2 by ring]
      ring
    simp only [e]
    rw [integral_const_mul]
    positivity

end

section

open MeasureTheory Filter OMA.S_exchange_only_lieb_oxford_constant
open OMA.R_exchange_only_lieb_oxford_constant_R1

/-- The label of the unit cube containing a point. -/
noncomputable def lab (x : E3) : Fin 3 → ℤ := fun j => ⌊(1 : ℝ) * x j⌋

/-- The indicator of a unit cube. -/
noncomputable def cell (i : Fin 3 → ℤ) (x : E3) : ℝ := if lab x = i then 1 else 0

/-- The mean Coulomb kernel of two unit cubes. -/
noncomputable def kap (i j : Fin 3 → ℤ) : ℝ :=
  ∫ z : E3 × E3, cell i z.1 * cell j z.2 / dist z.1 z.2 ∂volume.prod volume

/-- The lattice weight. -/
noncomputable def wt (i j : Fin 3 → ℤ) : ℝ :=
  if i = j then (0 : ℝ) else (dist (WithLp.toLp 2 (fun k => (i k : ℝ)) : E3)
    (WithLp.toLp 2 (fun k => (j k : ℝ)) : E3) + 4)⁻¹

lemma cell_nonneg (i : Fin 3 → ℤ) (x : E3) : 0 ≤ cell i x := by
  unfold cell; split <;> norm_num

lemma lab_meas (i : Fin 3 → ℤ) : MeasurableSet {x | lab x = i} := (cube_measure 1 one_pos i).1

lemma cell_meas (i : Fin 3 → ℤ) : Measurable (cell i) :=
  Measurable.ite (lab_meas i) measurable_const measurable_const

/-- The step density of a finite weight. -/
lemma step_eq (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ) (x : E3) :
    (if lab x ∈ T then q (lab x) else 0) = ∑ i ∈ T, q i * cell i x := by
  simp only [cell, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]

lemma step_data (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ) :
    Integrable (fun x => ∑ i ∈ T, q i * cell i x) ∧
      MemLp (fun x => ∑ i ∈ T, q i * cell i x) (4 / 3) ∧
      (∫ x, ∑ i ∈ T, q i * cell i x) = ∑ i ∈ T, q i := by
  have h := unit_step T q
  simp only [← step_eq]
  exact ⟨h.1, h.2.1, h.2.2.1⟩

lemma cell_integrable (i : Fin 3 → ℤ) : Integrable (cell i) ∧ ∫ x, cell i x = 1 := by
  have h := step_data {i} (fun _ => 1)
  simp only [Finset.sum_singleton, one_mul] at h
  exact ⟨h.1, h.2.2⟩

lemma step_coulomb (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ) (hq : ∀ i, 0 ≤ q i) :
    Integrable (fun z : E3 × E3 => (∑ i ∈ T, q i * cell i z.1) * (∑ i ∈ T, q i * cell i z.2) /
      dist z.1 z.2) (volume.prod volume) := by
  have hn (x) : 0 ≤ ∑ i ∈ T, q i * cell i x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (cell_nonneg i x)
  exact (coulomb_bound hn (step_data T q).1 (power_integrable hn (step_data T q).2.1) 1 one_pos).1

lemma kap_integrable (i j : Fin 3 → ℤ) :
    Integrable (fun z : E3 × E3 => cell i z.1 * cell j z.2 / dist z.1 z.2)
      (volume.prod volume) := by
  refine (step_coulomb {i, j} (fun _ => 1) (fun _ => zero_le_one)).mono' ?_
    (Eventually.of_forall fun z => ?_)
  · exact ((((cell_meas i).comp measurable_fst).mul ((cell_meas j).comp measurable_snd)).div
      (measurable_fst.dist measurable_snd)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (cell_nonneg _ _) (cell_nonneg _ _))
      dist_nonneg)]
    refine div_le_div_of_nonneg_right ?_ dist_nonneg
    simp only [one_mul]
    exact mul_le_mul
      (Finset.single_le_sum (f := fun k => cell k z.1) (fun k _ => cell_nonneg k _) (by simp))
      (Finset.single_le_sum (f := fun k => cell k z.2) (fun k _ => cell_nonneg k _) (by simp))
      (cell_nonneg _ _) (Finset.sum_nonneg fun k _ => cell_nonneg k _)

lemma kap_symm (i j : Fin 3 → ℤ) : kap i j = kap j i := by
  unfold kap
  rw [← integral_prod_swap]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap, dist_comm z.2 z.1, mul_comm (cell i z.2)]

/-- A finite quadratic form is the Coulomb form of a step function. -/
lemma kap_form (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ) :
    Integrable (fun z : E3 × E3 => (∑ i ∈ T, q i * cell i z.1) * (∑ i ∈ T, q i * cell i z.2) /
      dist z.1 z.2) (volume.prod volume) ∧
    (∫ z : E3 × E3, (∑ i ∈ T, q i * cell i z.1) * (∑ i ∈ T, q i * cell i z.2) /
      dist z.1 z.2 ∂volume.prod volume) = ∑ i ∈ T, ∑ j ∈ T, kap i j * (q i * q j) := by
  have e : (fun z : E3 × E3 => (∑ i ∈ T, q i * cell i z.1) * (∑ i ∈ T, q i * cell i z.2) /
      dist z.1 z.2) = fun z => ∑ i ∈ T, ∑ j ∈ T,
        (q i * q j) * (cell i z.1 * cell j z.2 / dist z.1 z.2) := by
    funext z
    rw [Finset.sum_mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hi (i j) := (kap_integrable i j).const_mul (q i * q j)
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, mul_comm]
  rfl

lemma kap_psd (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ) :
    0 ≤ ∑ i ∈ T, ∑ j ∈ T, kap i j * (q i * q j) := by
  rw [← (kap_form T q).2]
  exact coulomb_form (step_data T q).1 (kap_form T q).1

lemma wt_le_kap (i j : Fin 3 → ℤ) : wt i j ≤ kap i j := by
  have hi := (cell_integrable i).1.mul_prod (cell_integrable j).1
  have h1 : (∫ z : E3 × E3, wt i j * (cell i z.1 * cell j z.2) ∂volume.prod volume) = wt i j := by
    rw [integral_const_mul, integral_prod_mul, (cell_integrable i).2, (cell_integrable j).2]
    ring
  rw [← h1]
  refine integral_mono (hi.const_mul _) (kap_integrable i j) fun z => ?_
  have h : (if lab z.1 ∈ ({i, j} : Finset (Fin 3 → ℤ)) ∧ lab z.2 ∈ ({i, j} : Finset (Fin 3 → ℤ))
      then 1 * wt (lab z.1) (lab z.2) else 0) ≤ (dist z.1 z.2)⁻¹ :=
    (weight_le 1 one_pos {i, j} z.1 z.2).2
  by_cases h1 : lab z.1 = i
  · by_cases h2 : lab z.2 = j
    · rw [h1, h2, if_pos (by simp), one_mul] at h
      simpa [cell, h1, h2] using h
    · simp [cell, h2]
  · simp [cell, h1]

/-- The one-density bound for the mean kernel. -/
lemma kap_scalar (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i ∈ T, q i = 1) :
    ∑ i ∈ T, ∑ j ∈ T, kap i j * (q i * q j) ≤ 2 * C₁ * ∑ i ∈ T, q i ^ (4 / 3 : ℝ) := by
  have hn (x) : 0 ≤ ∑ i ∈ T, q i * cell i x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (cell_nonneg i x)
  obtain ⟨hm, hp, hu⟩ := step_data T q
  have hb := one_lower hn hm (hu.trans hs) hp
  have e : (∫ x, (∑ i ∈ T, q i * cell i x) ^ (4 / 3 : ℝ)) = ∑ i ∈ T, q i ^ (4 / 3 : ℝ) := by
    rw [← (step_data T fun i => q i ^ (4 / 3 : ℝ)).2.2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [← step_eq]
    split <;> simp [Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  have hpos : 0 < ∑ i ∈ T, q i ^ (4 / 3 : ℝ) := by
    obtain ⟨i, hi, h⟩ : ∃ i ∈ T, 0 < q i := by
      by_contra! h
      linarith [Finset.sum_nonpos h]
    exact Finset.sum_pos' (fun j _ => Real.rpow_nonneg (hq j) _)
      ⟨i, hi, Real.rpow_pos_of_pos h _⟩
  rw [e, div_le_iff₀ hpos] at hb
  unfold hartree at hb
  rw [← integral_prod _ (kap_form T q).1, (kap_form T q).2] at hb
  linarith

end

section

variable {ι : Type}

/-- Convexity of the power 4/3 across two halves. -/
lemma half_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a / 2 + b / 2) ^ (4 / 3 : ℝ) ≤ a ^ (4 / 3 : ℝ) / 2 + b ^ (4 / 3 : ℝ) / 2 := by
  have h := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 4 / 3)).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show a / 2 + b / 2 = 1 / 2 * a + 1 / 2 * b by ring]
  linarith

lemma sq_pow {t y : ℝ} (ht : 0 ≤ t) :
    (t * (y / 2) ^ 2) ^ (4 / 3 : ℝ) = t ^ (4 / 3 : ℝ) * (|y| / 2) ^ (8 / 3 : ℝ) := by
  rw [Real.mul_rpow ht (sq_nonneg _)]
  congr 1
  rw [← sq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- One auxiliary weight, with the sign as a real parameter. -/
noncomputable def aux (t : ι → ℝ) (s : ι × Bool → ℝ) (e : ℝ) (i : ι) : ℝ :=
  t i * ((1 + e * (√3 * s (i, true))) / 2) ^ 2 / 2 +
    t i * ((1 + e * (√3 * s (i, false))) / 2) ^ 2 / 2

lemma aux_nonneg {t : ι → ℝ} {i : ι} (ht : 0 ≤ t i) (s : ι × Bool → ℝ) (e : ℝ) :
    0 ≤ aux t s e i := by
  unfold aux; positivity

lemma G_abs (x : ℝ) : (|1 + 1 * x| / 2) ^ (8 / 3 : ℝ) + (|1 + (-1) * x| / 2) ^ (8 / 3 : ℝ) =
    G |x| := by
  unfold G
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, one_mul, neg_one_mul, ← sub_eq_add_neg,
      abs_of_nonneg (by linarith : 0 ≤ 1 + x)]
  · rw [abs_of_nonpos h, one_mul, neg_one_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + -x),
      sub_neg_eq_add, add_comm]

lemma aux_pow {t : ι → ℝ} {i : ι} (ht : 0 ≤ t i) (s : ι × Bool → ℝ) :
    aux t s 1 i ^ (4 / 3 : ℝ) + aux t s (-1) i ^ (4 / 3 : ℝ) ≤
      t i ^ (4 / 3 : ℝ) * (G |√3 * s (i, true)| / 2 + G |√3 * s (i, false)| / 2) := by
  have h (e : ℝ) := half_pow (mul_nonneg ht (sq_nonneg ((1 + e * (√3 * s (i, true))) / 2)))
    (mul_nonneg ht (sq_nonneg ((1 + e * (√3 * s (i, false))) / 2)))
  have h1 := h 1
  have h2 := h (-1)
  rw [sq_pow ht, sq_pow ht] at h1 h2
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← G_abs, ← G_abs]
  ring

lemma aux_cost {t : ι → ℝ} {i : ι} (ht : 0 ≤ t i) (s1 s2 s3 : ι × Bool → ℝ)
    (hs : ∀ e, s1 (i, e) ^ 2 + s2 (i, e) ^ 2 + s3 (i, e) ^ 2 = 1) :
    (aux t s1 1 i ^ (4 / 3 : ℝ) + aux t s1 (-1) i ^ (4 / 3 : ℝ)) +
    (aux t s2 1 i ^ (4 / 3 : ℝ) + aux t s2 (-1) i ^ (4 / 3 : ℝ)) +
    (aux t s3 1 i ^ (4 / 3 : ℝ) + aux t s3 (-1) i ^ (4 / 3 : ℝ)) ≤ 3 * t i ^ (4 / 3 : ℝ) := by
  have g (e : Bool) := G_sum (abs_nonneg (√3 * s1 (i, e))) (abs_nonneg (√3 * s2 (i, e)))
    (abs_nonneg (√3 * s3 (i, e))) (by
      simp only [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      linarith [hs e])
  have hp := Real.rpow_nonneg ht (4 / 3 : ℝ)
  have := mul_le_mul_of_nonneg_left (add_le_add (g true) (g false)) hp
  linarith [aux_pow ht s1, aux_pow ht s2, aux_pow ht s3]

/-- Bilinear form of a kernel. -/
def D (S : Finset ι) (κ : ι → ι → ℝ) (f g : ι → ℝ) : ℝ := ∑ i ∈ S, ∑ j ∈ S, κ i j * (f i * g j)

/-- Mean direction, scaled by the weight. -/
noncomputable def dir (t : ι → ℝ) (s : ι × Bool → ℝ) (i : ι) : ℝ :=
  t i / 2 * (s (i, true) + s (i, false))

/-- Centred second moment. -/
noncomputable def cen (t : ι → ℝ) (s : ι × Bool → ℝ) (i : ι) : ℝ :=
  t i / 2 * (s (i, true) ^ 2 + s (i, false) ^ 2) - t i / 3

lemma aux_eq (t : ι → ℝ) (s : ι × Bool → ℝ) (e : ℝ) (he : e ^ 2 = 1) (i : ι) :
    aux t s e i = t i / 2 + 3 / 4 * cen t s i + e * (√3 / 2 * dir t s i) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold aux cen dir
  linear_combination (t i / 8 * e ^ 2 * (s (i, true) ^ 2 + s (i, false) ^ 2)) * h3 +
    (3 * t i / 8 * (s (i, true) ^ 2 + s (i, false) ^ 2)) * he

lemma expand (S : Finset ι) (κ : ι → ι → ℝ) (t : ι → ℝ) (s1 s2 s3 : ι × Bool → ℝ)
    (hs : ∀ i e, s1 (i, e) ^ 2 + s2 (i, e) ^ 2 + s3 (i, e) ^ 2 = 1) :
    D S κ (aux t s1 1) (aux t s1 1) + D S κ (aux t s1 (-1)) (aux t s1 (-1)) +
    (D S κ (aux t s2 1) (aux t s2 1) + D S κ (aux t s2 (-1)) (aux t s2 (-1))) +
    (D S κ (aux t s3 1) (aux t s3 1) + D S κ (aux t s3 (-1)) (aux t s3 (-1))) =
    3 / 2 * (D S κ t t + D S κ (dir t s1) (dir t s1) + D S κ (dir t s2) (dir t s2) +
      D S κ (dir t s3) (dir t s3)) + 9 / 8 * (D S κ (cen t s1) (cen t s1) +
      D S κ (cen t s2) (cen t s2) + D S κ (cen t s3) (cen t s3)) := by
  have hc (i) : cen t s1 i + cen t s2 i + cen t s3 i = 0 := by
    unfold cen
    linear_combination t i / 2 * (hs i true + hs i false)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold D
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [aux_eq t s1 1 (by norm_num), aux_eq t s2 1 (by norm_num), aux_eq t s3 1 (by norm_num),
    aux_eq t s1 (-1) (by norm_num), aux_eq t s2 (-1) (by norm_num), aux_eq t s3 (-1) (by norm_num),
    aux_eq t s1 1 (by norm_num), aux_eq t s2 1 (by norm_num), aux_eq t s3 1 (by norm_num),
    aux_eq t s1 (-1) (by norm_num), aux_eq t s2 (-1) (by norm_num), aux_eq t s3 (-1) (by norm_num)]
  linear_combination κ i j * (3 / 4 * t i * hc j + 3 / 4 * t j * hc i +
    1 / 2 * (dir t s1 i * dir t s1 j + dir t s2 i * dir t s2 j + dir t s3 i * dir t s3 j) * h3)

/-- Total weight of one auxiliary weight. -/
lemma aux_mass (S : Finset ι) (t : ι → ℝ) (s : ι × Bool → ℝ) (e : ℝ) (he : e ^ 2 = 1)
    (ht : ∑ i ∈ S, t i = 2)
    (hL : L (S ×ˢ (Finset.univ : Finset Bool)) (fun x => t x.1 / 2) s = 0)
    (hQ : Q (S ×ˢ (Finset.univ : Finset Bool)) (fun x => t x.1 / 2) s = 2 / 3) :
    ∑ i ∈ S, aux t s e i = 1 := by
  have a : ∑ i ∈ S, dir t s i = 0 := by
    rw [← hL, L, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => by simp [dir, mul_add]
  have b : ∑ i ∈ S, cen t s i = 0 := by
    have : ∑ i ∈ S, (cen t s i + t i / 3) = 2 / 3 := by
      rw [← hQ, Q, Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ => by simp [cen, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ht] at this
    linarith
  simp only [aux_eq t s e he, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, a, b, ht]
  norm_num

/-- The two-channel bound for pure directions. -/
lemma core (S : Finset ι) (κ : ι → ι → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (sc : ∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → ∑ i ∈ S, q i = 1 →
      D S κ q q ≤ K * ∑ i ∈ S, q i ^ (4 / 3 : ℝ))
    (psd : ∀ q : ι → ℝ, 0 ≤ D S κ q q)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i ∈ S, t i = 2) (s1 s2 s3 : ι × Bool → ℝ)
    (hu : ∀ i e, s1 (i, e) ^ 2 + s2 (i, e) ^ 2 + s3 (i, e) ^ 2 = 1)
    (h1 : ∑ i ∈ S, dir t s1 i = 0) (h2 : ∑ i ∈ S, dir t s2 i = 0)
    (h3 : ∑ i ∈ S, dir t s3 i = 0) :
    1 / 2 * (D S κ t t + D S κ (dir t s1) (dir t s1) + D S κ (dir t s2) (dir t s2) +
      D S κ (dir t s3) (dir t s3)) ≤ K * ∑ i ∈ S, t i ^ (4 / 3 : ℝ) := by
  let J := S ×ˢ (Finset.univ : Finset Bool)
  let w := fun x : ι × Bool => t x.1 / 2
  have hL (s : ι × Bool → ℝ) (h : ∑ i ∈ S, dir t s i = 0) : L J w s = 0 := by
    rw [← h, L, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => by simp [w, dir, mul_add]
  have hQ : Q J w s1 + Q J w s2 + Q J w s3 = 3 * (2 / 3) := by
    simp only [Q, ← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_product]
    have : ∀ i ∈ S, ∑ e : Bool, w (i, e) * (s1 (i, e) ^ 2 + s2 (i, e) ^ 2 + s3 (i, e) ^ 2) = t i := by
      intro i _
      simp only [hu, w, mul_one, Fintype.sum_bool]
      ring
    rw [Finset.sum_congr rfl this, hs]
    norm_num
  obtain ⟨g1, g2, g3, hin, ⟨l1, l2, l3⟩, q1, q2, q3⟩ := good (hL _ h1) (hL _ h2) (hL _ h3) hQ
  have hu' (i e) : g1 (i, e) ^ 2 + g2 (i, e) ^ 2 + g3 (i, e) ^ 2 = 1 := by
    rw [← hu i e]
    linarith [hin (i, e) (i, e)]
  have hd : D S κ (dir t g1) (dir t g1) + D S κ (dir t g2) (dir t g2) +
      D S κ (dir t g3) (dir t g3) = D S κ (dir t s1) (dir t s1) + D S κ (dir t s2) (dir t s2) +
      D S κ (dir t s3) (dir t s3) := by
    simp only [D, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold dir
    linear_combination κ i j * (t i / 2) * (t j / 2) * (hin (i, true) (j, true) +
      hin (i, true) (j, false) + hin (i, false) (j, true) + hin (i, false) (j, false))
  have A (s) (l : L J w s = 0) (q : Q J w s = 2 / 3) (e : ℝ) (he : e ^ 2 = 1) :=
    sc (aux t s e) (fun i => aux_nonneg (ht i) s e) (aux_mass S t s e he hs l q)
  have he := expand S κ t g1 g2 g3 hu'
  have hc := Finset.sum_le_sum fun i (_ : i ∈ S) => aux_cost (ht i) g1 g2 g3 (hu' i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hc
  have hc' := mul_le_mul_of_nonneg_left hc hK
  linarith [A g1 l1 q1 1 (by norm_num), A g1 l1 q1 (-1) (by norm_num), A g2 l2 q2 1 (by norm_num),
    A g2 l2 q2 (-1) (by norm_num), A g3 l3 q3 1 (by norm_num), A g3 l3 q3 (-1) (by norm_num),
    psd (cen t g1), psd (cen t g2), psd (cen t g3)]

end

section

open MeasureTheory OMA.S_exchange_only_lieb_oxford_constant
open OMA.R_exchange_only_lieb_oxford_constant_R1 Matrix
open scoped ComplexOrder

/-- Coordinates of a positive two by two matrix. -/
lemma coords {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.PosSemidef) :
    0 ≤ (A 0 0).re ∧ 0 ≤ (A 1 1).re ∧ (A 0 0).im = 0 ∧ (A 1 1).im = 0 ∧
      (A 1 0).re = (A 0 1).re ∧ (A 1 0).im = -(A 0 1).im ∧
      (A 0 1).re ^ 2 + (A 0 1).im ^ 2 ≤ (A 0 0).re * (A 1 1).re := by
  have a := Complex.nonneg_iff.1 (h.diag_nonneg (i := 0))
  have b := Complex.nonneg_iff.1 (h.diag_nonneg (i := 1))
  have c : A 1 0 = star (A 0 1) := (h.isHermitian.apply 1 0).symm
  have d := (Complex.nonneg_iff.1 h.det_nonneg).1
  rw [Matrix.det_fin_two, c] at d
  have c1 : (A 1 0).re = (A 0 1).re := by rw [c]; simp
  have c2 : (A 1 0).im = -(A 0 1).im := by rw [c]; simp
  refine ⟨a.1, b.1, a.2.symm, b.2.symm, c1, c2, ?_⟩
  simp [Complex.mul_re, ← a.2, ← b.2] at d
  nlinarith

/-- The three direction coordinates. -/
def r1 (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (A 0 0).re - (A 1 1).re
/-- The three direction coordinates. -/
def r2 (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := 2 * (A 0 1).re
/-- The three direction coordinates. -/
def r3 (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := 2 * (A 0 1).im

lemma trace_two (A : Matrix (Fin 2) (Fin 2) ℂ) : A.trace.re = (A 0 0).re + (A 1 1).re := by
  simp [Matrix.trace_fin_two]

lemma pair_two {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace.re = 1 / 2 * (A.trace.re * B.trace.re + r1 A * r1 B + r2 A * r2 B +
      r3 A * r3 B) := by
  obtain ⟨_, _, a1, a2, a3, a4, _⟩ := coords hA
  obtain ⟨_, _, b1, b2, b3, b4, _⟩ := coords hB
  rw [trace_two, trace_two, trace_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re, Complex.mul_re, a1, a2, a3, a4,
    b1, b2, b3, b4, r1, r2, r3]
  ring

/-- Every positive matrix is an equal mixture of two pure directions. -/
lemma pure_two {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A.PosSemidef) :
    ∃ s1 s2 s3 : Bool → ℝ, (∀ e, s1 e ^ 2 + s2 e ^ 2 + s3 e ^ 2 = 1) ∧
      A.trace.re / 2 * (s1 true + s1 false) = r1 A ∧
      A.trace.re / 2 * (s2 true + s2 false) = r2 A ∧
      A.trace.re / 2 * (s3 true + s3 false) = r3 A := by
  obtain ⟨a, b, _, _, _, _, d⟩ := coords h
  have hr : r1 A ^ 2 + r2 A ^ 2 + r3 A ^ 2 ≤ A.trace.re ^ 2 := by
    rw [trace_two]; unfold r1 r2 r3; nlinarith
  have ht : 0 ≤ A.trace.re := by rw [trace_two]; linarith
  rcases ht.eq_or_lt with h0 | h0
  · rw [← h0] at hr ⊢
    obtain ⟨s1, s2, s3, hs, _⟩ := two_units 0 0 0 (by norm_num)
    refine ⟨s1, s2, s3, hs, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (r1 A), sq_nonneg (r2 A),
      sq_nonneg (r3 A), pow_eq_zero_iff (two_ne_zero) (a := r1 A)]
  · obtain ⟨s1, s2, s3, hs, e1, e2, e3⟩ := two_units (r1 A / A.trace.re) (r2 A / A.trace.re)
      (r3 A / A.trace.re) (by
        rw [div_pow, div_pow, div_pow, ← add_div, ← add_div]
        exact (div_le_one (by positivity)).2 hr)
    refine ⟨s1, s2, s3, hs, ?_, ?_, ?_⟩
    · rw [e1]; field_simp
    · rw [e2]; field_simp
    · rw [e3]; field_simp

/-- The bound for the lattice weight with constant `2 C₁`, all matrices positive, proved through the mean Coulomb kernel. -/
lemma two_all (S : Finset (Fin 3 → ℤ)) (A : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ)
    (ha : ∀ i, (A i).PosSemidef) (hs : ∑ i ∈ S, A i = 1) :
    ∑ i ∈ S, ∑ j ∈ S, wt i j * (A i * A j).trace.re ≤
      2 * C₁ * ∑ i ∈ S, (A i).trace.re ^ (4 / 3 : ℝ) := by
  choose s1 s2 s3 hu e1 e2 e3 using fun i => pure_two (ha i)
  have ht (i) : 0 ≤ (A i).trace.re := by
    rw [trace_two]; exact add_nonneg (coords (ha i)).1 (coords (ha i)).2.1
  have en (a b : Fin 2) : ∑ i ∈ S, A i a b = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
    rw [← hs, Matrix.sum_apply]
  have h00 := congrArg Complex.re (en 0 0)
  have h11 := congrArg Complex.re (en 1 1)
  have h01 := congrArg Complex.re (en 0 1)
  have h01' := congrArg Complex.im (en 0 1)
  simp [Complex.re_sum, Complex.im_sum] at h00 h11 h01 h01'
  have hc := core S kap (2 * C₁) (mul_nonneg (by norm_num) constant_nonneg)
    (fun q hq h => kap_scalar S q hq h) (fun q => kap_psd S q) (fun i => (A i).trace.re) ht
    (by simp only [trace_two, Finset.sum_add_distrib, h00, h11]; norm_num)
    (fun x => s1 x.1 x.2) (fun x => s2 x.1 x.2) (fun x => s3 x.1 x.2) hu
    (by simp only [dir, e1, r1, Finset.sum_sub_distrib, h00, h11]; norm_num)
    (by simp only [dir, e2, r2, ← Finset.mul_sum, h01]; norm_num)
    (by simp only [dir, e3, r3, ← Finset.mul_sum, h01']; norm_num)
  refine le_trans ?_ hc
  simp only [D, dir, e1, e2, e3, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h0 : 0 ≤ (A i * A j).trace.re := positive_trace_pair (ha i) (ha j)
  refine (mul_le_mul_of_nonneg_right (wt_le_kap i j) h0).trans (le_of_eq ?_)
  rw [pair_two (ha i) (ha j)]
  ring

theorem two (B : ℝ) (hB : 0 ≤ B)
    (hscl : ∀ (T : Finset (Fin 3 → ℤ)) (q : (Fin 3 → ℤ) → ℝ),
      (∀ i ∈ T, 0 ≤ q i) → (∑ i ∈ T, q i) = 1 →
      (∑ i ∈ T, ∑ j ∈ T, wt i j * (q i * q j)) ≤ B * ∑ i ∈ T, q i ^ (4 / 3 : ℝ))
    (S : Finset (Fin 3 → ℤ)) (A : (Fin 3 → ℤ) → Matrix (Fin 2) (Fin 2) ℂ)
    (ha : ∀ i ∈ S, (A i).PosSemidef) (hs : ∑ i ∈ S, A i = 1) :
    ∑ i ∈ S, ∑ j ∈ S, wt i j * (A i * A j).trace.re ≤
      B * ∑ i ∈ S, (A i).trace.re ^ (4 / 3 : ℝ) := by
  classical
  have hC : 2 * C₁ ≤ B := (scalar_sharp B hB).1 hscl
  let A' := fun i => if i ∈ S then A i else 0
  have hA (i) (hi : i ∈ S) : A' i = A i := if_pos hi
  have ha' (i) : (A' i).PosSemidef := by
    by_cases h : i ∈ S
    · rw [hA i h]; exact ha i h
    · simp only [A', if_neg h]; exact Matrix.PosSemidef.zero
  have h := two_all S A' ha' ((Finset.sum_congr rfl hA).trans hs)
  have e1 : ∑ i ∈ S, ∑ j ∈ S, wt i j * (A' i * A' j).trace.re =
      ∑ i ∈ S, ∑ j ∈ S, wt i j * (A i * A j).trace.re :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by rw [hA i hi, hA j hj]
  have e2 : ∑ i ∈ S, (A' i).trace.re ^ (4 / 3 : ℝ) = ∑ i ∈ S, (A i).trace.re ^ (4 / 3 : ℝ) :=
    Finset.sum_congr rfl fun i hi => by rw [hA i hi]
  rw [e1, e2] at h
  refine h.trans (mul_le_mul_of_nonneg_right hC (Finset.sum_nonneg fun i hi => ?_))
  have := coords (ha i hi)
  exact Real.rpow_nonneg (by rw [trace_two]; linarith [this.1, this.2.1]) _

end

end TwoEl

theorem OMA.solution : OMA.R_exchange_only_lieb_oxford_constant_R1_H2_R1.H1 := by
  unfold OMA.R_exchange_only_lieb_oxford_constant_R1_H2_R1.H1
  intro c W B hB h S A ha hs
  exact TwoEl.two B hB h S A ha hs
