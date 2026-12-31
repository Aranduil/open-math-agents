import OMAReductions.R_lennard_jones_cluster_minimal_pair_distance_R4
import Mathlib

/-!
Minimum separation in Lennard-Jones clusters with many short pairs

Let N ≥ 2 and let N distinct points in three-dimensional Euclidean space globally
minimize the sum of r⁻¹² − r⁻⁶ over pairs i < j at distances r. Write d for the
minimum pair distance. We prove d ≥ 1 if at least 2N − 3 pairs have distance d,
or if N ≥ 3 and at least 3N − 6 pairs have distance at most 1.02d.

Scope

This proves H1 of R4. It settles neither H2 nor the full conjecture.

Credit

In A note on the minimal pairwise distance in optimal Lennard-Jones N-body
clusters (2025), Michael K.-H. Kiessling and David J. Wales express the virial
identity using normalized inverse-power sums in equations (7)–(9) and state
the lower bound as conjecture (12). We use their normalization.
I. J. Schoenberg's characterization in Metric Spaces and Completely Monotone
Functions (1938) implies positive semidefiniteness of the kernels (4 + r²)⁻ᵖ
for natural p. We prove this special case directly in dimension three.
No priority is claimed.

Outline

Divide all distances by d and weight pairs according to their squared normalized distance.
Either count gives total weight at least min(N(N − 1)/18, 65N/34).
Translate a copy of the cluster and sum second derivatives along the three coordinate axes
to obtain a radial kernel whose sum over all ordered pairs is nonnegative.
Two scalar inequalities then bound the normalized inverse sixth-power sum by twice
the normalized inverse twelfth-power sum. If d < 1, dilation by 1/d strictly lowers energy.
-/

namespace LJShortPairs

noncomputable def weight (s : ℝ) : ℝ :=
  max 0 (max (1 - 9 * (s - 1)) (47/50 - 6 * (s - 1)))

noncomputable def mass {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) (d : ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, weight ((dist (x i) (x j) / d)^2)

noncomputable def bound (n : ℝ) : ℝ := min (n * (n - 1) / 18) (65*n/34)

open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {ι : Type} [Fintype ι]

def quad (M : ι → ι → ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * M i j

/-- A negative test gives a negative least value on the unit sphere. -/
lemma minimum_quad (M : ι → ι → ℝ) (w : ι → ℝ) (hw : quad M w < 0) :
    ∃ m : ℝ, m < 0 ∧ (∀ v, m * (∑ i, (v i)^2) ≤ quad M v) ∧
    ∃ v, (∑ i, (v i)^2) = 1 ∧ quad M v = m := by
  let L := fun v : ι → ℝ => ∑ i, (v i)^2
  let S := {v : ι → ℝ | L v = 1}
  have comp : IsCompact S := by
    have hc : Continuous L := by unfold L; fun_prop
    apply (isCompact_Icc (a := fun _ : ι => (-1:ℝ)) (b := fun _ => 1)).of_isClosed_subset
      (isClosed_eq hc continuous_const)
    intro v hv
    have hb (i) : |v i| ≤ 1 := by
      have h := single_le_sum (f := fun j => (v j)^2) (fun j _ => sq_nonneg (v j)) (mem_univ i)
      change L v = 1 at hv
      change (v i)^2 ≤ L v at h
      nlinarith [sq_abs (v i)]
    exact ⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩
  have normalize (v) (hv : 0 < L v) :
      ∃ u ∈ S, quad M u * L v = quad M v := by
    let t := Real.sqrt (L v)
    have ht : t^2 = L v := Real.sq_sqrt hv.le
    have hp : 0 < t := Real.sqrt_pos.2 hv
    refine ⟨fun i => v i / t, ?_, ?_⟩
    · change (∑ i, (v i / t)^2) = 1
      simp only [div_pow, ← sum_div, ht]
      exact div_self hv.ne'
    · unfold quad
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [← ht]
      field_simp
  have trivial_case (v) (hv : ¬ 0 < L v) : quad M v = 0 ∧ L v = 0 := by
    have he (i) : v i = 0 := by
      have h := single_le_sum (f := fun j => (v j)^2) (fun j _ => sq_nonneg (v j)) (mem_univ i)
      change (v i)^2 ≤ L v at h
      nlinarith
    simp [quad, L, he]
  have hp : 0 < L w := by
    by_contra h
    exact hw.ne (trivial_case w h).1
  obtain ⟨u, hu, eu⟩ := normalize w hp
  obtain ⟨v, hv, hm⟩ := comp.exists_isMinOn ⟨u,hu⟩
    (show Continuous (quad M) by unfold quad; fun_prop).continuousOn
  refine ⟨quad M v, (hm hu).trans_lt ?_, ?_, v, hv, rfl⟩
  · by_contra! hn; exact (eu.trans_lt hw).not_ge (mul_nonneg hn hp.le)
  intro z
  change quad M v * L z ≤ quad M z
  by_cases hz : 0 < L z
  · obtain ⟨a, ha, ea⟩ := normalize z hz
    exact (mul_le_mul_of_nonneg_right (hm ha) hz.le).trans_eq ea
  · rw [(trivial_case z hz).1, (trivial_case z hz).2, mul_zero]

def denom (x : EuclideanSpace ℝ (Fin 3)) : ℝ := 5/2 + ‖x‖^2

lemma coord (x : EuclideanSpace ℝ (Fin 3)) : ∑ k, (x k)^2 = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]

lemma factor (x y : EuclideanSpace ℝ (Fin 3)) :
    denom x * denom y =
      (4 + ‖x-y‖^2) + (denom x - 1) * (denom y - 1) + 2 * ∑ k, x k * y k := by
  have he := coord (x-y)
  simp only [PiLp.sub_apply, sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc,
    ← mul_sum, coord] at he
  unfold denom
  linarith only [he]

/-- The factor identity splits a minimizing test into a lower-power term
and four tests whose weighted sum of squared norms is strictly below one. -/
lemma kernel_pos (x : ι → EuclideanSpace ℝ (Fin 3)) (p : ℕ) (w : ι → ℝ) :
    0 ≤ quad (fun i j => ((4 + ‖x i-x j‖^2)^p)⁻¹) w := by
  induction p generalizing w with
  | zero =>
    simpa only [quad, pow_zero, inv_one, mul_one, ← mul_sum, ← sum_mul, sq] using
      (show 0 ≤ quad (fun _ _ : ι => (1:ℝ)) w by
        simp only [quad, mul_one, ← mul_sum, ← sum_mul]
        exact mul_self_nonneg _)
  | succ p ih =>
    by_contra! bad
    let M := fun i j => ((4 + ‖x i-x j‖^2)^(p+1))⁻¹
    obtain ⟨m,hm,lb,v,hv,eq⟩ := minimum_quad M w bad
    let D := fun i => denom (x i)
    let z := fun i => v i / D i
    let b := fun i => z i * (D i - 1)
    let c := fun (k : Fin 3) i => z i * x i k
    have vz (i) : v i = z i * D i := by
      have hp : 0 < D i := by unfold D denom; positivity
      exact (div_mul_cancel₀ _ hp.ne').symm
    have zp : 0 < ∑ i, (z i)^2 := by
      by_contra! nh
      have he (i) : v i = 0 := by
        have h := single_le_sum (f := fun j => (z j)^2) (fun j _ => sq_nonneg (z j)) (mem_univ i)
        rw [vz i, show z i = 0 by nlinarith, zero_mul]
      simp [he] at hv
    have normId : (∑ i, (v i)^2) = 4 * (∑ i, (z i)^2) +
        (∑ i, (b i)^2) + 2 * ∑ k, ∑ i, (c k i)^2 := by
      rw [sum_comm (f := fun k i => (c k i)^2), mul_sum, mul_sum,
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [vz i]
      simp only [c, b, mul_pow, ← mul_sum, coord, D, denom]
      ring
    have quadId : quad M v =
        quad (fun i j => ((4 + ‖x i-x j‖^2)^p)⁻¹) z + quad M b + 2 * ∑ k, quad M (c k) := by
      unfold quad
      rw [sum_comm (f := fun k i => ∑ j, c k i * c k j * M i j),
        mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm (f := fun k j => c k i * c k j * M i j), mul_sum,
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have he : (4 + ‖x i-x j‖^2) * M i j = ((4 + ‖x i-x j‖^2)^p)⁻¹ := by
        unfold M
        rw [pow_succ _ p, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      have e : (∑ k, c k i * c k j * M i j) =
          z i * z j * M i j * ∑ k, x i k * x j k := by
        rw [mul_sum]
        exact sum_congr rfl fun k _ => by unfold c; ring
      dsimp only
      rw [e, vz i, vz j, ← he]
      unfold b D
      linear_combination z i * z j * M i j * factor (x i) (x j)
    have h := sum_le_sum (s := univ) (fun k _ => lb (c k))
    rw [← mul_sum] at h
    rw [hv] at normId
    linarith only [eq, quadId, ih z, h, lb b, congrArg (m * ·) normId, mul_neg_of_neg_of_pos hm zp]

lemma peak_second (f g h : ℝ → ℝ) (df : ∀ t, HasDerivAt f (g t) t)
    (dg : ∀ t, HasDerivAt g (h t) t) (ch : Continuous h)
    (top : ∀ t, f t ≤ f 0) : h 0 ≤ 0 := by
  have z : g 0 = 0 :=
    (show IsLocalMax f 0 from Filter.Eventually.of_forall top).hasDerivAt_eq_zero (df 0)
  by_contra! hp
  obtain ⟨δ,hδ,near⟩ := Metric.continuousAt_iff.mp (ch.continuousAt (x := 0)) (h 0) hp
  obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope f g hδ
    (fun x _ => (df x).continuousAt.continuousWithinAt) (fun x _ => df x)
  obtain ⟨b,hb,eb⟩ := exists_hasDerivAt_eq_slope g h ha.1
    (fun x _ => (dg x).continuousAt.continuousWithinAt) (fun x _ => dg x)
  have nh := near (x := b) (by rw [Real.dist_eq, sub_zero, abs_of_pos hb.1]; exact hb.2.trans ha.2)
  rw [Real.dist_eq, abs_lt] at nh
  rw [sub_zero, eq_div_iff ha.1.ne', z, sub_zero] at eb
  rw [sub_zero, eq_div_iff hδ.ne'] at ea
  have ga : 0 < g a := eb ▸ mul_pos (show 0 < h b by linarith only [nh.1]) ha.1
  linarith only [ea, mul_pos ga hδ, top δ]

def base (x u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) := 4 + ‖x + t • u‖^2

lemma base_pos (x u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : 0 < base x u t := by
  unfold base
  positivity

def drift (x u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) := ⟪u,x⟫ + t * ‖u‖^2

lemma base_diff (x u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (base x u) (2 * drift x u t) t := by
  have d : HasDerivAt (fun r : ℝ => x + r • u) u t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add x
  convert! d.norm_sq.const_add 4 using 1
  simp only [drift,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_comm x u]

def slopeTerm (p : ℕ) (x u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :=
  (-2 * (p:ℝ)) * (drift x u t * ((base x u t)^(p+1))⁻¹)

def curvature (p : ℕ) (x u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :=
  (-2 * (p:ℝ)) * ((‖u‖^2 * base x u t - 2 * ((p:ℝ)+1) * drift x u t ^ 2) /
    (base x u t)^(p+2))

lemma diff_inv (p : ℕ) (x u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun r => ((base x u r)^p)⁻¹) (slopeTerm p x u t) t := by
  have hp := base_pos x u t
  convert! ((base_diff x u t).fun_pow p).fun_inv (pow_pos hp _).ne' using 1
  unfold slopeTerm
  cases p with
  | zero => norm_num
  | succ n =>
    simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
    field_simp

lemma diff_slope (p : ℕ) (x u : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (slopeTerm p x u) (curvature p x u t) t := by
  have hp := base_pos x u t
  have dm : HasDerivAt (drift x u) (‖u‖^2) t := by
    convert! ((hasDerivAt_id' t).mul_const (‖u‖^2)).const_add ⟪u,x⟫ using 1
    simp
  convert! (dm.mul (diff_inv (p+1) x u t)).const_mul (-2 * (p:ℝ)) using 1
  simp only [slopeTerm, curvature, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

/-- Compare two copies of x with opposite signs, translating one by t times u. -/
lemma shifted_max (p : ℕ) (x : ι → EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    (∑ i, ∑ j, ((base (x i-x j) u t)^p)⁻¹) ≤
    (∑ i, ∑ j, ((base (x i-x j) u 0)^p)⁻¹) := by
  let y : Bool × ι → EuclideanSpace ℝ (Fin 3) :=
    fun a => if a.1 then x a.2 + t • u else x a.2
  have h := kernel_pos y p (fun a => if a.1 then 1 else -1)
  have swap : (∑ i, ∑ j, ((4 + ‖x i - (x j + t • u)‖^2)^p)⁻¹) =
      ∑ i, ∑ j, ((4 + ‖x i + t • u - x j‖^2)^p)⁻¹ := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [norm_sub_rev]
  simp only [quad, Fintype.sum_prod_type, Fintype.sum_bool, y, Bool.false_eq_true, if_true,
    if_false, add_sub_add_right_eq_sub, one_mul, neg_mul, neg_neg, sum_add_distrib,
    sum_neg_distrib] at h
  rw [swap] at h
  simp only [base, zero_smul, add_zero, sub_add_eq_add_sub]
  linarith only [h]

lemma shifted_second (p : ℕ) (x : ι → EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 3)) :
    (∑ i, ∑ j, curvature p (x i-x j) u 0) ≤ 0 := by
  let f := fun t => ∑ i, ∑ j, ((base (x i-x j) u t)^p)⁻¹
  let g := fun t => ∑ i, ∑ j, slopeTerm p (x i-x j) u t
  let h := fun t => ∑ i, ∑ j, curvature p (x i-x j) u t
  refine peak_second f g h ?_ ?_ ?_ (shifted_max p x u)
  · exact fun t => HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      diff_inv p (x i-x j) u t
  · exact fun t => HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      diff_slope p (x i-x j) u t
  · unfold h curvature drift base
    fun_prop (disch := intros; positivity)

def radial (n : ℕ) (s : ℝ) : ℝ :=
  4^n * (4 - (2*(n:ℝ)-3)/3*s) / (4+s)^(n+1)

/-- Sum the three second derivatives of a single translated interaction. -/
lemma trace (p : ℕ) (a : EuclideanSpace ℝ (Fin 3)) :
    (∑ k : Fin 3, curvature p a (EuclideanSpace.single k 1) 0) =
    -(6*(p:ℝ)/4^(p+1)) * radial (p+1) (‖a‖^2) := by
  have he (k : Fin 3) : ‖EuclideanSpace.single k (1:ℝ)‖ = 1 := by simp
  simp only [curvature, drift, base, zero_smul, add_zero, zero_mul, he, one_pow, one_mul,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, ← mul_sum, ← sum_div,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, coord]
  unfold radial
  push_cast
  field_simp
  ring

lemma radial_pos (p : ℕ) (hp : 0 < p) (x : ι → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ∑ i, ∑ j, radial (p+1) (dist (x i) (x j)^2) := by
  have h := sum_nonpos (s := univ) (fun k (_ : k ∈ (univ : Finset (Fin 3))) =>
    shifted_second p x (EuclideanSpace.single k 1))
  have e : (∑ k : Fin 3, ∑ i, ∑ j, curvature p (x i-x j) (EuclideanSpace.single k 1) 0) =
      -(6*(p:ℝ)/4^(p+1)) * (∑ i, ∑ j, radial (p+1) (dist (x i) (x j)^2)) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun j _ => by rw [dist_eq_norm]; exact trace p (x i-x j)
  rw [e] at h
  by_contra! he
  exact h.not_gt (mul_pos_of_neg_of_neg (by exact neg_neg_of_pos (by positivity)) he)

/-- The inverse sixth power minus twice the inverse twelfth power at squared distance s. -/
def work (s : ℝ) := (s^3 - 2) / s^6

def kernel (s : ℝ) := 23/6 * radial 8 s + 1/15 * radial 3 s

/- Polynomials obtained by clearing the positive denominators in simple_bound
and kernel_bound. For the zero branch of the weight, p0 to p3 cover
[1, ∞) with breakpoints at 4/3, 3/2 and 5. The affine branches use t = s − 1. -/
def basic (s w : ℝ) := 2 - s^3 + (1/8 - 9/8*w)*s^6

def poly (s w : ℝ) :=
  (2 - s^3 - 51/50*w*s^6) * (4+s)^9 -
  23/6*4^8*(4-13/3*s)*s^6 - 1/15*4^3*(4-s)*s^6*(4+s)^5

lemma p0 (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/3) :
    0 ≤ poly (1 + t) 0 := by
  have e : poly (1 + t) 0 =
      199808063/243 + 57347645/9*t^4 + 124838548/15*t^5 + 166969316/45*t^6 + 54441241/135*t^7 +
        5038/15*t^10 + 1072/15*t^11 + 49/15*t^12
        + (1/3 - t) * (285430240/81 + 202863034/27*t + 25512040/9*t^2 + 822355/9*t^7 + 15682/3*t^8)
        := by unfold poly; ring
  rw [e]
  have h : 0 ≤ 1/3 - t := sub_nonneg.mpr hu
  positivity

lemma p1 (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/6) :
    0 ≤ poly (4/3 + t) 0 := by
  have e : poly (4/3 + t) 0 =
      166681640960/1594323 + 1052443148288/59049*t^3 + 6538919936/243*t^4 + 12073566208/729*t^5 +
        3228270592/729*t^6 + 230801041/1458*t^7 + 9328/15*t^10 + 1268/15*t^11 + 49/15*t^12
        + (1/6 - t) * (4442304806912/885735 + 399096414208/295245*t + 25219439/243*t^7 + 295198/81*t^8)
        := by unfold poly; ring
  rw [e]
  have h : 0 ≤ 1/6 - t := sub_nonneg.mpr hu
  positivity

lemma p2 (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 7/2) :
    0 ≤ poly (3/2 + t) 0 := by
  have e : poly (3/2 + t) 0 =
      307327238954783761/24977730375680 + 5219478001/128*t^3 + 10900127649/256*t^4 + 337048365/16*t^5
        + 1870044185/576*t^6 + 4697/6*t^10 + 1366/15*t^11 + 49/15*t^12
        + (7/2 - t) * (536936417/1440*t^6 + 5590273/48*t^7 + 4951/2*t^8)
        + 32929625007/2560 * (t - 907308823/7317694446)^2
        := by unfold poly; ring
  rw [e]
  have h : 0 ≤ 7/2 - t := sub_nonneg.mpr hu
  positivity

lemma p3 (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ poly (5 + t) 0 := by
  have e : poly (5 + t) 0 =
      230682918677/9 + 309285968602/9*t + 55070147774/3*t^2 + 42745491176/9*t^3 + 4819650541/9*t^4 +
        17555340*t^5 + 532251268/45*t^6 + 261938888/45*t^7 + 3397949/3*t^8 + 351278/3*t^9 +
        6930*t^10 + 3424/15*t^11 + 49/15*t^12
        := by unfold poly; ring
  rw [e]
  positivity

lemma poly0 (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ poly (1 + t) (1 - 9*t) := by
  have e : poly (1 + t) (1 - 9*t) =
      84203/18 + 12341491/9*t + 237047459/3*t^2 + 3360473585/9*t^3 + 7766654270/9*t^4 +
        18603547423/15*t^5 + 54678417491/45*t^6 + 38192911337/45*t^7 + 6492783079/15*t^8 +
        12232358351/75*t^9 + 3417873677/75*t^10 + 705772481/75*t^11 + 21250066/15*t^12 +
        755667/5*t^13 + 270657/25*t^14 + 11679/25*t^15 + 459/50*t^16
        := by unfold poly; ring
  rw [e]
  positivity

lemma poly1 (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ poly (1 + t) (47/50 - 6*t) := by
  have e : poly (1 + t) (47/50 - 6*t) =
      5474362777975571/184833775152 + 7823355665/36*t^3 + 19281362915/36*t^4 + 47386619587/60*t^5 +
        141120049067/180*t^6 + 497024104477/900*t^7 + 425141075251/1500*t^8 +
        804855164489/7500*t^9 + 225679361579/7500*t^10 + 9345027277/1500*t^11 +
        1409732671/1500*t^12 + 50212611/500*t^13 + 18008253/2500*t^14 + 777903/2500*t^15 +
        153/25*t^16
        + 427855961/12 * (t - 132225911/2567135766)^2
        := by unfold poly; ring
  rw [e]
  positivity

lemma basic0 (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ basic (1 + t) (1 - 9*t) := by
  have e : basic (1 + t) (1 - 9*t) =
      9/8*t + 171/4*t^2 + 1047/8*t^3 + 375/2*t^4 + 1167/8*t^5 + 239/4*t^6 + 81/8*t^7
        := by unfold basic; ring
  rw [e]
  positivity

lemma basic1 (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ basic (1 + t) (47/50 - 6*t) := by
  have e : basic (1 + t) (47/50 - 6*t) =
      153/5000 + 9/20*t^2 + 408/5*t^3 + 9681/80*t^4 + 19131/200*t^5 + 15827/400*t^6 + 27/4*t^7
        + 369/16 * (t - 1/25)^2
        := by unfold basic; ring
  rw [e]
  positivity

lemma poly_nonneg {s : ℝ} (h : 1 ≤ s) : 0 ≤ poly s 0 := by
  rcases le_total s (4/3) with h1 | h1
  · have e := p0 (s-1) (by linarith) (by linarith)
    rwa [show 1+(s-1) = s by ring] at e
  rcases le_total s (3/2) with h2 | h2
  · have e := p1 (s-4/3) (by linarith) (by linarith)
    rwa [show 4/3+(s-4/3) = s by ring] at e
  rcases le_total s 5 with h3 | h3
  · have e := p2 (s-3/2) (by linarith) (by linarith)
    rwa [show 3/2+(s-3/2) = s by ring] at e
  have e := p3 (s-5) (by linarith)
  rwa [show 5+(s-5) = s by ring] at e

lemma select_max {s : ℝ} (h : 1 ≤ s) (f : ℝ → ℝ → ℝ)
    (a : 0 ≤ f s 0)
    (b : ∀ t : ℝ, 0 ≤ t → 0 ≤ f (1+t) (1 - 9*t))
    (c : ∀ t : ℝ, 0 ≤ t → 0 ≤ f (1+t) (47/50 - 6*t)) :
    0 ≤ f s (weight s) := by
  have e : 1 + (s - 1) = s := by ring
  have b' := b (s-1) (sub_nonneg.mpr h)
  have c' := c (s-1) (sub_nonneg.mpr h)
  rw [e] at b' c'
  unfold weight
  simp only [max_def]
  split_ifs <;> assumption

lemma simple_bound {s : ℝ} (h : 1 ≤ s) :
    work s + 9/8 * weight s ≤ 1/8 := by
  have hp := zero_lt_one.trans_le h
  have a : 0 ≤ basic s 0 := by
    unfold basic
    nlinarith only [sq_nonneg (s^3-4)]
  have hb := select_max h basic a basic0 basic1
  unfold basic at hb
  unfold work
  rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  linarith only [hb]

lemma kernel_bound {s : ℝ} (h : 1 ≤ s) :
    work s + 51/50 * weight s + kernel s ≤ 0 := by
  have hp := zero_lt_one.trans_le h
  have a := select_max h poly (poly_nonneg h) poly0 poly1
  have e : (work s + 51/50 * weight s + kernel s) * (s^6 * (4+s)^9) =
      -poly s (weight s) := by
    unfold work kernel radial poly
    norm_num
    field_simp
    ring
  exact nonpos_of_mul_nonpos_left (e.trans_le (neg_nonpos.mpr a)) (by positivity)

lemma total_kernel (x : ι → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ∑ i, ∑ j, kernel (dist (x i) (x j)^2) := by
  simp only [kernel, sum_add_distrib, ← mul_sum]
  exact add_nonneg (mul_nonneg (by norm_num) (radial_pos 7 (by decide) x))
    (mul_nonneg (by norm_num) (radial_pos 2 (by decide) x))

open OMA.S_lennard_jones_cluster_minimal_pair_distance
variable {N : ℕ}

lemma sum_tri (f : Fin N → Fin N → ℝ) (sym : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = 2 * (∑ i, ∑ j ∈ Ioi i, f i j) + ∑ i, f i i := by
  have tri (i : Fin N) : Ioi i = univ.filter (fun j => i < j) := by ext; simp
  have rev : (∑ i, ∑ j, if i < j then f i j else 0) =
      ∑ i, ∑ j, if j < i then f j i else 0 := by rw [sum_comm]
  have diag (i) : f i i = ∑ j, if i = j then f i j else 0 := by simp
  simp only [tri, sum_filter, two_mul]
  conv_rhs => lhs; rhs; rw [rev]
  conv_rhs => rhs; arg 2; ext i; rw [diag]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h,h.ne,h.not_gt]
  · subst j; simp
  · simp [h,h.ne',h.not_gt,sym j i]

/-- The elementary estimate costs one eighth per pair. The kernel estimate
costs half its diagonal per particle. Use the smaller resulting mass threshold. -/
lemma shape (y : Fin N → EuclideanSpace ℝ (Fin 3))
    (sep : ∀ i j, i ≠ j → 1 ≤ dist (y i) (y j))
    (rich : bound N ≤ ∑ i, ∑ j ∈ Ioi i, weight (dist (y i) (y j)^2)) :
    (∑ i, ∑ j ∈ Ioi i, work (dist (y i) (y j)^2)) ≤ 0 := by
  let r := fun i j => dist (y i) (y j)^2
  have hr (i j) (hj : j ∈ Ioi i) : 1 ≤ r i j := one_le_pow₀ (sep i j (mem_Ioi.mp hj).ne)
  change bound N ≤ ∑ i, ∑ j ∈ Ioi i, weight (r i j) at rich
  change (∑ i, ∑ j ∈ Ioi i, work (r i j)) ≤ 0
  rcases le_total ((N:ℝ) * (N-1) / 18) (65*(N:ℝ)/34) with h | h
  · rw [bound,min_eq_left h] at rich
    have hc := sum_tri (fun _ _ : Fin N => (1/8:ℝ)) (fun _ _ => rfl)
    simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hc
    have he := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := Ioi i)
      (fun j hj => simple_bound (hr i j hj)))
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at he
    linarith only [rich, hc, he]
  · rw [bound,min_eq_right h] at rich
    have hk := total_kernel y
    change 0 ≤ ∑ i, ∑ j, kernel (r i j) at hk
    rw [sum_tri _ (fun i j => by unfold r; rw [dist_comm (y i) (y j)])] at hk
    have diag (i) : kernel (r i i) = 39/10 := by norm_num [r,kernel,radial]
    simp only [diag, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hk
    have he := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := Ioi i)
      (fun j hj => kernel_bound (hr i j hj)))
    simp only [sum_add_distrib, ← mul_sum, sum_const_zero] at he
    linarith only [rich, hk, he]

lemma gain {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (hs : d < 1) :
    pairEnergy r + ((d^6)⁻¹ - 1) * work ((r/d)^2) > pairEnergy (r/d) := by
  have h : 0 < 1 - d^6 := sub_pos.mpr (pow_lt_one₀ hd.le hs (by decide))
  have e : pairEnergy r + ((d^6)⁻¹ - 1) * work ((r/d)^2) - pairEnergy (r/d) =
      (1 - d^6)^2 / r^12 := by
    unfold pairEnergy work
    field_simp
    ring
  exact sub_pos.mp (e.symm ▸ (show 0 < (1 - d^6)^2 / r^12 by positivity))

/-- Expand by the reciprocal of the shortest distance. -/
theorem improve (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : Function.Injective x)
    (i j : Fin N) (hij : i ≠ j)
    (near : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (rich : bound N ≤ mass x (dist (x i) (x j))) (hs : dist (x i) (x j) < 1) :
    ∃ y : Fin N → EuclideanSpace ℝ (Fin 3), Function.Injective y ∧ energy y < energy x := by
  let d := dist (x i) (x j)
  have hd : 0 < d := dist_pos.mpr (hx.ne hij)
  let y := fun a => d⁻¹ • x a
  have dy (a b) : dist (y a) (y b) = dist (x a) (x b) / d := by
    simp only [y, dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), div_eq_inv_mul]
  have sep (a b) (hab : a ≠ b) : 1 ≤ dist (y a) (y b) := by
    rw [dy, le_div_iff₀ hd, one_mul]
    exact near a b hab
  have hw := shape y sep (by simp only [dy]; exact rich)
  refine ⟨y, (smul_right_injective _ (inv_pos.mpr hd).ne').comp hx, ?_⟩
  let c := (d^6)⁻¹ - 1
  have hc : 0 ≤ c := sub_nonneg.mpr (one_le_inv₀ (pow_pos hd 6) |>.mpr
    (pow_le_one₀ hd.le hs.le))
  apply lt_of_lt_of_le _ (add_le_of_nonpos_right (a := energy x) (mul_nonpos_of_nonneg_of_nonpos hc hw))
  unfold energy
  simp only [mul_sum, ← sum_add_distrib]
  have step (a b : Fin N) (hab : b ∈ Ioi a) :
      pairEnergy (dist (y a) (y b)) <
      pairEnergy (dist (x a) (x b)) + c * work (dist (y a) (y b)^2) := by
    rw [dy]
    exact gain hd (dist_pos.mpr (hx.ne (mem_Ioi.mp hab).ne)) hs
  apply sum_lt_sum
  · exact fun a _ => sum_le_sum fun b hb => (step a b hb).le
  · obtain ⟨a,b,hab⟩ : ∃ a b : Fin N, a < b := by
      rcases hij.lt_or_gt with h | h
      · exact ⟨i,j,h⟩
      · exact ⟨j,i,h⟩
    exact ⟨a,mem_univ _, sum_lt_sum (fun u hu => (step a u hu).le)
      ⟨b, mem_Ioi.mpr hab, step a b (mem_Ioi.mpr hab)⟩⟩

/-- Write an upper triangle as a sum on a set of pairs. -/
lemma pairs (f : Fin N → Fin N → ℝ) :
    (∑ i, ∑ j ∈ Ioi i, f i j) =
      ∑ p ∈ (univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2), f p.1 p.2 := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, show univ.filter (fun j : Fin N => i < j) = Ioi i by ext; simp]

lemma from_pairs (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j)
    (near : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (S : Finset (Fin N × Fin N)) (upper : ∀ p ∈ S, p.1 < p.2)
    (rich : bound N ≤ ∑ p ∈ S, weight ((dist (x p.1) (x p.2) / dist (x i) (x j))^2)) :
    1 ≤ dist (x i) (x j) := by
  have hm : bound N ≤ mass x (dist (x i) (x j)) := by
    unfold mass
    rw [pairs]
    exact rich.trans (sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_filter.mpr ⟨mem_univ _, upper p hp⟩) (fun _ _ _ => le_max_left _ _))
  by_contra! hs
  obtain ⟨y, hy, h⟩ := improve x hx.1 i j hij near hm hs
  exact (hx.2 y hy).not_gt h

/-- At least 2N−3 distinct unordered shortest pairs. -/
theorem shortest_pairs (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j)
    (near : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (S : Finset (Fin N × Fin N)) (upper : ∀ p ∈ S, p.1 < p.2)
    (size : 2*N - 3 ≤ S.card)
    (hit : ∀ p ∈ S, dist (x p.1) (x p.2) = dist (x i) (x j)) :
    1 ≤ dist (x i) (x j) := by
  refine from_pairs x hx i j hij near S upper ?_
  have hn : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have hc : 2*(N:ℝ) ≤ S.card + 3 := by exact_mod_cast (show 2*N ≤ S.card + 3 by omega)
  have d := dist_pos.mpr (hx.1.ne hij)
  have he (p) (hp : p ∈ S) :
      weight ((dist (x p.1) (x p.2) / dist (x i) (x j))^2) = 1 := by
    rw [hit p hp, div_self d.ne']
    norm_num [weight]
  rw [sum_congr rfl he, sum_const, nsmul_eq_mul, mul_one]
  unfold bound
  rcases le_total (N:ℝ) 34 with h | h
  · apply min_le_of_left_le
    nlinarith only [hc,hn,mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr h)]
  · exact min_le_of_right_le (by linarith only [h,hc])

/-- Every selected pair contributes at least 436/625 of a shortest pair's weight. -/
lemma near_pairs (hn : 3 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin 3)) (hx : IsOptimal x)
    (i j : Fin N) (hij : i ≠ j)
    (near : ∀ a b, a ≠ b → dist (x i) (x j) ≤ dist (x a) (x b))
    (S : Finset (Fin N × Fin N)) (upper : ∀ p ∈ S, p.1 < p.2)
    (size : 3*N - 6 ≤ S.card)
    (close : ∀ p ∈ S, dist (x p.1) (x p.2) ≤ 51/50 * dist (x i) (x j)) :
    1 ≤ dist (x i) (x j) := by
  refine from_pairs x hx i j hij near S upper ?_
  have hn' : (3:ℝ) ≤ N := by exact_mod_cast hn
  have hc : 3*(N:ℝ) ≤ S.card + 6 := by exact_mod_cast (show 3*N ≤ S.card + 6 by omega)
  have hd := dist_pos.mpr (hx.1.ne hij)
  have hw (p) (hp : p ∈ S) :
      436/625 ≤ weight ((dist (x p.1) (x p.2) / dist (x i) (x j))^2) := by
    have h := (div_le_iff₀ hd).mpr (close p hp)
    have hsq := pow_le_pow_left₀ (div_nonneg dist_nonneg hd.le) h 2
    unfold weight
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    linarith only [hsq]
  refine le_trans ?_ (sum_le_sum hw)
  rw [sum_const, nsmul_eq_mul]
  unfold bound
  rcases le_total (N:ℝ) 34 with h | h
  · apply min_le_of_left_le
    nlinarith only [hc, hn', h, mul_nonneg (sub_nonneg.mpr hn') (sub_nonneg.mpr h)]
  · exact min_le_of_right_le (by linarith only [h, hc])

theorem separation : OMA.R_lennard_jones_cluster_minimal_pair_distance_R4.H1 := by
  intro n _ x hx i j hij d near counts
  rcases counts with h | ⟨hn, h⟩
  · refine shortest_pairs x hx i j hij near _ ?_ h ?_
    · exact fun _ hp => (mem_filter.mp hp).2.1
    · exact fun _ hp => (mem_filter.mp hp).2.2
  · refine near_pairs hn x hx i j hij near _ ?_ h ?_
    · exact fun _ hp => (mem_filter.mp hp).2.1
    · exact fun _ hp => (mem_filter.mp hp).2.2

end
end LJShortPairs

theorem OMA.solution : OMA.R_lennard_jones_cluster_minimal_pair_distance_R4.H1 := LJShortPairs.separation
