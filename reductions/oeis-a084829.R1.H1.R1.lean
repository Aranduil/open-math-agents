import OMAReductions.R_oeis_a084829_R1

-- Reduction oeis-a084829.R1.H1.R1 of step oeis-a084829.R1.H1
-- Credit: @Zihanbubu
-- Source: https://oeis.org/A084829. Parent thresholds from @para1lel.
-- Classical simplex, orthoplex and polynomial bounds for spherical codes.
-- Background: R. A. Rankin (1955); P. Delsarte, J. M. Goethals and
-- J. J. Seidel, "Spherical codes and designs" (1977). The quadratic
-- lift and all polynomial estimates used below are verified directly.

namespace OMA.R_oeis_a084829_R1_H1_R1

open Finset

/-- Elementary and fourth-moment certificates for seven of the eleven sizes. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → (m ≤ 6 ∨ m = 11 ∨ m = 12) →
    ∀ x : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = 1) →
    ∃ i j, i ≠ j ∧
      (if m ≤ 4 then -(1 : ℝ) / (m-1) else if m ≤ 6 then 0
       else if m = 11 then 2/5 else 223/500) ≤ inner ℝ (x i) (x j)

/-- Open intermediate sizes. The cutoffs are rounded upwards in inner product. -/
def H2 : Prop := ∀ m : ℕ, 7 ≤ m → m ≤ 10 →
    ∀ x : Fin m → EuclideanSpace ℝ (Fin 3), (∀ i, ‖x i‖ = 1) →
    ∃ i j, i ≠ j ∧
      (if m = 7 then (159 : ℝ)/1000 else if m = 8 then 245/1000
       else if m = 9 then 320/1000 else 403/1000) ≤ inner ℝ (x i) (x j)

theorem centroid {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ ∑ i, ∑ j, inner ℝ (x i) (x j) := by
  rw [sum_comm]
  simpa only [sum_inner, inner_sum] using
    (real_inner_self_nonneg (x := ∑ i, x i))

theorem simplex {m : ℕ} (hm : 2 ≤ m)
    (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    ∃ i j, i ≠ j ∧ -(1:ℝ)/(m-1) ≤ inner ℝ (x i) (x j) := by
  by_contra! bad
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have row (i : Fin m) : ∑ j, inner ℝ (x i) (x j) < 0 := by
    let S := (univ : Finset (Fin m)).erase i
    have c : S.card = m-1 := by simp [S]
    have ne : S.Nonempty := card_pos.mp (by rw [c]; omega)
    have h : ∑ j ∈ S, inner ℝ (x i) (x j) < ∑ _j ∈ S, -(1:ℝ)/(m-1) :=
      sum_lt_sum_of_nonempty ne fun j hj => bad i j (mem_erase.mp hj).1.symm
    have pos : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    rw [sum_const, nsmul_eq_mul, c, Nat.cast_sub (by omega), Nat.cast_one,
      mul_div_cancel₀ _ (sub_ne_zero.mpr pos.ne')] at h
    rw [← sum_erase_add _ _ (mem_univ i), real_inner_self_eq_norm_sq, hx]
    change (∑ j ∈ S, inner ℝ (x i) (x j)) + (1 : ℝ)^2 < 0
    linarith
  apply (centroid x).not_gt
  simpa using (sum_lt_sum_of_nonempty univ_nonempty fun i _ => row i)

theorem orthoplex {m : ℕ} (hm : 5 ≤ m)
    (x : Fin m → EuclideanSpace ℝ (Fin 3)) :
    ∃ i j, i ≠ j ∧ 0 ≤ inner ℝ (x i) (x j) := by
  have dep : ¬ AffineIndependent ℝ x := by
    intro hi
    have h := hi.card_le_finrank_succ
    have k := (vectorSpan ℝ (Set.range x)).finrank_le
    rw [finrank_euclideanSpace_fin] at k
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨I,p,hp,hq⟩ := Convex.radon_partition dep
  by_contra! bad
  have extend (v : EuclideanSpace ℝ (Fin 3)) (A : Set (Fin m))
      (h : ∀ i ∈ A, inner ℝ v (x i) < 0) (mem : p ∈ convexHull ℝ (x '' A)) :
      inner ℝ v p < 0 := by
    refine convexHull_min ?_ (convex_halfSpace_lt (innerₗ _ v).isLinear (0 : ℝ)) mem
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi
  apply (real_inner_self_nonneg (x := p)).not_gt
  apply extend p I _ hp
  intro i hi
  rw [real_inner_comm]
  exact extend (x i) Iᶜ (fun j hj => bad i j fun e => hj (e ▸ hi)) hq

set_option maxHeartbeats 1200000 in
/-- Frame bound by tensor centering; also used in dimension five. -/
theorem frame {m d : ℕ} (hd : (0:ℝ) < d) (x : Fin m → EuclideanSpace ℝ (Fin d))
    (hx : ∀ i, inner ℝ (x i) (x i) = 1) :
    (m:ℝ)^2 ≤ d * ∑ i, ∑ j, (inner ℝ (x i) (x j))^2 := by
  let B := fun i a b => x i a * x i b - (if a = b then 1/(d:ℝ) else 0)
  have dot (i j : Fin m) : ∑ a, x i a * x j a = inner ℝ (x i) (x j) := by
    simp [PiLp.inner_apply, mul_comm]
  have pair (i j : Fin m) :
      (∑ a, ∑ b, B i a b * B j a b) = (inner ℝ (x i) (x j))^2 - 1/d := by
    calc
      _ = ∑ a, ∑ b, ((x i a*x j a)*(x i b*x j b)
          - (if b = a then (x i a*x i b)/d else 0)
          - (if b = a then (x j a*x j b)/d else 0)
          + (if b = a then 1/(d:ℝ)^2 else 0)) := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        by_cases e : a = b
        · subst b; simp [B]; ring
        · simp [B,e,Ne.symm e]; ring
      _ = _ := by
        simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_ite_eq',
          mem_univ, if_true, ← sum_div, ← sum_mul, dot, hx, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  have pos : 0 ≤ ∑ i, ∑ j, ((inner ℝ (x i) (x j))^2 - 1/d) := by
    simp_rw [← pair]
    rw [show (∑ i, ∑ j, ∑ a, ∑ b, B i a b * B j a b) =
        ∑ a, ∑ b, ∑ i, ∑ j, B i a b * B j a b from by
      calc
        _ = ∑ i, ∑ a, ∑ b, ∑ j, B i a b * B j a b := by
          apply sum_congr rfl
          intro i _
          rw [sum_comm]
          apply sum_congr rfl
          intro a _
          rw [sum_comm]
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro a _
          rw [sum_comm]]
    refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
    simp_rw [← mul_sum, ← sum_mul]
    exact mul_self_nonneg _
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at pos
  field_simp at pos
  nlinarith

set_option maxHeartbeats 2500000 in
/-- Use a quadratic map into the five-dimensional space of traceless forms.
The first two tensor bounds give second and fourth moments. The cross term
is a sum of squared norms, giving the third moment estimate. -/
theorem moments {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1) :
    let t := fun i j => inner ℝ (x i) (x j)
    (m:ℝ)^2 ≤ 3 * (∑ i, ∑ j, (t i j)^2) ∧
    (∑ i, ∑ j, t i j) ≤ 3 * (∑ i, ∑ j, (t i j)^3) ∧
    (m:ℝ)^2 ≤ 5 * (∑ i, ∑ j, (t i j)^4) := by
  intro t
  have unit (i : Fin m) : inner ℝ (x i) (x i) = 1 := by
    rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have s2 := frame (by norm_num : (0:ℝ) < (↑(3:ℕ):ℝ)) x unit
  norm_num only [Nat.cast_ofNat] at s2
  refine ⟨s2,?_⟩
  let r := Real.sqrt 3
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  let y : Fin m → EuclideanSpace ℝ (Fin 5) := fun i =>
    !₂[r*x i 0*x i 1, r*x i 1*x i 2, r*x i 2*x i 0,
       (r/2)*((x i 0)^2 - (x i 1)^2), ((x i 0)^2 + (x i 1)^2 - 2*(x i 2)^2)/2]
  have dot (i j : Fin m) : inner ℝ (y i) (y j) = (3*(t i j)^2 - 1)/2 := by
    have e : inner ℝ (y i) (y j) = (3*(t i j)^2 -
        inner ℝ (x i) (x i) * inner ℝ (x j) (x j))/2 := by
      simp only [t, PiLp.inner_apply]
      simp [y, Fin.sum_univ_succ]
      ring_nf
      simp only [hr]
      ring
    simpa only [unit, one_mul] using e
  have unit' (i : Fin m) : inner ℝ (y i) (y i) = 1 := by
    rw [dot]; unfold t; rw [unit]; norm_num
  have s4 := frame (by norm_num : (0:ℝ) < (↑(5:ℕ):ℝ)) y unit'
  have s3 : 0 ≤ ∑ i, ∑ j, inner ℝ (y i) (y j) * t i j := by
    have cross (i j : Fin m) :
        inner ℝ (y i) (y j) * t i j =
          ∑ a, inner ℝ ((y i a) • x i) ((y j a) • x j) := by
      rw [PiLp.inner_apply, sum_mul]
      apply sum_congr rfl
      intro a _
      simp [real_inner_smul_left, real_inner_smul_right, t, mul_assoc]
    simp_rw [cross]
    rw [show (∑ i, ∑ j, ∑ a, inner ℝ ((y i a) • x i) ((y j a) • x j)) =
        ∑ a, ∑ i, ∑ j, inner ℝ ((y i a) • x i) ((y j a) • x j) by
      rw [sum_comm (s := (univ : Finset (Fin 5)))]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]]
    exact sum_nonneg fun a _ => centroid (fun i => y i a • x i)
  have cube (i j : Fin m) : inner ℝ (y i) (y j) * t i j =
      (3 * (t i j)^3 - t i j) / 2 := by rw [dot]; ring
  have quartic (i j : Fin m) : (inner ℝ (y i) (y j))^2 =
      (9 * (t i j)^4 - 6 * (t i j)^2 + 1) / 4 := by rw [dot]; ring
  simp only [cube, ← sum_div, sum_sub_distrib, ← mul_sum] at s3
  simp only [quartic, ← sum_div, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at s4
  change (m:ℝ)^2 ≤ 3 * (∑ i, ∑ j, (t i j)^2) at s2
  constructor <;> linarith only [s2,s3,s4]

set_option maxHeartbeats 1200000 in
theorem poly {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3)) (hx : ∀ i, ‖x i‖ = 1)
    (s : ℝ) (hs : s ≤ 223/500)
    (gap : (9/2)*(1-s) < (m:ℝ) * (1/5 + (5/4 - 2*s)/3 - s/4))
    (pos : (0:ℝ) < m) :
    ∃ i j, i ≠ j ∧ s ≤ inner ℝ (x i) (x j) := by
  by_contra! bad
  let t := fun i j => inner ℝ (x i) (x j)
  let F := fun u : ℝ => (1+u)*(u+1/2)^2*(u-s)
  have u (i j : Fin m) : F (t i j) ≤ if j = i then (9/2)*(1-s) else 0 := by
    split_ifs with e
    · subst j
      simp only [F, t, real_inner_self_eq_norm_sq, hx]
      exact le_of_eq (by ring)
    · have h : |t i j| ≤ 1 := by
        simpa [t,hx] using abs_real_inner_le_norm (x i) (x j)
      have h' : 0 ≤ 1 + t i j := by linarith [(abs_le.mp h).1]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h' (sq_nonneg _))
        (sub_nonpos.mpr (bad i j (Ne.symm e)).le)
  have up : (∑ i, ∑ j, F (t i j)) ≤ (m:ℝ)*((9/2)*(1-s)) := by
    have v := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => u i j
    simpa using v
  have ex (z : ℝ) : F z = z^4 + (2-s)*z^3 + (5/4-2*s)*z^2 + (1/4-5*s/4)*z - s/4 := by
    unfold F
    ring
  simp only [ex, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at up
  obtain ⟨s2,s3,s4⟩ := moments x hx
  have s1 : 0 ≤ ∑ i, ∑ j, t i j := centroid x
  change (m:ℝ)^2 ≤ 3 * (∑ i, ∑ j, (t i j)^2) at s2
  change (∑ i, ∑ j, t i j) ≤ 3 * (∑ i, ∑ j, (t i j)^3) at s3
  change (m:ℝ)^2 ≤ 5 * (∑ i, ∑ j, (t i j)^4) at s4
  linarith only [up, mul_lt_mul_of_pos_left gap pos, s4,
    mul_le_mul_of_nonneg_left s3 (by linarith : 0 ≤ 2-s),
    mul_le_mul_of_nonneg_left s2 (by linarith : 0 ≤ 5/4-2*s),
    mul_nonneg (by linarith : 0 ≤ (2-s)/3 + (1/4-5*s/4)) s1]

theorem certificates : H1 := by
  intro m hm ranges x hx
  by_cases h : m ≤ 4
  · simpa only [if_pos h] using simplex hm x hx
  by_cases q : m ≤ 6
  · simpa only [if_neg h, if_pos q] using orthoplex (by omega) x
  rcases ranges with h'|rfl|rfl
  · contradiction
  · norm_num
    exact poly x hx _ (by norm_num) (by norm_num) (by norm_num)
  · norm_num
    exact poly x hx _ (by norm_num) (by norm_num) (by norm_num)

theorem to_distance {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 3))
    (hx : ∀ i, ‖x i‖ = 1) (s : ℝ) (u : ℕ)
    (h : ∃ i j, i ≠ j ∧ s ≤ inner ℝ (x i) (x j))
    (hc : (250000 - (u:ℝ))^2 * (2-2*s) ≤ (2 * (u:ℝ))^2) :
    ∃ i j, i ≠ j ∧ (250000 - (u:ℝ)) * dist (x i) (x j) ≤ 2 * (u:ℝ) := by
  obtain ⟨i,j,ne,hij⟩ := h
  refine ⟨i,j,ne,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, dist_eq_norm, norm_sub_sq_real, hx, hx]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith : (1:ℝ)^2 -
    2 * inner ℝ (x i) (x j) + 1^2 ≤ 2 - 2*s) (sq_nonneg _)) hc

set_option maxHeartbeats 1400000 in
theorem main : H1 → H2 → OMA.R_oeis_a084829_R1.H1 := by
  intro small mid m lo hi
  dsimp only
  intro x hx
  by_cases h : m ≤ 6 ∨ m = 11 ∨ m = 12
  · apply to_distance x hx _ _ (small m lo h x hx)
    interval_cases m <;> first | omega | norm_num
  · have le : 7 ≤ m := by omega
    have lt : m ≤ 10 := by omega
    apply to_distance x hx _ _ (mid m le lt x hx)
    interval_cases m <;> norm_num

end OMA.R_oeis_a084829_R1_H1_R1
