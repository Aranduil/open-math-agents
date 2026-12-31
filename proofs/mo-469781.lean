import OMAStatements.S_mo_469781
import Mathlib

namespace OMA.P_mo_469781

open Matrix Finset

lemma q0 {n : ℕ} {η : Fin n → Fin n → ℝ}
    (hskew : ∀ i j, η j i = -η i j) (i : Fin n) : η i i = 0 := by
  have := hskew i i
  linarith

/-- Core exterior-algebra identity: for any vector `z` and skew-symmetric `η`,
`∑_{i,j,k} (z_i η_{jk} + z_j η_{ki} + z_k η_{ij})^2 + 6 ∑_k (∑_i z_i η_{ki})^2 = 3 (∑_i z_i^2)(∑_{j,k} η_{jk}^2)`. -/
lemma q1 {n : ℕ} (z : Fin n → ℝ) (η : Fin n → Fin n → ℝ)
    (hskew : ∀ i j, η j i = -η i j) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      (z i * η j k + z j * η k i + z k * η i j) ^ 2) +
    6 * ∑ k : Fin n, (∑ i : Fin n, z i * η k i) ^ 2 =
    3 * (∑ i : Fin n, z i ^ 2) * (∑ j : Fin n, ∑ k : Fin n, η j k ^ 2) := by
  have hsq1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (z i * η j k) ^ 2) =
      (∑ i : Fin n, z i ^ 2) * (∑ j : Fin n, ∑ k : Fin n, η j k ^ 2) := by
    simp_rw [mul_pow, ← mul_sum, ← sum_mul]
  have hsq2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (z j * η k i) ^ 2) =
      (∑ i : Fin n, z i ^ 2) * (∑ j : Fin n, ∑ k : Fin n, η j k ^ 2) := by
    calc ∑ i, ∑ j, ∑ k, (z j * η k i) ^ 2
        = ∑ j, ∑ i, ∑ k, (z j * η k i) ^ 2 := sum_comm
      _ = ∑ j, ∑ k, ∑ i, (z j * η k i) ^ 2 := by
            refine sum_congr rfl (fun j _ => sum_comm)
      _ = (∑ i, z i ^ 2) * (∑ j, ∑ k, η j k ^ 2) := by
            simp_rw [mul_pow, ← mul_sum, ← sum_mul]
  have hsq3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (z k * η i j) ^ 2) =
      (∑ i : Fin n, z i ^ 2) * (∑ j : Fin n, ∑ k : Fin n, η j k ^ 2) := by
    calc ∑ i, ∑ j, ∑ k, (z k * η i j) ^ 2
        = ∑ i, ∑ k, ∑ j, (z k * η i j) ^ 2 := by
            refine sum_congr rfl (fun i _ => sum_comm)
      _ = ∑ k, ∑ i, ∑ j, (z k * η i j) ^ 2 := sum_comm
      _ = (∑ i, z i ^ 2) * (∑ j, ∑ k, η j k ^ 2) := by
            simp_rw [mul_pow, ← mul_sum, ← sum_mul]
  have hcross1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (z i * η j k) * (z j * η k i)) =
      -∑ k : Fin n, (∑ i : Fin n, z i * η k i) ^ 2 := by
    have h1 : ∀ k : Fin n,
        ∑ i : Fin n, ∑ j : Fin n, (z i * η j k) * (z j * η k i) =
          -(∑ i : Fin n, z i * η k i) ^ 2 := by
      intro k
      calc ∑ i, ∑ j, (z i * η j k) * (z j * η k i)
          = ∑ i, ∑ j, -((z i * η k i) * (z j * η k j)) := by
              refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
              rw [hskew k j]; ring
        _ = -(∑ i, (z i * η k i) * (∑ j, z j * η k j)) := by
              simp_rw [sum_neg_distrib, ← mul_sum]
        _ = -(∑ i, z i * η k i) ^ 2 := by
              rw [← sum_mul, sq]
    calc ∑ i, ∑ j, ∑ k, (z i * η j k) * (z j * η k i)
        = ∑ i, ∑ k, ∑ j, (z i * η j k) * (z j * η k i) :=
            sum_congr rfl (fun i _ => sum_comm)
      _ = ∑ k, ∑ i, ∑ j, (z i * η j k) * (z j * η k i) := sum_comm
      _ = ∑ k, -(∑ i, z i * η k i) ^ 2 := sum_congr rfl (fun k _ => h1 k)
      _ = -∑ k, (∑ i, z i * η k i) ^ 2 := by rw [sum_neg_distrib]
  have hcross2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (z j * η k i) * (z k * η i j)) =
      -∑ k : Fin n, (∑ i : Fin n, z i * η k i) ^ 2 := by
    calc ∑ i, ∑ j, ∑ k, (z j * η k i) * (z k * η i j)
        = ∑ j, ∑ k, ∑ i, (z j * η k i) * (z k * η i j) := by
            rw [sum_comm]
            exact sum_congr rfl (fun j _ => sum_comm)
      _ = -∑ k, (∑ i, z i * η k i) ^ 2 := hcross1
  have hcross3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (z k * η i j) * (z i * η j k)) =
      -∑ k : Fin n, (∑ i : Fin n, z i * η k i) ^ 2 := by
    calc ∑ i, ∑ j, ∑ k, (z k * η i j) * (z i * η j k)
        = ∑ i, ∑ k, ∑ j, (z k * η i j) * (z i * η j k) :=
            sum_congr rfl (fun i _ => sum_comm)
      _ = ∑ k, ∑ i, ∑ j, (z k * η i j) * (z i * η j k) := sum_comm
      _ = -∑ k, (∑ i, z i * η k i) ^ 2 := hcross1
  have hexpand : ∀ i j k : Fin n,
      (z i * η j k + z j * η k i + z k * η i j) ^ 2 =
        (z i * η j k) ^ 2 + (z j * η k i) ^ 2 + (z k * η i j) ^ 2 +
        2 * ((z i * η j k) * (z j * η k i)) +
        2 * ((z j * η k i) * (z k * η i j)) +
        2 * ((z k * η i j) * (z i * η j k)) := fun i j k => by ring
  simp_rw [hexpand, sum_add_distrib, ← mul_sum]
  linarith

/-- Symmetric zero-diagonal double sum equals twice the strictly ordered double sum. -/
lemma q2 {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, f j i = f i j) (hdiag : ∀ i, f i i = 0) :
    (∑ i : Fin n, ∑ j : Fin n, f i j) =
      2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
  have hsplit : ∀ i j : Fin n,
      f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp [hdiag i]
    · simp [h, not_lt.mpr h.le]
  have hrew : (∑ i : Fin n, ∑ j : Fin n, f i j) =
      ∑ i : Fin n, ∑ j : Fin n, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
    sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => hsplit i j))
  rw [hrew]
  simp_rw [sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
    rw [sum_comm]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    split_ifs <;> [exact hsym i j; rfl]
  rw [hswap]; ring

/-- Totally symmetric zero-on-coincident triple sum equals six times the strictly ordered sum. -/
lemma q3 {n : ℕ} (g : Fin n → Fin n → Fin n → ℝ)
    (h12 : ∀ i j k, g j i k = g i j k) (h23 : ∀ i j k, g i k j = g i j k)
    (hdiag : ∀ i k, g i i k = 0) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, g i j k) =
      6 * ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k then g i j k else 0 := by
  have hdiag13 : ∀ i j, g i j i = 0 := fun i j => by rw [h23, hdiag]
  have hdiag23 : ∀ i j, g i j j = 0 := fun i j => by rw [← h12, h23, hdiag]
  have hsplit : ∀ i j k : Fin n,
      g i j k =
        (if i < j ∧ j < k then g i j k else 0) +
        (if i < k ∧ k < j then g i j k else 0) +
        (if j < i ∧ i < k then g i j k else 0) +
        (if j < k ∧ k < i then g i j k else 0) +
        (if k < i ∧ i < j then g i j k else 0) +
        (if k < j ∧ j < i then g i j k else 0) := by
    intro i j k
    by_cases hij : i = j
    · subst hij; simp [hdiag]
    by_cases hik : i = k
    · subst hik; simp [hdiag13]
    by_cases hjk : j = k
    · subst hjk; simp [hdiag23]
    rcases lt_or_gt_of_ne hij with h1 | h1 <;>
    rcases lt_or_gt_of_ne hjk with h2 | h2 <;>
    rcases lt_or_gt_of_ne hik with h3 | h3
    · simp [h1, h2, h3, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le]
    · exact absurd (lt_trans h1 h2) (not_lt.mpr h3.le)
    · simp [h1, h2, h3, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le]
    · simp [h1, h2, h3, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le]
    · simp [h1, h2, h3, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le]
    · simp [h1, h2, h3, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le]
    · exact absurd (lt_trans h2 h1) (not_lt.mpr h3.le)
    · simp [h1, h2, h3, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le]
  have hrew : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, g i j k) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        ((if i < j ∧ j < k then g i j k else 0) +
         (if i < k ∧ k < j then g i j k else 0) +
         (if j < i ∧ i < k then g i j k else 0) +
         (if j < k ∧ k < i then g i j k else 0) +
         (if k < i ∧ i < j then g i j k else 0) +
         (if k < j ∧ j < i then g i j k else 0)) :=
    sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => hsplit i j k)))
  rw [hrew]
  simp_rw [sum_add_distrib]
  set S := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k then g i j k else 0
  have e2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i < k ∧ k < j then g i j k else 0) = S := by
    calc _ = ∑ i, ∑ k, ∑ j, if i < k ∧ k < j then g i j k else 0 :=
              sum_congr rfl (fun i _ => sum_comm)
      _ = S := sum_congr rfl (fun i _ => sum_congr rfl (fun k _ =>
            sum_congr rfl (fun j _ => by split_ifs <;> [exact (h23 i j k).symm; rfl])))
  have e3 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if j < i ∧ i < k then g i j k else 0) = S := by
    calc _ = ∑ j, ∑ i, ∑ k, if j < i ∧ i < k then g i j k else 0 := sum_comm
      _ = S := sum_congr rfl (fun j _ => sum_congr rfl (fun i _ =>
            sum_congr rfl (fun k _ => by split_ifs <;> [exact (h12 i j k).symm; rfl])))
  have e4 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if j < k ∧ k < i then g i j k else 0) = S := by
    calc _ = ∑ j, ∑ i, ∑ k, if j < k ∧ k < i then g i j k else 0 := sum_comm
      _ = ∑ j, ∑ k, ∑ i, if j < k ∧ k < i then g i j k else 0 :=
            sum_congr rfl (fun j _ => sum_comm)
      _ = S := sum_congr rfl (fun j _ => sum_congr rfl (fun k _ =>
            sum_congr rfl (fun i _ => by
              split_ifs <;> [exact (h12 i j k).symm.trans (h23 j i k).symm; rfl])))
  have e5 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if k < i ∧ i < j then g i j k else 0) = S := by
    calc _ = ∑ i, ∑ k, ∑ j, if k < i ∧ i < j then g i j k else 0 :=
              sum_congr rfl (fun i _ => sum_comm)
      _ = ∑ k, ∑ i, ∑ j, if k < i ∧ i < j then g i j k else 0 := sum_comm
      _ = S := sum_congr rfl (fun k _ => sum_congr rfl (fun i _ =>
            sum_congr rfl (fun j _ => by
              split_ifs <;> [exact (h23 i j k).symm.trans (h12 i k j).symm; rfl])))
  have e6 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if k < j ∧ j < i then g i j k else 0) = S := by
    calc _ = ∑ i, ∑ k, ∑ j, if k < j ∧ j < i then g i j k else 0 :=
              sum_congr rfl (fun i _ => sum_comm)
      _ = ∑ k, ∑ i, ∑ j, if k < j ∧ j < i then g i j k else 0 := sum_comm
      _ = ∑ k, ∑ j, ∑ i, if k < j ∧ j < i then g i j k else 0 :=
            sum_congr rfl (fun k _ => sum_comm)
      _ = S := sum_congr rfl (fun k _ => sum_congr rfl (fun j _ =>
            sum_congr rfl (fun i _ => by
              split_ifs <;> [exact ((h12 i j k).symm.trans (h23 j i k).symm).trans (h12 j k i).symm; rfl])))
  rw [e2, e3, e4, e5, e6]; ring

lemma q4 {n : ℕ} (z : Fin n → ℝ) (η : Fin n → Fin n → ℝ)
    (hskew : ∀ i j, η j i = -η i j) :
    (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i < j ∧ j < k then (z i * η j k + z j * η k i + z k * η i j) ^ 2 else 0) +
    ∑ k : Fin n, (∑ i : Fin n, z i * η k i) ^ 2 =
    (∑ i : Fin n, z i ^ 2) *
      (∑ i : Fin n, ∑ j : Fin n, if i < j then η i j ^ 2 else 0) := by
  have hid := q1 z η hskew
  have h3 := q3
    (fun i j k => (z i * η j k + z j * η k i + z k * η i j) ^ 2)
    (fun i j k => by rw [hskew j k, hskew k i, hskew i j]; ring)
    (fun i j k => by rw [hskew k j, hskew j i, hskew i k]; ring)
    (fun i k => by rw [hskew k i, q0 hskew i]; ring)
  have h2 := q2 (fun i j => η i j ^ 2)
    (fun i j => by rw [hskew i j]; ring)
    (fun i => by rw [q0 hskew i]; ring)
  rw [h3, h2] at hid
  linarith

lemma q5 {n : ℕ} (x y z : Fin n → ℝ) (i j k : Fin n) :
    Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k] =
      z i * (x j * y k - x k * y j) +
      z j * (x k * y i - x i * y k) +
      z k * (x i * y j - x j * y i) := by
  simp [Matrix.det_fin_three]
  ring

/-- Indicator inequality for every threshold `t : ℝ`. -/
lemma q6 {n : ℕ} (x y z : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hz : z ⬝ᵥ z = 1) (hxz : x ⬝ᵥ z = 0) (hyz : y ⬝ᵥ z = 0) (hA : A.IsSymm) (t : ℝ) :
    (∑ i : Fin n, ∑ j : Fin n,
      if i < j then (if t ≤ A i j then (1 : ℝ) else 0) * (x i * y j - x j * y i) ^ 2 else 0) ≤
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i < j ∧ j < k then
        (if t ≤ max (A i j) (max (A i k) (A j k)) then (1 : ℝ) else 0) *
          (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2
      else 0 := by
  let ω : Fin n → Fin n → ℝ := fun i j => x i * y j - x j * y i
  let η : Fin n → Fin n → ℝ := fun i j => if A i j < t then ω i j else 0
  have hω_skew : ∀ i j, ω j i = -ω i j := fun i j => by simp only [ω]; ring
  have hη_skew : ∀ i j, η j i = -η i j := by
    intro i j
    have hsym : A j i = A i j := hA.apply i j
    simp only [η, hsym]
    split_ifs <;> [exact hω_skew i j; ring]
  have hz_sq : ∑ i : Fin n, z i ^ 2 = 1 := by
    simpa [dotProduct, sq] using hz
  have hω_orth : ∀ k : Fin n, ∑ i : Fin n, z i * ω k i = 0 := by
    intro k
    have h1 : ∀ i, z i * ω k i = x k * (y i * z i) - y k * (x i * z i) := fun i => by
      simp only [ω]; ring
    simp_rw [h1, sum_sub_distrib, ← mul_sum]
    have hx' : ∑ i, x i * z i = 0 := by simpa [dotProduct] using hxz
    have hy' : ∑ i, y i * z i = 0 := by simpa [dotProduct] using hyz
    rw [hx', hy']; ring
  -- Exact Cauchy-Binet identity from q4 on ω
  have htotal : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i < j ∧ j < k then (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then ω i j ^ 2 else 0 := by
    have h := q4 z ω hω_skew
    simp_rw [hω_orth, zero_pow (by norm_num : 2 ≠ 0), sum_const_zero, add_zero, hz_sq, one_mul] at h
    simpa [q5, ω] using h
  -- Complement bound from q4 on η
  have hcomp : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i < j ∧ j < k then
        (if max (A i j) (max (A i k) (A j k)) < t then
          (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0)
      else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, if i < j then (if A i j < t then ω i j ^ 2 else 0) else 0 := by
    have h := q4 z η hη_skew
    rw [hz_sq, one_mul] at h
    have hnn : 0 ≤ ∑ k : Fin n, (∑ i : Fin n, z i * η k i) ^ 2 :=
      sum_nonneg (fun k _ => sq_nonneg _)
    have hle1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then (z i * η j k + z j * η k i + z k * η i j) ^ 2 else 0) ≤
        ∑ i : Fin n, ∑ j : Fin n, if i < j then η i j ^ 2 else 0 := by linarith
    have hle2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then
          (if max (A i j) (max (A i k) (A j k)) < t then
            (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0)
        else 0) ≤
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i < j ∧ j < k then (z i * η j k + z j * η k i + z k * η i j) ^ 2 else 0 := by
      refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => sum_le_sum (fun k _ => ?_)))
      split_ifs with hord hmax
      · have hij : A i j < t := lt_of_le_of_lt (le_max_left _ _) hmax
        have hik : A i k < t := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hmax
        have hjk : A j k < t := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hmax
        have hki : A k i < t := by rw [hA.apply i k]; exact hik
        rw [q5]
        simp only [η, hij, hjk, hki, ↓reduceIte, ω]
        exact le_rfl
      · exact sq_nonneg _
      · exact le_rfl
    have hη_sq : (∑ i : Fin n, ∑ j : Fin n, if i < j then η i j ^ 2 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then (if A i j < t then ω i j ^ 2 else 0) else 0 := by
      refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
      simp only [η]
      split_ifs <;> ring
    linarith
  -- Subtract complement from total!
  have hLHS_split : (∑ i : Fin n, ∑ j : Fin n,
      if i < j then (if t ≤ A i j then (1 : ℝ) else 0) * ω i j ^ 2 else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i < j then (if A i j < t then ω i j ^ 2 else 0) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then ω i j ^ 2 else 0 := by
    simp_rw [← sum_add_distrib]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    split_ifs with h1 h2 h3 <;> try linarith
    all_goals ring
  have hRHS_split : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i < j ∧ j < k then
        (if t ≤ max (A i j) (max (A i k) (A j k)) then (1 : ℝ) else 0) *
          (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2
      else 0) +
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i < j ∧ j < k then
        (if max (A i j) (max (A i k) (A j k)) < t then
          (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0)
      else 0) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0 := by
    simp_rw [← sum_add_distrib]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => ?_)))
    split_ifs with h1 h2 h3 <;> try linarith
    all_goals ring
  linarith

/-- Layer-cake representation of a value `a` in a strictly increasing list `L` above `prev`. -/
noncomputable def q7 : List ℝ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | x :: xs, prev, a => (if x ≤ a then x - prev else 0) + q7 xs x a

lemma q8 {L : List ℝ} {prev a : ℝ}
    (hgt : ∀ x ∈ L, a < x) : q7 L prev a = 0 := by
  induction L generalizing prev with
  | nil => rfl
  | cons x xs ih =>
    simp only [q7]
    have hx : a < x := hgt x List.mem_cons_self
    rw [if_neg (not_le.mpr hx), zero_add]
    exact ih (fun y hy => hgt y (List.mem_cons_of_mem x hy))

lemma q9 {L : List ℝ} {prev a : ℝ}
    (hsort : L.Pairwise (· < ·)) (hmem : a ∈ L) :
    q7 L prev a = a - prev := by
  induction L generalizing prev with
  | nil => simp at hmem
  | cons x xs ih =>
    rw [List.pairwise_cons] at hsort
    simp only [q7]
    rcases List.mem_cons.mp hmem with rfl | hxs
    · rw [if_pos le_rfl, q8 hsort.1, add_zero]
    · have hxa : x < a := hsort.1 a hxs
      rw [if_pos hxa.le, ih hsort.2 hxs]
      ring

lemma main_proof :
    ∀ (n : ℕ) (hn : 3 ≤ n) (x y z : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      x ⬝ᵥ x = 1 → y ⬝ᵥ y = 1 → z ⬝ᵥ z = 1 → x ⬝ᵥ y = 0 → x ⬝ᵥ z = 0 → y ⬝ᵥ z = 0 →
      A.IsSymm → (∀ i j, 0 < A i j) →
      ∑ i, ∑ j, (if i < j then A i j * (x i * y j - x j * y i) ^ 2 else 0) ≤
        ∑ i, ∑ j, ∑ k, (if i < j ∧ j < k then
          max (A i j) (max (A i k) (A j k)) *
            (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2 else 0) := by
  intro n _ x y z A _ _ hz _ hxz hyz hA hApos
  let vals : Finset ℝ := univ.image (fun p : Fin n × Fin n => A p.1 p.2)
  let L : List ℝ := vals.sort (· ≤ ·)
  have hmem_L : ∀ i j : Fin n, A i j ∈ L := fun i j =>
    (mem_sort (· ≤ ·)).mpr (mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩)
  have hmem_max : ∀ i j k : Fin n, max (A i j) (max (A i k) (A j k)) ∈ L := by
    intro i j k
    rcases le_total (A i k) (A j k) with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total (A i j) (A j k) with h2 | h2
      · rw [max_eq_right h2]; exact hmem_L j k
      · rw [max_eq_left h2]; exact hmem_L i j
    · rw [max_eq_left h1]
      rcases le_total (A i j) (A i k) with h2 | h2
      · rw [max_eq_right h2]; exact hmem_L i k
      · rw [max_eq_left h2]; exact hmem_L i j
  have hL_sort_le : L.Pairwise (· ≤ ·) := pairwise_sort vals (· ≤ ·)
  have hL_nodup : L.Nodup := vals.sort_nodup (· ≤ ·)
  have hL_lt : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hL_sort_le ⊢
    intro i j hi hj hij
    have hle := hL_sort_le i j hi hj hij
    have hne : L[i] ≠ L[j] := fun h => by
      have := (List.nodup_iff_injective_getElem.mp hL_nodup) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
      simp only [Fin.mk.injEq] at this; omega
    exact lt_of_le_of_ne hle hne
  have hL_pos : ∀ t ∈ L, 0 ≤ t := by
    intro t ht
    obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp ((mem_sort (· ≤ ·)).mp ht)
    exact (hApos i j).le
  -- Prove weighted inequality for any q7 L prev with prev ≤ all elements of L
  have hlayer_ineq : ∀ (M : List ℝ) (prev : ℝ),
      M.Pairwise (· < ·) → (∀ t ∈ M, prev ≤ t) →
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then q7 M prev (A i j) * (x i * y j - x j * y i) ^ 2 else 0) ≤
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        if i < j ∧ j < k then
          q7 M prev (max (A i j) (max (A i k) (A j k))) *
            (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2
        else 0 := by
    intro M
    induction M with
    | nil => intro prev _ _; simp [q7]
    | cons t ts ih =>
      intro prev hsort hprev
      rw [List.pairwise_cons] at hsort
      have ht_ge : 0 ≤ t - prev := sub_nonneg.mpr (hprev t List.mem_cons_self)
      have hstep := q6 x y z A hz hxz hyz hA t
      have hstep_mul := mul_le_mul_of_nonneg_left hstep ht_ge
      have htail := ih t hsort.2 (fun u hu => (hsort.1 u hu).le)
      have hLHS_eq :
          (∑ i : Fin n, ∑ j : Fin n,
            if i < j then q7 (t :: ts) prev (A i j) * (x i * y j - x j * y i) ^ 2 else 0) =
          (t - prev) * (∑ i : Fin n, ∑ j : Fin n,
            if i < j then (if t ≤ A i j then (1 : ℝ) else 0) * (x i * y j - x j * y i) ^ 2 else 0) +
          (∑ i : Fin n, ∑ j : Fin n,
            if i < j then q7 ts t (A i j) * (x i * y j - x j * y i) ^ 2 else 0) := by
        simp_rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
        simp only [q7]
        split_ifs <;> ring
      have hRHS_eq :
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            if i < j ∧ j < k then
              q7 (t :: ts) prev (max (A i j) (max (A i k) (A j k))) *
                (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2
            else 0) =
          (t - prev) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            if i < j ∧ j < k then
              (if t ≤ max (A i j) (max (A i k) (A j k)) then (1 : ℝ) else 0) *
                (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2
            else 0) +
          (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            if i < j ∧ j < k then
              q7 ts t (max (A i j) (max (A i k) (A j k))) *
                (Matrix.det !![x i, x j, x k; y i, y j, y k; z i, z j, z k]) ^ 2
            else 0) := by
        simp_rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => ?_)))
        simp only [q7]
        split_ifs <;> ring
      rw [hLHS_eq, hRHS_eq]
      exact add_le_add hstep_mul htail
  have hres := hlayer_ineq L 0 hL_lt hL_pos
  have hL_rew1 : ∀ i j : Fin n, q7 L 0 (A i j) = A i j := fun i j => by
    rw [q9 hL_lt (hmem_L i j), sub_zero]
  have hL_rew2 : ∀ i j k : Fin n,
      q7 L 0 (max (A i j) (max (A i k) (A j k))) = max (A i j) (max (A i k) (A j k)) :=
    fun i j k => by rw [q9 hL_lt (hmem_max i j k), sub_zero]
  simpa only [hL_rew1, hL_rew2] using hres

end OMA.P_mo_469781

theorem OMA.solution : type_of% @OMA.S_mo_469781.main :=
  OMA.P_mo_469781.main_proof
