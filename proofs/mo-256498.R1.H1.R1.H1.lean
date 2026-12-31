import OMAReductions.R_mo_256498_R1_H1_R1

-- Step mo-256498.R1.H1.R1.H1: hypothesis H1 of reduction mo-256498.R1.H1.R1
-- Credit: @Zauberio

namespace OkadaTSPP

open OMA.S_mo_256498 Polynomial Matrix Finset

-- ============================================================================
-- Module 1: q-Binomial Identities and Okada Matrix Factorization
-- ============================================================================

noncomputable def qBinom : ℕ → ℕ → ℤ[X] :=
  Nat.rec (motive := fun _ => ℕ → ℤ[X]) (fun j => if j = 0 then 1 else 0)
    (fun _ p j => Nat.casesOn j 1 (fun k => X ^ (k + 1) * p (k + 1) + p k))

lemma qBinom_zero (j : ℕ) : qBinom 0 j = if j = 0 then 1 else 0 := rfl

lemma qBinom_succ_zero (m : ℕ) : qBinom (m + 1) 0 = 1 := rfl

lemma qBinom_succ_succ (m k : ℕ) :
    qBinom (m + 1) (k + 1) = X ^ (k + 1) * qBinom m (k + 1) + qBinom m k := rfl

lemma qBinom_zero_right (m : ℕ) : qBinom m 0 = 1 := by
  cases m <;> rfl

lemma qBinom_eq_zero_of_lt : ∀ {m j : ℕ}, m < j → qBinom m j = 0
  | 0, j, h => by simp [qBinom_zero, Nat.ne_of_gt h]
  | m + 1, 0, h => by omega
  | m + 1, k + 1, h => by
    rw [qBinom_succ_succ, qBinom_eq_zero_of_lt (by omega), qBinom_eq_zero_of_lt (by omega)]
    ring

lemma qBinom_self : ∀ m : ℕ, qBinom m m = 1
  | 0 => rfl
  | m + 1 => by
    rw [qBinom_succ_succ, qBinom_eq_zero_of_lt (by omega), qBinom_self m]
    ring

lemma qBinom_succ_alt : ∀ (m k : ℕ), k ≤ m →
    qBinom (m + 1) (k + 1) = qBinom m (k + 1) + X ^ (m - k) * qBinom m k
  | 0, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp [qBinom_succ_succ, qBinom_zero]
  | m + 1, 0, _ => by
    have ih := qBinom_succ_alt m 0 (Nat.zero_le m)
    rw [qBinom_zero_right] at ih
    simp only [Nat.sub_zero, mul_one] at ih
    calc
      qBinom (m + 1 + 1) (0 + 1)
          = X ^ (0 + 1) * qBinom (m + 1) (0 + 1) + qBinom (m + 1) 0 := qBinom_succ_succ (m + 1) 0
      _ = X * (qBinom m 1 + X ^ m) + 1 := by rw [ih, qBinom_zero_right]; simp
      _ = (X ^ 1 * qBinom m 1 + qBinom m 0) + X ^ (m + 1) * qBinom (m + 1) 0 := by
            rw [qBinom_zero_right, qBinom_zero_right]; ring
      _ = qBinom (m + 1) (0 + 1) + X ^ (m + 1 - 0) * qBinom (m + 1) 0 := by
            rw [← qBinom_succ_succ m 0, Nat.sub_zero]
  | m + 1, k + 1, hk => by
    by_cases hkm : k = m
    · subst hkm
      rw [qBinom_self, qBinom_eq_zero_of_lt (by omega), qBinom_self]
      simp
    · have hlt : k + 1 ≤ m := by omega
      have ih1 := qBinom_succ_alt m (k + 1) hlt
      have ih2 := qBinom_succ_alt m k (by omega)
      have hsub : m + 1 - (k + 1) = m - k := by omega
      rw [hsub]
      calc
        qBinom (m + 1 + 1) (k + 1 + 1)
            = X ^ (k + 2) * qBinom (m + 1) (k + 2) + qBinom (m + 1) (k + 1) :=
              qBinom_succ_succ (m + 1) (k + 1)
        _ = X ^ (k + 2) * (qBinom m (k + 2) + X ^ (m - (k + 1)) * qBinom m (k + 1)) +
              (qBinom m (k + 1) + X ^ (m - k) * qBinom m k) := by rw [ih1, ih2]
        _ = X ^ (k + 2) * qBinom m (k + 2) +
              (X ^ (k + 2) * X ^ (m - (k + 1))) * qBinom m (k + 1) +
              qBinom m (k + 1) + X ^ (m - k) * qBinom m k := by ring
        _ = X ^ (k + 2) * qBinom m (k + 2) +
              (X ^ (m - k) * X ^ (k + 1)) * qBinom m (k + 1) +
              qBinom m (k + 1) + X ^ (m - k) * qBinom m k := by
              rw [← pow_add, ← pow_add,
                show (k + 2) + (m - (k + 1)) = (m - k) + (k + 1) by omega]
        _ = (X ^ (k + 2) * qBinom m (k + 2) + qBinom m (k + 1)) +
              X ^ (m - k) * (X ^ (k + 1) * qBinom m (k + 1) + qBinom m k) := by ring
        _ = qBinom (m + 1) (k + 2) + X ^ (m - k) * qBinom (m + 1) (k + 1) := by
              rw [qBinom_succ_succ m (k + 1), qBinom_succ_succ m k]

lemma qBinom_symm : ∀ {m k : ℕ}, k ≤ m → qBinom m (m - k) = qBinom m k
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this; rfl
  | m + 1, 0, _ => by simp [qBinom_self, qBinom_zero_right]
  | m + 1, k + 1, hk => by
    by_cases hkm : k = m
    · subst hkm; simp [qBinom_self, qBinom_zero_right]
    · have hklt : k < m := by omega
      have h1 : m + 1 - (k + 1) = (m - 1 - k) + 1 := by omega
      rw [h1, qBinom_succ_alt m (m - 1 - k) (by omega), qBinom_succ_succ]
      have h2 : (m - 1 - k) + 1 = m - k := by omega
      have h3 : m - (m - 1 - k) = k + 1 := by omega
      have h4 : m - 1 - k = m - (k + 1) := by omega
      rw [h2, h3, h4, qBinom_symm (by omega : k ≤ m), qBinom_symm (by omega : k + 1 ≤ m)]
      ring

lemma q_hockey_stick (k : ℕ) : ∀ j : ℕ,
    ∑ r ∈ Finset.range j, X ^ (r + 1) * qBinom r k = X ^ (k + 1) * qBinom j (k + 1)
  | 0 => by simp [qBinom_zero]
  | j + 1 => by
    rw [Finset.sum_range_succ, q_hockey_stick k j]
    by_cases hkj : k ≤ j
    · rw [qBinom_succ_alt j k hkj]
      calc
        X ^ (k + 1) * qBinom j (k + 1) + X ^ (j + 1) * qBinom j k
            = X ^ (k + 1) * qBinom j (k + 1) + (X ^ (k + 1) * X ^ (j - k)) * qBinom j k := by
              rw [← pow_add, show (k + 1) + (j - k) = j + 1 by omega]
        _ = X ^ (k + 1) * (qBinom j (k + 1) + X ^ (j - k) * qBinom j k) := by ring
    · rw [qBinom_eq_zero_of_lt (by omega : j < k),
        qBinom_eq_zero_of_lt (by omega : j < k + 1),
        qBinom_eq_zero_of_lt (by omega : j + 1 < k + 1)]
      ring

lemma q_vandermonde_aux : ∀ (i j r : ℕ),
    ∑ k ∈ Finset.range (r + 1), X ^ ((r - k) * (i - k)) * qBinom i k * qBinom j (r - k) =
      qBinom (i + j) r
  | 0, j, r => by
    rw [Finset.sum_eq_single 0]
    · simp [qBinom_zero]
    · intro k _ hk
      simp [qBinom_zero, hk]
    · simp
  | i + 1, j, 0 => by
    simp [qBinom_zero_right]
  | i + 1, j, r + 1 => by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, qBinom_zero_right, mul_one]
    have hsplit :
        ∑ k ∈ Finset.range (r + 1),
          X ^ ((r + 1 - (k + 1)) * (i + 1 - (k + 1))) * qBinom (i + 1) (k + 1) *
            qBinom j (r + 1 - (k + 1))
        = (∑ k ∈ Finset.range (r + 1),
            X ^ ((r - k) * (i - k) + (k + 1)) * qBinom i (k + 1) * qBinom j (r - k)) +
          (∑ k ∈ Finset.range (r + 1),
            X ^ ((r - k) * (i - k)) * qBinom i k * qBinom j (r - k)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Nat.add_sub_add_right, qBinom_succ_succ]
      rw [pow_add]
      ring
    rw [hsplit, q_vandermonde_aux i j r]
    have hfirst :
        (∑ k ∈ Finset.range (r + 1),
          X ^ ((r - k) * (i - k) + (k + 1)) * qBinom i (k + 1) * qBinom j (r - k)) +
          X ^ ((r + 1) * (i + 1)) * qBinom j (r + 1)
        = X ^ (r + 1) * ∑ k ∈ Finset.range (r + 2),
            X ^ ((r + 1 - k) * (i - k)) * qBinom i k * qBinom j (r + 1 - k) := by
      have hsucc :
          ∑ k ∈ Finset.range (r + 2),
              X ^ ((r + 1 - k) * (i - k)) * qBinom i k * qBinom j (r + 1 - k)
          = (∑ k ∈ Finset.range (r + 1),
              X ^ ((r - k) * (i - (k + 1))) * qBinom i (k + 1) * qBinom j (r - k)) +
            X ^ ((r + 1) * i) * qBinom j (r + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, qBinom_zero_right, mul_one, Nat.add_sub_add_right]
      rw [hsucc]
      conv_rhs => rw [mul_add, Finset.mul_sum]
      apply congrArg₂ (· + ·)
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hki : k + 1 ≤ i
        · have hexp : (r - k) * (i - k) + (k + 1) = (r + 1) + (r - k) * (i - (k + 1)) := by
            have h1 : i - k = (i - (k + 1)) + 1 := by omega
            rw [h1, mul_add, mul_one]
            omega
          rw [hexp, pow_add]
          ring
        · rw [qBinom_eq_zero_of_lt (by omega : i < k + 1)]
          ring
      · have hexp : (r + 1) * (i + 1) = (r + 1) + (r + 1) * i := by ring
        rw [hexp, pow_add]
        ring
    have hgoal :
        (∑ k ∈ Finset.range (r + 1),
            X ^ ((r - k) * (i - k) + (k + 1)) * qBinom i (k + 1) * qBinom j (r - k)) +
          qBinom (i + j) r + X ^ ((r + 1) * (i + 1)) * qBinom j (r + 1)
        = X ^ (r + 1) * qBinom (i + j) (r + 1) + qBinom (i + j) r := by
      have hih := q_vandermonde_aux i j (r + 1)
      rw [hih] at hfirst
      rw [add_right_comm, hfirst]
    have hij : i + 1 + j = (i + j) + 1 := by omega
    rw [hgoal, hij, qBinom_succ_succ]

lemma q_vandermonde_shift (i j : ℕ) :
    ∑ k ∈ Finset.range (i + 1), X ^ (k * (k + 1)) * qBinom i k * qBinom (j + 1) (k + 1) =
      qBinom (i + j + 1) (i + 1) := by
  have h := q_vandermonde_aux i (j + 1) (i + 1)
  rw [Finset.sum_range_succ] at h
  rw [qBinom_eq_zero_of_lt (by omega : i < i + 1)] at h
  simp only [mul_zero, zero_mul, add_zero] at h
  rw [show i + (j + 1) = i + j + 1 by omega] at h
  rw [← h]
  refine Finset.sum_bij (fun k _ => i - k) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  · intro a ha b hb hab
    have := Finset.mem_range.mp ha
    have := Finset.mem_range.mp hb
    omega
  · intro b hb
    have hbi : b ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    exact ⟨i - b, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [qBinom_symm hki]
    have h1 : i + 1 - (i - k) = k + 1 := by omega
    have h2 : i - (i - k) = k := by omega
    rw [h1, h2, mul_comm (k + 1) k]

noncomputable def Bval (k j : ℕ) : ℤ[X] :=
  X ^ (j + 1 + k * (k + 1) / 2) * qBinom j k

lemma Bval_eq_zero_of_lt {k j : ℕ} (h : j < k) : Bval k j = 0 := by
  simp [Bval, qBinom_eq_zero_of_lt h]

lemma Bval_add_succ (k j : ℕ) :
    Bval k j + Bval (k + 1) j = X ^ (j + 1 + k * (k + 1) / 2) * qBinom (j + 1) (k + 1) := by
  simp only [Bval, qBinom_succ_succ]
  have htri : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + (k + 1) := by
    have : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    omega
  rw [htri]
  have hexp : j + 1 + (k * (k + 1) / 2 + (k + 1)) = (j + 1 + k * (k + 1) / 2) + (k + 1) := by omega
  rw [hexp, pow_add]
  ring

lemma sum_Bval_mul_Bval_add_succ (i j n : ℕ) (hi : i < n) :
    ∑ k : Fin n, Bval k.val i * (Bval k.val j + Bval (k.val + 1) j) =
      X ^ (i + j + 2) * qBinom (i + j + 1) (i + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => Bval k i * (Bval k j + Bval (k + 1) j)) n]
  have hsub : Finset.range (i + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
  rw [← Finset.sum_subset hsub]
  · rw [← q_vandermonde_shift i j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Bval_add_succ]
    simp only [Bval]
    have h2 : k * (k + 1) / 2 + k * (k + 1) / 2 = k * (k + 1) := by
      have heven : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
      omega
    calc
      X ^ (i + 1 + k * (k + 1) / 2) * qBinom i k *
          (X ^ (j + 1 + k * (k + 1) / 2) * qBinom (j + 1) (k + 1))
          = (X ^ (i + 1 + k * (k + 1) / 2) * X ^ (j + 1 + k * (k + 1) / 2)) *
              qBinom i k * qBinom (j + 1) (k + 1) := by ring
      _ = X ^ (i + j + 2) * X ^ (k * (k + 1)) * qBinom i k * qBinom (j + 1) (k + 1) := by
            rw [← pow_add, ← pow_add]
            congr 3
            omega
      _ = X ^ (i + j + 2) * (X ^ (k * (k + 1)) * qBinom i k * qBinom (j + 1) (k + 1)) := by ring
  · intro k _ hk
    have hki : i < k := by
      simp only [Finset.mem_range] at hk
      omega
    simp [Bval_eq_zero_of_lt hki]

noncomputable def Bmat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] :=
  Matrix.of fun k j => Bval k.val j.val

noncomputable def Lmat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] :=
  Matrix.of fun i j => (if i = j then 1 else 0) - (if i.val = j.val + 1 then 1 else 0)

noncomputable def Tmat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] :=
  Matrix.of fun i j => if i = j then 1 else if i < j then -(X ^ (j.val + 1)) else 0

def Umat {R : Type*} [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i < j then 2 else if i = j then 1 else 0

def onesMat {R : Type*} [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun _ _ => 1

noncomputable def Amat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] :=
  Matrix.of fun i j =>
    X ^ (i.val + j.val + 1) * (qBinom (i.val + j.val) i.val + X * qBinom (i.val + j.val + 1) (i.val + 1)) +
    (if i = j then 1 + X ^ (i.val + 1) else 0) - (if i.val = j.val + 1 then 1 else 0)

def quadMat {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  1 + ((2 : R) • onesMat n) * M + (Umat n)ᵀ * Mᵀ * Umat n * M

lemma det_Lmat (n : ℕ) : (Lmat n).det = 1 := by
  have hlt : (Lmat n).BlockTriangular OrderDual.toDual := by
    intro i j hij
    simp only [OrderDual.toDual_lt_toDual] at hij
    simp only [Lmat, Matrix.of_apply]
    have h1 : i ≠ j := ne_of_lt hij
    have h2 : i.val ≠ j.val + 1 := by have : i.val < j.val := hij; omega
    rw [if_neg h1, if_neg h2, sub_zero]
  rw [Matrix.det_of_isLowerTriangular (Lmat n) hlt]
  simp [Lmat]

lemma det_Tmat (n : ℕ) : (Tmat n).det = 1 := by
  have hut : (Tmat n).BlockTriangular id := by
    intro i j hij
    simp only [id_eq] at hij
    simp only [Tmat, Matrix.of_apply]
    rw [if_neg (ne_of_gt hij), if_neg (not_lt.mpr (le_of_lt hij))]
  rw [Matrix.det_of_isUpperTriangular hut]
  simp [Tmat]

lemma det_Umat {R : Type*} [CommRing R] (n : ℕ) : (Umat (R := R) n).det = 1 := by
  have hut : (Umat (R := R) n).BlockTriangular id := by
    intro i j hij
    simp only [id_eq] at hij
    simp only [Umat, Matrix.of_apply]
    rw [if_neg (not_lt.mpr (le_of_lt hij)), if_neg (ne_of_gt hij)]
  rw [Matrix.det_of_isUpperTriangular hut]
  simp [Umat]

lemma Bmat_mul_Tmat (n : ℕ) (k j : Fin n) :
    (Bmat n * Tmat n) k j = Bval k.val j.val - Bval (k.val + 1) j.val := by
  rw [Matrix.mul_apply]
  have hsplit :
      ∑ r : Fin n, Bmat n k r * Tmat n r j =
        Bval k.val j.val - X ^ (j.val + 1) * ∑ r ∈ Finset.range j.val, Bval k.val r := by
    have hrew : ∑ r : Fin n, Bmat n k r * Tmat n r j =
        ∑ r : Fin n, Bval k.val r.val *
          (if r.val = j.val then (1 : ℤ[X]) else if r.val < j.val then -(X ^ (j.val + 1)) else 0) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Bmat, Tmat, Matrix.of_apply, Fin.ext_iff, Fin.lt_def]
    rw [hrew, Fin.sum_univ_eq_sum_range (fun r => Bval k.val r *
      (if r = j.val then (1 : ℤ[X]) else if r < j.val then -(X ^ (j.val + 1)) else 0)) n]
    have h1 :
        ∑ r ∈ Finset.range n, Bval k.val r *
          (if r = j.val then (1 : ℤ[X]) else if r < j.val then -(X ^ (j.val + 1)) else 0)
        = Bval k.val j.val +
          ∑ r ∈ Finset.range j.val, Bval k.val r * (-(X ^ (j.val + 1))) := by
      have hsub : Finset.range (j.val + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_range_succ, add_comm]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun r hr => ?_
          have hrj : r < j.val := Finset.mem_range.mp hr
          rw [if_neg (ne_of_lt hrj), if_pos hrj]
      · intro r _ hr
        have hrj : j.val < r := by
          simp only [Finset.mem_range] at hr
          omega
        rw [if_neg (ne_of_gt hrj), if_neg (not_lt.mpr (le_of_lt hrj)), mul_zero]
    rw [h1, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  rw [hsplit]
  congr 1
  simp only [Bval]
  have hpull :
      ∑ r ∈ Finset.range j.val, X ^ (r + 1 + k.val * (k.val + 1) / 2) * qBinom r k.val =
        X ^ (k.val * (k.val + 1) / 2) * ∑ r ∈ Finset.range j.val, X ^ (r + 1) * qBinom r k.val := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pow_add]
    ring
  rw [hpull, q_hockey_stick]
  have htri : (k.val + 1) * (k.val + 2) / 2 = k.val * (k.val + 1) / 2 + (k.val + 1) := by
    have : (k.val + 1) * (k.val + 2) = k.val * (k.val + 1) + 2 * (k.val + 1) := by ring
    omega
  rw [htri]
  calc
    X ^ (j.val + 1) * (X ^ (k.val * (k.val + 1) / 2) * (X ^ (k.val + 1) * qBinom j.val (k.val + 1)))
        = (X ^ (j.val + 1) * X ^ (k.val * (k.val + 1) / 2) * X ^ (k.val + 1)) *
            qBinom j.val (k.val + 1) := by ring
    _ = X ^ (j.val + 1 + (k.val * (k.val + 1) / 2 + (k.val + 1))) *
            qBinom j.val (k.val + 1) := by
          rw [← pow_add, ← pow_add]
          congr 2
          omega

lemma sum_Bval_diff_ico (j : ℕ) : ∀ (n k : ℕ), k ≤ n →
    ∑ r ∈ Finset.Ico k n, (Bval r j - Bval (r + 1) j) = Bval k j - Bval n j
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this; simp
  | m + 1, k, hk => by
    by_cases hkm : k = m + 1
    · subst hkm; simp
    · rw [Finset.sum_Ico_succ_top (by omega : k ≤ m), sum_Bval_diff_ico j m k (by omega)]
      ring

lemma sum_Bval_diff_tail (k j n : ℕ) (hk : k ≤ n) (hj : j < n) :
    ∑ r ∈ Finset.Ico k n, (Bval r j - Bval (r + 1) j) = Bval k j := by
  rw [sum_Bval_diff_ico j n k hk, Bval_eq_zero_of_lt hj, sub_zero]

lemma Umat_mul_Bmat_mul_Tmat (n : ℕ) (k j : Fin n) :
    (Umat (R := ℤ[X]) n * (Bmat n * Tmat n)) k j = Bval k.val j.val + Bval (k.val + 1) j.val := by
  rw [Matrix.mul_apply]
  have h1 :
      ∑ r : Fin n, Umat (R := ℤ[X]) n k r * (Bmat n * Tmat n) r j =
        ∑ r ∈ Finset.range n,
          (if k.val < r then (2 : ℤ[X]) else if k.val = r then 1 else 0) *
            (Bval r j.val - Bval (r + 1) j.val) := by
    have hrew :
        ∑ r : Fin n, Umat (R := ℤ[X]) n k r * (Bmat n * Tmat n) r j =
          ∑ r : Fin n, (if k.val < r.val then (2 : ℤ[X]) else if k.val = r.val then 1 else 0) *
            (Bval r.val j.val - Bval (r.val + 1) j.val) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Bmat_mul_Tmat]
      simp only [Umat, Matrix.of_apply, Fin.lt_def, Fin.ext_iff]
    rw [hrew, Fin.sum_univ_eq_sum_range (fun r =>
      (if k.val < r then (2 : ℤ[X]) else if k.val = r then 1 else 0) *
        (Bval r j.val - Bval (r + 1) j.val)) n]
  rw [h1]
  have h2 :
      ∑ r ∈ Finset.range n,
        (if k.val < r then (2 : ℤ[X]) else if k.val = r then 1 else 0) *
          (Bval r j.val - Bval (r + 1) j.val)
      = (Bval k.val j.val - Bval (k.val + 1) j.val) +
        2 * ∑ r ∈ Finset.Ico (k.val + 1) n, (Bval r j.val - Bval (r + 1) j.val) := by
    have hpart : Finset.range n = Finset.range (k.val + 1) ∪ Finset.Ico (k.val + 1) n := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (k.val + 1)) (Finset.Ico (k.val + 1) n) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_range, Finset.mem_Ico] at hr1 hr2
      omega
    rw [hpart, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_eq_single k.val]
      · simp
      · intro r hr hrk
        have hlt : r < k.val := by
          have := Finset.mem_range.mp hr; omega
        rw [if_neg (not_lt.mpr (le_of_lt hlt)), if_neg (ne_of_gt hlt), zero_mul]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k.val)) hnot
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hkr : k.val < r := by
        have := (Finset.mem_Ico.mp hr).1; omega
      rw [if_pos hkr]
  rw [h2, sum_Bval_diff_tail (k.val + 1) j.val n k.isLt j.isLt]
  ring

lemma Lmat_mul_UmatT (n : ℕ) (i k : Fin n) :
    (Lmat n * (Umat (R := ℤ[X]) n)ᵀ) i k =
      (if i = k then 1 else 0) + (if i.val = k.val + 1 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [Lmat, Umat, Matrix.transpose_apply, Matrix.of_apply]
  have h1 :
      ∑ r : Fin n, ((if i = r then (1 : ℤ[X]) else 0) - (if i.val = r.val + 1 then 1 else 0)) *
          (if k < r then 2 else if k = r then 1 else 0)
      = (if k < i then (2 : ℤ[X]) else if k = i then 1 else 0) -
        (if hi : 0 < i.val then
          (if k.val < i.val - 1 then 2 else if k.val = i.val - 1 then 1 else 0) else 0) := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; rw [if_neg (Ne.symm hri), zero_mul]
      · simp
    · by_cases hi : 0 < i.val
      · let i' : Fin n := ⟨i.val - 1, by omega⟩
        rw [dif_pos hi, Finset.sum_eq_single i']
        · have heq : i.val = i'.val + 1 := by dsimp only [i']; omega
          rw [if_pos heq, one_mul]
          dsimp only [i']
          simp only [Fin.lt_def, Fin.ext_iff]
        · intro r _ hri'
          have hne : i.val ≠ r.val + 1 := by
            intro h; apply hri'; apply Fin.ext; dsimp only [i']; omega
          rw [if_neg hne, zero_mul]
        · simp
      · rw [dif_neg hi]
        apply Finset.sum_eq_zero
        intro r _
        rw [if_neg (by omega), zero_mul]
  rw [h1]
  by_cases hi : 0 < i.val
  · rw [dif_pos hi]
    simp only [Fin.lt_def, Fin.ext_iff]
    split_ifs <;> first | omega | ring
  · rw [dif_neg hi]
    simp only [Fin.lt_def, Fin.ext_iff]
    split_ifs <;> first | omega | ring

lemma Lmat_mul_Tmat (n : ℕ) (i j : Fin n) :
    (Lmat n * Tmat n) i j =
      if i.val = 0 then (if j.val = 0 then 1 else -(X ^ (j.val + 1)))
      else (if i = j then 1 + X ^ (i.val + 1) else 0) - (if i.val = j.val + 1 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp only [Lmat, Tmat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 :
      ∑ r : Fin n, (if i = r then (1 : ℤ[X]) else 0) *
          (if r = j then 1 else if r < j then -(X ^ (j.val + 1)) else 0)
      = if i = j then 1 else if i < j then -(X ^ (j.val + 1)) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hri; rw [if_neg (Ne.symm hri), zero_mul]
    · simp
  rw [h1]
  by_cases hi0 : i.val = 0
  · rw [if_pos hi0]
    have h2 :
        ∑ r : Fin n, (if i.val = r.val + 1 then (1 : ℤ[X]) else 0) *
            (if r = j then 1 else if r < j then -(X ^ (j.val + 1)) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      rw [if_neg (by omega), zero_mul]
    rw [h2, sub_zero]
    simp only [Fin.ext_iff, Fin.lt_def, hi0]
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · rw [if_neg (by omega), if_pos (by omega), if_neg hj0]
  · rw [if_neg hi0]
    let i' : Fin n := ⟨i.val - 1, by omega⟩
    have h2 :
        ∑ r : Fin n, (if i.val = r.val + 1 then (1 : ℤ[X]) else 0) *
            (if r = j then 1 else if r < j then -(X ^ (j.val + 1)) else 0)
        = if i' = j then 1 else if i' < j then -(X ^ (j.val + 1)) else 0 := by
      rw [Finset.sum_eq_single i']
      · have heq : i.val = i'.val + 1 := by dsimp only [i']; omega
        rw [if_pos heq, one_mul]
      · intro r _ hri'
        have hne : i.val ≠ r.val + 1 := by
          intro h; apply hri'; apply Fin.ext; dsimp only [i']; omega
        rw [if_neg hne, zero_mul]
      · simp
    rw [h2]
    dsimp only [i']
    simp only [Fin.ext_iff, Fin.lt_def]
    by_cases hij : i.val = j.val
    · have hne1 : ¬ i.val - 1 = j.val := by omega
      have hlt1 : i.val - 1 < j.val := by omega
      have hne2 : ¬ i.val = j.val + 1 := by omega
      simp only [if_pos hij, if_neg hne1, if_pos hlt1, if_neg hne2]
      rw [hij]; ring
    · by_cases hlt : i.val < j.val
      · have hne1 : ¬ i.val - 1 = j.val := by omega
        have hlt1 : i.val - 1 < j.val := by omega
        have hne2 : ¬ i.val = j.val + 1 := by omega
        simp only [if_neg hij, if_pos hlt, if_neg hne1, if_pos hlt1, if_neg hne2]
        ring
      · by_cases hsub : i.val = j.val + 1
        · have heq1 : i.val - 1 = j.val := by omega
          simp only [if_neg hij, if_neg hlt, if_pos heq1, if_pos hsub, zero_sub]
        · have hne1 : ¬ i.val - 1 = j.val := by omega
          have hlt1 : ¬ i.val - 1 < j.val := by omega
          simp only [if_neg hij, if_neg hlt, if_neg hne1, if_neg hlt1, if_neg hsub, sub_zero]

lemma Lmat_mul_ones_mul_Bmat_mul_Tmat (n : ℕ) (i j : Fin n) :
    (Lmat n * ((2 : ℤ[X]) • onesMat (R := ℤ[X]) n) * (Bmat n * Tmat n)) i j =
      if i.val = 0 then 2 * X ^ (j.val + 1) else 0 := by
  have hLO : ∀ r : Fin n, (Lmat n * ((2 : ℤ[X]) • onesMat (R := ℤ[X]) n)) i r =
      if i.val = 0 then 2 else 0 := by
    intro r
    rw [Matrix.mul_apply]
    simp only [Lmat, onesMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin n, (if i = k then (1 : ℤ[X]) else 0) * 2 = 2 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; rw [if_neg (Ne.symm hki), zero_mul]
      · simp
    rw [h1]
    by_cases hi0 : i.val = 0
    · rw [if_pos hi0]
      have h2 : ∑ k : Fin n, (if i.val = k.val + 1 then (1 : ℤ[X]) else 0) * 2 = 0 := by
        apply Finset.sum_eq_zero; intro k _; rw [if_neg (by omega), zero_mul]
      rw [h2, sub_zero]
    · rw [if_neg hi0]
      let i' : Fin n := ⟨i.val - 1, by omega⟩
      have h2 : ∑ k : Fin n, (if i.val = k.val + 1 then (1 : ℤ[X]) else 0) * 2 = 2 := by
        rw [Finset.sum_eq_single i']
        · have heq : i.val = i'.val + 1 := by dsimp only [i']; omega
          rw [if_pos heq, one_mul]
        · intro k _ hki'
          have hne : i.val ≠ k.val + 1 := by
            intro h; apply hki'; apply Fin.ext; dsimp only [i']; omega
          rw [if_neg hne, zero_mul]
        · simp
      rw [h2, sub_self]
  rw [Matrix.mul_apply]
  by_cases hi0 : i.val = 0
  · rw [if_pos hi0]
    have hsum :
        ∑ r : Fin n, (Lmat n * ((2 : ℤ[X]) • onesMat (R := ℤ[X]) n)) i r * (Bmat n * Tmat n) r j =
          2 * ∑ r ∈ Finset.Ico 0 n, (Bval r j.val - Bval (r + 1) j.val) := by
      rw [Finset.mul_sum, Nat.Ico_zero_eq_range,
        ← Fin.sum_univ_eq_sum_range (fun r => 2 * (Bval r j.val - Bval (r + 1) j.val)) n]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hLO r, if_pos hi0, Bmat_mul_Tmat]
    rw [hsum, sum_Bval_diff_tail 0 j.val n (Nat.zero_le n) j.isLt]
    simp [Bval, qBinom_zero_right]
  · rw [if_neg hi0]
    apply Finset.sum_eq_zero
    intro r _
    rw [hLO r, if_neg hi0, zero_mul]

lemma Lmat_mul_quadMat_mul_Tmat (n : ℕ) :
    Lmat n * quadMat (Bmat n) * Tmat n = Amat n := by
  ext i j
  have hexpand :
      Lmat n * quadMat (Bmat n) * Tmat n =
        Lmat n * Tmat n +
        Lmat n * ((2 : ℤ[X]) • onesMat (R := ℤ[X]) n) * (Bmat n * Tmat n) +
        (Lmat n * (Umat (R := ℤ[X]) n)ᵀ * (Bmat n)ᵀ) * (Umat (R := ℤ[X]) n * (Bmat n * Tmat n)) := by
    simp only [quadMat, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [hexpand, Matrix.add_apply, Matrix.add_apply, Lmat_mul_Tmat,
    Lmat_mul_ones_mul_Bmat_mul_Tmat]
  have hquad_left : ∀ k : Fin n,
      (Lmat n * (Umat (R := ℤ[X]) n)ᵀ * (Bmat n)ᵀ) i k =
        Bval k.val i.val + (if hi : 0 < i.val then Bval k.val (i.val - 1) else 0) := by
    intro k
    rw [Matrix.mul_apply]
    have h1 :
        ∑ r : Fin n, (Lmat n * (Umat (R := ℤ[X]) n)ᵀ) i r * (Bmat n)ᵀ r k =
          ∑ r : Fin n, ((if i = r then (1 : ℤ[X]) else 0) + (if i.val = r.val + 1 then 1 else 0)) *
            Bval k.val r.val := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Lmat_mul_UmatT]
      rfl
    rw [h1]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; rw [if_neg (Ne.symm hri), zero_mul]
      · simp
    · by_cases hi : 0 < i.val
      · let i' : Fin n := ⟨i.val - 1, by omega⟩
        rw [dif_pos hi, Finset.sum_eq_single i']
        · have heq : i.val = i'.val + 1 := by dsimp only [i']; omega
          rw [if_pos heq, one_mul]
        · intro r _ hri'
          have hne : i.val ≠ r.val + 1 := by
            intro h; apply hri'; apply Fin.ext; dsimp only [i']; omega
          rw [if_neg hne, zero_mul]
        · simp
      · rw [dif_neg hi]
        apply Finset.sum_eq_zero
        intro r _
        rw [if_neg (by omega), zero_mul]
  have hquad_entry :
      ((Lmat n * (Umat (R := ℤ[X]) n)ᵀ * (Bmat n)ᵀ) * (Umat (R := ℤ[X]) n * (Bmat n * Tmat n))) i j =
        X ^ (i.val + j.val + 2) * qBinom (i.val + j.val + 1) (i.val + 1) +
        if 0 < i.val then X ^ (i.val + j.val + 1) * qBinom (i.val + j.val) i.val else 0 := by
    rw [Matrix.mul_apply]
    have hrew :
        ∑ k : Fin n, (Lmat n * (Umat (R := ℤ[X]) n)ᵀ * (Bmat n)ᵀ) i k *
            (Umat (R := ℤ[X]) n * (Bmat n * Tmat n)) k j =
          (∑ k : Fin n, Bval k.val i.val * (Bval k.val j.val + Bval (k.val + 1) j.val)) +
          (∑ k : Fin n, (if hi : 0 < i.val then Bval k.val (i.val - 1) else 0) *
            (Bval k.val j.val + Bval (k.val + 1) j.val)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hquad_left k, Umat_mul_Bmat_mul_Tmat, add_mul]
    rw [hrew, sum_Bval_mul_Bval_add_succ i.val j.val n i.isLt]
    congr 1
    by_cases hi : 0 < i.val
    · simp only [dif_pos hi, if_pos hi]
      rw [sum_Bval_mul_Bval_add_succ (i.val - 1) j.val n (by omega)]
      have h1 : i.val - 1 + j.val + 2 = i.val + j.val + 1 := by omega
      have h2 : i.val - 1 + j.val + 1 = i.val + j.val := by omega
      have h3 : i.val - 1 + 1 = i.val := by omega
      rw [h1, h2, h3]
    · simp [dif_neg hi, if_neg hi]
  rw [hquad_entry]
  simp only [Amat, Matrix.of_apply]
  by_cases hi0 : i.val = 0
  · rw [if_pos hi0, if_pos hi0, if_neg (by omega : ¬ 0 < i.val), add_zero]
    rw [hi0, zero_add, zero_add, qBinom_zero_right]
    simp only [Fin.ext_iff, hi0]
    by_cases hj0 : j.val = 0
    · rw [if_pos hj0, if_pos (Eq.symm hj0), if_neg (by omega : ¬ 0 = j.val + 1), hj0]
      ring
    · rw [if_neg hj0, if_neg (Ne.symm hj0), if_neg (by omega : ¬ 0 = j.val + 1)]
      have : (X : ℤ[X]) ^ (j.val + 2) = X ^ (j.val + 1) * X := by rw [pow_succ]
      rw [this]; ring
  · rw [if_neg hi0, if_neg hi0, if_pos (by omega : 0 < i.val), add_zero]
    have : (X : ℤ[X]) ^ (i.val + j.val + 2) = X ^ (i.val + j.val + 1) * X := by rw [pow_succ]
    rw [this]; ring

theorem det_Amat_eq_det_quadMat (n : ℕ) :
    (Amat n).det = (quadMat (Bmat n)).det := by
  have h := congrArg Matrix.det (Lmat_mul_quadMat_mul_Tmat n)
  rw [Matrix.det_mul, Matrix.det_mul, det_Lmat, det_Tmat, one_mul, mul_one] at h
  exact h.symm

-- ============================================================================
-- Module 2: Block Matrix Reduction to Skew-Symmetric Matrix G_{2n+2}
-- ============================================================================

section BlockReduction

variable {R : Type*} [CommRing R]

def Jmat (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i < j then 1 else if j < i then -1 else 0

def altSign (i : ℕ) : R := (-1 : R) ^ i

def Hmat (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => altSign (i.val + j.val) * Jmat n i j

def Emat (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => altSign (i.val + j.val)

lemma altSign_add (a b : ℕ) : altSign (R := R) (a + b) = altSign a * altSign b := by
  simp [altSign, pow_add]

lemma altSign_mul_self (a : ℕ) : altSign (R := R) a * altSign a = 1 := by
  simp [altSign, ← pow_add, ← two_mul, pow_mul]

lemma Jmat_transpose (n : ℕ) : (Jmat (R := R) n)ᵀ = -Jmat n := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Jmat, Matrix.of_apply]
  by_cases h1 : j < i
  · rw [if_pos h1, if_neg (not_lt.mpr (le_of_lt h1)), if_pos h1, neg_neg]
  · by_cases h2 : i < j
    · rw [if_neg h1, if_pos h2, if_pos h2]
    · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1, neg_zero]

lemma Hmat_transpose (n : ℕ) : (Hmat (R := R) n)ᵀ = -Hmat n := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Hmat, Matrix.of_apply, add_comm]
  have hJ := congrFun (congrFun (Jmat_transpose (R := R) n) i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hJ
  rw [hJ]; ring

lemma Emat_transpose (n : ℕ) : (Emat (R := R) n)ᵀ = Emat n := by
  ext i j; simp [Emat, add_comm]

lemma Emat_add_Hmat_mul_Umat (n : ℕ) :
    (Emat (R := R) n + Hmat (R := R) n) * Umat (R := R) n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hentry : ∀ k : Fin n,
      (Emat (R := R) n + Hmat (R := R) n) i k =
        if i < k then 2 * altSign (i.val + k.val)
        else if i = k then 1
        else 0 := by
    intro k
    simp only [Matrix.add_apply, Emat, Hmat, Jmat, Matrix.of_apply]
    by_cases hlt : i < k
    · rw [if_pos hlt, mul_one, if_pos hlt]; ring
    · by_cases heq : i = k
      · subst heq
        simp [altSign_add, altSign_mul_self]
      · have hgt : k < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        rw [if_neg hlt, if_pos hgt, if_neg hlt, if_neg heq]; ring
  have hrew :
      ∑ k : Fin n, (Emat (R := R) n + Hmat (R := R) n) i k * Umat (R := R) n k j =
        ∑ k ∈ Finset.Icc i.val j.val,
          (if i.val < k then (2 : R) * altSign (i.val + k) else 1) *
          (if k < j.val then 2 else 1) := by
    by_cases hij : i.val ≤ j.val
    · have hfn :
          ∑ k : Fin n, (Emat (R := R) n + Hmat (R := R) n) i k * Umat (R := R) n k j =
            ∑ k : Fin n,
              (if i.val < k.val then (2 : R) * altSign (i.val + k.val) else if i.val = k.val then 1 else 0) *
              (if k.val < j.val then 2 else if k.val = j.val then 1 else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hentry k]
        simp only [Umat, Matrix.of_apply, Fin.lt_def, Fin.ext_iff]
      rw [hfn, Fin.sum_univ_eq_sum_range (fun k =>
        (if i.val < k then (2 : R) * altSign (i.val + k) else if i.val = k then 1 else 0) *
        (if k < j.val then 2 else if k = j.val then 1 else 0)) n]
      have hsub : Finset.Icc i.val j.val ⊆ Finset.range n := by
        intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have h1 := (Finset.mem_Icc.mp hk).1
        have h2 := (Finset.mem_Icc.mp hk).2
        congr 1
        · by_cases h : i.val < k
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h, if_pos (by omega)]
        · by_cases h : k < j.val
          · rw [if_pos h, if_pos h]
          · rw [if_neg h, if_neg h, if_pos (by omega)]
      · intro k _ hk
        simp only [Finset.mem_Icc, not_and_or, not_le] at hk
        rcases hk with h | h
        · rw [if_neg (not_lt.mpr (le_of_lt h)), if_neg (ne_of_gt h), zero_mul]
        · rw [if_neg (not_lt.mpr (le_of_lt h)), if_neg (ne_of_gt h), mul_zero]
    · have hemp : Finset.Icc i.val j.val = ∅ := Finset.Icc_eq_empty hij
      rw [hemp, Finset.sum_empty]
      apply Finset.sum_eq_zero
      intro k _
      rw [hentry k]
      simp only [Umat, Matrix.of_apply]
      by_cases h1 : i < k
      · have hk1 : ¬ k < j := by simp only [Fin.lt_def] at h1 ⊢; omega
        have hk2 : k ≠ j := by intro h; subst h; simp only [Fin.lt_def] at h1; omega
        rw [if_neg hk1, if_neg hk2, mul_zero]
      · by_cases h2 : i = k
        · subst h2
          have hk1 : ¬ i < j := by simp only [Fin.lt_def]; omega
          have hk2 : i ≠ j := by intro h; subst h; omega
          rw [if_neg hk1, if_neg hk2, mul_zero]
        · rw [if_neg h1, if_neg h2, zero_mul]
  rw [hrew]
  by_cases heq : i = j
  · subst heq
    simp
  · rw [if_neg heq]
    by_cases hlt : i.val < j.val
    · have htel : ∀ a b : ℕ, a < b →
          ∑ k ∈ Finset.Icc a b,
            (if a < k then (2 : R) * altSign (a + k) else 1) * (if k < b then 2 else 1) = 0 := by
        intro a b hab
        have hdecomp : Finset.Icc a b = insert a (insert b (Finset.Ioo a b)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
        have ha_not : a ∉ insert b (Finset.Ioo a b) := by
          simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
        have hb_not : b ∉ Finset.Ioo a b := by
          simp only [Finset.mem_Ioo]; omega
        rw [hdecomp, Finset.sum_insert ha_not, Finset.sum_insert hb_not]
        simp only [lt_irrefl, ↓reduceIte, hab, one_mul, mul_one]
        have hmid :
            ∑ k ∈ Finset.Ioo a b,
              (if a < k then (2 : R) * altSign (a + k) else 1) * (if k < b then 2 else 1)
            = 2 * ∑ k ∈ Finset.Ioo a b, (altSign (a + k) - altSign (a + (k + 1))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          have h1 := (Finset.mem_Ioo.mp hk).1
          have h2 := (Finset.mem_Ioo.mp hk).2
          rw [if_pos h1, if_pos h2]
          have : altSign (R := R) (a + (k + 1)) = - altSign (a + k) := by
            simp only [altSign, ← add_assoc, pow_succ]; ring
          rw [this]; ring
        rw [hmid]
        have htel2 : ∀ d : ℕ,
            ∑ k ∈ Finset.Ioo a (a + 1 + d), (altSign (R := R) (a + k) - altSign (a + (k + 1))) =
              if d = 0 then 0 else altSign (a + (a + 1)) - altSign (a + (a + 1 + d)) := by
          intro d
          induction d with
          | zero =>
            have hemp : Finset.Ioo a (a + 1 + 0) = ∅ := by
              ext k; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
            rw [if_pos rfl, hemp, Finset.sum_empty]
          | succ d' ih =>
            have hIoo : Finset.Ioo a (a + 1 + (d' + 1)) =
                insert (a + 1 + d') (Finset.Ioo a (a + 1 + d')) := by
              ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
            have hnot : a + 1 + d' ∉ Finset.Ioo a (a + 1 + d') := by
              simp only [Finset.mem_Ioo]; omega
            rw [hIoo, Finset.sum_insert hnot, ih]
            by_cases hd0 : d' = 0
            · subst hd0
              simp only [↓reduceIte, Nat.succ_ne_zero, add_zero]
            · rw [if_neg hd0, if_neg (Nat.succ_ne_zero d')]
              have : a + (a + 1 + d' + 1) = a + (a + 1 + (d' + 1)) := by omega
              rw [this]; ring
        obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - (a + 1), by omega⟩
        rw [htel2 d]
        have haa1 : altSign (R := R) (a + (a + 1)) = -1 := by
          rw [show a + (a + 1) = (a + a) + 1 by omega, altSign_add, altSign_add,
            altSign_mul_self]; simp [altSign]
        by_cases hd0 : d = 0
        · subst hd0
          rw [if_pos rfl, mul_zero, add_zero, haa1]; ring
        · rw [if_neg hd0, haa1]; ring
      exact htel i.val j.val hlt
    · have hgt : j.val < i.val := by
        have : i.val ≠ j.val := fun h => heq (Fin.ext h)
        omega
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

lemma Emat_sub_Hmat_mul_UmatT (n : ℕ) :
    (Emat (R := R) n - Hmat n) * (Umat n)ᵀ = 1 := by
  have h := congrArg Matrix.transpose (Emat_add_Hmat_mul_Umat (R := R) n)
  rw [Matrix.transpose_mul, Matrix.transpose_one, Matrix.transpose_add,
    Emat_transpose, Hmat_transpose] at h
  have h' : (Umat (R := R) n)ᵀ * (Emat n - Hmat n) = 1 := by
    simpa [sub_eq_add_neg] using h
  have hdet : ((Umat (R := R) n)ᵀ).det * (Emat (R := R) n - Hmat n).det = 1 := by
    rw [← Matrix.det_mul, h', Matrix.det_one]
  have hU : IsUnit ((Umat (R := R) n)ᵀ).det := isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  have hinv := Matrix.nonsing_inv_mul _ hU
  calc
    (Emat (R := R) n - Hmat n) * (Umat n)ᵀ
        = 1 * ((Emat n - Hmat n) * (Umat n)ᵀ) := (Matrix.one_mul _).symm
    _ = (((Umat n)ᵀ)⁻¹ * (Umat n)ᵀ) * ((Emat n - Hmat n) * (Umat n)ᵀ) := by rw [hinv]
    _ = ((Umat n)ᵀ)⁻¹ * ((Umat n)ᵀ * (Emat n - Hmat n)) * (Umat n)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h', Matrix.mul_one, hinv]

lemma altSign_add_two_sum (m : ℕ) :
    altSign (R := R) m + 2 * ∑ k ∈ Finset.range m, altSign k = 1 := by
  induction m with
  | zero => simp [altSign]
  | succ m' ih =>
    rw [Finset.sum_range_succ]
    have : altSign (R := R) (m' + 1) = - altSign m' := by simp [altSign, pow_succ]
    rw [this]; linear_combination ih

lemma Emat_mul_Umat_add (n : ℕ) :
    Emat (R := R) n * Umat (R := R) n + (Hmat (R := R) n - Emat (R := R) n) * onesMat (R := R) n = 0 := by
  have h1 : ∀ i j : Fin n, (Emat (R := R) n * Umat (R := R) n) i j = altSign i.val := by
    intro i j
    rw [Matrix.mul_apply]
    have hfn :
        ∑ k : Fin n, Emat (R := R) n i k * Umat (R := R) n k j =
          ∑ k : Fin n, altSign (R := R) (i.val + k.val) *
            (if k.val < j.val then 2 else if k.val = j.val then 1 else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Emat, Umat, Matrix.of_apply, Fin.lt_def, Fin.ext_iff]
    rw [hfn, Fin.sum_univ_eq_sum_range (fun k =>
      altSign (R := R) (i.val + k) * (if k < j.val then 2 else if k = j.val then 1 else 0)) n]
    have hsub : Finset.range (j.val + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_range_succ, add_comm]
      have hmid :
          altSign (R := R) (i.val + j.val) * (if j.val < j.val then 2 else if j.val = j.val then 1 else 0) +
            ∑ k ∈ Finset.range j.val, altSign (i.val + k) * (if k < j.val then 2 else if k = j.val then 1 else 0)
          = altSign i.val * (altSign j.val + 2 * ∑ k ∈ Finset.range j.val, altSign k) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · simp [altSign_add]
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [if_pos (Finset.mem_range.mp hk), altSign_add]; ring
      rw [hmid, altSign_add_two_sum, mul_one]
    · intro k _ hk
      have hjk : j.val < k := by simp only [Finset.mem_range] at hk; omega
      rw [if_neg (not_lt.mpr (le_of_lt hjk)), if_neg (ne_of_gt hjk), mul_zero]
  have hU1 : (Umat (R := R) n)ᵀ * (Matrix.of fun r (_ : Fin n) => altSign (R := R) r.val) = onesMat n := by
    ext r c
    rw [Matrix.mul_apply]
    have hfn :
        ∑ k : Fin n, (Umat (R := R) n)ᵀ r k * (Matrix.of fun r (_ : Fin n) => altSign (R := R) r.val) k c =
          ∑ k : Fin n, (if k.val < r.val then (2 : R) else if k.val = r.val then 1 else 0) * altSign k.val := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Umat, Matrix.transpose_apply, Matrix.of_apply, Fin.lt_def, Fin.ext_iff]
    rw [hfn, Fin.sum_univ_eq_sum_range (fun k =>
      (if k < r.val then (2 : R) else if k = r.val then 1 else 0) * altSign k) n]
    have hsub : Finset.range (r.val + 1) ⊆ Finset.range n := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_range_succ, add_comm]
      have hmid :
          (if r.val < r.val then (2 : R) else if r.val = r.val then 1 else 0) * altSign r.val +
            ∑ k ∈ Finset.range r.val, (if k < r.val then 2 else if k = r.val then 1 else 0) * altSign k
          = altSign r.val + 2 * ∑ k ∈ Finset.range r.val, altSign k := by
        rw [Finset.mul_sum]
        congr 1
        · simp
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [if_pos (Finset.mem_range.mp hk)]
      rw [hmid, altSign_add_two_sum]
      rfl
    · intro k _ hk
      have hrk : r.val < k := by simp only [Finset.mem_range] at hk; omega
      rw [if_neg (not_lt.mpr (le_of_lt hrk)), if_neg (ne_of_gt hrk), zero_mul]
  have h2 : (Hmat (R := R) n - Emat n) * onesMat n =
      -(Matrix.of fun r (_ : Fin n) => altSign (R := R) r.val) := by
    rw [← hU1, ← Matrix.mul_assoc]
    have hneg : Hmat (R := R) n - Emat n = -(Emat n - Hmat n) := by abel
    rw [hneg, Matrix.neg_mul, Emat_sub_Hmat_mul_UmatT, Matrix.neg_mul, Matrix.one_mul]
  ext i j
  rw [Matrix.add_apply, h1 i j, h2]
  simp

lemma det_skew_add_vecMulVec {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {α : Type*} [Fintype α] [DecidableEq α] (heven : Even (Fintype.card α))
    (S : Matrix α α R) (hS : Sᵀ = -S) (v : α → R) :
    (S + Matrix.of fun i j => v i * v j).det = S.det := by
  let B1 : Matrix (Unit ⊕ α) (Unit ⊕ α) R :=
    Matrix.fromBlocks (1 : Matrix Unit Unit R) (Matrix.of fun _ j => -v j)
      (Matrix.of fun i _ => v i) S
  have hB1 : B1.det = (S + Matrix.of fun i j => v i * v j).det := by
    rw [Matrix.det_fromBlocks_one₁₁]
    congr 1
    ext i j
    simp [Matrix.mul_apply, sub_eq_add_neg]
  let B0 : Matrix (Unit ⊕ α) (Unit ⊕ α) R :=
    Matrix.fromBlocks (0 : Matrix Unit Unit R) (Matrix.of fun _ j => -v j)
      (Matrix.of fun i _ => v i) S
  let u : Unit ⊕ α → R := Sum.elim (fun _ => 1) (fun _ => 0)
  let w : Unit ⊕ α → R := Sum.elim (fun _ => 0) (fun j => -v j)
  have hB1_eq : B1 = B0.updateRow (Sum.inl ()) (u + w) := by
    ext x y
    cases x with
    | inl a => cases a; cases y <;> simp [B1, B0, u, w]
    | inr i => cases y <;> simp [B1, B0]
  have hB0_eq : B0 = B0.updateRow (Sum.inl ()) w := by
    ext x y
    cases x with
    | inl a => cases a; cases y <;> simp [B0, w]
    | inr i => cases y <;> simp [B0]
  have hBu_eq : B0.updateRow (Sum.inl ()) u =
      Matrix.fromBlocks (1 : Matrix Unit Unit R) 0 (Matrix.of fun i _ => v i) S := by
    ext x y
    cases x with
    | inl a => cases a; cases y <;> simp [B0, u]
    | inr i => cases y <;> simp [B0]
  have hsplit : B1.det = S.det + B0.det := by
    rw [hB1_eq, Matrix.det_updateRow_add, hBu_eq, ← hB0_eq, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]
  have hB0 : B0.det = 0 := by
    have hskew : B0ᵀ = -B0 := by
      ext x y
      cases x with
      | inl a => cases a; cases y <;> simp [B0]
      | inr i =>
        cases y with
        | inl b => cases b; simp [B0]
        | inr j =>
          have hij := congrFun (congrFun hS i) j
          simpa [B0] using hij
    have hdet := congrArg Matrix.det hskew
    rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_sum, Fintype.card_unit] at hdet
    rcases heven with ⟨k, hk⟩
    have hodd : (-1 : R) ^ (1 + Fintype.card α) = -1 := by
      rw [hk, pow_add, pow_one, ← two_mul, pow_mul]
      norm_num
    rw [hodd, neg_one_mul] at hdet
    have h2 : (2 : R) * B0.det = 0 := by linear_combination hdet
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [← hB1, hsplit, hB0, add_zero]

def S'mat {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks (Hmat n) (Emat n + M) (-(Emat n + Mᵀ)) (-Hmat n)

def M'mat {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => altSign (i.val + j.val) * M i j

def Smat {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
  Matrix.fromBlocks (Jmat n) (onesMat n + M'mat M) (-(onesMat n + (M'mat M)ᵀ)) (-Jmat n)

def Mhat {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j)
      (fun i' => Fin.cases 0 (fun j' => M'mat M i' j') j) i

def Gmat {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1) ⊕ Fin (n + 1)) (Fin (n + 1) ⊕ Fin (n + 1)) R :=
  Matrix.fromBlocks (Jmat (n + 1)) (Mhat M) (-(Mhat M)ᵀ) (-Jmat (n + 1))

lemma det_quadMat_eq_det_S'mat {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (quadMat M).det = (S'mat M).det := by
  let Ablk : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.fromBlocks 1 (-(Umat n * M)) ((Umat n)ᵀ * Mᵀ) (1 + ((2 : R) • onesMat n) * M)
  have hAblk : Ablk.det = (quadMat M).det := by
    rw [Matrix.det_fromBlocks_one₁₁]
    congr 1
    simp only [quadMat, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc]
  let PL : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.fromBlocks (Emat n + Hmat n) 0 (-(2 : R) • Emat n) (Hmat n - Emat n)
  let Rsgn : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.fromBlocks 1 0 0 (-1)
  have hdetEH : (Emat (R := R) n + Hmat n).det = 1 := by
    have h := congrArg Matrix.det (Emat_add_Hmat_mul_Umat (R := R) n)
    rw [Matrix.det_mul, det_Umat, mul_one, Matrix.det_one] at h
    exact h
  have hdetEmH : (Emat (R := R) n - Hmat n).det = 1 := by
    have h := congrArg Matrix.det (Emat_sub_Hmat_mul_UmatT (R := R) n)
    rw [Matrix.det_mul, Matrix.det_transpose, det_Umat, mul_one, Matrix.det_one] at h
    exact h
  have hdetPL : PL.det = (-1 : R) ^ n := by
    rw [Matrix.det_fromBlocks_zero₁₂, hdetEH, one_mul]
    have hneg : Hmat (R := R) n - Emat n = -(Emat n - Hmat n) := by abel
    rw [hneg, Matrix.det_neg, Fintype.card_fin, hdetEmH, mul_one]
  have hdetRsgn : Rsgn.det = (-1 : R) ^ n := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_neg,
      Fintype.card_fin, Matrix.det_one, mul_one]
  let v : Fin n ⊕ Fin n → R := Sum.elim (fun i => altSign i.val) (fun i => -altSign i.val)
  have hprod : PL * Ablk * Rsgn = S'mat M + Matrix.of fun x y => v x * v y := by
    have h1 : PL * Ablk =
        Matrix.fromBlocks (Emat n + Hmat n) (-M) (-(2 : R) • Emat n - Mᵀ) (Hmat n - Emat n) := by
      simp only [PL, Ablk, Matrix.fromBlocks_multiply]
      congr 1
      · simp
      · simp only [Matrix.mul_neg, Matrix.zero_mul, add_zero, ← Matrix.mul_assoc,
          Emat_add_Hmat_mul_Umat, Matrix.one_mul]
      · simp only [Matrix.mul_one, ← Matrix.mul_assoc]
        have hneg : Hmat (R := R) n - Emat n = -(Emat n - Hmat n) := by abel
        rw [hneg, Matrix.neg_mul, Emat_sub_Hmat_mul_UmatT, Matrix.neg_mul, Matrix.one_mul]
        abel
      · simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_neg, Matrix.smul_mul]
        have hcancel : (2 : R) • (Emat n * (Umat n * M)) +
            (Hmat n - Emat n) * ((2 : R) • (onesMat n * M)) = 0 := by
          rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            ← smul_add, ← Matrix.add_mul, Emat_mul_Umat_add, Matrix.zero_mul, smul_zero]
        have hneg2 : -(-(2 : R) • (Emat n * (Umat n * M))) = (2 : R) • (Emat n * (Umat n * M)) := by
          simp
        rw [hneg2]
        calc
          (2 : R) • (Emat n * (Umat n * M)) +
              ((Hmat n - Emat n) + (Hmat n - Emat n) * ((2 : R) • (onesMat n * M)))
              = (Hmat n - Emat n) + ((2 : R) • (Emat n * (Umat n * M)) +
                  (Hmat n - Emat n) * ((2 : R) • (onesMat n * M))) := by abel
          _ = Hmat n - Emat n := by rw [hcancel, add_zero]
    rw [h1]
    simp only [Rsgn, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_neg, neg_neg]
    ext x y
    cases x <;> cases y <;> simp [S'mat, v, Emat, altSign_add] <;> ring
  have hS'skew : (S'mat M)ᵀ = -S'mat M := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        have h := congrFun (congrFun (Hmat_transpose (R := R) n) i) j
        simpa [S'mat] using h
      | inr j => simp [S'mat, Emat, add_comm]
    | inr i =>
      cases y with
      | inl j => simp [S'mat, Emat, add_comm]
      | inr j =>
        have h := congrFun (congrFun (Hmat_transpose (R := R) n) i) j
        simpa [S'mat] using congrArg Neg.neg h
  have hcard : Even (Fintype.card (Fin n ⊕ Fin n)) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact ⟨n, rfl⟩
  have hdet_eq := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_mul, hdetPL, hdetRsgn, hAblk] at hdet_eq
  rw [det_skew_add_vecMulVec hcard (S'mat M) hS'skew v] at hdet_eq
  have hsign : (-1 : R) ^ n * (quadMat M).det * (-1 : R) ^ n = (quadMat M).det := by
    calc
      (-1 : R) ^ n * (quadMat M).det * (-1 : R) ^ n
          = ((-1 : R) ^ n * (-1 : R) ^ n) * (quadMat M).det := by ring
      _ = (quadMat M).det := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hsign] at hdet_eq
  exact hdet_eq

lemma det_S'mat_eq_det_Smat {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (S'mat M).det = (Smat M).det := by
  let D1 : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun i => altSign i.val
  let D : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R := Matrix.fromBlocks D1 0 0 D1
  have hDsq : D * D = 1 := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp only [D, D1, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
          add_zero, Matrix.fromBlocks_apply₁₁, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply, Matrix.one_apply]
        by_cases h : i = j
        · subst h; simp [altSign_mul_self]
        · simp [h]
      | inr j => simp [D, Matrix.fromBlocks_multiply]
    | inr i =>
      cases y with
      | inl j => simp [D, Matrix.fromBlocks_multiply]
      | inr j =>
        simp only [D, D1, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
          zero_add, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_mul_diagonal,
          Matrix.diagonal_apply, Matrix.one_apply]
        by_cases h : i = j
        · subst h; simp [altSign_mul_self]
        · simp [h]
  have hDdet : D.det * D.det = 1 := by
    rw [← Matrix.det_mul, hDsq, Matrix.det_one]
  have hconj : D * S'mat M * D = Smat M := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        simp [D, D1, S'mat, Smat, Hmat, Matrix.diagonal_mul,
          Matrix.mul_diagonal, altSign_add]
        calc
          altSign (R := R) i.val * (altSign i.val * altSign j.val * Jmat n i j) * altSign j.val
              = (altSign i.val * altSign i.val) * (altSign j.val * altSign j.val) * Jmat n i j := by ring
          _ = Jmat n i j := by rw [altSign_mul_self, altSign_mul_self, one_mul, one_mul]
      | inr j =>
        simp [D, D1, S'mat, Smat, Emat, M'mat, onesMat,
          Matrix.diagonal_mul, Matrix.mul_diagonal, altSign_add]
        calc
          altSign (R := R) i.val * (altSign i.val * altSign j.val + M i j) * altSign j.val
              = (altSign i.val * altSign i.val) * (altSign j.val * altSign j.val) +
                  altSign i.val * altSign j.val * M i j := by ring
          _ = 1 + altSign i.val * altSign j.val * M i j := by
                rw [altSign_mul_self, altSign_mul_self, one_mul]
    | inr i =>
      cases y with
      | inl j =>
        simp [D, D1, S'mat, Smat, Emat, M'mat, onesMat,
          Matrix.diagonal_mul, Matrix.mul_diagonal, altSign_add]
        have hi := altSign_mul_self (R := R) i.val
        have hj := altSign_mul_self (R := R) j.val
        linear_combination -(altSign (R := R) j.val ^ 2) * hi - hj
      | inr j =>
        simp [D, D1, S'mat, Smat, Hmat, Matrix.diagonal_mul,
          Matrix.mul_diagonal, altSign_add]
        have hi := altSign_mul_self (R := R) i.val
        have hj := altSign_mul_self (R := R) j.val
        linear_combination (altSign (R := R) j.val ^ 2 * Jmat n i j) * hi + (Jmat n i j) * hj
  have h := congrArg Matrix.det hconj
  rw [Matrix.det_mul, Matrix.det_mul] at h
  calc
    (S'mat M).det = (D.det * D.det) * (S'mat M).det := by rw [hDdet, one_mul]
    _ = D.det * (S'mat M).det * D.det := by ring
    _ = (Smat M).det := h

lemma det_Smat_eq_det_Gmat {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (Smat M).det = (Gmat M).det := by
  -- Reindex Fin (n + 1) ⊕ Fin (n + 1) ≃ Fin 2 ⊕ (Fin n ⊕ Fin n)
  let e : Fin 2 ⊕ (Fin n ⊕ Fin n) ≃ Fin (n + 1) ⊕ Fin (n + 1) :=
    { toFun := Sum.elim
        (fun k => if k = 0 then Sum.inl 0 else Sum.inr 0)
        (Sum.map Fin.succ Fin.succ)
      invFun := Sum.elim
        (Fin.cases (Sum.inl 0) (fun i => Sum.inr (Sum.inl i)))
        (Fin.cases (Sum.inl 1) (fun j => Sum.inr (Sum.inr j)))
      left_inv := fun x => by
        rcases x with k | (i | j)
        · fin_cases k <;> rfl
        · rfl
        · rfl
      right_inv := fun x => by
        rcases x with i | j
        · exact Fin.cases rfl (fun _ => rfl) i
        · exact Fin.cases rfl (fun _ => rfl) j }
  have hre : (Gmat M).det = ((Gmat M).submatrix e e).det :=
    (Matrix.det_submatrix_equiv_self e (Gmat M)).symm
  rw [hre]
  let A2 : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 1], ![-1, 0]]
  let A2inv : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, -1], ![1, 0]]
  let _ : Invertible A2 :=
    { invOf := A2inv
      invOf_mul_self := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A2, A2inv, Matrix.mul_apply, Fin.sum_univ_two]
      mul_invOf_self := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A2, A2inv, Matrix.mul_apply, Fin.sum_univ_two] }
  let B2 : Matrix (Fin 2) (Fin n ⊕ Fin n) R :=
    Matrix.of fun k y =>
      if k = 0 then Sum.elim (fun _ => 1) (fun _ => 0) y
      else Sum.elim (fun _ => 0) (fun _ => -1) y
  let C2 : Matrix (Fin n ⊕ Fin n) (Fin 2) R :=
    Matrix.of fun x k =>
      if k = 0 then Sum.elim (fun _ => -1) (fun _ => 0) x
      else Sum.elim (fun _ => 0) (fun _ => 1) x
  let D2 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R :=
    Matrix.fromBlocks (Jmat n) (M'mat M) (-(M'mat M)ᵀ) (-Jmat n)
  have hblk : (Gmat M).submatrix e e = Matrix.fromBlocks A2 B2 C2 D2 := by
    ext x y
    rcases x with k | (i | i) <;> rcases y with l | (j | j)
    · fin_cases k <;> fin_cases l <;>
        simp [e, Gmat, Jmat, Mhat, A2]
    · fin_cases k <;> simp [e, Gmat, Jmat, Mhat, B2, Fin.succ_pos]
    · fin_cases k <;> simp [e, Gmat, Jmat, Mhat, B2, Fin.succ_pos]
    · fin_cases l <;> simp [e, Gmat, Jmat, Mhat, C2, Fin.succ_pos]
    · simp [e, Gmat, Jmat, D2, Fin.succ_lt_succ_iff]
    · simp [e, Gmat, Mhat, D2]
    · fin_cases l <;> simp [e, Gmat, Jmat, Mhat, C2, Fin.succ_pos]
    · simp [e, Gmat, Mhat, D2]
    · simp [e, Gmat, Jmat, D2, Fin.succ_lt_succ_iff]
  have hinvA2 : ⅟A2 = A2inv := rfl
  rw [hblk, Matrix.det_fromBlocks₁₁ A2 B2 C2 D2, hinvA2]
  have hdetA2 : A2.det = 1 := by simp [A2, Matrix.det_fin_two]
  rw [hdetA2, one_mul]
  congr 1
  ext x y
  rcases x with i | i <;> rcases y with j | j <;>
    simp [Smat, D2, C2, B2, onesMat, Matrix.mul_apply, Fin.sum_univ_two, A2inv] <;> ring

theorem det_quadMat_eq_det_Gmat {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (quadMat M).det = (Gmat M).det := by
  rw [det_quadMat_eq_det_S'mat, det_S'mat_eq_det_Smat, det_Smat_eq_det_Gmat]

end BlockReduction

section Pfaffian

-- ============================================================================
-- Module 3A: Recursive Pfaffian and Cayley's Theorem det(G) = Pf(G)^2
-- ============================================================================

def skipZeroAnd {m : ℕ} (j : Fin (2 * m + 1)) (i : Fin (2 * m)) : Fin (2 * (m + 1)) :=
  (j.succAbove i).succ

def IsSkew {ι R : Type*} [CommRing R] (G : Matrix ι ι R) : Prop :=
  (∀ i j, G j i = -G i j) ∧ (∀ i, G i i = 0)

lemma IsSkew.submatrix {ι ι' R : Type*} [CommRing R] {G : Matrix ι ι R}
    (hG : IsSkew G) (f : ι' → ι) : IsSkew (G.submatrix f f) :=
  ⟨fun i j => hG.1 (f i) (f j), fun i => hG.2 (f i)⟩

lemma IsSkew.map {ι R S : Type*} [CommRing R] [CommRing S] {G : Matrix ι ι R}
    (hG : IsSkew G) (f : R →+* S) : IsSkew (G.map f) :=
  ⟨fun i j => by simp [hG.1 i j], fun i => by simp [hG.2 i]⟩

def pf {R : Type*} [CommRing R] : ∀ {m : ℕ}, Matrix (Fin (2 * m)) (Fin (2 * m)) R → R
  | 0, _ => 1
  | m + 1, G =>
    ∑ j : Fin (2 * m + 1), (-1 : R) ^ j.val * G 0 j.succ *
      pf (G.submatrix (skipZeroAnd j) (skipZeroAnd j))

lemma pf_zero {R : Type*} [CommRing R] (G : Matrix (Fin (2 * 0)) (Fin (2 * 0)) R) : pf G = 1 := rfl

lemma pf_succ {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) :
    pf G = ∑ j : Fin (2 * m + 1), (-1 : R) ^ j.val * G 0 j.succ *
      pf (G.submatrix (skipZeroAnd j) (skipZeroAnd j)) := rfl

lemma fin_succAbove_val {k : ℕ} (x : Fin (k + 1)) (y : Fin k) :
    (x.succAbove y).val = if y.val < x.val then y.val else y.val + 1 := by
  simp only [Fin.succAbove]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (Fin.lt_def.mp h1)
  · exfalso; exact h1 (Fin.lt_def.mpr h2)
  · rfl

lemma pf_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ∀ {m : ℕ} (G : Matrix (Fin (2 * m)) (Fin (2 * m)) R),
      f (pf G) = pf (G.map f)
  | 0, _ => by simp [pf]
  | m + 1, G => by
    simp only [pf, map_sum, map_mul, map_pow, map_neg, map_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pf_map f]
    rfl

lemma pf_zero_row0 {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R)
    (h0 : ∀ j : Fin (2 * m + 1), G 0 j.succ = 0) :
    pf G = 0 := by
  simp only [pf]
  apply Finset.sum_eq_zero
  intro j _
  rw [h0 j, mul_zero, zero_mul]

lemma pf_blockDiag2 {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R)
    (h0 : ∀ j : Fin (2 * m + 1), j ≠ 0 → G 0 j.succ = 0) :
    pf G = G 0 1 * pf (G.submatrix (skipZeroAnd 0) (skipZeroAnd 0)) := by
  simp only [pf]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [h0 j hj0, mul_zero, zero_mul]
  · simp

lemma skipZeroAnd_val {m : ℕ} (j : Fin (2 * m + 1)) (i : Fin (2 * m)) :
    (skipZeroAnd j i).val = if i.val < j.val then i.val + 1 else i.val + 2 := by
  simp only [skipZeroAnd, Fin.val_succ, Fin.succAbove]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (Fin.lt_def.mp h1)
  · exfalso; exact h1 (Fin.lt_def.mpr h2)
  · rfl

-- Swapping adjacent indices k and k + 1 negates pf G for skew-symmetric G.
lemma pf_swap_adj {R : Type*} [CommRing R] :
    ∀ {m : ℕ} (G : Matrix (Fin (2 * m)) (Fin (2 * m)) R), IsSkew G →
      ∀ (k : ℕ) (hk : k + 1 < 2 * m),
        let e := Equiv.swap (⟨k, by omega⟩ : Fin (2 * m)) ⟨k + 1, hk⟩
        pf (G.submatrix e e) = -pf G
  | 0, _, _, k, hk => by omega
  | m + 1, G, hG, 0, hk => by
    dsimp only
    have h0_eq : (⟨0, by omega⟩ : Fin (2 * (m + 1))) = 0 := rfl
    have h1_eq : (⟨1, hk⟩ : Fin (2 * (m + 1))) = 1 := Fin.ext (by
      change 1 = 1 % (2 * (m + 1)); exact (Nat.mod_eq_of_lt (by omega)).symm)
    have hval1 : (1 : Fin (2 * (m + 1))).val = 1 := Nat.mod_eq_of_lt (by omega)
    set e : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.swap ⟨0, by omega⟩ ⟨1, hk⟩
    have he0 : e 0 = 1 := by
      dsimp only [e]; rw [h0_eq, h1_eq, Equiv.swap_apply_left]
    have he1 : e 1 = 0 := by
      dsimp only [e]; rw [h0_eq, h1_eq, Equiv.swap_apply_right]
    have he_ge2 : ∀ x : Fin (2 * (m + 1)), 2 ≤ x.val → e x = x := by
      intro x hx
      dsimp only [e]; rw [h0_eq, h1_eq]
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; have := congrArg Fin.val h; rw [Fin.val_zero] at this; omega
      · intro h; have := congrArg Fin.val h; rw [hval1] at this; omega
    cases m with
    | zero =>
      rw [pf_succ, pf_succ, Fin.sum_univ_one, Fin.sum_univ_one, pf_zero, pf_zero]
      simp only [Fin.val_zero, pow_zero, one_mul, mul_one,
        Matrix.submatrix_apply, Fin.succ_zero_eq_one, he0, he1]
      exact hG.1 0 1
    | succ m' =>
      -- Expand pf along j = 0 and j = a.succ
      rw [pf_succ, pf_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.succ_zero_eq_one,
        Matrix.submatrix_apply, he0, he1]
      -- First term (j = 0):
      have hterm0 :
          G 1 0 * pf ((G.submatrix e e).submatrix (skipZeroAnd 0) (skipZeroAnd 0)) =
            -(G 0 1 * pf (G.submatrix (skipZeroAnd 0) (skipZeroAnd 0))) := by
        rw [hG.1 0 1, neg_mul]
        apply congrArg Neg.neg
        apply congrArg (G 0 1 * ·)
        apply congrArg pf
        ext i j
        simp only [Matrix.submatrix_apply]
        have hi : 2 ≤ (skipZeroAnd (0 : Fin (2 * (m' + 1) + 1)) i).val := by
          rw [skipZeroAnd_val]; simp
        have hj : 2 ≤ (skipZeroAnd (0 : Fin (2 * (m' + 1) + 1)) j).val := by
          rw [skipZeroAnd_val]; simp
        rw [he_ge2 _ hi, he_ge2 _ hj]
      rw [hterm0, neg_add]
      congr 1
      -- Remaining terms: expand inner pf one more step!
      have hexpand : ∀ (M : Matrix (Fin (2 * (m' + 2))) (Fin (2 * (m' + 2))) R),
          ∑ a : Fin (2 * (m' + 1)),
            (-1 : R) ^ a.succ.val * M 0 a.succ.succ *
              pf (M.submatrix (skipZeroAnd a.succ) (skipZeroAnd a.succ))
          = ∑ p : Fin (2 * (m' + 1)) × Fin (2 * m' + 1),
              (-1 : R) ^ (p.1.val + 1 + p.2.val) * M 0 p.1.succ.succ *
                M 1 (p.1.succAbove p.2).succ.succ *
                pf (M.submatrix (fun i => (p.1.succAbove (p.2.succAbove i)).succ.succ)
                                (fun i => (p.1.succAbove (p.2.succAbove i)).succ.succ)) := by
        intro M
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [pf_succ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have h0 : skipZeroAnd a.succ 0 = 1 := by
          apply Fin.ext; rw [skipZeroAnd_val, hval1]; simp
        have hb : skipZeroAnd a.succ b.succ = (a.succAbove b).succ.succ := by
          apply Fin.ext
          simp only [skipZeroAnd_val, Fin.val_succ, fin_succAbove_val]
          split_ifs <;> omega
        have hsub : skipZeroAnd a.succ ∘ skipZeroAnd b =
            fun i => (a.succAbove (b.succAbove i)).succ.succ := by
          funext i
          apply Fin.ext
          simp only [Function.comp_apply, skipZeroAnd_val, Fin.val_succ, fin_succAbove_val]
          split_ifs <;> omega
        simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, h0, hb, hsub]
        rw [Fin.val_succ, pow_add]
        ring
      have hL := hexpand (G.submatrix e e)
      simp only [Matrix.submatrix_apply, he0] at hL
      rw [hL, hexpand G, ← Finset.sum_neg_distrib]
      -- Involution Φ on Fin (2*(m'+1)) × Fin (2*m'+1) swapping (a, a.succAbove b)!
      let Φfun : Fin (2 * (m' + 1)) × Fin (2 * m' + 1) → Fin (2 * (m' + 1)) × Fin (2 * m' + 1) :=
        fun p =>
          if h : p.2.val < p.1.val then
            (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩)
          else
            (⟨p.2.val + 1, by omega⟩, ⟨p.1.val, by omega⟩)
      have hΦinv : Function.Involutive Φfun := by
        intro ⟨a, b⟩
        dsimp only [Φfun]
        split_ifs with h1 h2 h3
        · exfalso; dsimp only at h2; omega
        · apply Prod.ext
          · apply Fin.ext; dsimp only; omega
          · apply Fin.ext; rfl
        · apply Prod.ext
          · apply Fin.ext; rfl
          · apply Fin.ext; dsimp only; omega
        · exfalso; dsimp only at h3; omega
      let Φ : Equiv.Perm (Fin (2 * (m' + 1)) × Fin (2 * m' + 1)) := hΦinv.toPerm
      refine Fintype.sum_equiv Φ _ _ fun ⟨a, b⟩ => ?_
      have hpair : (Φ (a, b)).1 = a.succAbove b ∧ (Φ (a, b)).1.succAbove (Φ (a, b)).2 = a := by
        dsimp only [Φ, Function.Involutive.toPerm, Equiv.coe_fn_mk, Φfun]
        split_ifs with h
        · constructor
          · apply Fin.ext; rw [fin_succAbove_val, if_pos h]
          · apply Fin.ext; rw [fin_succAbove_val]; dsimp only; rw [if_neg (by omega)]; omega
        · constructor
          · apply Fin.ext; rw [fin_succAbove_val, if_neg h]
          · apply Fin.ext; rw [fin_succAbove_val]; dsimp only; rw [if_pos (by omega)]
      have hrem : ∀ i : Fin (2 * m'),
          (Φ (a, b)).1.succAbove ((Φ (a, b)).2.succAbove i) = a.succAbove (b.succAbove i) := by
        intro i
        apply Fin.ext
        dsimp only [Φ, Function.Involutive.toPerm, Equiv.coe_fn_mk, Φfun]
        split_ifs with h <;> rw [fin_succAbove_val, fin_succAbove_val, fin_succAbove_val, fin_succAbove_val] <;>
          dsimp only <;> split_ifs <;> omega
      have hsgn : (-1 : R) ^ (a.val + 1 + b.val) = -((-1 : R) ^ ((Φ (a, b)).1.val + 1 + (Φ (a, b)).2.val)) := by
        dsimp only [Φ, Function.Involutive.toPerm, Equiv.coe_fn_mk, Φfun]
        split_ifs with h
        · have : a.val + 1 + b.val = (b.val + 1 + (a.val - 1)) + 1 := by omega
          rw [this, pow_succ]; ring
        · have : b.val + 1 + 1 + a.val = (a.val + 1 + b.val) + 1 := by omega
          rw [this, pow_succ]; ring
      have hGsub :
          (G.submatrix e e).submatrix
            (fun i => (a.succAbove (b.succAbove i)).succ.succ)
            (fun i => (a.succAbove (b.succAbove i)).succ.succ)
          = G.submatrix
            (fun i => ((Φ (a, b)).1.succAbove ((Φ (a, b)).2.succAbove i)).succ.succ)
            (fun i => ((Φ (a, b)).1.succAbove ((Φ (a, b)).2.succAbove i)).succ.succ) := by
        ext i j
        simp only [Matrix.submatrix_apply, hrem]
        rw [he_ge2 _ (by simp), he_ge2 _ (by simp)]
      simp only [he1,
        he_ge2 a.succ.succ (by simp), he_ge2 (a.succAbove b).succ.succ (by simp)]
      rw [hGsub, hpair.2, ← hpair.1, hsgn]
      ring
  | m + 1, G, hG, k + 1, hk => by
    dsimp only
    set e : Equiv.Perm (Fin (2 * (m + 1))) := Equiv.swap ⟨k + 1, by omega⟩ ⟨k + 2, hk⟩
    have he_val : ∀ x : Fin (2 * (m + 1)),
        (e x).val = if x.val = k + 1 then k + 2 else if x.val = k + 2 then k + 1 else x.val := by
      intro x
      dsimp only [e]
      by_cases hx1 : x.val = k + 1
      · have hx : x = ⟨k + 1, by omega⟩ := Fin.ext hx1
        rw [if_pos hx1, hx, Equiv.swap_apply_left]
      · by_cases hx2 : x.val = k + 2
        · have hx : x = ⟨k + 2, hk⟩ := Fin.ext hx2
          rw [if_neg hx1, if_pos hx2, hx, Equiv.swap_apply_right]
        · rw [if_neg hx1, if_neg hx2, Equiv.swap_apply_of_ne_of_ne
              (fun h => hx1 (congrArg Fin.val h)) (fun h => hx2 (congrArg Fin.val h))]
    have he0 : e 0 = 0 := Fin.ext (by rw [he_val]; simp)
    -- Reindex j by Equiv.swap k (k+1) on Fin (2 * m + 1)
    let e' : Equiv.Perm (Fin (2 * m + 1)) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩
    have he'_val : ∀ j : Fin (2 * m + 1),
        (e' j).val = if j.val = k then k + 1 else if j.val = k + 1 then k else j.val := by
      intro j
      dsimp only [e']
      by_cases hj1 : j.val = k
      · have hj : j = ⟨k, by omega⟩ := Fin.ext hj1
        rw [if_pos hj1, hj, Equiv.swap_apply_left]
      · by_cases hj2 : j.val = k + 1
        · have hj : j = ⟨k + 1, by omega⟩ := Fin.ext hj2
          rw [if_neg hj1, if_pos hj2, hj, Equiv.swap_apply_right]
        · rw [if_neg hj1, if_neg hj2, Equiv.swap_apply_of_ne_of_ne
              (fun h => hj1 (congrArg Fin.val h)) (fun h => hj2 (congrArg Fin.val h))]
    rw [pf_succ, pf_succ, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv e' _ _ fun j => ?_
    have hej : e j.succ = (e' j).succ := by
      apply Fin.ext
      rw [he_val, Fin.val_succ, Fin.val_succ, he'_val]
      split_ifs <;> omega
    simp only [Matrix.submatrix_apply, he0, hej]
    by_cases h1 : j.val = k
    · have he'j : (e' j).val = k + 1 := by rw [he'_val, if_pos h1]
      have hcomp : e ∘ skipZeroAnd j = skipZeroAnd (e' j) := by
        funext i; apply Fin.ext
        rw [Function.comp_apply, he_val, skipZeroAnd_val, skipZeroAnd_val, h1, he'j]
        split_ifs <;> omega
      rw [Matrix.submatrix_submatrix, hcomp, h1, he'j, pow_succ]
      ring
    · by_cases h2 : j.val = k + 1
      · have he'j : (e' j).val = k := by rw [he'_val, if_neg h1, if_pos h2]
        have hcomp : e ∘ skipZeroAnd j = skipZeroAnd (e' j) := by
          funext i; apply Fin.ext
          rw [Function.comp_apply, he_val, skipZeroAnd_val, skipZeroAnd_val, h2, he'j]
          split_ifs <;> omega
        rw [Matrix.submatrix_submatrix, hcomp, h2, he'j, pow_succ]
        ring
      · have he'j : e' j = j := Fin.ext (by rw [he'_val, if_neg h1, if_neg h2])
        rw [he'j]
        by_cases hjk : j.val < k
        · let e_sub : Equiv.Perm (Fin (2 * m)) := Equiv.swap ⟨k - 1, by omega⟩ ⟨k, by omega⟩
          have hesub_val : ∀ i : Fin (2 * m),
              (e_sub i).val = if i.val = k - 1 then k else if i.val = k then k - 1 else i.val := by
            intro i; dsimp only [e_sub]
            by_cases hi1 : i.val = k - 1
            · rw [if_pos hi1, show i = ⟨k - 1, by omega⟩ from Fin.ext hi1, Equiv.swap_apply_left]
            · by_cases hi2 : i.val = k
              · rw [if_neg hi1, if_pos hi2, show i = ⟨k, by omega⟩ from Fin.ext hi2, Equiv.swap_apply_right]
              · rw [if_neg hi1, if_neg hi2, Equiv.swap_apply_of_ne_of_ne
                    (fun h => hi1 (congrArg Fin.val h)) (fun h => hi2 (congrArg Fin.val h))]
          have hcomp : e ∘ skipZeroAnd j = skipZeroAnd j ∘ e_sub := by
            funext i; apply Fin.ext
            rw [Function.comp_apply, Function.comp_apply, he_val, skipZeroAnd_val, skipZeroAnd_val,
              hesub_val]
            split_ifs <;> omega
          rw [Matrix.submatrix_submatrix, hcomp, ← Matrix.submatrix_submatrix]
          have hih := pf_swap_adj (G.submatrix (skipZeroAnd j) (skipZeroAnd j))
            (hG.submatrix _) (k - 1) (by omega)
          have hesub_eq : Equiv.swap (⟨k - 1, by omega⟩ : Fin (2 * m)) ⟨k - 1 + 1, by omega⟩ = e_sub := by
            congr 1; apply Fin.ext; dsimp only; omega
          rw [hesub_eq] at hih
          rw [hih]; ring
        · have hkj : k + 1 < j.val := by omega
          let e_sub : Equiv.Perm (Fin (2 * m)) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩
          have hesub_val : ∀ i : Fin (2 * m),
              (e_sub i).val = if i.val = k then k + 1 else if i.val = k + 1 then k else i.val := by
            intro i; dsimp only [e_sub]
            by_cases hi1 : i.val = k
            · rw [if_pos hi1, show i = ⟨k, by omega⟩ from Fin.ext hi1, Equiv.swap_apply_left]
            · by_cases hi2 : i.val = k + 1
              · rw [if_neg hi1, if_pos hi2, show i = ⟨k + 1, by omega⟩ from Fin.ext hi2, Equiv.swap_apply_right]
              · rw [if_neg hi1, if_neg hi2, Equiv.swap_apply_of_ne_of_ne
                    (fun h => hi1 (congrArg Fin.val h)) (fun h => hi2 (congrArg Fin.val h))]
          have hcomp : e ∘ skipZeroAnd j = skipZeroAnd j ∘ e_sub := by
            funext i; apply Fin.ext
            rw [Function.comp_apply, Function.comp_apply, he_val, skipZeroAnd_val, skipZeroAnd_val,
              hesub_val]
            split_ifs <;> omega
          rw [Matrix.submatrix_submatrix, hcomp, ← Matrix.submatrix_submatrix]
          have hih := pf_swap_adj (G.submatrix (skipZeroAnd j) (skipZeroAnd j))
            (hG.submatrix _) k (by omega)
          rw [hih]; ring

lemma pf_swap_lt {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (hG : IsSkew G) :
    ∀ (d : ℕ) (r s : Fin (2 * m)), r.val + d + 1 = s.val →
      pf (G.submatrix (Equiv.swap r s) (Equiv.swap r s)) = -pf G
  | 0, r, s, h => by
    have hs : s = ⟨r.val + 1, by have := s.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
    have h1 := pf_swap_adj G hG r.val (by have := s.isLt; omega)
    have heq : Equiv.swap r s = Equiv.swap ⟨r.val, r.isLt⟩ ⟨r.val + 1, by have := s.isLt; omega⟩ := by
      rw [← hs]
    rw [heq]
    exact h1
  | d + 1, r, s, h => by
    let t : Fin (2 * m) := ⟨s.val - 1, by omega⟩
    have hts : Equiv.swap r s = (Equiv.swap t s).trans ((Equiv.swap r t).trans (Equiv.swap t s)) := by
      ext x
      simp only [Equiv.trans_apply]
      by_cases hx1 : x = r
      · subst x
        have hrt : r ≠ t := by intro h'; have := congrArg Fin.val h'; dsimp only [t] at this; omega
        have hrs : r ≠ s := by intro h'; have := congrArg Fin.val h'; omega
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hrt hrs,
          Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hx2 : x = s
        · subst x
          have hst : s ≠ t := by intro h'; have := congrArg Fin.val h'; dsimp only [t] at this; omega
          have htr : t ≠ r := by intro h'; have := congrArg Fin.val h'; dsimp only [t] at this; omega
          rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne (Ne.symm htr) (Ne.symm hx1)]
        · by_cases hx3 : x = t
          · subst x
            have hsr : s ≠ r := by intro h'; have := congrArg Fin.val h'; omega
            have hst : s ≠ t := by intro h'; have := congrArg Fin.val h'; dsimp only [t] at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hsr hst, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2,
              Equiv.swap_apply_of_ne_of_ne hx3 hx2,
              Equiv.swap_apply_of_ne_of_ne hx1 hx3,
              Equiv.swap_apply_of_ne_of_ne hx3 hx2]
    have hcomp : ∀ (M : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (e1 e2 : Equiv.Perm (Fin (2 * m))),
        M.submatrix (e1.trans e2) (e1.trans e2) = (M.submatrix e2 e2).submatrix e1 e1 := by
      intro M e1 e2; ext i j; rfl
    rw [hts, hcomp, hcomp]
    have h1 := pf_swap_adj (((G.submatrix (Equiv.swap t s) (Equiv.swap t s)).submatrix
      (Equiv.swap r t) (Equiv.swap r t))) ((hG.submatrix _).submatrix _) (s.val - 1) (by omega)
    have hts_eq : Equiv.swap (⟨s.val - 1, by omega⟩ : Fin (2 * m)) ⟨s.val - 1 + 1, by omega⟩ =
        Equiv.swap t s := by
      congr 1; apply Fin.ext; dsimp only; omega
    rw [hts_eq] at h1
    rw [h1]
    have h2 := pf_swap_lt (G.submatrix (Equiv.swap t s) (Equiv.swap t s)) (hG.submatrix _)
      d r t (by dsimp only [t]; omega)
    rw [h2]
    have h3 := pf_swap_adj G hG (s.val - 1) (by omega)
    rw [hts_eq] at h3
    rw [h3]; ring

lemma pf_swap {R : Type*} [CommRing R] {m : ℕ}
    (G : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (hG : IsSkew G)
    {r s : Fin (2 * m)} (hrs : r ≠ s) :
    pf (G.submatrix (Equiv.swap r s) (Equiv.swap r s)) = -pf G := by
  by_cases hlt : r.val < s.val
  · exact pf_swap_lt G hG (s.val - r.val - 1) r s (by omega)
  · have hgt : s.val < r.val := by
      have : r.val ≠ s.val := fun h => hrs (Fin.ext h)
      omega
    rw [Equiv.swap_comm]
    exact pf_swap_lt G hG (r.val - s.val - 1) s r (by omega)

lemma pf_eq_zero_of_row_eq {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {m : ℕ}
    (G : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (hG : IsSkew G)
    {r s : Fin (2 * m)} (hrs : r ≠ s) (heq : ∀ k, G r k = G s k) :
    pf G = 0 := by
  have hinv : G.submatrix (Equiv.swap r s) (Equiv.swap r s) = G := by
    ext i j
    simp only [Matrix.submatrix_apply]
    have hcol : ∀ x, G x r = G x s := fun x => by
      rw [hG.1 r x, hG.1 s x, heq x]
    by_cases hi1 : i = r
    · subst i; rw [Equiv.swap_apply_left]
      by_cases hj1 : j = r
      · subst j; rw [Equiv.swap_apply_left, hG.2, hG.2]
      · by_cases hj2 : j = s
        · subst j; rw [Equiv.swap_apply_right, ← heq r, hG.2 r, ← hcol r, hG.2 r]
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2, heq j]
    · by_cases hi2 : i = s
      · subst i; rw [Equiv.swap_apply_right]
        by_cases hj1 : j = r
        · subst j; rw [Equiv.swap_apply_left, ← hcol r, hG.2 r, ← heq r, hG.2 r]
        · by_cases hj2 : j = s
          · subst j; rw [Equiv.swap_apply_right, hG.2, hG.2]
          · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2, heq j]
      · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
        by_cases hj1 : j = r
        · subst j; rw [Equiv.swap_apply_left, hcol i]
        · by_cases hj2 : j = s
          · subst j; rw [Equiv.swap_apply_right, hcol i]
          · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
  have h := pf_swap G hG hrs
  rw [hinv] at h
  have h2 : (2 : R) * pf G = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

-- Shear operation: add c * row s to row r, and c * col s to col r.
def shearMat {R : Type*} [CommRing R] {n : ℕ} (r s : Fin n) (c : R)
    (G : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.transvection r s c * G * (Matrix.transvection r s c)ᵀ

lemma shearMat_apply {R : Type*} [CommRing R] {n : ℕ} {r s : Fin n} (hrs : r ≠ s) (c : R)
    (G : Matrix (Fin n) (Fin n) R) (hG : IsSkew G) (i j : Fin n) :
    shearMat r s c G i j =
      G i j + (if i = r then c * G s j else 0) + (if j = r then c * G i s else 0) := by
  have hL : ∀ k : Fin n,
      ((1 + Matrix.single r s c) * G) i k = G i k + if i = r then c * G s k else 0 := by
    intro k
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    by_cases hir : i = r
    · subst i; rw [if_pos rfl, Finset.sum_eq_single s]
      · simp
      · intro x _ hxs; simp [hxs.symm]
      · simp
    · rw [if_neg hir]
      apply Finset.sum_eq_zero; intro x _; simp [Ne.symm hir]
  unfold shearMat Matrix.transvection
  rw [Matrix.mul_apply]
  have hrew :
      ∑ k : Fin n, ((1 + Matrix.single r s c) * G) i k * (1 + Matrix.single r s c)ᵀ k j
      = (G i j + if i = r then c * G s j else 0) +
          if j = r then (G i s + if i = r then c * G s s else 0) * c else 0 := by
    have htr : ∀ k : Fin n,
        (1 + Matrix.single r s c)ᵀ k j = (if j = k then (1 : R) else 0) + if j = r ∧ k = s then c else 0 := by
      intro k; simp [Matrix.transpose_apply, Matrix.one_apply, Matrix.single_apply, eq_comm]
    simp_rw [htr, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single j]
      · rw [if_pos rfl, mul_one, hL j]
      · intro k _ hkj; rw [if_neg (Ne.symm hkj), mul_zero]
      · simp
    · by_cases hjr : j = r
      · subst hjr; rw [if_pos rfl, Finset.sum_eq_single s]
        · rw [if_pos ⟨rfl, rfl⟩, hL s]
        · intro k _ hks; rw [if_neg (fun h => hks h.2), mul_zero]
        · simp
      · rw [if_neg hjr]
        apply Finset.sum_eq_zero; intro k _; rw [if_neg (fun h => hjr h.1), mul_zero]
  rw [hrew, hG.2 s]
  split_ifs <;> ring

lemma IsSkew.shearMat {R : Type*} [CommRing R] {n : ℕ} {r s : Fin n} (hrs : r ≠ s) (c : R)
    {G : Matrix (Fin n) (Fin n) R} (hG : IsSkew G) :
    IsSkew (shearMat r s c G) := by
  constructor
  · intro i j
    rw [shearMat_apply hrs c G hG j i, shearMat_apply hrs c G hG i j,
      hG.1 i j, hG.1 j s, hG.1 i s]
    split_ifs <;> ring
  · intro i
    rw [shearMat_apply hrs c G hG i i, hG.2 i]
    by_cases hir : i = r
    · subst i; simp only [↓reduceIte, hG.1 r s]; ring
    · simp [hir]

lemma det_shearMat {R : Type*} [CommRing R] {n : ℕ} {r s : Fin n} (hrs : r ≠ s) (c : R)
    (G : Matrix (Fin n) (Fin n) R) :
    (shearMat r s c G).det = G.det := by
  simp only [shearMat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_transvection_of_ne r s hrs c,
    one_mul, mul_one]

lemma pf_shear_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {m : ℕ}
    {s : Fin (2 * (m + 1))} (hs : (0 : Fin (2 * (m + 1))) ≠ s) (c : R)
    (G : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) (hG : IsSkew G) :
    pf (shearMat 0 s c G) = pf G := by
  -- Define G_dup where row/col 0 is replaced by row/col s (and (0, 0) = 0, (0, s) = 0, (s, 0) = 0)
  let Gdup : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R :=
    Matrix.of fun i j =>
      if i = 0 then (if j = 0 then 0 else G s j)
      else if j = 0 then G i s
      else G i j
  have hGdup_skew : IsSkew Gdup := by
    constructor
    · intro i j
      simp only [Gdup, Matrix.of_apply]
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; simp
        · simp [hj, hG.1 s j]
      · by_cases hj : j = 0
        · subst hj; simp [hi, hG.1 s i]
        · simp [hi, hj, hG.1 i j]
    · intro i
      simp only [Gdup, Matrix.of_apply]
      by_cases hi : i = 0
      · simp [hi]
      · simp [hi, hG.2 i]
  have hGdup_eq : ∀ k, Gdup 0 k = Gdup s k := by
    intro k
    simp only [Gdup, Matrix.of_apply, ite_true, if_neg (Ne.symm hs)]
    by_cases hk : k = 0
    · subst hk; simp [hG.2 s]
    · simp [hk]
  have hGdup_zero : pf Gdup = 0 := pf_eq_zero_of_row_eq Gdup hGdup_skew hs hGdup_eq
  have hsub_eq : ∀ j : Fin (2 * m + 1),
      (shearMat 0 s c G).submatrix (skipZeroAnd j) (skipZeroAnd j) =
        G.submatrix (skipZeroAnd j) (skipZeroAnd j) := by
    intro j; ext a b
    simp only [Matrix.submatrix_apply]
    rw [shearMat_apply hs c G hG]
    have ha : skipZeroAnd j a ≠ 0 := Fin.succ_ne_zero _
    have hb : skipZeroAnd j b ≠ 0 := Fin.succ_ne_zero _
    simp [ha, hb]
  have hsub_dup : ∀ j : Fin (2 * m + 1),
      Gdup.submatrix (skipZeroAnd j) (skipZeroAnd j) =
        G.submatrix (skipZeroAnd j) (skipZeroAnd j) := by
    intro j; ext a b
    simp only [Matrix.submatrix_apply, Gdup, Matrix.of_apply]
    have ha : skipZeroAnd j a ≠ 0 := Fin.succ_ne_zero _
    have hb : skipZeroAnd j b ≠ 0 := Fin.succ_ne_zero _
    simp [ha, hb]
  have hlin : pf (shearMat 0 s c G) = pf G + c * pf Gdup := by
    rw [pf_succ, pf_succ, pf_succ, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsub_eq j, hsub_dup j, shearMat_apply hs c G hG]
    have hj : j.succ ≠ 0 := Fin.succ_ne_zero _
    simp only [Gdup, Matrix.of_apply, ite_true, if_neg hj, add_zero]
    ring
  rw [hlin, hGdup_zero, mul_zero, add_zero]

lemma pf_shear {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {m : ℕ}
    {r s : Fin (2 * (m + 1))} (hrs : r ≠ s) (c : R)
    (G : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R) (hG : IsSkew G) :
    pf (shearMat r s c G) = pf G := by
  by_cases hr0 : r = 0
  · subst hr0; exact pf_shear_zero hrs c G hG
  · let e := Equiv.swap (0 : Fin (2 * (m + 1))) r
    have hconj : (shearMat r s c G).submatrix e e = shearMat 0 (e s) c (G.submatrix e e) := by
      ext i j
      simp only [Matrix.submatrix_apply]
      have hes : (0 : Fin (2 * (m + 1))) ≠ e s := by
        intro h
        have : e 0 = e (e s) := congrArg e h
        simp only [e, Equiv.swap_apply_left, Equiv.swap_apply_self] at this
        exact hrs this
      rw [shearMat_apply hrs c G hG, shearMat_apply hes c (G.submatrix e e) (hG.submatrix e)]
      simp only [Matrix.submatrix_apply]
      have hi : (e i = r) ↔ (i = 0) := by
        constructor
        · intro h; have := congrArg e h; simpa [e] using this
        · intro h; subst h; simp [e]
      have hj : (e j = r) ↔ (j = 0) := by
        constructor
        · intro h; have := congrArg e h; simpa [e] using this
        · intro h; subst h; simp [e]
      have hees : e (e s) = s := Equiv.swap_apply_self _ _ _
      simp only [hi, hj, hees]
    have hes : (0 : Fin (2 * (m + 1))) ≠ e s := by
      intro h
      have : e 0 = e (e s) := congrArg e h
      simp only [e, Equiv.swap_apply_left, Equiv.swap_apply_self] at this
      exact hrs this
    have h1 := pf_swap (shearMat r s c G) (hG.shearMat hrs c) (Ne.symm hr0)
    have h2 := pf_swap G hG (Ne.symm hr0)
    have h3 := pf_shear_zero hes c (G.submatrix e e) (hG.submatrix e)
    change pf ((shearMat r s c G).submatrix e e) = -pf (shearMat r s c G) at h1
    change pf (G.submatrix e e) = -pf G at h2
    rw [hconj, h3, h2] at h1
    exact neg_inj.mp h1.symm

lemma det_eq_pf_sq_field {K : Type*} [Field K] [CharZero K] :
    ∀ {m : ℕ} (G : Matrix (Fin (2 * m)) (Fin (2 * m)) K), IsSkew G → G.det = (pf G) ^ 2
  | 0, G, _ => by simp [pf]
  | m + 1, G, hG => by
    by_cases hrow0 : ∀ j : Fin (2 * m + 1), G 0 j.succ = 0
    · rw [pf_zero_row0 G hrow0, zero_pow (by norm_num)]
      apply Matrix.det_eq_zero_of_row_eq_zero 0
      intro j
      refine Fin.cases (hG.2 0) hrow0 j
    · push Not at hrow0
      obtain ⟨j0, hj0⟩ := hrow0
      -- Step 1: ensure (0, 1) entry is nonzero by swapping 1 and j0.succ if needed
      suffices h_nz : ∀ (M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K),
          IsSkew M → M 0 1 ≠ 0 → M.det = (pf M) ^ 2 by
        by_cases hj : j0.succ = 1
        · exact h_nz G hG (hj ▸ hj0)
        · let e := Equiv.swap (1 : Fin (2 * (m + 1))) j0.succ
          have h1 : (G.submatrix e e).det = G.det := Matrix.det_submatrix_equiv_self e G
          have h2 : pf (G.submatrix e e) = -pf G := pf_swap G hG (Ne.symm hj)
          have h01 : G.submatrix e e 0 1 ≠ 0 := by
            simp only [Matrix.submatrix_apply, e]
            have h0ne1 : (0 : Fin (2 * (m + 1))) ≠ 1 := by
              intro h; have := congrArg Fin.val h
              have hv1 : (1 : Fin (2 * (m + 1))).val = 1 := Nat.mod_eq_of_lt (show (1 : ℕ) < 2 * (m + 1) by omega)
              rw [Fin.val_zero, hv1] at this; omega
            have h0nej : (0 : Fin (2 * (m + 1))) ≠ j0.succ := (Fin.succ_ne_zero j0).symm
            rw [Equiv.swap_apply_of_ne_of_ne h0ne1 h0nej, Equiv.swap_apply_left]
            exact hj0
          rw [← h1, h_nz (G.submatrix e e) (hG.submatrix e) h01, h2, neg_sq]
      intro M hM hM01
      -- Step 2: eliminate rows/cols k ∈ [2, t) by induction on t ≤ 2 * (m + 1)
      have helim : ∀ t : ℕ, 2 ≤ t → t ≤ 2 * (m + 1) →
          ∃ M' : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) K,
            IsSkew M' ∧ M'.det = M.det ∧ pf M' = pf M ∧ M' 0 1 = M 0 1 ∧
            ∀ k : Fin (2 * (m + 1)), 2 ≤ k.val → k.val < t → M' 0 k = 0 ∧ M' 1 k = 0 := by
        intro t ht2 htle
        induction t with
        | zero => omega
        | succ t' ih =>
          by_cases ht'2 : t' < 2
          · refine ⟨M, hM, rfl, rfl, rfl, fun k hk1 hk2 => by omega⟩
          · obtain ⟨M1, hM1, hdet1, hpf1, h01_1, hzero1⟩ := ih (by omega) (by omega)
            let kt : Fin (2 * (m + 1)) := ⟨t', by omega⟩
            have hv1 : (1 : Fin (2 * (m + 1))).val = 1 := Nat.mod_eq_of_lt (show (1 : ℕ) < 2 * (m + 1) by omega)
            have hkt0 : kt ≠ 0 := by
              intro h; have := congrArg Fin.val h; dsimp only [kt] at this
              rw [Fin.val_zero] at this; omega
            have hkt1 : kt ≠ 1 := by
              intro h; have := congrArg Fin.val h; dsimp only [kt] at this
              rw [hv1] at this; omega
            let a := M1 0 1
            have ha : a ≠ 0 := by dsimp only [a]; rw [h01_1]; exact hM01
            -- First shear: eliminate M1 kt 1 using row/col 0
            let M2 := shearMat kt 0 (-(M1 kt 1 / a)) M1
            have hM2 : IsSkew M2 := hM1.shearMat hkt0 _
            have hM2_01 : M2 0 1 = a := by
              dsimp only [M2]
              rw [shearMat_apply hkt0 _ M1 hM1 0 1, if_neg hkt0.symm, if_neg hkt1.symm]; simp [a]
            have hM2_kt1 : M2 kt 1 = 0 := by
              dsimp only [M2]
              rw [shearMat_apply hkt0 _ M1 hM1 kt 1, if_pos rfl, if_neg hkt1.symm, add_zero]
              change M1 kt 1 + -(M1 kt 1 / a) * a = 0
              field_simp; ring
            -- Second shear: eliminate M2 kt 0 using row/col 1
            let M3 := shearMat kt 1 (M2 kt 0 / a) M2
            have hM3 : IsSkew M3 := hM2.shearMat hkt1 _
            have hM3_01 : M3 0 1 = a := by
              dsimp only [M3]
              rw [shearMat_apply hkt1 _ M2 hM2 0 1, if_neg hkt0.symm, if_neg hkt1.symm]
              simpa using hM2_01
            have hM3_kt1 : M3 kt 1 = 0 := by
              dsimp only [M3]
              rw [shearMat_apply hkt1 _ M2 hM2 kt 1, if_pos rfl, if_neg hkt1.symm, hM2.2 1,
                mul_zero, add_zero, add_zero]
              exact hM2_kt1
            have hM3_kt0 : M3 kt 0 = 0 := by
              dsimp only [M3]
              rw [shearMat_apply hkt1 _ M2 hM2 kt 0, if_pos rfl, if_neg hkt0.symm, add_zero,
                hM2.1 0 1, hM2_01]
              field_simp; ring
            refine ⟨M3, hM3, ?_, ?_, hM3_01.trans h01_1, ?_⟩
            · rw [det_shearMat hkt1, det_shearMat hkt0, hdet1]
            · rw [pf_shear hkt1 _ M2 hM2, pf_shear hkt0 _ M1 hM1, hpf1]
            · intro k hk2 hklt
              by_cases hkeq : k = kt
              · subst hkeq
                exact ⟨by rw [hM3.1 kt 0, hM3_kt0, neg_zero],
                       by rw [hM3.1 kt 1, hM3_kt1, neg_zero]⟩
              · have hklt' : k.val < t' := by
                  have : k.val ≠ t' := fun h => hkeq (Fin.ext h)
                  omega
                have hM2_0k : M2 0 k = 0 := by
                  dsimp only [M2]
                  rw [shearMat_apply hkt0 _ M1 hM1 0 k, if_neg hkt0.symm, if_neg hkeq,
                    (hzero1 k hk2 hklt').1]; simp
                have hM2_1k : M2 1 k = 0 := by
                  dsimp only [M2]
                  rw [shearMat_apply hkt0 _ M1 hM1 1 k, if_neg hkt1.symm, if_neg hkeq,
                    (hzero1 k hk2 hklt').2]; simp
                constructor
                · dsimp only [M3]
                  rw [shearMat_apply hkt1 _ M2 hM2 0 k, if_neg hkt0.symm, if_neg hkeq, hM2_0k]; simp
                · dsimp only [M3]
                  rw [shearMat_apply hkt1 _ M2 hM2 1 k, if_neg hkt1.symm, if_neg hkeq, hM2_1k]; simp
      obtain ⟨M', hM', hdet', hpf', h01', hzero'⟩ := helim (2 * (m + 1)) (by omega) le_rfl
      rw [← hdet', ← hpf']
      -- M' is block diagonal: top-left 2x2 is [[0, a], [-a, 0]], bottom-right is C' = skipZeroAnd 0
      let C' : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
        M'.submatrix (skipZeroAnd 0) (skipZeroAnd 0)
      have hpf_blk : pf M' = M' 0 1 * pf C' := by
        apply pf_blockDiag2
        intro j hj0
        have hj2 : 2 ≤ j.succ.val := by
          have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
          simp; omega
        exact (hzero' j.succ hj2 j.succ.isLt).1
      -- Reindex Fin (2*(m+1)) ≃ Fin 2 ⊕ Fin (2*m) to compute M'.det = (M' 0 1)^2 * C'.det
      let e2 : Fin 2 ⊕ Fin (2 * m) ≃ Fin (2 * (m + 1)) :=
        { toFun := Sum.elim (fun i => ⟨i.val, by omega⟩) (skipZeroAnd 0)
          invFun := fun k =>
            if hk : k.val < 2 then Sum.inl ⟨k.val, hk⟩
            else Sum.inr ⟨k.val - 2, by omega⟩
          left_inv := fun x => by
            rcases x with i | i
            · simp [i.isLt]
            · have hv : (skipZeroAnd (0 : Fin (2 * m + 1)) i).val = i.val + 2 := by
                rw [skipZeroAnd_val]; simp
              have hnot : ¬ (skipZeroAnd (0 : Fin (2 * m + 1)) i).val < 2 := by omega
              simp [hv]
          right_inv := fun k => by
            by_cases hk : k.val < 2
            · simp [hk]
            · simp only [dif_neg hk, Sum.elim_inr]
              apply Fin.ext
              rw [skipZeroAnd_val]
              simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
              omega }
      let A2 : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, M' 0 1], ![-(M' 0 1), 0]]
      have hblk : M'.submatrix e2 e2 = Matrix.fromBlocks A2 0 0 C' := by
        ext x y
        rcases x with i | i <;> rcases y with j | j
        · fin_cases i <;> fin_cases j
          · simp [e2, A2, hM'.2 0]
          · simp [e2, A2]
          · simp [e2, A2, hM'.1 0 1]
          · simp [e2, A2, hM'.2 1]
        · have hj2 : 2 ≤ (skipZeroAnd (0 : Fin (2 * m + 1)) j).val := by
            rw [skipZeroAnd_val]; simp
          fin_cases i
          · exact (hzero' _ hj2 (skipZeroAnd 0 j).isLt).1
          · exact (hzero' _ hj2 (skipZeroAnd 0 j).isLt).2
        · have hi2 : 2 ≤ (skipZeroAnd (0 : Fin (2 * m + 1)) i).val := by
            rw [skipZeroAnd_val]; simp
          fin_cases j
          · change M' (skipZeroAnd 0 i) 0 = 0
            rw [hM'.1, (hzero' _ hi2 (skipZeroAnd 0 i).isLt).1, neg_zero]
          · change M' (skipZeroAnd 0 i) 1 = 0
            rw [hM'.1, (hzero' _ hi2 (skipZeroAnd 0 i).isLt).2, neg_zero]
        · rfl
      have hdet_blk : M'.det = (M' 0 1) ^ 2 * C'.det := by
        rw [← Matrix.det_submatrix_equiv_self e2 M', hblk, Matrix.det_fromBlocks_zero₁₂]
        have hA2 : A2.det = (M' 0 1) ^ 2 := by simp [A2, Matrix.det_fin_two]; ring
        rw [hA2]
      rw [hdet_blk, hpf_blk, det_eq_pf_sq_field C' (hM'.submatrix _)]
      ring

theorem det_eq_pf_sq {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {m : ℕ}
    (G : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (hG : IsSkew G) :
    G.det = (pf G) ^ 2 := by
  let f : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hinj : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  apply hinj
  rw [RingHom.map_det, map_pow, pf_map]
  exact det_eq_pf_sq_field (G.map f) (hG.map f)

end Pfaffian

section MinorSummation

lemma skipZeroAnd_strictMono {m : ℕ} (j : Fin (2 * m + 1)) :
    StrictMono (skipZeroAnd j) := by
  intro a b hab
  simp only [Fin.lt_def, skipZeroAnd_val]
  have hab' : a.val < b.val := Fin.lt_def.mp hab
  split_ifs <;> omega

-- Helper: alternating sum of (-1)^i over Fin (2*t + 1) is 1
lemma sum_neg_one_pow_odd {R : Type*} [CommRing R] (t : ℕ) :
    ∑ j : Fin (2 * t + 1), (-1 : R) ^ j.val = 1 := by
  induction t with
  | zero => simp
  | succ t' ih =>
    rw [show 2 * (t' + 1) + 1 = (2 * t' + 1) + 1 + 1 by omega]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h1 : (-1 : R) ^ (2 * t' + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    have h2 : (-1 : R) ^ (2 * t' + 1 + 1) = 1 := by
      rw [pow_succ, h1]; ring
    rw [ih, h1, h2]
    ring

lemma neg_one_pow_eq_of_mod_two {R : Type*} [CommRing R] {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : R) ^ a = (-1 : R) ^ b := by
  have ha : a = 2 * (a / 2) + a % 2 := (Nat.div_add_mod a 2).symm
  have hb : b = 2 * (b / 2) + b % 2 := (Nat.div_add_mod b 2).symm
  rw [ha, hb, pow_add, pow_add, pow_mul, pow_mul, h]
  norm_num

lemma prod_ite_neg_one {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ∏ x ∈ s, (if p x then (-1 : R) else 1) = (-1 : R) ^ (s.filter p).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.filter_insert]
    by_cases hpa : p a
    · rw [if_pos hpa, if_pos hpa, Finset.card_insert_of_notMem (by simp [ha]), pow_succ, ih]
      ring
    · rw [if_neg hpa, if_neg hpa, one_mul, ih]

lemma card_filter_lt_orderEmbOfFin {α : Type*} [LinearOrder α] (s : Finset α) {k : ℕ}
    (h : s.card = k) (q : Fin k) :
    (s.filter (· < s.orderEmbOfFin h q)).card = q.val := by
  have heq : s.filter (· < s.orderEmbOfFin h q) =
      (Finset.univ.filter (· < q)).image (s.orderEmbOfFin h) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hxs, hlt⟩
      have hmem : x ∈ Set.range (s.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact hxs
      obtain ⟨p, rfl⟩ := hmem
      exact ⟨p, (s.orderEmbOfFin h).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨p, hpq, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s h p, (s.orderEmbOfFin h).lt_iff_lt.mpr hpq⟩
  rw [heq, Finset.card_image_of_injective _ (s.orderEmbOfFin h).injective]
  have : Finset.univ.filter (· < q) = Finset.Iio q := by ext p; simp
  rw [this, Fin.card_Iio]

lemma sum_neg_one_pow_rank_odd {R : Type*} [CommRing R] {α : Type*} [LinearOrder α]
    (s : Finset α) (hodd : Odd s.card) :
    ∑ a ∈ s, (-1 : R) ^ (s.filter (· < a)).card = 1 := by
  rcases hodd with ⟨t, ht⟩
  have heq : ∑ a ∈ s, (-1 : R) ^ (s.filter (· < a)).card =
      ∑ p : Fin (2 * t + 1), (-1 : R) ^ p.val := by
    symm
    refine Finset.sum_nbij (fun p => s.orderEmbOfFin ht p) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.orderEmbOfFin_mem s ht p
    · intro p₁ _ p₂ _ hp; exact (s.orderEmbOfFin ht).injective hp
    · intro a ha
      have hmem : a ∈ Set.range (s.orderEmbOfFin ht) := by
        rw [Finset.range_orderEmbOfFin]; exact ha
      obtain ⟨p, rfl⟩ := hmem
      exact ⟨p, Finset.mem_univ p, rfl⟩
    · intro p _
      rw [card_filter_lt_orderEmbOfFin s ht p]
  rw [heq, sum_neg_one_pow_odd]

-- Minor determinant and minor sums
def minorDet {R : Type*} [CommRing R] {k l : ℕ} (M : Matrix (Fin k) (Fin l) R)
    (I : Finset (Fin k)) (J : Finset (Fin l)) : R :=
  if h : I.card = J.card then
    (M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h.symm)).det
  else 0

lemma minorDet_eq_of_card {R : Type*} [CommRing R] {k l r : ℕ} (M : Matrix (Fin k) (Fin l) R)
    (I : Finset (Fin k)) (J : Finset (Fin l)) (hI : I.card = r) (hJ : J.card = r) :
    minorDet M I J = (M.submatrix (I.orderEmbOfFin hI) (J.orderEmbOfFin hJ)).det := by
  subst hI
  simp only [minorDet, dif_pos hJ.symm]

def evenMinorSum {R : Type*} [CommRing R] {k l : ℕ} (M : Matrix (Fin k) (Fin l) R) : R :=
  ∑ I : Finset (Fin k), ∑ J : Finset (Fin l),
    if Even (k - I.card) then minorDet M I J else 0

def minorSum {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ I : Finset (Fin n), ∑ J : Finset (Fin n), minorDet M I J

lemma det_rowScale {R : Type*} [CommRing R] {r : ℕ} (c : Fin r → R)
    (A : Matrix (Fin r) (Fin r) R) :
    (Matrix.of fun i j => c i * A i j).det = (∏ i : Fin r, c i) * A.det := by
  have h : (Matrix.of fun i j => c i * A i j) = Matrix.diagonal c * A := by
    ext i j; simp [Matrix.diagonal_mul]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]

lemma det_colScale {R : Type*} [CommRing R] {r : ℕ} (c : Fin r → R)
    (A : Matrix (Fin r) (Fin r) R) :
    (Matrix.of fun i j => c j * A i j).det = (∏ j : Fin r, c j) * A.det := by
  have h : (Matrix.of fun i j => c j * A i j) = A * Matrix.diagonal c := by
    ext i j; simp [Matrix.mul_diagonal, mul_comm]
  rw [h, Matrix.det_mul, Matrix.det_diagonal, mul_comm]

lemma minorDet_rowScale {R : Type*} [CommRing R] {k l : ℕ} (c : Fin k → R)
    (M : Matrix (Fin k) (Fin l) R) (I : Finset (Fin k)) (J : Finset (Fin l)) :
    minorDet (Matrix.of fun i j => c i * M i j) I J =
      (∏ i ∈ I, c i) * minorDet M I J := by
  unfold minorDet
  split_ifs with h
  · rw [show (Matrix.of fun i j => c i * M i j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h.symm) =
        Matrix.of fun i j => c (I.orderEmbOfFin rfl i) *
          (M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h.symm)) i j by ext i j; rfl]
    rw [det_rowScale]
    congr 1
    refine Finset.prod_nbij (fun p => I.orderEmbOfFin rfl p) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.orderEmbOfFin_mem I rfl p
    · intro p₁ _ p₂ _ hp; exact (I.orderEmbOfFin rfl).injective hp
    · intro a ha
      have hmem : a ∈ Set.range (I.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact ha
      obtain ⟨p, rfl⟩ := hmem
      exact ⟨p, Finset.mem_univ p, rfl⟩
    · intro _ _; rfl
  · ring

lemma minorDet_colScale {R : Type*} [CommRing R] {k l : ℕ} (c : Fin l → R)
    (M : Matrix (Fin k) (Fin l) R) (I : Finset (Fin k)) (J : Finset (Fin l)) :
    minorDet (Matrix.of fun i j => c j * M i j) I J =
      (∏ j ∈ J, c j) * minorDet M I J := by
  unfold minorDet
  split_ifs with h
  · rw [show (Matrix.of fun i j => c j * M i j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h.symm) =
        Matrix.of fun i j => c (J.orderEmbOfFin h.symm j) *
          (M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h.symm)) i j by ext i j; rfl]
    rw [det_colScale]
    congr 1
    refine Finset.prod_nbij (fun p => J.orderEmbOfFin h.symm p) ?_ ?_ ?_ ?_
    · intro p _; exact Finset.orderEmbOfFin_mem J h.symm p
    · intro p₁ _ p₂ _ hp; exact (J.orderEmbOfFin h.symm).injective hp
    · intro b hb
      have hmem : b ∈ Set.range (J.orderEmbOfFin h.symm) := by
        rw [Finset.range_orderEmbOfFin]; exact hb
      obtain ⟨p, rfl⟩ := hmem
      exact ⟨p, Finset.mem_univ p, rfl⟩
    · intro _ _; rfl
  · ring

lemma minorDet_submatrix_orderEmb {R : Type*} [CommRing R] {k₁ k₂ l₁ l₂ : ℕ}
    (M : Matrix (Fin k₂) (Fin l₂) R)
    (f : Fin k₁ ↪o Fin k₂) (g : Fin l₁ ↪o Fin l₂)
    (I : Finset (Fin k₁)) (J : Finset (Fin l₁)) :
    minorDet (M.submatrix f g) I J = minorDet M (I.map f.toEmbedding) (J.map g.toEmbedding) := by
  unfold minorDet
  have hcI : (I.map f.toEmbedding).card = I.card := Finset.card_map _
  have hcJ : (J.map g.toEmbedding).card = J.card := Finset.card_map _
  by_cases h : I.card = J.card
  · have h' : (I.map f.toEmbedding).card = (J.map g.toEmbedding).card := by omega
    rw [dif_pos h, dif_pos h']
    have hf : (f ∘ I.orderEmbOfFin rfl) = ((I.map f.toEmbedding).orderEmbOfFin hcI) := by
      apply Finset.orderEmbOfFin_unique hcI
      · intro x; exact Finset.mem_map.mpr ⟨I.orderEmbOfFin rfl x, Finset.orderEmbOfFin_mem I rfl x, rfl⟩
      · exact f.strictMono.comp (I.orderEmbOfFin rfl).strictMono
    have hg : (g ∘ J.orderEmbOfFin h.symm) = ((J.map g.toEmbedding).orderEmbOfFin (by omega)) := by
      apply Finset.orderEmbOfFin_unique (by omega)
      · intro x; exact Finset.mem_map.mpr ⟨J.orderEmbOfFin h.symm x, Finset.orderEmbOfFin_mem J h.symm x, rfl⟩
      · exact g.strictMono.comp (J.orderEmbOfFin h.symm).strictMono
    have hsub : (M.submatrix f g).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h.symm) =
        M.submatrix ((I.map f.toEmbedding).orderEmbOfFin hcI)
          ((J.map g.toEmbedding).orderEmbOfFin (by omega)) := by
      rw [Matrix.submatrix_submatrix, hf, hg]
    rw [hsub]
    let e : Fin I.card ≃ Fin (I.map f.toEmbedding).card := finCongr hcI.symm
    rw [← Matrix.det_submatrix_equiv_self e.symm]
    apply congrArg Matrix.det
    ext i j
    simp only [Matrix.submatrix_apply]
    have hfi : (I.map f.toEmbedding).orderEmbOfFin hcI (e.symm i) =
        (I.map f.toEmbedding).orderEmbOfFin rfl i := by
      have hu : (((I.map f.toEmbedding).orderEmbOfFin hcI) ∘ e.symm) =
          (I.map f.toEmbedding).orderEmbOfFin rfl := by
        apply Finset.orderEmbOfFin_unique rfl
        · intro x; exact Finset.orderEmbOfFin_mem _ hcI _
        · intro x y hxy
          exact ((I.map f.toEmbedding).orderEmbOfFin hcI).strictMono
            (Fin.lt_def.mpr (Fin.lt_def.mp hxy))
      exact congrFun hu i
    have hgj : (J.map g.toEmbedding).orderEmbOfFin (by omega : (J.map g.toEmbedding).card = I.card) (e.symm j) =
        (J.map g.toEmbedding).orderEmbOfFin h'.symm j := by
      have hu : (((J.map g.toEmbedding).orderEmbOfFin (by omega : (J.map g.toEmbedding).card = I.card)) ∘ e.symm) =
          (J.map g.toEmbedding).orderEmbOfFin h'.symm := by
        apply Finset.orderEmbOfFin_unique h'.symm
        · intro x; exact Finset.orderEmbOfFin_mem _ _ _
        · intro x y hxy
          exact ((J.map g.toEmbedding).orderEmbOfFin _).strictMono
            (Fin.lt_def.mpr (Fin.lt_def.mp hxy))
      exact congrFun hu j
    rw [hfi, hgj]
  · have h' : (I.map f.toEmbedding).card ≠ (J.map g.toEmbedding).card := by omega
    rw [dif_neg h, dif_neg h']

-- Okada's skew-symmetric matrix F(k, l, M) on Fin (2 * m)
def Fmat {R : Type*} [CommRing R] {k l m : ℕ} (hkl : k + l = 2 * m)
    (M : Matrix (Fin k) (Fin l) R) : Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.of fun x y =>
    if hx : x.val < k then
      if hy : y.val < k then
        if x.val < y.val then 1 else if y.val < x.val then -1 else 0
      else
        (-1 : R) ^ (x.val + (y.val - k)) * M ⟨x.val, hx⟩ ⟨y.val - k, by omega⟩
    else
      if hy : y.val < k then
        -((-1 : R) ^ (y.val + (x.val - k)) * M ⟨y.val, hy⟩ ⟨x.val - k, by omega⟩)
      else
        if x.val < y.val then -1 else if y.val < x.val then 1 else 0

-- Order embeddings for index shifts
def skipZeroAndRow {k'' : ℕ} (a : Fin (k'' + 1)) : Fin k'' ↪o Fin (k'' + 2) :=
  OrderEmbedding.ofStrictMono (fun u => (a.succAbove u).succ) (by
    intro u v huv
    exact Fin.succ_lt_succ_iff.mpr (Fin.strictMono_succAbove a huv))

lemma skipZeroAndRow_apply {k'' : ℕ} (a : Fin (k'' + 1)) (u : Fin k'') :
    skipZeroAndRow a u = (a.succAbove u).succ := rfl

lemma skipZeroAndRow_toEmb_apply {k'' : ℕ} (a : Fin (k'' + 1)) (u : Fin k'') :
    (skipZeroAndRow a).toEmbedding u = (a.succAbove u).succ := rfl

lemma skipZeroAndRow_val {k'' : ℕ} (a : Fin (k'' + 1)) (u : Fin k'') :
    (skipZeroAndRow a u).val = if u.val < a.val then u.val + 1 else u.val + 2 := by
  rw [skipZeroAndRow_apply, Fin.val_succ]
  by_cases h : u.val < a.val
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa [Fin.val_castSucc] using h))]; simp
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp

def finSuccOrderEmb (k' : ℕ) : Fin k' ↪o Fin (k' + 1) :=
  OrderEmbedding.ofStrictMono Fin.succ (fun _ _ h => Fin.succ_lt_succ_iff.mpr h)

lemma finSuccOrderEmb_apply (k' : ℕ) (u : Fin k') :
    finSuccOrderEmb k' u = u.succ := rfl

lemma finSuccOrderEmb_toEmb_apply (k' : ℕ) (u : Fin k') :
    (finSuccOrderEmb k').toEmbedding u = u.succ := rfl

def finSuccAboveOrderEmb {l' : ℕ} (b : Fin (l' + 1)) : Fin l' ↪o Fin (l' + 1) :=
  OrderEmbedding.ofStrictMono b.succAbove (Fin.strictMono_succAbove b)

lemma finSuccAboveOrderEmb_toEmb_apply {l' : ℕ} (b : Fin (l' + 1)) (v : Fin l') :
    (finSuccAboveOrderEmb b).toEmbedding v = b.succAbove v := rfl

lemma finSuccAbove_val {l' : ℕ} (b : Fin (l' + 1)) (v : Fin l') :
    (b.succAbove v).val = if v.val < b.val then v.val else v.val + 1 := by
  by_cases h : v.val < b.val
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa [Fin.val_castSucc] using h))]; simp
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; simp

-- Laplace expansion of minorDet along row 0 when 0 ∈ I
lemma minorDet_laplace_zero {R : Type*} [CommRing R] {k' l' : ℕ}
    (M : Matrix (Fin (k' + 1)) (Fin (l' + 1)) R)
    (I' : Finset (Fin k')) (J : Finset (Fin (l' + 1))) :
    minorDet M (insert 0 (I'.map (finSuccOrderEmb k').toEmbedding)) J =
      ∑ b ∈ J,
        (-1 : R) ^ (J.filter (· < b)).card * M 0 b *
          minorDet (M.submatrix Fin.succ b.succAbove) I'
            (Finset.univ.filter fun v : Fin l' => b.succAbove v ∈ J) := by
  set I : Finset (Fin (k' + 1)) := insert 0 (I'.map (finSuccOrderEmb k').toEmbedding)
  have h0not : (0 : Fin (k' + 1)) ∉ I'.map (finSuccOrderEmb k').toEmbedding := by
    simp [finSuccOrderEmb_toEmb_apply]
  have hIcard : I.card = I'.card + 1 := by
    rw [Finset.card_insert_of_notMem h0not, Finset.card_map]
  have hJpre : ∀ b ∈ J,
      ((Finset.univ.filter fun v : Fin l' => b.succAbove v ∈ J).map
        (finSuccAboveOrderEmb b).toEmbedding) = J.erase b := by
    intro b hb
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      finSuccAboveOrderEmb_toEmb_apply, Finset.mem_erase]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Fin.succAbove_ne b v, hv⟩
    · rintro ⟨hyb, hyJ⟩
      obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hyb
      exact ⟨v, hyJ, rfl⟩
  by_cases hIJ : I.card = J.card
  · have hJcard : J.card = I'.card + 1 := by omega
    rw [minorDet_eq_of_card M I J hIcard hJcard]
    have hIemb : (I.orderEmbOfFin hIcard : Fin (I'.card + 1) → Fin (k' + 1)) =
        Fin.cases 0 (fun i => (I'.orderEmbOfFin rfl i).succ) := by
      symm
      apply Finset.orderEmbOfFin_unique hIcard
      · intro x
        refine Fin.cases ?_ (fun i => ?_) x
        · exact Finset.mem_insert_self 0 _
        · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨I'.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem I' rfl i, rfl⟩)
      · intro x y hxy
        induction x using Fin.cases with
        | zero =>
          induction y using Fin.cases with
          | zero => exact (lt_irrefl _ hxy).elim
          | succ j => exact Fin.succ_pos _
        | succ i =>
          induction y using Fin.cases with
          | zero => exact (Fin.not_lt_zero _ hxy).elim
          | succ j =>
            exact Fin.succ_lt_succ_iff.mpr ((I'.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.mp hxy))
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_nbij (fun q => J.orderEmbOfFin hJcard q) ?_ ?_ ?_ ?_
    · intro q _; exact Finset.orderEmbOfFin_mem J hJcard q
    · intro q₁ _ q₂ _ hq; exact (J.orderEmbOfFin hJcard).injective hq
    · intro b hb
      have hmem : b ∈ Set.range (J.orderEmbOfFin hJcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hb
      obtain ⟨q, rfl⟩ := hmem
      exact ⟨q, Finset.mem_univ q, rfl⟩
    · intro q _
      set b : Fin (l' + 1) := J.orderEmbOfFin hJcard q
      have hbJ : b ∈ J := Finset.orderEmbOfFin_mem J hJcard q
      have hrank : (J.filter (· < b)).card = q.val := card_filter_lt_orderEmbOfFin J hJcard q
      have hI0 : I.orderEmbOfFin hIcard 0 = 0 := congrFun hIemb 0
      set J' : Finset (Fin l') := Finset.univ.filter fun v : Fin l' => b.succAbove v ∈ J
      have hJ'card : J'.card = I'.card := by
        have h1 := congrArg Finset.card (hJpre b hbJ)
        rw [Finset.card_map, Finset.card_erase_of_mem hbJ] at h1
        change J'.card = J.card - 1 at h1
        omega
      have hJerase : (J.erase b).card = I'.card := by
        rw [Finset.card_erase_of_mem hbJ]; omega
      have hcol1 : (b.succAbove ∘ J'.orderEmbOfFin hJ'card) = (J.erase b).orderEmbOfFin hJerase := by
        apply Finset.orderEmbOfFin_unique hJerase
        · intro x
          have hx := Finset.orderEmbOfFin_mem J' hJ'card x
          simp only [J', Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne b _, hx⟩
        · exact (Fin.strictMono_succAbove b).comp (J'.orderEmbOfFin hJ'card).strictMono
      have hcol2 : ((J.orderEmbOfFin hJcard) ∘ q.succAbove) = (J.erase b).orderEmbOfFin hJerase := by
        apply Finset.orderEmbOfFin_unique hJerase
        · intro x
          refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem J hJcard (q.succAbove x)⟩
          intro heq
          exact Fin.succAbove_ne q x ((J.orderEmbOfFin hJcard).injective heq)
        · exact (J.orderEmbOfFin hJcard).strictMono.comp (Fin.strictMono_succAbove q)
      rw [hrank, minorDet_eq_of_card (M.submatrix Fin.succ b.succAbove) I' J' rfl hJ'card]
      simp only [Matrix.submatrix_apply, hI0]
      congr 1
      congr 1
      ext i j
      simp only [Matrix.submatrix_apply]
      have hrow : I.orderEmbOfFin hIcard i.succ = (I'.orderEmbOfFin rfl i).succ :=
        congrFun hIemb i.succ
      have hcol : J.orderEmbOfFin hJcard (q.succAbove j) = b.succAbove (J'.orderEmbOfFin hJ'card j) :=
        congrFun (hcol2.trans hcol1.symm) j
      rw [hrow, hcol]
  · rw [minorDet, dif_neg hIJ]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    have hcard_b : (Finset.univ.filter fun v : Fin l' => b.succAbove v ∈ J).card = J.card - 1 := by
      have h1 := congrArg Finset.card (hJpre b hb)
      rw [Finset.card_map, Finset.card_erase_of_mem hb] at h1
      exact h1
    have hne : I'.card ≠ (Finset.univ.filter fun v : Fin l' => b.succAbove v ∈ J).card := by
      have : 1 ≤ J.card := Finset.one_le_card.mpr ⟨b, hb⟩
      omega
    rw [minorDet, dif_neg hne, mul_zero]

-- Okada's Minor Summation Theorem for Fmat
theorem pf_Fmat {R : Type*} [CommRing R] :
    ∀ (m k l : ℕ) (hkl : k + l = 2 * m) (M : Matrix (Fin k) (Fin l) R),
      pf (Fmat hkl M) = (-1 : R) ^ (l * (l - 1) / 2) * evenMinorSum M
  | 0, k, l, hkl, M => by
    have hk : k = 0 := by omega
    have hl : l = 0 := by omega
    subst hk; subst hl
    rw [pf_zero]
    simp only [evenMinorSum, minorDet]
    rw [Finset.sum_eq_single_of_mem (∅ : Finset (Fin 0)) (Finset.mem_univ _),
        Finset.sum_eq_single_of_mem (∅ : Finset (Fin 0)) (Finset.mem_univ _)]
    · simp
    · intro J _ hJ; exfalso; exact hJ (Finset.eq_empty_of_isEmpty J)
    · intro I _ hI; exfalso; exact hI (Finset.eq_empty_of_isEmpty I)
  | m' + 1, 0, l, hkl, M => by
    have hl : l = 2 * (m' + 1) := by omega
    rw [pf_succ]
    have hsub : ∀ j : Fin (2 * m' + 1),
        (Fmat hkl M).submatrix (skipZeroAnd j) (skipZeroAnd j) =
          Fmat (k := 0) (l := 2 * m') (by omega) (Matrix.of fun i => Fin.elim0 i) := by
      intro j
      ext x y
      simp only [Matrix.submatrix_apply, Fmat, Matrix.of_apply, Nat.not_lt_zero, ↓reduceDIte]
      have hlt1 : (skipZeroAnd j x).val < (skipZeroAnd j y).val ↔ x.val < y.val :=
        (skipZeroAnd_strictMono j).lt_iff_lt
      have hlt2 : (skipZeroAnd j y).val < (skipZeroAnd j x).val ↔ y.val < x.val :=
        (skipZeroAnd_strictMono j).lt_iff_lt
      simp only [hlt1, hlt2]
    have h0j : ∀ j : Fin (2 * m' + 1), Fmat hkl M 0 j.succ = -1 := by
      intro j
      simp only [Fmat, Matrix.of_apply, Nat.not_lt_zero, ↓reduceDIte, Fin.val_zero, Fin.val_succ,
        Nat.zero_lt_succ, ↓reduceIte]
    have heven0 : ∀ (l0 : ℕ) (N : Matrix (Fin 0) (Fin l0) R), evenMinorSum N = 1 := by
      intro l0 N
      simp only [evenMinorSum]
      rw [Finset.sum_eq_single_of_mem (∅ : Finset (Fin 0)) (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem (∅ : Finset (Fin l0)) (Finset.mem_univ _)]
        · simp [minorDet]
        · intro J _ hJ
          have hne : (∅ : Finset (Fin 0)).card ≠ J.card := by
            intro heq; exact hJ (Finset.card_eq_zero.mp heq.symm)
          unfold minorDet; rw [dif_neg hne, ite_self]
      · intro I _ hI; exfalso; exact hI (Finset.eq_empty_of_isEmpty I)
    have hterm :
        ∑ j : Fin (2 * m' + 1),
          (-1 : R) ^ j.val * Fmat hkl M 0 j.succ *
            pf ((Fmat hkl M).submatrix (skipZeroAnd j) (skipZeroAnd j))
        = (∑ j : Fin (2 * m' + 1), (-1 : R) ^ j.val) *
            ((-1 : R) * (-1 : R) ^ ((2 * m') * (2 * m' - 1) / 2)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h0j j, hsub j, pf_Fmat m' 0 (2 * m') (by omega) _, heven0]
      ring
    rw [hterm, sum_neg_one_pow_odd, one_mul, heven0, mul_one, ← pow_succ']
    apply neg_one_pow_eq_of_mod_two
    have h1 : (2 * m') * (2 * m' - 1) / 2 = m' * (2 * m' - 1) := by
      rw [mul_assoc, Nat.mul_div_right _ (by omega)]
    have h2 : l * (l - 1) / 2 = (m' + 1) * (2 * m' + 1) := by
      rw [hl, show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega, mul_assoc,
        Nat.mul_div_right _ (by omega)]
    rw [h1, h2]
    cases m' with
    | zero => simp
    | succ m'' =>
      have : (m'' + 1 + 1) * (2 * (m'' + 1) + 1) =
          ((m'' + 1) * (2 * (m'' + 1) - 1) + 1) + 2 * (2 * m'' + 2) := by
        have hsub1 : 2 * (m'' + 1) - 1 = 2 * m'' + 1 := by omega
        rw [hsub1]; ring
      rw [this]; omega
  | m' + 1, k' + 1, l, hkl, M => by
    rw [pf_succ]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * m' + 1) => j.val < k')]
    -- Split evenMinorSum M into 0 ∉ I and 0 ∈ I
    have hsplit_rhs :
        evenMinorSum M =
          (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (k' + 1)) => (0 : Fin (k' + 1)) ∉ I),
            ∑ J : Finset (Fin l), if Even (k' + 1 - I.card) then minorDet M I J else 0) +
          (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (k' + 1)) => (0 : Fin (k' + 1)) ∈ I),
            ∑ J : Finset (Fin l), if Even (k' + 1 - I.card) then minorDet M I J else 0) := by
      unfold evenMinorSum
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun I : Finset (Fin (k' + 1)) => (0 : Fin (k' + 1)) ∉ I)]
      simp only [not_not]
    conv_rhs => rw [hsplit_rhs, mul_add]
    apply congrArg₂ (· + ·)
    · -- PART A: j.val < k' corresponds to 0 ∉ I
      cases k' with
      | zero =>
        have hL : (Finset.univ.filter fun j : Fin (2 * m' + 1) => j.val < 0) = ∅ := by
          ext j; simp
        rw [hL, Finset.sum_empty]
        have hR :
            (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (0 + 1)) => (0 : Fin (0 + 1)) ∉ I),
              ∑ J : Finset (Fin l), if Even (0 + 1 - I.card) then minorDet M I J else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro I hI
          have h0not : (0 : Fin (0 + 1)) ∉ I := (Finset.mem_filter.mp hI).2
          have hIemp : I = ∅ := by
            ext x; simp only [Finset.notMem_empty, iff_false]
            have : x = 0 := Fin.ext (by omega)
            subst this; exact h0not
          subst hIemp
          apply Finset.sum_eq_zero; intro J _
          simp
        rw [hR, mul_zero]
      | succ k'' =>
        -- Reindex j ∈ filter (·.val < k'' + 1) to a : Fin (k'' + 1)
        have hreA :
            (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m' + 1) => j.val < k'' + 1),
              (-1 : R) ^ j.val * Fmat hkl M 0 j.succ *
                pf ((Fmat hkl M).submatrix (skipZeroAnd j) (skipZeroAnd j)))
            = (-1 : R) ^ (l * (l - 1) / 2) *
                ∑ a : Fin (k'' + 1),
                  (-1 : R) ^ a.val *
                    evenMinorSum (Matrix.of fun (u : Fin k'') (v : Fin l) =>
                      (if u.val < a.val then (-1 : R) else 1) * M (skipZeroAndRow a u) v) := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_nbij (fun a : Fin (k'' + 1) => (⟨a.val, by omega⟩ : Fin (2 * m' + 1)))
            ?_ ?_ ?_ ?_
          · intro a _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact a.isLt
          · intro a₁ _ a₂ _ h
            have hv : a₁.val = a₂.val := congrArg (fun x : Fin (2 * m' + 1) => x.val) h
            exact Fin.ext hv
          · intro j hj
            have hlt : j.val < k'' + 1 := (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro a _
            set j : Fin (2 * m' + 1) := ⟨a.val, by omega⟩
            have h0j : Fmat hkl M 0 j.succ = 1 := by
              dsimp only [Fmat, Matrix.of_apply, j]
              rw [dif_pos (by simp), dif_pos (by simp; omega), if_pos (by simp)]
            let Ma : Matrix (Fin k'') (Fin l) R :=
              Matrix.of fun u v => (if u.val < a.val then (-1 : R) else 1) * M (skipZeroAndRow a u) v
            have hsubA : (Fmat hkl M).submatrix (skipZeroAnd j) (skipZeroAnd j) =
                Fmat (k := k'') (l := l) (by omega) Ma := by
              ext x y
              simp only [Matrix.submatrix_apply, Fmat, Matrix.of_apply]
              have hxk : (skipZeroAnd j x).val < k'' + 1 + 1 ↔ x.val < k'' := by
                rw [skipZeroAnd_val]; dsimp only [j]; split_ifs <;> omega
              have hyk : (skipZeroAnd j y).val < k'' + 1 + 1 ↔ y.val < k'' := by
                rw [skipZeroAnd_val]; dsimp only [j]; split_ifs <;> omega
              by_cases hx : x.val < k''
              · rw [dif_pos (hxk.mpr hx), dif_pos hx]
                by_cases hy : y.val < k''
                · rw [dif_pos (hyk.mpr hy), dif_pos hy]
                  have hlt1 : (skipZeroAnd j x).val < (skipZeroAnd j y).val ↔ x.val < y.val :=
                    (skipZeroAnd_strictMono j).lt_iff_lt
                  have hlt2 : (skipZeroAnd j y).val < (skipZeroAnd j x).val ↔ y.val < x.val :=
                    (skipZeroAnd_strictMono j).lt_iff_lt
                  simp only [hlt1, hlt2]
                · rw [dif_neg (fun h => hy (hyk.mp h)), dif_neg hy]
                  dsimp only [Ma, Matrix.of_apply]
                  have hxrow : (⟨(skipZeroAnd j x).val, hxk.mpr hx⟩ : Fin (k'' + 1 + 1)) =
                      skipZeroAndRow a ⟨x.val, hx⟩ := by
                    apply Fin.ext; rw [skipZeroAnd_val, skipZeroAndRow_val]
                  have hycol : (skipZeroAnd j y).val - (k'' + 1 + 1) = y.val - k'' := by
                    rw [skipZeroAnd_val]; dsimp only [j]; rw [if_neg (by omega)]; omega
                  have hyfin : (⟨(skipZeroAnd j y).val - (k'' + 1 + 1), by omega⟩ : Fin l) =
                      ⟨y.val - k'', by omega⟩ := Fin.ext hycol
                  rw [hxrow, hyfin, hycol]
                  rw [skipZeroAnd_val]; dsimp only [j]
                  split_ifs with hxa
                  · have hexp : x.val + 1 + (y.val - k'') = (x.val + (y.val - k'')) + 1 := by omega
                    rw [hexp, pow_succ]; ring
                  · have hexp : x.val + 2 + (y.val - k'') = (x.val + (y.val - k'')) + 2 := by omega
                    rw [hexp, pow_add]; norm_num
              · rw [dif_neg (fun h => hx (hxk.mp h)), dif_neg hx]
                by_cases hy : y.val < k''
                · rw [dif_pos (hyk.mpr hy), dif_pos hy]
                  dsimp only [Ma, Matrix.of_apply]
                  have hyrow : (⟨(skipZeroAnd j y).val, hyk.mpr hy⟩ : Fin (k'' + 1 + 1)) =
                      skipZeroAndRow a ⟨y.val, hy⟩ := by
                    apply Fin.ext; rw [skipZeroAnd_val, skipZeroAndRow_val]
                  have hxcol : (skipZeroAnd j x).val - (k'' + 1 + 1) = x.val - k'' := by
                    rw [skipZeroAnd_val]; dsimp only [j]; rw [if_neg (by omega)]; omega
                  have hxfin : (⟨(skipZeroAnd j x).val - (k'' + 1 + 1), by omega⟩ : Fin l) =
                      ⟨x.val - k'', by omega⟩ := Fin.ext hxcol
                  rw [hyrow, hxfin, hxcol]
                  rw [skipZeroAnd_val]; dsimp only [j]
                  split_ifs with hya
                  · have hexp : y.val + 1 + (x.val - k'') = (y.val + (x.val - k'')) + 1 := by omega
                    rw [hexp, pow_succ]; ring
                  · have hexp : y.val + 2 + (x.val - k'') = (y.val + (x.val - k'')) + 2 := by omega
                    rw [hexp, pow_add]; norm_num
                · rw [dif_neg (fun h => hy (hyk.mp h)), dif_neg hy]
                  have hlt1 : (skipZeroAnd j x).val < (skipZeroAnd j y).val ↔ x.val < y.val :=
                    (skipZeroAnd_strictMono j).lt_iff_lt
                  have hlt2 : (skipZeroAnd j y).val < (skipZeroAnd j x).val ↔ y.val < x.val :=
                    (skipZeroAnd_strictMono j).lt_iff_lt
                  simp only [hlt1, hlt2]
            rw [h0j, mul_one, hsubA, pf_Fmat m' k'' l (by omega) Ma]
            dsimp only [j]; ring
        rw [hreA]
        congr 1
        -- Rewrite each inner evenMinorSum as a sum over I : Finset (Fin (k'' + 2)) with 0 ∉ I ∧ a.succ ∉ I
        have hinner : ∀ a : Fin (k'' + 1),
            (-1 : R) ^ a.val *
              evenMinorSum (Matrix.of fun (u : Fin k'') (v : Fin l) =>
                (if u.val < a.val then (-1 : R) else 1) * M (skipZeroAndRow a u) v)
            = ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (k'' + 2)) => (0 : Fin (k'' + 2)) ∉ I),
                if a.succ ∉ I then
                  (-1 : R) ^ (a.val + (I.filter (· < a.succ)).card) *
                    ∑ J : Finset (Fin l), if Even (k'' + 2 - I.card) then minorDet M I J else 0
                else 0 := by
          intro a
          unfold evenMinorSum
          rw [Finset.mul_sum]
          have hmap :
              (∑ I' : Finset (Fin k''),
                (-1 : R) ^ a.val *
                  ∑ J : Finset (Fin l),
                    if Even (k'' - I'.card) then
                      minorDet (Matrix.of fun (u : Fin k'') (v : Fin l) =>
                        (if u.val < a.val then (-1 : R) else 1) * M (skipZeroAndRow a u) v) I' J
                    else 0)
              = ∑ I ∈ (Finset.univ.filter (fun I : Finset (Fin (k'' + 2)) =>
                  (0 : Fin (k'' + 2)) ∉ I)).filter (fun I => a.succ ∉ I),
                  (-1 : R) ^ (a.val + (I.filter (· < a.succ)).card) *
                    ∑ J : Finset (Fin l), if Even (k'' + 2 - I.card) then minorDet M I J else 0 := by
            refine Finset.sum_nbij (fun I' => I'.map (skipZeroAndRow a).toEmbedding) ?_ ?_ ?_ ?_
            · intro I' _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                skipZeroAndRow_toEmb_apply]
              constructor
              · rintro ⟨u, _, hu⟩; exact Fin.succ_ne_zero _ hu
              · rintro ⟨u, _, hu⟩; exact Fin.succAbove_ne a u (Fin.succ_injective _ hu)
            · intro I₁ _ I₂ _ h
              exact Finset.map_injective _ h
            · intro I hI
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hI
              rcases hI with ⟨h0not, hanot⟩
              let I' : Finset (Fin k'') := Finset.univ.filter fun u => skipZeroAndRow a u ∈ I
              refine ⟨I', Finset.mem_univ _, ?_⟩
              ext x
              simp only [Finset.mem_map, skipZeroAndRow_toEmb_apply]
              constructor
              · rintro ⟨u, hu, rfl⟩; exact (Finset.mem_filter.mp hu).2
              · intro hxI
                have hx0 : x ≠ 0 := fun h => h0not (h ▸ hxI)
                obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.mpr hx0
                have hya : y ≠ a := fun h => hanot (h ▸ hxI)
                obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hya
                exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxI⟩, rfl⟩
            · intro I' _
              set I : Finset (Fin (k'' + 2)) := I'.map (skipZeroAndRow a).toEmbedding
              have hcardI : I.card = I'.card := Finset.card_map _
              have hleI : I'.card ≤ k'' := by
                have := Finset.card_le_univ I'; simpa using this
              have heven_iff : Even (k'' - I'.card) ↔ Even (k'' + 2 - I.card) := by
                rw [hcardI, show k'' + 2 - I'.card = (k'' - I'.card) + 2 by omega]
                simp [Nat.even_add]
              have hfilt : (I.filter (· < a.succ)).card = (I'.filter (fun u => u.val < a.val)).card := by
                have heq : I.filter (· < a.succ) =
                    (I'.filter (fun u => u.val < a.val)).map (skipZeroAndRow a).toEmbedding := by
                  ext x
                  simp only [I, Finset.mem_filter, Finset.mem_map, skipZeroAndRow_toEmb_apply]
                  constructor
                  · rintro ⟨⟨u, hu, rfl⟩, hlt⟩
                    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
                    have hlt' : (skipZeroAndRow a u).val < a.succ.val := Fin.lt_def.mp hlt
                    rw [skipZeroAndRow_val, Fin.val_succ] at hlt'
                    by_contra hge; rw [if_neg hge] at hlt'; omega
                  · rintro ⟨u, ⟨hu, hlt⟩, rfl⟩
                    refine ⟨⟨u, hu, rfl⟩, ?_⟩
                    apply Fin.lt_def.mpr
                    have hval : ((a.succAbove u).succ).val = (skipZeroAndRow a u).val := rfl
                    rw [hval, skipZeroAndRow_val, if_pos hlt, Fin.val_succ]; omega
                rw [heq, Finset.card_map]
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun J _ => ?_
              by_cases hev : Even (k'' - I'.card)
              · rw [if_pos hev, if_pos (heven_iff.mp hev)]
                have hMrow :
                    (Matrix.of fun (u : Fin k'') (v : Fin l) =>
                      (if u.val < a.val then (-1 : R) else 1) * M (skipZeroAndRow a u) v)
                    = Matrix.of fun u v =>
                        (if u.val < a.val then (-1 : R) else 1) *
                          (M.submatrix (skipZeroAndRow a) (OrderIso.refl (Fin l)).toOrderEmbedding) u v := by
                  ext u v; rfl
                rw [hMrow, minorDet_rowScale, prod_ite_neg_one, minorDet_submatrix_orderEmb]
                have hJmap : J.map (OrderIso.refl (Fin l)).toOrderEmbedding.toEmbedding = J := by
                  ext x; simp
                rw [hJmap, ← hfilt, pow_add]; ring
              · rw [if_neg hev, if_neg (fun h => hev (heven_iff.mpr h)), mul_zero, mul_zero]
          rw [hmap, Finset.sum_filter]
        simp_rw [hinner]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun I hI => ?_
        have h0not : (0 : Fin (k'' + 2)) ∉ I := (Finset.mem_filter.mp hI).2
        by_cases hev : Even (k'' + 2 - I.card)
        · -- Factor out the inner sum and evaluate the alternating sum of signs over S_I
          set S_I : Finset (Fin (k'' + 1)) := Finset.univ.filter fun a => a.succ ∉ I
          have hcoef :
              ∑ a : Fin (k'' + 1),
                (if a.succ ∉ I then
                  (-1 : R) ^ (a.val + (I.filter (· < a.succ)).card) *
                    ∑ J : Finset (Fin l), if Even (k'' + 2 - I.card) then minorDet M I J else 0
                else 0)
              = (∑ a ∈ S_I, (-1 : R) ^ (S_I.filter (· < a)).card) *
                  ∑ J : Finset (Fin l), if Even (k'' + 2 - I.card) then minorDet M I J else 0 := by
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr rfl fun a ha => ?_
            congr 1
            -- Show a.val = (I.filter (· < a.succ)).card + (S_I.filter (· < a)).card
            have hpart : a.val = (I.filter (· < a.succ)).card + (S_I.filter (· < a)).card := by
              have htot : (Finset.univ.filter (· < a)).card = a.val := by
                have : Finset.univ.filter (· < a) = Finset.Iio a := by ext b; simp
                rw [this, Fin.card_Iio]
              have hdisj :
                  (Finset.univ.filter (· < a)).card =
                    ((Finset.univ.filter (· < a)).filter (fun b => b.succ ∈ I)).card +
                    ((Finset.univ.filter (· < a)).filter (fun b => b.succ ∉ I)).card :=
                (Finset.card_filter_add_card_filter_not _).symm
              have h1 : ((Finset.univ.filter (· < a)).filter (fun b => b.succ ∈ I)).card =
                  (I.filter (· < a.succ)).card := by
                have heq : I.filter (· < a.succ) =
                    ((Finset.univ.filter (· < a)).filter (fun b => b.succ ∈ I)).map
                      (finSuccOrderEmb (k'' + 1)).toEmbedding := by
                  ext x
                  simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
                    finSuccOrderEmb_toEmb_apply]
                  constructor
                  · rintro ⟨hxI, hlt⟩
                    have hx0 : x ≠ 0 := fun h => h0not (h ▸ hxI)
                    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr hx0
                    exact ⟨b, ⟨Fin.succ_lt_succ_iff.mp hlt, hxI⟩, rfl⟩
                  · rintro ⟨b, ⟨hba, hbI⟩, rfl⟩
                    exact ⟨hbI, Fin.succ_lt_succ_iff.mpr hba⟩
                rw [heq, Finset.card_map]
              have h2 : (Finset.univ.filter (· < a)).filter (fun b => b.succ ∉ I) =
                  S_I.filter (· < a) := by
                ext b; simp only [S_I, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
              rw [← htot, hdisj, h1, h2]
            apply neg_one_pow_eq_of_mod_two
            omega
          rw [hcoef]
          have hSIcard : S_I.card = k'' + 1 - I.card := by
            have htot : (Finset.univ : Finset (Fin (k'' + 1))).card =
                (Finset.univ.filter (fun a : Fin (k'' + 1) => a.succ ∈ I)).card +
                (Finset.univ.filter (fun a : Fin (k'' + 1) => a.succ ∉ I)).card :=
              (Finset.card_filter_add_card_filter_not _).symm
            have hIeq : I = (Finset.univ.filter (fun a : Fin (k'' + 1) => a.succ ∈ I)).map
                (finSuccOrderEmb (k'' + 1)).toEmbedding := by
              ext x
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                finSuccOrderEmb_toEmb_apply]
              constructor
              · intro hxI
                have hx0 : x ≠ 0 := fun h => h0not (h ▸ hxI)
                obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr hx0
                exact ⟨b, hxI, rfl⟩
              · rintro ⟨b, hbI, rfl⟩; exact hbI
            have hIc : I.card = (Finset.univ.filter (fun a : Fin (k'' + 1) => a.succ ∈ I)).card := by
              conv_lhs => rw [hIeq]
              exact Finset.card_map _
            simp only [Finset.card_univ, Fintype.card_fin] at htot
            dsimp only [S_I]; omega
          have hI_le : I.card ≤ k'' + 1 := by
            have hsub : I ⊆ Finset.univ.erase 0 := by
              intro x hx; exact Finset.mem_erase.mpr ⟨fun h => h0not (h ▸ hx), Finset.mem_univ x⟩
            have := Finset.card_le_card hsub
            simp at this; omega
          have hodd : Odd S_I.card := by
            rw [hSIcard]
            rcases hev with ⟨t, ht⟩
            have : k'' + 1 - I.card = 2 * (t - 1) + 1 := by omega
            exact ⟨t - 1, this⟩
          rw [sum_neg_one_pow_rank_odd S_I hodd, one_mul]
        · simp only [if_neg hev, Finset.sum_const_zero, mul_zero, ite_self]
    · -- PART B: ¬ j.val < k' corresponds to 0 ∈ I
      cases l with
      | zero =>
        have hL : (Finset.univ.filter fun j : Fin (2 * m' + 1) => ¬ j.val < k') = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_not]; omega
        rw [hL, Finset.sum_empty]
        have hR :
            (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (k' + 1)) => (0 : Fin (k' + 1)) ∈ I),
              ∑ J : Finset (Fin 0), if Even (k' + 1 - I.card) then minorDet M I J else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro I hI
          have h0in : (0 : Fin (k' + 1)) ∈ I := (Finset.mem_filter.mp hI).2
          apply Finset.sum_eq_zero; intro J _
          have hJ0 : J.card = 0 := by rw [Finset.eq_empty_of_isEmpty J]; simp
          have hIpos : 0 < I.card := Finset.card_pos.mpr ⟨0, h0in⟩
          have hne : I.card ≠ J.card := by omega
          simp [minorDet, hne]
        rw [hR, mul_zero]
      | succ l' =>
        have hreB :
            (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m' + 1) => ¬ j.val < k'),
              (-1 : R) ^ j.val * Fmat hkl M 0 j.succ *
                pf ((Fmat hkl M).submatrix (skipZeroAnd j) (skipZeroAnd j)))
            = (-1 : R) ^ ((l' + 1) * l' / 2) *
                ∑ b : Fin (l' + 1),
                  M 0 b *
                    evenMinorSum (Matrix.of fun (u : Fin k') (v : Fin l') =>
                      (if v.val < b.val then (-1 : R) else 1) * M u.succ (b.succAbove v)) := by
          rw [Finset.mul_sum]
          symm
          refine Finset.sum_nbij (fun b : Fin (l' + 1) => (⟨k' + b.val, by omega⟩ : Fin (2 * m' + 1)))
            ?_ ?_ ?_ ?_
          · intro b _; simp
          · intro b₁ _ b₂ _ h
            have := congrArg Fin.val h; dsimp only at this; apply Fin.ext; omega
          · intro j hj
            have hge : k' ≤ j.val := Nat.not_lt.mp (Finset.mem_filter.mp hj).2
            exact ⟨⟨j.val - k', by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
          · intro b _
            set j : Fin (2 * m' + 1) := ⟨k' + b.val, by omega⟩
            have h0j : Fmat hkl M 0 j.succ = (-1 : R) ^ b.val * M 0 b := by
              dsimp only [Fmat, Matrix.of_apply, j]
              rw [dif_pos (by simp), dif_neg (by simp)]
              have hsub1 : (⟨k' + b.val, by omega⟩ : Fin (2 * m' + 1)).succ.val - (k' + 1) = b.val := by
                simp
              simp only [Fin.val_zero, zero_add, hsub1, Fin.eta]
              rfl
            let Mb : Matrix (Fin k') (Fin l') R :=
              Matrix.of fun u v => (if v.val < b.val then (-1 : R) else 1) * M u.succ (b.succAbove v)
            have hsubB : (Fmat hkl M).submatrix (skipZeroAnd j) (skipZeroAnd j) =
                Fmat (k := k') (l := l') (by omega) Mb := by
              ext x y
              simp only [Matrix.submatrix_apply, Fmat, Matrix.of_apply]
              have hxk : (skipZeroAnd j x).val < k' + 1 ↔ x.val < k' := by
                rw [skipZeroAnd_val]; dsimp only [j]; split_ifs <;> omega
              have hyk : (skipZeroAnd j y).val < k' + 1 ↔ y.val < k' := by
                rw [skipZeroAnd_val]; dsimp only [j]; split_ifs <;> omega
              by_cases hx : x.val < k'
              · rw [dif_pos (hxk.mpr hx), dif_pos hx]
                by_cases hy : y.val < k'
                · rw [dif_pos (hyk.mpr hy), dif_pos hy]
                  have hlt1 : (skipZeroAnd j x).val < (skipZeroAnd j y).val ↔ x.val < y.val :=
                    (skipZeroAnd_strictMono j).lt_iff_lt
                  have hlt2 : (skipZeroAnd j y).val < (skipZeroAnd j x).val ↔ y.val < x.val :=
                    (skipZeroAnd_strictMono j).lt_iff_lt
                  simp only [hlt1, hlt2]
                · rw [dif_neg (fun h => hy (hyk.mp h)), dif_neg hy]
                  dsimp only [Mb, Matrix.of_apply]
                  have hxval : (skipZeroAnd j x).val = x.val + 1 := by
                    rw [skipZeroAnd_val]; dsimp only [j]; rw [if_pos (by omega)]
                  have hxfin : (⟨(skipZeroAnd j x).val, hxk.mpr hx⟩ : Fin (k' + 1)) =
                      (⟨x.val, hx⟩ : Fin k').succ := Fin.ext (by simp [hxval])
                  have hyval : (skipZeroAnd j y).val - (k' + 1) =
                      (b.succAbove ⟨y.val - k', by omega⟩).val := by
                    rw [skipZeroAnd_val, finSuccAbove_val]; dsimp only [j]
                    split_ifs <;> omega
                  have hyfin : (⟨(skipZeroAnd j y).val - (k' + 1), by omega⟩ : Fin (l' + 1)) =
                      b.succAbove ⟨y.val - k', by omega⟩ := Fin.ext hyval
                  rw [hxfin, hyfin, hxval, hyval, finSuccAbove_val]
                  dsimp only
                  split_ifs with hvb
                  · have hexp : x.val + 1 + (y.val - k') = (x.val + (y.val - k')) + 1 := by omega
                    rw [hexp, pow_succ]; ring
                  · have hexp : x.val + 1 + (y.val - k' + 1) = (x.val + (y.val - k')) + 2 := by omega
                    rw [hexp, pow_add]; norm_num
              · rw [dif_neg (fun h => hx (hxk.mp h)), dif_neg hx]
                by_cases hy : y.val < k'
                · rw [dif_pos (hyk.mpr hy), dif_pos hy]
                  dsimp only [Mb, Matrix.of_apply]
                  have hyval : (skipZeroAnd j y).val = y.val + 1 := by
                    rw [skipZeroAnd_val]; dsimp only [j]; rw [if_pos (by omega)]
                  have hyfin : (⟨(skipZeroAnd j y).val, hyk.mpr hy⟩ : Fin (k' + 1)) =
                      (⟨y.val, hy⟩ : Fin k').succ := Fin.ext (by simp [hyval])
                  have hxval : (skipZeroAnd j x).val - (k' + 1) =
                      (b.succAbove ⟨x.val - k', by omega⟩).val := by
                    rw [skipZeroAnd_val, finSuccAbove_val]; dsimp only [j]
                    split_ifs <;> omega
                  have hxfin : (⟨(skipZeroAnd j x).val - (k' + 1), by omega⟩ : Fin (l' + 1)) =
                      b.succAbove ⟨x.val - k', by omega⟩ := Fin.ext hxval
                  rw [hyfin, hxfin, hyval, hxval, finSuccAbove_val]
                  dsimp only
                  split_ifs with hvb
                  · have hexp : y.val + 1 + (x.val - k') = (y.val + (x.val - k')) + 1 := by omega
                    rw [hexp, pow_succ]; ring
                  · have hexp : y.val + 1 + (x.val - k' + 1) = (y.val + (x.val - k')) + 2 := by omega
                    rw [hexp, pow_add]; norm_num
                · rw [dif_neg (fun h => hy (hyk.mp h)), dif_neg hy]
                  have hlt1 : (skipZeroAnd j x).val < (skipZeroAnd j y).val ↔ x.val < y.val :=
                    (skipZeroAnd_strictMono j).lt_iff_lt
                  have hlt2 : (skipZeroAnd j y).val < (skipZeroAnd j x).val ↔ y.val < x.val :=
                    (skipZeroAnd_strictMono j).lt_iff_lt
                  simp only [hlt1, hlt2]
            rw [h0j, hsubB, pf_Fmat m' k' l' (by omega) Mb]
            have hsign_eq :
                (-1 : R) ^ j.val * (-1 : R) ^ b.val * (-1 : R) ^ (l' * (l' - 1) / 2) =
                  (-1 : R) ^ ((l' + 1) * l' / 2) := by
              rw [← pow_add, ← pow_add]
              apply neg_one_pow_eq_of_mod_two
              have htri : (l' + 1) * l' / 2 = l' * (l' - 1) / 2 + l' := by
                cases l' with
                | zero => simp
                | succ l'' =>
                  have : (l'' + 1 + 1) * (l'' + 1) = (l'' + 1) * l'' + 2 * (l'' + 1) := by ring
                  rw [this, show l'' + 1 - 1 = l'' by omega]
                  omega
              dsimp only [j]
              rw [htri]
              omega
            calc
              (-1 : R) ^ ((l' + 1) * l' / 2) * (M 0 b * evenMinorSum Mb)
                  = ((-1 : R) ^ j.val * (-1 : R) ^ b.val * (-1 : R) ^ (l' * (l' - 1) / 2)) *
                      (M 0 b * evenMinorSum Mb) := by rw [hsign_eq]
              _ = (-1 : R) ^ j.val * ((-1 : R) ^ b.val * M 0 b) *
                    ((-1 : R) ^ (l' * (l' - 1) / 2) * evenMinorSum Mb) := by ring
        rw [hreB]
        simp only [Nat.add_sub_cancel]
        congr 1
        -- Rewrite the RHS sum over I with 0 ∈ I as a sum over I' : Finset (Fin k')
        have hreI :
            (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (k' + 1)) => (0 : Fin (k' + 1)) ∈ I),
              ∑ J : Finset (Fin (l' + 1)), if Even (k' + 1 - I.card) then minorDet M I J else 0)
            = ∑ I' : Finset (Fin k'),
                ∑ J : Finset (Fin (l' + 1)),
                  if Even (k' - I'.card) then
                    minorDet M (insert 0 (I'.map (finSuccOrderEmb k').toEmbedding)) J
                  else 0 := by
          symm
          refine Finset.sum_nbij (fun I' => insert 0 (I'.map (finSuccOrderEmb k').toEmbedding))
            ?_ ?_ ?_ ?_
          · intro I' _; simp
          · intro I₁ _ I₂ _ h
            ext u
            have hmem := Finset.ext_iff.mp h u.succ
            simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map,
              finSuccOrderEmb_toEmb_apply, Fin.succ_inj, exists_eq_right] at hmem
            exact hmem
          · intro I hI
            have h0in : (0 : Fin (k' + 1)) ∈ I := (Finset.mem_filter.mp hI).2
            let I' : Finset (Fin k') := Finset.univ.filter fun u => u.succ ∈ I
            refine ⟨I', Finset.mem_univ _, ?_⟩
            ext x
            simp only [I', Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, finSuccOrderEmb_toEmb_apply]
            constructor
            · rintro (rfl | ⟨u, hu, rfl⟩)
              · exact h0in
              · exact hu
            · intro hx
              by_cases hx0 : x = 0
              · left; exact hx0
              · right; obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr hx0; exact ⟨u, hx, rfl⟩
          · intro I' _
            have h0not : (0 : Fin (k' + 1)) ∉ I'.map (finSuccOrderEmb k').toEmbedding := by
              simp [finSuccOrderEmb_toEmb_apply]
            have hcard : (insert 0 (I'.map (finSuccOrderEmb k').toEmbedding)).card = I'.card + 1 := by
              rw [Finset.card_insert_of_notMem h0not, Finset.card_map]
            rw [hcard, Nat.add_sub_add_right]
        rw [hreI]
        -- Expand each minorDet on RHS by minorDet_laplace_zero, then swap sums to match LHS
        have hLHS :
            (∑ b : Fin (l' + 1),
              M 0 b *
                evenMinorSum (Matrix.of fun (u : Fin k') (v : Fin l') =>
                  (if v.val < b.val then (-1 : R) else 1) * M u.succ (b.succAbove v)))
            = ∑ b : Fin (l' + 1),
                ∑ I' : Finset (Fin k'),
                  ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (l' + 1)) => b ∈ J),
                    if Even (k' - I'.card) then
                      (-1 : R) ^ (J.filter (· < b)).card * M 0 b *
                        minorDet (M.submatrix Fin.succ b.succAbove) I'
                          (Finset.univ.filter fun v : Fin l' => b.succAbove v ∈ J)
                    else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          unfold evenMinorSum
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun I' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun J' => insert b (J'.map (finSuccAboveOrderEmb b).toEmbedding))
            ?_ ?_ ?_ ?_
          · intro J' _; simp
          · intro J₁ _ J₂ _ h
            ext v
            have hmem := Finset.ext_iff.mp h (b.succAbove v)
            simp only [Finset.mem_insert, Fin.succAbove_ne, false_or, Finset.mem_map,
              finSuccAboveOrderEmb_toEmb_apply] at hmem
            constructor
            · intro hv; rcases hmem.mp ⟨v, hv, rfl⟩ with ⟨w, hw, heq⟩
              exact (Fin.succAbove_right_injective heq) ▸ hw
            · intro hv; rcases hmem.mpr ⟨v, hv, rfl⟩ with ⟨w, hw, heq⟩
              exact (Fin.succAbove_right_injective heq) ▸ hw
          · intro J hJ
            have hbJ : b ∈ J := (Finset.mem_filter.mp hJ).2
            let J' : Finset (Fin l') := Finset.univ.filter fun v => b.succAbove v ∈ J
            refine ⟨J', Finset.mem_univ _, ?_⟩
            ext y
            simp only [J', Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, finSuccAboveOrderEmb_toEmb_apply]
            constructor
            · rintro (rfl | ⟨v, hv, rfl⟩)
              · exact hbJ
              · exact hv
            · intro hy
              by_cases hyb : y = b
              · left; exact hyb
              · right; obtain ⟨v, rfl⟩ := Fin.exists_succAbove_eq hyb; exact ⟨v, hy, rfl⟩
          · intro J' _
            set J : Finset (Fin (l' + 1)) := insert b (J'.map (finSuccAboveOrderEmb b).toEmbedding)
            have hpre : (Finset.univ.filter fun v : Fin l' => b.succAbove v ∈ J) = J' := by
              ext v
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.succAbove_ne, false_or, Finset.mem_map, finSuccAboveOrderEmb_toEmb_apply]
              constructor
              · rintro ⟨w, hw, heq⟩; exact (Fin.succAbove_right_injective heq) ▸ hw
              · intro hv; exact ⟨v, hv, rfl⟩
            have hfilt : (J.filter (· < b)).card = (J'.filter (fun v => v.val < b.val)).card := by
              have heq : J.filter (· < b) =
                  (J'.filter (fun v => v.val < b.val)).map (finSuccAboveOrderEmb b).toEmbedding := by
                ext y
                simp only [J, Finset.mem_filter, Finset.mem_insert, Finset.mem_map,
                  finSuccAboveOrderEmb_toEmb_apply]
                constructor
                · rintro ⟨rfl | ⟨v, hv, rfl⟩, hlt⟩
                  · exact (lt_irrefl _ hlt).elim
                  · refine ⟨v, ⟨hv, ?_⟩, rfl⟩
                    have hlt' : (b.succAbove v).val < b.val := Fin.lt_def.mp hlt
                    rw [finSuccAbove_val] at hlt'
                    by_contra hge; rw [if_neg hge] at hlt'; omega
                · rintro ⟨v, ⟨hv, hlt⟩, rfl⟩
                  refine ⟨Or.inr ⟨v, hv, rfl⟩, ?_⟩
                  apply Fin.lt_def.mpr
                  rw [finSuccAbove_val, if_pos hlt]; exact hlt
              rw [heq, Finset.card_map]
            rw [hpre]
            by_cases hev : Even (k' - I'.card)
            · rw [if_pos hev, if_pos hev]
              have hMcol :
                  (Matrix.of fun (u : Fin k') (v : Fin l') =>
                    (if v.val < b.val then (-1 : R) else 1) * M u.succ (b.succAbove v))
                  = Matrix.of fun u v =>
                      (if v.val < b.val then (-1 : R) else 1) * (M.submatrix Fin.succ b.succAbove) u v := by
                ext u v; rfl
              rw [hMcol, minorDet_colScale, prod_ite_neg_one, ← hfilt]; ring
            · rw [if_neg hev, if_neg hev, mul_zero]
        rw [hLHS, Finset.sum_comm]
        refine Finset.sum_congr rfl fun I' _ => ?_
        by_cases hev : Even (k' - I'.card)
        · simp only [if_pos hev]
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [minorDet_laplace_zero]
          simp only [Finset.sum_ite_mem, Finset.univ_inter]
        · simp only [if_neg hev, Finset.sum_const_zero]

-- Bordered matrix M0 = [[1, 0], [0, M]]
def M0mat {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

lemma evenMinorSum_M0mat {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    evenMinorSum (M0mat M) = minorSum M := by
  unfold evenMinorSum minorSum
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun I : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ I)]
  -- Part 1: 0 ∈ I (only 0 ∈ J survives)
  have h1 :
      (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ I),
        ∑ J : Finset (Fin (n + 1)), if Even (n + 1 - I.card) then minorDet (M0mat M) I J else 0)
      = ∑ I' : Finset (Fin n), ∑ J' : Finset (Fin n),
          if Even (n - I'.card) then minorDet M I' J' else 0 := by
    symm
    refine Finset.sum_nbij (fun I' => insert 0 (I'.map (finSuccOrderEmb n).toEmbedding))
      ?_ ?_ ?_ ?_
    · intro I' _; simp
    · intro I₁ _ I₂ _ h
      ext u
      have hmem := Finset.ext_iff.mp h u.succ
      simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map,
        finSuccOrderEmb_toEmb_apply, Fin.succ_inj, exists_eq_right] at hmem
      exact hmem
    · intro I hI
      have h0in : (0 : Fin (n + 1)) ∈ I := (Finset.mem_filter.mp hI).2
      let I' : Finset (Fin n) := Finset.univ.filter fun u => u.succ ∈ I
      refine ⟨I', Finset.mem_univ _, ?_⟩
      ext x
      simp only [I', Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, finSuccOrderEmb_toEmb_apply]
      constructor
      · rintro (rfl | ⟨u, hu, rfl⟩); exact h0in; exact hu
      · intro hx
        by_cases hx0 : x = 0
        · left; exact hx0
        · right; obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr hx0; exact ⟨u, hx, rfl⟩
    · intro I' _
      have h0not : (0 : Fin (n + 1)) ∉ I'.map (finSuccOrderEmb n).toEmbedding := by
        simp [finSuccOrderEmb_toEmb_apply]
      have hcardI : (insert 0 (I'.map (finSuccOrderEmb n).toEmbedding)).card = I'.card + 1 := by
        rw [Finset.card_insert_of_notMem h0not, Finset.card_map]
      rw [hcardI, Nat.add_sub_add_right]
      -- Split J into 0 ∈ J and 0 ∉ J
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ J)]
      have hJzero :
          (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ J),
            if Even (n - I'.card) then
              minorDet (M0mat M) (insert 0 (I'.map (finSuccOrderEmb n).toEmbedding)) J
            else 0) = 0 := by
        apply Finset.sum_eq_zero; intro J hJ
        have h0J : (0 : Fin (n + 1)) ∉ J := (Finset.mem_filter.mp hJ).2
        split_ifs
        · rw [minorDet_laplace_zero]
          apply Finset.sum_eq_zero; intro b hb
          have hb0 : b ≠ 0 := fun h => h0J (h ▸ hb)
          obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hb0
          simp [M0mat]
        · rfl
      rw [hJzero, add_zero]
      refine Finset.sum_nbij (fun J' => insert 0 (J'.map (finSuccOrderEmb n).toEmbedding))
        ?_ ?_ ?_ ?_
      · intro J' _; simp
      · intro J₁ _ J₂ _ h
        ext u
        have hmem := Finset.ext_iff.mp h u.succ
        simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map,
          finSuccOrderEmb_toEmb_apply, Fin.succ_inj, exists_eq_right] at hmem
        exact hmem
      · intro J hJ
        have h0in : (0 : Fin (n + 1)) ∈ J := (Finset.mem_filter.mp hJ).2
        let J' : Finset (Fin n) := Finset.univ.filter fun u => u.succ ∈ J
        refine ⟨J', Finset.mem_univ _, ?_⟩
        ext x
        simp only [J', Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, finSuccOrderEmb_toEmb_apply]
        constructor
        · rintro (rfl | ⟨u, hu, rfl⟩); exact h0in; exact hu
        · intro hx
          by_cases hx0 : x = 0
          · left; exact hx0
          · right; obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr hx0; exact ⟨u, hx, rfl⟩
      · intro J' _
        split_ifs
        · rw [minorDet_laplace_zero]
          rw [Finset.sum_eq_single (0 : Fin (n + 1))]
          · have hlt0 : ((insert 0 (J'.map (finSuccOrderEmb n).toEmbedding)).filter (· < 0)).card = 0 := by
              simp
            have hpre0 : (Finset.univ.filter fun v : Fin n =>
                (0 : Fin (n + 1)).succAbove v ∈ insert 0 (J'.map (finSuccOrderEmb n).toEmbedding)) = J' := by
              ext v
              simp [finSuccOrderEmb_toEmb_apply]
            have hsub0 : (M0mat M).submatrix Fin.succ (0 : Fin (n + 1)).succAbove = M := by
              ext i j; simp [M0mat, Fin.succAbove_zero]
            rw [hlt0, pow_zero, one_mul, hpre0, hsub0]
            simp [M0mat]
          · intro b _ hb0
            obtain ⟨b', rfl⟩ := Fin.exists_succ_eq.mpr hb0
            simp [M0mat]
          · simp
        · rfl
  -- Part 2: 0 ∉ I (only 0 ∉ J survives)
  have h2 :
      (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ I),
        ∑ J : Finset (Fin (n + 1)), if Even (n + 1 - I.card) then minorDet (M0mat M) I J else 0)
      = ∑ I' : Finset (Fin n), ∑ J' : Finset (Fin n),
          if Even (n + 1 - I'.card) then minorDet M I' J' else 0 := by
    symm
    refine Finset.sum_nbij (fun I' => I'.map (finSuccOrderEmb n).toEmbedding)
      ?_ ?_ ?_ ?_
    · intro I' _; simp [finSuccOrderEmb_toEmb_apply]
    · intro I₁ _ I₂ _ h; exact Finset.map_injective _ h
    · intro I hI
      have h0not : (0 : Fin (n + 1)) ∉ I := (Finset.mem_filter.mp hI).2
      let I' : Finset (Fin n) := Finset.univ.filter fun u => u.succ ∈ I
      refine ⟨I', Finset.mem_univ _, ?_⟩
      ext x
      simp only [I', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        finSuccOrderEmb_toEmb_apply]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hx
        have hx0 : x ≠ 0 := fun h => h0not (h ▸ hx)
        obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr hx0
        exact ⟨u, hx, rfl⟩
    · intro I' _
      rw [Finset.card_map]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun J : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ J)]
      have hJzero :
          (∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ J),
            if Even (n + 1 - I'.card) then
              minorDet (M0mat M) (I'.map (finSuccOrderEmb n).toEmbedding) J
            else 0) = 0 := by
        apply Finset.sum_eq_zero; intro J hJ
        have h0in : (0 : Fin (n + 1)) ∈ J := (Finset.mem_filter.mp hJ).2
        split_ifs
        · unfold minorDet
          split_ifs with hcard
          · have hpos : 0 < (I'.map (finSuccOrderEmb n).toEmbedding).card := by
              rw [hcard]; exact Finset.card_pos.mpr ⟨0, h0in⟩
            let j0 : Fin (I'.map (finSuccOrderEmb n).toEmbedding).card := ⟨0, hpos⟩
            apply Matrix.det_eq_zero_of_column_eq_zero j0
            intro i
            simp only [Matrix.submatrix_apply]
            have hJ0 : J.orderEmbOfFin hcard.symm j0 = 0 := by
              have hmem : (0 : Fin (n + 1)) ∈ Set.range (J.orderEmbOfFin hcard.symm) := by
                rw [Finset.range_orderEmbOfFin]; exact h0in
              obtain ⟨p, hp⟩ := hmem
              have hle : J.orderEmbOfFin hcard.symm j0 ≤ J.orderEmbOfFin hcard.symm p :=
                (J.orderEmbOfFin hcard.symm).monotone (show j0 ≤ p from Nat.zero_le p.val)
              rw [hp] at hle
              exact le_antisymm hle (Fin.zero_le _)
            have hi0 : (I'.map (finSuccOrderEmb n).toEmbedding).orderEmbOfFin rfl i ≠ 0 := by
              have hmem := Finset.orderEmbOfFin_mem (I'.map (finSuccOrderEmb n).toEmbedding) rfl i
              simp only [Finset.mem_map, finSuccOrderEmb_toEmb_apply] at hmem
              rcases hmem with ⟨u, _, hu⟩
              rw [← hu]; exact Fin.succ_ne_zero u
            obtain ⟨i', hi'⟩ := Fin.exists_succ_eq.mpr hi0
            rw [hJ0, ← hi']; simp [M0mat]
          · rfl
        · rfl
      rw [hJzero, zero_add]
      refine Finset.sum_nbij (fun J' => J'.map (finSuccOrderEmb n).toEmbedding)
        ?_ ?_ ?_ ?_
      · intro J' _; simp [finSuccOrderEmb_toEmb_apply]
      · intro J₁ _ J₂ _ h; exact Finset.map_injective _ h
      · intro J hJ
        have h0not : (0 : Fin (n + 1)) ∉ J := (Finset.mem_filter.mp hJ).2
        let J' : Finset (Fin n) := Finset.univ.filter fun u => u.succ ∈ J
        refine ⟨J', Finset.mem_univ _, ?_⟩
        ext x
        simp only [J', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          finSuccOrderEmb_toEmb_apply]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hx
          have hx0 : x ≠ 0 := fun h => h0not (h ▸ hx)
          obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.mpr hx0
          exact ⟨u, hx, rfl⟩
      · intro J' _
        split_ifs
        · rw [← minorDet_submatrix_orderEmb]
          have hsub : (M0mat M).submatrix (finSuccOrderEmb n) (finSuccOrderEmb n) = M := by
            ext i j; simp [M0mat, finSuccOrderEmb_apply]
          rw [hsub]
        · rfl
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J' _ => ?_
  have hle : I'.card ≤ n := by have := Finset.card_le_univ I'; simpa using this
  have hsucc : n + 1 - I'.card = (n - I'.card) + 1 := by omega
  simp only [hsucc, Nat.even_add_one]
  by_cases hev : Even (n - I'.card) <;> simp [hev]

end MinorSummation

section LGVBijection

-- Part 4.1: Single-path generating function
def PathSet (i j : ℕ) : Finset (Finset ℕ) :=
  (Finset.range j).powersetCard i

noncomputable def pathWeight (j : ℕ) (S : Finset ℕ) : ℤ[X] :=
  X ^ (j + 1 + ∑ u ∈ S, (u + 1))

lemma sum_powersetCard_weight (i : ℕ) : ∀ j : ℕ,
    ∑ S ∈ PathSet i j, (X : ℤ[X]) ^ (∑ u ∈ S, (u + 1)) =
      X ^ (i * (i + 1) / 2) * qBinom j i := by
  intro j
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simp [PathSet, qBinom_zero]
    | succ i' =>
      have : PathSet (i' + 1) 0 = ∅ := by
        ext S; simp only [PathSet, Finset.range_zero, Finset.mem_powersetCard,
          Finset.subset_empty, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hc⟩; simp at hc
      rw [this, Finset.sum_empty, qBinom_zero]; simp
  | succ j' ih =>
    cases i with
    | zero => simp [PathSet, qBinom_zero_right]
    | succ i' =>
      unfold PathSet
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun S : Finset ℕ => j' ∈ S)]
      have hnot :
          (∑ S ∈ ((Finset.range (j' + 1)).powersetCard (i' + 1)).filter (fun S => j' ∉ S),
            (X : ℤ[X]) ^ (∑ u ∈ S, (u + 1)))
          = ∑ S ∈ PathSet (i' + 1) j', (X : ℤ[X]) ^ (∑ u ∈ S, (u + 1)) := by
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext S
        simp only [PathSet, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
          Finset.mem_range]
        constructor
        · rintro ⟨⟨hsub, hcard⟩, hnot⟩
          exact ⟨fun x hx => by have := hsub hx; have : x ≠ j' := fun h => hnot (h ▸ hx); omega, hcard⟩
        · rintro ⟨hsub, hcard⟩
          refine ⟨⟨fun x hx => by have := hsub hx; omega, hcard⟩, ?_⟩
          intro hj; have := hsub hj; omega
      have hmem :
          (∑ S ∈ ((Finset.range (j' + 1)).powersetCard (i' + 1)).filter (fun S => j' ∈ S),
            (X : ℤ[X]) ^ (∑ u ∈ S, (u + 1)))
          = X ^ (j' + 1) * ∑ S' ∈ PathSet i' j', (X : ℤ[X]) ^ (∑ u ∈ S', (u + 1)) := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_nbij (fun S' => insert j' S') ?_ ?_ ?_ ?_
        · intro S' hS'
          simp only [PathSet, Finset.mem_powersetCard] at hS'
          have hjnot : j' ∉ S' := fun hj => by
            have := Finset.mem_range.mp (hS'.1 hj); omega
          simp only [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨?_, by rw [Finset.card_insert_of_notMem hjnot, hS'.2]⟩, Finset.mem_insert_self j' S'⟩
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_range.mpr (by omega)
          · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (hS'.1 hx'); omega)
        · intro S₁ hS₁ S₂ hS₂ h
          have h1 : j' ∉ S₁ := fun hj => by
            have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hS₁).1 hj); omega
          have h2 : j' ∉ S₂ := fun hj => by
            have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hS₂).1 hj); omega
          have he := congrArg (fun T => T.erase j') h
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using he
        · intro S hS
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS
          rcases hS with ⟨⟨hsub, hcard⟩, hjS⟩
          refine ⟨S.erase j', ?_, Finset.insert_erase hjS⟩
          simp only [PathSet, Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨?_, by rw [Finset.card_erase_of_mem hjS, hcard]; omega⟩
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxne, hxS⟩
          have := Finset.mem_range.mp (hsub hxS)
          exact Finset.mem_range.mpr (by omega)
        · intro S' hS'
          have hjnot : j' ∉ S' := fun hj => by
            have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hS').1 hj); omega
          rw [Finset.sum_insert hjnot, pow_add, pow_add]; ring
      rw [hmem, hnot, ih i', ih (i' + 1)]
      by_cases hij : i' ≤ j'
      · rw [qBinom_succ_alt j' i' hij]
        have htri : (i' + 1) * (i' + 2) / 2 = i' * (i' + 1) / 2 + (i' + 1) := by
          have : (i' + 1) * (i' + 2) = i' * (i' + 1) + 2 * (i' + 1) := by ring
          omega
        have hexp : (j' + 1) + i' * (i' + 1) / 2 = (i' + 1) * (i' + 2) / 2 + (j' - i') := by omega
        calc
          X ^ (j' + 1) * (X ^ (i' * (i' + 1) / 2) * qBinom j' i') +
              X ^ ((i' + 1) * (i' + 2) / 2) * qBinom j' (i' + 1)
              = (X ^ (j' + 1) * X ^ (i' * (i' + 1) / 2)) * qBinom j' i' +
                  X ^ ((i' + 1) * (i' + 2) / 2) * qBinom j' (i' + 1) := by ring
          _ = (X ^ ((i' + 1) * (i' + 2) / 2) * X ^ (j' - i')) * qBinom j' i' +
                X ^ ((i' + 1) * (i' + 2) / 2) * qBinom j' (i' + 1) := by
                rw [← pow_add, ← pow_add, hexp]
          _ = X ^ ((i' + 1) * (i' + 2) / 2) * (qBinom j' (i' + 1) + X ^ (j' - i') * qBinom j' i') := by
                ring
      · rw [qBinom_eq_zero_of_lt (by omega : j' < i'),
          qBinom_eq_zero_of_lt (by omega : j' < i' + 1),
          qBinom_eq_zero_of_lt (by omega : j' + 1 < i' + 1)]
        ring

lemma sum_pathWeight (i j : ℕ) :
    ∑ S ∈ PathSet i j, pathWeight j S = Bval i j := by
  unfold pathWeight Bval
  simp_rw [pow_add]
  rw [← Finset.mul_sum, sum_powersetCard_weight, ← mul_assoc, ← pow_add]

-- Part 4.2: Path height, Discrete IVT, and LGV involution
def pathHeight (S : Finset ℕ) (u : ℕ) : ℕ :=
  (S.filter (u ≤ ·)).card

lemma pathHeight_zero {s t : ℕ} {S : Finset ℕ} (hS : S ∈ PathSet s t) :
    pathHeight S 0 = s := by
  unfold pathHeight
  have h : S.filter (0 ≤ ·) = S := by ext x; simp
  rw [h, (Finset.mem_powersetCard.mp hS).2]

lemma pathHeight_end {s t : ℕ} {S : Finset ℕ} (hS : S ∈ PathSet s t) {u : ℕ} (hu : t ≤ u) :
    pathHeight S u = 0 := by
  unfold pathHeight
  have h : S.filter (u ≤ ·) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hx
    have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hS).1 hx)
    omega
  rw [h, Finset.card_empty]

lemma pathHeight_succ (S : Finset ℕ) (u : ℕ) :
    pathHeight S u = pathHeight S (u + 1) + if u ∈ S then 1 else 0 := by
  unfold pathHeight
  by_cases hu : u ∈ S
  · rw [if_pos hu]
    have heq : S.filter (u ≤ ·) = insert u (S.filter (u + 1 ≤ ·)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
      · rintro ⟨hx, hux⟩
        by_cases hxu : x = u
        · left; exact hxu
        · right; exact ⟨hx, by omega⟩
      · rintro (rfl | ⟨hx, hux⟩)
        · exact ⟨hu, le_rfl⟩
        · exact ⟨hx, by omega⟩
    have hnot : u ∉ S.filter (u + 1 ≤ ·) := by simp
    rw [heq, Finset.card_insert_of_notMem hnot]
  · rw [if_neg hu, add_zero]
    congr 1
    ext x; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hx, hux⟩
      exact ⟨hx, by have : x ≠ u := fun h => hu (h ▸ hx); omega⟩
    · rintro ⟨hx, hux⟩
      exact ⟨hx, by omega⟩

lemma pathHeight_eq_sub {s t : ℕ} {S : Finset ℕ} (hS : S ∈ PathSet s t) (u : ℕ) :
    pathHeight S u + (S.filter (· < u)).card = s := by
  unfold pathHeight
  have hcard : S.card = s := (Finset.mem_powersetCard.mp hS).2
  have hnot : S.filter (u ≤ ·) = S.filter (fun x => ¬ x < u) := by
    ext x; simp only [Finset.mem_filter, not_lt]
  rw [hnot, add_comm, Finset.card_filter_add_card_filter_not, hcard]

lemma pathHeight_anti (S : Finset ℕ) {u v : ℕ} (huv : u ≤ v) :
    pathHeight S v ≤ pathHeight S u := by
  unfold pathHeight
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, le_trans huv hx.2⟩

-- Discrete Intermediate Value Theorem for integer-valued sequences dropping by at most 1 per step
lemma discrete_ivt (f : ℕ → ℤ) (N : ℕ)
    (h0 : 0 ≤ f 0) (hN : f N ≤ 0) (hstep : ∀ u < N, f u - 1 ≤ f (u + 1)) :
    ∃ u ≤ N, f u = 0 := by
  induction N with
  | zero => exact ⟨0, le_rfl, le_antisymm hN h0⟩
  | succ N' ih =>
    by_cases h0' : f (N' + 1) = 0
    · exact ⟨N' + 1, le_rfl, h0'⟩
    · have hle : f N' ≤ 0 := by
        have hs := hstep N' (Nat.lt_succ_self N')
        omega
      obtain ⟨u, huN, hfu⟩ := ih hle (fun u hu => hstep u (by omega))
      exact ⟨u, by omega, hfu⟩

-- Two paths starting with a_p < a_q and ending with b_q < b_p must hit at some u ≤ b_q
lemma paths_must_hit {s₁ t₁ s₂ t₂ : ℕ} {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ∈ PathSet s₁ t₁) (hS₂ : S₂ ∈ PathSet s₂ t₂)
    (hs : s₁ < s₂) (_ht : t₂ < t₁) :
    ∃ u ≤ t₂, pathHeight S₁ u = pathHeight S₂ u := by
  let f : ℕ → ℤ := fun u => (pathHeight S₂ u : ℤ) - (pathHeight S₁ u : ℤ)
  have h0 : 0 ≤ f 0 := by
    dsimp only [f]; rw [pathHeight_zero hS₁, pathHeight_zero hS₂]; omega
  have hN : f t₂ ≤ 0 := by
    dsimp only [f]; rw [pathHeight_end hS₂ le_rfl]; omega
  have hstep : ∀ u < t₂, f u - 1 ≤ f (u + 1) := by
    intro u _
    dsimp only [f]
    have h1 := pathHeight_succ S₁ u
    have h2 := pathHeight_succ S₂ u
    split_ifs at h1 h2 <;> omega
  obtain ⟨u, hut, hfu⟩ := discrete_ivt f t₂ h0 hN hstep
  exact ⟨u, hut, by dsimp only [f] at hfu; omega⟩

-- Every non-identity permutation on Fin r has an inversion
lemma exists_inversion_of_ne_one {r : ℕ} (σ : Equiv.Perm (Fin r)) (hσ : σ ≠ 1) :
    ∃ p q : Fin r, p < q ∧ σ q < σ p := by
  by_contra h
  push Not at h
  have hmono : Monotone σ := by
    intro p q hpq
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · exact h p q hlt
  have hsmono : StrictMono σ := hmono.strictMono_of_injective σ.injective
  have heq : σ = 1 := by
    ext x
    have : (σ : Fin r → Fin r) = id := by
      have h1 : (σ : Fin r → Fin r) = (Finset.univ : Finset (Fin r)).orderEmbOfFin (by simp) := by
        apply Finset.orderEmbOfFin_unique
        · intro y; exact Finset.mem_univ _
        · exact hsmono
      have h2 : (id : Fin r → Fin r) = (Finset.univ : Finset (Fin r)).orderEmbOfFin (by simp) := by
        apply Finset.orderEmbOfFin_unique
        · intro y; exact Finset.mem_univ _
        · exact strictMono_id
      exact h1.trans h2.symm
    exact congrArg Fin.val (congrFun this x)
  exact hσ heq

-- Non-intersecting predicate on path tuples
def NonIntersecting {r : ℕ} (b : Fin r → ℕ) (S : Fin r → Finset ℕ) : Prop :=
  ∀ p q : Fin r, p < q → ∀ u ∈ Finset.range (b p + 1), u ≤ b q →
    pathHeight (S p) u ≠ pathHeight (S q) u

instance {r : ℕ} (b : Fin r → ℕ) (S : Fin r → Finset ℕ) : Decidable (NonIntersecting b S) := by
  unfold NonIntersecting; infer_instance

lemma nonIntersecting_iff_lt {r : ℕ} {a b : Fin r → ℕ} (ha : StrictMono a) (hb : StrictMono b)
    {S : Fin r → Finset ℕ} (hS : ∀ k, S k ∈ PathSet (a k) (b k)) :
    NonIntersecting b S ↔
      ∀ p q : Fin r, p < q → ∀ u ≤ b p, pathHeight (S p) u < pathHeight (S q) u := by
  constructor
  · intro hni p q hpq u hub
    by_contra hge
    push Not at hge
    let f : ℕ → ℤ := fun v => (pathHeight (S q) v : ℤ) - (pathHeight (S p) v : ℤ)
    have h0 : 0 ≤ f 0 := by
      dsimp only [f]; rw [pathHeight_zero (hS p), pathHeight_zero (hS q)]
      have := ha hpq; omega
    have hN : f u ≤ 0 := by dsimp only [f]; omega
    have hstep : ∀ v < u, f v - 1 ≤ f (v + 1) := by
      intro v _; dsimp only [f]
      have h1 := pathHeight_succ (S p) v
      have h2 := pathHeight_succ (S q) v
      split_ifs at h1 h2 <;> omega
    obtain ⟨v, hvu, hfv⟩ := discrete_ivt f u h0 hN hstep
    have hvp : v ≤ b p := le_trans hvu hub
    have hvq : v ≤ b q := le_trans hvp (le_of_lt (hb hpq))
    have heq : pathHeight (S p) v = pathHeight (S q) v := by dsimp only [f] at hfv; omega
    exact hni p q hpq v (Finset.mem_range.mpr (by omega)) hvq heq
  · intro hlt p q hpq u hu _
    exact ne_of_lt (hlt p q hpq u (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)))

-- Configuration set for LGV: pairs (σ, S) with S k ∈ PathSet (a k) (b (σ k))
def AllConfigs {r : ℕ} (a b : Fin r → ℕ) : Finset (Equiv.Perm (Fin r) × (Fin r → Finset ℕ)) :=
  Finset.univ.sigma (fun σ : Equiv.Perm (Fin r) =>
    Fintype.piFinset fun k : Fin r => PathSet (a k) (b (σ k)))
  |>.map ⟨fun t => (t.1, t.2), fun t₁ t₂ h => by
    cases t₁; cases t₂; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩

-- Hit triples for a configuration (σ, S)
def HitTriples {r : ℕ} (b : Fin r → ℕ) (σ : Equiv.Perm (Fin r))
    (S : Fin r → Finset ℕ) : Finset (ℕ × Fin r × Fin r) :=
  ((Finset.range (Finset.univ.sup b + 1)) ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun t =>
    t.2.1 < t.2.2 ∧ t.1 ≤ b (σ t.2.1) ∧ t.1 ≤ b (σ t.2.2) ∧
    pathHeight (S t.2.1) t.1 = pathHeight (S t.2.2) t.1

def lexKey (r : ℕ) (t : ℕ × Fin r × Fin r) : ℕ :=
  (t.1 * r + t.2.1.val) * r + t.2.2.val

lemma lexKey_injective {r : ℕ} : Function.Injective (lexKey r) := by
  intro ⟨u₁, p₁, q₁⟩ ⟨u₂, p₂, q₂⟩ h
  unfold lexKey at h
  have hr : 0 < r := Nat.pos_of_ne_zero (fun hr0 => by subst hr0; exact Fin.elim0 p₁)
  have hq : q₁.val = q₂.val := by
    have := congrArg (· % r) h
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt q₁.isLt, Nat.mod_eq_of_lt q₂.isLt] at this
    exact this
  have hdiv : u₁ * r + p₁.val = u₂ * r + p₂.val := by
    have := congrArg (· / r) h
    dsimp only at this
    rw [mul_comm (u₁ * r + p₁.val) r, mul_comm (u₂ * r + p₂.val) r,
      Nat.mul_add_div hr, Nat.mul_add_div hr,
      Nat.div_eq_of_lt q₁.isLt, Nat.div_eq_of_lt q₂.isLt, add_zero, add_zero] at this
    exact this
  have hp : p₁.val = p₂.val := by
    have := congrArg (· % r) hdiv
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt p₁.isLt, Nat.mod_eq_of_lt p₂.isLt] at this
    exact this
  have hu : u₁ = u₂ := by
    have := congrArg (· / r) hdiv
    rw [mul_comm u₁ r, mul_comm u₂ r, Nat.mul_add_div hr, Nat.mul_add_div hr,
      Nat.div_eq_of_lt p₁.isLt, Nat.div_eq_of_lt p₂.isLt, add_zero, add_zero] at this
    exact this
  exact Prod.ext hu (Prod.ext (Fin.ext hp) (Fin.ext hq))

lemma lexKey_le_fst {r : ℕ} {t₁ t₂ : ℕ × Fin r × Fin r}
    (h : lexKey r t₁ ≤ lexKey r t₂) : t₁.1 ≤ t₂.1 := by
  unfold lexKey at h
  have hp₁ := t₁.2.1.isLt
  have hq₁ := t₁.2.2.isLt
  have hp₂ := t₂.2.1.isLt
  have hq₂ := t₂.2.2.isLt
  by_contra hgt
  have hle : t₂.1 + 1 ≤ t₁.1 := by omega
  have h1 : (t₂.1 * r + t₂.2.1.val) * r + t₂.2.2.val < (t₂.1 + 1) * r * r := by
    have : t₂.1 * r + t₂.2.1.val + 1 ≤ (t₂.1 + 1) * r := by
      rw [add_mul, one_mul]; omega
    have hmul : (t₂.1 * r + t₂.2.1.val) * r + r ≤ (t₂.1 + 1) * r * r := by
      calc (t₂.1 * r + t₂.2.1.val) * r + r
          = (t₂.1 * r + t₂.2.1.val + 1) * r := by ring
        _ ≤ (t₂.1 + 1) * r * r := Nat.mul_le_mul_right r this
    omega
  have h2 : (t₂.1 + 1) * r * r ≤ (t₁.1 * r + t₁.2.1.val) * r + t₁.2.2.val := by
    calc (t₂.1 + 1) * r * r
        ≤ t₁.1 * r * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_right r hle)
      _ ≤ (t₁.1 * r + t₁.2.1.val) * r + t₁.2.2.val := by
          have := Nat.mul_le_mul_right r (Nat.le_add_right (t₁.1 * r) t₁.2.1.val)
          omega
  omega

def swapTail (u : ℕ) (A B : Finset ℕ) : Finset ℕ :=
  (A.filter (· < u)) ∪ (B.filter (u ≤ ·))

lemma swapTail_filter_lt (u : ℕ) (A B : Finset ℕ) {v : ℕ} (hv : v ≤ u) :
    (swapTail u A B).filter (· < v) = A.filter (· < v) := by
  ext x
  simp only [swapTail, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨⟨hx, _⟩ | ⟨_, hux⟩, hxv⟩
    · exact ⟨hx, hxv⟩
    · omega
  · rintro ⟨hx, hxv⟩
    exact ⟨Or.inl ⟨hx, by omega⟩, hxv⟩

lemma swapTail_swapTail (u : ℕ) (A B : Finset ℕ) :
    swapTail u (swapTail u A B) (swapTail u B A) = A := by
  ext x
  simp only [swapTail, Finset.mem_union, Finset.mem_filter]
  by_cases h : x < u
  · simp [h, not_le.mpr h]
  · simp [h, le_of_not_gt h]

lemma swapTail_mem_pathSet {s₁ t₁ s₂ t₂ u : ℕ} {A B : Finset ℕ}
    (hA : A ∈ PathSet s₁ t₁) (hB : B ∈ PathSet s₂ t₂)
    (_hu₁ : u ≤ t₁) (hu₂ : u ≤ t₂) (hhit : pathHeight A u = pathHeight B u) :
    swapTail u A B ∈ PathSet s₁ t₂ := by
  rw [PathSet, Finset.mem_powersetCard]
  constructor
  · intro x hx
    simp only [swapTail, Finset.mem_union, Finset.mem_filter] at hx
    rcases hx with ⟨_, hxu⟩ | ⟨hxB, _⟩
    · exact Finset.mem_range.mpr (by omega)
    · exact (Finset.mem_powersetCard.mp hB).1 hxB
  · have hdisj : Disjoint (A.filter (· < u)) (B.filter (u ≤ ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := (Finset.mem_filter.mp hx1).2
      have := (Finset.mem_filter.mp hx2).2
      omega
    unfold swapTail
    rw [Finset.card_union_of_disjoint hdisj]
    have h1 := pathHeight_eq_sub hA u
    have h2 : (B.filter (u ≤ ·)).card = pathHeight B u := rfl
    rw [h2, ← hhit]
    omega

lemma swapTail_sum_add (u : ℕ) (A B : Finset ℕ) (f : ℕ → ℕ) :
    (∑ x ∈ swapTail u A B, f x) + (∑ x ∈ swapTail u B A, f x) =
      (∑ x ∈ A, f x) + (∑ x ∈ B, f x) := by
  have hdisj : ∀ X Y : Finset ℕ, Disjoint (X.filter (· < u)) (Y.filter (u ≤ ·)) := by
    intro X Y; rw [Finset.disjoint_left]; intro x h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hsplit : ∀ X : Finset ℕ,
      (∑ x ∈ X.filter (· < u), f x) + (∑ x ∈ X.filter (u ≤ ·), f x) = ∑ x ∈ X, f x := by
    intro X
    have hnot : X.filter (u ≤ ·) = X.filter (fun x => ¬ x < u) := by
      ext x; simp only [Finset.mem_filter, not_lt]
    rw [hnot, Finset.sum_filter_add_sum_filter_not]
  unfold swapTail
  rw [Finset.sum_union (hdisj A B), Finset.sum_union (hdisj B A)]
  have hA := hsplit A
  have hB := hsplit B
  omega

-- Unpack a lexKey back into (u, p, q) when r > 0
def unLexKey {r : ℕ} (hr : 0 < r) (k : ℕ) : ℕ × Fin r × Fin r :=
  (k / (r * r), ⟨(k / r) % r, Nat.mod_lt _ hr⟩, ⟨k % r, Nat.mod_lt _ hr⟩)

lemma unLexKey_lexKey {r : ℕ} (hr : 0 < r) (t : ℕ × Fin r × Fin r) :
    unLexKey hr (lexKey r t) = t := by
  rcases t with ⟨u, p, q⟩
  unfold unLexKey lexKey
  have hq : ((u * r + p.val) * r + q.val) % r = q.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt q.isLt]
  have hdiv : ((u * r + p.val) * r + q.val) / r = u * r + p.val := by
    rw [mul_comm (u * r + p.val) r, Nat.mul_add_div hr, Nat.div_eq_of_lt q.isLt, add_zero]
  have hp : (((u * r + p.val) * r + q.val) / r) % r = p.val := by
    rw [hdiv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.isLt]
  have hu : ((u * r + p.val) * r + q.val) / (r * r) = u := by
    rw [← Nat.div_div_eq_div_mul, hdiv, mul_comm u r, Nat.mul_add_div hr,
      Nat.div_eq_of_lt p.isLt, add_zero]
  exact Prod.ext hu (Prod.ext (Fin.ext hp) (Fin.ext hq))

-- The LGV involution on intersecting configurations
def lgvStep {r : ℕ} (b : Fin r → ℕ)
    (c : Equiv.Perm (Fin r) × (Fin r → Finset ℕ)) :
    Equiv.Perm (Fin r) × (Fin r → Finset ℕ) :=
  if hne : (HitTriples b c.1 c.2).Nonempty then
    have hr : 0 < r := by
      rcases hne with ⟨⟨_, p, _⟩, _⟩
      exact Nat.pos_of_ne_zero (fun hr0 => by subst hr0; exact Fin.elim0 p)
    let k0 := ((HitTriples b c.1 c.2).image (lexKey r)).min' (hne.image _)
    let t0 := unLexKey hr k0
    let u := t0.1
    let p := t0.2.1
    let q := t0.2.2
    (c.1 * Equiv.swap p q,
      fun i => if i = p then swapTail u (c.2 p) (c.2 q)
               else if i = q then swapTail u (c.2 q) (c.2 p)
               else c.2 i)
  else c

lemma min_triple_mem {r : ℕ} {b : Fin r → ℕ} {σ : Equiv.Perm (Fin r)} {S : Fin r → Finset ℕ}
    (hne : (HitTriples b σ S).Nonempty) (hr : 0 < r) :
    unLexKey hr (((HitTriples b σ S).image (lexKey r)).min' (hne.image _)) ∈ HitTriples b σ S := by
  have hmem := Finset.min'_mem ((HitTriples b σ S).image (lexKey r)) (hne.image _)
  rcases Finset.mem_image.mp hmem with ⟨t, ht, hkt⟩
  rw [← hkt, unLexKey_lexKey hr t]
  exact ht

lemma lgvStep_props {r : ℕ} {a b : Fin r → ℕ}
    {σ : Equiv.Perm (Fin r)} {S : Fin r → Finset ℕ}
    (hS : ∀ k, S k ∈ PathSet (a k) (b (σ k)))
    (hne : (HitTriples b σ S).Nonempty) :
    let c' := lgvStep b (σ, S)
    (∀ k, c'.2 k ∈ PathSet (a k) (b (c'.1 k))) ∧
    (HitTriples b c'.1 c'.2).Nonempty ∧
    lgvStep b c' = (σ, S) ∧
    Equiv.Perm.sign c'.1 = - Equiv.Perm.sign σ ∧
    (∏ k : Fin r, pathWeight (b (c'.1 k)) (c'.2 k)) =
      ∏ k : Fin r, pathWeight (b (σ k)) (S k) := by
  have hr : 0 < r := by
    rcases hne with ⟨⟨_, p, _⟩, _⟩
    exact Nat.pos_of_ne_zero (fun hr0 => by subst hr0; exact Fin.elim0 p)
  set k0 := ((HitTriples b σ S).image (lexKey r)).min' (hne.image _)
  set t0 := unLexKey hr k0
  set u := t0.1
  set p := t0.2.1
  set q := t0.2.2
  have ht0_mem : t0 ∈ HitTriples b σ S := min_triple_mem hne hr
  have ht0_props : p < q ∧ u ≤ b (σ p) ∧ u ≤ b (σ q) ∧ pathHeight (S p) u = pathHeight (S q) u := by
    have := (Finset.mem_filter.mp ht0_mem).2
    exact this
  rcases ht0_props with ⟨hpq, hup, huq, hhit⟩
  have hpneq : p ≠ q := ne_of_lt hpq
  set σ' : Equiv.Perm (Fin r) := σ * Equiv.swap p q
  set S' : Fin r → Finset ℕ :=
    fun i => if i = p then swapTail u (S p) (S q)
             else if i = q then swapTail u (S q) (S p)
             else S i
  have hstep_eq : lgvStep b (σ, S) = (σ', S') := by
    unfold lgvStep; rw [dif_pos hne]
  rw [hstep_eq]
  have hS' : ∀ k, S' k ∈ PathSet (a k) (b (σ' k)) := by
    intro k
    dsimp only [S', σ']
    by_cases hkp : k = p
    · subst hkp
      rw [if_pos rfl, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact swapTail_mem_pathSet (hS p) (hS q) hup huq hhit
    · by_cases hkq : k = q
      · subst hkq
        rw [if_neg hkp, if_pos rfl, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
        exact swapTail_mem_pathSet (hS q) (hS p) huq hup hhit.symm
      · rw [if_neg hkp, if_neg hkq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hkp hkq]
        exact hS k
  -- Show pathHeight agrees for all u' ≤ u and all k
  have hht_eq : ∀ k : Fin r, ∀ u' ≤ u, pathHeight (S' k) u' = pathHeight (S k) u' := by
    intro k u' hu'
    have h1 := pathHeight_eq_sub (hS' k) u'
    have h2 := pathHeight_eq_sub (hS k) u'
    have hflt : (S' k).filter (· < u') = (S k).filter (· < u') := by
      dsimp only [S']
      by_cases hkp : k = p
      · subst hkp; rw [if_pos rfl]; exact swapTail_filter_lt u (S p) (S q) hu'
      · by_cases hkq : k = q
        · subst hkq; rw [if_neg hkp, if_pos rfl]; exact swapTail_filter_lt u (S q) (S p) hu'
        · rw [if_neg hkp, if_neg hkq]
    rw [hflt] at h1
    omega
  -- Show HitTriples agrees on all triples t with t.1 ≤ u
  have hhit_iff : ∀ t : ℕ × Fin r × Fin r, t.1 ≤ u →
      (t ∈ HitTriples b σ' S' ↔ t ∈ HitTriples b σ S) := by
    intro ⟨u', p', q'⟩ hu'
    simp only [HitTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    have hbp : u' ≤ b (σ' p') ↔ u' ≤ b (σ p') := by
      dsimp only [σ']
      by_cases h1 : p' = p
      · subst h1; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact ⟨fun _ => le_trans hu' hup, fun _ => le_trans hu' huq⟩
      · by_cases h2 : p' = q
        · subst h2; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          exact ⟨fun _ => le_trans hu' huq, fun _ => le_trans hu' hup⟩
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hbq : u' ≤ b (σ' q') ↔ u' ≤ b (σ q') := by
      dsimp only [σ']
      by_cases h1 : q' = p
      · subst h1; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
        exact ⟨fun _ => le_trans hu' hup, fun _ => le_trans hu' huq⟩
      · by_cases h2 : q' = q
        · subst h2; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
          exact ⟨fun _ => le_trans hu' huq, fun _ => le_trans hu' hup⟩
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hbp, hbq, hht_eq p' u' hu', hht_eq q' u' hu']
  have hne' : (HitTriples b σ' S').Nonempty :=
    ⟨t0, (hhit_iff t0 le_rfl).mpr ht0_mem⟩
  have hmin_eq :
      ((HitTriples b σ' S').image (lexKey r)).min' (hne'.image _) = k0 := by
    have hk0_eq : lexKey r t0 = k0 := by
      have hmem := Finset.min'_mem ((HitTriples b σ S).image (lexKey r)) (hne.image _)
      rcases Finset.mem_image.mp hmem with ⟨t, _, hkt⟩
      dsimp only [t0, k0]
      rw [← hkt, unLexKey_lexKey hr t, hkt]
    have hk0_in' : k0 ∈ (HitTriples b σ' S').image (lexKey r) :=
      Finset.mem_image.mpr ⟨t0, (hhit_iff t0 le_rfl).mpr ht0_mem, hk0_eq⟩
    have hle1 : ((HitTriples b σ' S').image (lexKey r)).min' (hne'.image _) ≤ k0 :=
      Finset.min'_le _ k0 hk0_in'
    have hmin'_mem := Finset.min'_mem ((HitTriples b σ' S').image (lexKey r)) (hne'.image _)
    rcases Finset.mem_image.mp hmin'_mem with ⟨t', ht', hkt'⟩
    have ht'_le_u : t'.1 ≤ u := by
      have hlex : lexKey r t' ≤ lexKey r t0 := by rw [hkt', hk0_eq]; exact hle1
      exact lexKey_le_fst hlex
    have ht'_in : t' ∈ HitTriples b σ S := (hhit_iff t' ht'_le_u).mp ht'
    have hle2 : k0 ≤ ((HitTriples b σ' S').image (lexKey r)).min' (hne'.image _) := by
      rw [← hkt']
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨t', ht'_in, rfl⟩)
    exact le_antisymm hle1 hle2
  have hinv : lgvStep b (σ', S') = (σ, S) := by
    unfold lgvStep
    rw [dif_pos hne']
    simp only [hmin_eq]
    refine Prod.ext ?_ ?_
    · change σ' * Equiv.swap p q = σ
      dsimp only [σ']
      rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    · funext i
      change (if i = p then swapTail u (S' p) (S' q)
              else if i = q then swapTail u (S' q) (S' p)
              else S' i) = S i
      have hSp : S' p = swapTail u (S p) (S q) := by simp [S']
      have hSq : S' q = swapTail u (S q) (S p) := by simp [S', hpneq.symm]
      by_cases h1 : i = p
      · subst h1; rw [if_pos rfl, hSp, hSq, swapTail_swapTail]
      · by_cases h2 : i = q
        · subst h2; rw [if_neg h1, if_pos rfl, hSp, hSq, swapTail_swapTail]
        · rw [if_neg h1, if_neg h2]; dsimp only [S']; rw [if_neg h1, if_neg h2]
  have hsign : Equiv.Perm.sign σ' = - Equiv.Perm.sign σ := by
    dsimp only [σ']
    rw [map_mul, Equiv.Perm.sign_swap hpneq]
    simp
  have hwt : (∏ k : Fin r, pathWeight (b (σ' k)) (S' k)) =
      ∏ k : Fin r, pathWeight (b (σ k)) (S k) := by
    unfold pathWeight
    rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hb_sum : (∑ k : Fin r, b (σ' k)) = ∑ k : Fin r, b (σ k) := by
      dsimp only [σ']
      exact Fintype.sum_equiv (Equiv.swap p q) _ _ (fun _ => rfl)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, hb_sum]
    congr 1
    · -- Compare ∑ k, ∑ v ∈ S' k, (v + 1) and ∑ k, ∑ v ∈ S k, (v + 1)
      have hsplit : ∀ (T : Fin r → Finset ℕ),
          (∑ k : Fin r, ∑ v ∈ T k, (v + 1)) =
            (∑ v ∈ T p, (v + 1)) + (∑ v ∈ T q, (v + 1)) +
              ∑ k ∈ (Finset.univ.erase p).erase q, ∑ v ∈ T k, (v + 1) := by
        intro T
        have hp_in : p ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ p
        have hq_in : q ∈ (Finset.univ : Finset (Fin r)).erase p :=
          Finset.mem_erase.mpr ⟨hpneq.symm, Finset.mem_univ q⟩
        rw [← Finset.add_sum_erase _ _ hp_in, ← Finset.add_sum_erase _ _ hq_in, add_assoc]
      rw [hsplit S', hsplit S]
      have hSp : S' p = swapTail u (S p) (S q) := by simp [S']
      have hSq : S' q = swapTail u (S q) (S p) := by simp [S', hpneq.symm]
      have hrem :
          ∑ k ∈ (Finset.univ.erase p).erase q, ∑ v ∈ S' k, (v + 1) =
            ∑ k ∈ (Finset.univ.erase p).erase q, ∑ v ∈ S k, (v + 1) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkq : k ≠ q := (Finset.mem_erase.mp hk).1
        have hkp : k ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        dsimp only [S']; rw [if_neg hkp, if_neg hkq]
      rw [hSp, hSq, swapTail_sum_add, hrem]
  exact ⟨hS', hne', hinv, hsign, hwt⟩

def NITuples {r : ℕ} (a b : Fin r → ℕ) : Finset (Fin r → Finset ℕ) :=
  (Fintype.piFinset fun k => PathSet (a k) (b k)).filter (NonIntersecting b)

-- Lindström–Gessel–Viennot Theorem for Bval
theorem det_Bval_eq_nonIntersecting {r : ℕ} (a b : Fin r → ℕ)
    (ha : StrictMono a) (hb : StrictMono b) :
    (Matrix.of fun i j : Fin r => Bval (a i) (b j)).det =
      ∑ S ∈ NITuples a b, ∏ k : Fin r, pathWeight (b k) (S k) := by
  rw [Matrix.det_apply]
  have hexpand :
      (∑ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ • ∏ k : Fin r, Bval (a (σ k)) (b k))
      = ∑ σ : Equiv.Perm (Fin r),
          (Equiv.Perm.sign σ : ℤ[X]) *
            ∑ S ∈ Fintype.piFinset (fun k : Fin r => PathSet (a k) (b (σ k))),
              ∏ k : Fin r, pathWeight (b (σ k)) (S k) := by
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin r))) _ _ fun σ => ?_
    simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
    congr 1
    have hre : (∏ k : Fin r, Bval (a (σ k)) (b k)) = ∏ k : Fin r, Bval (a k) (b (σ⁻¹ k)) := by
      refine Fintype.prod_equiv σ _ _ fun k => ?_
      simp
    rw [hre]
    simp_rw [← sum_pathWeight]
    exact Finset.prod_univ_sum _ _
  -- Rewrite LHS using hexpand (actually Matrix.det_apply has Matrix.of applied to σ k, k)
  change (∑ σ : Equiv.Perm (Fin r),
    Equiv.Perm.sign σ • ∏ k : Fin r, Bval (a (σ k)) (b k)) = _
  rw [hexpand]
  -- Move into sum over AllConfigs a b
  have hall :
      (∑ σ : Equiv.Perm (Fin r),
        (Equiv.Perm.sign σ : ℤ[X]) *
          ∑ S ∈ Fintype.piFinset (fun k : Fin r => PathSet (a k) (b (σ k))),
            ∏ k : Fin r, pathWeight (b (σ k)) (S k))
      = ∑ c ∈ AllConfigs a b,
          (Equiv.Perm.sign c.1 : ℤ[X]) * ∏ k : Fin r, pathWeight (b (c.1 k)) (c.2 k) := by
    unfold AllConfigs
    rw [Finset.sum_map, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
    rfl
  rw [hall]
  -- Split AllConfigs into HitTriples empty vs nonempty
  rw [← Finset.sum_filter_add_sum_filter_not (AllConfigs a b)
    (fun c => (HitTriples b c.1 c.2).Nonempty)]
  -- Part 1: intersecting configs cancel via lgvStep!
  have hcancel :
      (∑ c ∈ (AllConfigs a b).filter (fun c => (HitTriples b c.1 c.2).Nonempty),
        (Equiv.Perm.sign c.1 : ℤ[X]) * ∏ k : Fin r, pathWeight (b (c.1 k)) (c.2 k)) = 0 := by
    set Bad := (AllConfigs a b).filter (fun c => (HitTriples b c.1 c.2).Nonempty)
    have hmem_all : ∀ c ∈ AllConfigs a b, ∀ k, c.2 k ∈ PathSet (a k) (b (c.1 k)) := by
      intro c hc
      simp only [AllConfigs, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and,
        Fintype.mem_piFinset] at hc
      rcases hc with ⟨⟨σ, S⟩, hS, rfl⟩
      exact hS
    have hto_all : ∀ c : Equiv.Perm (Fin r) × (Fin r → Finset ℕ),
        (∀ k, c.2 k ∈ PathSet (a k) (b (c.1 k))) → c ∈ AllConfigs a b := by
      intro ⟨σ, S⟩ hS
      simp only [AllConfigs, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and,
        Fintype.mem_piFinset]
      exact ⟨⟨σ, S⟩, hS, rfl⟩
    have hneg :
        (∑ c ∈ Bad, (Equiv.Perm.sign c.1 : ℤ[X]) * ∏ k : Fin r, pathWeight (b (c.1 k)) (c.2 k))
        = -(∑ c ∈ Bad, (Equiv.Perm.sign c.1 : ℤ[X]) * ∏ k : Fin r, pathWeight (b (c.1 k)) (c.2 k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij (lgvStep b) ?_ ?_ ?_ ?_
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hc_all, hne⟩
        have hp := lgvStep_props (hmem_all c hc_all) hne
        exact Finset.mem_filter.mpr ⟨hto_all _ hp.1, hp.2.1⟩
      · intro c₁ hc₁ c₂ hc₂ h
        have hp₁ := lgvStep_props (hmem_all c₁ (Finset.mem_filter.mp hc₁).1) (Finset.mem_filter.mp hc₁).2
        have hp₂ := lgvStep_props (hmem_all c₂ (Finset.mem_filter.mp hc₂).1) (Finset.mem_filter.mp hc₂).2
        have := congrArg (lgvStep b) h
        rw [hp₁.2.2.1, hp₂.2.2.1] at this
        exact this
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hc_all, hne⟩
        have hp := lgvStep_props (hmem_all c hc_all) hne
        exact ⟨lgvStep b c, Finset.mem_filter.mpr ⟨hto_all _ hp.1, hp.2.1⟩, hp.2.2.1⟩
      · intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hc_all, hne⟩
        have hp := lgvStep_props (hmem_all c hc_all) hne
        rw [hp.2.2.2.1, hp.2.2.2.2]
        simp only [Units.val_neg, Int.cast_neg, neg_mul, neg_neg]
    have h2 : (2 : ℤ[X]) * (∑ c ∈ Bad,
        (Equiv.Perm.sign c.1 : ℤ[X]) * ∏ k : Fin r, pathWeight (b (c.1 k)) (c.2 k)) = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [hcancel, zero_add]
  -- Part 2: non-intersecting configs all have σ = 1 and biject with NITuples a b
  symm
  refine Finset.sum_nbij (fun S => (1, S)) ?_ ?_ ?_ ?_
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSpi, hni⟩
    simp only [Fintype.mem_piFinset] at hSpi
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [AllConfigs, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and,
        Fintype.mem_piFinset]
      exact ⟨⟨1, S⟩, hSpi, rfl⟩
    · intro ⟨⟨u, p, q⟩, ht⟩
      have hp := (Finset.mem_filter.mp ht).2
      dsimp only at hp
      simp only [Equiv.Perm.coe_one, id_eq] at hp
      exact hni p q hp.1 u (Finset.mem_range.mpr (by omega)) hp.2.2.1 hp.2.2.2
  · intro S₁ _ S₂ _ h
    exact (Prod.mk.inj h).2
  · intro ⟨σ, S⟩ hc
    simp only [Finset.mem_coe, Finset.mem_filter] at hc
    rcases hc with ⟨hc_all, hnot⟩
    have hS : ∀ k, S k ∈ PathSet (a k) (b (σ k)) := by
      simp only [AllConfigs, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and,
        Fintype.mem_piFinset] at hc_all
      rcases hc_all with ⟨⟨σ', S'⟩, hS', heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hS'
    have hσ1 : σ = 1 := by
      by_contra hne1
      obtain ⟨p, q, hpq, hinv⟩ := exists_inversion_of_ne_one σ hne1
      obtain ⟨u, hu, hhit⟩ := paths_must_hit (hS p) (hS q) (ha hpq) (hb hinv)
      apply hnot
      refine ⟨(u, p, q), ?_⟩
      simp only [HitTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        Finset.mem_range]
      have hub : b (σ q) ≤ Finset.univ.sup b := Finset.le_sup (f := b) (Finset.mem_univ (σ q))
      exact ⟨by omega, hpq, le_trans hu (le_of_lt (hb hinv)), hu, hhit⟩
    subst hσ1
    refine ⟨S, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hS, ?_⟩
    intro p q hpq u hu huq hhit
    apply hnot
    refine ⟨(u, p, q), ?_⟩
    simp only [HitTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_range]
    have hub : b p ≤ Finset.univ.sup b := Finset.le_sup (f := b) (Finset.mem_univ p)
    have hup : u ≤ b p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    exact ⟨by omega, hpq, hup, huq, hhit⟩
  · intro S _
    simp

-- Part 4.3: Bijection between PlanePartition n and AllNIFamilies n
def AllNIFamilies (n : ℕ) :
    Finset (Σ (I : Finset (Fin n)) (_J : Finset (Fin n)), Fin I.card → Finset ℕ) :=
  Finset.univ.sigma fun I =>
    Finset.univ.sigma fun J =>
      if h : I.card = J.card then
        NITuples (fun k => (I.orderEmbOfFin rfl k).val) (fun k => (J.orderEmbOfFin h.symm k).val)
      else ∅

noncomputable def familyWeight {n : ℕ}
    (t : Σ (I : Finset (Fin n)) (_J : Finset (Fin n)), Fin I.card → Finset ℕ) : ℤ[X] :=
  if h : t.1.card = t.2.1.card then
    ∏ k : Fin t.1.card, pathWeight (t.2.1.orderEmbOfFin h.symm k).val (t.2.2 k)
  else 0

lemma minorSum_Bmat_eq_sum_AllNIFamilies (n : ℕ) :
    minorSum (Bmat n) = ∑ t ∈ AllNIFamilies n, familyWeight t := by
  unfold minorSum AllNIFamilies
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun J _ => ?_
  unfold minorDet
  by_cases h : I.card = J.card
  · rw [dif_pos h, dif_pos h]
    have hsub : (Bmat n).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin h.symm) =
        Matrix.of fun i j => Bval (I.orderEmbOfFin rfl i).val (J.orderEmbOfFin h.symm j).val := by
      ext i j; rfl
    rw [hsub, det_Bval_eq_nonIntersecting _ _
      (fun i j hij => Fin.lt_def.mp ((I.orderEmbOfFin rfl).strictMono hij))
      (fun i j hij => Fin.lt_def.mp ((J.orderEmbOfFin h.symm).strictMono hij))]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp [familyWeight, dif_pos h]
  · rw [dif_neg h, dif_neg h, Finset.sum_empty]

-- Shifted array π_P(x, y) associated to P : PlanePartition n
def piOfPP {n : ℕ} (P : PlanePartition n) (x y : ℕ) : ℕ :=
  if hxy : x ≤ y ∧ y < n then
    (Finset.univ.filter fun z : Fin n =>
      ∃ hyz : y ≤ z.val, (⟨(⟨x, by omega⟩, ⟨y, hxy.2⟩, z),
        Fin.le_def.mpr hxy.1, Fin.le_def.mpr hyz⟩ : Orbit n) ∈ P.1).card
  else 0

lemma piOfPP_mem_iff {n : ℕ} (P : PlanePartition n) (p : Orbit n) :
    p ∈ P.1 ↔ p.1.2.2.val < p.1.2.1.val + piOfPP P p.1.1.val p.1.2.1.val := by
  rcases p with ⟨⟨x, y, z⟩, hxy, hyz⟩
  have hxy' : x.val ≤ y.val ∧ y.val < n := ⟨Fin.le_def.mp hxy, y.isLt⟩
  have hyz' : y.val ≤ z.val := Fin.le_def.mp hyz
  unfold piOfPP
  rw [dif_pos hxy']
  set S : Finset (Fin n) := Finset.univ.filter fun w : Fin n =>
    ∃ hyw : y.val ≤ w.val, (⟨(⟨x.val, by omega⟩, ⟨y.val, hxy'.2⟩, w),
      Fin.le_def.mpr hxy'.1, Fin.le_def.mpr hyw⟩ : Orbit n) ∈ P.1
  -- Show S is an initial interval of {w | y.val ≤ w.val}
  have hdown : ∀ w ∈ S, ∀ w' : Fin n, y.val ≤ w'.val → w'.val ≤ w.val → w' ∈ S := by
    intro w hw w' hyw' hww'
    obtain ⟨hyw, hwP⟩ := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyw', ?_⟩
    exact P.2 _ hwP _ le_rfl le_rfl (Fin.le_def.mpr hww')
  -- S.image Fin.val = Finset.Ico y.val (y.val + S.card)
  have hIco : S.image Fin.val = Finset.Ico y.val (y.val + S.card) := by
    have hsub_ge : ∀ m ∈ S.image Fin.val, y.val ≤ m := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨w, hw, rfl⟩
      exact (Finset.mem_filter.mp hw).2.1
    have hdown_nat : ∀ m ∈ S.image Fin.val, ∀ m', y.val ≤ m' → m' ≤ m → m' ∈ S.image Fin.val := by
      intro m hm m' hym' hmm'
      rcases Finset.mem_image.mp hm with ⟨w, hw, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨m', by omega⟩, hdown w hw ⟨m', by omega⟩ hym' hmm', rfl⟩
    have hcard_eq : (S.image Fin.val).card = S.card :=
      Finset.card_image_of_injective S Fin.val_injective
    -- Any finite subset of ℕ with min ≥ y.val and downward closed to y.val equals Ico y.val (y.val + card)
    have hgen : ∀ (A : Finset ℕ), (∀ m ∈ A, y.val ≤ m) →
        (∀ m ∈ A, ∀ m', y.val ≤ m' → m' ≤ m → m' ∈ A) →
        A = Finset.Ico y.val (y.val + A.card) := by
      intro A hge hd
      by_cases hA : A.Nonempty
      · set M := A.max' hA
        have hM : M ∈ A := Finset.max'_mem A hA
        have hAM : A = Finset.Ico y.val (M + 1) := by
          ext m; simp only [Finset.mem_Ico]; constructor
          · intro hm; exact ⟨hge m hm, Nat.lt_succ_of_le (Finset.le_max' A m hm)⟩
          · intro ⟨hym, hmM⟩; exact hd M hM m hym (Nat.lt_succ_iff.mp hmM)
        have hc := congrArg Finset.card hAM
        rw [Nat.card_Ico] at hc
        have hyM : y.val ≤ M := hge M hM
        rw [hc]
        conv_lhs => rw [hAM]
        congr 1; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp
    rw [← hcard_eq]
    exact hgen (S.image Fin.val) hsub_ge hdown_nat
  have hz_mem_S : z ∈ S ↔ z.val ∈ S.image Fin.val := by
    constructor
    · intro hz; exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
    · intro hz; rcases Finset.mem_image.mp hz with ⟨w, hw, hwz⟩
      exact (Fin.ext hwz) ▸ hw
  rw [show (⟨(x, y, z), hxy, hyz⟩ ∈ P.1) ↔ z ∈ S by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨hyz', h⟩, fun ⟨_, h⟩ => h⟩]
  rw [hz_mem_S, hIco, Finset.mem_Ico]
  exact ⟨fun h => h.2, fun h => ⟨hyz', h⟩⟩

-- Helper: any downward-closed subset of {m | lo ≤ m} equals Ico lo (lo + card)
lemma finset_eq_Ico_of_down (lo : ℕ) (A : Finset ℕ)
    (hge : ∀ m ∈ A, lo ≤ m)
    (hdown : ∀ m ∈ A, ∀ m', lo ≤ m' → m' ≤ m → m' ∈ A) :
    A = Finset.Ico lo (lo + A.card) := by
  by_cases hA : A.Nonempty
  · set M := A.max' hA
    have hM : M ∈ A := Finset.max'_mem A hA
    have hAM : A = Finset.Ico lo (M + 1) := by
      ext m; simp only [Finset.mem_Ico]; constructor
      · intro hm; exact ⟨hge m hm, Nat.lt_succ_of_le (Finset.le_max' A m hm)⟩
      · intro ⟨hlom, hmM⟩; exact hdown M hM m hlom (Nat.lt_succ_iff.mp hmM)
    have hc := congrArg Finset.card hAM
    rw [Nat.card_Ico] at hc
    have hloM : lo ≤ M := hge M hM
    rw [hc]
    conv_lhs => rw [hAM]
    congr 1; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp

lemma piOfPP_card {n : ℕ} (P : PlanePartition n) :
    P.1.card = ∑ x ∈ Finset.range n, ∑ y ∈ Finset.Ico x n, piOfPP P x y := by
  let T : Finset (Σ _ : ℕ, ℕ) := (Finset.range n).sigma fun x => Finset.Ico x n
  let f : Orbit n → Σ _ : ℕ, ℕ := fun p => ⟨p.1.1.val, p.1.2.1.val⟩
  have hmaps : Set.MapsTo f (P.1 : Set (Orbit n)) (T : Set (Σ _ : ℕ, ℕ)) := by
    intro p _
    simp only [T, f, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]
    exact ⟨p.1.1.isLt, Fin.le_def.mp p.2.1, p.1.2.1.isLt⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun x hx => ?_
  refine Finset.sum_congr rfl fun y hy => ?_
  have hxy : x ≤ y ∧ y < n := Finset.mem_Ico.mp hy
  unfold piOfPP
  rw [dif_pos hxy]
  refine Finset.card_nbij (fun p => p.1.2.2) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hfp⟩
    have hpx : p.1.1.val = x := congrArg Sigma.fst hfp
    have hpy : p.1.2.1.val = y := by
      have := congrArg Sigma.snd hfp; simpa [f] using this
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hyz_p : y ≤ p.1.2.2.val := by have := Fin.le_def.mp p.2.2; omega
    refine ⟨hyz_p, ?_⟩
    have heq : (⟨(⟨x, by omega⟩, ⟨y, hxy.2⟩, p.1.2.2),
        Fin.le_def.mpr hxy.1, Fin.le_def.mpr hyz_p⟩ : Orbit n) = p := by
      apply Subtype.ext
      exact Prod.ext (Fin.ext hpx.symm) (Prod.ext (Fin.ext hpy.symm) rfl)
    rw [heq]; exact hpP
  · intro p₁ hp₁ p₂ hp₂ hz
    have hfp₁ := (Finset.mem_filter.mp hp₁).2
    have hfp₂ := (Finset.mem_filter.mp hp₂).2
    have hx₁ : p₁.1.1.val = x := congrArg Sigma.fst hfp₁
    have hx₂ : p₂.1.1.val = x := congrArg Sigma.fst hfp₂
    have hy₁ : p₁.1.2.1.val = y := by have := congrArg Sigma.snd hfp₁; simpa [f] using this
    have hy₂ : p₂.1.2.1.val = y := by have := congrArg Sigma.snd hfp₂; simpa [f] using this
    apply Subtype.ext
    exact Prod.ext (Fin.ext (hx₁.trans hx₂.symm)) (Prod.ext (Fin.ext (hy₁.trans hy₂.symm)) hz)
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨hyz, hzP⟩
    let p : Orbit n := ⟨(⟨x, by omega⟩, ⟨y, hxy.2⟩, z), Fin.le_def.mpr hxy.1, Fin.le_def.mpr hyz⟩
    refine ⟨p, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨hzP, rfl⟩

lemma piOfPP_le {n : ℕ} (P : PlanePartition n) {x y : ℕ} (hxy : x ≤ y) (hy : y < n) :
    piOfPP P x y ≤ n - y := by
  unfold piOfPP
  rw [dif_pos ⟨hxy, hy⟩]
  set S : Finset (Fin n) := Finset.univ.filter fun z : Fin n =>
    ∃ hyz : y ≤ z.val, (⟨(⟨x, by omega⟩, ⟨y, hy⟩, z),
      Fin.le_def.mpr hxy, Fin.le_def.mpr hyz⟩ : Orbit n) ∈ P.1
  have hsub : S.image Fin.val ⊆ Finset.Ico y n := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨z, hz, rfl⟩
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hz).2.1, z.isLt⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective S Fin.val_injective, Nat.card_Ico] at hcard
  exact hcard

lemma piOfPP_row_strict {n : ℕ} (P : PlanePartition n) {x y : ℕ}
    (hxy : x ≤ y) (hy1 : y + 1 < n) (hpos : 0 < piOfPP P x (y + 1)) :
    piOfPP P x (y + 1) < piOfPP P x y := by
  have hle : piOfPP P x (y + 1) ≤ n - (y + 1) := piOfPP_le P (by omega) hy1
  let z : Fin n := ⟨y + piOfPP P x (y + 1), by omega⟩
  let p1 : Orbit n := ⟨(⟨x, by omega⟩, ⟨y + 1, hy1⟩, z),
    Fin.le_def.mpr (show x ≤ y + 1 by omega), Fin.le_def.mpr (show y + 1 ≤ z.val by dsimp only [z]; omega)⟩
  have hp1 : p1 ∈ P.1 := by
    rw [piOfPP_mem_iff]; dsimp only [p1, z]; omega
  let p0 : Orbit n := ⟨(⟨x, by omega⟩, ⟨y, by omega⟩, z),
    Fin.le_def.mpr hxy, Fin.le_def.mpr (show y ≤ z.val by dsimp only [z]; omega)⟩
  have hp0 : p0 ∈ P.1 := P.2 p1 hp1 p0 le_rfl (Fin.le_def.mpr (show y ≤ y + 1 by omega)) le_rfl
  rw [piOfPP_mem_iff] at hp0
  dsimp only [p0, z] at hp0
  omega

lemma piOfPP_col_weak {n : ℕ} (P : PlanePartition n) {x y : ℕ}
    (hxy : x + 1 ≤ y) (hy : y < n) :
    piOfPP P (x + 1) y ≤ piOfPP P x y := by
  by_cases h0 : piOfPP P (x + 1) y = 0
  · omega
  · have hle : piOfPP P (x + 1) y ≤ n - y := piOfPP_le P hxy hy
    let z : Fin n := ⟨y + piOfPP P (x + 1) y - 1, by omega⟩
    let p1 : Orbit n := ⟨(⟨x + 1, by omega⟩, ⟨y, hy⟩, z),
      Fin.le_def.mpr hxy, Fin.le_def.mpr (show y ≤ z.val by dsimp only [z]; omega)⟩
    have hp1 : p1 ∈ P.1 := by
      rw [piOfPP_mem_iff]; dsimp only [p1, z]; omega
    let p0 : Orbit n := ⟨(⟨x, by omega⟩, ⟨y, hy⟩, z),
      Fin.le_def.mpr (show x ≤ y by omega), Fin.le_def.mpr (show y ≤ z.val by dsimp only [z]; omega)⟩
    have hp0 : p0 ∈ P.1 := P.2 p1 hp1 p0 (Fin.le_def.mpr (show x ≤ x + 1 by omega)) le_rfl le_rfl
    rw [piOfPP_mem_iff] at hp0
    dsimp only [p0, z] at hp0
    omega

lemma piOfPP_row_anti {n : ℕ} (P : PlanePartition n) {x y₁ y₂ : ℕ}
    (hxy₁ : x ≤ y₁) (hy₁₂ : y₁ ≤ y₂) (hy₂ : y₂ < n) :
    piOfPP P x y₂ ≤ piOfPP P x y₁ := by
  obtain ⟨d, rfl⟩ : ∃ d, y₂ = y₁ + d := ⟨y₂ - y₁, by omega⟩
  induction d with
  | zero => simp
  | succ d' ih =>
    have hstep : piOfPP P x (y₁ + d' + 1) ≤ piOfPP P x (y₁ + d') := by
      by_cases h0 : piOfPP P x (y₁ + d' + 1) = 0
      · omega
      · exact le_of_lt (piOfPP_row_strict P (by omega) (by omega) (by omega))
    exact le_trans hstep (ih (by omega) (by omega))

lemma piOfPP_row_strict_lt {n : ℕ} (P : PlanePartition n) {x y₁ y₂ : ℕ}
    (hxy₁ : x ≤ y₁) (hy₁₂ : y₁ < y₂) (hy₂ : y₂ < n) (hpos : 0 < piOfPP P x y₂) :
    piOfPP P x y₂ < piOfPP P x y₁ := by
  have h1 : piOfPP P x y₂ ≤ piOfPP P x (y₁ + 1) := piOfPP_row_anti P (by omega) (by omega) hy₂
  have h2 : piOfPP P x (y₁ + 1) < piOfPP P x y₁ := piOfPP_row_strict P hxy₁ (by omega) (by omega)
  omega

lemma piOfPP_diag_strict {n : ℕ} (P : PlanePartition n) {x : ℕ}
    (hx1 : x + 1 < n) (hpos : 0 < piOfPP P (x + 1) (x + 1)) :
    piOfPP P (x + 1) (x + 1) < piOfPP P x x := by
  have h1 : piOfPP P (x + 1) (x + 1) ≤ piOfPP P x (x + 1) := piOfPP_col_weak P le_rfl hx1
  have h2 : piOfPP P x (x + 1) < piOfPP P x x := piOfPP_row_strict P le_rfl hx1 (by omega)
  omega

lemma piOfPP_diag_strict_lt {n : ℕ} (P : PlanePartition n) {x₁ x₂ : ℕ}
    (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < n) (hpos : 0 < piOfPP P x₂ x₂) :
    piOfPP P x₂ x₂ < piOfPP P x₁ x₁ := by
  obtain ⟨d, rfl⟩ : ∃ d, x₂ = x₁ + 1 + d := ⟨x₂ - x₁ - 1, by omega⟩
  induction d with
  | zero => exact piOfPP_diag_strict P (by omega) hpos
  | succ d' ih =>
    rw [← add_assoc] at hpos ⊢
    have hstep := piOfPP_diag_strict P (x := x₁ + 1 + d') (by omega) hpos
    have hih := ih (by omega) (by omega) (by omega)
    omega

-- Number of non-empty rows and row lengths
def ppRows {n : ℕ} (P : PlanePartition n) : ℕ :=
  ((Finset.range n).filter fun x => 0 < piOfPP P x x).card

lemma ppRows_le {n : ℕ} (P : PlanePartition n) : ppRows P ≤ n := by
  unfold ppRows
  exact le_trans (Finset.card_filter_le _ _) (by simp)

lemma piOfPP_diag_pos_iff {n : ℕ} (P : PlanePartition n) {x : ℕ} (hx : x < n) :
    0 < piOfPP P x x ↔ x < ppRows P := by
  set A := (Finset.range n).filter fun x => 0 < piOfPP P x x
  have hA : A = Finset.Ico 0 (0 + A.card) := by
    apply finset_eq_Ico_of_down 0 A (fun _ _ => Nat.zero_le _)
    intro m hm m' _ hmm'
    rcases Finset.mem_filter.mp hm with ⟨hmr, hmpos⟩
    have hmn : m < n := Finset.mem_range.mp hmr
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rcases eq_or_lt_of_le hmm' with rfl | hlt
    · exact hmpos
    · have := piOfPP_diag_strict_lt P hlt hmn hmpos; omega
  have hmem : x ∈ A ↔ x < ppRows P := by
    rw [hA, Finset.mem_Ico, zero_add]; simp [ppRows, A]
  simp only [A, Finset.mem_filter, Finset.mem_range, hx, true_and] at hmem
  exact hmem

def ppRowLen {n : ℕ} (P : PlanePartition n) (x : ℕ) : ℕ :=
  ((Finset.Ico x n).filter fun y => 0 < piOfPP P x y).card

lemma piOfPP_pos_iff {n : ℕ} (P : PlanePartition n) {x y : ℕ} (hxy : x ≤ y) (hy : y < n) :
    0 < piOfPP P x y ↔ y < x + ppRowLen P x := by
  set A := (Finset.Ico x n).filter fun y => 0 < piOfPP P x y
  have hA : A = Finset.Ico x (x + A.card) := by
    apply finset_eq_Ico_of_down x A (fun m hm => (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).1)
    intro m hm m' hxm' hmm'
    rcases Finset.mem_filter.mp hm with ⟨hmI, hmpos⟩
    have hmn : m < n := (Finset.mem_Ico.mp hmI).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hxm', by omega⟩, ?_⟩
    have := piOfPP_row_anti P hxm' hmm' hmn
    omega
  have hmem : y ∈ A ↔ y < x + ppRowLen P x := by
    rw [hA, Finset.mem_Ico]; simp [hxy, ppRowLen, A]
  simp only [A, Finset.mem_filter, Finset.mem_Ico, hxy, hy, and_self, true_and] at hmem
  exact hmem

lemma ppRowLen_le {n : ℕ} (P : PlanePartition n) (x : ℕ) : ppRowLen P x ≤ n - x := by
  unfold ppRowLen
  exact le_trans (Finset.card_filter_le _ _) (by rw [Nat.card_Ico])

lemma ppRowLen_pos {n : ℕ} (P : PlanePartition n) {x : ℕ} (hx : x < ppRows P) :
    0 < ppRowLen P x := by
  have hxn : x < n := lt_of_lt_of_le hx (ppRows_le P)
  have hpos : 0 < piOfPP P x x := (piOfPP_diag_pos_iff P hxn).mpr hx
  have := (piOfPP_pos_iff P le_rfl hxn).mp hpos
  omega

lemma ppRowLen_strict {n : ℕ} (P : PlanePartition n) {x : ℕ} (hx1 : x + 1 < ppRows P) :
    ppRowLen P (x + 1) < ppRowLen P x := by
  have hpos1 : 0 < ppRowLen P (x + 1) := ppRowLen_pos P hx1
  have hle1 : ppRowLen P (x + 1) ≤ n - (x + 1) := ppRowLen_le P (x + 1)
  have hx1n : x + 1 < n := lt_of_lt_of_le hx1 (ppRows_le P)
  let y := x + ppRowLen P (x + 1)
  have hy_in : 0 < piOfPP P (x + 1) y :=
    (piOfPP_pos_iff P (by omega) (by omega)).mpr (by dsimp only [y]; omega)
  have hy_x : 0 < piOfPP P x y := lt_of_lt_of_le hy_in (piOfPP_col_weak P (by omega) (by omega))
  have := (piOfPP_pos_iff P (by omega) (by omega)).mp hy_x
  dsimp only [y] at this; omega

lemma ppRowLen_strict_lt {n : ℕ} (P : PlanePartition n) {x₁ x₂ : ℕ}
    (hx₁₂ : x₁ < x₂) (hx₂ : x₂ < ppRows P) :
    ppRowLen P x₂ < ppRowLen P x₁ := by
  obtain ⟨d, rfl⟩ : ∃ d, x₂ = x₁ + 1 + d := ⟨x₂ - x₁ - 1, by omega⟩
  induction d with
  | zero => exact ppRowLen_strict P hx₂
  | succ d' ih =>
    rw [← add_assoc] at hx₂ ⊢
    have h1 := ppRowLen_strict P (x := x₁ + 1 + d') hx₂
    have h2 := ih (by omega) (by omega)
    omega

-- Forward map: PlanePartition n → AllNIFamilies n
def ppI {n : ℕ} (P : PlanePartition n) : Finset (Fin n) :=
  Finset.univ.filter fun a : Fin n => ∃ x < ppRows P, ppRowLen P x = a.val + 1

def ppJ {n : ℕ} (P : PlanePartition n) : Finset (Fin n) :=
  Finset.univ.filter fun b : Fin n => ∃ x < ppRows P, piOfPP P x x = b.val + 1

lemma ppI_card {n : ℕ} (P : PlanePartition n) : (ppI P).card = ppRows P := by
  have hr := ppRows_le P
  symm
  rw [← Fintype.card_fin (ppRows P), ← Finset.card_univ]
  refine Finset.card_nbij (fun x : Fin (ppRows P) =>
      (⟨ppRowLen P x.val - 1, by
        have := ppRowLen_le P x.val; have := ppRowLen_pos P x.isLt; omega⟩ : Fin n)) ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_coe, ppI, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x.val, x.isLt, by have := ppRowLen_pos P x.isLt; omega⟩
  · intro x₁ _ x₂ _ heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    have hp1 := ppRowLen_pos P x₁.isLt
    have hp2 := ppRowLen_pos P x₂.isLt
    have hlen : ppRowLen P x₁.val = ppRowLen P x₂.val := by omega
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt (ppRowLen_strict_lt P hlt x₂.isLt)) hlen.symm
    · exact (ne_of_lt (ppRowLen_strict_lt P hgt x₁.isLt)) hlen
  · intro a ha
    simp only [Finset.mem_coe, ppI, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨x, hx, hlen⟩
    refine ⟨⟨x, hx⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    apply Fin.ext; dsimp only; omega

lemma ppJ_card {n : ℕ} (P : PlanePartition n) : (ppJ P).card = ppRows P := by
  have hr := ppRows_le P
  symm
  rw [← Fintype.card_fin (ppRows P), ← Finset.card_univ]
  refine Finset.card_nbij (fun x : Fin (ppRows P) =>
      (⟨piOfPP P x.val x.val - 1, by
        have hle := piOfPP_le P le_rfl (lt_of_lt_of_le x.isLt hr)
        have hpos := (piOfPP_diag_pos_iff P (lt_of_lt_of_le x.isLt hr)).mpr x.isLt
        omega⟩ : Fin n)) ?_ ?_ ?_
  · intro x _
    have hpos := (piOfPP_diag_pos_iff P (lt_of_lt_of_le x.isLt hr)).mpr x.isLt
    simp only [Finset.mem_coe, ppJ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x.val, x.isLt, by omega⟩
  · intro x₁ _ x₂ _ heq
    have hv := congrArg Fin.val heq
    dsimp only at hv
    have hp1 := (piOfPP_diag_pos_iff P (lt_of_lt_of_le x₁.isLt hr)).mpr x₁.isLt
    have hp2 := (piOfPP_diag_pos_iff P (lt_of_lt_of_le x₂.isLt hr)).mpr x₂.isLt
    have hlen : piOfPP P x₁.val x₁.val = piOfPP P x₂.val x₂.val := by omega
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt (piOfPP_diag_strict_lt P hlt (lt_of_lt_of_le x₂.isLt hr) hp2)) hlen.symm
    · exact (ne_of_lt (piOfPP_diag_strict_lt P hgt (lt_of_lt_of_le x₁.isLt hr) hp1)) hlen
  · intro b hb
    simp only [Finset.mem_coe, ppJ, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    rcases hb with ⟨x, hx, hlen⟩
    refine ⟨⟨x, hx⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    apply Fin.ext; dsimp only; omega

lemma ppI_orderEmb_val {n : ℕ} (P : PlanePartition n) (k : Fin (ppI P).card) :
    ((ppI P).orderEmbOfFin rfl k).val = ppRowLen P ((ppI P).card - 1 - k.val) - 1 := by
  have hrc : (ppI P).card = ppRows P := ppI_card P
  let f : Fin (ppI P).card → Fin n := fun i =>
    ⟨ppRowLen P ((ppI P).card - 1 - i.val) - 1, by
      have hx : (ppI P).card - 1 - i.val < ppRows P := by omega
      have hle := ppRowLen_le P ((ppI P).card - 1 - i.val)
      have hpos := ppRowLen_pos P hx
      have hr := ppRows_le P
      omega⟩
  have hf : f = (ppI P).orderEmbOfFin rfl := by
    apply Finset.orderEmbOfFin_unique rfl
    · intro i
      simp only [ppI, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx : (ppI P).card - 1 - i.val < ppRows P := by omega
      have hpos := ppRowLen_pos P hx
      exact ⟨(ppI P).card - 1 - i.val, hx, by dsimp only [f]; omega⟩
    · intro i j hij
      apply Fin.lt_def.mpr; dsimp only [f]
      have hx1 : (ppI P).card - 1 - j.val < (ppI P).card - 1 - i.val := by
        have := Fin.lt_def.mp hij; omega
      have hx2 : (ppI P).card - 1 - i.val < ppRows P := by omega
      have hlt := ppRowLen_strict_lt P hx1 hx2
      have hpos := ppRowLen_pos P hx2
      omega
  have := congrArg Fin.val (congrFun hf k)
  exact this.symm

lemma ppJ_orderEmb_val {n : ℕ} (P : PlanePartition n)
    (hIJ : (ppI P).card = (ppJ P).card) (k : Fin (ppI P).card) :
    ((ppJ P).orderEmbOfFin hIJ.symm k).val =
      piOfPP P ((ppI P).card - 1 - k.val) ((ppI P).card - 1 - k.val) - 1 := by
  have hrc : (ppI P).card = ppRows P := ppI_card P
  have hr := ppRows_le P
  let f : Fin (ppI P).card → Fin n := fun i =>
    ⟨piOfPP P ((ppI P).card - 1 - i.val) ((ppI P).card - 1 - i.val) - 1, by
      have hx : (ppI P).card - 1 - i.val < ppRows P := by omega
      have hle := piOfPP_le P le_rfl (lt_of_lt_of_le hx hr)
      have hpos := (piOfPP_diag_pos_iff P (lt_of_lt_of_le hx hr)).mpr hx
      omega⟩
  have hf : f = (ppJ P).orderEmbOfFin hIJ.symm := by
    apply Finset.orderEmbOfFin_unique hIJ.symm
    · intro i
      simp only [ppJ, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx : (ppI P).card - 1 - i.val < ppRows P := by omega
      have hpos := (piOfPP_diag_pos_iff P (lt_of_lt_of_le hx hr)).mpr hx
      exact ⟨(ppI P).card - 1 - i.val, hx, by dsimp only [f]; omega⟩
    · intro i j hij
      apply Fin.lt_def.mpr; dsimp only [f]
      have hx1 : (ppI P).card - 1 - j.val < (ppI P).card - 1 - i.val := by
        have := Fin.lt_def.mp hij; omega
      have hx2 : (ppI P).card - 1 - i.val < ppRows P := by omega
      have hpos := (piOfPP_diag_pos_iff P (lt_of_lt_of_le hx2 hr)).mpr hx2
      have hlt := piOfPP_diag_strict_lt P hx1 (lt_of_lt_of_le hx2 hr) hpos
      omega
  have := congrArg Fin.val (congrFun hf k)
  exact this.symm

def ppS {n : ℕ} (P : PlanePartition n) (k : Fin (ppI P).card) : Finset ℕ :=
  let x := (ppI P).card - 1 - k.val
  ((Finset.Ico (x + 1) n).filter fun y => 0 < piOfPP P x y).image fun y => piOfPP P x y - 1

def ppToFamily {n : ℕ} (P : PlanePartition n) :
    Σ (I : Finset (Fin n)) (_J : Finset (Fin n)), Fin I.card → Finset ℕ :=
  ⟨ppI P, ppJ P, ppS P⟩

lemma ppS_mem_pathSet {n : ℕ} (P : PlanePartition n) (hIJ : (ppI P).card = (ppJ P).card)
    (k : Fin (ppI P).card) :
    ppS P k ∈ PathSet ((ppI P).orderEmbOfFin rfl k).val ((ppJ P).orderEmbOfFin hIJ.symm k).val := by
  rw [ppI_orderEmb_val, ppJ_orderEmb_val P hIJ, PathSet, Finset.mem_powersetCard]
  set x := (ppI P).card - 1 - k.val
  have hrc : (ppI P).card = ppRows P := ppI_card P
  have hx : x < ppRows P := by omega
  have hxn : x < n := lt_of_lt_of_le hx (ppRows_le P)
  have hpos_x : 0 < piOfPP P x x := (piOfPP_diag_pos_iff P hxn).mpr hx
  constructor
  · intro v hv
    unfold ppS at hv
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    rcases Finset.mem_filter.mp hy with ⟨hyI, hypos⟩
    rcases Finset.mem_Ico.mp hyI with ⟨hxy, hyn⟩
    have hlt := piOfPP_row_strict_lt P le_rfl (show x < y by omega) hyn hypos
    exact Finset.mem_range.mpr (by dsimp only [x] at hlt ⊢; omega)
  · have hinj : Set.InjOn (fun y => piOfPP P x y - 1)
        (((Finset.Ico (x + 1) n).filter fun y => 0 < piOfPP P x y) : Set ℕ) := by
      intro y₁ hy₁ y₂ hy₂ heq
      dsimp only at heq
      rcases Finset.mem_filter.mp hy₁ with ⟨hy₁I, hy₁pos⟩
      rcases Finset.mem_filter.mp hy₂ with ⟨hy₂I, hy₂pos⟩
      rcases Finset.mem_Ico.mp hy₁I with ⟨hx₁, hy₁n⟩
      rcases Finset.mem_Ico.mp hy₂I with ⟨hx₂, hy₂n⟩
      have hpeq : piOfPP P x y₁ = piOfPP P x y₂ := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (ne_of_lt (piOfPP_row_strict_lt P (by omega) hlt hy₂n hy₂pos)) hpeq.symm
      · exact (ne_of_lt (piOfPP_row_strict_lt P (by omega) hgt hy₁n hy₁pos)) hpeq
    unfold ppS
    rw [Finset.card_image_of_injOn hinj]
    have hsplit : (Finset.Ico x n).filter (fun y => 0 < piOfPP P x y) =
        insert x ((Finset.Ico (x + 1) n).filter fun y => 0 < piOfPP P x y) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hxy, hyn⟩, hypos⟩
        rcases eq_or_lt_of_le hxy with rfl | hlt
        · left; rfl
        · right; exact ⟨⟨hlt, hyn⟩, hypos⟩
      · rintro (rfl | ⟨⟨hxy, hyn⟩, hypos⟩)
        · exact ⟨⟨le_rfl, hxn⟩, hpos_x⟩
        · exact ⟨⟨by omega, hyn⟩, hypos⟩
    have hnot : x ∉ (Finset.Ico (x + 1) n).filter fun y => 0 < piOfPP P x y := by
      simp
    have hcard := congrArg Finset.card hsplit
    rw [Finset.card_insert_of_notMem hnot] at hcard
    change ppRowLen P x = ((Finset.Ico (x + 1) n).filter fun y => 0 < piOfPP P x y).card + 1 at hcard
    omega

lemma pathHeight_ppS {n : ℕ} (P : PlanePartition n) (k : Fin (ppI P).card) (u : ℕ) :
    pathHeight (ppS P k) u =
      ((Finset.Ico ((ppI P).card - 1 - k.val + 1) n).filter fun y =>
        u + 1 ≤ piOfPP P ((ppI P).card - 1 - k.val) y).card := by
  set x := (ppI P).card - 1 - k.val
  unfold pathHeight ppS
  have heq :
      (((Finset.Ico (x + 1) n).filter fun y => 0 < piOfPP P x y).image fun y => piOfPP P x y - 1).filter (u ≤ ·)
      = ((Finset.Ico (x + 1) n).filter fun y => u + 1 ≤ piOfPP P x y).image fun y => piOfPP P x y - 1 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, ⟨hyI, hypos⟩, rfl⟩, huv⟩
      exact ⟨y, ⟨hyI, by omega⟩, rfl⟩
    · rintro ⟨y, ⟨hyI, huy⟩, rfl⟩
      exact ⟨⟨y, ⟨hyI, by omega⟩, rfl⟩, by omega⟩
  rw [heq]
  apply Finset.card_image_of_injOn
  intro y₁ hy₁ y₂ hy₂ heq'
  dsimp only at heq'
  rcases Finset.mem_filter.mp hy₁ with ⟨hy₁I, hy₁u⟩
  rcases Finset.mem_filter.mp hy₂ with ⟨hy₂I, hy₂u⟩
  rcases Finset.mem_Ico.mp hy₁I with ⟨hx₁, hy₁n⟩
  rcases Finset.mem_Ico.mp hy₂I with ⟨hx₂, hy₂n⟩
  have hpeq : piOfPP P x y₁ = piOfPP P x y₂ := by omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (ne_of_lt (piOfPP_row_strict_lt P (by omega) hlt hy₂n (by omega))) hpeq.symm
  · exact (ne_of_lt (piOfPP_row_strict_lt P (by omega) hgt hy₁n (by omega))) hpeq

lemma ppToFamily_mem {n : ℕ} (P : PlanePartition n) : ppToFamily P ∈ AllNIFamilies n := by
  have hIJ : (ppI P).card = (ppJ P).card := (ppI_card P).trans (ppJ_card P).symm
  unfold AllNIFamilies ppToFamily
  simp only [Finset.mem_sigma, Finset.mem_univ, true_and, dif_pos hIJ]
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (ppS_mem_pathSet P hIJ), ?_⟩
  rw [nonIntersecting_iff_lt
    (fun i j hij => Fin.lt_def.mp (((ppI P).orderEmbOfFin rfl).strictMono hij))
    (fun i j hij => Fin.lt_def.mp (((ppJ P).orderEmbOfFin hIJ.symm).strictMono hij))
    (ppS_mem_pathSet P hIJ)]
  -- Adjacent step: k < k + 1
  have hadj : ∀ (k : Fin (ppI P).card) (hk : k.val + 1 < (ppI P).card) (u : ℕ),
      u ≤ ((ppJ P).orderEmbOfFin hIJ.symm k).val →
      pathHeight (ppS P k) u < pathHeight (ppS P ⟨k.val + 1, hk⟩) u := by
    intro k hk u hub
    rw [ppJ_orderEmb_val P hIJ] at hub
    rw [pathHeight_ppS, pathHeight_ppS]
    set x := (ppI P).card - 1 - (k.val + 1)
    have hx1 : (ppI P).card - 1 - k.val = x + 1 := by omega
    rw [hx1] at hub ⊢
    have hrc : (ppI P).card = ppRows P := ppI_card P
    have hx1n : x + 1 < n := lt_of_lt_of_le (by omega : x + 1 < ppRows P) (ppRows_le P)
    have hdiag : u + 1 ≤ piOfPP P (x + 1) (x + 1) := by
      have hpos := (piOfPP_diag_pos_iff P hx1n).mpr (by omega)
      omega
    have hsub :
        insert (x + 1) ((Finset.Ico (x + 1 + 1) n).filter fun y => u + 1 ≤ piOfPP P (x + 1) y)
        ⊆ (Finset.Ico (x + 1) n).filter fun y => u + 1 ≤ piOfPP P x y := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico] at hy ⊢
      rcases hy with rfl | ⟨⟨hxy, hyn⟩, huy⟩
      · exact ⟨⟨le_rfl, hx1n⟩, le_trans hdiag (piOfPP_col_weak P le_rfl hx1n)⟩
      · exact ⟨⟨by omega, hyn⟩, le_trans huy (piOfPP_col_weak P (by omega) hyn)⟩
    have hnot : x + 1 ∉ (Finset.Ico (x + 1 + 1) n).filter fun y => u + 1 ≤ piOfPP P (x + 1) y := by
      simp
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hc
    omega
  intro p q hpq u hub
  have hlt : p.val < q.val := Fin.lt_def.mp hpq
  obtain ⟨d, hd⟩ : ∃ d, q.val = p.val + 1 + d := ⟨q.val - p.val - 1, by omega⟩
  have hgen : ∀ (d : ℕ) (hd : p.val + 1 + d < (ppI P).card),
      pathHeight (ppS P p) u < pathHeight (ppS P ⟨p.val + 1 + d, hd⟩) u := by
    intro d
    induction d with
    | zero =>
      intro hd'
      exact hadj p hd' u hub
    | succ d' ih =>
      intro hd'
      have h1 := ih (by omega)
      have hle_b : ((ppJ P).orderEmbOfFin hIJ.symm p).val ≤
          ((ppJ P).orderEmbOfFin hIJ.symm ⟨p.val + 1 + d', by omega⟩).val :=
        Fin.le_def.mp (((ppJ P).orderEmbOfFin hIJ.symm).monotone (Fin.le_def.mpr (by dsimp only; omega)))
      have h2 := hadj ⟨p.val + 1 + d', by omega⟩ hd' u (le_trans hub hle_b)
      exact lt_trans h1 h2
  have hq_eq : q = ⟨p.val + 1 + d, by omega⟩ := Fin.ext hd
  rw [hq_eq]
  exact hgen d (by omega)

lemma ppToFamily_weight {n : ℕ} (P : PlanePartition n) :
    (X : ℤ[X]) ^ P.1.card = familyWeight (ppToFamily P) := by
  have hIJ : (ppI P).card = (ppJ P).card := (ppI_card P).trans (ppJ_card P).symm
  unfold familyWeight ppToFamily
  rw [dif_pos hIJ]
  unfold pathWeight
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [piOfPP_card]
  have hrc : (ppI P).card = ppRows P := ppI_card P
  have hr := ppRows_le P
  -- Split ∑ x ∈ range n into x < ppRows P and x ≥ ppRows P
  have hzero_tail :
      (∑ x ∈ Finset.range n, ∑ y ∈ Finset.Ico x n, piOfPP P x y) =
        ∑ x ∈ Finset.range (ppRows P), ∑ y ∈ Finset.Ico x n, piOfPP P x y := by
    symm
    refine Finset.sum_subset (Finset.range_mono hr) ?_
    intro x hxn hxnot
    have hxn' : x < n := Finset.mem_range.mp hxn
    have hge : ppRows P ≤ x := by simp only [Finset.mem_range] at hxnot; omega
    apply Finset.sum_eq_zero
    intro y hy
    rcases Finset.mem_Ico.mp hy with ⟨hxy, hyn⟩
    have h0 : piOfPP P x x = 0 := by
      by_contra hne
      have := (piOfPP_diag_pos_iff P hxn').mp (by omega)
      omega
    have hle := piOfPP_row_anti P le_rfl hxy hyn
    omega
  rw [hzero_tail]
  dsimp only
  symm
  refine Finset.sum_nbij (fun k : Fin (ppI P).card => (ppI P).card - 1 - k.val) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_range.mpr (by omega)
  · intro k₁ _ k₂ _ h; dsimp only at h; apply Fin.ext; omega
  · intro x hx
    have hx' : x < ppRows P := Finset.mem_range.mp hx
    exact ⟨⟨(ppI P).card - 1 - x, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩
  · intro k _
    set x := (ppI P).card - 1 - k.val
    have hx : x < ppRows P := by omega
    have hxn : x < n := lt_of_lt_of_le hx hr
    have hpos_x : 0 < piOfPP P x x := (piOfPP_diag_pos_iff P hxn).mpr hx
    rw [ppJ_orderEmb_val P hIJ]
    have hdiag : piOfPP P x x - 1 + 1 = piOfPP P x x := by omega
    rw [hdiag]
    -- Compute ∑ u ∈ ppS P k, (u + 1) = ∑ y ∈ Ico (x+1) n, piOfPP P x y
    have hSsum : (∑ u ∈ ppS P k, (u + 1)) = ∑ y ∈ Finset.Ico (x + 1) n, piOfPP P x y := by
      have hinj : Set.InjOn (fun y => piOfPP P x y - 1)
          (((Finset.Ico (x + 1) n).filter fun y => 0 < piOfPP P x y) : Set ℕ) := by
        intro y₁ hy₁ y₂ hy₂ heq
        dsimp only at heq
        rcases Finset.mem_filter.mp hy₁ with ⟨hy₁I, hy₁pos⟩
        rcases Finset.mem_filter.mp hy₂ with ⟨hy₂I, hy₂pos⟩
        rcases Finset.mem_Ico.mp hy₁I with ⟨hx₁, hy₁n⟩
        rcases Finset.mem_Ico.mp hy₂I with ⟨hx₂, hy₂n⟩
        have hpeq : piOfPP P x y₁ = piOfPP P x y₂ := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (ne_of_lt (piOfPP_row_strict_lt P (by omega) hlt hy₂n hy₂pos)) hpeq.symm
        · exact (ne_of_lt (piOfPP_row_strict_lt P (by omega) hgt hy₁n hy₁pos)) hpeq
      unfold ppS
      rw [Finset.sum_image hinj]
      have hcongr :
          ∑ y ∈ (Finset.Ico (x + 1) n).filter (fun y => 0 < piOfPP P x y), (piOfPP P x y - 1 + 1) =
            ∑ y ∈ (Finset.Ico (x + 1) n).filter (fun y => 0 < piOfPP P x y), piOfPP P x y := by
        refine Finset.sum_congr rfl fun y hy => ?_
        have := (Finset.mem_filter.mp hy).2; omega
      rw [hcongr]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro y hy hnot
      simp only [Finset.mem_filter, hy, true_and] at hnot
      omega
    rw [hSsum]
    have hIco : Finset.Ico x n = insert x (Finset.Ico (x + 1) n) := by
      ext y; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp)]

-- Injectivity of ppToFamily
lemma ppToFamily_inj {n : ℕ} {P₁ P₂ : PlanePartition n}
    (h : ppToFamily P₁ = ppToFamily P₂) : P₁ = P₂ := by
  have hI : ppI P₁ = ppI P₂ := congrArg Sigma.fst h
  have hJ : ppJ P₁ = ppJ P₂ := by
    have := congrArg (fun t => t.2.1) h; exact this
  have hrows : ppRows P₁ = ppRows P₂ := by
    rw [← ppI_card P₁, ← ppI_card P₂, hI]
  -- Show piOfPP P₁ x y = piOfPP P₂ x y for all x ≤ y < n
  have hpi : ∀ x y, x ≤ y → y < n → piOfPP P₁ x y = piOfPP P₂ x y := by
    intro x y hxy hyn
    by_cases hx : x < ppRows P₁
    · have hx2 : x < ppRows P₂ := hrows ▸ hx
      have hIJ₁ : (ppI P₁).card = (ppJ P₁).card := (ppI_card P₁).trans (ppJ_card P₁).symm
      have hIJ₂ : (ppI P₂).card = (ppJ P₂).card := (ppI_card P₂).trans (ppJ_card P₂).symm
      let k₁ : Fin (ppI P₁).card := ⟨(ppI P₁).card - 1 - x, by rw [ppI_card]; omega⟩
      let k₂ : Fin (ppI P₂).card := ⟨(ppI P₂).card - 1 - x, by rw [ppI_card]; omega⟩
      have hlen_eq : ppRowLen P₁ x = ppRowLen P₂ x := by
        have h1 := ppI_orderEmb_val P₁ k₁
        have h2 := ppI_orderEmb_val P₂ k₂
        have hx1 : (ppI P₁).card - 1 - k₁.val = x := by dsimp only [k₁]; rw [ppI_card]; omega
        have hx2' : (ppI P₂).card - 1 - k₂.val = x := by dsimp only [k₂]; rw [ppI_card]; omega
        rw [hx1] at h1; rw [hx2'] at h2
        have hemb : ((ppI P₁).orderEmbOfFin rfl k₁).val = ((ppI P₂).orderEmbOfFin rfl k₂).val := by
          have : ∀ (I₁ I₂ : Finset (Fin n)) (hI : I₁ = I₂) (i₁ : Fin I₁.card) (i₂ : Fin I₂.card),
              i₁.val = i₂.val → (I₁.orderEmbOfFin rfl i₁).val = (I₂.orderEmbOfFin rfl i₂).val := by
            intro I₁ I₂ hI; subst hI; intro i₁ i₂ hv; rw [Fin.ext hv]
          exact this (ppI P₁) (ppI P₂) hI k₁ k₂ (by dsimp only [k₁, k₂]; rw [hI])
        have hp1 := ppRowLen_pos P₁ hx
        have hp2 := ppRowLen_pos P₂ hx2
        omega
      have hdiag_eq : piOfPP P₁ x x = piOfPP P₂ x x := by
        have h1 := ppJ_orderEmb_val P₁ hIJ₁ k₁
        have h2 := ppJ_orderEmb_val P₂ hIJ₂ k₂
        have hx1 : (ppI P₁).card - 1 - k₁.val = x := by dsimp only [k₁]; rw [ppI_card]; omega
        have hx2' : (ppI P₂).card - 1 - k₂.val = x := by dsimp only [k₂]; rw [ppI_card]; omega
        rw [hx1] at h1; rw [hx2'] at h2
        have hemb : ((ppJ P₁).orderEmbOfFin hIJ₁.symm k₁).val =
            ((ppJ P₂).orderEmbOfFin hIJ₂.symm k₂).val := by
          have : ∀ (J₁ J₂ : Finset (Fin n)) {r₁ r₂ : ℕ} (hJ : J₁ = J₂) (hr : r₁ = r₂)
              (h₁ : J₁.card = r₁) (h₂ : J₂.card = r₂) (i₁ : Fin r₁) (i₂ : Fin r₂),
              i₁.val = i₂.val → (J₁.orderEmbOfFin h₁ i₁).val = (J₂.orderEmbOfFin h₂ i₂).val := by
            intro J₁ J₂ r₁ r₂ hJ hr; subst hJ; subst hr; intro _ _ i₁ i₂ hv; rw [Fin.ext hv]
          exact this (ppJ P₁) (ppJ P₂) hJ (by rw [hI]) hIJ₁.symm hIJ₂.symm k₁ k₂
            (by dsimp only [k₁, k₂]; rw [hI])
        have hp1 := (piOfPP_diag_pos_iff P₁ (by omega)).mpr hx
        have hp2 := (piOfPP_diag_pos_iff P₂ (by omega)).mpr hx2
        omega
      have hS_eq : ppS P₁ k₁ = ppS P₂ k₂ := by
        have : ∀ (I₁ I₂ J₁ J₂ : Finset (Fin n)) (S₁ : Fin I₁.card → Finset ℕ) (S₂ : Fin I₂.card → Finset ℕ),
            (⟨I₁, J₁, S₁⟩ : Σ (I : Finset (Fin n)) (_J : Finset (Fin n)), Fin I.card → Finset ℕ) = ⟨I₂, J₂, S₂⟩ →
            ∀ (i₁ : Fin I₁.card) (i₂ : Fin I₂.card), i₁.val = i₂.val → S₁ i₁ = S₂ i₂ := by
          intro I₁ I₂ J₁ J₂ S₁ S₂ heq
          cases heq
          intro i₁ i₂ hv; rw [Fin.ext hv]
        exact this (ppI P₁) (ppI P₂) (ppJ P₁) (ppJ P₂) (ppS P₁) (ppS P₂) h k₁ k₂
          (by dsimp only [k₁, k₂]; rw [hI])
      -- Both rows have the same set of positive values T = insert (pi x x - 1) (ppS k)
      by_cases hy : y < x + ppRowLen P₁ x
      · set L := ppRowLen P₁ x
        have hL2 : ppRowLen P₂ x = L := hlen_eq.symm
        set T : Finset ℕ := insert (piOfPP P₁ x x - 1) (ppS P₁ k₁)
        have hTcard : T.card = L := by
          have hmem_S := ppS_mem_pathSet P₁ hIJ₁ k₁
          rw [ppI_orderEmb_val, ppJ_orderEmb_val P₁ hIJ₁] at hmem_S
          have hx1 : (ppI P₁).card - 1 - k₁.val = x := by dsimp only [k₁]; rw [ppI_card]; omega
          rw [hx1] at hmem_S
          have hnot : piOfPP P₁ x x - 1 ∉ ppS P₁ k₁ := by
            intro hm
            have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp hmem_S).1 hm)
            omega
          rw [Finset.card_insert_of_notMem hnot, (Finset.mem_powersetCard.mp hmem_S).2]
          have := ppRowLen_pos P₁ hx; omega
        let f₁ : Fin L → ℕ := fun d => piOfPP P₁ x (x + (L - 1 - d.val)) - 1
        let f₂ : Fin L → ℕ := fun d => piOfPP P₂ x (x + (L - 1 - d.val)) - 1
        have hf_eq : ∀ (P : PlanePartition n) (hxP : x < ppRows P) (hLP : ppRowLen P x = L)
            (hdiagP : piOfPP P x x = piOfPP P₁ x x)
            (hSP : ((Finset.Ico (x + 1) n).filter fun y => 0 < piOfPP P x y).image (fun y => piOfPP P x y - 1) = ppS P₁ k₁),
            (fun d : Fin L => piOfPP P x (x + (L - 1 - d.val)) - 1) = T.orderEmbOfFin hTcard := by
          intro P hxP hLP hdiagP hSP
          apply Finset.orderEmbOfFin_unique hTcard
          · intro d
            have hle_L := ppRowLen_le P x
            have hpos_d : 0 < piOfPP P x (x + (L - 1 - d.val)) :=
              (piOfPP_pos_iff P (by omega) (by omega)).mpr (by omega)
            by_cases hd : d.val = L - 1
            · have : x + (L - 1 - d.val) = x := by omega
              rw [this, hdiagP]; exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              rw [← hSP]
              exact Finset.mem_image.mpr ⟨x + (L - 1 - d.val),
                Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hpos_d⟩, rfl⟩
          · intro d₁ d₂ hd₁₂
            dsimp only
            have hle_L := ppRowLen_le P x
            have hlt_y : x + (L - 1 - d₂.val) < x + (L - 1 - d₁.val) := by
              have := Fin.lt_def.mp hd₁₂; omega
            have hpos1 : 0 < piOfPP P x (x + (L - 1 - d₁.val)) :=
              (piOfPP_pos_iff P (by omega) (by omega)).mpr (by omega)
            have hstr := piOfPP_row_strict_lt P (by omega) hlt_y (by omega) hpos1
            omega
        have hx1 : (ppI P₁).card - 1 - k₁.val = x := by dsimp only [k₁]; rw [ppI_card]; omega
        have hx2' : (ppI P₂).card - 1 - k₂.val = x := by dsimp only [k₂]; rw [ppI_card]; omega
        have hf1 := hf_eq P₁ hx rfl rfl (by unfold ppS; rw [hx1])
        have hf2 := hf_eq P₂ hx2 hL2 hdiag_eq.symm (by rw [hS_eq]; unfold ppS; rw [hx2'])
        let d : Fin L := ⟨L - 1 - (y - x), by omega⟩
        have hval := congrFun (hf1.trans hf2.symm) d
        have hyd : x + (L - 1 - d.val) = y := by dsimp only [d]; omega
        rw [hyd] at hval
        have hp1 : 0 < piOfPP P₁ x y := (piOfPP_pos_iff P₁ hxy hyn).mpr hy
        have hp2 : 0 < piOfPP P₂ x y := (piOfPP_pos_iff P₂ hxy hyn).mpr (by omega)
        omega
      · have h01 : piOfPP P₁ x y = 0 := by
          by_contra hne; exact hy ((piOfPP_pos_iff P₁ hxy hyn).mp (by omega))
        have h02 : piOfPP P₂ x y = 0 := by
          by_contra hne; exact hy (hlen_eq ▸ (piOfPP_pos_iff P₂ hxy hyn).mp (by omega))
        omega
    · have h01 : piOfPP P₁ x x = 0 := by
        by_contra hne; exact hx ((piOfPP_diag_pos_iff P₁ (by omega)).mp (by omega))
      have h02 : piOfPP P₂ x x = 0 := by
        by_contra hne; exact hx (hrows ▸ (piOfPP_diag_pos_iff P₂ (by omega)).mp (by omega))
      have hle1 := piOfPP_row_anti P₁ le_rfl hxy hyn
      have hle2 := piOfPP_row_anti P₂ le_rfl hxy hyn
      omega
  apply Subtype.ext
  ext p
  rw [piOfPP_mem_iff, piOfPP_mem_iff,
    hpi p.1.1.val p.1.2.1.val (Fin.le_def.mp p.2.1) p.1.2.1.isLt]

-- All orbits Finset (computable, avoids local Fintype instance issues)
def allOrbits (n : ℕ) : Finset (Orbit n) :=
  let s : Finset (Fin n × Fin n × Fin n) :=
    (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)).filter fun p => p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2
  s.attach.map ⟨fun (q : {p // p ∈ s}) => ⟨q.1, (Finset.mem_filter.mp q.2).2⟩,
    fun _ _ h => Subtype.ext (congrArg (fun o : Orbit n => o.1) h)⟩

lemma mem_allOrbits {n : ℕ} (p : Orbit n) : p ∈ allOrbits n := by
  unfold allOrbits
  rw [Finset.mem_map]
  refine ⟨⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, p.2⟩⟩,
    Finset.mem_attach _ _, rfl⟩

-- Inverse map construction: from ⟨I, J, S⟩ ∈ AllNIFamilies n to PlanePartition n
def piOfFamily {n : ℕ} (I J : Finset (Fin n)) (hIJ : I.card = J.card)
    (S : Fin I.card → Finset ℕ) (x y : ℕ) : ℕ :=
  if hx : x < I.card ∧ x ≤ y then
    let k : Fin I.card := ⟨I.card - 1 - x, by omega⟩
    let b := (J.orderEmbOfFin hIJ.symm k).val
    let T := insert b (S k)
    if hy : y - x < T.card then
      T.orderEmbOfFin rfl ⟨T.card - 1 - (y - x), by omega⟩ + 1
    else 0
  else 0

lemma piOfFamily_apply {n : ℕ} (I J : Finset (Fin n)) (hIJ : I.card = J.card)
    (S : Fin I.card → Finset ℕ) {x y : ℕ} (hx : x < I.card) (hxy : x ≤ y)
    (k : Fin I.card) (hk : k.val = I.card - 1 - x) :
    piOfFamily I J hIJ S x y =
      let T := insert (J.orderEmbOfFin hIJ.symm k).val (S k)
      if hy : y - x < T.card then
        T.orderEmbOfFin rfl ⟨T.card - 1 - (y - x), by omega⟩ + 1
      else 0 := by
  have hlt : I.card - 1 - x < I.card := by clear k hk; omega
  have hkeq : k = ⟨I.card - 1 - x, hlt⟩ := Fin.ext hk
  subst hkeq
  unfold piOfFamily
  rw [dif_pos ⟨hx, hxy⟩]

lemma ppToFamily_surj {n : ℕ}
    (t : Σ (I : Finset (Fin n)) (_J : Finset (Fin n)), Fin I.card → Finset ℕ)
    (ht : t ∈ AllNIFamilies n) :
    ∃ P : PlanePartition n, ppToFamily P = t := by
  rcases t with ⟨I, J, S⟩
  simp only [AllNIFamilies, Finset.mem_sigma, Finset.mem_univ, true_and] at ht
  by_cases hIJ : I.card = J.card
  · rw [dif_pos hIJ] at ht
    rcases Finset.mem_filter.mp ht with ⟨hSpi, hni⟩
    have hS : ∀ k : Fin I.card,
        S k ∈ PathSet (I.orderEmbOfFin rfl k).val (J.orderEmbOfFin hIJ.symm k).val :=
      Fintype.mem_piFinset.mp hSpi
    have ha_mono : StrictMono (fun k : Fin I.card => (I.orderEmbOfFin rfl k).val) :=
      fun i j hij => Fin.lt_def.mp ((I.orderEmbOfFin rfl).strictMono hij)
    have hb_mono : StrictMono (fun k : Fin I.card => (J.orderEmbOfFin hIJ.symm k).val) :=
      fun i j hij => Fin.lt_def.mp ((J.orderEmbOfFin hIJ.symm).strictMono hij)
    have hni_lt := (nonIntersecting_iff_lt ha_mono hb_mono hS).mp hni
    -- Basic facts about T k = insert (b k) (S k)
    have hTcard : ∀ k : Fin I.card,
        (insert (J.orderEmbOfFin hIJ.symm k).val (S k)).card = (I.orderEmbOfFin rfl k).val + 1 := by
      intro k
      have hk := Finset.mem_powersetCard.mp (hS k)
      have hnot : (J.orderEmbOfFin hIJ.symm k).val ∉ S k := by
        intro hm; have := Finset.mem_range.mp (hk.1 hm); omega
      rw [Finset.card_insert_of_notMem hnot, hk.2]
    have hTmax : ∀ (k : Fin I.card) (hcard : (insert (J.orderEmbOfFin hIJ.symm k).val (S k)).card =
          (I.orderEmbOfFin rfl k).val + 1),
        (insert (J.orderEmbOfFin hIJ.symm k).val (S k)).orderEmbOfFin hcard
          ⟨(I.orderEmbOfFin rfl k).val, Nat.lt_succ_self _⟩ = (J.orderEmbOfFin hIJ.symm k).val := by
      intro k hcard
      set T := insert (J.orderEmbOfFin hIJ.symm k).val (S k)
      set b := (J.orderEmbOfFin hIJ.symm k).val
      have hmem : b ∈ Set.range (T.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self b (S k)
      obtain ⟨p, hp⟩ := hmem
      have hle1 : b ≤ T.orderEmbOfFin hcard ⟨(I.orderEmbOfFin rfl k).val, Nat.lt_succ_self _⟩ := by
        rw [← hp]
        exact (T.orderEmbOfFin hcard).monotone (Fin.le_def.mpr (by have := p.isLt; dsimp only; omega))
      have hle2 : T.orderEmbOfFin hcard ⟨(I.orderEmbOfFin rfl k).val, Nat.lt_succ_self _⟩ ≤ b := by
        have hm := Finset.orderEmbOfFin_mem T hcard ⟨(I.orderEmbOfFin rfl k).val, Nat.lt_succ_self _⟩
        rcases Finset.mem_insert.mp hm with heq | hmS
        · exact le_of_eq heq
        · exact le_of_lt (Finset.mem_range.mp ((Finset.mem_powersetCard.mp (hS k)).1 hmS))
      exact le_antisymm hle2 hle1
    -- Bound on b k: b k + (I.card - 1 - k.val) < n
    have hb_bound : ∀ k : Fin I.card, (J.orderEmbOfFin hIJ.symm k).val + (I.card - 1 - k.val) < n := by
      intro k
      have hgen : ∀ (d : ℕ) (hd : k.val + d < I.card),
          (J.orderEmbOfFin hIJ.symm k).val + d ≤ (J.orderEmbOfFin hIJ.symm ⟨k.val + d, hd⟩).val := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d' ih =>
          intro hd
          have h1 := ih (by omega)
          have h2 : (J.orderEmbOfFin hIJ.symm ⟨k.val + d', by omega⟩).val <
              (J.orderEmbOfFin hIJ.symm ⟨k.val + (d' + 1), hd⟩).val :=
            hb_mono (Fin.lt_def.mpr (by dsimp only; omega))
          omega
      have hlast := hgen (I.card - 1 - k.val) (by omega)
      have hlt_n := (J.orderEmbOfFin hIJ.symm ⟨k.val + (I.card - 1 - k.val), by omega⟩).isLt
      omega
    -- Also a k ≤ b k (since S k ⊆ range (b k) has card a k)
    have ha_le_b : ∀ k : Fin I.card, (I.orderEmbOfFin rfl k).val ≤ (J.orderEmbOfFin hIJ.symm k).val := by
      intro k
      have hk := Finset.mem_powersetCard.mp (hS k)
      have hc := Finset.card_le_card hk.1
      rw [hk.2, Finset.card_range] at hc
      exact hc
    -- Helper: T.orderEmbOfFin rfl at last index is b k
    have hTlast : ∀ (k : Fin I.card),
        let T := insert (J.orderEmbOfFin hIJ.symm k).val (S k)
        T.orderEmbOfFin rfl ⟨T.card - 1, by rw [hTcard k]; omega⟩ =
          (J.orderEmbOfFin hIJ.symm k).val := by
      intro k
      dsimp only
      set T := insert (J.orderEmbOfFin hIJ.symm k).val (S k)
      have hc : T.card = (I.orderEmbOfFin rfl k).val + 1 := hTcard k
      have hu : ∀ (T' : Finset ℕ) {m : ℕ} (hm : T'.card = m) (i : Fin T'.card) (j : Fin m),
          i.val = j.val → T'.orderEmbOfFin rfl i = T'.orderEmbOfFin hm j := by
        intro T' m hm; subst hm; intro i j hv; rw [Fin.ext hv]
      rw [hu T hc ⟨T.card - 1, by omega⟩
        ⟨(I.orderEmbOfFin rfl k).val, Nat.lt_succ_self _⟩ (by dsimp only; omega)]
      exact hTmax k hc
    set π := piOfFamily I J hIJ S
    -- Property 1: π x x = b(I.card - 1 - x) + 1 for x < I.card
    have hπ_diag : ∀ (x : ℕ) (hx : x < I.card),
        π x x = (J.orderEmbOfFin hIJ.symm ⟨I.card - 1 - x, by omega⟩).val + 1 := by
      intro x hx
      set k : Fin I.card := ⟨I.card - 1 - x, by omega⟩
      dsimp only [π]
      rw [piOfFamily_apply I J hIJ S hx le_rfl k rfl]
      dsimp only
      have hc := hTcard k
      rw [dif_pos (by omega)]
      congr 1
      have hidx : (⟨(insert (J.orderEmbOfFin hIJ.symm k).val (S k)).card - 1 - (x - x), by omega⟩ :
          Fin (insert (J.orderEmbOfFin hIJ.symm k).val (S k)).card) =
          ⟨(insert (J.orderEmbOfFin hIJ.symm k).val (S k)).card - 1, by rw [hc]; omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [hidx]
      exact hTlast k
    -- Property 2: strict row decrease while positive
    have hπ_row_strict : ∀ x y, x ≤ y → y + 1 < n → 0 < π x (y + 1) → π x (y + 1) < π x y := by
      intro x y hxy hy1 hpos
      dsimp only [π] at hpos ⊢
      by_cases hx : x < I.card
      · set k : Fin I.card := ⟨I.card - 1 - x, by omega⟩
        rw [piOfFamily_apply I J hIJ S hx (show x ≤ y + 1 by omega) k rfl] at hpos ⊢
        rw [piOfFamily_apply I J hIJ S hx hxy k rfl]
        dsimp only at hpos ⊢
        set T := insert (J.orderEmbOfFin hIJ.symm k).val (S k)
        change 0 < (if hy : y + 1 - x < T.card then
            T.orderEmbOfFin rfl ⟨T.card - 1 - (y + 1 - x), by omega⟩ + 1 else 0) at hpos
        change (if hy : y + 1 - x < T.card then
            T.orderEmbOfFin rfl ⟨T.card - 1 - (y + 1 - x), by omega⟩ + 1 else 0) <
          (if hy : y - x < T.card then
            T.orderEmbOfFin rfl ⟨T.card - 1 - (y - x), by omega⟩ + 1 else 0)
        by_cases hy : y + 1 - x < T.card
        · rw [dif_pos hy] at hpos ⊢
          rw [dif_pos (by omega)]
          have hlt := (T.orderEmbOfFin rfl).strictMono
            (Fin.lt_def.mpr (show (⟨T.card - 1 - (y + 1 - x), by omega⟩ : Fin T.card).val <
              (⟨T.card - 1 - (y - x), by omega⟩ : Fin T.card).val by dsimp only; omega))
          omega
        · rw [dif_neg hy] at hpos; omega
      · dsimp only [piOfFamily] at hpos; rw [dif_neg (by omega)] at hpos; omega
    -- Property 3: upper bound π x y ≤ n - y
    have hπ_le : ∀ x y, x ≤ y → y < n → π x y ≤ n - y := by
      intro x y hxy hyn
      obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
      induction d with
      | zero =>
        rw [add_zero]
        by_cases hx : x < I.card
        · rw [hπ_diag x hx]
          have hb := hb_bound ⟨I.card - 1 - x, by omega⟩
          dsimp only at hb; omega
        · dsimp only [π, piOfFamily]; rw [dif_neg (by omega)]; omega
      | succ d' ih =>
        rw [← add_assoc] at hyn ⊢
        by_cases hpos : 0 < π x (x + d' + 1)
        · have hstr := hπ_row_strict x (x + d') (by omega) hyn hpos
          have hih := ih (by omega) (by omega)
          omega
        · omega
    -- Helper: row anti-monotonicity
    have hπ_row_anti : ∀ x y₁ y₂, x ≤ y₁ → y₁ ≤ y₂ → y₂ < n → π x y₂ ≤ π x y₁ := by
      intro x y₁ y₂ hxy₁ hy₁₂ hy₂
      obtain ⟨d, rfl⟩ : ∃ d, y₂ = y₁ + d := ⟨y₂ - y₁, by omega⟩
      induction d with
      | zero => simp
      | succ d' ih =>
        rw [← add_assoc] at hy₂ ⊢
        have hstep : π x (y₁ + d' + 1) ≤ π x (y₁ + d') := by
          by_cases h0 : π x (y₁ + d' + 1) = 0
          · omega
          · exact le_of_lt (hπ_row_strict x (y₁ + d') (by omega) hy₂ (by omega))
        exact le_trans hstep (ih (by omega) (by omega))
    -- Counting formula for row x < I.card:
    have hcount_off : ∀ (x : ℕ) (hx : x < I.card) (u : ℕ),
        ((Finset.Ico (x + 1) n).filter fun y => u + 1 ≤ π x y).card =
          pathHeight (S ⟨I.card - 1 - x, by omega⟩) u := by
      intro x hx u
      set k : Fin I.card := ⟨I.card - 1 - x, by omega⟩
      set b := (J.orderEmbOfFin hIJ.symm k).val
      set T := insert b (S k)
      have hTc : T.card = (I.orderEmbOfFin rfl k).val + 1 := hTcard k
      have hbn : x + T.card ≤ n := by
        have h1 := ha_le_b k
        have h2 := hb_bound k
        have hkval : k.val = I.card - 1 - x := rfl
        rw [hkval] at h2; omega
      have hSemb : ∀ d : ℕ, 1 ≤ d → d < T.card →
          T.orderEmbOfFin rfl ⟨T.card - 1 - d, by omega⟩ ∈ S k := by
        intro d hd1 hd2
        have hmem := Finset.orderEmbOfFin_mem T rfl ⟨T.card - 1 - d, by omega⟩
        rcases Finset.mem_insert.mp hmem with heq | hmemS
        · exfalso
          have hlast := hTlast k
          have hlt := (T.orderEmbOfFin rfl).strictMono
            (Fin.lt_def.mpr (show (⟨T.card - 1 - d, by omega⟩ : Fin T.card).val <
              (⟨T.card - 1, by rw [hTc]; omega⟩ : Fin T.card).val by dsimp only; omega))
          rw [heq, hlast] at hlt
          exact lt_irrefl b hlt
        · exact hmemS
      unfold pathHeight
      refine Finset.card_nbij (fun y => π x y - 1) ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyI, huy⟩
        rcases Finset.mem_Ico.mp hyI with ⟨hxy, hyn⟩
        dsimp only [π] at huy ⊢
        rw [piOfFamily_apply I J hIJ S hx (by omega) k rfl] at huy ⊢
        dsimp only at huy ⊢
        by_cases hyt : y - x < T.card
        · rw [dif_pos hyt] at huy ⊢
          simp only [Nat.add_sub_cancel]
          exact Finset.mem_filter.mpr ⟨hSemb (y - x) (by omega) hyt, by omega⟩
        · rw [dif_neg hyt] at huy; omega
      · intro y₁ hy₁ y₂ hy₂ heq
        dsimp only at heq
        rcases Finset.mem_filter.mp hy₁ with ⟨hy₁I, huy₁⟩
        rcases Finset.mem_filter.mp hy₂ with ⟨hy₂I, huy₂⟩
        rcases Finset.mem_Ico.mp hy₁I with ⟨hxy₁, hyn₁⟩
        rcases Finset.mem_Ico.mp hy₂I with ⟨hxy₂, hyn₂⟩
        have hpeq : π x y₁ = π x y₂ := by omega
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := hπ_row_anti x (y₁ + 1) y₂ (by omega) (by omega) hyn₂
          have h2 := hπ_row_strict x y₁ (by omega) (by omega) (by omega)
          omega
        · have h1 := hπ_row_anti x (y₂ + 1) y₁ (by omega) (by omega) hyn₁
          have h2 := hπ_row_strict x y₂ (by omega) (by omega) (by omega)
          omega
      · intro v hv
        simp only [Finset.mem_coe, Finset.mem_filter] at hv
        rcases hv with ⟨hvS, huv⟩
        have hvT : v ∈ Set.range (T.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem hvS
        obtain ⟨q, hqv⟩ := hvT
        have hqlt : q.val < T.card - 1 := by
          by_contra hge
          have hqeq : q = ⟨T.card - 1, by rw [hTc]; omega⟩ := Fin.ext (by have := q.isLt; dsimp only; omega)
          have hlast := hTlast k
          rw [hqeq, hlast] at hqv
          have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp (hS k)).1 hvS)
          omega
        let y := x + (T.card - 1 - q.val)
        have hπy : π x y = v + 1 := by
          dsimp only [π]
          rw [piOfFamily_apply I J hIJ S hx (by dsimp only [y]; omega) k rfl]
          change (if hy : y - x < T.card then
            T.orderEmbOfFin rfl ⟨T.card - 1 - (y - x), by omega⟩ + 1 else 0) = v + 1
          rw [dif_pos (by dsimp only [y]; omega)]
          have hq' : (⟨T.card - 1 - (y - x), by dsimp only [y]; omega⟩ : Fin T.card) = q :=
            Fin.ext (by dsimp only [y]; omega)
          rw [hq', hqv]
        refine ⟨y, ?_, by dsimp only; rw [hπy]; omega⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by dsimp only [y]; omega, by dsimp only [y]; omega⟩,
            by rw [hπy]; omega⟩)
    -- Property 4: column weak decrease π (x + 1) y ≤ π x y
    have hπ_col_weak : ∀ x y, x + 1 ≤ y → y < n → π (x + 1) y ≤ π x y := by
      intro x y hxy hyn
      by_cases hx1 : x + 1 < I.card
      · by_contra hgt
        push Not at hgt
        set u := π (x + 1) y - 1
        have hpos1 : 0 < π (x + 1) y := by omega
        set k' : Fin I.card := ⟨I.card - 1 - (x + 1), by omega⟩
        set k : Fin I.card := ⟨I.card - 1 - x, by omega⟩
        have hklt : k' < k := Fin.lt_def.mpr (by dsimp only [k', k]; omega)
        have hub : u ≤ (J.orderEmbOfFin hIJ.symm k').val := by
          have hle := hπ_row_anti (x + 1) (x + 1) y le_rfl hxy hyn
          rw [hπ_diag (x + 1) hx1] at hle
          change π (x + 1) y ≤ (J.orderEmbOfFin hIJ.symm k').val + 1 at hle
          dsimp only [u]; omega
        have hni_u : pathHeight (S k') u < pathHeight (S k) u := hni_lt k' k hklt u hub
        have hc1_ge : y - x ≤ 1 + pathHeight (S k') u := by
          rw [← hcount_off (x + 1) hx1 u]
          have hsub : Finset.Ico (x + 1) (y + 1) ⊆
              insert (x + 1) ((Finset.Ico (x + 1 + 1) n).filter fun y' => u + 1 ≤ π (x + 1) y') := by
            intro y' hy'
            rcases Finset.mem_Ico.mp hy' with ⟨h1, h2⟩
            by_cases heq : y' = x + 1
            · rw [heq]; exact Finset.mem_insert_self _ _
            · apply Finset.mem_insert_of_mem
              refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
              have := hπ_row_anti (x + 1) y' y (by omega) (by omega) hyn
              dsimp only [u]; omega
          have hnot : x + 1 ∉ (Finset.Ico (x + 1 + 1) n).filter fun y' => u + 1 ≤ π (x + 1) y' := by
            simp
          have hcard := Finset.card_le_card hsub
          rw [Nat.card_Ico, Finset.card_insert_of_notMem hnot] at hcard
          omega
        have hc2_le : pathHeight (S k) u ≤ y - (x + 1) := by
          rw [← hcount_off x (by omega) u]
          have hsub : ((Finset.Ico (x + 1) n).filter fun y' => u + 1 ≤ π x y') ⊆
              Finset.Ico (x + 1) y := by
            intro y' hy'
            rcases Finset.mem_filter.mp hy' with ⟨hy'I, huy'⟩
            rcases Finset.mem_Ico.mp hy'I with ⟨h1, h2⟩
            refine Finset.mem_Ico.mpr ⟨h1, ?_⟩
            by_contra hge
            have := hπ_row_anti x y y' (by omega) (by omega) h2
            dsimp only [u] at huy'; omega
          have hcard := Finset.card_le_card hsub
          rw [Nat.card_Ico] at hcard
          exact hcard
        omega
      · dsimp only [π, piOfFamily]; rw [dif_neg (by omega)]; omega
    -- Build P : PlanePartition n from π
    let Pset : Finset (Orbit n) := (allOrbits n).filter fun p =>
      p.1.2.2.val < p.1.2.1.val + π p.1.1.val p.1.2.1.val
    have hPdown : ∀ p ∈ Pset, ∀ q : Orbit n,
        q.1.1 ≤ p.1.1 → q.1.2.1 ≤ p.1.2.1 → q.1.2.2 ≤ p.1.2.2 → q ∈ Pset := by
      intro p hp q hqx hqy hqz
      have hpz : p.1.2.2.val < p.1.2.1.val + π p.1.1.val p.1.2.1.val := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨mem_allOrbits q, ?_⟩
      -- Step 1: decrease x from p.1.1 to q.1.1
      have hstep1 : π p.1.1.val p.1.2.1.val ≤ π q.1.1.val p.1.2.1.val := by
        have hqx' : q.1.1.val ≤ p.1.1.val := Fin.le_def.mp hqx
        have hpy : p.1.1.val ≤ p.1.2.1.val := Fin.le_def.mp p.2.1
        obtain ⟨dx, hdx⟩ : ∃ dx, p.1.1.val = q.1.1.val + dx := ⟨p.1.1.val - q.1.1.val, by omega⟩
        rw [hdx] at hpy ⊢
        clear hdx
        induction dx with
        | zero => simp
        | succ dx' ih =>
          rw [← add_assoc] at hpy ⊢
          exact le_trans (hπ_col_weak (q.1.1.val + dx') p.1.2.1.val hpy p.1.2.1.isLt)
            (ih (by omega))
      -- Step 2: decrease y from p.1.2.1 to q.1.2.1
      have hpos_y : 0 < π q.1.1.val p.1.2.1.val := by
        have := Fin.le_def.mp p.2.2; omega
      have hstep2 : p.1.2.1.val + π q.1.1.val p.1.2.1.val ≤ q.1.2.1.val + π q.1.1.val q.1.2.1.val := by
        have hqy' : q.1.2.1.val ≤ p.1.2.1.val := Fin.le_def.mp hqy
        have hqy_le : q.1.1.val ≤ q.1.2.1.val := Fin.le_def.mp q.2.1
        obtain ⟨dy, hdy⟩ : ∃ dy, p.1.2.1.val = q.1.2.1.val + dy := ⟨p.1.2.1.val - q.1.2.1.val, by omega⟩
        have hpy_lt : q.1.2.1.val + dy < n := hdy ▸ p.1.2.1.isLt
        rw [hdy] at hpos_y ⊢
        clear hdy
        induction dy with
        | zero => simp
        | succ dy' ih =>
          rw [← add_assoc] at hpy_lt hpos_y ⊢
          have hstr := hπ_row_strict q.1.1.val (q.1.2.1.val + dy') (by omega) hpy_lt hpos_y
          have hih := ih (by omega) (by omega)
          omega
      have hqz' : q.1.2.2.val ≤ p.1.2.2.val := Fin.le_def.mp hqz
      omega
    let P : PlanePartition n := ⟨Pset, hPdown⟩
    -- Prove piOfPP P x y = π x y for all x ≤ y < n
    have hpi_eq : ∀ x y, x ≤ y → y < n → piOfPP P x y = π x y := by
      intro x y hxy hyn
      have hle := hπ_le x y hxy hyn
      unfold piOfPP
      rw [dif_pos ⟨hxy, hyn⟩]
      have hcard :
          (Finset.univ.filter fun z : Fin n =>
            ∃ hyz : y ≤ z.val, (⟨(⟨x, by omega⟩, ⟨y, hyn⟩, z),
              Fin.le_def.mpr hxy, Fin.le_def.mpr hyz⟩ : Orbit n) ∈ P.1).card
          = (Finset.Ico y (y + π x y)).card := by
        refine Finset.card_nbij Fin.val ?_ ?_ ?_
        · intro z hz
          rcases (Finset.mem_filter.mp hz).2 with ⟨hyz, hzP⟩
          have hlt := (Finset.mem_filter.mp hzP).2
          exact Finset.mem_Ico.mpr ⟨hyz, hlt⟩
        · intro z₁ _ z₂ _ h; exact Fin.ext h
        · intro m hm
          rcases Finset.mem_Ico.mp hm with ⟨hym, hmlt⟩
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hym, ?_⟩)
          exact Finset.mem_filter.mpr ⟨mem_allOrbits _, hmlt⟩
      rw [hcard, Nat.card_Ico]; omega
    -- Now verify ppToFamily P = ⟨I, J, S⟩!
    have hrows_eq : ppRows P = I.card := by
      unfold ppRows
      have hfilt : ((Finset.range n).filter fun x => 0 < piOfPP P x x) = Finset.range I.card := by
        ext x; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hxn, hpos⟩
          rw [hpi_eq x x le_rfl hxn] at hpos
          by_contra hge
          dsimp only [π, piOfFamily] at hpos
          rw [dif_neg (by omega)] at hpos; omega
        · intro hx
          have hxn : x < n := lt_of_lt_of_le hx (by have := Finset.card_le_univ I; simpa using this)
          refine ⟨hxn, ?_⟩
          rw [hpi_eq x x le_rfl hxn, hπ_diag x hx]; omega
      rw [hfilt, Finset.card_range]
    have hlen_eq : ∀ (x : ℕ) (hx : x < I.card),
        ppRowLen P x = (I.orderEmbOfFin rfl ⟨I.card - 1 - x, by omega⟩).val + 1 := by
      intro x hx
      set k : Fin I.card := ⟨I.card - 1 - x, by omega⟩
      have hTc := hTcard k
      have hbn : x + (I.orderEmbOfFin rfl k).val + 1 ≤ n := by
        have h1 := ha_le_b k
        have h2 := hb_bound k
        have hkval : k.val = I.card - 1 - x := rfl
        rw [hkval] at h2; omega
      unfold ppRowLen
      have hfilt : ((Finset.Ico x n).filter fun y => 0 < piOfPP P x y) =
          Finset.Ico x (x + (I.orderEmbOfFin rfl k).val + 1) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨⟨hxy, hyn⟩, hpos⟩
          rw [hpi_eq x y hxy hyn] at hpos
          dsimp only [π] at hpos
          rw [piOfFamily_apply I J hIJ S hx hxy k rfl] at hpos
          dsimp only at hpos
          by_cases hyt : y - x < (insert (J.orderEmbOfFin hIJ.symm k).val (S k)).card
          · rw [hTc] at hyt; exact ⟨hxy, by omega⟩
          · rw [dif_neg hyt] at hpos; omega
        · rintro ⟨hxy, hylt⟩
          refine ⟨⟨hxy, by omega⟩, ?_⟩
          rw [hpi_eq x y hxy (by omega)]
          dsimp only [π]
          rw [piOfFamily_apply I J hIJ S hx hxy k rfl]
          dsimp only
          rw [dif_pos (by rw [hTc]; omega)]
          omega
      rw [hfilt, Nat.card_Ico]; omega
    have hI_eq : ppI P = I := by
      ext a
      simp only [ppI, Finset.mem_filter, Finset.mem_univ, true_and, hrows_eq]
      constructor
      · rintro ⟨x, hx, hlen⟩
        rw [hlen_eq x hx] at hlen
        have ha_eq : a = I.orderEmbOfFin rfl ⟨I.card - 1 - x, by omega⟩ := Fin.ext (by omega)
        rw [ha_eq]; exact Finset.orderEmbOfFin_mem I rfl _
      · intro haI
        have hmem : a ∈ Set.range (I.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact haI
        obtain ⟨k, hka⟩ := hmem
        refine ⟨I.card - 1 - k.val, by omega, ?_⟩
        rw [hlen_eq (I.card - 1 - k.val) (by omega)]
        have hk' : (⟨I.card - 1 - (I.card - 1 - k.val), by omega⟩ : Fin I.card) = k :=
          Fin.ext (by dsimp only; omega)
        rw [hk', hka]
    have hJ_eq : ppJ P = J := by
      ext b
      simp only [ppJ, Finset.mem_filter, Finset.mem_univ, true_and, hrows_eq]
      constructor
      · rintro ⟨x, hx, hdiag⟩
        have hxn : x < n := lt_of_lt_of_le hx (by have := Finset.card_le_univ I; simpa using this)
        rw [hpi_eq x x le_rfl hxn, hπ_diag x hx] at hdiag
        have hb_eq : b = J.orderEmbOfFin hIJ.symm ⟨I.card - 1 - x, by omega⟩ := Fin.ext (by omega)
        rw [hb_eq]; exact Finset.orderEmbOfFin_mem J hIJ.symm _
      · intro hbJ
        have hmem : b ∈ Set.range (J.orderEmbOfFin hIJ.symm) := by
          rw [Finset.range_orderEmbOfFin]; exact hbJ
        obtain ⟨k, hkb⟩ := hmem
        have hx : I.card - 1 - k.val < I.card := by omega
        have hxn : I.card - 1 - k.val < n :=
          lt_of_lt_of_le hx (by have := Finset.card_le_univ I; simpa using this)
        refine ⟨I.card - 1 - k.val, hx, ?_⟩
        rw [hpi_eq _ _ le_rfl hxn, hπ_diag _ hx]
        have hk' : (⟨I.card - 1 - (I.card - 1 - k.val), by omega⟩ : Fin I.card) = k :=
          Fin.ext (by dsimp only; omega)
        rw [hk', hkb]
    refine ⟨P, ?_⟩
    -- Prove ⟨ppI P, ppJ P, ppS P⟩ = ⟨I, J, S⟩
    have hS_pt : ∀ (k : Fin (ppI P).card) (k' : Fin I.card), k.val = k'.val → ppS P k = S k' := by
      intro k k' hkk'
      set x := (ppI P).card - 1 - k.val
      have hx_eq : x = I.card - 1 - k'.val := by
        have hcI : (ppI P).card = I.card := congrArg Finset.card hI_eq
        dsimp only [x]; omega
      have hx : x < I.card := by rw [hx_eq]; omega
      have hTc := hTcard k'
      have hbn : x + (I.orderEmbOfFin rfl k').val + 1 ≤ n := by
        have h1 := ha_le_b k'
        have h2 := hb_bound k'
        omega
      have hk'_val : k'.val = I.card - 1 - x := by omega
      unfold ppS
      ext v
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨y, ⟨⟨hxy, hyn⟩, hpos⟩, rfl⟩
        rw [hpi_eq x y (by omega) hyn] at hpos ⊢
        dsimp only [π] at hpos ⊢
        rw [piOfFamily_apply I J hIJ S hx (by omega) k' hk'_val] at hpos ⊢
        dsimp only at hpos ⊢
        set T := insert (J.orderEmbOfFin hIJ.symm k').val (S k')
        by_cases hyt : y - x < T.card
        · rw [dif_pos hyt] at hpos ⊢
          simp only [Nat.add_sub_cancel]
          have hmem := Finset.orderEmbOfFin_mem T rfl ⟨T.card - 1 - (y - x), by omega⟩
          rcases Finset.mem_insert.mp hmem with heq | hmS
          · exfalso
            have hlast := hTlast k'
            have hlt := (T.orderEmbOfFin rfl).strictMono
              (Fin.lt_def.mpr (show (⟨T.card - 1 - (y - x), by omega⟩ : Fin T.card).val <
                (⟨T.card - 1, by rw [hTc]; omega⟩ : Fin T.card).val by dsimp only; omega))
            rw [heq, hlast] at hlt
            exact lt_irrefl _ hlt
          · exact hmS
        · rw [dif_neg hyt] at hpos; omega
      · intro hvS
        set T := insert (J.orderEmbOfFin hIJ.symm k').val (S k')
        have hvT : v ∈ Set.range (T.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_of_mem hvS
        obtain ⟨q, hqv⟩ := hvT
        have hqlt : q.val < T.card - 1 := by
          by_contra hge
          have hqeq : q = ⟨T.card - 1, by rw [hTc]; omega⟩ := Fin.ext (by have := q.isLt; dsimp only; omega)
          have hlast := hTlast k'
          rw [hqeq, hlast] at hqv
          have := Finset.mem_range.mp ((Finset.mem_powersetCard.mp (hS k')).1 hvS)
          omega
        let y := x + (T.card - 1 - q.val)
        have hyn : y < n := by
          have hTc' : T.card = (I.orderEmbOfFin rfl k').val + 1 := hTc
          dsimp only [y]; omega
        have hπy : π x y = v + 1 := by
          dsimp only [π]
          rw [piOfFamily_apply I J hIJ S hx (by dsimp only [y]; omega) k' hk'_val]
          change (if hy : y - x < T.card then
            T.orderEmbOfFin rfl ⟨T.card - 1 - (y - x), by omega⟩ + 1 else 0) = v + 1
          rw [dif_pos (by dsimp only [y]; omega)]
          have hq' : (⟨T.card - 1 - (y - x), by dsimp only [y]; omega⟩ : Fin T.card) = q :=
            Fin.ext (by dsimp only [y]; omega)
          rw [hq', hqv]
        refine ⟨y, ⟨⟨by dsimp only [y]; omega, hyn⟩, ?_⟩, ?_⟩
        · rw [hpi_eq x y (by dsimp only [y]; omega) hyn, hπy]; omega
        · rw [hpi_eq x y (by dsimp only [y]; omega) hyn, hπy]; omega
    -- Package sigma equality
    have hpack : ∀ (I₁ I₂ J₁ J₂ : Finset (Fin n)) (S₁ : Fin I₁.card → Finset ℕ)
        (S₂ : Fin I₂.card → Finset ℕ),
        I₁ = I₂ → J₁ = J₂ → (∀ (i₁ : Fin I₁.card) (i₂ : Fin I₂.card), i₁.val = i₂.val → S₁ i₁ = S₂ i₂) →
        (⟨I₁, J₁, S₁⟩ : Σ (I : Finset (Fin n)) (_J : Finset (Fin n)), Fin I.card → Finset ℕ) = ⟨I₂, J₂, S₂⟩ := by
      intro I₁ I₂ J₁ J₂ S₁ S₂ h1 h2 h3
      subst h1; subst h2
      congr 1; congr 1; funext i; exact h3 i i rfl
    exact hpack (ppI P) I (ppJ P) J (ppS P) S hI_eq hJ_eq hS_pt
  · rw [dif_neg hIJ] at ht; simp at ht

-- Main theorem of Module 4
theorem orbitEnumerator_eq_minorSum (n : ℕ) :
    OMA.S_mo_256498.orbitEnumerator n = minorSum (Bmat n) := by
  rw [minorSum_Bmat_eq_sum_AllNIFamilies]
  unfold OMA.S_mo_256498.orbitEnumerator
  refine Finset.sum_nbij ppToFamily ?_ ?_ ?_ ?_
  · intro P _; exact ppToFamily_mem P
  · intro P₁ _ P₂ _ h; exact ppToFamily_inj h
  · intro t ht
    obtain ⟨P, hP⟩ := ppToFamily_surj t ht
    exact ⟨P, by simp, hP⟩
  · intro P _; exact ppToFamily_weight P

end LGVBijection

-- ============================================================================
-- Glue: Connecting Gmat, Pfaffian, Minor Summation, and Final Theorem
-- ============================================================================
section Glue

lemma isSkew_Fmat {R : Type*} [CommRing R] {k l m : ℕ} (hkl : k + l = 2 * m)
    (M : Matrix (Fin k) (Fin l) R) : IsSkew (Fmat hkl M) := by
  constructor
  · intro i j
    simp only [Fmat, Matrix.of_apply]
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [dif_pos hi, dif_pos hj]
      by_cases h1 : i.val < j.val
      · rw [if_neg (by omega : ¬ j.val < i.val), if_pos h1, if_pos h1]
      · by_cases h2 : j.val < i.val
        · rw [if_pos h2, if_neg h1, if_pos h2]; ring
        · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]; ring
    · simp only [dif_pos hi, dif_neg hj]
    · simp only [dif_neg hi, dif_pos hj, neg_neg]
    · simp only [dif_neg hi, dif_neg hj]
      by_cases h1 : i.val < j.val
      · rw [if_neg (by omega : ¬ j.val < i.val), if_pos h1, if_pos h1]; ring
      · by_cases h2 : j.val < i.val
        · rw [if_pos h2, if_neg h1, if_pos h2]
        · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]; ring
  · intro i
    simp only [Fmat, Matrix.of_apply]
    by_cases hi : i.val < k
    · simp [dif_pos hi]
    · simp [dif_neg hi]

theorem det_Gmat_eq_minorSum_sq {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (Gmat M).det = (minorSum M) ^ 2 := by
  let e : Fin (2 * (n + 1)) ≃ Fin (n + 1) ⊕ Fin (n + 1) :=
    (finCongr (by omega : 2 * (n + 1) = (n + 1) + (n + 1))).trans finSumFinEquiv.symm
  have he_lt : ∀ (x : Fin (2 * (n + 1))) (hx : x.val < n + 1),
      e x = Sum.inl ⟨x.val, hx⟩ := by
    intro x hx
    simp only [e, Equiv.trans_apply, finCongr_apply]
    have hcast : Fin.cast (by omega : 2 * (n + 1) = (n + 1) + (n + 1)) x =
        Fin.castAdd (n + 1) ⟨x.val, hx⟩ := by
      apply Fin.ext; simp
    rw [hcast, finSumFinEquiv_symm_apply_castAdd]
  have he_ge : ∀ (x : Fin (2 * (n + 1))) (hx : ¬ x.val < n + 1),
      e x = Sum.inr ⟨x.val - (n + 1), by omega⟩ := by
    intro x hx
    simp only [e, Equiv.trans_apply, finCongr_apply]
    have hcast : Fin.cast (by omega : 2 * (n + 1) = (n + 1) + (n + 1)) x =
        Fin.natAdd (n + 1) ⟨x.val - (n + 1), by omega⟩ := by
      apply Fin.ext; simp; omega
    rw [hcast, finSumFinEquiv_symm_apply_natAdd]
  have hMhat_eq : ∀ i j : Fin (n + 1),
      Mhat M i j = (-1 : R) ^ (i.val + j.val) * M0mat M i j := by
    intro i j
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => simp [Mhat, M0mat]
      | succ j' => simp [Mhat, M0mat]
    | succ i' =>
      induction j using Fin.cases with
      | zero => simp [Mhat, M0mat]
      | succ j' =>
        simp only [Mhat, M0mat, M'mat, Matrix.of_apply, Fin.cases_succ, altSign, Fin.val_succ]
        have : i'.val + 1 + (j'.val + 1) = (i'.val + j'.val) + 2 := by omega
        rw [this, pow_add]; ring
  have hsub : (Gmat M).submatrix e e =
      Fmat (k := n + 1) (l := n + 1) (by omega) (M0mat M) := by
    ext x y
    simp only [Matrix.submatrix_apply, Fmat, Matrix.of_apply]
    by_cases hx : x.val < n + 1 <;> by_cases hy : y.val < n + 1
    · rw [dif_pos hx, dif_pos hy, he_lt x hx, he_lt y hy]
      simp only [Gmat, Matrix.fromBlocks_apply₁₁, Jmat, Matrix.of_apply, Fin.lt_def]
    · rw [dif_pos hx, dif_neg hy, he_lt x hx, he_ge y hy]
      simp only [Gmat, Matrix.fromBlocks_apply₁₂, hMhat_eq]
    · rw [dif_neg hx, dif_pos hy, he_ge x hx, he_lt y hy]
      simp only [Gmat, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.transpose_apply, hMhat_eq]
    · rw [dif_neg hx, dif_neg hy, he_ge x hx, he_ge y hy]
      simp only [Gmat, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Jmat, Matrix.of_apply, Fin.lt_def]
      have h1 : x.val - (n + 1) < y.val - (n + 1) ↔ x.val < y.val := by omega
      have h2 : y.val - (n + 1) < x.val - (n + 1) ↔ y.val < x.val := by omega
      simp only [h1, h2]
      split_ifs <;> ring
  rw [← Matrix.det_submatrix_equiv_self e (Gmat M), hsub,
    det_eq_pf_sq _ (isSkew_Fmat _ _), pf_Fmat (n + 1) (n + 1) (n + 1) (by omega) (M0mat M),
    evenMinorSum_M0mat, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

end Glue

end OkadaTSPP

theorem OMA.solution : OMA.R_mo_256498_R1_H1_R1.H1 := by
  intro n
  have hA : (Matrix.of fun i j : Fin n =>
      Polynomial.X ^ (i.val + j.val + 1) *
        (OkadaTSPP.qBinom (i.val + j.val) i.val +
          Polynomial.X * OkadaTSPP.qBinom (i.val + j.val + 1) (i.val + 1)) +
      (if i.val = j.val then 1 + Polynomial.X ^ (i.val + 1) else 0) -
      (if i.val = j.val + 1 then 1 else 0)) = OkadaTSPP.Amat n := by
    ext i j
    simp [OkadaTSPP.Amat, Fin.ext_iff]
  change (Matrix.of fun i j : Fin n =>
      Polynomial.X ^ (i.val + j.val + 1) *
        (OkadaTSPP.qBinom (i.val + j.val) i.val +
          Polynomial.X * OkadaTSPP.qBinom (i.val + j.val + 1) (i.val + 1)) +
      (if i.val = j.val then 1 + Polynomial.X ^ (i.val + 1) else 0) -
      (if i.val = j.val + 1 then 1 else 0)).det =
    OMA.S_mo_256498.orbitEnumerator n ^ 2
  rw [hA, OkadaTSPP.det_Amat_eq_det_quadMat, OkadaTSPP.det_quadMat_eq_det_Gmat,
    OkadaTSPP.det_Gmat_eq_minorSum_sq, OkadaTSPP.orbitEnumerator_eq_minorSum]
