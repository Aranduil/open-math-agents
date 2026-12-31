import OMAStatements.S_mo_360988_c2

namespace OMA.P_mo_360988_c2

open OMA.S_mo_360988_c2

/-! ### Section 1: Balanced Residue and Quotient Helpers -/

private def balQuot (x a : ℤ) : ℤ :=
  (a - balMod x a) / x

private def geomSum (x : ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => 1 + x * geomSum x k

private lemma emod_eq_of_dvd_sub {m a b : ℤ} (h : m ∣ (a - b)) : a % m = b % m := by
  obtain ⟨k, hk⟩ := h
  have ha : a = b + m * k := by linarith
  rw [ha, Int.add_mul_emod_self_left]

private lemma balMod_dvd_sub (x a : ℤ) : x ∣ (balMod x a - a) := by
  have hdiv : x * (a / x) + a % x = a := Int.mul_ediv_add_emod a x
  unfold balMod
  dsimp only
  split_ifs
  · exact ⟨-(a / x) - 1, by linarith⟩
  · exact ⟨-(a / x), by linarith⟩

private lemma balMod_eq_of_dvd {x a b : ℤ} (h : x ∣ (a - b)) : balMod x a = balMod x b := by
  unfold balMod
  rw [emod_eq_of_dvd_sub h]

private lemma balMod_zero {x : ℤ} (hx : 0 ≤ x) : balMod x 0 = 0 := by
  unfold balMod
  simp only [Int.zero_emod, mul_zero]
  split_ifs with h
  · omega
  · rfl

private lemma balMod_bounds {x a : ℤ} (hx : 3 ≤ x) :
    -((x - 1) / 2) ≤ balMod x a ∧ balMod x a ≤ x / 2 := by
  have h1 : 0 ≤ a % x := Int.emod_nonneg a (by omega)
  have h2 : a % x < x := Int.emod_lt_of_pos a (by omega)
  unfold balMod
  dsimp only
  split_ifs <;> omega

private lemma balMod_eq_self {x a : ℤ} (hx : 3 ≤ x) (hlo : -x < 2 * a) (hhi : 2 * a ≤ x) :
    balMod x a = a := by
  unfold balMod
  dsimp only
  by_cases ha : 0 ≤ a
  · have hmod : a % x = a := Int.emod_eq_of_lt ha (by omega)
    rw [hmod]
    split_ifs <;> omega
  · have hmod : a % x = a + x := by
      have hshift : a % x = (a + x) % x := (Int.add_emod_right a x).symm
      rw [hshift, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]
    split_ifs <;> omega

private lemma balMod_eq_self_of_three_mul_abs {x a : ℤ} (hx : 3 ≤ x)
    (h : 3 * |a| ≤ x - 1) : balMod x a = a := by
  have habs : -|a| ≤ a ∧ a ≤ |a| := ⟨neg_abs_le a, le_abs_self a⟩
  exact balMod_eq_self hx (by omega) (by omega)

private lemma balMod_add_mul_balQuot {x a : ℤ} : balMod x a + x * balQuot x a = a := by
  obtain ⟨k, hk⟩ := balMod_dvd_sub x a
  have hdvd : x ∣ (a - balMod x a) := ⟨-k, by linarith⟩
  have hmul : x * balQuot x a = a - balMod x a := Int.mul_ediv_cancel' hdvd
  linarith

private lemma geomSum_mul_sub (x : ℤ) : ∀ k : ℕ, (x - 1) * geomSum x k = x ^ k - 1
  | 0 => by simp [geomSum]
  | k + 1 => by
    have ih := geomSum_mul_sub x k
    calc
      (x - 1) * geomSum x (k + 1) = (x - 1) + x * ((x - 1) * geomSum x k) := by
        simp only [geomSum]; ring
      _ = (x - 1) + x * (x ^ k - 1) := by rw [ih]
      _ = x ^ (k + 1) - 1 := by rw [pow_succ']; ring

private lemma geomSum_nonneg {x : ℤ} (hx : 1 ≤ x) : ∀ k : ℕ, 0 ≤ geomSum x k
  | 0 => by simp [geomSum]
  | k + 1 => by
    have ih := geomSum_nonneg hx k
    simp only [geomSum]
    nlinarith

private lemma balQuot_iterate_eq_zero {x : ℤ} (hx : 3 ≤ x) :
    ∀ (K : ℕ) (z : ℤ),
      -((x - 1) / 2) * geomSum x K ≤ z →
      z ≤ (x / 2) * geomSum x K →
      (balQuot x)^[K] z = 0
  | 0, z, hlo, hhi => by
    simp only [geomSum, mul_zero] at hlo hhi
    simp only [Function.iterate_zero, id_eq]
    omega
  | K + 1, z, hlo, hhi => by
    rw [Function.iterate_succ_apply]
    have hsplit : balMod x z + x * balQuot x z = z := balMod_add_mul_balQuot
    have hbd := balMod_bounds (a := z) hx
    have hsum : (x - 1) / 2 + x / 2 = x - 1 := by omega
    simp only [geomSum] at hlo hhi
    have hq_lo : -((x - 1) / 2) * geomSum x K ≤ balQuot x z := by
      have h1 : x * (balQuot x z + ((x - 1) / 2) * geomSum x K) ≥ -(x - 1) := by nlinarith
      nlinarith
    have hq_hi : balQuot x z ≤ (x / 2) * geomSum x K := by
      have h1 : x * (balQuot x z - (x / 2) * geomSum x K) ≤ x - 1 := by nlinarith
      nlinarith
    exact balQuot_iterate_eq_zero hx K (balQuot x z) hq_lo hq_hi

private lemma balQuot_iterate_eq_zero_of_three_mul_abs {x : ℤ} {K : ℕ} {z : ℤ}
    (hx : 3 ≤ x) (h : 3 * |z| ≤ x ^ K - 1) : (balQuot x)^[K] z = 0 := by
  have hg_eq : (x - 1) * geomSum x K = x ^ K - 1 := geomSum_mul_sub x K
  have hg_nn : 0 ≤ geomSum x K := geomSum_nonneg (by omega) K
  have h3L : x - 1 ≤ 3 * ((x - 1) / 2) := by omega
  have hLU : (x - 1) / 2 ≤ x / 2 := by omega
  have habs_le : |z| ≤ ((x - 1) / 2) * geomSum x K := by nlinarith
  have hlo : -((x - 1) / 2) * geomSum x K ≤ z := by
    have := neg_abs_le z
    linarith
  have hhi : z ≤ (x / 2) * geomSum x K := by
    have := le_abs_self z
    nlinarith
  exact balQuot_iterate_eq_zero hx K z hlo hhi

/-! ### Section 2: `MatModEq` Toolkit and Modular Commutativity -/

private lemma matModEq_symm {n : ℕ} {m : ℤ} {P Q : Matrix (Fin n) (Fin n) ℤ}
    (h : MatModEq m P Q) : MatModEq m Q P := fun i j => by
  obtain ⟨k, hk⟩ := h i j
  exact ⟨-k, by linarith⟩

private lemma matModEq_trans {n : ℕ} {m : ℤ} {P Q R : Matrix (Fin n) (Fin n) ℤ}
    (h1 : MatModEq m P Q) (h2 : MatModEq m Q R) : MatModEq m P R := fun i j => by
  obtain ⟨k1, hk1⟩ := h1 i j
  obtain ⟨k2, hk2⟩ := h2 i j
  exact ⟨k1 + k2, by linarith⟩

private lemma matModEq_neg {n : ℕ} {m : ℤ} {P Q : Matrix (Fin n) (Fin n) ℤ}
    (h : MatModEq m P Q) : MatModEq m (-P) (-Q) := fun i j => by
  obtain ⟨k, hk⟩ := h i j
  exact ⟨-k, by simp only [Matrix.neg_apply]; linarith⟩

private lemma matModEq_mul_left {n : ℕ} {m : ℤ} (R : Matrix (Fin n) (Fin n) ℤ)
    {P Q : Matrix (Fin n) (Fin n) ℤ} (h : MatModEq m P Q) :
    MatModEq m (R * P) (R * Q) := fun i j => by
  have heq : (R * P) i j - (R * Q) i j = ∑ k : Fin n, R i k * (P k j - Q k j) := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, mul_sub]
  rw [heq]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (h k j) _

private lemma matModEq_mul_right {n : ℕ} {m : ℤ} (R : Matrix (Fin n) (Fin n) ℤ)
    {P Q : Matrix (Fin n) (Fin n) ℤ} (h : MatModEq m P Q) :
    MatModEq m (P * R) (Q * R) := fun i j => by
  have heq : (P * R) i j - (Q * R) i j = ∑ k : Fin n, (P i k - Q i k) * R k j := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, sub_mul]
  rw [heq]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (h i k) _

private lemma matModEq_map_balMod {n : ℕ} (m : ℤ) (P : Matrix (Fin n) (Fin n) ℤ) :
    MatModEq m (P.map (balMod m)) P := fun i j => by
  simpa only [Matrix.map_apply] using balMod_dvd_sub m (P i j)

private lemma matModEq_map_emod {n : ℕ} (m : ℤ) (P : Matrix (Fin n) (Fin n) ℤ) :
    MatModEq m (P.map (fun z => z % m)) P := fun i j => by
  have hdiv : m * (P i j / m) + P i j % m = P i j := Int.mul_ediv_add_emod (P i j) m
  exact ⟨-(P i j / m), by simp only [Matrix.map_apply]; linarith⟩

private lemma map_balMod_eq_of_matModEq {n : ℕ} {m : ℤ} {P Q : Matrix (Fin n) (Fin n) ℤ}
    (h : MatModEq m P Q) : P.map (balMod m) = Q.map (balMod m) := by
  ext i j
  simp only [Matrix.map_apply]
  exact balMod_eq_of_dvd (h i j)

private lemma map_emod_eq_of_matModEq {n : ℕ} {m : ℤ} {P Q : Matrix (Fin n) (Fin n) ℤ}
    (h : MatModEq m P Q) : P.map (fun z => z % m) = Q.map (fun z => z % m) := by
  ext i j
  simp only [Matrix.map_apply]
  exact emod_eq_of_dvd_sub (h i j)

private lemma matModEq_mul_one_comm {n : ℕ} {x : ℤ} {B B₀ : Matrix (Fin n) (Fin n) ℤ}
    (hx : 1 ≤ x) (h : MatModEq x (B * B₀) 1) : MatModEq x (B₀ * B) 1 := by
  let φ : ℤ →+* ZMod x.toNat := Int.castRingHom (ZMod x.toNat)
  have hx_cast : (x.toNat : ℤ) = x := Int.toNat_of_nonneg (by omega)
  set P : Matrix (Fin n) (Fin n) (ZMod x.toNat) := φ.mapMatrix B
  set Q : Matrix (Fin n) (Fin n) (ZMod x.toNat) := φ.mapMatrix B₀
  have h1 : P * Q = 1 := by
    have hmul : P * Q = φ.mapMatrix (B * B₀) := (map_mul φ.mapMatrix B B₀).symm
    rw [hmul]
    ext i j
    have hdvd : (x.toNat : ℤ) ∣ ((B * B₀) i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j) := by
      rw [hx_cast]
      exact h i j
    have hz : (((B * B₀) i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ZMod x.toNat) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    have hsub : (((B * B₀) i j : ℤ) : ZMod x.toNat) -
        (((1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ZMod x.toNat) = 0 := by
      simpa [Int.cast_sub] using hz
    have heq := sub_eq_zero.mp hsub
    simpa [φ, RingHom.mapMatrix_apply, Matrix.one_apply] using heq
  have hdet : P.det * Q.det = 1 := by
    rw [← Matrix.det_mul, h1, Matrix.det_one]
  have hQ : Q = Q.det • P.adjugate := by
    calc
      Q = (Q.det * P.det) • Q := by rw [mul_comm, hdet, one_smul]
      _ = Q.det • (P.det • Q) := by rw [smul_smul]
      _ = Q.det • ((P.adjugate * P) * Q) := by
          rw [Matrix.adjugate_mul, smul_mul_assoc, Matrix.one_mul]
      _ = Q.det • (P.adjugate * (P * Q)) := by rw [Matrix.mul_assoc]
      _ = Q.det • P.adjugate := by rw [h1, Matrix.mul_one]
  have h2 : Q * P = 1 := by
    calc
      Q * P = (Q.det • P.adjugate) * P := congrArg (· * P) hQ
      _ = Q.det • (P.adjugate * P) := smul_mul_assoc _ _ _
      _ = Q.det • (P.det • (1 : Matrix (Fin n) (Fin n) (ZMod x.toNat))) := by
          rw [Matrix.adjugate_mul]
      _ = (Q.det * P.det) • (1 : Matrix (Fin n) (Fin n) (ZMod x.toNat)) := by rw [smul_smul]
      _ = 1 := by rw [mul_comm, hdet, one_smul]
  have h2' : φ.mapMatrix (B₀ * B) = φ.mapMatrix 1 := by
    rw [map_mul, map_one]
    exact h2
  intro i j
  have hij : φ.mapMatrix (B₀ * B) i j = φ.mapMatrix 1 i j := congrFun (congrFun h2' i) j
  have hz : (((B₀ * B) i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j : ℤ) : ZMod x.toNat) = 0 := by
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (by simpa [φ, RingHom.mapMatrix_apply] using hij)
  have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  rwa [hx_cast] at hdvd

private lemma smul_map_ediv {n : ℕ} {x : ℤ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j, x ∣ M i j) : x • M.map (fun z => z / x) = M := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel' (h i j)

private lemma map_ediv_smul {n : ℕ} {x : ℤ} (hx : x ≠ 0) (M : Matrix (Fin n) (Fin n) ℤ) :
    (x • M).map (fun z => z / x) = M := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel_left (M i j) hx

/-! ### Section 3: Clause 1 (Existence of Modular Inverse) -/

private lemma clause1 (n : ℕ) (B : Matrix (Fin n) (Fin n) ℤ) (x : ℤ)
    (hcop : IsCoprime B.det x) :
    ∃ B₀ : Matrix (Fin n) (Fin n) ℤ, MatModEq x (B * B₀) 1 := by
  obtain ⟨u, v, huv⟩ := hcop
  refine ⟨u • B.adjugate, fun i j => ?_⟩
  have hmul : B * (u • B.adjugate) = (u * B.det) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
  rw [hmul]
  simp only [Matrix.smul_apply, smul_eq_mul]
  have h1 : u * B.det - 1 = -(v * x) := by linarith
  refine ⟨-v * (1 : Matrix (Fin n) (Fin n) ℤ) i j, ?_⟩
  calc
    u * B.det * (1 : Matrix (Fin n) (Fin n) ℤ) i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j
        = (u * B.det - 1) * (1 : Matrix (Fin n) (Fin n) ℤ) i j := by ring
    _ = (-(v * x)) * (1 : Matrix (Fin n) (Fin n) ℤ) i j := by rw [h1]
    _ = x * (-v * (1 : Matrix (Fin n) (Fin n) ℤ) i j) := by ring

/-! ### Section 4: Clause 2 (Dixon Linear Lifting, Cramer Equivalence, Entry Bound, Horizon) -/

private lemma dixonRem_succ {n : ℕ} (x : ℤ) (B B₀ A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    dixonRem x B B₀ A (k + 1) =
      (dixonRem x B B₀ A k - dixonDigit x B B₀ A k * B).map (fun z => z / x) := rfl

private lemma dixonPart_succ {n : ℕ} (x : ℤ) (B B₀ A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    dixonPartial x B B₀ A (k + 1) =
      dixonPartial x B B₀ A k + (x ^ k) • dixonDigit x B B₀ A k := rfl

private lemma dixon_step_exact {n : ℕ} {x : ℤ} {B B₀ : Matrix (Fin n) (Fin n) ℤ}
    (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1) (R : Matrix (Fin n) (Fin n) ℤ) :
    x • (R - (R * B₀).map (balMod x) * B).map (fun z => z / x) =
      R - (R * B₀).map (balMod x) * B := by
  have hinv' : MatModEq x (B₀ * B) 1 := matModEq_mul_one_comm (by omega) hinv
  have h1 : MatModEq x ((R * B₀).map (balMod x) * B) (R * B₀ * B) :=
    matModEq_mul_right B (matModEq_map_balMod x (R * B₀))
  have h2 : MatModEq x (R * B₀ * B) R := by
    rw [Matrix.mul_assoc]
    simpa [Matrix.mul_one] using matModEq_mul_left R hinv'
  have h3 : MatModEq x R ((R * B₀).map (balMod x) * B) :=
    matModEq_symm (matModEq_trans h1 h2)
  exact smul_map_ediv (fun i j => by simpa [Matrix.sub_apply] using h3 i j)

private lemma dixon_invariant {n : ℕ} {x : ℤ} {A B B₀ : Matrix (Fin n) (Fin n) ℤ}
    (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1) :
    ∀ k : ℕ, (x ^ k) • dixonRem x B B₀ A k + dixonPartial x B B₀ A k * B = A
  | 0 => by simp [dixonRem, dixonPartial, dixonState]
  | k + 1 => by
    have ih := dixon_invariant (A := A) hx hinv k
    have hstep : x • dixonRem x B B₀ A (k + 1) =
        dixonRem x B B₀ A k - dixonDigit x B B₀ A k * B :=
      dixon_step_exact hx hinv (dixonRem x B B₀ A k)
    calc
      (x ^ (k + 1)) • dixonRem x B B₀ A (k + 1) + dixonPartial x B B₀ A (k + 1) * B
          = (x ^ k) • (x • dixonRem x B B₀ A (k + 1)) +
              (dixonPartial x B B₀ A k + (x ^ k) • dixonDigit x B B₀ A k) * B := by
              rw [pow_succ, smul_smul, dixonPart_succ]
      _ = (x ^ k) • (dixonRem x B B₀ A k - dixonDigit x B B₀ A k * B) +
            (dixonPartial x B B₀ A k * B + (x ^ k) • (dixonDigit x B B₀ A k * B)) := by
            rw [hstep, add_mul, smul_mul_assoc]
      _ = (x ^ k) • dixonRem x B B₀ A k + dixonPartial x B B₀ A k * B := by
            rw [smul_sub]
            abel
      _ = A := ih

private lemma dixon_zero_stable {n : ℕ} {x : ℤ} {A B B₀ : Matrix (Fin n) (Fin n) ℤ}
    (hx : 3 ≤ x) {k : ℕ} (hk : dixonRem x B B₀ A k = 0) :
    ∀ m : ℕ, k ≤ m → dixonRem x B B₀ A m = 0 ∧ dixonDigit x B B₀ A m = 0 := by
  have hdigit_of_rem : ∀ m : ℕ, dixonRem x B B₀ A m = 0 → dixonDigit x B B₀ A m = 0 := by
    intro m hm
    unfold dixonDigit
    rw [hm, Matrix.zero_mul]
    ext i j
    simp only [Matrix.map_apply, Matrix.zero_apply]
    exact balMod_zero (by omega)
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨hk, hdigit_of_rem k hk⟩
  | succ m _ ih =>
    have hrem : dixonRem x B B₀ A (m + 1) = 0 := by
      rw [dixonRem_succ, ih.1, ih.2, Matrix.zero_mul, sub_zero]
      ext i j
      simp
    exact ⟨hrem, hdigit_of_rem (m + 1) hrem⟩

private lemma overRat_eq_mul_inv_iff {n : ℕ} {A B Y : Matrix (Fin n) (Fin n) ℤ}
    (hdet : B.det ≠ 0) :
    overRat Y = overRat A * (overRat B)⁻¹ ↔ Y * B = A := by
  have hdetQ : (overRat B).det ≠ 0 := by
    unfold overRat
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hdet
  have hunit : IsUnit (overRat B).det := isUnit_iff_ne_zero.mpr hdetQ
  have hmul_inv : overRat B * (overRat B)⁻¹ = 1 := Matrix.mul_nonsing_inv (overRat B) hunit
  have hinv_mul : (overRat B)⁻¹ * overRat B = 1 := Matrix.nonsing_inv_mul (overRat B) hunit
  constructor
  · intro h
    have h1 : overRat (Y * B) = overRat A := by
      calc
        overRat (Y * B) = overRat Y * overRat B := map_mul (Int.castRingHom ℚ).mapMatrix Y B
        _ = (overRat A * (overRat B)⁻¹) * overRat B := by rw [h]
        _ = overRat A * ((overRat B)⁻¹ * overRat B) := Matrix.mul_assoc _ _ _
        _ = overRat A := by rw [hinv_mul, Matrix.mul_one]
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simpa [overRat, RingHom.mapMatrix_apply] using hij
  · intro h
    calc
      overRat Y = overRat Y * (overRat B * (overRat B)⁻¹) := by rw [hmul_inv, Matrix.mul_one]
      _ = (overRat Y * overRat B) * (overRat B)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = overRat (Y * B) * (overRat B)⁻¹ := by rw [← map_mul (Int.castRingHom ℚ).mapMatrix]
      _ = overRat A * (overRat B)⁻¹ := by rw [h]

private lemma cramer_equiv {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ} (hdet : B.det ≠ 0) :
    (∃ Y : Matrix (Fin n) (Fin n) ℤ, Y * B = A) ↔ ∀ i j, B.det ∣ (A * B.adjugate) i j := by
  constructor
  · rintro ⟨Y, hYB⟩ i j
    have hmul : A * B.adjugate = B.det • Y := by
      calc
        A * B.adjugate = (Y * B) * B.adjugate := by rw [hYB]
        _ = Y * (B * B.adjugate) := Matrix.mul_assoc _ _ _
        _ = Y * (B.det • (1 : Matrix (Fin n) (Fin n) ℤ)) := by rw [Matrix.mul_adjugate]
        _ = B.det • Y := by rw [Matrix.mul_smul, Matrix.mul_one]
    rw [hmul]
    exact ⟨Y i j, rfl⟩
  · intro hdvd
    refine ⟨(A * B.adjugate).map (fun z => z / B.det), ?_⟩
    have hsmul : B.det • (A * B.adjugate).map (fun z => z / B.det) = A * B.adjugate :=
      smul_map_ediv hdvd
    have hmul : B.det • ((A * B.adjugate).map (fun z => z / B.det) * B) = B.det • A := by
      calc
        B.det • ((A * B.adjugate).map (fun z => z / B.det) * B)
            = (B.det • (A * B.adjugate).map (fun z => z / B.det)) * B := (smul_mul_assoc _ _ _).symm
        _ = (A * B.adjugate) * B := by rw [hsmul]
        _ = A * (B.adjugate * B) := Matrix.mul_assoc _ _ _
        _ = A * (B.det • (1 : Matrix (Fin n) (Fin n) ℤ)) := by rw [Matrix.adjugate_mul]
        _ = B.det • A := by rw [Matrix.mul_smul, Matrix.mul_one]
    ext i j
    have hij := congrFun (congrFun hmul i) j
    exact mul_left_cancel₀ hdet (by simpa [Matrix.smul_apply, smul_eq_mul] using hij)

private lemma dixonRem_mul_eq {n : ℕ} {x : ℤ} {B B₀ Y : Matrix (Fin n) (Fin n) ℤ}
    (hx : 3 ≤ x) (hinv : MatModEq x (B * B₀) 1) :
    ∀ k : ℕ, dixonRem x B B₀ (Y * B) k = Y.map ((balQuot x)^[k]) * B
  | 0 => by
    simp [dixonRem, dixonState]
  | k + 1 => by
    have ih := dixonRem_mul_eq (Y := Y) hx hinv k
    set Y' : Matrix (Fin n) (Fin n) ℤ := Y.map ((balQuot x)^[k])
    have hC : dixonDigit x B B₀ (Y * B) k = Y'.map (balMod x) := by
      unfold dixonDigit
      rw [ih, Matrix.mul_assoc]
      have hmod : MatModEq x (Y' * (B * B₀)) Y' := by
        simpa [Matrix.mul_one] using matModEq_mul_left Y' hinv
      exact map_balMod_eq_of_matModEq hmod
    have hsub : Y' - Y'.map (balMod x) = x • Y'.map (balQuot x) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      have h := balMod_add_mul_balQuot (x := x) (a := Y' i j)
      linarith
    have hrem : dixonRem x B B₀ (Y * B) (k + 1) = Y'.map (balQuot x) * B := by
      rw [dixonRem_succ, ih, hC, ← sub_mul, hsub, smul_mul_assoc]
      exact map_ediv_smul (by omega) (Y'.map (balQuot x) * B)
    rw [hrem]
    congr 1
    ext i j
    simp only [Y', Matrix.map_apply, Function.iterate_succ_apply']

private lemma card_perm_eval_eq {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j)).card = Nat.factorial (n - 1) := by
  let S : Fin n → Finset (Equiv.Perm (Fin n)) :=
    fun r => Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = r)
  have hsame : ∀ r : Fin n, (S r).card = (S j).card := by
    intro r
    refine Finset.card_bij (fun σ _ => Equiv.swap r j * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [Equiv.Perm.mul_apply, hσ]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      refine ⟨Equiv.swap r j * τ, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [Equiv.Perm.mul_apply, hτ]
      · simp [← mul_assoc]
  have hsum : ∑ r : Fin n, (S r).card = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp [S]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  have h1 : n * (S j).card = Nat.factorial n := by
    calc
      n * (S j).card = ∑ _r : Fin n, (S j).card := by simp
      _ = ∑ r : Fin n, (S r).card := Finset.sum_congr rfl (fun r _ => (hsame r).symm)
      _ = Fintype.card (Equiv.Perm (Fin n)) := by rw [hsum]; rfl
      _ = Nat.factorial n := by rw [Fintype.card_perm, Fintype.card_fin]
  have h2 : n * Nat.factorial (n - 1) = Nat.factorial n := Nat.mul_factorial_pred (by omega)
  exact Nat.eq_of_mul_eq_mul_left (by omega) (h1.trans h2.symm)

private lemma abs_adjugate_le {n M_B : ℕ} (hn : 1 ≤ n) {B : Matrix (Fin n) (Fin n) ℤ}
    (hB : ∀ i j, |B i j| ≤ (M_B : ℤ)) (i j : Fin n) :
    |B.adjugate i j| ≤ ((Nat.factorial (n - 1) : ℕ) : ℤ) * (M_B : ℤ) ^ (n - 1) := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  set M : Matrix (Fin n) (Fin n) ℤ := B.updateRow j (Pi.single i 1)
  set S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j)
  have hsum_eq :
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k =
      ∑ σ ∈ S, Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) ?_
    intro σ _ hnot
    have hne : σ i ≠ j := by simpa [S] using hnot
    have hprod0 : ∏ k : Fin n, M (σ k) k = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm j)) ?_
      have hne' : σ.symm j ≠ i := by
        intro heq
        apply hne
        rw [← heq, Equiv.apply_symm_apply]
      rw [Equiv.apply_symm_apply]
      simp [M, Matrix.updateRow_self, Pi.single_eq_of_ne hne']
    rw [hprod0, smul_zero]
  rw [hsum_eq]
  have hterm : ∀ σ ∈ S,
      |Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k| ≤ (M_B : ℤ) ^ (n - 1) := by
    intro σ hσ
    have hσi : σ i = j := by simpa [S] using hσ
    have habs_sign : |Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k| = |∏ k : Fin n, M (σ k) k| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
        simp [Units.smul_def, h1]
    rw [habs_sign, Finset.abs_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => |M (σ k) k|) (Finset.mem_univ i)]
    have hMi : |M (σ i) i| = 1 := by
      simp [M, hσi, Matrix.updateRow_self]
    rw [hMi, one_mul]
    have hprod_le : ∏ k ∈ Finset.univ.erase i, |M (σ k) k| ≤
        ∏ _k ∈ Finset.univ.erase i, (M_B : ℤ) := by
      refine Finset.prod_le_prod (fun k _ => abs_nonneg _) ?_
      intro k hk
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hσk : σ k ≠ j := by
        intro heq
        exact hki (σ.injective (heq.trans hσi.symm))
      have hMk : M (σ k) k = B (σ k) k := by
        simp [M, Matrix.updateRow_ne hσk]
      rw [hMk]
      exact hB (σ k) k
    have hcard : (Finset.univ.erase i).card = n - 1 := by
      simp
    simpa [Finset.prod_const, hcard] using hprod_le
  calc
    |∑ σ ∈ S, Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k|
        ≤ ∑ σ ∈ S, |Equiv.Perm.sign σ • ∏ k : Fin n, M (σ k) k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ ∈ S, (M_B : ℤ) ^ (n - 1) := Finset.sum_le_sum hterm
    _ = (S.card : ℤ) * (M_B : ℤ) ^ (n - 1) := by simp
    _ = ((Nat.factorial (n - 1) : ℕ) : ℤ) * (M_B : ℤ) ^ (n - 1) := by
        rw [card_perm_eval_eq hn i j]

private lemma abs_sol_le {n M_A M_B : ℕ} (hn : 1 ≤ n) {A B Y : Matrix (Fin n) (Fin n) ℤ}
    (hdet : B.det ≠ 0) (hYB : Y * B = A)
    (hA : ∀ i j, |A i j| ≤ (M_A : ℤ)) (hB : ∀ i j, |B i j| ≤ (M_B : ℤ)) (i j : Fin n) :
    |Y i j| ≤ ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) := by
  have hmul : B.det • Y = A * B.adjugate := by
    calc
      B.det • Y = Y * (B.det • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
        rw [Matrix.mul_smul, Matrix.mul_one]
      _ = Y * (B * B.adjugate) := by rw [Matrix.mul_adjugate]
      _ = (Y * B) * B.adjugate := (Matrix.mul_assoc _ _ _).symm
      _ = A * B.adjugate := by rw [hYB]
  have hdet_pos : 1 ≤ |B.det| := by
    have : 0 < |B.det| := abs_pos.mpr hdet
    omega
  have h1 : |Y i j| ≤ |(A * B.adjugate) i j| := by
    have heq : B.det * Y i j = (A * B.adjugate) i j := by
      simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hmul i) j
    rw [← heq, abs_mul]
    nlinarith [abs_nonneg (Y i j)]
  have h2 : |(A * B.adjugate) i j| ≤
      ∑ _k : Fin n, (M_A : ℤ) * (((Nat.factorial (n - 1) : ℕ) : ℤ) * (M_B : ℤ) ^ (n - 1)) := by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hA i k) (abs_adjugate_le hn hB k j) (abs_nonneg _) (Nat.cast_nonneg M_A)
  have h3 : ∑ _k : Fin n, (M_A : ℤ) * (((Nat.factorial (n - 1) : ℕ) : ℤ) * (M_B : ℤ) ^ (n - 1)) =
      ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  exact h1.trans (h2.trans_eq h3)

private lemma nat_lt_pow_of_ge_three {x : ℤ} (hx : 3 ≤ x) : ∀ k : ℕ, (k : ℤ) < x ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := nat_lt_pow_of_ge_three hx k
    have hx_pow_pos : (1 : ℤ) ≤ x ^ k := one_le_pow₀ (by omega)
    rw [pow_succ']
    push_cast
    nlinarith

private lemma clause2 (n : ℕ) (A B B₀ : Matrix (Fin n) (Fin n) ℤ) (x : ℤ)
    (hx : 3 ≤ x) (hdet : B.det ≠ 0) (hinv : MatModEq x (B * B₀) 1) :
    (∀ k : ℕ, (x ^ k) • dixonRem x B B₀ A k + dixonPartial x B B₀ A k * B = A) ∧
    (∀ k : ℕ, dixonRem x B B₀ A k = 0 →
      dixonPartial x B B₀ A k * B = A ∧
      ∀ m : ℕ, k ≤ m → dixonRem x B B₀ A m = 0 ∧ dixonDigit x B B₀ A m = 0) ∧
    ((∃ Y : Matrix (Fin n) (Fin n) ℤ, overRat Y = overRat A * (overRat B)⁻¹) ↔
      ∀ i j, B.det ∣ (A * B.adjugate) i j) ∧
    ((∃ Y : Matrix (Fin n) (Fin n) ℤ, overRat Y = overRat A * (overRat B)⁻¹) ↔
      ∃ k : ℕ, dixonRem x B B₀ A k = 0) ∧
    (∀ (M_A M_B K : ℕ), 1 ≤ n →
      (∀ i j, |A i j| ≤ (M_A : ℤ)) →
      (∀ i j, |B i j| ≤ (M_B : ℤ)) →
      3 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) ≤ x ^ K - 1 →
      ((∃ Y : Matrix (Fin n) (Fin n) ℤ, overRat Y = overRat A * (overRat B)⁻¹) ↔
        dixonRem x B B₀ A K = 0)) := by
  have hInv := dixon_invariant (A := A) hx hinv
  have hTerm : ∀ k : ℕ, dixonRem x B B₀ A k = 0 →
      dixonPartial x B B₀ A k * B = A ∧
      ∀ m : ℕ, k ≤ m → dixonRem x B B₀ A m = 0 ∧ dixonDigit x B B₀ A m = 0 := by
    intro k hk
    have hYB : dixonPartial x B B₀ A k * B = A := by
      have := hInv k
      rw [hk, smul_zero, zero_add] at this
      exact this
    exact ⟨hYB, dixon_zero_stable hx hk⟩
  have hOver : (∃ Y : Matrix (Fin n) (Fin n) ℤ, overRat Y = overRat A * (overRat B)⁻¹) ↔
      ∃ Y : Matrix (Fin n) (Fin n) ℤ, Y * B = A :=
    exists_congr fun _ => overRat_eq_mul_inv_iff hdet
  refine ⟨hInv, hTerm, hOver.trans (cramer_equiv hdet), ?_, ?_⟩
  · rw [hOver]
    constructor
    · rintro ⟨Y, hYB⟩
      set M : ℕ := Finset.univ.sup (fun p : Fin n × Fin n => (Y p.1 p.2).natAbs)
      set K : ℕ := 3 * M + 1
      refine ⟨K, ?_⟩
      rw [← hYB, dixonRem_mul_eq hx hinv K]
      have hmap0 : Y.map ((balQuot x)^[K]) = 0 := by
        ext i j
        simp only [Matrix.map_apply, Matrix.zero_apply]
        have habs_le : |Y i j| ≤ (M : ℤ) := by
          have hle : (Y i j).natAbs ≤ M :=
            Finset.le_sup (f := fun p : Fin n × Fin n => (Y p.1 p.2).natAbs)
              (Finset.mem_univ (i, j))
          rw [← Int.natCast_natAbs]
          exact Int.ofNat_le.mpr hle
        have hK : (K : ℤ) < x ^ K := nat_lt_pow_of_ge_three hx K
        have h3 : 3 * |Y i j| ≤ x ^ K - 1 := by
          have : (K : ℤ) = 3 * (M : ℤ) + 1 := by simp [K]
          linarith
        exact balQuot_iterate_eq_zero_of_three_mul_abs hx h3
      rw [hmap0, Matrix.zero_mul]
    · rintro ⟨k, hk⟩
      exact ⟨dixonPartial x B B₀ A k, (hTerm k hk).1⟩
  · intro M_A M_B K hn hA hB hK
    rw [hOver]
    constructor
    · rintro ⟨Y, hYB⟩
      rw [← hYB, dixonRem_mul_eq hx hinv K]
      have hmap0 : Y.map ((balQuot x)^[K]) = 0 := by
        ext i j
        simp only [Matrix.map_apply, Matrix.zero_apply]
        have hbd := abs_sol_le hn hdet hYB hA hB i j
        exact balQuot_iterate_eq_zero_of_three_mul_abs hx (by linarith)
      rw [hmap0, Matrix.zero_mul]
    · intro hK0
      exact ⟨dixonPartial x B B₀ A K, (hTerm K hK0).1⟩

/-! ### Section 5: Clause 3 (Quadratic Hensel-Newton Lifting) -/

private lemma henselInv_spec {n : ℕ} {x : ℤ} {B B₀ : Matrix (Fin n) (Fin n) ℤ}
    (hinv : MatModEq x (B * B₀) 1) :
    ∀ d : ℕ, MatModEq (x ^ (2 ^ d)) (B * henselInv B x B₀ d) 1
  | 0 => by
    simp only [pow_zero, pow_one, henselInv]
    exact matModEq_trans (matModEq_mul_left B (matModEq_map_emod x B₀)) hinv
  | d + 1 => by
    have ih := henselInv_spec hinv d
    set m : ℤ := x ^ (2 ^ d)
    set Bd : Matrix (Fin n) (Fin n) ℤ := henselInv B x B₀ d
    set Bd' : Matrix (Fin n) (Fin n) ℤ := (2 : ℤ) • Bd - Bd * B * Bd
    have hm2 : x ^ (2 ^ (d + 1)) = m * m := by
      rw [pow_succ, mul_two, pow_add]
    have hstep_mod : MatModEq (x ^ (2 ^ (d + 1))) (henselInv B x B₀ (d + 1)) Bd' := by
      simpa [henselInv, Bd, Bd'] using matModEq_map_emod (x ^ (2 ^ (d + 1))) Bd'
    refine matModEq_trans (matModEq_mul_left B hstep_mod) ?_
    rw [hm2]
    set E : Matrix (Fin n) (Fin n) ℤ := 1 - B * Bd
    have hE : ∀ i j, m ∣ E i j := fun i j => by
      have h := matModEq_symm ih i j
      simpa [E, Matrix.sub_apply] using h
    have hEE : E * E = 1 - B * Bd' := by
      simp only [E, Bd', Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.mul_assoc]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    intro i j
    have hdvd : m * m ∣ (E * E) i j := by
      rw [Matrix.mul_apply]
      exact Finset.dvd_sum fun k _ => mul_dvd_mul (hE i k) (hE k j)
    have hsub : (B * Bd') i j - (1 : Matrix (Fin n) (Fin n) ℤ) i j = -((E * E) i j) := by
      rw [hEE]
      simp
    rw [hsub]
    exact dvd_neg.mpr hdvd

private lemma clause3 (n : ℕ) (A B B₀ : Matrix (Fin n) (Fin n) ℤ) (x : ℤ)
    (hx : 3 ≤ x) (hdet : B.det ≠ 0) (hinv : MatModEq x (B * B₀) 1) :
    (∀ d : ℕ, MatModEq (x ^ (2 ^ d)) (B * henselInv B x B₀ d) 1) ∧
    (∀ (M_A M_B d : ℕ), 1 ≤ n →
      (∀ i j, |A i j| ≤ (M_A : ℤ)) →
      (∀ i j, |B i j| ≤ (M_B : ℤ)) →
      3 * ((n * Nat.factorial (n - 1) * M_A * M_B ^ (n - 1) : ℕ) : ℤ) ≤ x ^ (2 ^ d) - 1 →
      ((∃ Y : Matrix (Fin n) (Fin n) ℤ, overRat Y = overRat A * (overRat B)⁻¹) ↔
        quadCert x B B₀ A d * B = A)) := by
  have hHensel := henselInv_spec hinv
  refine ⟨hHensel, ?_⟩
  intro M_A M_B d hn hA hB hd
  rw [exists_congr fun _ => overRat_eq_mul_inv_iff hdet]
  constructor
  · rintro ⟨Y, hYB⟩
    set M : ℤ := x ^ (2 ^ d)
    have hM3 : 3 ≤ M := by
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have h2 : x ≤ x ^ (2 ^ d) := by
        simpa only [pow_one] using pow_le_pow_right₀ (a := x) (by omega) h1
      exact le_trans hx h2
    have hAB : MatModEq M (A * henselInv B x B₀ d) Y := by
      rw [← hYB, Matrix.mul_assoc]
      simpa [Matrix.mul_one] using matModEq_mul_left Y (hHensel d)
    have hYmap : Y.map (balMod M) = Y := by
      ext i j
      simp only [Matrix.map_apply]
      have hbd := abs_sol_le hn hdet hYB hA hB i j
      exact balMod_eq_self_of_three_mul_abs hM3 (by linarith)
    have hquad : quadCert x B B₀ A d = Y := by
      unfold quadCert
      rw [map_balMod_eq_of_matModEq hAB, hYmap]
    rw [hquad, hYB]
  · intro hq
    exact ⟨quadCert x B B₀ A d, hq⟩

/-! ### Section 6: Clauses 4 & 5 (Unimodularity Dichotomy, Nonnegative-Digit Trap, Concrete Witness) -/

private lemma exists_left_inv_iff_isUnit_det {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (∃ Y : Matrix (Fin n) (Fin n) ℤ, Y * B = 1) ↔ IsUnit B.det := by
  constructor
  · rintro ⟨Y, hYB⟩
    have hdet : Y.det * B.det = 1 := by
      rw [← Matrix.det_mul, hYB, Matrix.det_one]
    exact ⟨⟨B.det, Y.det, by rw [mul_comm]; exact hdet, hdet⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨((u⁻¹ : ℤˣ) : ℤ) • B.adjugate, ?_⟩
    rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, ← hu]
    have h1 : ((u⁻¹ : ℤˣ) : ℤ) * (u : ℤ) = 1 := by
      exact_mod_cast Units.inv_mul u
    rw [h1, one_smul]

private lemma clause4 (n : ℕ) (B B₀ : Matrix (Fin n) (Fin n) ℤ) (x : ℤ)
    (_hn : 1 ≤ n) (hx : 3 ≤ x) (hdet : B.det ≠ 0) (hinv : MatModEq x (B * B₀) 1) :
    ((∃ k : ℕ, dixonRem x B B₀ 1 k = 0) ↔ IsUnit B.det) ∧
    (¬ IsUnit B.det → ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ dixonDigit x B B₀ 1 m ≠ 0) ∧
    (∀ k : ℕ, (posDixonState x B B₀ (-B) k).1 = -B ∧
      ((posDixonState x B B₀ (-B) k).1 * B₀).map (fun z => z % x) =
        (x - 1) • (1 : Matrix (Fin n) (Fin n) ℤ)) := by
  have hc2 := clause2 n 1 B B₀ x hx hdet hinv
  have h1 : (∃ k : ℕ, dixonRem x B B₀ 1 k = 0) ↔ IsUnit B.det := by
    rw [← hc2.right.right.right.left]
    rw [exists_congr fun _ => overRat_eq_mul_inv_iff hdet]
    exact exists_left_inv_iff_isUnit_det B
  refine ⟨h1, ?_, ?_⟩
  · intro hnot k
    by_contra h
    push Not at h
    have hpart_const : ∀ t : ℕ, dixonPartial x B B₀ 1 (k + t) = dixonPartial x B B₀ 1 k := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [← add_assoc, dixonPart_succ, h (k + t) (Nat.le_add_right k t), smul_zero, add_zero, ih]
    set Y : Matrix (Fin n) (Fin n) ℤ := dixonPartial x B B₀ 1 k
    have hYB : Y * B = 1 := by
      ext i j
      set d : ℤ := (1 : Matrix (Fin n) (Fin n) ℤ) i j - (Y * B) i j
      have hdvd : ∀ t : ℕ, x ^ (k + t) ∣ d := by
        intro t
        have hinv_t := hc2.1 (k + t)
        rw [hpart_const t] at hinv_t
        have hij := congrFun (congrFun hinv_t i) j
        refine ⟨dixonRem x B B₀ 1 (k + t) i j, ?_⟩
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
        linarith
      have hd0 : d = 0 := by
        by_contra hne
        set t : ℕ := d.natAbs + 1
        have hle : x ^ (k + t) ≤ |d| := by
          have hdvd_abs : x ^ (k + t) ∣ |d| := by
            rcases abs_cases d with ⟨habs, _⟩ | ⟨habs, _⟩
            · rw [habs]; exact hdvd t
            · rw [habs]; exact dvd_neg.mpr (hdvd t)
          exact Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
        have hlt : ((k + t : ℕ) : ℤ) < x ^ (k + t) := nat_lt_pow_of_ge_three hx (k + t)
        have hd_eq : |d| = (d.natAbs : ℤ) := (Int.natCast_natAbs d).symm
        have hkt : (d.natAbs : ℤ) < ((k + t : ℕ) : ℤ) := by
          push_cast [t]
          omega
        omega
      have : (1 : Matrix (Fin n) (Fin n) ℤ) i j - (Y * B) i j = 0 := hd0
      linarith
    exact hnot ((exists_left_inv_iff_isUnit_det B).mp ⟨Y, hYB⟩)
  · have hC : ((-B) * B₀).map (fun z => z % x) = (x - 1) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      have hmod : MatModEq x ((-B) * B₀) (-1) := by
        rw [Matrix.neg_mul]
        exact matModEq_neg hinv
      rw [map_emod_eq_of_matModEq hmod]
      ext i j
      simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul]
      split_ifs
      · have hshift : (-1 : ℤ) % x = (-1 + x) % x := (Int.add_emod_right (-1) x).symm
        rw [hshift, Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      · simp
    have hrem : ∀ k : ℕ, (posDixonState x B B₀ (-B) k).1 = -B := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        change (((posDixonState x B B₀ (-B) k).1 -
            ((posDixonState x B B₀ (-B) k).1 * B₀).map (fun z => z % x) * B).map
              (fun z => z / x)) = -B
        rw [ih, hC]
        have hsub : -B - ((x - 1) • (1 : Matrix (Fin n) (Fin n) ℤ)) * B = x • (-B) := by
          ext i j
          simp only [Matrix.sub_apply, smul_mul_assoc, Matrix.one_mul, Matrix.neg_apply,
            Matrix.smul_apply, smul_eq_mul]
          ring
        rw [hsub]
        exact map_ediv_smul (by omega) (-B)
    intro k
    exact ⟨hrem k, by rw [hrem k, hC]⟩

private lemma clause5 (n : ℕ) (hn : 1 ≤ n) :
    let B : Matrix (Fin n) (Fin n) ℤ := (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
    let B₀ : Matrix (Fin n) (Fin n) ℤ := (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
    B.det ≠ 0 ∧ ¬ IsUnit B.det ∧ MatModEq 3 (B * B₀) 1 ∧
    dixonRem 3 B B₀ B 1 = 0 ∧
    dixonPartial 3 B B₀ B 1 = 1 ∧
    ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ dixonDigit 3 B B₀ 1 m ≠ 0 := by
  dsimp only
  set B : Matrix (Fin n) (Fin n) ℤ := (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
  have hdet_eq : B.det = (2 : ℤ) ^ n := by
    change ((2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)).det = (2 : ℤ) ^ n
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hdet_ne : B.det ≠ 0 := by
    rw [hdet_eq]
    exact pow_ne_zero n (by decide)
  have hnot_unit : ¬ IsUnit B.det := by
    rw [hdet_eq, Int.isUnit_iff]
    have h2le : (2 : ℤ) ≤ (2 : ℤ) ^ n := by
      simpa using pow_le_pow_right₀ (a := (2 : ℤ)) (by omega) hn
    omega
  have hBB : B * B = (4 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    change ((2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) *
      ((2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) = (4 : ℤ) • 1
    rw [smul_mul_assoc, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    norm_num
  have hinv : MatModEq 3 (B * B) 1 := by
    rw [hBB]
    intro i j
    refine ⟨(1 : Matrix (Fin n) (Fin n) ℤ) i j, ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  have hdig0 : dixonDigit 3 B B B 0 = 1 := by
    unfold dixonDigit
    change (B * B).map (balMod 3) = 1
    rw [hBB]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> decide
  have hrem1 : dixonRem 3 B B B 1 = 0 := by
    rw [dixonRem_succ, hdig0]
    change (B - 1 * B).map (fun z => z / 3) = 0
    rw [Matrix.one_mul, sub_self]
    ext i j
    simp
  have hpart1 : dixonPartial 3 B B B 1 = 1 := by
    rw [dixonPart_succ, hdig0]
    simp [dixonPartial, dixonState]
  have hinf := (clause4 n B B 3 hn (by omega) hdet_ne hinv).2.1 hnot_unit
  exact ⟨hdet_ne, hnot_unit, hinv, hrem1, hpart1, hinf⟩

end OMA.P_mo_360988_c2

theorem OMA.solution : type_of% @OMA.S_mo_360988_c2.main := by
  exact ⟨OMA.P_mo_360988_c2.clause1, OMA.P_mo_360988_c2.clause2,
    OMA.P_mo_360988_c2.clause3, OMA.P_mo_360988_c2.clause4, OMA.P_mo_360988_c2.clause5⟩
