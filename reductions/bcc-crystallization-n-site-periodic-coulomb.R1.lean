import OMAStatements.S_bcc_crystallization_n_site_periodic_coulomb

-- Reduction bcc-crystallization-n-site-periodic-coulomb.R1 of BCC crystallization for unions of n lattice translates in R^3 for n = 2 and all n >= 4
-- Credit: @para1lel
-- Proves 3D lattice Poisson summation, Ewald scaling invariance (reducing all densities rho > 0 to rho = 1),
-- orthogonal/translation/lattice-shift normalizations (upper-triangular B with positive diagonal, x 0 = 0 in fundamental cell),
-- and index-2 sublattice representation invariance (eliminating n = 2 by reducing it to n = 4).
-- Splits the normalized unit-density core into H1 (n = 4, which also yields n = 2) and H2 (all n >= 5).

namespace OMA.R_bcc_crystallization_n_site_periodic_coulomb_R1

open OMA.S_bcc_crystallization_n_site_periodic_coulomb
open BigOperators MeasureTheory

def H1 : Prop :=
  ∀ (B : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 4 → Vec3),
    B 1 0 = 0 → B 2 0 = 0 → B 2 1 = 0 →
    0 < B 0 0 → 0 < B 1 1 → 0 < B 2 2 →
    B.det = 4 →
    x 0 = 0 →
    (∀ (i : Fin 4) (k : Fin 3),
      0 ≤ Matrix.mulVec B⁻¹ (x i) k ∧ Matrix.mulVec B⁻¹ (x i) k < 1) →
    PairwiseDistinctMod B x →
    bccEnergy 1 ≤ energy B x ∧
      (energy B x = bccEnergy 1 ↔ IsRigidImage (bccSet 1) (configSet B x))

def H2 : Prop :=
  ∀ (n : ℕ) (hn : 5 ≤ n),
    ∀ (B : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin n → Vec3),
      B 1 0 = 0 → B 2 0 = 0 → B 2 1 = 0 →
      0 < B 0 0 → 0 < B 1 1 → 0 < B 2 2 →
      B.det = (n : ℝ) →
      x ⟨0, by omega⟩ = 0 →
      (∀ (i : Fin n) (k : Fin 3),
        0 ≤ Matrix.mulVec B⁻¹ (x i) k ∧ Matrix.mulVec B⁻¹ (x i) k < 1) →
      PairwiseDistinctMod B x →
      bccEnergy 1 ≤ energy B x ∧
        (energy B x = bccEnergy 1 ↔ IsRigidImage (bccSet 1) (configSet B x))

section Helpers

-- ============================================================
-- Part 1: Basic Euclidean algebra on Vec3 and Fin 3 matrices
-- ============================================================

private lemma dot_comm (u v : Vec3) : dot u v = dot v u := by
  simp only [dot, mul_comm]

private lemma dot_add_left (u v w : Vec3) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dot_add_right (u v w : Vec3) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dot_sub_left (u v w : Vec3) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma dot_neg_left (u v : Vec3) : dot (-u) v = -dot u v := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

private lemma dot_neg_right (u v : Vec3) : dot u (-v) = -dot u v := by
  simp only [dot, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private lemma dot_smul_left (c : ℝ) (u v : Vec3) : dot (c • u) v = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma dot_smul_right (c : ℝ) (u v : Vec3) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

private lemma normSq_eq_sum (u : Vec3) :
    normSq u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  simp only [normSq, dot, Fin.sum_univ_three, sq]

private lemma normSq_nonneg (u : Vec3) : 0 ≤ normSq u := by
  rw [normSq_eq_sum]; positivity

private lemma normSq_eq_zero {u : Vec3} : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    rw [normSq_eq_sum] at h
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    ext i; fin_cases i <;> assumption
  · rintro rfl; simp [normSq_eq_sum]

private lemma normSq_pos {u : Vec3} (hu : u ≠ 0) : 0 < normSq u :=
  lt_of_le_of_ne (normSq_nonneg u) (Ne.symm (mt normSq_eq_zero.mp hu))

private lemma normSq_neg (u : Vec3) : normSq (-u) = normSq u := by
  simp [normSq_eq_sum]

private lemma normSq_smul (c : ℝ) (u : Vec3) : normSq (c • u) = c ^ 2 * normSq u := by
  simp only [normSq_eq_sum, Pi.smul_apply, smul_eq_mul]; ring

private lemma normSq_le_two_add (x b : Vec3) :
    normSq b ≤ 2 * normSq (x + b) + 2 * normSq x := by
  simp only [normSq_eq_sum, Pi.add_apply]
  nlinarith [sq_nonneg (2 * x 0 + b 0), sq_nonneg (2 * x 1 + b 1), sq_nonneg (2 * x 2 + b 2)]

private lemma dot_mulVec_left (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : Vec3) :
    dot (Matrix.mulVec A u) v = dot u (Matrix.mulVec A.transpose v) := by
  simp only [dot, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

private lemma dot_orth {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose * Q = 1) (u v : Vec3) :
    dot (Matrix.mulVec Q u) (Matrix.mulVec Q v) = dot u v := by
  rw [dot_mulVec_left, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

private lemma normSq_orth {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose * Q = 1) (u : Vec3) :
    normSq (Matrix.mulVec Q u) = normSq u :=
  dot_orth hQ u u

private lemma orth_mul_transpose {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose * Q = 1) :
    Q * Q.transpose = 1 :=
  mul_eq_one_comm.mp hQ

private lemma orth_inv {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose * Q = 1) :
    Q⁻¹ = Q.transpose :=
  Matrix.inv_eq_left_inv hQ

private lemma orth_abs_det {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q.transpose * Q = 1) :
    |Q.det| = 1 := by
  have h1 : Q.det * Q.det = 1 := by
    have := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact this
  have h2 : |Q.det| * |Q.det| = 1 := by rw [← abs_mul, h1, abs_one]
  nlinarith [abs_nonneg Q.det]

private lemma mul_inv_of_det_ne_zero {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0) :
    B * B⁻¹ = 1 :=
  Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB)

private lemma inv_mul_of_det_ne_zero {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0) :
    B⁻¹ * B = 1 :=
  Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB)

private lemma latticePoint_add (B : Matrix (Fin 3) (Fin 3) ℝ) (m k : Fin 3 → ℤ) :
    latticePoint B (m + k) = latticePoint B m + latticePoint B k := by
  simp only [latticePoint]
  have : (fun i => ((m + k) i : ℝ)) = (fun i => (m i : ℝ)) + (fun i => (k i : ℝ)) := by
    ext i; simp
  rw [this, Matrix.mulVec_add]

private lemma latticePoint_neg (B : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3 → ℤ) :
    latticePoint B (-m) = -latticePoint B m := by
  simp only [latticePoint]
  have : (fun i => ((-m) i : ℝ)) = -(fun i => (m i : ℝ)) := by ext i; simp
  rw [this, Matrix.mulVec_neg]

private lemma latticePoint_zero (B : Matrix (Fin 3) (Fin 3) ℝ) :
    latticePoint B 0 = 0 := by
  simp only [latticePoint, Pi.zero_apply, Int.cast_zero]
  exact Matrix.mulVec_zero B

private lemma dualPoint_neg (B : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3 → ℤ) :
    dualPoint B (-m) = -dualPoint B m := by
  simp only [dualPoint]
  have : (fun i => ((-m) i : ℝ)) = -(fun i => (m i : ℝ)) := by ext i; simp
  rw [this, Matrix.mulVec_neg]

private lemma latticePoint_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3 → ℤ) :
    latticePoint (A * B) m = Matrix.mulVec A (latticePoint B m) := by
  simp [latticePoint, Matrix.mulVec_mulVec]

private lemma dualPoint_orth_mul {Q B : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.transpose * Q = 1) (hB : B.det ≠ 0) (m : Fin 3 → ℤ) :
    dualPoint (Q * B) m = Matrix.mulVec Q (dualPoint B m) := by
  have hinv : (Q * B)⁻¹ = B⁻¹ * Q⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc (B⁻¹ * Q⁻¹) * (Q * B) = B⁻¹ * (Q⁻¹ * Q) * B := by simp [Matrix.mul_assoc]
      _ = B⁻¹ * 1 * B := by rw [orth_inv hQ, hQ]
      _ = 1 := by rw [Matrix.mul_one, inv_mul_of_det_ne_zero hB]
  simp only [dualPoint, hinv, orth_inv hQ, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mulVec_mulVec]

private lemma dot_dualPoint_latticePoint {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    (m k : Fin 3 → ℤ) :
    dot (dualPoint B m) (latticePoint B k) = ∑ i : Fin 3, (m i : ℝ) * (k i : ℝ) := by
  simp only [dualPoint, latticePoint]
  rw [dot_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    inv_mul_of_det_ne_zero hB, Matrix.one_mulVec]
  rfl

-- ============================================================
-- Part 2: Explicit 3x3 Gram-Schmidt QR Factorization
-- ============================================================

private lemma upper_tri_det (R : Matrix (Fin 3) (Fin 3) ℝ)
    (h10 : R 1 0 = 0) (h20 : R 2 0 = 0) (h21 : R 2 1 = 0) :
    R.det = R 0 0 * R 1 1 * R 2 2 := by
  rw [Matrix.det_fin_three, h10, h20, h21]; ring

private lemma exists_qr {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0) :
    ∃ Q R : Matrix (Fin 3) (Fin 3) ℝ,
      Q.transpose * Q = 1 ∧ B = Q * R ∧
      R 1 0 = 0 ∧ R 2 0 = 0 ∧ R 2 1 = 0 ∧
      0 < R 0 0 ∧ 0 < R 1 1 ∧ 0 < R 2 2 := by
  let b0 : Vec3 := fun i => B i 0
  let b1 : Vec3 := fun i => B i 1
  let b2 : Vec3 := fun i => B i 2
  have hcol_indep : ∀ c0 c1 c2 : ℝ, c0 • b0 + c1 • b1 + c2 • b2 = 0 →
      c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
    intro c0 c1 c2 hc
    have hmv : Matrix.mulVec B ![c0, c1, c2] = 0 := by
      ext i
      have hi := congrFun hc i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
      simp only [b0, b1, b2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      linarith
    have h0 : ![c0, c1, c2] = 0 := by
      have := congrArg (Matrix.mulVec B⁻¹) hmv
      rw [Matrix.mulVec_mulVec, inv_mul_of_det_ne_zero hB, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
      exact this
    exact ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2⟩
  have hb0_ne : b0 ≠ 0 := by
    intro h
    have := hcol_indep 1 0 0 (by simp [h])
    norm_num at this
  let n0 : ℝ := Real.sqrt (normSq b0)
  have hn0 : 0 < n0 := Real.sqrt_pos.mpr (normSq_pos hb0_ne)
  let e0 : Vec3 := n0⁻¹ • b0
  have he0_norm : normSq e0 = 1 := by
    rw [normSq_smul, inv_pow, Real.sq_sqrt (normSq_nonneg b0)]
    exact inv_mul_cancel₀ (normSq_pos hb0_ne).ne'
  let u1 : Vec3 := b1 - dot b1 e0 • e0
  have hu1_ne : u1 ≠ 0 := by
    intro h
    have hcomb : (-(dot b1 e0 * n0⁻¹)) • b0 + (1 : ℝ) • b1 + (0 : ℝ) • b2 = 0 := by
      ext i
      have hi := congrFun h i
      simp only [u1, e0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith
    have := hcol_indep _ 1 0 hcomb
    norm_num at this
  have hu1_orth : dot u1 e0 = 0 := by
    simp only [u1, dot_sub_left, dot_smul_left]
    change dot b1 e0 - dot b1 e0 * normSq e0 = 0
    rw [he0_norm, mul_one, sub_self]
  let n1 : ℝ := Real.sqrt (normSq u1)
  have hn1 : 0 < n1 := Real.sqrt_pos.mpr (normSq_pos hu1_ne)
  let e1 : Vec3 := n1⁻¹ • u1
  have he1_norm : normSq e1 = 1 := by
    rw [normSq_smul, inv_pow, Real.sq_sqrt (normSq_nonneg u1)]
    exact inv_mul_cancel₀ (normSq_pos hu1_ne).ne'
  have he10 : dot e1 e0 = 0 := by
    simp only [e1, dot_smul_left, hu1_orth, mul_zero]
  let u2 : Vec3 := b2 - dot b2 e0 • e0 - dot b2 e1 • e1
  have hu2_ne : u2 ≠ 0 := by
    intro h
    let c0 := -(dot b2 e0 * n0⁻¹ - dot b2 e1 * n1⁻¹ * dot b1 e0 * n0⁻¹)
    let c1 := -(dot b2 e1 * n1⁻¹)
    have hcomb : c0 • b0 + c1 • b1 + (1 : ℝ) • b2 = 0 := by
      ext i
      have hi := congrFun h i
      simp only [u2, e1, u1, e0, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      simp only [c0, c1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linarith
    have := hcol_indep c0 c1 1 hcomb
    norm_num at this
  have hu2_orth0 : dot u2 e0 = 0 := by
    simp only [u2, dot_sub_left, dot_smul_left, he10, mul_zero, sub_zero]
    change dot b2 e0 - dot b2 e0 * normSq e0 = 0
    rw [he0_norm, mul_one, sub_self]
  have hu2_orth1 : dot u2 e1 = 0 := by
    simp only [u2, dot_sub_left, dot_smul_left]
    rw [dot_comm e0 e1, he10, mul_zero, sub_zero]
    change dot b2 e1 - dot b2 e1 * normSq e1 = 0
    rw [he1_norm, mul_one, sub_self]
  let n2 : ℝ := Real.sqrt (normSq u2)
  have hn2 : 0 < n2 := Real.sqrt_pos.mpr (normSq_pos hu2_ne)
  let e2 : Vec3 := n2⁻¹ • u2
  have he2_norm : normSq e2 = 1 := by
    rw [normSq_smul, inv_pow, Real.sq_sqrt (normSq_nonneg u2)]
    exact inv_mul_cancel₀ (normSq_pos hu2_ne).ne'
  have he20 : dot e2 e0 = 0 := by
    simp only [e2, dot_smul_left, hu2_orth0, mul_zero]
  have he21 : dot e2 e1 = 0 := by
    simp only [e2, dot_smul_left, hu2_orth1, mul_zero]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j =>
    match j with
    | 0 => e0 i
    | 1 => e1 i
    | 2 => e2 i
  have hQ : Q.transpose * Q = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp only [↓reduceIte]
    · exact he0_norm
    · change dot e0 e1 = 0; rw [dot_comm]; exact he10
    · change dot e0 e2 = 0; rw [dot_comm]; exact he20
    · exact he10
    · exact he1_norm
    · change dot e1 e2 = 0; rw [dot_comm]; exact he21
    · exact he20
    · exact he21
    · exact he2_norm
  let R : Matrix (Fin 3) (Fin 3) ℝ := Q.transpose * B
  have hQR : B = Q * R := by
    simp only [R, ← Matrix.mul_assoc, orth_mul_transpose hQ, Matrix.one_mul]
  have hR_entry : ∀ i j : Fin 3, R i j = dot (fun k => Q k i) (fun k => B k j) := by
    intro i j; simp [R, dot, Matrix.mul_apply]
  have hb0_eq : (fun k => B k 0) = n0 • e0 := by
    ext k; simp [e0, b0, mul_inv_cancel_left₀ hn0.ne']
  have hb1_eq : (fun k => B k 1) = n1 • e1 + dot b1 e0 • e0 := by
    ext k
    simp only [e1, u1, b1, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hn1.ne']; ring
  have hb2_eq : (fun k => B k 2) = n2 • e2 + dot b2 e0 • e0 + dot b2 e1 • e1 := by
    ext k
    simp only [e2, u2, b2, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hn2.ne']; ring
  have hR10 : R 1 0 = 0 := by
    rw [hR_entry 1 0, hb0_eq]
    change dot e1 (n0 • e0) = 0
    rw [dot_smul_right, he10, mul_zero]
  have hR20 : R 2 0 = 0 := by
    rw [hR_entry 2 0, hb0_eq]
    change dot e2 (n0 • e0) = 0
    rw [dot_smul_right, he20, mul_zero]
  have hR21 : R 2 1 = 0 := by
    rw [hR_entry 2 1, hb1_eq]
    change dot e2 (n1 • e1 + dot b1 e0 • e0) = 0
    rw [dot_add_right, dot_smul_right n1 e2 e1, dot_smul_right (dot b1 e0) e2 e0, he21, he20]; ring
  have hR00 : R 0 0 = n0 := by
    rw [hR_entry 0 0, hb0_eq]
    change dot e0 (n0 • e0) = n0
    rw [dot_smul_right]
    change n0 * normSq e0 = n0
    rw [he0_norm, mul_one]
  have hR11 : R 1 1 = n1 := by
    rw [hR_entry 1 1, hb1_eq]
    change dot e1 (n1 • e1 + dot b1 e0 • e0) = n1
    rw [dot_add_right, dot_smul_right n1 e1 e1, dot_smul_right (dot b1 e0) e1 e0, he10]
    change n1 * normSq e1 + dot b1 e0 * 0 = n1
    rw [he1_norm]; ring
  have hR22 : R 2 2 = n2 := by
    rw [hR_entry 2 2, hb2_eq]
    change dot e2 (n2 • e2 + dot b2 e0 • e0 + dot b2 e1 • e1) = n2
    rw [dot_add_right, dot_add_right, dot_smul_right n2 e2 e2,
      dot_smul_right (dot b2 e0) e2 e0, dot_smul_right (dot b2 e1) e2 e1, he20, he21]
    change n2 * normSq e2 + dot b2 e0 * 0 + dot b2 e1 * 0 = n2
    rw [he2_norm]; ring
  exact ⟨Q, R, hQ, hQR, hR10, hR20, hR21, hR00 ▸ hn0, hR11 ▸ hn1, hR22 ▸ hn2⟩

-- ============================================================
-- Part 3: Lattice coercivity and Ewald series summability
-- ============================================================

private lemma cauchy_schwarz_vec3 (u v : Vec3) : (dot u v) ^ 2 ≤ normSq u * normSq v := by
  simp only [dot, normSq_eq_sum, Fin.sum_univ_three]
  nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
    sq_nonneg (u 0 * v 2 - u 2 * v 0),
    sq_nonneg (u 1 * v 2 - u 2 * v 1)]

private lemma matrix_coercive {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Vec3, c * normSq u ≤ normSq (Matrix.mulVec A u) := by
  let M : ℝ := 1 + ∑ i : Fin 3, normSq (fun j => A⁻¹ i j)
  have hM : 0 < M := by
    have : 0 ≤ ∑ i : Fin 3, normSq (fun j => A⁻¹ i j) :=
      Finset.sum_nonneg fun i _ => normSq_nonneg _
    linarith
  refine ⟨M⁻¹, inv_pos.mpr hM, fun u => ?_⟩
  rw [inv_mul_le_iff₀ hM]
  have hu : u = Matrix.mulVec A⁻¹ (Matrix.mulVec A u) := by
    rw [Matrix.mulVec_mulVec, inv_mul_of_det_ne_zero hA, Matrix.one_mulVec]
  have hrow : ∀ i : Fin 3, (u i) ^ 2 ≤ normSq (fun j => A⁻¹ i j) * normSq (Matrix.mulVec A u) := by
    intro i
    have hi : u i = dot (fun j => A⁻¹ i j) (Matrix.mulVec A u) := by
      conv_lhs => rw [hu]
      simp [Matrix.mulVec, dotProduct, dot]
    rw [hi]
    exact cauchy_schwarz_vec3 _ _
  have hsum : normSq u ≤ (∑ i : Fin 3, normSq (fun j => A⁻¹ i j)) * normSq (Matrix.mulVec A u) := by
    rw [normSq_eq_sum, Finset.sum_mul, Fin.sum_univ_three]
    linarith [hrow 0, hrow 1, hrow 2]
  nlinarith [normSq_nonneg (Matrix.mulVec A u)]

private lemma latticePoint_coercive {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : Fin 3 → ℤ,
      c * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2) ≤ normSq (latticePoint B m) := by
  obtain ⟨c, hc, h⟩ := matrix_coercive hB
  refine ⟨c, hc, fun m => ?_⟩
  simpa only [latticePoint, normSq_eq_sum] using h (fun i => (m i : ℝ))

private lemma dualPoint_coercive {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ m : Fin 3 → ℤ,
      c * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2) ≤ normSq (dualPoint B m) := by
  have hdet : (B⁻¹.transpose).det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hB
  obtain ⟨c, hc, h⟩ := matrix_coercive hdet
  refine ⟨c, hc, fun m => ?_⟩
  simpa only [dualPoint, normSq_eq_sum] using h (fun i => (m i : ℝ))

private lemma summable_exp_neg_mul_int_sq {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-a)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : n ≤ n ^ 2 := by simpa [sq] using Nat.le_mul_self n
      exact_mod_cast h1
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa using hnat⟩

private def equiv_fin3_int : (Fin 3 → ℤ) ≃ ℤ × (ℤ × ℤ) where
  toFun m := (m 0, (m 1, m 2))
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv m := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma summable_exp_neg_quad_fin3 {a : ℝ} (ha : 0 < a) :
    Summable (fun m : Fin 3 → ℤ =>
      Real.exp (-a * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2))) := by
  have h1 := summable_exp_neg_mul_int_sq ha
  let S : ℝ := ∑' n : ℤ, Real.exp (-a * (n : ℝ) ^ 2)
  have hS : 0 ≤ S := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine summable_of_sum_le (c := S * (S * S)) (fun _ => (Real.exp_pos _).le) fun u => ?_
  let s0 : Finset ℤ := u.image (fun m => m 0)
  let s1 : Finset ℤ := u.image (fun m => m 1)
  let s2 : Finset ℤ := u.image (fun m => m 2)
  let box : Finset (Fin 3 → ℤ) := (s0 ×ˢ (s1 ×ˢ s2)).map equiv_fin3_int.symm.toEmbedding
  have hsub : u ⊆ box := by
    intro m hm
    rw [Finset.mem_map]
    exact ⟨equiv_fin3_int m, Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hm,
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hm, Finset.mem_image_of_mem _ hm⟩⟩,
      equiv_fin3_int.symm_apply_apply m⟩
  have hle1 : ∑ m ∈ u, Real.exp (-a * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2)) ≤
      ∑ m ∈ box, Real.exp (-a * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
  have hbox : ∑ m ∈ box, Real.exp (-a * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2)) =
      (∑ i ∈ s0, Real.exp (-a * (i : ℝ) ^ 2)) *
        ((∑ j ∈ s1, Real.exp (-a * (j : ℝ) ^ 2)) * (∑ k ∈ s2, Real.exp (-a * (k : ℝ) ^ 2))) := by
    have hmap : ∑ m ∈ box, Real.exp (-a * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2)) =
        ∑ p ∈ s0 ×ˢ (s1 ×ˢ s2),
          Real.exp (-a * (((equiv_fin3_int.symm p) 0 : ℝ) ^ 2 +
            ((equiv_fin3_int.symm p) 1 : ℝ) ^ 2 + ((equiv_fin3_int.symm p) 2 : ℝ) ^ 2)) :=
      Finset.sum_map (s0 ×ˢ (s1 ×ˢ s2)) equiv_fin3_int.symm.toEmbedding
        (fun m : Fin 3 → ℤ => Real.exp (-a * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2)))
    rw [hmap, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0 : equiv_fin3_int.symm (i, j, k) 0 = i := rfl
    have h1' : equiv_fin3_int.symm (i, j, k) 1 = j := rfl
    have h2 : equiv_fin3_int.symm (i, j, k) 2 = k := rfl
    rw [h0, h1', h2, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hs0 : ∑ i ∈ s0, Real.exp (-a * (i : ℝ) ^ 2) ≤ S :=
    h1.sum_le_tsum s0 fun _ _ => (Real.exp_pos _).le
  have hs1 : ∑ j ∈ s1, Real.exp (-a * (j : ℝ) ^ 2) ≤ S :=
    h1.sum_le_tsum s1 fun _ _ => (Real.exp_pos _).le
  have hs2 : ∑ k ∈ s2, Real.exp (-a * (k : ℝ) ^ 2) ≤ S :=
    h1.sum_le_tsum s2 fun _ _ => (Real.exp_pos _).le
  have h00 : 0 ≤ ∑ i ∈ s0, Real.exp (-a * (i : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have h01 : 0 ≤ ∑ j ∈ s1, Real.exp (-a * (j : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have h02 : 0 ≤ ∑ k ∈ s2, Real.exp (-a * (k : ℝ) ^ 2) := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  calc ∑ m ∈ u, Real.exp (-a * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2))
      ≤ (∑ i ∈ s0, Real.exp (-a * (i : ℝ) ^ 2)) *
          ((∑ j ∈ s1, Real.exp (-a * (j : ℝ) ^ 2)) * (∑ k ∈ s2, Real.exp (-a * (k : ℝ) ^ 2))) :=
        hbox ▸ hle1
    _ ≤ S * (S * S) := mul_le_mul hs0 (mul_le_mul hs1 hs2 h02 hS) (mul_nonneg h01 h02) hS

private lemma ewaldDirect_nonneg (v : Vec3) : 0 ≤ ewaldDirect v := by
  unfold ewaldDirect
  refine setIntegral_nonneg measurableSet_Ioi fun t _ => ?_
  exact div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg t)

private lemma ewaldDirect_le {v : Vec3} (hv : 0 < normSq v) :
    ewaldDirect v ≤ Real.exp (-Real.pi * normSq v) / (Real.pi * normSq v) := by
  have ha : 0 < Real.pi * normSq v := mul_pos Real.pi_pos hv
  have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(Real.pi * normSq v) * t)) (Set.Ioi 1) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 1
  have hval : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(Real.pi * normSq v) * t) =
      Real.exp (-(Real.pi * normSq v) * 1) / (Real.pi * normSq v) := by
    have := integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 1
    simpa [div_neg, neg_div] using this
  have hle : ∀ t ∈ Set.Ioi (1 : ℝ),
      Real.exp (-Real.pi * t * normSq v) / Real.sqrt t ≤
        Real.exp (-(Real.pi * normSq v) * t) := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ Real.sqrt t := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_of_lt ht)
    have hEq : -Real.pi * t * normSq v = -(Real.pi * normSq v) * t := by ring
    rw [hEq]
    exact div_le_self (Real.exp_pos _).le ht1
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-Real.pi * t * normSq v) / Real.sqrt t)
      (Set.Ioi 1) volume := by
    refine hdom.mono' ?_ ?_
    · exact (((measurable_const.mul measurable_id).mul measurable_const).exp.div
        Real.continuous_sqrt.measurable).aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg t))]
      exact hle t ht
  calc ewaldDirect v
      ≤ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-(Real.pi * normSq v) * t) :=
        setIntegral_mono_on hint hdom measurableSet_Ioi hle
    _ = Real.exp (-Real.pi * normSq v) / (Real.pi * normSq v) := by
        rw [hval]; congr 1; ring_nf

private lemma summable_exp_neg_lattice_shift {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    (x : Vec3) {s : ℝ} (hs : 0 < s) :
    Summable (fun m : Fin 3 → ℤ => Real.exp (-Real.pi * s * normSq (x + latticePoint B m))) := by
  obtain ⟨c, hc, hcoerc⟩ := latticePoint_coercive hB
  have hbase : Summable (fun m : Fin 3 → ℤ =>
      Real.exp (-(Real.pi * s * c / 2) * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2))) :=
    summable_exp_neg_quad_fin3 (by positivity)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_)
    (hbase.mul_left (Real.exp (Real.pi * s * normSq x)))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := normSq_le_two_add x (latticePoint B m)
  have h2 := hcoerc m
  have hps : 0 < Real.pi * s := mul_pos Real.pi_pos hs
  nlinarith

private lemma summable_ewaldDirect_shift {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    (x : Vec3) :
    Summable (fun m : Fin 3 → ℤ => ewaldDirect (x + latticePoint B m)) := by
  obtain ⟨c, hc, hcoerc⟩ := latticePoint_coercive hB
  let R : ℝ := (4 * normSq x + 2) / c
  let K : ℤ := ⌈Real.sqrt (max R 0)⌉ + 1
  have hK : 0 ≤ K := by positivity
  let box1 : Finset ℤ := Finset.Icc (-K) K
  let box : Finset (Fin 3 → ℤ) :=
    (box1 ×ˢ (box1 ×ˢ box1)).map equiv_fin3_int.symm.toEmbedding
  have h_outside : ∀ m : Fin 3 → ℤ, m ∉ box →
      ewaldDirect (x + latticePoint B m) ≤
        Real.exp (-(Real.pi * c / 4) * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2)) := by
    intro m hm
    have hq : R ≤ (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2 := by
      by_contra hlt
      push Not at hlt
      apply hm
      rw [Finset.mem_map]
      refine ⟨equiv_fin3_int m, ?_, Equiv.symm_apply_apply _ _⟩
      simp only [Finset.mem_product, box1, Finset.mem_Icc, equiv_fin3_int]
      have hbound : ∀ i : Fin 3, -(K : ℝ) ≤ (m i : ℝ) ∧ (m i : ℝ) ≤ (K : ℝ) := by
        intro i
        have hmi2 : (m i : ℝ) ^ 2 ≤ R := by
          have : (m i : ℝ) ^ 2 ≤ (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2 := by
            fin_cases i <;> dsimp
            · nlinarith [sq_nonneg (m 1 : ℝ), sq_nonneg (m 2 : ℝ)]
            · nlinarith [sq_nonneg (m 0 : ℝ), sq_nonneg (m 2 : ℝ)]
            · nlinarith [sq_nonneg (m 0 : ℝ), sq_nonneg (m 1 : ℝ)]
          linarith
        have hsq : |((m i : ℝ))| ≤ Real.sqrt (max R 0) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (le_trans hmi2 (le_max_left _ _))
        have hKge : Real.sqrt (max R 0) ≤ (K : ℝ) := by
          have := Int.le_ceil (Real.sqrt (max R 0))
          have hcast : (K : ℝ) = (⌈Real.sqrt (max R 0)⌉ : ℝ) + 1 := by simp [K]
          linarith
        exact abs_le.mp (le_trans hsq hKge)
      exact ⟨⟨by exact_mod_cast (hbound 0).1, by exact_mod_cast (hbound 0).2⟩,
        ⟨by exact_mod_cast (hbound 1).1, by exact_mod_cast (hbound 1).2⟩,
        ⟨by exact_mod_cast (hbound 2).1, by exact_mod_cast (hbound 2).2⟩⟩
    have hc_ge : 4 * normSq x + 2 ≤ normSq (latticePoint B m) := by
      have h1 : 4 * normSq x + 2 = c * R := by simp [R]; field_simp [hc.ne']
      have h2 := hcoerc m
      nlinarith
    have hns_ge : normSq (latticePoint B m) / 4 ≤ normSq (x + latticePoint B m) := by
      have := normSq_le_two_add x (latticePoint B m)
      linarith [normSq_nonneg x]
    have hns_pos : (1 / 2 : ℝ) ≤ normSq (x + latticePoint B m) := by
      linarith [normSq_nonneg x]
    have hpi_ge : (1 : ℝ) ≤ Real.pi * normSq (x + latticePoint B m) := by
      nlinarith [Real.pi_gt_three]
    calc ewaldDirect (x + latticePoint B m)
        ≤ Real.exp (-Real.pi * normSq (x + latticePoint B m)) /
            (Real.pi * normSq (x + latticePoint B m)) :=
          ewaldDirect_le (by linarith)
      _ ≤ Real.exp (-Real.pi * normSq (x + latticePoint B m)) :=
          div_le_self (Real.exp_pos _).le hpi_ge
      _ ≤ Real.exp (-(Real.pi * c / 4) * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2)) := by
          apply Real.exp_le_exp.mpr
          have := hcoerc m
          nlinarith [Real.pi_pos]
  let g : (Fin 3 → ℤ) → ℝ := fun m =>
    Real.exp (-(Real.pi * c / 4) * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2))
  have hg : Summable g := summable_exp_neg_quad_fin3 (by positivity)
  let C : ℝ := 1 + ∑ m ∈ box, ewaldDirect (x + latticePoint B m) / g m
  have hC : 0 ≤ C := by
    refine add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => ?_)
    exact div_nonneg (ewaldDirect_nonneg _) (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun m => ewaldDirect_nonneg _) (fun m => ?_) (hg.mul_left C)
  by_cases hm : m ∈ box
  · have hterm : ewaldDirect (x + latticePoint B m) / g m ≤ C := by
      have hle := Finset.single_le_sum (f := fun k => ewaldDirect (x + latticePoint B k) / g k)
        (fun k _ => div_nonneg (ewaldDirect_nonneg _) (Real.exp_pos _).le) hm
      linarith
    exact (div_le_iff₀ (Real.exp_pos _)).mp hterm
  · have h1 : (1 : ℝ) ≤ C := by
      have hnon : 0 ≤ ∑ k ∈ box, ewaldDirect (x + latticePoint B k) / g k :=
        Finset.sum_nonneg fun k _ => div_nonneg (ewaldDirect_nonneg _) (Real.exp_pos _).le
      linarith
    exact le_trans (h_outside m hm) (le_mul_of_one_le_left (Real.exp_pos _).le h1)

private lemma summable_ewaldDirect_madelung {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0) :
    Summable (fun m : Fin 3 → ℤ => if m = 0 then 0 else ewaldDirect (latticePoint B m)) := by
  have h := summable_ewaldDirect_shift hB 0
  refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) h
  · split_ifs; exact le_rfl; exact ewaldDirect_nonneg _
  · split_ifs
    · exact ewaldDirect_nonneg _
    · simp

private lemma summable_fourier_shift {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0) (x : Vec3) :
    Summable (fun m : Fin 3 → ℤ =>
      if m = 0 then 0
      else
        let v := dualPoint B m
        Real.exp (-Real.pi * normSq v) / normSq v *
          Real.cos (2 * Real.pi * dot v x)) := by
  obtain ⟨c, hc, hcoerc⟩ := dualPoint_coercive hB
  have hbase : Summable (fun m : Fin 3 → ℤ =>
      c⁻¹ * Real.exp (-(Real.pi * c) * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2))) :=
    (summable_exp_neg_quad_fin3 (by positivity)).mul_left c⁻¹
  refine Summable.of_norm_bounded hbase fun m => ?_
  by_cases hm : m = 0
  · simp only [hm, ↓reduceIte, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (Real.exp_pos _).le
  · simp only [hm, ↓reduceIte, Real.norm_eq_abs, abs_mul]
    have hq1 : (1 : ℝ) ≤ (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2 := by
      have hex : ∃ i : Fin 3, m i ≠ 0 := by
        by_contra hall; push Not at hall; exact hm (funext hall)
      obtain ⟨i, hi⟩ := hex
      have hi1 : (1 : ℝ) ≤ (m i : ℝ) ^ 2 := by
        have habs : (1 : ℤ) ≤ |m i| := Int.one_le_abs hi
        have h1 : (1 : ℤ) ≤ (m i) ^ 2 := by
          rcases abs_cases (m i) with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith
        exact_mod_cast h1
      match i with
      | 0 => nlinarith [sq_nonneg (m 1 : ℝ), sq_nonneg (m 2 : ℝ)]
      | 1 => nlinarith [sq_nonneg (m 0 : ℝ), sq_nonneg (m 2 : ℝ)]
      | 2 => nlinarith [sq_nonneg (m 0 : ℝ), sq_nonneg (m 1 : ℝ)]
    have hns_ge : c ≤ normSq (dualPoint B m) := by nlinarith [hcoerc m]
    have hns_pos : 0 < normSq (dualPoint B m) := lt_of_lt_of_le hc hns_ge
    have hcos : |Real.cos (2 * Real.pi * dot (dualPoint B m) x)| ≤ 1 := Real.abs_cos_le_one _
    have hexp_le : Real.exp (-Real.pi * normSq (dualPoint B m)) ≤
        Real.exp (-(Real.pi * c) * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have := hcoerc m
      nlinarith [Real.pi_pos]
    have hdiv_le : Real.exp (-Real.pi * normSq (dualPoint B m)) / normSq (dualPoint B m) ≤
        c⁻¹ * Real.exp (-(Real.pi * c) * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2)) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul (inv_anti₀ hc hns_ge) hexp_le (Real.exp_pos _).le (inv_nonneg.mpr hc.le)
    rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le hns_pos.le)]
    calc Real.exp (-Real.pi * normSq (dualPoint B m)) / normSq (dualPoint B m) *
          |Real.cos (2 * Real.pi * dot (dualPoint B m) x)|
        ≤ Real.exp (-Real.pi * normSq (dualPoint B m)) / normSq (dualPoint B m) * 1 :=
          mul_le_mul_of_nonneg_left hcos (div_nonneg (Real.exp_pos _).le hns_pos.le)
      _ = Real.exp (-Real.pi * normSq (dualPoint B m)) / normSq (dualPoint B m) := mul_one _
      _ ≤ c⁻¹ * Real.exp (-(Real.pi * c) * ((m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 + (m 2 : ℝ) ^ 2)) :=
          hdiv_le

private lemma summable_fourier_madelung {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0) :
    Summable (fun m : Fin 3 → ℤ =>
      if m = 0 then 0
      else
        let v := dualPoint B m
        Real.exp (-Real.pi * normSq v) / normSq v) := by
  simpa [dot] using summable_fourier_shift hB 0

-- ============================================================
-- Part 4: Orthogonal, Translation, Lattice-Shift & Parity Invariance
-- ============================================================

private lemma greenFunc_orth {Q B : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.transpose * Q = 1) (hB : B.det ≠ 0) (x : Vec3) :
    greenFunc (Q * B) (Matrix.mulVec Q x) = greenFunc B x := by
  have hdet : |(Q * B).det| = |B.det| := by
    rw [Matrix.det_mul, abs_mul, orth_abs_det hQ, one_mul]
  unfold greenFunc
  rw [hdet]
  have h1 : (fun m : Fin 3 → ℤ => ewaldDirect (Matrix.mulVec Q x + latticePoint (Q * B) m)) =
      fun m => ewaldDirect (x + latticePoint B m) := by
    ext m
    rw [latticePoint_mul, ← Matrix.mulVec_add]
    simp only [ewaldDirect, normSq_orth hQ]
  have h2 : (fun m : Fin 3 → ℤ =>
      if m = 0 then (0 : ℝ)
      else
        let v := dualPoint (Q * B) m
        Real.exp (-Real.pi * normSq v) / normSq v *
          Real.cos (2 * Real.pi * dot v (Matrix.mulVec Q x))) =
      (fun m : Fin 3 → ℤ =>
        if m = 0 then (0 : ℝ)
        else
          let v := dualPoint B m
          Real.exp (-Real.pi * normSq v) / normSq v *
            Real.cos (2 * Real.pi * dot v x)) := by
    ext m
    split_ifs with hm
    · rfl
    · simp only [dualPoint_orth_mul hQ hB, normSq_orth hQ, dot_orth hQ]
  rw [h1, h2]

private lemma madelung_orth {Q B : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.transpose * Q = 1) (hB : B.det ≠ 0) :
    madelung (Q * B) = madelung B := by
  have hdet : |(Q * B).det| = |B.det| := by
    rw [Matrix.det_mul, abs_mul, orth_abs_det hQ, one_mul]
  unfold madelung
  rw [hdet]
  have h1 : (fun m : Fin 3 → ℤ => if m = 0 then (0 : ℝ) else ewaldDirect (latticePoint (Q * B) m)) =
      fun m => if m = 0 then (0 : ℝ) else ewaldDirect (latticePoint B m) := by
    ext m; split_ifs; rfl
    simp only [latticePoint_mul, ewaldDirect, normSq_orth hQ]
  have h2 : (fun m : Fin 3 → ℤ =>
      if m = 0 then (0 : ℝ)
      else let v := dualPoint (Q * B) m; Real.exp (-Real.pi * normSq v) / normSq v) =
      (fun m : Fin 3 → ℤ =>
        if m = 0 then (0 : ℝ)
        else let v := dualPoint B m; Real.exp (-Real.pi * normSq v) / normSq v) := by
    ext m; split_ifs; rfl
    simp only [dualPoint_orth_mul hQ hB, normSq_orth hQ]
  rw [h1, h2]

private lemma energy_orth {Q B : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q.transpose * Q = 1) (hB : B.det ≠ 0) {n : ℕ} (x : Fin n → Vec3) :
    energy (Q * B) (fun i => Matrix.mulVec Q (x i)) = energy B x := by
  unfold energy
  rw [madelung_orth hQ hB]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · rw [← Matrix.mulVec_sub, greenFunc_orth hQ hB]

private lemma greenFunc_add_latticePoint {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    (x : Vec3) (k : Fin 3 → ℤ) :
    greenFunc B (x + latticePoint B k) = greenFunc B x := by
  unfold greenFunc
  have h1 : (∑' m : Fin 3 → ℤ, ewaldDirect (x + latticePoint B k + latticePoint B m)) =
      ∑' m : Fin 3 → ℤ, ewaldDirect (x + latticePoint B m) := by
    have heq : (fun m : Fin 3 → ℤ => ewaldDirect (x + latticePoint B k + latticePoint B m)) =
        fun m => ewaldDirect (x + latticePoint B (k + m)) := by
      ext m; rw [latticePoint_add, add_assoc]
    rw [heq]
    exact (Equiv.addLeft k).tsum_eq (fun m => ewaldDirect (x + latticePoint B m))
  have h2 : (fun m : Fin 3 → ℤ =>
      if m = 0 then (0 : ℝ)
      else
        let v := dualPoint B m
        Real.exp (-Real.pi * normSq v) / normSq v *
          Real.cos (2 * Real.pi * dot v (x + latticePoint B k))) =
      (fun m : Fin 3 → ℤ =>
        if m = 0 then (0 : ℝ)
        else
          let v := dualPoint B m
          Real.exp (-Real.pi * normSq v) / normSq v *
            Real.cos (2 * Real.pi * dot v x)) := by
    ext m
    split_ifs with hm
    · rfl
    · dsimp only
      congr 1
      rw [dot_add_right, dot_dualPoint_latticePoint hB, mul_add]
      let N : ℤ := ∑ i : Fin 3, m i * k i
      have hN : (∑ i : Fin 3, (m i : ℝ) * (k i : ℝ)) = (N : ℝ) := by
        simp [N]
      rw [hN]
      have hper : 2 * Real.pi * dot (dualPoint B m) x + 2 * Real.pi * (N : ℝ) =
          2 * Real.pi * dot (dualPoint B m) x + (N : ℝ) * (2 * Real.pi) := by ring
      rw [hper, Real.cos_add_int_mul_two_pi]
  rw [h1, h2]

private lemma greenFunc_neg (B : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) :
    greenFunc B (-x) = greenFunc B x := by
  unfold greenFunc
  have h1 : (∑' m : Fin 3 → ℤ, ewaldDirect (-x + latticePoint B m)) =
      ∑' m : Fin 3 → ℤ, ewaldDirect (x + latticePoint B m) := by
    rw [← (Equiv.neg (Fin 3 → ℤ)).tsum_eq]
    congr 1; ext m
    simp only [Equiv.neg_apply, latticePoint_neg, ewaldDirect]
    have : -x + -latticePoint B m = -(x + latticePoint B m) := by abel
    rw [this, normSq_neg]
  have h2 : (fun m : Fin 3 → ℤ =>
      if m = 0 then (0 : ℝ)
      else
        let v := dualPoint B m
        Real.exp (-Real.pi * normSq v) / normSq v *
          Real.cos (2 * Real.pi * dot v (-x))) =
      (fun m : Fin 3 → ℤ =>
        if m = 0 then (0 : ℝ)
        else
          let v := dualPoint B m
          Real.exp (-Real.pi * normSq v) / normSq v *
            Real.cos (2 * Real.pi * dot v x)) := by
    ext m; split_ifs; rfl
    simp only [dot_neg_right, mul_neg, Real.cos_neg]
  rw [h1, h2]

private lemma energy_translate (B : Matrix (Fin 3) (Fin 3) ℝ) {n : ℕ}
    (x : Fin n → Vec3) (a : Vec3) :
    energy B (fun i => x i - a) = energy B x := by
  unfold energy
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · congr 1; ext k; simp

private lemma energy_shift_lattice {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    {n : ℕ} (x : Fin n → Vec3) (k : Fin n → Fin 3 → ℤ) :
    energy B (fun i => x i + latticePoint B (k i)) = energy B x := by
  unfold energy
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · have hdiff : (x i + latticePoint B (k i)) - (x j + latticePoint B (k j)) =
        (x i - x j) + latticePoint B (k i - k j) := by
      rw [sub_eq_add_neg (k i), latticePoint_add, latticePoint_neg]; abel
    rw [hdiff, greenFunc_add_latticePoint hB]

-- ============================================================
-- Part 5: Exact Index-2 Sublattice Representation Invariance
-- ============================================================

private def D2 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(2 : ℝ), 1, 1]

private noncomputable def D2inv : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 / 2 : ℝ), 1, 1]

private lemma D2_det : D2.det = 2 := by
  simp [D2, Matrix.det_diagonal, Fin.prod_univ_three]

private lemma D2_mul_D2inv : D2 * D2inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D2, D2inv, Matrix.mul_apply, Fin.sum_univ_three]

private lemma D2inv_mul_D2 : D2inv * D2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [D2, D2inv, Matrix.mul_apply, Fin.sum_univ_three]

private lemma D2_det_mul (B : Matrix (Fin 3) (Fin 3) ℝ) :
    |(B * D2).det| = 2 * |B.det| := by
  rw [Matrix.det_mul, D2_det, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

private def evenIdx (m : Fin 3 → ℤ) : Fin 3 → ℤ := ![2 * m 0, m 1, m 2]
private def oddIdx (m : Fin 3 → ℤ) : Fin 3 → ℤ := ![2 * m 0 + 1, m 1, m 2]

private def splitParity : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) ⊕ (Fin 3 → ℤ) where
  toFun m :=
    if m 0 % 2 = 0 then Sum.inl ![m 0 / 2, m 1, m 2]
    else Sum.inr ![(m 0 - 1) / 2, m 1, m 2]
  invFun s :=
    match s with
    | Sum.inl m => evenIdx m
    | Sum.inr m => oddIdx m
  left_inv m := by
    by_cases h : m 0 % 2 = 0
    · simp only [h, ↓reduceIte, evenIdx]
      ext i; fin_cases i
      · simp; omega
      · rfl
      · rfl
    · simp only [h, ↓reduceIte, oddIdx]
      ext i; fin_cases i
      · simp; omega
      · rfl
      · rfl
  right_inv s := by
    cases s with
    | inl m =>
      have h0 : evenIdx m 0 % 2 = 0 := by simp [evenIdx]
      simp only [h0, ↓reduceIte]
      congr 1; ext i; fin_cases i
      · simp [evenIdx]
      · rfl
      · rfl
    | inr m =>
      have h0 : ¬ (oddIdx m 0 % 2 = 0) := by simp [oddIdx]
      simp only [h0, ↓reduceIte]
      congr 1; ext i; fin_cases i
      · simp [oddIdx]
      · rfl
      · rfl

private lemma evenIdx_eq_zero (m : Fin 3 → ℤ) : evenIdx m = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext i
    have hi := congrFun h i
    match i with
    | 0 => simp [evenIdx] at hi; omega
    | 1 => simpa [evenIdx] using hi
    | 2 => simpa [evenIdx] using hi
  · rintro rfl; ext i; fin_cases i <;> rfl

private lemma tsum_split_parity {f : (Fin 3 → ℤ) → ℝ} (hf : Summable f) :
    (∑' m, f m) = (∑' m, f (evenIdx m)) + (∑' m, f (oddIdx m)) := by
  have h1 : (∑' m, f m) = ∑' s : (Fin 3 → ℤ) ⊕ (Fin 3 → ℤ), f (splitParity.symm s) :=
    (Equiv.tsum_eq splitParity.symm f).symm
  have hsum : Summable (fun s => f (splitParity.symm s)) :=
    hf.comp_injective splitParity.symm.injective
  have h2 := Summable.tsum_sum (hsum.comp_injective Sum.inl_injective)
    (hsum.comp_injective Sum.inr_injective)
  simpa [splitParity] using h1.trans h2

private lemma latticePoint_mul_D2 (B : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3 → ℤ) :
    latticePoint (B * D2) m = latticePoint B (evenIdx m) := by
  unfold latticePoint
  rw [← Matrix.mulVec_mulVec]
  congr 1
  ext i
  rw [D2, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [evenIdx]

private lemma latticePoint_mul_D2_add_b0 (B : Matrix (Fin 3) (Fin 3) ℝ) (m : Fin 3 → ℤ) :
    latticePoint B ![1, 0, 0] + latticePoint (B * D2) m = latticePoint B (oddIdx m) := by
  rw [latticePoint_mul_D2, ← latticePoint_add]
  congr 1; ext i; fin_cases i
  · simp [oddIdx, evenIdx]; ring
  · simp [oddIdx, evenIdx]
  · simp [oddIdx, evenIdx]

private lemma dualPoint_mul_D2 {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0) (m : Fin 3 → ℤ) :
    dualPoint (B * D2) m =
      Matrix.mulVec B⁻¹.transpose ![(m 0 : ℝ) / 2, (m 1 : ℝ), (m 2 : ℝ)] := by
  have hinv : (B * D2)⁻¹ = D2inv * B⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    calc (D2inv * B⁻¹) * (B * D2) = D2inv * (B⁻¹ * B) * D2 := by simp [Matrix.mul_assoc]
      _ = D2inv * 1 * D2 := by rw [inv_mul_of_det_ne_zero hB]
      _ = 1 := by rw [Matrix.mul_one, D2inv_mul_D2]
  unfold dualPoint
  rw [hinv, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
  have hD2t : D2inv.transpose = D2inv := Matrix.diagonal_transpose _
  rw [hD2t]
  congr 1
  ext i
  rw [D2inv, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [div_eq_inv_mul]

private lemma dualPoint_mul_D2_even {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    (m : Fin 3 → ℤ) :
    dualPoint (B * D2) (evenIdx m) = dualPoint B m := by
  rw [dualPoint_mul_D2 hB]
  simp only [dualPoint, evenIdx]
  congr 1
  ext i; fin_cases i <;> simp

private lemma dot_dualPoint_D2_b0 {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    (m : Fin 3 → ℤ) :
    dot (dualPoint (B * D2) m) (latticePoint B ![1, 0, 0]) = (m 0 : ℝ) / 2 := by
  rw [dualPoint_mul_D2 hB]
  simp only [latticePoint]
  rw [dot_mulVec_left, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    inv_mul_of_det_ne_zero hB, Matrix.one_mulVec]
  simp [dot, Fin.sum_univ_three]

private lemma greenFunc_sublattice_two {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0) (x : Vec3) :
    greenFunc (B * D2) x + greenFunc (B * D2) (x + latticePoint B ![1, 0, 0]) =
      greenFunc B x := by
  have hB' : (B * D2).det ≠ 0 := by rw [Matrix.det_mul, D2_det]; exact mul_ne_zero hB (by norm_num)
  let b0 := latticePoint B ![1, 0, 0]
  have hdir :
      (∑' m : Fin 3 → ℤ, ewaldDirect (x + latticePoint (B * D2) m)) +
      (∑' m : Fin 3 → ℤ, ewaldDirect (x + b0 + latticePoint (B * D2) m)) =
      ∑' m : Fin 3 → ℤ, ewaldDirect (x + latticePoint B m) := by
    rw [tsum_split_parity (summable_ewaldDirect_shift hB x)]
    congr 1
    · congr 1; ext m; rw [latticePoint_mul_D2]
    · congr 1; ext m; rw [add_assoc, latticePoint_mul_D2_add_b0]
  let f1 : (Fin 3 → ℤ) → ℝ := fun m =>
    if m = 0 then 0
    else
      let v := dualPoint (B * D2) m
      Real.exp (-Real.pi * normSq v) / normSq v * Real.cos (2 * Real.pi * dot v x)
  let f2 : (Fin 3 → ℤ) → ℝ := fun m =>
    if m = 0 then 0
    else
      let v := dualPoint (B * D2) m
      Real.exp (-Real.pi * normSq v) / normSq v * Real.cos (2 * Real.pi * dot v (x + b0))
  have hf1 : Summable f1 := summable_fourier_shift hB' x
  have hf2 : Summable f2 := summable_fourier_shift hB' (x + b0)
  have hf_sum : (∑' m, f1 m) + (∑' m, f2 m) =
      2 * ∑' m : Fin 3 → ℤ,
        if m = 0 then 0
        else
          let v := dualPoint B m
          Real.exp (-Real.pi * normSq v) / normSq v * Real.cos (2 * Real.pi * dot v x) := by
    rw [← hf1.tsum_add hf2, tsum_split_parity (hf1.add hf2)]
    have hodd : (∑' m : Fin 3 → ℤ, (f1 (oddIdx m) + f2 (oddIdx m))) = 0 := by
      convert tsum_zero with m
      have hne : oddIdx m ≠ 0 := by
        intro h; have := congrFun h 0; simp [oddIdx] at this; omega
      simp only [f1, f2, hne, ↓reduceIte]
      rw [dot_add_right, dot_dualPoint_D2_b0 hB]
      have harg : 2 * Real.pi * (dot (dualPoint (B * D2) (oddIdx m)) x + (oddIdx m 0 : ℝ) / 2) =
          (2 * Real.pi * dot (dualPoint (B * D2) (oddIdx m)) x + Real.pi) +
            ((m 0 : ℝ) * (2 * Real.pi)) := by
        simp only [oddIdx, Matrix.cons_val_zero]; push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
      ring
    have heven : (∑' m : Fin 3 → ℤ, (f1 (evenIdx m) + f2 (evenIdx m))) =
        2 * ∑' m : Fin 3 → ℤ,
          if m = 0 then 0
          else
            let v := dualPoint B m
            Real.exp (-Real.pi * normSq v) / normSq v * Real.cos (2 * Real.pi * dot v x) := by
      rw [← tsum_mul_left]
      congr 1; ext m
      by_cases hm : m = 0
      · subst hm; simp [f1, f2, (evenIdx_eq_zero 0).mpr rfl]
      · have hne : evenIdx m ≠ 0 := mt (evenIdx_eq_zero m).mp hm
        simp only [f1, f2, hne, hm, ↓reduceIte, dualPoint_mul_D2_even hB]
        rw [dot_add_right]
        have hdot : dot (dualPoint B m) b0 = (m 0 : ℝ) := by
          simp only [b0, dot_dualPoint_latticePoint hB, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Int.cast_one, Int.cast_zero]
          ring
        rw [hdot]
        have harg : 2 * Real.pi * (dot (dualPoint B m) x + (m 0 : ℝ)) =
            2 * Real.pi * dot (dualPoint B m) x + (m 0 : ℝ) * (2 * Real.pi) := by ring
        rw [harg, Real.cos_add_int_mul_two_pi]
        ring
    rw [heven, hodd, add_zero]
  unfold greenFunc
  rw [D2_det_mul]
  have hV : (1 / (Real.pi * (2 * |B.det|))) * (∑' m, f1 m) +
      (1 / (Real.pi * (2 * |B.det|))) * (∑' m, f2 m) =
      (1 / (Real.pi * |B.det|)) *
        ∑' m : Fin 3 → ℤ,
          if m = 0 then 0
          else
            let v := dualPoint B m
            Real.exp (-Real.pi * normSq v) / normSq v * Real.cos (2 * Real.pi * dot v x) := by
    rw [← mul_add, hf_sum]
    ring
  have hbg : -(1 / (2 * |B.det|)) + -(1 / (2 * |B.det|)) = -(1 / |B.det|) := by ring
  change (∑' m, ewaldDirect (x + latticePoint (B * D2) m)) +
      (1 / (Real.pi * (2 * |B.det|))) * (∑' m, f1 m) - 1 / (2 * |B.det|) +
      ((∑' m, ewaldDirect (x + b0 + latticePoint (B * D2) m)) +
      (1 / (Real.pi * (2 * |B.det|))) * (∑' m, f2 m) - 1 / (2 * |B.det|)) = _
  linarith

private lemma madelung_sublattice_two {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0) :
    madelung (B * D2) + greenFunc (B * D2) (latticePoint B ![1, 0, 0]) = madelung B := by
  have hB' : (B * D2).det ≠ 0 := by rw [Matrix.det_mul, D2_det]; exact mul_ne_zero hB (by norm_num)
  let b0 := latticePoint B ![1, 0, 0]
  have hdir :
      (∑' m : Fin 3 → ℤ, if m = 0 then 0 else ewaldDirect (latticePoint (B * D2) m)) +
      (∑' m : Fin 3 → ℤ, ewaldDirect (b0 + latticePoint (B * D2) m)) =
      ∑' m : Fin 3 → ℤ, if m = 0 then 0 else ewaldDirect (latticePoint B m) := by
    rw [tsum_split_parity (summable_ewaldDirect_madelung hB)]
    congr 1
    · congr 1; ext m
      by_cases hm : m = 0
      · subst hm; simp [(evenIdx_eq_zero 0).mpr rfl]
      · simp [hm, mt (evenIdx_eq_zero m).mp hm, latticePoint_mul_D2]
    · congr 1; ext m
      have hne : oddIdx m ≠ 0 := by
        intro h; have := congrFun h 0; simp [oddIdx] at this; omega
      simp [hne, b0, latticePoint_mul_D2_add_b0]
  let f1 : (Fin 3 → ℤ) → ℝ := fun m =>
    if m = 0 then 0
    else let v := dualPoint (B * D2) m; Real.exp (-Real.pi * normSq v) / normSq v
  let f2 : (Fin 3 → ℤ) → ℝ := fun m =>
    if m = 0 then 0
    else
      let v := dualPoint (B * D2) m
      Real.exp (-Real.pi * normSq v) / normSq v * Real.cos (2 * Real.pi * dot v b0)
  have hf1 : Summable f1 := summable_fourier_madelung hB'
  have hf2 : Summable f2 := summable_fourier_shift hB' b0
  have hf_sum : (∑' m, f1 m) + (∑' m, f2 m) =
      2 * ∑' m : Fin 3 → ℤ,
        if m = 0 then 0
        else let v := dualPoint B m; Real.exp (-Real.pi * normSq v) / normSq v := by
    rw [← hf1.tsum_add hf2, tsum_split_parity (hf1.add hf2)]
    have hodd : (∑' m : Fin 3 → ℤ, (f1 (oddIdx m) + f2 (oddIdx m))) = 0 := by
      convert tsum_zero with m
      have hne : oddIdx m ≠ 0 := by
        intro h; have := congrFun h 0; simp [oddIdx] at this; omega
      simp only [f1, f2, hne, ↓reduceIte, b0, dot_dualPoint_D2_b0 hB]
      have harg : 2 * Real.pi * ((oddIdx m 0 : ℝ) / 2) = Real.pi + (m 0 : ℝ) * (2 * Real.pi) := by
        simp only [oddIdx, Matrix.cons_val_zero]; push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi]; ring
    have heven : (∑' m : Fin 3 → ℤ, (f1 (evenIdx m) + f2 (evenIdx m))) =
        2 * ∑' m : Fin 3 → ℤ,
          if m = 0 then 0
          else let v := dualPoint B m; Real.exp (-Real.pi * normSq v) / normSq v := by
      rw [← tsum_mul_left]
      congr 1; ext m
      by_cases hm : m = 0
      · subst hm; simp [f1, f2, (evenIdx_eq_zero 0).mpr rfl]
      · have hne : evenIdx m ≠ 0 := mt (evenIdx_eq_zero m).mp hm
        simp only [f1, f2, hne, hm, ↓reduceIte, b0, dot_dualPoint_D2_b0 hB,
          dualPoint_mul_D2_even hB]
        have harg : 2 * Real.pi * ((evenIdx m 0 : ℝ) / 2) = 0 + (m 0 : ℝ) * (2 * Real.pi) := by
          simp only [evenIdx, Matrix.cons_val_zero]; push_cast; ring
        rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_zero]; ring
    rw [heven, hodd, add_zero]
  unfold madelung greenFunc
  rw [D2_det_mul]
  have hV : (1 / (Real.pi * (2 * |B.det|))) * (∑' m, f1 m) +
      (1 / (Real.pi * (2 * |B.det|))) * (∑' m, f2 m) =
      (1 / (Real.pi * |B.det|)) *
        ∑' m : Fin 3 → ℤ,
          if m = 0 then 0
          else let v := dualPoint B m; Real.exp (-Real.pi * normSq v) / normSq v := by
    rw [← mul_add, hf_sum]; ring
  have hbg : -(1 / (2 * |B.det|)) + -(1 / (2 * |B.det|)) = -(1 / |B.det|) := by ring
  change -2 + (∑' m, if m = 0 then 0 else ewaldDirect (latticePoint (B * D2) m)) +
      (1 / (Real.pi * (2 * |B.det|))) * (∑' m, f1 m) - 1 / (2 * |B.det|) +
      ((∑' m, ewaldDirect (b0 + latticePoint (B * D2) m)) +
      (1 / (Real.pi * (2 * |B.det|))) * (∑' m, f2 m) - 1 / (2 * |B.det|)) = _
  linarith

private lemma energy_sublattice_two {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    (x : Fin 2 → Vec3) :
    let b0 := latticePoint B ![1, 0, 0]
    let y : Fin 4 → Vec3 := ![x 0, x 0 + b0, x 1, x 1 + b0]
    energy (B * D2) y = energy B x := by
  intro b0 y
  have hB' : (B * D2).det ≠ 0 := by rw [Matrix.det_mul, D2_det]; exact mul_ne_zero hB (by norm_num)
  have h2b0 : b0 + b0 = latticePoint (B * D2) ![1, 0, 0] := by
    rw [latticePoint_mul_D2, ← latticePoint_add]
    congr 1; ext i; fin_cases i <;> simp [evenIdx]
  have hshift_minus : ∀ d : Vec3, greenFunc (B * D2) (d - b0) = greenFunc (B * D2) (d + b0) := by
    intro d
    have : d + b0 = (d - b0) + latticePoint (B * D2) ![1, 0, 0] := by rw [← h2b0]; abel
    rw [this, greenFunc_add_latticePoint hB']
  have hneg_b0 : greenFunc (B * D2) (-b0) = greenFunc (B * D2) b0 := greenFunc_neg _ _
  have hm := madelung_sublattice_two hB
  have hg1 := greenFunc_sublattice_two hB (x 0 - x 1)
  have hg2 := greenFunc_sublattice_two hB (x 1 - x 0)
  unfold energy
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, y,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons, ↓reduceIte,
    Fin.reduceEq, Nat.cast_ofNat]
  have e01 : x 0 - (x 0 + b0) = -b0 := by abel
  have e10 : (x 0 + b0) - x 0 = b0 := by abel
  have e23 : x 1 - (x 1 + b0) = -b0 := by abel
  have e32 : (x 1 + b0) - x 1 = b0 := by abel
  have e03 : x 0 - (x 1 + b0) = (x 0 - x 1) - b0 := by abel
  have e12 : (x 0 + b0) - x 1 = (x 0 - x 1) + b0 := by abel
  have e13 : (x 0 + b0) - (x 1 + b0) = x 0 - x 1 := by abel
  have e21 : x 1 - (x 0 + b0) = (x 1 - x 0) - b0 := by abel
  have e30 : (x 1 + b0) - x 0 = (x 1 - x 0) + b0 := by abel
  have e31 : (x 1 + b0) - (x 0 + b0) = x 1 - x 0 := by abel
  rw [e01, e10, e23, e32, e03, e12, e13, e21, e30, e31, hneg_b0,
    hshift_minus (x 0 - x 1), hshift_minus (x 1 - x 0)]
  linarith

private lemma configSet_sublattice_two (B : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 2 → Vec3) :
    let b0 := latticePoint B ![1, 0, 0]
    let y : Fin 4 → Vec3 := ![x 0, x 0 + b0, x 1, x 1 + b0]
    configSet (B * D2) y = configSet B x := by
  intro b0 y
  ext p
  simp only [configSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, m, rfl⟩
    fin_cases i
    · exact ⟨0, evenIdx m, by simp [y, latticePoint_mul_D2]⟩
    · exact ⟨0, oddIdx m, by simp [y, b0, add_assoc, latticePoint_mul_D2_add_b0]⟩
    · exact ⟨1, evenIdx m, by simp [y, latticePoint_mul_D2]⟩
    · exact ⟨1, oddIdx m, by simp [y, b0, add_assoc, latticePoint_mul_D2_add_b0]⟩
  · rintro ⟨i, m, rfl⟩
    rcases hsp : splitParity m with m' | m'
    · have hm : m = evenIdx m' := by
        have h := splitParity.symm_apply_apply m
        rw [hsp] at h
        exact h.symm
      fin_cases i
      · refine ⟨0, m', ?_⟩; simp [y, hm, latticePoint_mul_D2]
      · refine ⟨2, m', ?_⟩; simp [y, hm, latticePoint_mul_D2]
    · have hm : m = oddIdx m' := by
        have h := splitParity.symm_apply_apply m
        rw [hsp] at h
        exact h.symm
      fin_cases i
      · refine ⟨1, m', ?_⟩; simp [y, b0, hm, add_assoc, latticePoint_mul_D2_add_b0]
      · refine ⟨3, m', ?_⟩; simp [y, b0, hm, add_assoc, latticePoint_mul_D2_add_b0]

private lemma pairwiseDistinctMod_sublattice_two {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    {x : Fin 2 → Vec3} (hx : PairwiseDistinctMod B x) :
    let b0 := latticePoint B ![1, 0, 0]
    let y : Fin 4 → Vec3 := ![x 0, x 0 + b0, x 1, x 1 + b0]
    PairwiseDistinctMod (B * D2) y := by
  intro b0 y i j hij m hEq
  have hlat_inj : ∀ k1 k2 : Fin 3 → ℤ, latticePoint B k1 = latticePoint B k2 → k1 = k2 := by
    intro k1 k2 h
    have hmul := congrArg (Matrix.mulVec B⁻¹) h
    simp only [latticePoint, Matrix.mulVec_mulVec, inv_mul_of_det_ne_zero hB,
      Matrix.one_mulVec] at hmul
    ext r; exact_mod_cast congrFun hmul r
  rw [latticePoint_mul_D2] at hEq
  have hne01 : ∀ k : Fin 3 → ℤ, x 0 - x 1 ≠ latticePoint B k := hx 0 1 (by decide)
  have hne10 : ∀ k : Fin 3 → ℤ, x 1 - x 0 ≠ latticePoint B k := hx 1 0 (by decide)
  fin_cases i <;> fin_cases j <;> simp only [y] at hEq hij
  · exact hij rfl
  · have hEq' : x 0 - (x 0 + b0) = latticePoint B (evenIdx m) := hEq
    have : latticePoint B (-![1, 0, 0]) = latticePoint B (evenIdx m) := by
      rw [latticePoint_neg]; exact (by ext r; simp : -b0 = x 0 - (x 0 + b0)).trans hEq'
    have := congrFun (hlat_inj _ _ this) 0; simp [evenIdx] at this; omega
  · exact hne01 (evenIdx m) hEq
  · have hEq' : x 0 - (x 1 + b0) = latticePoint B (evenIdx m) := hEq
    have : x 0 - x 1 = latticePoint B (evenIdx m + ![1, 0, 0]) := by
      rw [latticePoint_add]; change x 0 - x 1 = latticePoint B (evenIdx m) + b0
      ext r; have hr := congrFun hEq' r; simp at hr ⊢; linarith
    exact hne01 _ this
  · have hEq' : (x 0 + b0) - x 0 = latticePoint B (evenIdx m) := hEq
    have : latticePoint B ![1, 0, 0] = latticePoint B (evenIdx m) :=
      (by ext r; simp : b0 = (x 0 + b0) - x 0).trans hEq'
    have := congrFun (hlat_inj _ _ this) 0; simp [evenIdx] at this; omega
  · exact hij rfl
  · have hEq' : (x 0 + b0) - x 1 = latticePoint B (evenIdx m) := hEq
    have : x 0 - x 1 = latticePoint B (evenIdx m + -![1, 0, 0]) := by
      rw [latticePoint_add, latticePoint_neg]
      change x 0 - x 1 = latticePoint B (evenIdx m) + -b0
      ext r; have hr := congrFun hEq' r; simp at hr ⊢; linarith
    exact hne01 _ this
  · have hEq' : (x 0 + b0) - (x 1 + b0) = latticePoint B (evenIdx m) := hEq
    have : x 0 - x 1 = latticePoint B (evenIdx m) :=
      (by ext r; simp : x 0 - x 1 = (x 0 + b0) - (x 1 + b0)).trans hEq'
    exact hne01 _ this
  · exact hne10 (evenIdx m) hEq
  · have hEq' : x 1 - (x 0 + b0) = latticePoint B (evenIdx m) := hEq
    have : x 1 - x 0 = latticePoint B (evenIdx m + ![1, 0, 0]) := by
      rw [latticePoint_add]; change x 1 - x 0 = latticePoint B (evenIdx m) + b0
      ext r; have hr := congrFun hEq' r; simp at hr ⊢; linarith
    exact hne10 _ this
  · exact hij rfl
  · have hEq' : x 1 - (x 1 + b0) = latticePoint B (evenIdx m) := hEq
    have : latticePoint B (-![1, 0, 0]) = latticePoint B (evenIdx m) := by
      rw [latticePoint_neg]; exact (by ext r; simp : -b0 = x 1 - (x 1 + b0)).trans hEq'
    have := congrFun (hlat_inj _ _ this) 0; simp [evenIdx] at this; omega
  · have hEq' : (x 1 + b0) - x 0 = latticePoint B (evenIdx m) := hEq
    have : x 1 - x 0 = latticePoint B (evenIdx m + -![1, 0, 0]) := by
      rw [latticePoint_add, latticePoint_neg]
      change x 1 - x 0 = latticePoint B (evenIdx m) + -b0
      ext r; have hr := congrFun hEq' r; simp at hr ⊢; linarith
    exact hne10 _ this
  · have hEq' : (x 1 + b0) - (x 0 + b0) = latticePoint B (evenIdx m) := hEq
    have : x 1 - x 0 = latticePoint B (evenIdx m) :=
      (by ext r; simp : x 1 - x 0 = (x 1 + b0) - (x 0 + b0)).trans hEq'
    exact hne10 _ this
  · have hEq' : (x 1 + b0) - x 1 = latticePoint B (evenIdx m) := hEq
    have : latticePoint B ![1, 0, 0] = latticePoint B (evenIdx m) :=
      (by ext r; simp : b0 = (x 1 + b0) - x 1).trans hEq'
    have := congrFun (hlat_inj _ _ this) 0; simp [evenIdx] at this; omega
  · exact hij rfl

-- ============================================================
-- Part 6: 3D Lattice Poisson Summation
-- ============================================================

private lemma summable_exp_neg_shift_sq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (c : ℝ) :
    Summable (fun m : ℤ => Real.exp (-a * (r * (m : ℝ) + c) ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_)
    ((summable_exp_neg_mul_int_sq (by positivity : 0 < a * r ^ 2 / 2)).mul_left (Real.exp (a * c ^ 2)))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (r * (m : ℝ) + 2 * c)]

private lemma summable_mul_prod_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → ℝ} {g : β → ℝ} (hf : Summable f) (hg : Summable g)
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  let S1 : ℝ := ∑' a, f a
  let S2 : ℝ := ∑' b, g b
  have hS1 : 0 ≤ S1 := tsum_nonneg hf0
  have hS2 : 0 ≤ S2 := tsum_nonneg hg0
  refine summable_of_sum_le (c := S1 * S2) (fun p => mul_nonneg (hf0 p.1) (hg0 p.2)) fun u => ?_
  let s1 : Finset α := u.image Prod.fst
  let s2 : Finset β := u.image Prod.snd
  have hsub : u ⊆ s1 ×ˢ s2 := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  have hle1 : ∑ p ∈ u, f p.1 * g p.2 ≤ ∑ p ∈ s1 ×ˢ s2, f p.1 * g p.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => mul_nonneg (hf0 p.1) (hg0 p.2)
  have hprod : ∑ p ∈ s1 ×ˢ s2, f p.1 * g p.2 = (∑ a ∈ s1, f a) * (∑ b ∈ s2, g b) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum s2 g (f a)).symm
  have hs1 : ∑ a ∈ s1, f a ≤ S1 := hf.sum_le_tsum s1 fun a _ => hf0 a
  have hs2 : ∑ b ∈ s2, g b ≤ S2 := hg.sum_le_tsum s2 fun b _ => hg0 b
  calc ∑ p ∈ u, f p.1 * g p.2
      ≤ (∑ a ∈ s1, f a) * (∑ b ∈ s2, g b) := hprod ▸ hle1
    _ ≤ S1 * S2 := mul_le_mul hs1 hs2 (Finset.sum_nonneg fun b _ => hg0 b) hS1

private lemma poisson_1d_complex {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (c α : ℝ) :
    (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * ((r : ℂ) * (m : ℂ) + (c : ℂ)) ^ 2 +
      2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (m : ℂ))) =
    (((Real.sqrt t * r)⁻¹ : ℝ) : ℂ) *
      ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / (t : ℂ) * (((k : ℂ) - (α : ℂ)) / (r : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (((k : ℂ) - (α : ℂ)) / (r : ℂ)) * (c : ℂ)) := by
  let a : ℂ := ((t * r ^ 2 : ℝ) : ℂ)
  let b : ℂ := ((-(t * r * c) : ℝ) : ℂ) + Complex.I * (α : ℂ)
  have ha : 0 < a.re := by simp only [a, Complex.ofReal_re]; positivity
  have hq := Complex.tsum_exp_neg_quadratic ha b
  have hpow : a ^ (1 / 2 : ℂ) = ((Real.sqrt t * r : ℝ) : ℂ) := by
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h12, ← Complex.ofReal_cpow (by positivity : 0 ≤ t * r ^ 2)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul ht.le, Real.sqrt_sq hr.le]
  have hinv : (1 : ℂ) / a ^ (1 / 2 : ℂ) = (((Real.sqrt t * r)⁻¹ : ℝ) : ℂ) := by
    rw [hpow, one_div, Complex.ofReal_inv]
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  calc (∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * ((r : ℂ) * (m : ℂ) + (c : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (m : ℂ)))
      = ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (c : ℂ) ^ 2) *
          Complex.exp (-(Real.pi : ℂ) * a * (m : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (m : ℂ)) := by
        refine tsum_congr fun m => ?_
        rw [← Complex.exp_add]; congr 1; simp only [a, b]; push_cast; ring
    _ = Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (c : ℂ) ^ 2) *
          ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * a * (m : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (m : ℂ)) :=
        tsum_mul_left
    _ = Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (c : ℂ) ^ 2) *
          ((((Real.sqrt t * r)⁻¹ : ℝ) : ℂ) *
            ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * b) ^ 2)) := by
        rw [hq, hinv]
    _ = (((Real.sqrt t * r)⁻¹ : ℝ) : ℂ) *
          ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * (c : ℂ) ^ 2) *
            Complex.exp (-(Real.pi : ℂ) / a * ((k : ℂ) + Complex.I * b) ^ 2) := by
        rw [mul_left_comm, ← tsum_mul_left]
    _ = (((Real.sqrt t * r)⁻¹ : ℝ) : ℂ) *
          ∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) / (t : ℂ) * (((k : ℂ) - (α : ℂ)) / (r : ℂ)) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (((k : ℂ) - (α : ℂ)) / (r : ℂ)) * (c : ℂ)) := by
        congr 1; refine tsum_congr fun k => ?_
        rw [← Complex.exp_add]; congr 1; simp only [a, b]; push_cast
        have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
        have hI4 : Complex.I ^ 4 = 1 := by
          rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; ring
        field_simp [htC, hrC]; ring_nf; rw [hI3, hI4, Complex.I_sq]; ring

private lemma dualPoint_upper_tri {R : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : R 1 0 = 0) (h20 : R 2 0 = 0) (h21 : R 2 1 = 0)
    (h00 : 0 < R 0 0) (h11 : 0 < R 1 1) (h22 : 0 < R 2 2) (k : Fin 3 → ℤ) :
    let u0 := (k 0 : ℝ) / R 0 0
    let u1 := ((k 1 : ℝ) - R 0 1 * u0) / R 1 1
    let u2 := ((k 2 : ℝ) - R 0 2 * u0 - R 1 2 * u1) / R 2 2
    dualPoint R k = ![u0, u1, u2] := by
  intro u0 u1 u2
  have hRdet : R.det ≠ 0 := by rw [upper_tri_det R h10 h20 h21]; positivity
  have hRt : R.transpose.mulVec ![u0, u1, u2] = fun i => (k i : ℝ) := by
    ext i
    match i with
    | 0 =>
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        h10, h20, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, u0]
      field_simp [h00.ne']; ring
    | 1 =>
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        h21, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, u1]
      field_simp [h11.ne']; ring
    | 2 =>
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, u2]
      field_simp [h22.ne']; ring
  unfold dualPoint
  rw [← hRt, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, mul_inv_of_det_ne_zero hRdet,
    Matrix.transpose_one, Matrix.one_mulVec]

private lemma tsum_comm_of_prod {α β : Type*} {f : α → β → ℂ}
    (hf : Summable (fun p : α × β => f p.1 p.2)) :
    (∑' a, ∑' b, f a b) = ∑' b, ∑' a, f a b :=
  (Summable.tsum_comm' (f := f) hf
    (fun a => (hf.comp_injective (Prod.mk_right_injective a)).congr fun _ => rfl)
    (fun b => (hf.comp_injective (Prod.mk_left_injective b)).congr fun _ => rfl)).symm

private lemma tsum_prod_of_summable {α β : Type*} {f : α → β → ℂ}
    (hf : Summable (fun p : α × β => f p.1 p.2)) :
    (∑' p : α × β, f p.1 p.2) = ∑' a, ∑' b, f a b :=
  hf.tsum_prod' fun a => (hf.comp_injective (Prod.mk_right_injective a)).congr fun _ => rfl

private lemma norm_cexp_re_add_I_mul (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) + Complex.I * (b : ℂ))‖ = Real.exp a := by
  rw [Complex.norm_exp]
  simp

private lemma re_cexp_re_add_I_mul (a b : ℝ) :
    (Complex.exp ((a : ℂ) + Complex.I * (b : ℂ))).re = Real.exp a * Real.cos b := by
  rw [Complex.exp_re]
  simp

private noncomputable def pE0 (R : Matrix (Fin 3) (Fin 3) ℝ) (y : Vec3) (m0 m1 m2 : ℤ) : ℝ :=
  R 0 0 * m0 + (R 0 1 * m1 + R 0 2 * m2 + y 0)

private noncomputable def pE1 (R : Matrix (Fin 3) (Fin 3) ℝ) (y : Vec3) (m1 m2 : ℤ) : ℝ :=
  R 1 1 * m1 + (R 1 2 * m2 + y 1)

private noncomputable def pE2 (R : Matrix (Fin 3) (Fin 3) ℝ) (y : Vec3) (m2 : ℤ) : ℝ :=
  R 2 2 * m2 + y 2

private noncomputable def pU0 (R : Matrix (Fin 3) (Fin 3) ℝ) (k0 : ℤ) : ℝ :=
  (k0 : ℝ) / R 0 0

private noncomputable def pU1 (R : Matrix (Fin 3) (Fin 3) ℝ) (k0 k1 : ℤ) : ℝ :=
  ((k1 : ℝ) - R 0 1 * pU0 R k0) / R 1 1

private noncomputable def pU2 (R : Matrix (Fin 3) (Fin 3) ℝ) (k0 k1 k2 : ℤ) : ℝ :=
  ((k2 : ℝ) - R 0 2 * pU0 R k0 - R 1 2 * pU1 R k0 k1) / R 2 2

private noncomputable def pF (R : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (y : Vec3) (m0 m1 m2 : ℤ) : ℂ :=
  Complex.exp (((-Real.pi * t * (pE0 R y m0 m1 m2 ^ 2 + pE1 R y m1 m2 ^ 2 + pE2 R y m2 ^ 2) : ℝ) : ℂ) +
    Complex.I * ((0 : ℝ) : ℂ))

private noncomputable def pG (R : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (y : Vec3) (k0 m1 m2 : ℤ) : ℂ :=
  Complex.exp (((-(Real.pi / t) * pU0 R k0 ^ 2 - Real.pi * t * (pE1 R y m1 m2 ^ 2 + pE2 R y m2 ^ 2) : ℝ) : ℂ) +
    Complex.I * ((2 * Real.pi * pU0 R k0 * (R 0 1 * m1 + R 0 2 * m2 + y 0) : ℝ) : ℂ))

private noncomputable def pH (R : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (y : Vec3) (k0 k1 m2 : ℤ) : ℂ :=
  Complex.exp (((-(Real.pi / t) * (pU0 R k0 ^ 2 + pU1 R k0 k1 ^ 2) - Real.pi * t * pE2 R y m2 ^ 2 : ℝ) : ℂ) +
    Complex.I * ((2 * Real.pi * (pU0 R k0 * y 0 + pU1 R k0 k1 * y 1 +
      (R 0 2 * pU0 R k0 + R 1 2 * pU1 R k0 k1) * m2) : ℝ) : ℂ))

private noncomputable def pK (R : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (y : Vec3) (k0 k1 k2 : ℤ) : ℂ :=
  Complex.exp (((-(Real.pi / t) * (pU0 R k0 ^ 2 + pU1 R k0 k1 ^ 2 + pU2 R k0 k1 k2 ^ 2) : ℝ) : ℂ) +
    Complex.I * ((2 * Real.pi * (pU0 R k0 * y 0 + pU1 R k0 k1 * y 1 + pU2 R k0 k1 k2 * y 2) : ℝ) : ℂ))

private lemma pG_norm (R : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (y : Vec3) (k0 m1 m2 : ℤ) :
    ‖pG R t y k0 m1 m2‖ =
      Real.exp (-(Real.pi / t) * pU0 R k0 ^ 2) *
        Real.exp (-Real.pi * t * pE1 R y m1 m2 ^ 2) *
        Real.exp (-Real.pi * t * pE2 R y m2 ^ 2) := by
  unfold pG
  rw [norm_cexp_re_add_I_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

private lemma pH_norm (R : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (y : Vec3) (k0 k1 m2 : ℤ) :
    ‖pH R t y k0 k1 m2‖ =
      Real.exp (-(Real.pi / t) * (pU0 R k0 ^ 2 + pU1 R k0 k1 ^ 2)) *
        Real.exp (-Real.pi * t * pE2 R y m2 ^ 2) := by
  unfold pH
  rw [norm_cexp_re_add_I_mul, ← Real.exp_add]
  congr 1; ring

private lemma poisson_ut_step1 {R : Matrix (Fin 3) (Fin 3) ℝ} (h00 : 0 < R 0 0)
    {t : ℝ} (ht : 0 < t) (y : Vec3) (m1 m2 : ℤ) :
    (∑' m0 : ℤ, pF R t y m0 m1 m2) =
      (((Real.sqrt t * R 0 0)⁻¹ : ℝ) : ℂ) * ∑' k0 : ℤ, pG R t y k0 m1 m2 := by
  have hp := poisson_1d_complex ht h00 (R 0 1 * m1 + R 0 2 * m2 + y 0) 0
  let pref : ℂ := Complex.exp (-(Real.pi : ℂ) * (t : ℂ) * ((pE1 R y m1 m2 : ℂ) ^ 2 + (pE2 R y m2 : ℂ) ^ 2))
  calc (∑' m0 : ℤ, pF R t y m0 m1 m2)
      = ∑' m0 : ℤ, pref * Complex.exp (-(Real.pi : ℂ) * (t : ℂ) *
          ((R 0 0 : ℂ) * (m0 : ℂ) + ((R 0 1 * m1 + R 0 2 * m2 + y 0 : ℝ) : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * (m0 : ℂ)) := by
        refine tsum_congr fun m0 => ?_
        rw [← Complex.exp_add]; unfold pF pE0; congr 1; push_cast; ring
    _ = pref * ∑' m0 : ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) *
          ((R 0 0 : ℂ) * (m0 : ℂ) + ((R 0 1 * m1 + R 0 2 * m2 + y 0 : ℝ) : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ) * (m0 : ℂ)) := tsum_mul_left
    _ = pref * ((((Real.sqrt t * R 0 0)⁻¹ : ℝ) : ℂ) *
          ∑' k0 : ℤ, Complex.exp (-(Real.pi : ℂ) / (t : ℂ) * (((k0 : ℂ) - ((0 : ℝ) : ℂ)) / (R 0 0 : ℂ)) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (((k0 : ℂ) - ((0 : ℝ) : ℂ)) / (R 0 0 : ℂ)) *
              ((R 0 1 * m1 + R 0 2 * m2 + y 0 : ℝ) : ℂ))) := by rw [hp]
    _ = (((Real.sqrt t * R 0 0)⁻¹ : ℝ) : ℂ) *
          ∑' k0 : ℤ, pref * Complex.exp (-(Real.pi : ℂ) / (t : ℂ) * (((k0 : ℂ) - ((0 : ℝ) : ℂ)) / (R 0 0 : ℂ)) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (((k0 : ℂ) - ((0 : ℝ) : ℂ)) / (R 0 0 : ℂ)) *
              ((R 0 1 * m1 + R 0 2 * m2 + y 0 : ℝ) : ℂ)) := by rw [mul_left_comm, ← tsum_mul_left]
    _ = (((Real.sqrt t * R 0 0)⁻¹ : ℝ) : ℂ) * ∑' k0 : ℤ, pG R t y k0 m1 m2 := by
        congr 1; refine tsum_congr fun k0 => ?_
        rw [← Complex.exp_add]; unfold pG pU0; congr 1; push_cast; ring

private lemma poisson_ut_swap1 {R : Matrix (Fin 3) (Fin 3) ℝ} (h00 : 0 < R 0 0) (h11 : 0 < R 1 1)
    {t : ℝ} (ht : 0 < t) (y : Vec3) (m2 : ℤ) :
    (∑' m1 : ℤ, ∑' k0 : ℤ, pG R t y k0 m1 m2) = ∑' k0 : ℤ, ∑' m1 : ℤ, pG R t y k0 m1 m2 := by
  have hsum_k0 : Summable (fun k0 : ℤ => Real.exp (-(Real.pi / t) * pU0 R k0 ^ 2)) := by
    convert summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi / t / (R 0 0) ^ 2) using 1
    ext k0; congr 1; unfold pU0; ring
  have hsum_m1 : Summable (fun m1 : ℤ => Real.exp (-Real.pi * t * pE1 R y m1 m2 ^ 2)) := by
    simpa only [pE1, neg_mul] using summable_exp_neg_shift_sq (mul_pos Real.pi_pos ht) h11 (R 1 2 * m2 + y 1)
  have hprod : Summable (fun p : ℤ × ℤ => pG R t y p.2 p.1 m2) := by
    have hreal := (summable_mul_prod_nonneg hsum_m1 hsum_k0
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_right
      (Real.exp (-Real.pi * t * pE2 R y m2 ^ 2))
    have hEq : (fun p : ℤ × ℤ => ‖pG R t y p.2 p.1 m2‖) =
        fun p => Real.exp (-Real.pi * t * pE1 R y p.1 m2 ^ 2) *
          Real.exp (-(Real.pi / t) * pU0 R p.2 ^ 2) * Real.exp (-Real.pi * t * pE2 R y m2 ^ 2) :=
      funext fun p => by rw [pG_norm]; ring
    exact Summable.of_norm (hEq ▸ hreal)
  exact tsum_comm_of_prod (f := fun m1 k0 => pG R t y k0 m1 m2) hprod

private lemma poisson_ut_step2 {R : Matrix (Fin 3) (Fin 3) ℝ} (h11 : 0 < R 1 1)
    {t : ℝ} (ht : 0 < t) (y : Vec3) (k0 m2 : ℤ) :
    (∑' m1 : ℤ, pG R t y k0 m1 m2) =
      (((Real.sqrt t * R 1 1)⁻¹ : ℝ) : ℂ) * ∑' k1 : ℤ, pH R t y k0 k1 m2 := by
  have hp := poisson_1d_complex ht h11 (R 1 2 * m2 + y 1) (R 0 1 * pU0 R k0)
  let pref : ℂ := Complex.exp (-(Real.pi : ℂ) / (t : ℂ) * (pU0 R k0 : ℂ) ^ 2 +
    2 * (Real.pi : ℂ) * Complex.I * (pU0 R k0 : ℂ) * ((R 0 2 : ℂ) * (m2 : ℂ) + (y 0 : ℂ)) -
    (Real.pi : ℂ) * (t : ℂ) * (pE2 R y m2 : ℂ) ^ 2)
  calc (∑' m1 : ℤ, pG R t y k0 m1 m2)
      = ∑' m1 : ℤ, pref * Complex.exp (-(Real.pi : ℂ) * (t : ℂ) *
          ((R 1 1 : ℂ) * (m1 : ℂ) + ((R 1 2 * m2 + y 1 : ℝ) : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((R 0 1 * pU0 R k0 : ℝ) : ℂ) * (m1 : ℂ)) := by
        refine tsum_congr fun m1 => ?_
        rw [← Complex.exp_add]; unfold pG pE1; congr 1; push_cast; ring
    _ = pref * ∑' m1 : ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) *
          ((R 1 1 : ℂ) * (m1 : ℂ) + ((R 1 2 * m2 + y 1 : ℝ) : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((R 0 1 * pU0 R k0 : ℝ) : ℂ) * (m1 : ℂ)) := tsum_mul_left
    _ = pref * ((((Real.sqrt t * R 1 1)⁻¹ : ℝ) : ℂ) *
          ∑' k1 : ℤ, Complex.exp (-(Real.pi : ℂ) / (t : ℂ) *
            (((k1 : ℂ) - ((R 0 1 * pU0 R k0 : ℝ) : ℂ)) / (R 1 1 : ℂ)) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              (((k1 : ℂ) - ((R 0 1 * pU0 R k0 : ℝ) : ℂ)) / (R 1 1 : ℂ)) *
              ((R 1 2 * m2 + y 1 : ℝ) : ℂ))) := by rw [hp]
    _ = (((Real.sqrt t * R 1 1)⁻¹ : ℝ) : ℂ) *
          ∑' k1 : ℤ, pref * Complex.exp (-(Real.pi : ℂ) / (t : ℂ) *
            (((k1 : ℂ) - ((R 0 1 * pU0 R k0 : ℝ) : ℂ)) / (R 1 1 : ℂ)) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              (((k1 : ℂ) - ((R 0 1 * pU0 R k0 : ℝ) : ℂ)) / (R 1 1 : ℂ)) *
              ((R 1 2 * m2 + y 1 : ℝ) : ℂ)) := by rw [mul_left_comm, ← tsum_mul_left]
    _ = (((Real.sqrt t * R 1 1)⁻¹ : ℝ) : ℂ) * ∑' k1 : ℤ, pH R t y k0 k1 m2 := by
        congr 1; refine tsum_congr fun k1 => ?_
        rw [← Complex.exp_add]; unfold pH pU1; congr 1; push_cast; ring

private lemma poisson_ut_swap2 {R : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : 0 < R 0 0) (h11 : 0 < R 1 1) (h22 : 0 < R 2 2)
    {t : ℝ} (ht : 0 < t) (y : Vec3) :
    (∑' m2 : ℤ, ∑' k0 : ℤ, ∑' k1 : ℤ, pH R t y k0 k1 m2) =
      ∑' k0 : ℤ, ∑' k1 : ℤ, ∑' m2 : ℤ, pH R t y k0 k1 m2 := by
  have hsum_k01 : Summable (fun p : ℤ × ℤ =>
      Real.exp (-(Real.pi / t) * (pU0 R p.1 ^ 2 + pU1 R p.1 p.2 ^ 2))) := by
    let M : ℝ := 1 + (R 0 0) ^ 2 + (R 0 1) ^ 2 + (R 1 1) ^ 2
    have hM : 0 < M := by positivity
    let c2 : ℝ := (2 * M)⁻¹
    have hc2 : 0 < c2 := by positivity
    have hcoerc2 : ∀ k0 k1 : ℤ, c2 * ((k0 : ℝ) ^ 2 + (k1 : ℝ) ^ 2) ≤ pU0 R k0 ^ 2 + pU1 R k0 k1 ^ 2 := by
      intro k0 k1
      rw [show c2 = (2 * M)⁻¹ from rfl, inv_mul_le_iff₀ (by positivity)]
      have hk0 : (k0 : ℝ) = R 0 0 * pU0 R k0 := by simp [pU0, mul_div_cancel₀ _ h00.ne']
      have hk1 : (k1 : ℝ) = R 0 1 * pU0 R k0 + R 1 1 * pU1 R k0 k1 := by
        simp [pU1, mul_div_cancel₀ _ h11.ne']
      have h1 : (k0 : ℝ) ^ 2 ≤ (R 0 0) ^ 2 * pU0 R k0 ^ 2 := by rw [hk0]; ring_nf; exact le_rfl
      have h2 : (k1 : ℝ) ^ 2 ≤ 2 * (R 0 1) ^ 2 * pU0 R k0 ^ 2 + 2 * (R 1 1) ^ 2 * pU1 R k0 k1 ^ 2 := by
        rw [hk1]; nlinarith [sq_nonneg (R 0 1 * pU0 R k0 - R 1 1 * pU1 R k0 k1)]
      nlinarith [sq_nonneg (pU0 R k0), sq_nonneg (pU1 R k0 k1), sq_nonneg (R 0 0),
        sq_nonneg (R 0 1), sq_nonneg (R 1 1)]
    have h1d := summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi / t * c2)
    have h2d := summable_mul_prod_nonneg h1d h1d (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_) h2d
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := hcoerc2 p.1 p.2
    have hpt : 0 < Real.pi / t := div_pos Real.pi_pos ht
    nlinarith
  have hsum_m2 : Summable (fun m2 : ℤ => Real.exp (-Real.pi * t * pE2 R y m2 ^ 2)) := by
    simpa only [pE2, neg_mul] using summable_exp_neg_shift_sq (mul_pos Real.pi_pos ht) h22 (y 2)
  have hH_prod : Summable (fun q : ℤ × (ℤ × ℤ) => pH R t y q.2.1 q.2.2 q.1) := by
    have hreal : Summable (fun q : ℤ × (ℤ × ℤ) =>
        Real.exp (-Real.pi * t * pE2 R y q.1 ^ 2) *
          Real.exp (-(Real.pi / t) * (pU0 R q.2.1 ^ 2 + pU1 R q.2.1 q.2.2 ^ 2))) :=
      @summable_mul_prod_nonneg ℤ (ℤ × ℤ) _ _
        (fun m2 => Real.exp (-Real.pi * t * pE2 R y m2 ^ 2))
        (fun p => Real.exp (-(Real.pi / t) * (pU0 R p.1 ^ 2 + pU1 R p.1 p.2 ^ 2)))
        hsum_m2 hsum_k01 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    have hEq : (fun q : ℤ × (ℤ × ℤ) => ‖pH R t y q.2.1 q.2.2 q.1‖) =
        fun q => Real.exp (-Real.pi * t * pE2 R y q.1 ^ 2) *
          Real.exp (-(Real.pi / t) * (pU0 R q.2.1 ^ 2 + pU1 R q.2.1 q.2.2 ^ 2)) :=
      funext fun q => by rw [pH_norm]; ring
    exact Summable.of_norm (hEq ▸ hreal)
  have h_inner_m2 : ∀ m2 : ℤ,
      (∑' k0 : ℤ, ∑' k1 : ℤ, pH R t y k0 k1 m2) = ∑' p : ℤ × ℤ, pH R t y p.1 p.2 m2 := by
    intro m2
    have h1 : Summable (fun p : ℤ × ℤ => pH R t y p.1 p.2 m2) :=
      (hH_prod.comp_injective (Prod.mk_right_injective m2)).congr fun _ => rfl
    exact (tsum_prod_of_summable (f := fun k0 k1 => pH R t y k0 k1 m2) h1).symm
  simp_rw [h_inner_m2]
  rw [tsum_comm_of_prod (f := fun m2 (p : ℤ × ℤ) => pH R t y p.1 p.2 m2) hH_prod]
  have hsum_outer : Summable (fun p : ℤ × ℤ => ∑' m2 : ℤ, pH R t y p.1 p.2 m2) := by
    have hnorm : ∀ p : ℤ × ℤ, ‖∑' m2 : ℤ, pH R t y p.1 p.2 m2‖ ≤
        Real.exp (-(Real.pi / t) * (pU0 R p.1 ^ 2 + pU1 R p.1 p.2 ^ 2)) *
          ∑' m2 : ℤ, Real.exp (-Real.pi * t * pE2 R y m2 ^ 2) := by
      intro p
      have hp_sum : Summable (fun m2 : ℤ => pH R t y p.1 p.2 m2) :=
        (hH_prod.comp_injective (Prod.mk_left_injective p)).congr fun _ => rfl
      calc ‖∑' m2 : ℤ, pH R t y p.1 p.2 m2‖
          ≤ ∑' m2 : ℤ, ‖pH R t y p.1 p.2 m2‖ := norm_tsum_le_tsum_norm hp_sum.norm
        _ = ∑' m2 : ℤ, Real.exp (-(Real.pi / t) * (pU0 R p.1 ^ 2 + pU1 R p.1 p.2 ^ 2)) *
              Real.exp (-Real.pi * t * pE2 R y m2 ^ 2) := by
            congr 1; ext m2; exact pH_norm R t y p.1 p.2 m2
        _ = _ := tsum_mul_left
    exact Summable.of_norm_bounded (hsum_k01.mul_right _) hnorm
  exact tsum_prod_of_summable (f := fun k0 k1 => ∑' m2 : ℤ, pH R t y k0 k1 m2) hsum_outer

private lemma poisson_ut_step3 {R : Matrix (Fin 3) (Fin 3) ℝ} (h22 : 0 < R 2 2)
    {t : ℝ} (ht : 0 < t) (y : Vec3) (k0 k1 : ℤ) :
    (∑' m2 : ℤ, pH R t y k0 k1 m2) =
      (((Real.sqrt t * R 2 2)⁻¹ : ℝ) : ℂ) * ∑' k2 : ℤ, pK R t y k0 k1 k2 := by
  have hp := poisson_1d_complex ht h22 (y 2) (R 0 2 * pU0 R k0 + R 1 2 * pU1 R k0 k1)
  let pref : ℂ := Complex.exp (-(Real.pi : ℂ) / (t : ℂ) * ((pU0 R k0 : ℂ) ^ 2 + (pU1 R k0 k1 : ℂ) ^ 2) +
    2 * (Real.pi : ℂ) * Complex.I * ((pU0 R k0 : ℂ) * (y 0 : ℂ) + (pU1 R k0 k1 : ℂ) * (y 1 : ℂ)))
  calc (∑' m2 : ℤ, pH R t y k0 k1 m2)
      = ∑' m2 : ℤ, pref * Complex.exp (-(Real.pi : ℂ) * (t : ℂ) *
          ((R 2 2 : ℂ) * (m2 : ℂ) + (y 2 : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((R 0 2 * pU0 R k0 + R 1 2 * pU1 R k0 k1 : ℝ) : ℂ) * (m2 : ℂ)) := by
        refine tsum_congr fun m2 => ?_
        rw [← Complex.exp_add]; unfold pH pE2; congr 1; push_cast; ring
    _ = pref * ∑' m2 : ℤ, Complex.exp (-(Real.pi : ℂ) * (t : ℂ) *
          ((R 2 2 : ℂ) * (m2 : ℂ) + (y 2 : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * ((R 0 2 * pU0 R k0 + R 1 2 * pU1 R k0 k1 : ℝ) : ℂ) * (m2 : ℂ)) := tsum_mul_left
    _ = pref * ((((Real.sqrt t * R 2 2)⁻¹ : ℝ) : ℂ) *
          ∑' k2 : ℤ, Complex.exp (-(Real.pi : ℂ) / (t : ℂ) *
            (((k2 : ℂ) - ((R 0 2 * pU0 R k0 + R 1 2 * pU1 R k0 k1 : ℝ) : ℂ)) / (R 2 2 : ℂ)) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              (((k2 : ℂ) - ((R 0 2 * pU0 R k0 + R 1 2 * pU1 R k0 k1 : ℝ) : ℂ)) / (R 2 2 : ℂ)) * (y 2 : ℂ))) := by rw [hp]
    _ = (((Real.sqrt t * R 2 2)⁻¹ : ℝ) : ℂ) *
          ∑' k2 : ℤ, pref * Complex.exp (-(Real.pi : ℂ) / (t : ℂ) *
            (((k2 : ℂ) - ((R 0 2 * pU0 R k0 + R 1 2 * pU1 R k0 k1 : ℝ) : ℂ)) / (R 2 2 : ℂ)) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I *
              (((k2 : ℂ) - ((R 0 2 * pU0 R k0 + R 1 2 * pU1 R k0 k1 : ℝ) : ℂ)) / (R 2 2 : ℂ)) * (y 2 : ℂ)) := by
        rw [mul_left_comm, ← tsum_mul_left]
    _ = (((Real.sqrt t * R 2 2)⁻¹ : ℝ) : ℂ) * ∑' k2 : ℤ, pK R t y k0 k1 k2 := by
        congr 1; refine tsum_congr fun k2 => ?_
        rw [← Complex.exp_add]; unfold pK pU2; congr 1; push_cast; ring

private lemma poisson_sum_upper_tri {R : Matrix (Fin 3) (Fin 3) ℝ}
    (h10 : R 1 0 = 0) (h20 : R 2 0 = 0) (h21 : R 2 1 = 0)
    (h00 : 0 < R 0 0) (h11 : 0 < R 1 1) (h22 : 0 < R 2 2)
    {t : ℝ} (ht : 0 < t) (y : Vec3) :
    (∑' m : Fin 3 → ℤ, Real.exp (-Real.pi * t * normSq (y + latticePoint R m))) =
      (1 / (R.det * t ^ ((3 : ℝ) / 2))) *
        ∑' k : Fin 3 → ℤ,
          Real.exp (-(Real.pi / t) * normSq (dualPoint R k)) *
            Real.cos (2 * Real.pi * dot (dualPoint R k) y) := by
  have hRdet_eq : R.det = R 0 0 * R 1 1 * R 2 2 := upper_tri_det R h10 h20 h21
  have hRdet : R.det ≠ 0 := by rw [hRdet_eq]; positivity
  have hnorm_m : ∀ m : Fin 3 → ℤ,
      normSq (y + latticePoint R m) =
        pE0 R y (m 0) (m 1) (m 2) ^ 2 + pE1 R y (m 1) (m 2) ^ 2 + pE2 R y (m 2) ^ 2 := by
    intro m
    simp only [normSq_eq_sum, Pi.add_apply, latticePoint, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, h10, h20, h21, pE0, pE1, pE2]
    ring
  have hdual_k : ∀ k : Fin 3 → ℤ, dualPoint R k = ![pU0 R (k 0), pU1 R (k 0) (k 1), pU2 R (k 0) (k 1) (k 2)] :=
    dualPoint_upper_tri h10 h20 h21 h00 h11 h22
  have hF_sum : Summable (fun m : Fin 3 → ℤ => pF R t y (m 0) (m 1) (m 2)) := by
    have hEq : (fun m : Fin 3 → ℤ => ‖pF R t y (m 0) (m 1) (m 2)‖) =
        fun m => Real.exp (-Real.pi * t * normSq (y + latticePoint R m)) :=
      funext fun m => by unfold pF; rw [norm_cexp_re_add_I_mul, hnorm_m m]
    exact Summable.of_norm (hEq ▸ summable_exp_neg_lattice_shift hRdet y ht)
  have hK_sum : Summable (fun k : Fin 3 → ℤ => pK R t y (k 0) (k 1) (k 2)) := by
    obtain ⟨c, hc, hcoerc⟩ := dualPoint_coercive hRdet
    refine Summable.of_norm_bounded (summable_exp_neg_quad_fin3 (by positivity : 0 < Real.pi / t * c)) fun k => ?_
    unfold pK
    rw [norm_cexp_re_add_I_mul]
    apply Real.exp_le_exp.mpr
    have hns : pU0 R (k 0) ^ 2 + pU1 R (k 0) (k 1) ^ 2 + pU2 R (k 0) (k 1) (k 2) ^ 2 = normSq (dualPoint R k) := by
      rw [hdual_k k, normSq_eq_sum]; simp
    rw [hns]
    have := hcoerc k
    have hpt : 0 < Real.pi / t := div_pos Real.pi_pos ht
    nlinarith
  have hF_iter : (∑' m : Fin 3 → ℤ, pF R t y (m 0) (m 1) (m 2)) =
      ∑' m2 : ℤ, ∑' m1 : ℤ, ∑' m0 : ℤ, pF R t y m0 m1 m2 := by
    let e : (Fin 3 → ℤ) ≃ ℤ × (ℤ × ℤ) :=
      { toFun := fun m => (m 2, (m 1, m 0))
        invFun := fun p => ![p.2.2, p.2.1, p.1]
        left_inv := fun m => by ext i; fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    rw [← e.symm.tsum_eq]
    have h1 : Summable (fun p : ℤ × (ℤ × ℤ) => pF R t y p.2.2 p.2.1 p.1) :=
      (hF_sum.comp_injective e.symm.injective).congr fun _ => rfl
    have hEq1 : (∑' p : ℤ × (ℤ × ℤ), pF R t y (e.symm p 0) (e.symm p 1) (e.symm p 2)) =
        ∑' p : ℤ × (ℤ × ℤ), pF R t y p.2.2 p.2.1 p.1 :=
      tsum_congr fun _ => rfl
    rw [hEq1, tsum_prod_of_summable (f := fun m2 (q : ℤ × ℤ) => pF R t y q.2 q.1 m2) h1]
    refine tsum_congr fun m2 => ?_
    have h2 : Summable (fun p : ℤ × ℤ => pF R t y p.2 p.1 m2) :=
      (h1.comp_injective (Prod.mk_right_injective m2)).congr fun _ => rfl
    exact tsum_prod_of_summable (f := fun m1 m0 => pF R t y m0 m1 m2) h2
  have hK_iter : (∑' k : Fin 3 → ℤ, pK R t y (k 0) (k 1) (k 2)) =
      ∑' k0 : ℤ, ∑' k1 : ℤ, ∑' k2 : ℤ, pK R t y k0 k1 k2 := by
    rw [← equiv_fin3_int.symm.tsum_eq]
    have h1 : Summable (fun p : ℤ × (ℤ × ℤ) => pK R t y p.1 p.2.1 p.2.2) :=
      (hK_sum.comp_injective equiv_fin3_int.symm.injective).congr fun p => by
        have h0 : equiv_fin3_int.symm p 0 = p.1 := rfl
        have h1' : equiv_fin3_int.symm p 1 = p.2.1 := rfl
        have h2' : equiv_fin3_int.symm p 2 = p.2.2 := rfl
        simp [h0, h1', h2']
    have hEq1 : (∑' p : ℤ × (ℤ × ℤ), pK R t y (equiv_fin3_int.symm p 0) (equiv_fin3_int.symm p 1) (equiv_fin3_int.symm p 2)) =
        ∑' p : ℤ × (ℤ × ℤ), pK R t y p.1 p.2.1 p.2.2 :=
      tsum_congr fun p => rfl
    rw [hEq1, tsum_prod_of_summable (f := fun k0 (q : ℤ × ℤ) => pK R t y k0 q.1 q.2) h1]
    refine tsum_congr fun k0 => ?_
    have h2 : Summable (fun p : ℤ × ℤ => pK R t y k0 p.1 p.2) :=
      (h1.comp_injective (Prod.mk_right_injective k0)).congr fun _ => rfl
    exact tsum_prod_of_summable (f := fun k1 k2 => pK R t y k0 k1 k2) h2
  have hcomplex : (∑' m : Fin 3 → ℤ, pF R t y (m 0) (m 1) (m 2)) =
      (((1 / (R.det * t ^ ((3 : ℝ) / 2))) : ℝ) : ℂ) * ∑' k : Fin 3 → ℤ, pK R t y (k 0) (k 1) (k 2) := by
    rw [hF_iter, hK_iter]
    simp_rw [poisson_ut_step1 h00 ht y, tsum_mul_left, poisson_ut_swap1 h00 h11 ht y,
      poisson_ut_step2 h11 ht y, tsum_mul_left, poisson_ut_swap2 h00 h11 h22 ht y,
      poisson_ut_step3 h22 ht y, tsum_mul_left]
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [hRdet_eq]
    have ht32 : t ^ ((3 : ℝ) / 2) = Real.sqrt t * (Real.sqrt t * Real.sqrt t) := by
      have h1 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
      rw [h1, Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow,
        ← mul_assoc, Real.mul_self_sqrt ht.le]
    rw [ht32]
    field_simp [(Real.sqrt_pos.mpr ht).ne', h00.ne', h11.ne', h22.ne']
  have hre := congrArg Complex.re hcomplex
  rw [Complex.re_tsum hF_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_tsum hK_sum] at hre
  have hLHS_re : (∑' m : Fin 3 → ℤ, (pF R t y (m 0) (m 1) (m 2)).re) =
      ∑' m : Fin 3 → ℤ, Real.exp (-Real.pi * t * normSq (y + latticePoint R m)) := by
    refine tsum_congr fun m => ?_
    unfold pF; rw [re_cexp_re_add_I_mul, Real.cos_zero, mul_one, hnorm_m m]
  have hRHS_re : (∑' k : Fin 3 → ℤ, (pK R t y (k 0) (k 1) (k 2)).re) =
      ∑' k : Fin 3 → ℤ,
        Real.exp (-(Real.pi / t) * normSq (dualPoint R k)) *
          Real.cos (2 * Real.pi * dot (dualPoint R k) y) := by
    refine tsum_congr fun k => ?_
    unfold pK; rw [re_cexp_re_add_I_mul, hdual_k k, normSq_eq_sum]
    have hdot_k : dot ![pU0 R (k 0), pU1 R (k 0) (k 1), pU2 R (k 0) (k 1) (k 2)] y =
        pU0 R (k 0) * y 0 + pU1 R (k 0) (k 1) * y 1 + pU2 R (k 0) (k 1) (k 2) * y 2 := by
      simp [dot, Fin.sum_univ_three]
    rw [hdot_k]; simp
  rw [hLHS_re, hRHS_re] at hre
  exact hre

private lemma poisson_sum_3d {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    {t : ℝ} (ht : 0 < t) (x : Vec3) :
    (∑' m : Fin 3 → ℤ, Real.exp (-Real.pi * t * normSq (x + latticePoint B m))) =
      (1 / (|B.det| * t ^ ((3 : ℝ) / 2))) *
        ∑' k : Fin 3 → ℤ,
          Real.exp (-(Real.pi / t) * normSq (dualPoint B k)) *
            Real.cos (2 * Real.pi * dot (dualPoint B k) x) := by
  obtain ⟨Q, R, hQ, hQR, h10, h20, h21, h00, h11, h22⟩ := exists_qr hB
  have hRdet_pos : 0 < R.det := by rw [upper_tri_det R h10 h20 h21]; positivity
  have hRdet_ne : R.det ≠ 0 := hRdet_pos.ne'
  have hdet : |B.det| = R.det := by
    rw [hQR, Matrix.det_mul, abs_mul, orth_abs_det hQ, one_mul, abs_of_pos hRdet_pos]
  let y : Vec3 := Matrix.mulVec Q.transpose x
  have hxy : Matrix.mulVec Q y = x := by
    simp only [y, Matrix.mulVec_mulVec, orth_mul_transpose hQ, Matrix.one_mulVec]
  have hp := poisson_sum_upper_tri h10 h20 h21 h00 h11 h22 ht y
  rw [hdet]
  convert hp using 2
  · ext m
    rw [hQR, latticePoint_mul, ← hxy, ← Matrix.mulVec_add, normSq_orth hQ]
  · congr 1; ext k
    rw [hQR, dualPoint_orth_mul hQ hRdet_ne, normSq_orth hQ, ← hxy, dot_orth hQ]

-- ============================================================
-- Part 7: Ewald Scaling Invariance (eliminating density rho > 0)
-- ============================================================

private lemma ewaldDirect_smul {c : ℝ} (hc : 0 < c) (v : Vec3) :
    ewaldDirect (c • v) =
      c⁻¹ * ∫ s in Set.Ioi (c ^ 2), Real.exp (-Real.pi * s * normSq v) / Real.sqrt s := by
  unfold ewaldDirect
  have hfun : (fun t : ℝ => Real.exp (-Real.pi * t * normSq (c • v)) / Real.sqrt t) =
      fun t : ℝ => c * (Real.exp (-Real.pi * (c ^ 2 * t) * normSq v) / Real.sqrt (c ^ 2 * t)) := by
    ext t
    rw [normSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    have : -Real.pi * t * (c ^ 2 * normSq v) = -Real.pi * (c ^ 2 * t) * normSq v := by ring
    rw [this]
    field_simp [hc.ne']
  rw [hfun, integral_const_mul,
    MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ => Real.exp (-Real.pi * s * normSq v) / Real.sqrt s) 1 (sq_pos_of_pos hc)]
  simp only [smul_eq_mul, mul_one]
  rw [← mul_assoc]
  congr 1
  field_simp [hc.ne']

private lemma integrableOn_ewald_Ioi {a : ℝ} (ha : 0 < a) {v : Vec3} (hv : 0 < normSq v) :
    IntegrableOn (fun s : ℝ => Real.exp (-Real.pi * s * normSq v) / Real.sqrt s)
      (Set.Ioi a) volume := by
  have hdom : IntegrableOn (fun s : ℝ => (Real.sqrt a)⁻¹ * Real.exp (-(Real.pi * normSq v) * s))
      (Set.Ioi a) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (mul_pos Real.pi_pos hv)) a).const_mul _
  refine hdom.mono'
    ((((measurable_const.mul measurable_id).mul measurable_const).exp.div
      Real.continuous_sqrt.measurable).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg s))]
  have hsq : Real.sqrt a ≤ Real.sqrt s := Real.sqrt_le_sqrt (le_of_lt hs)
  have h1 : Real.exp (-Real.pi * s * normSq v) = Real.exp (-(Real.pi * normSq v) * s) := by
    congr 1; ring
  rw [h1, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr ha) hsq) (Real.exp_pos _).le

private lemma ewaldDirect_smul_sub_ge_one {c : ℝ} (hc : 1 ≤ c) {v : Vec3} (hv : 0 < normSq v) :
    c * ewaldDirect (c • v) - ewaldDirect v =
      -(∫ s in Set.Ioc (1 : ℝ) (c ^ 2), Real.exp (-Real.pi * s * normSq v) / Real.sqrt s) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have h1c2 : (1 : ℝ) ≤ c ^ 2 := by nlinarith
  rw [ewaldDirect_smul hc0, mul_inv_cancel_left₀ hc0.ne']
  unfold ewaldDirect
  have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 (c ^ 2) ∪ Set.Ioi (c ^ 2) := by
    ext s; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro h1; by_cases h2 : s ≤ c ^ 2; exact Or.inl ⟨h1, h2⟩; exact Or.inr (lt_of_not_ge h2)
    · rintro (⟨h1, _⟩ | h2); exact h1; linarith
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) (c ^ 2)) (Set.Ioi (c ^ 2)) :=
    Set.disjoint_left.mpr fun s hs1 hs2 => not_lt_of_ge hs1.2 hs2
  have hint_all := integrableOn_ewald_Ioi zero_lt_one hv
  have hint_ioc : IntegrableOn (fun s : ℝ => Real.exp (-Real.pi * s * normSq v) / Real.sqrt s)
      (Set.Ioc 1 (c ^ 2)) volume :=
    hint_all.mono_set (fun s hs => hs.1)
  have hint_ioi : IntegrableOn (fun s : ℝ => Real.exp (-Real.pi * s * normSq v) / Real.sqrt s)
      (Set.Ioi (c ^ 2)) volume :=
    integrableOn_ewald_Ioi (by positivity) hv
  have hsplit : (∫ s in Set.Ioi (1 : ℝ), Real.exp (-Real.pi * s * normSq v) / Real.sqrt s) =
      (∫ s in Set.Ioc 1 (c ^ 2), Real.exp (-Real.pi * s * normSq v) / Real.sqrt s) +
      (∫ s in Set.Ioi (c ^ 2), Real.exp (-Real.pi * s * normSq v) / Real.sqrt s) := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_ioc hint_ioi]
  linarith

private lemma dualPoint_smul {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    {c : ℝ} (hc : c ≠ 0) (m : Fin 3 → ℤ) :
    dualPoint (c • B) m = c⁻¹ • dualPoint B m := by
  have hinv : (c • B)⁻¹ = c⁻¹ • B⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      inv_mul_of_det_ne_zero hB]
  unfold dualPoint
  rw [hinv, Matrix.transpose_smul, Matrix.smul_mulVec]

private lemma det_smul_fin3 (c : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    (c • B).det = c ^ 3 * B.det := by
  rw [Matrix.det_smul, Fintype.card_fin]

-- Three elementary 1D integrals on Ioc 1 α (for 1 ≤ α)
private lemma integral_inv_sq_Ioc {α : ℝ} (hα : 1 ≤ α) :
    (∫ s in Set.Ioc (1 : ℝ) α, (s ^ 2)⁻¹) = 1 - α⁻¹ := by
  rw [← intervalIntegral.integral_of_le hα]
  have hderiv : ∀ s ∈ Set.uIcc (1 : ℝ) α, HasDerivAt (fun t : ℝ => (-1 : ℝ) * t⁻¹) ((s ^ 2)⁻¹) s := by
    intro s hs
    rw [Set.uIcc_of_le hα] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have h := (hasDerivAt_inv hs0).const_mul (-1 : ℝ)
    have hval : (-1 : ℝ) * (-(s ^ 2)⁻¹) = (s ^ 2)⁻¹ := by ring
    exact hval ▸ h
  have hint : IntervalIntegrable (fun s : ℝ => (s ^ 2)⁻¹) volume 1 α := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hα]
    exact ContinuousOn.inv₀ (continuousOn_pow 2) fun s hs => pow_ne_zero 2 (by linarith [hs.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_exp_neg_div_sq_Ioc {α d : ℝ} (hα : 1 ≤ α) (hd : 0 < d) :
    (∫ s in Set.Ioc (1 : ℝ) α, Real.exp (-d / s) / s ^ 2) =
      (Real.exp (-d / α) - Real.exp (-d)) / d := by
  rw [← intervalIntegral.integral_of_le hα]
  have hderiv : ∀ s ∈ Set.uIcc (1 : ℝ) α,
      HasDerivAt (fun t : ℝ => Real.exp (-d * t⁻¹) / d) (Real.exp (-d / s) / s ^ 2) s := by
    intro s hs
    rw [Set.uIcc_of_le hα] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have h1 : HasDerivAt (fun t : ℝ => -d * t⁻¹) (-d * (-(s ^ 2)⁻¹)) s :=
      (hasDerivAt_inv hs0).const_mul (-d)
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-d * t⁻¹) / d)
        (Real.exp (-d * s⁻¹) * (-d * (-(s ^ 2)⁻¹)) / d) s := h1.exp.div_const d
    have hval : Real.exp (-d * s⁻¹) * (-d * (-(s ^ 2)⁻¹)) / d = Real.exp (-d / s) / s ^ 2 := by
      rw [div_eq_mul_inv (-d) s]
      field_simp [hd.ne', hs0]
    exact hval ▸ h3
  have hint : IntervalIntegrable (fun s : ℝ => Real.exp (-d / s) / s ^ 2) volume 1 α := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hα]
    have hnz : ∀ s ∈ Set.Icc (1 : ℝ) α, s ≠ 0 := fun s hs => by linarith [hs.1]
    exact (Real.continuous_exp.comp_continuousOn (continuousOn_const.div continuousOn_id hnz)).div
      (continuousOn_pow 2) (fun s hs => pow_ne_zero 2 (hnz s hs))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [inv_one, mul_one, div_eq_mul_inv (-d) α]
  ring

private lemma integral_inv_sqrt_Ioc {α : ℝ} (hα : 1 ≤ α) :
    (∫ s in Set.Ioc (1 : ℝ) α, (Real.sqrt s)⁻¹) = 2 * Real.sqrt α - 2 := by
  rw [← intervalIntegral.integral_of_le hα]
  have hderiv : ∀ s ∈ Set.uIcc (1 : ℝ) α,
      HasDerivAt (fun t : ℝ => 2 * Real.sqrt t) ((Real.sqrt s)⁻¹) s := by
    intro s hs
    rw [Set.uIcc_of_le hα] at hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have h := (Real.hasDerivAt_sqrt hs0).const_mul 2
    have hval : 2 * (1 / (2 * Real.sqrt s)) = (Real.sqrt s)⁻¹ := by
      have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hs.1])).ne'
      field_simp [hsq]
    exact hval ▸ h
  have hint : IntervalIntegrable (fun s : ℝ => (Real.sqrt s)⁻¹) volume 1 α := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hα]
    exact ContinuousOn.inv₀ Real.continuous_sqrt.continuousOn
      fun s hs => (Real.sqrt_pos.mpr (by linarith [hs.1])).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.sqrt_one, mul_one]

-- Core Poisson-cutoff integral identity on Ioc 1 α (for 1 ≤ α)
private lemma ewald_cutoff_identity {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    (x : Vec3) {α : ℝ} (hα : 1 ≤ α) :
    (∑' m : Fin 3 → ℤ, ∫ s in Set.Ioc (1 : ℝ) α,
        Real.exp (-Real.pi * s * normSq (x + latticePoint B m)) / Real.sqrt s) =
      (1 / |B.det|) * (1 - α⁻¹) +
      (1 / (Real.pi * |B.det|)) *
        ∑' k : Fin 3 → ℤ,
          if k = 0 then 0
          else
            let v := dualPoint B k
            (Real.exp (-Real.pi * normSq v / α) - Real.exp (-Real.pi * normSq v)) / normSq v *
              Real.cos (2 * Real.pi * dot v x) := by
  have hVpos : 0 < |B.det| := abs_pos.mpr hB
  let μ := volume.restrict (Set.Ioc (1 : ℝ) α)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  -- Step 1: swap ∑' m and ∫ s on LHS using DCT with constant-in-s summable bound
  have hLHS_swap :
      (∑' m : Fin 3 → ℤ, ∫ s in Set.Ioc (1 : ℝ) α,
        Real.exp (-Real.pi * s * normSq (x + latticePoint B m)) / Real.sqrt s) =
      ∫ s in Set.Ioc (1 : ℝ) α,
        (∑' m : Fin 3 → ℤ, Real.exp (-Real.pi * s * normSq (x + latticePoint B m))) / Real.sqrt s := by
    let F : (Fin 3 → ℤ) → ℝ → ℝ := fun m s =>
      Real.exp (-Real.pi * s * normSq (x + latticePoint B m)) / Real.sqrt s
    let bd : (Fin 3 → ℤ) → ℝ → ℝ := fun m _ =>
      Real.exp (-Real.pi * 1 * normSq (x + latticePoint B m))
    have hbd_sum : Summable (fun m : Fin 3 → ℤ => Real.exp (-Real.pi * 1 * normSq (x + latticePoint B m))) :=
      summable_exp_neg_lattice_shift hB x zero_lt_one
    have hhs := MeasureTheory.hasSum_integral_of_dominated_convergence (μ := μ)
      (F := F) (f := fun s => (∑' m, Real.exp (-Real.pi * s * normSq (x + latticePoint B m))) / Real.sqrt s)
      bd
      (fun m => (((measurable_const.mul measurable_id).mul measurable_const).exp.div
        Real.continuous_sqrt.measurable).aestronglyMeasurable)
      (fun m => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg s))]
        have hsq : (1 : ℝ) ≤ Real.sqrt s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs.1.le
        calc Real.exp (-Real.pi * s * normSq (x + latticePoint B m)) / Real.sqrt s
            ≤ Real.exp (-Real.pi * s * normSq (x + latticePoint B m)) :=
              div_le_self (Real.exp_pos _).le hsq
          _ ≤ Real.exp (-Real.pi * 1 * normSq (x + latticePoint B m)) := by
              apply Real.exp_le_exp.mpr
              have hps : Real.pi * 1 ≤ Real.pi * s := by nlinarith [hs.1, Real.pi_pos]
              nlinarith [normSq_nonneg (x + latticePoint B m)])
      (Filter.Eventually.of_forall fun _ => hbd_sum)
      (by dsimp only [bd]; exact integrable_const _)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hsm := (summable_exp_neg_lattice_shift hB x (lt_trans zero_lt_one hs.1)).div_const (Real.sqrt s)
        simpa only [F, tsum_div_const] using hsm.hasSum)
    exact hhs.tsum_eq
  rw [hLHS_swap]
  -- Step 2: substitute 3D Poisson summation inside the integral
  have hpoiss_eq :
      (∫ s in Set.Ioc (1 : ℝ) α,
        (∑' m : Fin 3 → ℤ, Real.exp (-Real.pi * s * normSq (x + latticePoint B m))) / Real.sqrt s) =
      ∫ s in Set.Ioc (1 : ℝ) α,
        ∑' k : Fin 3 → ℤ,
          (1 / |B.det|) * (s ^ 2)⁻¹ *
            (Real.exp (-(Real.pi / s) * normSq (dualPoint B k)) *
              Real.cos (2 * Real.pi * dot (dualPoint B k) x)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hs0 : 0 < s := lt_trans zero_lt_one hs.1
    rw [poisson_sum_3d hB hs0 x, div_eq_mul_inv, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun k => ?_
    have hs2 : s ^ ((3 : ℝ) / 2) * Real.sqrt s = s ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs0]
      norm_num
    field_simp [hVpos.ne', (Real.rpow_pos_of_pos hs0 _).ne', (Real.sqrt_pos.mpr hs0).ne', hs0.ne']
    rw [← hs2]; ring
  rw [hpoiss_eq]
  -- Step 3: swap ∫ s and ∑' k using DCT with constant-in-s summable bound
  obtain ⟨c, hc, hcoerc⟩ := dualPoint_coercive hB
  let G : (Fin 3 → ℤ) → ℝ → ℝ := fun k s =>
    (1 / |B.det|) * (s ^ 2)⁻¹ *
      (Real.exp (-(Real.pi / s) * normSq (dualPoint B k)) *
        Real.cos (2 * Real.pi * dot (dualPoint B k) x))
  let bdG : (Fin 3 → ℤ) → ℝ → ℝ := fun k _ =>
    (1 / |B.det|) * Real.exp (-(Real.pi / α * c) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2))
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hbdG_sum : Summable (fun k : Fin 3 → ℤ =>
      (1 / |B.det|) * Real.exp (-(Real.pi / α * c) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2))) :=
    (summable_exp_neg_quad_fin3 (by positivity)).mul_left _
  have hG_sum : ∀ s ∈ Set.Ioc (1 : ℝ) α, Summable (fun k : Fin 3 → ℤ => G k s) := by
    intro s hs
    refine Summable.of_norm_bounded hbdG_sum fun k => ?_
    simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos one_pos hVpos),
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos (lt_trans zero_lt_one hs.1))),
      abs_of_pos (Real.exp_pos _)]
    have hinv_le : (s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [hs.1])
    have hcos : |Real.cos (2 * Real.pi * dot (dualPoint B k) x)| ≤ 1 := Real.abs_cos_le_one _
    have hexp : Real.exp (-(Real.pi / s) * normSq (dualPoint B k)) ≤
        Real.exp (-(Real.pi / α * c) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have h1 : Real.pi / α ≤ Real.pi / s := div_le_div_of_nonneg_left Real.pi_pos.le (lt_trans zero_lt_one hs.1) hs.2
      have h2 := hcoerc k
      have h3 : Real.pi / α * (c * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2)) ≤
          Real.pi / s * normSq (dualPoint B k) :=
        mul_le_mul h1 h2 (by positivity) (div_nonneg Real.pi_pos.le (lt_trans zero_lt_one hs.1).le)
      linarith
    have hprod1 : (s ^ 2)⁻¹ * (Real.exp (-(Real.pi / s) * normSq (dualPoint B k)) *
        |Real.cos (2 * Real.pi * dot (dualPoint B k) x)|) ≤
        Real.exp (-(Real.pi / α * c) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2)) := by
      calc (s ^ 2)⁻¹ * (Real.exp (-(Real.pi / s) * normSq (dualPoint B k)) *
            |Real.cos (2 * Real.pi * dot (dualPoint B k) x)|)
          ≤ 1 * (Real.exp (-(Real.pi / α * c) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2)) * 1) := by
            refine mul_le_mul hinv_le (mul_le_mul hexp hcos (abs_nonneg _) (Real.exp_pos _).le)
              (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) zero_le_one
        _ = _ := by ring
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod1 (div_nonneg zero_le_one hVpos.le)
  have hRHS_swap := MeasureTheory.hasSum_integral_of_dominated_convergence (μ := μ)
    (F := G) (f := fun s => ∑' k, G k s) bdG
    (fun k => ((((measurable_const.mul ((measurable_id.pow_const 2).inv)).mul
      (((measurable_const.div measurable_id).neg.mul measurable_const).exp.mul measurable_const)))).aestronglyMeasurable)
    (fun k => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [G, bdG, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos one_pos hVpos),
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos (lt_trans zero_lt_one hs.1))),
        abs_of_pos (Real.exp_pos _)]
      have hinv_le : (s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [hs.1])
      have hcos : |Real.cos (2 * Real.pi * dot (dualPoint B k) x)| ≤ 1 := Real.abs_cos_le_one _
      have hexp : Real.exp (-(Real.pi / s) * normSq (dualPoint B k)) ≤
          Real.exp (-(Real.pi / α * c) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2)) := by
        apply Real.exp_le_exp.mpr
        have h1 : Real.pi / α ≤ Real.pi / s := div_le_div_of_nonneg_left Real.pi_pos.le (lt_trans zero_lt_one hs.1) hs.2
        have h2 := hcoerc k
        have h3 : Real.pi / α * (c * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2)) ≤
            Real.pi / s * normSq (dualPoint B k) :=
          mul_le_mul h1 h2 (by positivity) (div_nonneg Real.pi_pos.le (lt_trans zero_lt_one hs.1).le)
        linarith
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one hVpos.le)
      calc (s ^ 2)⁻¹ * (Real.exp (-(Real.pi / s) * normSq (dualPoint B k)) *
            |Real.cos (2 * Real.pi * dot (dualPoint B k) x)|)
          ≤ 1 * (Real.exp (-(Real.pi / α * c) * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2)) * 1) :=
            mul_le_mul hinv_le (mul_le_mul hexp hcos (abs_nonneg _) (Real.exp_pos _).le)
              (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) zero_le_one
        _ = _ := by ring)
    (Filter.Eventually.of_forall fun _ => hbdG_sum)
    (by dsimp only [bdG]; exact integrable_const _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact (hG_sum s hs).hasSum)
  rw [← hRHS_swap.tsum_eq]
  -- Step 4: split k = 0 and k ≠ 0 and evaluate each elementary integral
  rw [hRHS_swap.summable.tsum_eq_add_tsum_ite 0]
  congr 1
  · -- k = 0 term
    have h0 : dualPoint B 0 = 0 := by
      simp only [dualPoint, Pi.zero_apply, Int.cast_zero]
      exact Matrix.mulVec_zero _
    have hG0 : (fun s : ℝ => G 0 s) = fun s => (1 / |B.det|) * (s ^ 2)⁻¹ := by
      ext s; simp [G, h0, normSq_eq_sum, dot]
    rw [hG0, integral_const_mul, integral_inv_sq_Ioc hα]
  · -- k ≠ 0 terms
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    by_cases hk : k = 0
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      have hvk_pos : 0 < normSq (dualPoint B k) := by
        have hq1 : (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2 := by
          have hex : ∃ i : Fin 3, k i ≠ 0 := by
            by_contra hall; push Not at hall; exact hk (funext hall)
          obtain ⟨i, hi⟩ := hex
          have hi1 : (1 : ℝ) ≤ (k i : ℝ) ^ 2 := by
            have habs : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
            have h1 : (1 : ℤ) ≤ (k i) ^ 2 := by rcases abs_cases (k i) with ⟨h, _⟩ | ⟨h, _⟩ <;> nlinarith
            exact_mod_cast h1
          match i with
          | 0 => nlinarith [sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
          | 1 => nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 2 : ℝ)]
          | 2 => nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
        nlinarith [hcoerc k]
      have hGk : (fun s : ℝ => G k s) =
          fun s => ((1 / |B.det|) * Real.cos (2 * Real.pi * dot (dualPoint B k) x)) *
            (Real.exp (-(Real.pi * normSq (dualPoint B k)) / s) / s ^ 2) := by
        ext s
        simp only [G]
        have harg0 : -(Real.pi / s) * normSq (dualPoint B k) =
            -(Real.pi * normSq (dualPoint B k)) / s := by ring
        rw [harg0, div_eq_mul_inv (Real.exp _)]
        ring
      rw [hGk, integral_const_mul, integral_exp_neg_div_sq_Ioc hα (mul_pos Real.pi_pos hvk_pos)]
      have harg : -(Real.pi * normSq (dualPoint B k)) / α = -Real.pi * normSq (dualPoint B k) / α := by ring
      have harg2 : -(Real.pi * normSq (dualPoint B k)) = -Real.pi * normSq (dualPoint B k) := by ring
      rw [harg, harg2]
      field_simp [Real.pi_pos.ne', hVpos.ne', hvk_pos.ne']

private lemma greenFunc_smul_ge_one {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    {x : Vec3} (hx : ∀ m : Fin 3 → ℤ, x ≠ latticePoint B m) {c : ℝ} (hc : 1 ≤ c) :
    greenFunc (c • B) (c • x) = c⁻¹ * greenFunc B x := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have h1c2 : (1 : ℝ) ≤ c ^ 2 := by nlinarith
  have hcB : (c • B).det ≠ 0 := by rw [det_smul_fin3]; exact mul_ne_zero (pow_ne_zero 3 hc0.ne') hB
  have hVpos : 0 < |B.det| := abs_pos.mpr hB
  have hdet : |(c • B).det| = c ^ 3 * |B.det| := by
    rw [det_smul_fin3, abs_mul, abs_of_pos (pow_pos hc0 3)]
  -- Suffices to show c * greenFunc (c • B) (c • x) - greenFunc B x = 0
  suffices hdiff : c * greenFunc (c • B) (c • x) - greenFunc B x = 0 by
    have : c * greenFunc (c • B) (c • x) = greenFunc B x := sub_eq_zero.mp hdiff
    rw [← this, inv_mul_cancel_left₀ hc0.ne']
  -- Direct-space difference
  have hdir_sum1 : Summable (fun m : Fin 3 → ℤ => c * ewaldDirect (c • (x + latticePoint B m))) :=
    ((summable_ewaldDirect_shift hcB (c • x)).congr fun m => by
      congr 1; ext i; simp [latticePoint, Matrix.smul_mulVec]; ring).mul_left c
  have hdir_sum2 : Summable (fun m : Fin 3 → ℤ => ewaldDirect (x + latticePoint B m)) :=
    summable_ewaldDirect_shift hB x
  have hdir_diff :
      c * (∑' m : Fin 3 → ℤ, ewaldDirect (c • x + latticePoint (c • B) m)) -
      (∑' m : Fin 3 → ℤ, ewaldDirect (x + latticePoint B m)) =
      -(∑' m : Fin 3 → ℤ, ∫ s in Set.Ioc (1 : ℝ) (c ^ 2),
        Real.exp (-Real.pi * s * normSq (x + latticePoint B m)) / Real.sqrt s) := by
    have hrew : (∑' m : Fin 3 → ℤ, ewaldDirect (c • x + latticePoint (c • B) m)) =
        ∑' m : Fin 3 → ℤ, ewaldDirect (c • (x + latticePoint B m)) := by
      refine tsum_congr fun m => ?_
      congr 1; ext i; simp [latticePoint, Matrix.smul_mulVec]; ring
    rw [hrew, ← tsum_mul_left, ← hdir_sum1.tsum_sub hdir_sum2, ← tsum_neg]
    refine tsum_congr fun m => ?_
    have hne : x + latticePoint B m ≠ 0 := by
      intro h0
      apply hx (-m)
      rw [latticePoint_neg]
      ext i; have hi := congrFun h0 i; simp at hi ⊢; linarith
    exact ewaldDirect_smul_sub_ge_one hc (normSq_pos hne)
  -- Fourier-space difference
  let fC : (Fin 3 → ℤ) → ℝ := fun k =>
    if k = 0 then 0
    else
      let v := dualPoint B k
      Real.exp (-Real.pi * normSq v / c ^ 2) / normSq v * Real.cos (2 * Real.pi * dot v x)
  let f1 : (Fin 3 → ℤ) → ℝ := fun k =>
    if k = 0 then 0
    else
      let v := dualPoint B k
      Real.exp (-Real.pi * normSq v) / normSq v * Real.cos (2 * Real.pi * dot v x)
  have hfC_eq :
      c * ((1 / (Real.pi * |(c • B).det|)) *
        ∑' k : Fin 3 → ℤ,
          if k = 0 then 0
          else
            let v := dualPoint (c • B) k
            Real.exp (-Real.pi * normSq v) / normSq v * Real.cos (2 * Real.pi * dot v (c • x))) =
      (1 / (Real.pi * |B.det|)) * ∑' k : Fin 3 → ℤ, fC k := by
    rw [hdet]
    have hterm : (fun k : Fin 3 → ℤ =>
        if k = 0 then (0 : ℝ)
        else
          let v := dualPoint (c • B) k
          Real.exp (-Real.pi * normSq v) / normSq v * Real.cos (2 * Real.pi * dot v (c • x))) =
        fun k => c ^ 2 * fC k := by
      ext k
      by_cases hk : k = 0
      · simp [hk, fC]
      · simp only [hk, ↓reduceIte, fC, dualPoint_smul hB hc0.ne', normSq_smul, dot_smul_left,
          dot_smul_right, mul_inv_cancel_left₀ hc0.ne']
        have h1 : -Real.pi * ((c⁻¹) ^ 2 * normSq (dualPoint B k)) =
            -Real.pi * normSq (dualPoint B k) / c ^ 2 := by ring
        rw [h1]
        field_simp [hc0.ne']
    rw [hterm, tsum_mul_left]
    field_simp [hc0.ne', Real.pi_pos.ne', hVpos.ne']
  have hfC_sum : Summable fC := by
    have hs := (summable_fourier_shift hcB (c • x)).mul_left (c ^ 2)⁻¹
    refine hs.congr fun k => ?_
    by_cases hk : k = 0
    · simp [hk, fC]
    · simp only [hk, ↓reduceIte, fC, dualPoint_smul hB hc0.ne', normSq_smul, dot_smul_left,
        dot_smul_right, mul_inv_cancel_left₀ hc0.ne']
      have h1 : -Real.pi * ((c⁻¹) ^ 2 * normSq (dualPoint B k)) =
          -Real.pi * normSq (dualPoint B k) / c ^ 2 := by ring
      rw [h1]
      field_simp [hc0.ne']
  have hf1_sum : Summable f1 := summable_fourier_shift hB x
  have hfour_diff :
      (1 / (Real.pi * |B.det|)) * (∑' k, fC k) - (1 / (Real.pi * |B.det|)) * (∑' k, f1 k) =
      (1 / (Real.pi * |B.det|)) *
        ∑' k : Fin 3 → ℤ,
          if k = 0 then 0
          else
            let v := dualPoint B k
            (Real.exp (-Real.pi * normSq v / c ^ 2) - Real.exp (-Real.pi * normSq v)) / normSq v *
              Real.cos (2 * Real.pi * dot v x) := by
    rw [← mul_sub, ← hfC_sum.tsum_sub hf1_sum]
    congr 1; refine tsum_congr fun k => ?_
    by_cases hk : k = 0
    · simp [hk, fC, f1]
    · simp only [hk, ↓reduceIte, fC, f1]; ring
  -- Background difference
  have hbg_diff : -(c * (1 / |(c • B).det|)) + (1 / |B.det|) = (1 / |B.det|) * (1 - (c ^ 2)⁻¹) := by
    rw [hdet]; field_simp [hc0.ne', hVpos.ne']; ring
  have hcut := ewald_cutoff_identity hB x h1c2
  unfold greenFunc
  have h1 : c * ((∑' m, ewaldDirect (c • x + latticePoint (c • B) m)) +
      (1 / (Real.pi * |(c • B).det|)) *
        (∑' k, if k = 0 then 0 else
          let v := dualPoint (c • B) k
          Real.exp (-Real.pi * normSq v) / normSq v * Real.cos (2 * Real.pi * dot v (c • x))) -
      1 / |(c • B).det|) -
      ((∑' m, ewaldDirect (x + latticePoint B m)) +
      (1 / (Real.pi * |B.det|)) * (∑' k, f1 k) - 1 / |B.det|) =
      (c * (∑' m, ewaldDirect (c • x + latticePoint (c • B) m)) -
        (∑' m, ewaldDirect (x + latticePoint B m))) +
      ((1 / (Real.pi * |B.det|)) * (∑' k, fC k) - (1 / (Real.pi * |B.det|)) * (∑' k, f1 k)) +
      (-(c * (1 / |(c • B).det|)) + (1 / |B.det|)) := by
    rw [mul_sub, mul_add, hfC_eq]; ring
  change c * ((∑' m, ewaldDirect (c • x + latticePoint (c • B) m)) +
      (1 / (Real.pi * |(c • B).det|)) *
        (∑' k, if k = 0 then 0 else
          let v := dualPoint (c • B) k
          Real.exp (-Real.pi * normSq v) / normSq v * Real.cos (2 * Real.pi * dot v (c • x))) -
      1 / |(c • B).det|) -
      ((∑' m, ewaldDirect (x + latticePoint B m)) +
      (1 / (Real.pi * |B.det|)) * (∑' k, f1 k) - 1 / |B.det|) = 0
  rw [h1, hdir_diff, hfour_diff, hbg_diff, hcut]
  ring

private lemma madelung_smul_ge_one {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    {c : ℝ} (hc : 1 ≤ c) :
    madelung (c • B) = c⁻¹ * madelung B := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have h1c2 : (1 : ℝ) ≤ c ^ 2 := by nlinarith
  have hcB : (c • B).det ≠ 0 := by rw [det_smul_fin3]; exact mul_ne_zero (pow_ne_zero 3 hc0.ne') hB
  have hVpos : 0 < |B.det| := abs_pos.mpr hB
  have hdet : |(c • B).det| = c ^ 3 * |B.det| := by
    rw [det_smul_fin3, abs_mul, abs_of_pos (pow_pos hc0 3)]
  suffices hdiff : c * madelung (c • B) - madelung B = 0 by
    have : c * madelung (c • B) = madelung B := sub_eq_zero.mp hdiff
    rw [← this, inv_mul_cancel_left₀ hc0.ne']
  have hdir_sum1 : Summable (fun m : Fin 3 → ℤ =>
      if m = 0 then 0 else c * ewaldDirect (c • latticePoint B m)) := by
    refine ((summable_ewaldDirect_madelung hcB).mul_left c).congr fun m => ?_
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]; congr 2; ext i; simp [latticePoint, Matrix.smul_mulVec]
  have hdir_sum2 : Summable (fun m : Fin 3 → ℤ =>
      if m = 0 then 0 else ewaldDirect (latticePoint B m)) :=
    summable_ewaldDirect_madelung hB
  -- Note: the full cutoff sum at x = 0 has m = 0 term equal to 2 * c - 2!
  have hcut := ewald_cutoff_identity hB 0 h1c2
  have hcut_sum : Summable (fun m : Fin 3 → ℤ => ∫ s in Set.Ioc (1 : ℝ) (c ^ 2),
      Real.exp (-Real.pi * s * normSq (0 + latticePoint B m)) / Real.sqrt s) := by
    refine Summable.of_nonneg_of_le
      (fun m => setIntegral_nonneg measurableSet_Ioc fun s _ =>
        div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg s))
      (fun m => ?_)
      ((summable_exp_neg_lattice_shift hB 0 zero_lt_one).mul_left (c ^ 2 - 1))
    calc (∫ s in Set.Ioc (1 : ℝ) (c ^ 2),
          Real.exp (-Real.pi * s * normSq (0 + latticePoint B m)) / Real.sqrt s)
        ≤ ∫ _s in Set.Ioc (1 : ℝ) (c ^ 2),
          Real.exp (-Real.pi * 1 * normSq (0 + latticePoint B m)) := by
          refine setIntegral_mono_on ?_ (integrableOn_const (by simp [Real.volume_Ioc]))
            measurableSet_Ioc fun s hs => ?_
          · refine (integrableOn_const (C := Real.exp (-Real.pi * 1 * normSq (0 + latticePoint B m)))
              (by simp [Real.volume_Ioc])).mono'
              ((((measurable_const.mul measurable_id).mul measurable_const).exp.div
                Real.continuous_sqrt.measurable).aestronglyMeasurable.restrict) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg s))]
            have hsq : (1 : ℝ) ≤ Real.sqrt s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs.1.le
            have hps : Real.pi * 1 ≤ Real.pi * s := by nlinarith [hs.1, Real.pi_pos]
            exact le_trans (div_le_self (Real.exp_pos _).le hsq)
              (Real.exp_le_exp.mpr (by nlinarith [hps, normSq_nonneg (0 + latticePoint B m)]))
          · have hsq : (1 : ℝ) ≤ Real.sqrt s := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs.1.le
            have hps : Real.pi * 1 ≤ Real.pi * s := by nlinarith [hs.1, Real.pi_pos]
            exact le_trans (div_le_self (Real.exp_pos _).le hsq)
              (Real.exp_le_exp.mpr (by nlinarith [hps, normSq_nonneg (0 + latticePoint B m)]))
      _ = (c ^ 2 - 1) * Real.exp (-Real.pi * 1 * normSq (0 + latticePoint B m)) := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le h1c2, smul_eq_mul]
  have hcut_split := hcut_sum.tsum_eq_add_tsum_ite 0
  have hm0_term : (∫ s in Set.Ioc (1 : ℝ) (c ^ 2),
      Real.exp (-Real.pi * s * normSq (0 + latticePoint B 0)) / Real.sqrt s) = 2 * c - 2 := by
    have hfun : (fun s : ℝ => Real.exp (-Real.pi * s * normSq (0 + latticePoint B 0)) / Real.sqrt s) =
        fun s => (Real.sqrt s)⁻¹ := by
      ext s; simp [latticePoint_zero, normSq_eq_sum, div_eq_mul_inv]
    rw [hfun, integral_inv_sqrt_Ioc h1c2, Real.sqrt_sq hc0.le]
  have hdir_diff :
      c * (∑' m : Fin 3 → ℤ, if m = 0 then 0 else ewaldDirect (latticePoint (c • B) m)) -
      (∑' m : Fin 3 → ℤ, if m = 0 then 0 else ewaldDirect (latticePoint B m)) +
      (-2 * c + 2) =
      -(∑' m : Fin 3 → ℤ, ∫ s in Set.Ioc (1 : ℝ) (c ^ 2),
        Real.exp (-Real.pi * s * normSq (0 + latticePoint B m)) / Real.sqrt s) := by
    rw [hcut_split, hm0_term]
    have hrew : c * (∑' m : Fin 3 → ℤ, if m = 0 then 0 else ewaldDirect (latticePoint (c • B) m)) =
        ∑' m : Fin 3 → ℤ, if m = 0 then 0 else c * ewaldDirect (c • latticePoint B m) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte]; congr 2; ext i; simp [latticePoint, Matrix.smul_mulVec]
    rw [hrew, ← hdir_sum1.tsum_sub hdir_sum2]
    have hsub : (∑' m : Fin 3 → ℤ,
        ((if m = 0 then (0 : ℝ) else c * ewaldDirect (c • latticePoint B m)) -
          (if m = 0 then 0 else ewaldDirect (latticePoint B m)))) =
        -(∑' m : Fin 3 → ℤ, if m = 0 then 0 else
          ∫ s in Set.Ioc (1 : ℝ) (c ^ 2),
            Real.exp (-Real.pi * s * normSq (0 + latticePoint B m)) / Real.sqrt s) := by
      rw [← tsum_neg]
      refine tsum_congr fun m => ?_
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte, zero_add]
        have hne : latticePoint B m ≠ 0 := by
          intro h0
          have := congrArg (Matrix.mulVec B⁻¹) h0
          simp only [latticePoint, Matrix.mulVec_mulVec, inv_mul_of_det_ne_zero hB,
            Matrix.one_mulVec, Matrix.mulVec_zero] at this
          apply hm; ext i
          have hi : (m i : ℝ) = 0 := congrFun this i
          exact_mod_cast hi
        exact ewaldDirect_smul_sub_ge_one hc (normSq_pos hne)
    rw [hsub]; ring
  -- Fourier-space difference at x = 0
  let fC : (Fin 3 → ℤ) → ℝ := fun k =>
    if k = 0 then 0
    else let v := dualPoint B k; Real.exp (-Real.pi * normSq v / c ^ 2) / normSq v
  let f1 : (Fin 3 → ℤ) → ℝ := fun k =>
    if k = 0 then 0
    else let v := dualPoint B k; Real.exp (-Real.pi * normSq v) / normSq v
  have hfC_eq :
      c * ((1 / (Real.pi * |(c • B).det|)) *
        ∑' k : Fin 3 → ℤ,
          if k = 0 then 0
          else let v := dualPoint (c • B) k; Real.exp (-Real.pi * normSq v) / normSq v) =
      (1 / (Real.pi * |B.det|)) * ∑' k : Fin 3 → ℤ, fC k := by
    rw [hdet]
    have hterm : (fun k : Fin 3 → ℤ =>
        if k = 0 then (0 : ℝ)
        else let v := dualPoint (c • B) k; Real.exp (-Real.pi * normSq v) / normSq v) =
        fun k => c ^ 2 * fC k := by
      ext k
      by_cases hk : k = 0
      · simp [hk, fC]
      · simp only [hk, ↓reduceIte, fC, dualPoint_smul hB hc0.ne', normSq_smul]
        have h1 : -Real.pi * ((c⁻¹) ^ 2 * normSq (dualPoint B k)) =
            -Real.pi * normSq (dualPoint B k) / c ^ 2 := by ring
        rw [h1]; field_simp [hc0.ne']
    rw [hterm, tsum_mul_left]
    field_simp [hc0.ne', Real.pi_pos.ne', hVpos.ne']
  have hfC_sum : Summable fC := by
    have hs := (summable_fourier_madelung hcB).mul_left (c ^ 2)⁻¹
    refine hs.congr fun k => ?_
    by_cases hk : k = 0
    · simp [hk, fC]
    · simp only [hk, ↓reduceIte, fC, dualPoint_smul hB hc0.ne', normSq_smul]
      have h1 : -Real.pi * ((c⁻¹) ^ 2 * normSq (dualPoint B k)) =
          -Real.pi * normSq (dualPoint B k) / c ^ 2 := by ring
      rw [h1]; field_simp [hc0.ne']
  have hf1_sum : Summable f1 := summable_fourier_madelung hB
  have hfour_diff :
      (1 / (Real.pi * |B.det|)) * (∑' k, fC k) - (1 / (Real.pi * |B.det|)) * (∑' k, f1 k) =
      (1 / (Real.pi * |B.det|)) *
        ∑' k : Fin 3 → ℤ,
          if k = 0 then 0
          else
            let v := dualPoint B k
            (Real.exp (-Real.pi * normSq v / c ^ 2) - Real.exp (-Real.pi * normSq v)) / normSq v *
              Real.cos (2 * Real.pi * dot v 0) := by
    rw [← mul_sub, ← hfC_sum.tsum_sub hf1_sum]
    congr 1; refine tsum_congr fun k => ?_
    by_cases hk : k = 0
    · simp [hk, fC, f1]
    · simp only [hk, ↓reduceIte, fC, f1, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        Real.cos_zero, mul_one]; ring
  have hbg_diff : -(c * (1 / |(c • B).det|)) + (1 / |B.det|) = (1 / |B.det|) * (1 - (c ^ 2)⁻¹) := by
    rw [hdet]; field_simp [hc0.ne', hVpos.ne']; ring
  unfold madelung
  have h1 : c * (-2 + (∑' m, if m = 0 then 0 else ewaldDirect (latticePoint (c • B) m)) +
      (1 / (Real.pi * |(c • B).det|)) *
        (∑' k, if k = 0 then 0 else let v := dualPoint (c • B) k; Real.exp (-Real.pi * normSq v) / normSq v) -
      1 / |(c • B).det|) -
      (-2 + (∑' m, if m = 0 then 0 else ewaldDirect (latticePoint B m)) +
      (1 / (Real.pi * |B.det|)) * (∑' k, f1 k) - 1 / |B.det|) =
      (c * (∑' m, if m = 0 then 0 else ewaldDirect (latticePoint (c • B) m)) -
        (∑' m, if m = 0 then 0 else ewaldDirect (latticePoint B m)) + (-2 * c + 2)) +
      ((1 / (Real.pi * |B.det|)) * (∑' k, fC k) - (1 / (Real.pi * |B.det|)) * (∑' k, f1 k)) +
      (-(c * (1 / |(c • B).det|)) + (1 / |B.det|)) := by
    rw [mul_sub, mul_add, mul_add, hfC_eq]; ring
  change c * (-2 + (∑' m, if m = 0 then 0 else ewaldDirect (latticePoint (c • B) m)) +
      (1 / (Real.pi * |(c • B).det|)) *
        (∑' k, if k = 0 then 0 else let v := dualPoint (c • B) k; Real.exp (-Real.pi * normSq v) / normSq v) -
      1 / |(c • B).det|) -
      (-2 + (∑' m, if m = 0 then 0 else ewaldDirect (latticePoint B m)) +
      (1 / (Real.pi * |B.det|)) * (∑' k, f1 k) - 1 / |B.det|) = 0
  rw [h1, hdir_diff, hfour_diff, hbg_diff, hcut]
  ring

private lemma greenFunc_smul {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    {x : Vec3} (hx : ∀ m : Fin 3 → ℤ, x ≠ latticePoint B m) {c : ℝ} (hc : 0 < c) :
    greenFunc (c • B) (c • x) = c⁻¹ * greenFunc B x := by
  by_cases hc1 : 1 ≤ c
  · exact greenFunc_smul_ge_one hB hx hc1
  · push Not at hc1
    have hci : 1 ≤ c⁻¹ := one_le_inv₀ hc |>.mpr hc1.le
    have hcB : (c • B).det ≠ 0 := by rw [det_smul_fin3]; exact mul_ne_zero (pow_ne_zero 3 hc.ne') hB
    have hcx : ∀ m : Fin 3 → ℤ, c • x ≠ latticePoint (c • B) m := by
      intro m hEq
      apply hx m
      have : c • x = c • latticePoint B m := by
        simpa [latticePoint, Matrix.smul_mulVec] using hEq
      exact smul_right_injective Vec3 hc.ne' this
    have h := greenFunc_smul_ge_one hcB hcx hci
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, smul_smul, inv_mul_cancel₀ hc.ne',
      one_smul, inv_inv] at h
    rw [h, inv_mul_cancel_left₀ hc.ne']

private lemma madelung_smul {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    {c : ℝ} (hc : 0 < c) :
    madelung (c • B) = c⁻¹ * madelung B := by
  by_cases hc1 : 1 ≤ c
  · exact madelung_smul_ge_one hB hc1
  · push Not at hc1
    have hci : 1 ≤ c⁻¹ := one_le_inv₀ hc |>.mpr hc1.le
    have hcB : (c • B).det ≠ 0 := by rw [det_smul_fin3]; exact mul_ne_zero (pow_ne_zero 3 hc.ne') hB
    have h := madelung_smul_ge_one hcB hci
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul, inv_inv] at h
    rw [h, inv_mul_cancel_left₀ hc.ne']

private lemma energy_smul {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.det ≠ 0)
    {n : ℕ} {x : Fin n → Vec3} (hx : PairwiseDistinctMod B x) {c : ℝ} (hc : 0 < c) :
    energy (c • B) (fun i => c • x i) = c⁻¹ * energy B x := by
  unfold energy
  rw [madelung_smul hB hc]
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      if i = j then (0 : ℝ) else greenFunc (c • B) (c • x i - c • x j)) =
      c⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
        if i = j then (0 : ℝ) else greenFunc B (x i - x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, ← smul_sub, greenFunc_smul hB (hx i j hij) hc]
  rw [hsum]; ring

private lemma bccBasis_scale {ρ : ℝ} (hρ : 0 < ρ) :
    bccBasis 1 = (ρ ^ ((1 : ℝ) / 3)) • bccBasis ρ := by
  let M0 : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![(1 : ℝ), 0, 1 / 2], ![(0 : ℝ), 1, 1 / 2], ![(0 : ℝ), 0, 1 / 2]]
  have h1 : bccBasis 1 = ((2 / 1 : ℝ) ^ ((1 : ℝ) / 3)) • M0 := rfl
  have hρ' : bccBasis ρ = ((2 / ρ) ^ ((1 : ℝ) / 3)) • M0 := rfl
  have hscalar : (2 / 1 : ℝ) ^ ((1 : ℝ) / 3) = ρ ^ ((1 : ℝ) / 3) * (2 / ρ) ^ ((1 : ℝ) / 3) := by
    rw [div_one, ← Real.mul_rpow hρ.le (div_nonneg (by norm_num) hρ.le),
      mul_div_cancel₀ _ hρ.ne']
  rw [h1, hρ', smul_smul, hscalar]

private lemma bccBasis_det {ρ : ℝ} (hρ : 0 < ρ) : (bccBasis ρ).det = 1 / ρ := by
  let M0 : Matrix (Fin 3) (Fin 3) ℝ :=
    ![![(1 : ℝ), 0, 1 / 2], ![(0 : ℝ), 1, 1 / 2], ![(0 : ℝ), 0, 1 / 2]]
  have hEq : bccBasis ρ = ((2 / ρ) ^ ((1 : ℝ) / 3)) • M0 := rfl
  have hbase : ((2 / ρ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 / ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (by norm_num) hρ.le)]
    norm_num
  have hM0 : M0.det = 1 / 2 := by
    rw [Matrix.det_fin_three]
    simp [M0]
  rw [hEq, det_smul_fin3, hbase, hM0]; ring

private lemma bccEnergy_scale {ρ : ℝ} (hρ : 0 < ρ) :
    bccEnergy 1 = (ρ ^ ((1 : ℝ) / 3))⁻¹ * bccEnergy ρ := by
  have hdet : (bccBasis ρ).det ≠ 0 := by rw [bccBasis_det hρ]; positivity
  unfold bccEnergy
  rw [bccBasis_scale hρ, madelung_smul hdet (Real.rpow_pos_of_pos hρ _)]
  ring

-- ============================================================
-- Part 8: IsRigidImage tracking, fundamental-cell normalization, and main
-- ============================================================

private lemma isRigidImage_smul {c : ℝ} (hc : 0 < c) (X Y : Set Vec3) :
    IsRigidImage ((fun p => c • p) '' X) ((fun p => c • p) '' Y) ↔ IsRigidImage X Y := by
  constructor
  · rintro ⟨Q, a, hQ, hEq⟩
    refine ⟨Q, c⁻¹ • a, hQ, ?_⟩
    ext y
    constructor
    · intro hy
      have hcy : c • y ∈ (fun p => c • p) '' Y := ⟨y, hy, rfl⟩
      rw [hEq] at hcy
      rcases hcy with ⟨_, ⟨x, hx, rfl⟩, hfx⟩
      refine ⟨x, hx, ?_⟩
      have hsm : c • (Q.mulVec x + c⁻¹ • a) = c • y := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, ← Matrix.mulVec_smul]
        exact hfx
      exact smul_right_injective Vec3 hc.ne' hsm
    · rintro ⟨x, hx, rfl⟩
      have hmem : Q.mulVec (c • x) + a ∈ (fun p => c • p) '' Y := by
        rw [hEq]; exact ⟨c • x, ⟨x, hx, rfl⟩, rfl⟩
      rcases hmem with ⟨y, hy, hfy⟩
      have hsm : c • y = c • (Q.mulVec x + c⁻¹ • a) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, ← Matrix.mulVec_smul]
        exact hfy
      dsimp only
      rw [← smul_right_injective Vec3 hc.ne' hsm]
      exact hy
  · rintro ⟨Q, a, hQ, hEq⟩
    refine ⟨Q, c • a, hQ, ?_⟩
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hEq] at hz
      rcases hz with ⟨x, hx, rfl⟩
      exact ⟨c • x, ⟨x, hx, rfl⟩, by dsimp only; rw [Matrix.mulVec_smul, smul_add]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨Q.mulVec x + a, ?_, by dsimp only; rw [smul_add, Matrix.mulVec_smul]⟩
      rw [hEq]; exact ⟨x, hx, rfl⟩

private lemma isRigidImage_orth_translate {Q₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₀ : Q₀.transpose * Q₀ = 1) (a₀ : Vec3) (X Y : Set Vec3) :
    IsRigidImage X ((fun p => Q₀.mulVec p + a₀) '' Y) ↔ IsRigidImage X Y := by
  constructor
  · rintro ⟨Q, a, hQ, hEq⟩
    refine ⟨Q₀.transpose * Q, Q₀.transpose.mulVec (a - a₀), ?_, ?_⟩
    · calc (Q₀.transpose * Q).transpose * (Q₀.transpose * Q)
          = Q.transpose * (Q₀ * Q₀.transpose) * Q := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Q.transpose * 1 * Q := by rw [orth_mul_transpose hQ₀]
        _ = 1 := by rw [Matrix.mul_one, hQ]
    · ext y
      constructor
      · intro hy
        have hmem : Q₀.mulVec y + a₀ ∈ (fun p => Q₀.mulVec p + a₀) '' Y := ⟨y, hy, rfl⟩
        rw [hEq] at hmem
        rcases hmem with ⟨x, hx, hfx⟩
        refine ⟨x, hx, ?_⟩
        have h1 : Q₀.mulVec y = Q.mulVec x + (a - a₀) := by
          ext i; have hi := congrFun hfx i; simp at hi ⊢; linarith
        have h2 := congrArg (Matrix.mulVec Q₀.transpose) h1
        rw [Matrix.mulVec_mulVec, hQ₀, Matrix.one_mulVec, Matrix.mulVec_add,
          Matrix.mulVec_mulVec] at h2
        exact h2.symm
      · rintro ⟨x, hx, rfl⟩
        have hmem : Q.mulVec x + a ∈ (fun p => Q₀.mulVec p + a₀) '' Y := by
          rw [hEq]; exact ⟨x, hx, rfl⟩
        rcases hmem with ⟨y, hy, hfy⟩
        have h1 : Q₀.mulVec y = Q.mulVec x + (a - a₀) := by
          ext i; have hi := congrFun hfy i; simp at hi ⊢; linarith
        have h2 := congrArg (Matrix.mulVec Q₀.transpose) h1
        rw [Matrix.mulVec_mulVec, hQ₀, Matrix.one_mulVec, Matrix.mulVec_add,
          Matrix.mulVec_mulVec] at h2
        dsimp only
        rw [← h2]; exact hy
  · rintro ⟨Q, a, hQ, hEq⟩
    refine ⟨Q₀ * Q, Q₀.mulVec a + a₀, ?_, ?_⟩
    · calc (Q₀ * Q).transpose * (Q₀ * Q)
          = Q.transpose * (Q₀.transpose * Q₀) * Q := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Q.transpose * 1 * Q := by rw [hQ₀]
        _ = 1 := by rw [Matrix.mul_one, hQ]
    · ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [hEq] at hz
        rcases hz with ⟨x, hx, rfl⟩
        refine ⟨x, hx, ?_⟩
        dsimp only
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨Q.mulVec x + a, ?_, ?_⟩
        · rw [hEq]; exact ⟨x, hx, rfl⟩
        · dsimp only
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

private lemma bccSet_scale {ρ : ℝ} (hρ : 0 < ρ) :
    bccSet 1 = (fun p => (ρ ^ ((1 : ℝ) / 3)) • p) '' bccSet ρ := by
  ext p
  simp only [bccSet, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨latticePoint (bccBasis ρ) m, ⟨m, rfl⟩, ?_⟩
    rw [bccBasis_scale hρ]; simp [latticePoint, Matrix.smul_mulVec]
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    refine ⟨m, ?_⟩
    rw [bccBasis_scale hρ]; simp [latticePoint, Matrix.smul_mulVec]

private lemma configSet_smul (c : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) {n : ℕ} (x : Fin n → Vec3) :
    configSet (c • B) (fun i => c • x i) = (fun p => c • p) '' configSet B x := by
  ext p
  simp only [configSet, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨i, m, rfl⟩
    refine ⟨x i + latticePoint B m, ⟨i, m, rfl⟩, ?_⟩
    simp [latticePoint, Matrix.smul_mulVec, smul_add]
  · rintro ⟨_, ⟨i, m, rfl⟩, rfl⟩
    refine ⟨i, m, ?_⟩
    simp [latticePoint, Matrix.smul_mulVec, smul_add]

private lemma configSet_orth (Q : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ)
    {n : ℕ} (x : Fin n → Vec3) :
    configSet (Q * B) (fun i => Q.mulVec (x i)) = (fun p => Q.mulVec p + 0) '' configSet B x := by
  ext p
  simp only [configSet, Set.mem_ofPred_eq, Set.mem_image, add_zero]
  constructor
  · rintro ⟨i, m, rfl⟩
    exact ⟨x i + latticePoint B m, ⟨i, m, rfl⟩, by rw [Matrix.mulVec_add, latticePoint_mul]⟩
  · rintro ⟨_, ⟨i, m, rfl⟩, rfl⟩
    exact ⟨i, m, by rw [Matrix.mulVec_add, latticePoint_mul]⟩

private lemma configSet_translate_shift (B : Matrix (Fin 3) (Fin 3) ℝ) {n : ℕ}
    (x : Fin n → Vec3) (a : Vec3) (k : Fin n → Fin 3 → ℤ) :
    configSet B (fun i => (x i - a) + latticePoint B (k i)) =
      (fun p => (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec p + (-a)) '' configSet B x := by
  ext p
  simp only [configSet, Set.mem_ofPred_eq, Set.mem_image, Matrix.one_mulVec]
  constructor
  · rintro ⟨i, m, rfl⟩
    refine ⟨x i + latticePoint B (k i + m), ⟨i, k i + m, rfl⟩, ?_⟩
    rw [latticePoint_add]; ext r; simp; ring
  · rintro ⟨_, ⟨i, m, rfl⟩, rfl⟩
    refine ⟨i, m - k i, ?_⟩
    rw [sub_eq_add_neg m (k i), latticePoint_add, latticePoint_neg]; ext r; simp; ring

private lemma reduce_ge_four (h1 : H1) (h2 : H2) {n : ℕ} (hn : 4 ≤ n)
    (B : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin n → Vec3)
    (hdet : |B.det| = (n : ℝ)) (hdist : PairwiseDistinctMod B x) :
    bccEnergy 1 ≤ energy B x ∧
      (energy B x = bccEnergy 1 ↔ IsRigidImage (bccSet 1) (configSet B x)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hB : B.det ≠ 0 := by intro h; rw [h, abs_zero] at hdet; linarith
  -- Step 1: QR factorization B = Q * R
  obtain ⟨Q, R, hQ, hQR, h10, h20, h21, h00, h11, h22⟩ := exists_qr hB
  have hQt : Q.transpose.transpose * Q.transpose = 1 := by
    rw [Matrix.transpose_transpose]; exact orth_mul_transpose hQ
  have hRdet_pos : 0 < R.det := by rw [upper_tri_det R h10 h20 h21]; positivity
  have hRdet_ne : R.det ≠ 0 := hRdet_pos.ne'
  have hRdet : R.det = (n : ℝ) := by
    rw [hQR, Matrix.det_mul, abs_mul, orth_abs_det hQ, one_mul, abs_of_pos hRdet_pos] at hdet
    exact hdet
  have hRB : Q.transpose * B = R := by rw [hQR, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  let x1 : Fin n → Vec3 := fun i => Q.transpose.mulVec (x i)
  have henergy1 : energy R x1 = energy B x := by
    rw [← hRB]; exact energy_orth hQt hB x
  have hdist1 : PairwiseDistinctMod R x1 := by
    intro i j hij m hEq
    apply hdist i j hij m
    have hmul := congrArg (Matrix.mulVec Q) hEq
    simp only [x1, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec, orth_mul_transpose hQ,
      Matrix.one_mulVec, ← latticePoint_mul, ← hQR] at hmul
    exact hmul
  have hcfg1 : configSet R x1 = (fun p => Q.transpose.mulVec p + 0) '' configSet B x := by
    rw [← hRB]; exact configSet_orth Q.transpose B x
  -- Step 2: Translate by -x1 0 and shift into fundamental cell R [0, 1)^3
  let i0 : Fin n := ⟨0, by omega⟩
  let shift : Fin n → Fin 3 → ℤ := fun i r => -⌊R⁻¹.mulVec (x1 i - x1 i0) r⌋
  let x2 : Fin n → Vec3 := fun i => (x1 i - x1 i0) + latticePoint R (shift i)
  have hx2_zero : x2 i0 = 0 := by
    have hsh0 : shift i0 = 0 := by
      ext r; simp [shift, Matrix.mulVec_zero]
    simp [x2, hsh0, latticePoint_zero]
  have hx2_cell : ∀ (i : Fin n) (r : Fin 3),
      0 ≤ R⁻¹.mulVec (x2 i) r ∧ R⁻¹.mulVec (x2 i) r < 1 := by
    intro i r
    have hval : R⁻¹.mulVec (x2 i) r = Int.fract (R⁻¹.mulVec (x1 i - x1 i0) r) := by
      simp only [x2, Matrix.mulVec_add, latticePoint, Matrix.mulVec_mulVec,
        inv_mul_of_det_ne_zero hRdet_ne, Matrix.one_mulVec, Pi.add_apply, shift, Int.cast_neg,
        Int.fract]
      ring
    rw [hval]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have henergy2 : energy R x2 = energy R x1 := by
    rw [energy_shift_lattice hRdet_ne (fun i => x1 i - x1 i0) shift, energy_translate]
  have hdist2 : PairwiseDistinctMod R x2 := by
    intro i j hij m hEq
    apply hdist1 i j hij (m - shift i + shift j)
    have hdiff : x2 i - x2 j = (x1 i - x1 j) + latticePoint R (shift i - shift j) := by
      simp only [x2, sub_eq_add_neg (shift i), latticePoint_add, latticePoint_neg]
      ext r; simp; ring
    rw [hdiff] at hEq
    rw [sub_eq_add_neg m (shift i), latticePoint_add, latticePoint_add, latticePoint_neg]
    have h1 : x1 i - x1 j = latticePoint R m - (latticePoint R (shift i) - latticePoint R (shift j)) := by
      rw [sub_eq_add_neg (shift i), latticePoint_add, latticePoint_neg] at hEq
      ext r; have hr := congrFun hEq r; simp at hr ⊢; linarith
    rw [h1]; ext r; simp; ring
  have hcfg2 : configSet R x2 =
      (fun p => (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec p + (-x1 i0)) '' configSet R x1 :=
    configSet_translate_shift R x1 (x1 i0) shift
  have hrig : IsRigidImage (bccSet 1) (configSet R x2) ↔ IsRigidImage (bccSet 1) (configSet B x) := by
    rw [hcfg2, isRigidImage_orth_translate (by simp), hcfg1, isRigidImage_orth_translate hQt]
  rw [← henergy1, ← henergy2, ← hrig]
  by_cases hn4 : n = 4
  · subst hn4
    exact h1 R x2 h10 h20 h21 h00 h11 h22 (by simpa using hRdet) hx2_zero hx2_cell hdist2
  · have hn5 : 5 ≤ n := by omega
    exact h2 n hn5 R x2 h10 h20 h21 h00 h11 h22 hRdet hx2_zero hx2_cell hdist2

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_bcc_crystallization_n_site_periodic_coulomb.main := by
  intro h1 h2 n ρ hn hρ B x hdet hdist
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    rcases hn with rfl | hn4 <;> exact_mod_cast (by omega : 0 < _)
  have hB : B.det ≠ 0 := by
    intro h; rw [h, abs_zero] at hdet; exact (div_pos hnpos hρ).ne' hdet.symm
  -- Step 1: Scale by c = ρ^(1/3) to reduce density ρ > 0 to unit density ρ = 1
  let c : ℝ := ρ ^ ((1 : ℝ) / 3)
  have hc : 0 < c := Real.rpow_pos_of_pos hρ _
  have hc3 : c ^ 3 = ρ := by
    simp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    norm_num
  let B1 : Matrix (Fin 3) (Fin 3) ℝ := c • B
  let x1 : Fin n → Vec3 := fun i => c • x i
  have hB1_det : |B1.det| = (n : ℝ) := by
    simp only [B1, det_smul_fin3, abs_mul, hc3, abs_of_pos hρ, hdet]
    field_simp [hρ.ne']
  have hB1_ne : B1.det ≠ 0 := by intro h; rw [h, abs_zero] at hB1_det; linarith
  have hdist1 : PairwiseDistinctMod B1 x1 := by
    intro i j hij m hEq
    apply hdist i j hij m
    have hEq' : c • (x i - x j) = c • latticePoint B m := by
      simpa [B1, x1, smul_sub, latticePoint, Matrix.smul_mulVec] using hEq
    exact smul_right_injective Vec3 hc.ne' hEq'
  have henergy1 : energy B1 x1 = c⁻¹ * energy B x := energy_smul hB hdist hc
  have hbcc1 : bccEnergy 1 = c⁻¹ * bccEnergy ρ := bccEnergy_scale hρ
  have hrig1 : IsRigidImage (bccSet 1) (configSet B1 x1) ↔ IsRigidImage (bccSet ρ) (configSet B x) := by
    rw [bccSet_scale hρ, configSet_smul, isRigidImage_smul hc]
  -- Reduce goal to unit-density configuration (B1, x1)
  suffices hgoal : bccEnergy 1 ≤ energy B1 x1 ∧
      (energy B1 x1 = bccEnergy 1 ↔ IsRigidImage (bccSet 1) (configSet B1 x1)) by
    rw [hbcc1, henergy1, hrig1] at hgoal
    constructor
    · exact (mul_le_mul_iff_right₀ (inv_pos.mpr hc)).mp hgoal.1
    · rw [← hgoal.2, mul_right_inj' (inv_ne_zero hc.ne')]
  -- Step 2: Dispatch n = 2 (via index-2 sublattice reduction to n = 4) and n ≥ 4
  rcases hn with rfl | hn4
  · let b0 := latticePoint B1 ![1, 0, 0]
    let y : Fin 4 → Vec3 := ![x1 0, x1 0 + b0, x1 1, x1 1 + b0]
    have hdet2 : |(B1 * D2).det| = (4 : ℝ) := by
      rw [D2_det_mul, hB1_det]; norm_num
    have hdist2 : PairwiseDistinctMod (B1 * D2) y := pairwiseDistinctMod_sublattice_two hB1_ne hdist1
    have henergy2 : energy (B1 * D2) y = energy B1 x1 := energy_sublattice_two hB1_ne x1
    have hcfg2 : configSet (B1 * D2) y = configSet B1 x1 := configSet_sublattice_two B1 x1
    have h4 := reduce_ge_four h1 h2 (le_refl 4) (B1 * D2) y hdet2 hdist2
    rwa [henergy2, hcfg2] at h4
  · exact reduce_ge_four h1 h2 hn4 B1 x1 hB1_det hdist1

end OMA.R_bcc_crystallization_n_site_periodic_coulomb_R1
