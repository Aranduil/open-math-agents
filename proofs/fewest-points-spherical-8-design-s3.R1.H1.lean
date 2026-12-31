import OMAReductions.R_fewest_points_spherical_8_design_s3_R1

namespace OMA.P_fewest_points_spherical_8_design_s3_R1_H1

open scoped RealInnerProductSpace

-- ============================================================================
-- Section 1: Pure Algebraic Reduction (52 Complex Monomials => Energy Identity)
-- ============================================================================

private noncomputable def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma zeta_pow_five : zeta ^ 5 = 1 := by
  dsimp only [zeta]
  rw [← Complex.exp_nat_mul]
  have h : ((5 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.exp_two_pi_mul_I

private lemma norm_zeta : ‖zeta‖ = 1 := by
  dsimp only [zeta]
  have h : 2 * (Real.pi : ℂ) * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma zeta_mul_conj : zeta * starRingEnd ℂ zeta = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zeta]
  norm_num

private lemma conj_zeta_eq_pow_four : starRingEnd ℂ zeta = zeta ^ 4 := by
  have h1 : zeta * starRingEnd ℂ zeta = zeta * zeta ^ 4 := by
    rw [zeta_mul_conj, ← pow_succ', zeta_pow_five]
  have hne : zeta ≠ 0 := by
    intro h; have hnz := norm_zeta; rw [h, norm_zero] at hnz; norm_num at hnz
  exact mul_left_cancel₀ hne h1

private lemma zeta_pow_ne_one {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : zeta ^ k ≠ 1 := by
  dsimp only [zeta]
  rw [← Complex.exp_nat_mul]
  intro h
  have h1 := Complex.exp_eq_one_iff.mp h
  obtain ⟨n, hn⟩ := h1
  have him := congrArg Complex.im hn
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have heq : (k : ℝ) * (2 * Real.pi / 5) = (n : ℝ) * (2 * Real.pi) := by
    have hL : ((k : ℂ) * (2 * ↑Real.pi * Complex.I / 5)).im = (k : ℝ) * (2 * Real.pi / 5) := by
      have : (k : ℂ) * (2 * ↑Real.pi * Complex.I / 5) =
          (((k : ℝ) * (2 * Real.pi / 5) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_I_im, Complex.ofReal_re]
    have hR : ((n : ℂ) * (2 * ↑Real.pi * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
      have : (n : ℂ) * (2 * ↑Real.pi * Complex.I) =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_I_im, Complex.ofReal_re]
    rw [hL, hR] at him
    exact him
  have hkn : (k : ℝ) = 5 * (n : ℝ) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have : ((k : ℝ) / 5 - (n : ℝ)) * (2 * Real.pi) = 0 := by linarith
    have : (k : ℝ) / 5 = (n : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h2pi)
    linarith
  have hknZ : (k : ℤ) = 5 * n := by exact_mod_cast hkn
  omega

private lemma geom_sum_five_eq_zero {ω : ℂ} (h5 : ω ^ 5 = 1) (hne : ω ≠ 1) :
    ∑ r : Fin 5, ω ^ r.1 = 0 := by
  have hmul : (ω - 1) * ∑ r : Fin 5, ω ^ r.1 = 0 := by
    rw [Fin.sum_univ_five]
    calc (ω - 1) * (ω ^ 0 + ω ^ 1 + ω ^ 2 + ω ^ 3 + ω ^ 4)
        = ω ^ 5 - 1 := by ring
      _ = 0 := by rw [h5, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

private lemma zeta_sum_pow (m : ℕ) (hm : m % 5 ≠ 0) :
    ∑ r : Fin 5, (zeta ^ m) ^ r.1 = 0 := by
  have h5 : (zeta ^ m) ^ 5 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, zeta_pow_five, one_pow]
  have hne : zeta ^ m ≠ 1 := by
    have hred : zeta ^ m = zeta ^ (m % 5) := by
      conv_lhs => rw [← Nat.div_add_mod m 5]
      rw [pow_add, pow_mul, zeta_pow_five, one_pow, one_mul]
    rw [hred]
    exact zeta_pow_ne_one (by omega) (by omega)
  exact geom_sum_five_eq_zero h5 hne

private lemma zeta_sum_pow_mul (p q : ℕ) (h5 : (p + 4 * q) % 5 ≠ 0) :
    ∑ r : Fin 5, (zeta ^ r.1) ^ p * (starRingEnd ℂ (zeta ^ r.1)) ^ q = 0 := by
  have heq : ∀ r : Fin 5,
      (zeta ^ r.1) ^ p * (starRingEnd ℂ (zeta ^ r.1)) ^ q = (zeta ^ (p + 4 * q)) ^ r.1 := by
    intro r
    rw [map_pow, conj_zeta_eq_pow_four]
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
    congr 1; ring
  simp_rw [heq]
  exact zeta_sum_pow (p + 4 * q) h5

private lemma zeta_sum_pow_mul_five (p q : ℕ) (h5 : (p + 4 * q) % 5 = 0) :
    ∑ r : Fin 5, (zeta ^ r.1) ^ p * (starRingEnd ℂ (zeta ^ r.1)) ^ q = 5 := by
  have heq : ∀ r : Fin 5,
      (zeta ^ r.1) ^ p * (starRingEnd ℂ (zeta ^ r.1)) ^ q = 1 := by
    intro r
    rw [map_pow, conj_zeta_eq_pow_four, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    have hmul : r.1 * p + 4 * (r.1 * q) = 5 * (((p + 4 * q) / 5) * r.1) := by
      have hd : p + 4 * q = 5 * ((p + 4 * q) / 5) := by omega
      nlinarith
    rw [hmul, pow_mul, zeta_pow_five, one_pow]
  simp_rw [heq]
  simp

private lemma orbit_sum_eighth (α : ℂ) :
    ∑ r : Fin 5, (1 + (zeta ^ r.1 * α + starRingEnd ℂ (zeta ^ r.1) * starRingEnd ℂ α) / 2) ^ 8 =
      5 * (1 + 14 * (α * starRingEnd ℂ α) + (105 / 4 : ℂ) * (α * starRingEnd ℂ α) ^ 2 +
        (35 / 4 : ℂ) * (α * starRingEnd ℂ α) ^ 3 + (35 / 128 : ℂ) * (α * starRingEnd ℂ α) ^ 4 +
        (7 / 4 : ℂ) * (α ^ 5 + (starRingEnd ℂ α) ^ 5) +
        (7 / 16 : ℂ) * (α ^ 6 * starRingEnd ℂ α + α * (starRingEnd ℂ α) ^ 6)) := by
  -- Expand using Finset.sum over r of each (zeta^r)^p * (conj (zeta^r))^q term!
  have hexp : ∀ r : Fin 5,
      (1 + (zeta ^ r.1 * α + starRingEnd ℂ (zeta ^ r.1) * starRingEnd ℂ α) / 2) ^ 8 =
        ∑ k ∈ Finset.range 9, ∑ j ∈ Finset.range (k + 1),
          ((Nat.choose 8 k * Nat.choose k j : ℂ) / (2 : ℂ) ^ k * α ^ j * (starRingEnd ℂ α) ^ (k - j)) *
            ((zeta ^ r.1) ^ j * (starRingEnd ℂ (zeta ^ r.1)) ^ (k - j)) := by
    intro r
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, div_pow, add_pow, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ k ∈ Finset.range 9,
      ∑ r : Fin 5, ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose 8 k * Nat.choose k j : ℂ) / (2 : ℂ) ^ k * α ^ j * (starRingEnd ℂ α) ^ (k - j)) *
          ((zeta ^ r.1) ^ j * (starRingEnd ℂ (zeta ^ r.1)) ^ (k - j)) =
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose 8 k * Nat.choose k j : ℂ) / (2 : ℂ) ^ k * α ^ j * (starRingEnd ℂ α) ^ (k - j)) *
          (∑ r : Fin 5, (zeta ^ r.1) ^ j * (starRingEnd ℂ (zeta ^ r.1)) ^ (k - j)) := by
    intro k _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl hswap]
  -- Evaluate the finite double sum over k in 0..8, j in 0..k
  have hterm : ∀ k j : ℕ,
      ∑ r : Fin 5, (zeta ^ r.1) ^ j * (starRingEnd ℂ (zeta ^ r.1)) ^ (k - j) =
        if (j + 4 * (k - j)) % 5 = 0 then (5 : ℂ) else 0 := by
    intro k j
    split_ifs with h
    · exact zeta_sum_pow_mul_five j (k - j) h
    · exact zeta_sum_pow_mul j (k - j) h
  simp_rw [hterm]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]
  ring

private def equiv95 : Fin 5 × Fin 19 ≃ Fin 95 :=
  finProdFinEquiv (m := 5) (n := 19)

-- Orbit point construction in EuclideanSpace ℝ (Fin 4) from 19 pairs (z_q, w_q) in ℂ × ℂ
private noncomputable def orbitPoint (z w : Fin 19 → ℂ) (idx : Fin 95) : EuclideanSpace ℝ (Fin 4) :=
  let rq := equiv95.symm idx
  let r : Fin 5 := rq.1
  let q : Fin 19 := rq.2
  let Z : ℂ := zeta ^ r.1 * z q
  let W : ℂ := zeta ^ r.1 * w q
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![Z.re, Z.im, W.re, W.im]

private lemma orbitPoint_norm_eq_one {z w : Fin 19 → ℂ}
    (hunit : ∀ q, z q * starRingEnd ℂ (z q) + w q * starRingEnd ℂ (w q) = 1) (idx : Fin 95) :
    ‖orbitPoint z w idx‖ = 1 := by
  have hsq : ‖orbitPoint z w idx‖ ^ 2 = 1 := by
    dsimp only [orbitPoint]
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    set rq := equiv95.symm idx
    set Z : ℂ := zeta ^ rq.1.1 * z rq.2
    set W : ℂ := zeta ^ rq.1.1 * w rq.2
    have hZ : Z.re ^ 2 + Z.im ^ 2 = Complex.normSq Z := by
      simp [Complex.normSq_apply, sq]
    have hW : W.re ^ 2 + W.im ^ 2 = Complex.normSq W := by
      simp [Complex.normSq_apply, sq]
    have hsum : Z.re ^ 2 + Z.im ^ 2 + W.re ^ 2 + W.im ^ 2 = Complex.normSq Z + Complex.normSq W := by
      linarith
    rw [hsum]
    have hZnorm : Complex.normSq Z = Complex.normSq (z rq.2) := by
      dsimp only [Z]
      rw [map_mul, map_pow, Complex.normSq_eq_norm_sq, norm_zeta]
      ring
    have hWnorm : Complex.normSq W = Complex.normSq (w rq.2) := by
      dsimp only [W]
      rw [map_mul, map_pow, Complex.normSq_eq_norm_sq, norm_zeta]
      ring
    rw [hZnorm, hWnorm]
    have hu := congrArg Complex.re (hunit rq.2)
    simp only [Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.one_re] at hu
    exact hu
  have hnn : 0 ≤ ‖orbitPoint z w idx‖ := norm_nonneg _
  nlinarith

private lemma orbitPoint_inner_cast (z w : Fin 19 → ℂ) (r1 r2 : Fin 5) (q1 q2 : Fin 19) :
    ((⟪orbitPoint z w (equiv95 (r1, q1)),
        orbitPoint z w (equiv95 (r2, q2))⟫ : ℝ) : ℂ) =
      (zeta ^ r1.1 * starRingEnd ℂ (zeta ^ r2.1) *
        (z q1 * starRingEnd ℂ (z q2) + w q1 * starRingEnd ℂ (w q2)) +
      starRingEnd ℂ (zeta ^ r1.1 * starRingEnd ℂ (zeta ^ r2.1)) *
        starRingEnd ℂ (z q1 * starRingEnd ℂ (z q2) + w q1 * starRingEnd ℂ (w q2))) / 2 := by
  dsimp only [orbitPoint]
  simp only [Equiv.symm_apply_apply]
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_four, WithLp.equiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  set Z1 : ℂ := zeta ^ r1.1 * z q1
  set W1 : ℂ := zeta ^ r1.1 * w q1
  set Z2 : ℂ := zeta ^ r2.1 * z q2
  set W2 : ℂ := zeta ^ r2.1 * w q2
  have hre : ((Z2.re * Z1.re + Z2.im * Z1.im + W2.re * W1.re + W2.im * W1.im : ℝ) : ℂ) =
      ((Z1 * starRingEnd ℂ Z2 + W1 * starRingEnd ℂ W2).re : ℂ) := by
    congr 1
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hre, Complex.re_eq_add_conj]
  have hfac : Z1 * starRingEnd ℂ Z2 + W1 * starRingEnd ℂ W2 =
      zeta ^ r1.1 * starRingEnd ℂ (zeta ^ r2.1) *
        (z q1 * starRingEnd ℂ (z q2) + w q1 * starRingEnd ℂ (w q2)) := by
    dsimp only [Z1, W1, Z2, W2]
    simp only [map_mul]
    ring
  rw [hfac, map_mul]

private lemma orbit_double_sum_shift (z w : Fin 19 → ℂ) (q1 q2 : Fin 19) :
    ∑ r1 : Fin 5, ∑ r2 : Fin 5,
      (1 + ((⟪orbitPoint z w (equiv95 (r1, q1)),
              orbitPoint z w (equiv95 (r2, q2))⟫ : ℝ) : ℂ)) ^ 8 =
    5 * ∑ r : Fin 5,
      (1 + (zeta ^ r.1 * (z q1 * starRingEnd ℂ (z q2) + w q1 * starRingEnd ℂ (w q2)) +
        starRingEnd ℂ (zeta ^ r.1) *
          starRingEnd ℂ (z q1 * starRingEnd ℂ (z q2) + w q1 * starRingEnd ℂ (w q2))) / 2) ^ 8 := by
  let α := z q1 * starRingEnd ℂ (z q2) + w q1 * starRingEnd ℂ (w q2)
  have hterm : ∀ r1 r2 : Fin 5,
      zeta ^ r1.1 * starRingEnd ℂ (zeta ^ r2.1) = zeta ^ ((r1 - r2 : Fin 5).1) := by
    intro r1 r2
    rw [map_pow, conj_zeta_eq_pow_four, ← pow_mul, ← pow_add]
    have hmod : (r1.1 + 4 * r2.1) % 5 = (r1 - r2 : Fin 5).1 := by
      fin_cases r1 <;> fin_cases r2 <;> decide
    conv_lhs => rw [← Nat.div_add_mod (r1.1 + 4 * r2.1) 5]
    rw [pow_add, pow_mul, zeta_pow_five, one_pow, one_mul, hmod]
  have hinner : ∀ r2 : Fin 5,
      ∑ r1 : Fin 5,
        (1 + ((⟪orbitPoint z w (equiv95 (r1, q1)),
                orbitPoint z w (equiv95 (r2, q2))⟫ : ℝ) : ℂ)) ^ 8 =
      ∑ r : Fin 5, (1 + (zeta ^ r.1 * α + starRingEnd ℂ (zeta ^ r.1) * starRingEnd ℂ α) / 2) ^ 8 := by
    intro r2
    simp_rw [orbitPoint_inner_cast, hterm]
    exact Fintype.sum_equiv (Equiv.subRight r2) _ _ (fun _ => rfl)
  rw [Finset.sum_comm]
  simp_rw [hinner]
  dsimp only [α]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

-- Algebraic hypothesis matching our 52 real equations (4 real + 24 complex)
private structure DesignEqs (z w : Fin 19 → ℂ) : Prop where
  unit : ∀ q, z q * starRingEnd ℂ (z q) + w q * starRingEnd ℂ (w q) = 1
  even_t0 : ∀ s : ℕ, 1 ≤ s → s ≤ 4 →
    ∑ q : Fin 19, (z q * starRingEnd ℂ (z q)) ^ s = (19 : ℂ) / (s + 1 : ℂ)
  even_tpos : ∀ t s : ℕ, 1 ≤ t → s + t ≤ 4 →
    ∑ q : Fin 19, (z q) ^ (s + t) * (starRingEnd ℂ (z q)) ^ s * (starRingEnd ℂ (w q)) ^ t = 0
  odd5 : ∀ a : ℕ, a ≤ 5 →
    ∑ q : Fin 19, (z q) ^ a * (w q) ^ (5 - a) = 0
  odd7a : ∀ a : ℕ, a ≤ 6 →
    ∑ q : Fin 19, (z q) ^ a * starRingEnd ℂ (z q) * (w q) ^ (6 - a) = 0
  odd7b : ∑ q : Fin 19, (z q) ^ 6 * starRingEnd ℂ (w q) = 0

private lemma even_tpos_conj {z w : Fin 19 → ℂ} (h : DesignEqs z w) {t s : ℕ}
    (ht : 1 ≤ t) (hst : s + t ≤ 4) :
    ∑ q : Fin 19, (z q) ^ s * (starRingEnd ℂ (z q)) ^ (s + t) * (w q) ^ t = 0 := by
  have hc := congrArg (starRingEnd ℂ) (h.even_tpos t s ht hst)
  rw [map_sum, map_zero] at hc
  refine Eq.trans ?_ hc
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

-- Helper: sum_a (z_a)^j (zb_a)^k (w_a)^(m-j) (wb_a)^(m-k) for j ≠ k vanishes when m ≤ 4!
private lemma offdiag_sum_zero {z w : Fin 19 → ℂ} (h : DesignEqs z w)
    {m j k : ℕ} (hm : m ≤ 4) (hj : j ≤ m) (hk : k ≤ m) (hjk : j ≠ k) :
    ∑ q : Fin 19, (z q) ^ j * (starRingEnd ℂ (z q)) ^ k * (w q) ^ (m - j) * (starRingEnd ℂ (w q)) ^ (m - k) = 0 := by
  -- Use w * wb = 1 - z * zb to eliminate min(m - j, m - k) copies of w * wb!
  have hw : ∀ q, w q * starRingEnd ℂ (w q) = 1 - z q * starRingEnd ℂ (z q) := fun q => by
    have := h.unit q; linear_combination this
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · -- j < k => m - k < m - j, let t = k - j >= 1, r = m - k, so (m - j) = r + t
    set t := k - j
    set r := m - k
    have ht1 : 1 ≤ t := by omega
    have hsplit : ∀ q : Fin 19,
        (z q) ^ j * (starRingEnd ℂ (z q)) ^ k * (w q) ^ (m - j) * (starRingEnd ℂ (w q)) ^ (m - k) =
        ∑ l ∈ Finset.range (r + 1),
          ((-1 : ℂ) ^ l * (Nat.choose r l : ℂ)) *
            ((z q) ^ (j + l) * (starRingEnd ℂ (z q)) ^ (j + l + t) * (w q) ^ t) := by
      intro q
      have hmj : m - j = r + t := by omega
      have hmk : m - k = r := rfl
      have hk_eq : k = j + t := by omega
      rw [hmk, hmj, hk_eq, pow_add (w q) r t]
      have h1 : (z q) ^ j * (starRingEnd ℂ (z q)) ^ (j + t) * ((w q) ^ r * (w q) ^ t) * (starRingEnd ℂ (w q)) ^ r =
          (z q) ^ j * (starRingEnd ℂ (z q)) ^ (j + t) * (w q) ^ t * (w q * starRingEnd ℂ (w q)) ^ r := by
        rw [mul_pow]; ring
      rw [h1, hw q, sub_eq_add_neg, add_comm (1 : ℂ), add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, mul_pow, pow_add, pow_add, pow_add]
      ring
    rw [Finset.sum_congr rfl fun q _ => hsplit q]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [← Finset.mul_sum]
    have hl_le : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [even_tpos_conj h ht1 (by omega : j + l + t ≤ 4), mul_zero]
  · -- k < j => m - j < m - k, let t = j - k >= 1, r = m - j, so (m - k) = r + t
    set t := j - k
    set r := m - j
    have ht1 : 1 ≤ t := by omega
    have hsplit : ∀ q : Fin 19,
        (z q) ^ j * (starRingEnd ℂ (z q)) ^ k * (w q) ^ (m - j) * (starRingEnd ℂ (w q)) ^ (m - k) =
        ∑ l ∈ Finset.range (r + 1),
          ((-1 : ℂ) ^ l * (Nat.choose r l : ℂ)) *
            ((z q) ^ (k + l + t) * (starRingEnd ℂ (z q)) ^ (k + l) * (starRingEnd ℂ (w q)) ^ t) := by
      intro q
      have hmk : m - k = r + t := by omega
      have hmj : m - j = r := rfl
      have hj_eq : j = k + t := by omega
      rw [hmj, hmk, hj_eq, pow_add (starRingEnd ℂ (w q)) r t]
      have h1 : (z q) ^ (k + t) * (starRingEnd ℂ (z q)) ^ k * (w q) ^ r *
            ((starRingEnd ℂ (w q)) ^ r * (starRingEnd ℂ (w q)) ^ t) =
          (z q) ^ (k + t) * (starRingEnd ℂ (z q)) ^ k * (starRingEnd ℂ (w q)) ^ t *
            (w q * starRingEnd ℂ (w q)) ^ r := by
        rw [mul_pow]; ring
      rw [h1, hw q, sub_eq_add_neg, add_comm (1 : ℂ), add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, mul_pow, pow_add, pow_add, pow_add]
      ring
    rw [Finset.sum_congr rfl fun q _ => hsplit q]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [← Finset.mul_sum]
    have hl_le : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [h.even_tpos t (k + l) ht1 (by omega : k + l + t ≤ 4), mul_zero]

-- Helper: double sum of (z_a zb_b + w_a wb_b)^p * (zb_a z_b + wb_a w_b)^q factorizes!
private lemma double_sum_factor (z w : Fin 19 → ℂ) (p q : ℕ) :
    ∑ a : Fin 19, ∑ b : Fin 19,
      (z a * starRingEnd ℂ (z b) + w a * starRingEnd ℂ (w b)) ^ p *
      (starRingEnd ℂ (z a * starRingEnd ℂ (z b) + w a * starRingEnd ℂ (w b))) ^ q =
    ∑ j ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (q + 1),
      (Nat.choose p j * Nat.choose q k : ℂ) *
      (∑ a : Fin 19, (z a) ^ j * (starRingEnd ℂ (z a)) ^ k * (w a) ^ (p - j) * (starRingEnd ℂ (w a)) ^ (q - k)) *
      (∑ b : Fin 19, (starRingEnd ℂ (z b)) ^ j * (z b) ^ k * (starRingEnd ℂ (w b)) ^ (p - j) * (w b) ^ (q - k)) := by
  have hexp : ∀ a b : Fin 19,
      (z a * starRingEnd ℂ (z b) + w a * starRingEnd ℂ (w b)) ^ p *
      (starRingEnd ℂ (z a * starRingEnd ℂ (z b) + w a * starRingEnd ℂ (w b))) ^ q =
      ∑ j ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (q + 1),
        (Nat.choose p j * Nat.choose q k : ℂ) *
        ((z a) ^ j * (starRingEnd ℂ (z a)) ^ k * (w a) ^ (p - j) * (starRingEnd ℂ (w a)) ^ (q - k)) *
        ((starRingEnd ℂ (z b)) ^ j * (z b) ^ k * (starRingEnd ℂ (w b)) ^ (p - j) * (w b) ^ (q - k)) := by
    intro a b
    have hconj : starRingEnd ℂ (z a * starRingEnd ℂ (z b) + w a * starRingEnd ℂ (w b)) =
        starRingEnd ℂ (z a) * z b + starRingEnd ℂ (w a) * w b := by
      simp [map_add, map_mul]
    rw [hconj, add_pow, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_pow]
    ring
  simp_rw [hexp]
  -- Swap sums: ∑ a ∑ b ∑ j ∑ k => ∑ j ∑ k ∑ a ∑ b
  let F := fun (a b : Fin 19) (j k : ℕ) =>
    (Nat.choose p j * Nat.choose q k : ℂ) *
    ((z a) ^ j * (starRingEnd ℂ (z a)) ^ k * (w a) ^ (p - j) * (starRingEnd ℂ (w a)) ^ (q - k)) *
    ((starRingEnd ℂ (z b)) ^ j * (z b) ^ k * (starRingEnd ℂ (w b)) ^ (p - j) * (w b) ^ (q - k))
  change ∑ a : Fin 19, ∑ b : Fin 19, ∑ j ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (q + 1), F a b j k = _
  have hswap1 : ∀ a : Fin 19,
      ∑ b : Fin 19, ∑ j ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (q + 1), F a b j k =
      ∑ j ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (q + 1), ∑ b : Fin 19, F a b j k := fun a => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [F]
  rw [Finset.mul_sum (s := Finset.univ) (a := (Nat.choose p j * Nat.choose q k : ℂ)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

private lemma diag_moment_eval {z w : Fin 19 → ℂ} (h : DesignEqs z w) :
    let u := fun q : Fin 19 => z q * starRingEnd ℂ (z q)
    (∑ _q : Fin 19, (1 : ℂ)) = 19 ∧
    (∑ q : Fin 19, u q) = 19 / 2 ∧
    (∑ q : Fin 19, (u q) ^ 2) = 19 / 3 ∧
    (∑ q : Fin 19, (u q) ^ 3) = 19 / 4 ∧
    (∑ q : Fin 19, (u q) ^ 4) = 19 / 5 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · have h1 := h.even_t0 1 (by omega) (by omega); norm_num at h1; exact h1
  · have h2 := h.even_t0 2 (by omega) (by omega); norm_num at h2; exact h2
  · have h3 := h.even_t0 3 (by omega) (by omega); norm_num at h3; exact h3
  · have h4 := h.even_t0 4 (by omega) (by omega); norm_num at h4; exact h4

private lemma diag_prod_sum {z w : Fin 19 → ℂ} (h : DesignEqs z w) (m : ℕ) (hm : 1 ≤ m) (hm4 : m ≤ 4) :
    ∑ a : Fin 19, ∑ b : Fin 19,
      ((z a * starRingEnd ℂ (z b) + w a * starRingEnd ℂ (w b)) *
        starRingEnd ℂ (z a * starRingEnd ℂ (z b) + w a * starRingEnd ℂ (w b))) ^ m =
    (19 : ℂ) ^ 2 / (m + 1 : ℂ) := by
  simp_rw [mul_pow]
  rw [double_sum_factor z w m m]
  have hoff : ∀ j ∈ Finset.range (m + 1),
      ∑ k ∈ Finset.range (m + 1),
        (Nat.choose m j * Nat.choose m k : ℂ) *
        (∑ a : Fin 19, (z a) ^ j * (starRingEnd ℂ (z a)) ^ k * (w a) ^ (m - j) * (starRingEnd ℂ (w a)) ^ (m - k)) *
        (∑ b : Fin 19, (starRingEnd ℂ (z b)) ^ j * (z b) ^ k * (starRingEnd ℂ (w b)) ^ (m - j) * (w b) ^ (m - k)) =
      (Nat.choose m j : ℂ) ^ 2 *
        (∑ a : Fin 19, (z a * starRingEnd ℂ (z a)) ^ j * (1 - z a * starRingEnd ℂ (z a)) ^ (m - j)) ^ 2 := by
    intro j hj
    rw [Finset.sum_eq_single j]
    · have h1 : ∀ a : Fin 19,
          (z a) ^ j * (starRingEnd ℂ (z a)) ^ j * (w a) ^ (m - j) * (starRingEnd ℂ (w a)) ^ (m - j) =
          (z a * starRingEnd ℂ (z a)) ^ j * (1 - z a * starRingEnd ℂ (z a)) ^ (m - j) := fun a => by
        have hw : w a * starRingEnd ℂ (w a) = 1 - z a * starRingEnd ℂ (z a) := by
          have := h.unit a; linear_combination this
        rw [← hw, mul_pow, mul_pow]; ring
      have h2 : ∀ b : Fin 19,
          (starRingEnd ℂ (z b)) ^ j * (z b) ^ j * (starRingEnd ℂ (w b)) ^ (m - j) * (w b) ^ (m - j) =
          (z b * starRingEnd ℂ (z b)) ^ j * (1 - z b * starRingEnd ℂ (z b)) ^ (m - j) := fun b => by
        have hw : w b * starRingEnd ℂ (w b) = 1 - z b * starRingEnd ℂ (z b) := by
          have := h.unit b; linear_combination this
        rw [← hw, mul_pow, mul_pow]; ring
      simp_rw [h1, h2]; ring
    · intro k hk hkj
      rw [offdiag_sum_zero h hm4 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkj.symm, mul_zero, zero_mul]
    · intro hnj; exact (hnj hj).elim
  rw [Finset.sum_congr rfl hoff]
  obtain ⟨h0, h1, h2, h3, h4⟩ := diag_moment_eval h
  have hcases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    rw [h1]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    have hs0 : ∑ a : Fin 19, (1 - z a * starRingEnd ℂ (z a)) ^ 2 = 19 / 3 := by
      have : ∀ a : Fin 19, (1 - z a * starRingEnd ℂ (z a)) ^ 2 =
          1 - 2 * (z a * starRingEnd ℂ (z a)) + (z a * starRingEnd ℂ (z a)) ^ 2 := fun _ => by ring
      simp_rw [this]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h0, h1, h2]; ring
    have hs1 : ∑ a : Fin 19, z a * starRingEnd ℂ (z a) * (1 - z a * starRingEnd ℂ (z a)) = 19 / 6 := by
      have : ∀ a : Fin 19, z a * starRingEnd ℂ (z a) * (1 - z a * starRingEnd ℂ (z a)) =
          z a * starRingEnd ℂ (z a) - (z a * starRingEnd ℂ (z a)) ^ 2 := fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib]
      rw [h1, h2]; ring
    rw [hs0, hs1, h2]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    have hs0 : ∑ a : Fin 19, (1 - z a * starRingEnd ℂ (z a)) ^ 3 = 19 / 4 := by
      have : ∀ a : Fin 19, (1 - z a * starRingEnd ℂ (z a)) ^ 3 =
          1 - 3 * (z a * starRingEnd ℂ (z a)) + 3 * (z a * starRingEnd ℂ (z a)) ^ 2 -
            (z a * starRingEnd ℂ (z a)) ^ 3 := fun _ => by ring
      simp_rw [this]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h0, h1, h2, h3]; ring
    have hs1 : ∑ a : Fin 19, z a * starRingEnd ℂ (z a) * (1 - z a * starRingEnd ℂ (z a)) ^ 2 = 19 / 12 := by
      have : ∀ a : Fin 19, z a * starRingEnd ℂ (z a) * (1 - z a * starRingEnd ℂ (z a)) ^ 2 =
          z a * starRingEnd ℂ (z a) - 2 * (z a * starRingEnd ℂ (z a)) ^ 2 +
            (z a * starRingEnd ℂ (z a)) ^ 3 := fun _ => by ring
      simp_rw [this]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, h2, h3]; ring
    have hs2 : ∑ a : Fin 19, (z a * starRingEnd ℂ (z a)) ^ 2 * (1 - z a * starRingEnd ℂ (z a)) = 19 / 12 := by
      have : ∀ a : Fin 19, (z a * starRingEnd ℂ (z a)) ^ 2 * (1 - z a * starRingEnd ℂ (z a)) =
          (z a * starRingEnd ℂ (z a)) ^ 2 - (z a * starRingEnd ℂ (z a)) ^ 3 := fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib]
      rw [h2, h3]; ring
    rw [hs0, hs1, hs2, h3]; ring
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    have hs0 : ∑ a : Fin 19, (1 - z a * starRingEnd ℂ (z a)) ^ 4 = 19 / 5 := by
      have : ∀ a : Fin 19, (1 - z a * starRingEnd ℂ (z a)) ^ 4 =
          1 - 4 * (z a * starRingEnd ℂ (z a)) + 6 * (z a * starRingEnd ℂ (z a)) ^ 2 -
            4 * (z a * starRingEnd ℂ (z a)) ^ 3 + (z a * starRingEnd ℂ (z a)) ^ 4 := fun _ => by ring
      simp_rw [this]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h0, h1, h2, h3, h4]; ring
    have hs1 : ∑ a : Fin 19, z a * starRingEnd ℂ (z a) * (1 - z a * starRingEnd ℂ (z a)) ^ 3 = 19 / 20 := by
      have : ∀ a : Fin 19, z a * starRingEnd ℂ (z a) * (1 - z a * starRingEnd ℂ (z a)) ^ 3 =
          z a * starRingEnd ℂ (z a) - 3 * (z a * starRingEnd ℂ (z a)) ^ 2 +
            3 * (z a * starRingEnd ℂ (z a)) ^ 3 - (z a * starRingEnd ℂ (z a)) ^ 4 := fun _ => by ring
      simp_rw [this]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h1, h2, h3, h4]; ring
    have hs2 : ∑ a : Fin 19, (z a * starRingEnd ℂ (z a)) ^ 2 * (1 - z a * starRingEnd ℂ (z a)) ^ 2 = 19 / 30 := by
      have : ∀ a : Fin 19, (z a * starRingEnd ℂ (z a)) ^ 2 * (1 - z a * starRingEnd ℂ (z a)) ^ 2 =
          (z a * starRingEnd ℂ (z a)) ^ 2 - 2 * (z a * starRingEnd ℂ (z a)) ^ 3 +
            (z a * starRingEnd ℂ (z a)) ^ 4 := fun _ => by ring
      simp_rw [this]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h2, h3, h4]; ring
    have hs3 : ∑ a : Fin 19, (z a * starRingEnd ℂ (z a)) ^ 3 * (1 - z a * starRingEnd ℂ (z a)) = 19 / 20 := by
      have : ∀ a : Fin 19, (z a * starRingEnd ℂ (z a)) ^ 3 * (1 - z a * starRingEnd ℂ (z a)) =
          (z a * starRingEnd ℂ (z a)) ^ 3 - (z a * starRingEnd ℂ (z a)) ^ 4 := fun _ => by ring
      simp_rw [this, Finset.sum_sub_distrib]
      rw [h3, h4]; ring
    rw [hs0, hs1, hs2, hs3, h4]; ring

private lemma odd5_double_sum {z w : Fin 19 → ℂ} (h : DesignEqs z w) :
    ∑ a : Fin 19, ∑ b : Fin 19,
      (z a * starRingEnd ℂ (z b) + w a * starRingEnd ℂ (w b)) ^ 5 = 0 := by
  have h1 := double_sum_factor z w 5 0
  simp only [pow_zero, mul_one] at h1
  rw [h1]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj5 : j ≤ 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
    Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one]
  rw [h.odd5 j hj5, mul_zero, zero_mul]

private lemma odd7_double_sum {z w : Fin 19 → ℂ} (h : DesignEqs z w) :
    ∑ a : Fin 19, ∑ b : Fin 19,
      (z a * starRingEnd ℂ (z b) + w a * starRingEnd ℂ (w b)) ^ 6 *
      starRingEnd ℂ (z a * starRingEnd ℂ (z b) + w a * starRingEnd ℂ (w b)) = 0 := by
  have h1 := double_sum_factor z w 6 1
  simp only [pow_one] at h1
  rw [h1]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj6 : j ≤ 6 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  -- k = 0 and k = 1
  have hk1 : ∑ a : Fin 19,
      (z a) ^ j * (starRingEnd ℂ (z a)) ^ 1 * (w a) ^ (6 - j) * (starRingEnd ℂ (w a)) ^ (1 - 1) = 0 := by
    simp only [pow_one, Nat.sub_self, pow_zero, mul_one]
    exact h.odd7a j hj6
  have hk0 : ∑ a : Fin 19,
      (z a) ^ j * (starRingEnd ℂ (z a)) ^ 0 * (w a) ^ (6 - j) * (starRingEnd ℂ (w a)) ^ (1 - 0) = 0 := by
    simp only [pow_zero, mul_one, Nat.sub_zero, pow_one]
    by_cases hj_eq : j = 6
    · subst hj_eq; simpa using h.odd7b
    · have hj5 : j ≤ 5 := by omega
      have hrewrite : ∀ a : Fin 19,
          (z a) ^ j * (w a) ^ (6 - j) * starRingEnd ℂ (w a) =
          (z a) ^ j * (w a) ^ (5 - j) - (z a) ^ (j + 1) * starRingEnd ℂ (z a) * (w a) ^ (5 - j) := fun a => by
        have h6j : 6 - j = (5 - j) + 1 := by omega
        have hw : w a * starRingEnd ℂ (w a) = 1 - z a * starRingEnd ℂ (z a) := by
          have := h.unit a; linear_combination this
        rw [h6j, pow_succ, mul_assoc, mul_assoc, hw, pow_succ]
        ring
      simp_rw [hrewrite, Finset.sum_sub_distrib]
      have ha1 := h.odd5 j hj5
      have ha2 : ∑ a : Fin 19, (z a) ^ (j + 1) * starRingEnd ℂ (z a) * (w a) ^ (6 - (j + 1)) = 0 :=
        h.odd7a (j + 1) (by omega)
      have hsub : 6 - (j + 1) = 5 - j := by omega
      rw [hsub] at ha2
      rw [ha1, ha2, sub_self]
  rw [hk0, hk1]
  ring

private lemma energy_of_designEqs {z w : Fin 19 → ℂ} (h : DesignEqs z w) :
    128 * (∑ i : Fin 95, ∑ j : Fin 95, (1 + ⟪orbitPoint z w i, orbitPoint z w j⟫) ^ 8) =
      2431 * (95 : ℝ) ^ 2 := by
  have hC : ((128 * (∑ i : Fin 95, ∑ j : Fin 95, (1 + ⟪orbitPoint z w i, orbitPoint z w j⟫) ^ 8) : ℝ) : ℂ) =
      ((2431 * (95 : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    -- Reindex Fin 95 by Fin 5 × Fin 19
    have hreidx : ∑ i : Fin 95, ∑ j : Fin 95,
          (1 + ((⟪orbitPoint z w i, orbitPoint z w j⟫ : ℝ) : ℂ)) ^ 8 =
        ∑ q1 : Fin 19, ∑ q2 : Fin 19, ∑ r1 : Fin 5, ∑ r2 : Fin 5,
          (1 + ((⟪orbitPoint z w (equiv95 (r1, q1)),
                  orbitPoint z w (equiv95 (r2, q2))⟫ : ℝ) : ℂ)) ^ 8 := by
      let g : Fin 5 → Fin 19 → Fin 5 → Fin 19 → ℂ := fun r1 q1 r2 q2 =>
        (1 + ((⟪orbitPoint z w (equiv95 (r1, q1)),
                orbitPoint z w (equiv95 (r2, q2))⟫ : ℝ) : ℂ)) ^ 8
      calc ∑ i : Fin 95, ∑ j : Fin 95, (1 + ((⟪orbitPoint z w i, orbitPoint z w j⟫ : ℝ) : ℂ)) ^ 8
          = ∑ p1 : Fin 5 × Fin 19, ∑ p2 : Fin 5 × Fin 19, g p1.1 p1.2 p2.1 p2.2 := by
            rw [← Fintype.sum_equiv equiv95 _ _ (fun _ => rfl)]
            refine Finset.sum_congr rfl fun p1 _ => ?_
            exact (Fintype.sum_equiv equiv95 _ _ (fun _ => rfl)).symm
        _ = ∑ r1 : Fin 5, ∑ q1 : Fin 19, ∑ r2 : Fin 5, ∑ q2 : Fin 19, g r1 q1 r2 q2 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun q1 _ => Fintype.sum_prod_type _
        _ = ∑ q1 : Fin 19, ∑ r1 : Fin 5, ∑ q2 : Fin 19, ∑ r2 : Fin 5, g r1 q1 r2 q2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q1 _ => Finset.sum_congr rfl fun r1 _ => Finset.sum_comm
        _ = ∑ q1 : Fin 19, ∑ q2 : Fin 19, ∑ r1 : Fin 5, ∑ r2 : Fin 5, g r1 q1 r2 q2 := by
            refine Finset.sum_congr rfl fun q1 _ => Finset.sum_comm
    rw [hreidx]
    simp_rw [orbit_double_sum_shift, orbit_sum_eighth]
    -- Push sums inside and apply our 6 double-sum identities!
    have h0 : ∑ _a : Fin 19, ∑ _b : Fin 19, (1 : ℂ) = 19 ^ 2 := by norm_num
    have h1 := diag_prod_sum h 1 (by omega) (by omega)
    have h2 := diag_prod_sum h 2 (by omega) (by omega)
    have h3 := diag_prod_sum h 3 (by omega) (by omega)
    have h4 := diag_prod_sum h 4 (by omega) (by omega)
    have h5 := odd5_double_sum h
    have h5c : ∑ a : Fin 19, ∑ b : Fin 19,
        (starRingEnd ℂ (z a * starRingEnd ℂ (z b) + w a * starRingEnd ℂ (w b))) ^ 5 = 0 := by
      have hc := congrArg (starRingEnd ℂ) h5
      simpa [map_sum, map_pow] using hc
    have h7 := odd7_double_sum h
    have h7c : ∑ a : Fin 19, ∑ b : Fin 19,
        (z a * starRingEnd ℂ (z b) + w a * starRingEnd ℂ (w b)) *
        (starRingEnd ℂ (z a * starRingEnd ℂ (z b) + w a * starRingEnd ℂ (w b))) ^ 6 = 0 := by
      have hc := congrArg (starRingEnd ℂ) h7
      simp only [map_sum, map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply,
        map_zero] at hc
      rw [← hc]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, pow_one] at h1 ⊢
    rw [h0, h1, h2, h3, h4, h5, h5c, h7, h7c]
    norm_num
  exact Complex.ofReal_injective hC

private lemma orbitPoint_injective {z w : Fin 19 → ℂ}
    (hunit : ∀ q, z q * starRingEnd ℂ (z q) + w q * starRingEnd ℂ (w q) = 1)
    (hsep : ∀ q1 q2 : Fin 19, q1 < q2 →
      ((z q1 * starRingEnd ℂ (z q2) + w q1 * starRingEnd ℂ (w q2)) ^ 5).re < 1) :
    Function.Injective (orbitPoint z w) := by
  intro i j hij
  apply equiv95.symm.injective
  set p1 := equiv95.symm i
  set p2 := equiv95.symm j
  have hZ : zeta ^ p1.1.1 * z p1.2 = zeta ^ p2.1.1 * z p2.2 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) hij
    apply Complex.ext
    · simpa [orbitPoint, p1, p2] using h0
    · simpa [orbitPoint, p1, p2] using h1
  have hW : zeta ^ p1.1.1 * w p1.2 = zeta ^ p2.1.1 * w p2.2 := by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) hij
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) hij
    apply Complex.ext
    · simpa [orbitPoint, p1, p2] using h2
    · simpa [orbitPoint, p1, p2] using h3
  have hq : p1.2 = p2.2 := by
    by_contra hne
    have halpha : (z p1.2 * starRingEnd ℂ (z p2.2) + w p1.2 * starRingEnd ℂ (w p2.2)) ^ 5 = 1 := by
      have hmul : zeta ^ p1.1.1 * (z p1.2 * starRingEnd ℂ (z p2.2) + w p1.2 * starRingEnd ℂ (w p2.2)) =
          zeta ^ p2.1.1 := by
        calc zeta ^ p1.1.1 * (z p1.2 * starRingEnd ℂ (z p2.2) + w p1.2 * starRingEnd ℂ (w p2.2))
            = (zeta ^ p1.1.1 * z p1.2) * starRingEnd ℂ (z p2.2) +
              (zeta ^ p1.1.1 * w p1.2) * starRingEnd ℂ (w p2.2) := by ring
          _ = (zeta ^ p2.1.1 * z p2.2) * starRingEnd ℂ (z p2.2) +
              (zeta ^ p2.1.1 * w p2.2) * starRingEnd ℂ (w p2.2) := by rw [hZ, hW]
          _ = zeta ^ p2.1.1 * (z p2.2 * starRingEnd ℂ (z p2.2) + w p2.2 * starRingEnd ℂ (w p2.2)) := by ring
          _ = zeta ^ p2.1.1 := by rw [hunit p2.2, mul_one]
      have hpow := congrArg (· ^ 5) hmul
      rw [mul_pow, ← pow_mul, mul_comm p1.1.1 5, pow_mul, zeta_pow_five, one_pow, one_mul,
        ← pow_mul, mul_comm p2.1.1 5, pow_mul, zeta_pow_five, one_pow] at hpow
      exact hpow
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt1 := hsep p1.2 p2.2 hlt
      rw [halpha, Complex.one_re] at hlt1
      exact lt_irrefl 1 hlt1
    · have hconj : (z p2.2 * starRingEnd ℂ (z p1.2) + w p2.2 * starRingEnd ℂ (w p1.2)) ^ 5 = 1 := by
        have hc := congrArg (starRingEnd ℂ) halpha
        simp only [map_pow, map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
          map_one] at hc
        rw [← hc]; congr 1; ring
      have hlt1 := hsep p2.2 p1.2 hgt
      rw [hconj, Complex.one_re] at hlt1
      exact lt_irrefl 1 hlt1
  have hr : p1.1 = p2.1 := by
    rw [hq] at hZ hW
    have hpow_eq : zeta ^ p1.1.1 = zeta ^ p2.1.1 := by
      have hnz : z p2.2 ≠ 0 ∨ w p2.2 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hu := hunit p2.2
        rw [hall.1, hall.2] at hu
        norm_num at hu
      rcases hnz with hz | hw
      · exact mul_right_cancel₀ hz hZ
      · exact mul_right_cancel₀ hw hW
    by_contra hrne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrne) with hlt | hgt
    · have hd : zeta ^ (p2.1.1 - p1.1.1) = 1 := by
        have h1 : zeta ^ p1.1.1 * zeta ^ (p2.1.1 - p1.1.1) = zeta ^ p1.1.1 * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, hpow_eq]
        have hne0 : zeta ^ p1.1.1 ≠ 0 := by
          apply pow_ne_zero; intro h0; have hnz := norm_zeta; rw [h0, norm_zero] at hnz; norm_num at hnz
        exact mul_left_cancel₀ hne0 h1
      exact zeta_pow_ne_one (by omega) (by have := p2.1.2; omega) hd
    · have hd : zeta ^ (p1.1.1 - p2.1.1) = 1 := by
        have h1 : zeta ^ p2.1.1 * zeta ^ (p1.1.1 - p2.1.1) = zeta ^ p2.1.1 * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, ← hpow_eq]
        have hne0 : zeta ^ p2.1.1 ≠ 0 := by
          apply pow_ne_zero; intro h0; have hnz := norm_zeta; rw [h0, norm_zero] at hnz; norm_num at hnz
        exact mul_left_cancel₀ hne0 h1
      exact zeta_pow_ne_one (by omega) (by have := p1.1.2; omega) hd
  exact Prod.ext hr hq


-- ============================================================================
-- Section 2: Unrolled Int Matrix/Vector Infrastructure & Real-Int Bridge
-- ============================================================================

private structure V10 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  x4 : Int
  x5 : Int
  x6 : Int
  x7 : Int
  x8 : Int
  x9 : Int

private structure V70 where
  b0 : V10
  b1 : V10
  b2 : V10
  b3 : V10
  b4 : V10
  b5 : V10
  b6 : V10

private structure M10 where
  c0 : V70
  c1 : V70
  c2 : V70
  c3 : V70
  c4 : V70
  c5 : V70
  c6 : V70
  c7 : V70
  c8 : V70
  c9 : V70

private structure M70 where
  m0 : M10
  m1 : M10
  m2 : M10
  m3 : M10
  m4 : M10
  m5 : M10
  m6 : M10

private def V10.get (v : V10) (j : Fin 10) : Int :=
  match j.1 with
  | 0 => v.x0
  | 1 => v.x1
  | 2 => v.x2
  | 3 => v.x3
  | 4 => v.x4
  | 5 => v.x5
  | 6 => v.x6
  | 7 => v.x7
  | 8 => v.x8
  | _ => v.x9

private def V70.getBlock (v : V70) (b : Fin 7) : V10 :=
  match b.1 with
  | 0 => v.b0
  | 1 => v.b1
  | 2 => v.b2
  | 3 => v.b3
  | 4 => v.b4
  | 5 => v.b5
  | _ => v.b6

private def V70.get (v : V70) (k : Fin 70) : Int :=
  (v.getBlock ⟨k.1 / 10, by omega⟩).get ⟨k.1 % 10, by omega⟩

private def M10.getRow (m : M10) (j : Fin 10) : V70 :=
  match j.1 with
  | 0 => m.c0
  | 1 => m.c1
  | 2 => m.c2
  | 3 => m.c3
  | 4 => m.c4
  | 5 => m.c5
  | 6 => m.c6
  | 7 => m.c7
  | 8 => m.c8
  | _ => m.c9

private def M70.getBlock (M : M70) (b : Fin 7) : M10 :=
  match b.1 with
  | 0 => M.m0
  | 1 => M.m1
  | 2 => M.m2
  | 3 => M.m3
  | 4 => M.m4
  | 5 => M.m5
  | _ => M.m6

private def M70.getRow (M : M70) (i : Fin 70) : V70 :=
  (M.getBlock ⟨i.1 / 10, by omega⟩).getRow ⟨i.1 % 10, by omega⟩

private def M70.get (M : M70) (i j : Fin 70) : Int :=
  (M.getRow i).get j

private def dot10 (a b : V10) : Int :=
  a.x0 * b.x0 + a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3 + a.x4 * b.x4 +
  a.x5 * b.x5 + a.x6 * b.x6 + a.x7 * b.x7 + a.x8 * b.x8 + a.x9 * b.x9

private def dot70 (a b : V70) : Int :=
  dot10 a.b0 b.b0 + dot10 a.b1 b.b1 + dot10 a.b2 b.b2 + dot10 a.b3 b.b3 +
  dot10 a.b4 b.b4 + dot10 a.b5 b.b5 + dot10 a.b6 b.b6

private def errBlock (i base scale : Nat) (row : V70) (m : M10) : Nat :=
  (dot70 row m.c0 - (if i == base     then (scale : Int) else 0)).natAbs +
  (dot70 row m.c1 - (if i == base + 1 then (scale : Int) else 0)).natAbs +
  (dot70 row m.c2 - (if i == base + 2 then (scale : Int) else 0)).natAbs +
  (dot70 row m.c3 - (if i == base + 3 then (scale : Int) else 0)).natAbs +
  (dot70 row m.c4 - (if i == base + 4 then (scale : Int) else 0)).natAbs +
  (dot70 row m.c5 - (if i == base + 5 then (scale : Int) else 0)).natAbs +
  (dot70 row m.c6 - (if i == base + 6 then (scale : Int) else 0)).natAbs +
  (dot70 row m.c7 - (if i == base + 7 then (scale : Int) else 0)).natAbs +
  (dot70 row m.c8 - (if i == base + 8 then (scale : Int) else 0)).natAbs +
  (dot70 row m.c9 - (if i == base + 9 then (scale : Int) else 0)).natAbs

private def errRow (i scale : Nat) (row : V70) (M : M70) : Nat :=
  errBlock i 0  scale row M.m0 + errBlock i 10 scale row M.m1 +
  errBlock i 20 scale row M.m2 + errBlock i 30 scale row M.m3 +
  errBlock i 40 scale row M.m4 + errBlock i 50 scale row M.m5 +
  errBlock i 60 scale row M.m6

private def absBlock (k : Fin 70) (m : M10) : Nat :=
  (m.c0.get k).natAbs + (m.c1.get k).natAbs + (m.c2.get k).natAbs +
  (m.c3.get k).natAbs + (m.c4.get k).natAbs + (m.c5.get k).natAbs +
  (m.c6.get k).natAbs + (m.c7.get k).natAbs + (m.c8.get k).natAbs +
  (m.c9.get k).natAbs

private def rowSumA (k : Fin 70) (M : M70) : Nat :=
  absBlock k M.m0 + absBlock k M.m1 + absBlock k M.m2 + absBlock k M.m3 +
  absBlock k M.m4 + absBlock k M.m5 + absBlock k M.m6

private def equiv70 : Fin 7 × Fin 10 ≃ Fin 70 :=
  finProdFinEquiv (m := 7) (n := 10)

private lemma equiv70_val (b : Fin 7) (j : Fin 10) :
    (equiv70 (b, j)).1 = 10 * b.1 + j.1 := by
  dsimp only [equiv70, finProdFinEquiv]
  simp only [Equiv.coe_fn_mk, Fin.val_mk]
  omega

private lemma sum70_eq (f : Fin 70 → ℝ) :
    ∑ k : Fin 70, f k = ∑ b : Fin 7, ∑ j : Fin 10, f (equiv70 (b, j)) := by
  rw [← Fintype.sum_equiv equiv70 _ _ (fun _ => rfl), Fintype.sum_prod_type]

private lemma V70_get_equiv70 (v : V70) (b : Fin 7) (j : Fin 10) :
    v.get (equiv70 (b, j)) = (v.getBlock b).get j := by
  dsimp only [V70.get]
  have hv := equiv70_val b j
  have hdiv : (equiv70 (b, j)).1 / 10 = b.1 := by rw [hv]; omega
  have hmod : (equiv70 (b, j)).1 % 10 = j.1 := by rw [hv]; omega
  have hb : (⟨(equiv70 (b, j)).1 / 10, by omega⟩ : Fin 7) = b := Fin.ext hdiv
  have hj : (⟨(equiv70 (b, j)).1 % 10, by omega⟩ : Fin 10) = j := Fin.ext hmod
  rw [hb, hj]

private lemma M70_getRow_equiv70 (M : M70) (b : Fin 7) (j : Fin 10) :
    M.getRow (equiv70 (b, j)) = (M.getBlock b).getRow j := by
  dsimp only [M70.getRow]
  have hv := equiv70_val b j
  have hdiv : (equiv70 (b, j)).1 / 10 = b.1 := by rw [hv]; omega
  have hmod : (equiv70 (b, j)).1 % 10 = j.1 := by rw [hv]; omega
  have hb : (⟨(equiv70 (b, j)).1 / 10, by omega⟩ : Fin 7) = b := Fin.ext hdiv
  have hj : (⟨(equiv70 (b, j)).1 % 10, by omega⟩ : Fin 10) = j := Fin.ext hmod
  rw [hb, hj]

private lemma dot10_eq_sum (a b : V10) :
    (dot10 a b : ℝ) = ∑ j : Fin 10, (a.get j : ℝ) * (b.get j : ℝ) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.isValue,
    add_zero, V10.get, dot10]
  push_cast
  ring

private lemma dot70_eq_sum (a b : V70) :
    (dot70 a b : ℝ) = ∑ k : Fin 70, (a.get k : ℝ) * (b.get k : ℝ) := by
  rw [sum70_eq]
  simp_rw [V70_get_equiv70, ← dot10_eq_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.isValue,
    add_zero, V70.getBlock, dot70]
  push_cast
  ring

private lemma natAbs_cast_real (z : Int) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

private lemma errBlock_eq_sum (i : Fin 70) (b : Fin 7) (scale : Nat) (row : V70) (m : M10) :
    (errBlock i.1 (10 * b.1) scale row m : ℝ) =
      ∑ j : Fin 10, |(dot70 row (m.getRow j) : ℝ) -
        (if i = equiv70 (b, j) then (scale : ℝ) else 0)| := by
  have hiff : ∀ j : Fin 10, (i.1 == 10 * b.1 + j.1) = decide (i = equiv70 (b, j)) := fun j => by
    have hv := equiv70_val b j
    by_cases h : i = equiv70 (b, j)
    · subst h; simp [hv]
    · have hne : i.1 ≠ 10 * b.1 + j.1 := fun heq => h (Fin.ext (by omega))
      simp [h, hne]
  have hterm : ∀ j : Fin 10,
      (((dot70 row (m.getRow j) - (if i.1 == 10 * b.1 + j.1 then (scale : Int) else 0)).natAbs : Nat) : ℝ) =
      |(dot70 row (m.getRow j) : ℝ) - (if i = equiv70 (b, j) then (scale : ℝ) else 0)| := fun j => by
    rw [natAbs_cast_real, hiff j]
    by_cases h : i = equiv70 (b, j) <;> simp [h]
  simp_rw [← hterm]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.isValue,
    add_zero, M10.getRow, errBlock]
  push_cast
  ring

private lemma errRow_eq_sum (i : Fin 70) (scale : Nat) (row : V70) (M : M70) :
    (errRow i.1 scale row M : ℝ) =
      ∑ j : Fin 70, |(dot70 row (M.getRow j) : ℝ) - (if i = j then (scale : ℝ) else 0)| := by
  rw [sum70_eq]
  simp_rw [M70_getRow_equiv70, ← errBlock_eq_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.isValue,
    add_zero, M70.getBlock, errRow]
  push_cast
  ring

private lemma absBlock_eq_sum (k : Fin 70) (m : M10) :
    (absBlock k m : ℝ) = ∑ j : Fin 10, |((m.getRow j).get k : ℝ)| := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.isValue,
    add_zero, M10.getRow, absBlock]
  push_cast
  simp_rw [natAbs_cast_real]
  ring

private lemma rowSumA_eq_sum (k : Fin 70) (M : M70) :
    (rowSumA k M : ℝ) = ∑ j : Fin 70, |((M.getRow j).get k : ℝ)| := by
  rw [sum70_eq]
  simp_rw [M70_getRow_equiv70, ← absBlock_eq_sum]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Fin.isValue,
    add_zero, M70.getBlock, rowSumA]
  push_cast
  ring

-- ============================================================================
-- Section 3: Complex Int Arithmetic, 52 Harmonic Equations, F_real & DF_real
-- ============================================================================

private abbrev CInt := Int × Int

private def cadd (x y : CInt) : CInt := (x.1 + y.1, x.2 + y.2)
private def csub (x y : CInt) : CInt := (x.1 - y.1, x.2 - y.2)
private def cmul (x y : CInt) : CInt := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
private def cconj (x : CInt) : CInt := (x.1, -x.2)
private def csmul (s : Int) (x : CInt) : CInt := (s * x.1, s * x.2)
private def cmulI (x : CInt) : CInt := (-x.2, x.1)

private def cpow (x : CInt) : Nat → CInt
  | 0 => (1, 0)
  | n + 1 => cmul (cpow x n) x

private def cpart (isImag : Bool) (x : CInt) : Int :=
  if isImag then x.2 else x.1

private def toC (x : CInt) : ℂ := ⟨(x.1 : ℝ), (x.2 : ℝ)⟩

private lemma toC_add (x y : CInt) : toC (cadd x y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC, cadd]

private lemma toC_sub (x y : CInt) : toC (csub x y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC, csub]

private lemma toC_mul (x y : CInt) : toC (cmul x y) = toC x * toC y := by
  apply Complex.ext <;> simp [toC, cmul]

private lemma toC_conj (x : CInt) : toC (cconj x) = starRingEnd ℂ (toC x) := by
  apply Complex.ext <;> simp [toC, cconj]

private lemma toC_smul (s : Int) (x : CInt) : toC (csmul s x) = (s : ℂ) * toC x := by
  apply Complex.ext <;> simp [toC, csmul]

private lemma toC_mulI (x : CInt) : toC (cmulI x) = Complex.I * toC x := by
  apply Complex.ext <;> simp [toC, cmulI]

private lemma toC_pow (x : CInt) (n : Nat) : toC (cpow x n) = (toC x) ^ n := by
  induction n with
  | zero => apply Complex.ext <;> simp [toC, cpow]
  | succ n ih => rw [cpow, toC_mul, ih, pow_succ]

private def rpart (isImag : Bool) (z : ℂ) : ℝ :=
  if isImag then z.im else z.re

private lemma toC_part (isImag : Bool) (x : CInt) : (cpart isImag x : ℝ) = rpart isImag (toC x) := by
  cases isImag <;> simp [cpart, rpart, toC]

private structure EqSpec where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  isImag : Bool
  num : Nat
  den : Nat

private def EqSpec.deg (q : EqSpec) : Nat := q.a + q.b + q.c + q.d

private def eqSpecs (e : Fin 52) : EqSpec :=
  match e.1 with
  | 0  => ⟨1, 1, 0, 0, false, 1, 2⟩
  | 1  => ⟨2, 2, 0, 0, false, 1, 3⟩
  | 2  => ⟨3, 3, 0, 0, false, 1, 4⟩
  | 3  => ⟨4, 4, 0, 0, false, 1, 5⟩
  | 4  => ⟨1, 0, 0, 1, false, 0, 1⟩
  | 5  => ⟨1, 0, 0, 1, true,  0, 1⟩
  | 6  => ⟨2, 1, 0, 1, false, 0, 1⟩
  | 7  => ⟨2, 1, 0, 1, true,  0, 1⟩
  | 8  => ⟨3, 2, 0, 1, false, 0, 1⟩
  | 9  => ⟨3, 2, 0, 1, true,  0, 1⟩
  | 10 => ⟨4, 3, 0, 1, false, 0, 1⟩
  | 11 => ⟨4, 3, 0, 1, true,  0, 1⟩
  | 12 => ⟨2, 0, 0, 2, false, 0, 1⟩
  | 13 => ⟨2, 0, 0, 2, true,  0, 1⟩
  | 14 => ⟨3, 1, 0, 2, false, 0, 1⟩
  | 15 => ⟨3, 1, 0, 2, true,  0, 1⟩
  | 16 => ⟨4, 2, 0, 2, false, 0, 1⟩
  | 17 => ⟨4, 2, 0, 2, true,  0, 1⟩
  | 18 => ⟨3, 0, 0, 3, false, 0, 1⟩
  | 19 => ⟨3, 0, 0, 3, true,  0, 1⟩
  | 20 => ⟨4, 1, 0, 3, false, 0, 1⟩
  | 21 => ⟨4, 1, 0, 3, true,  0, 1⟩
  | 22 => ⟨4, 0, 0, 4, false, 0, 1⟩
  | 23 => ⟨4, 0, 0, 4, true,  0, 1⟩
  | 24 => ⟨0, 0, 5, 0, false, 0, 1⟩
  | 25 => ⟨0, 0, 5, 0, true,  0, 1⟩
  | 26 => ⟨1, 0, 4, 0, false, 0, 1⟩
  | 27 => ⟨1, 0, 4, 0, true,  0, 1⟩
  | 28 => ⟨2, 0, 3, 0, false, 0, 1⟩
  | 29 => ⟨2, 0, 3, 0, true,  0, 1⟩
  | 30 => ⟨3, 0, 2, 0, false, 0, 1⟩
  | 31 => ⟨3, 0, 2, 0, true,  0, 1⟩
  | 32 => ⟨4, 0, 1, 0, false, 0, 1⟩
  | 33 => ⟨4, 0, 1, 0, true,  0, 1⟩
  | 34 => ⟨5, 0, 0, 0, false, 0, 1⟩
  | 35 => ⟨5, 0, 0, 0, true,  0, 1⟩
  | 36 => ⟨0, 1, 6, 0, false, 0, 1⟩
  | 37 => ⟨0, 1, 6, 0, true,  0, 1⟩
  | 38 => ⟨1, 1, 5, 0, false, 0, 1⟩
  | 39 => ⟨1, 1, 5, 0, true,  0, 1⟩
  | 40 => ⟨2, 1, 4, 0, false, 0, 1⟩
  | 41 => ⟨2, 1, 4, 0, true,  0, 1⟩
  | 42 => ⟨3, 1, 3, 0, false, 0, 1⟩
  | 43 => ⟨3, 1, 3, 0, true,  0, 1⟩
  | 44 => ⟨4, 1, 2, 0, false, 0, 1⟩
  | 45 => ⟨4, 1, 2, 0, true,  0, 1⟩
  | 46 => ⟨5, 1, 1, 0, false, 0, 1⟩
  | 47 => ⟨5, 1, 1, 0, true,  0, 1⟩
  | 48 => ⟨6, 1, 0, 0, false, 0, 1⟩
  | 49 => ⟨6, 1, 0, 0, true,  0, 1⟩
  | 50 => ⟨6, 0, 0, 1, false, 0, 1⟩
  | _  => ⟨6, 0, 0, 1, true,  0, 1⟩

private lemma eqSpecs_bounds (e : Fin 52) :
    1 ≤ (eqSpecs e).deg ∧ (eqSpecs e).deg ≤ 8 ∧ 1 ≤ (eqSpecs e).den := by
  fin_cases e <;> decide

-- Coordinate mapping between Fin 70 variables and 19 orbits × 4 coordinates
private def orbitVarIdx (i : Fin 19) (c : Fin 4) : Option (Fin 70) :=
  if hi0 : i.1 = 0 then none
  else if hi1 : i.1 = 1 then
    if c.1 = 1 then some ⟨0, by omega⟩
    else if c.1 = 2 then some ⟨1, by omega⟩
    else none
  else
    some ⟨2 + 4 * (i.1 - 2) + c.1, by omega⟩

private def varOrbit (k : Fin 70) : Fin 19 × Fin 4 :=
  if hk0 : k.1 = 0 then (⟨1, by omega⟩, ⟨1, by omega⟩)
  else if hk1 : k.1 = 1 then (⟨1, by omega⟩, ⟨2, by omega⟩)
  else (⟨2 + (k.1 - 2) / 4, by omega⟩, ⟨(k.1 - 2) % 4, by omega⟩)

private lemma orbitVarIdx_iff (i : Fin 19) (c : Fin 4) (k : Fin 70) :
    orbitVarIdx i c = some k ↔ varOrbit k = (i, c) := by
  fin_cases i <;> fin_cases c <;> fin_cases k <;> decide

private def orbitCoordR (x : Fin 70 → ℝ) (i : Fin 19) (c : Fin 4) : ℝ :=
  match orbitVarIdx i c with
  | some k => x k
  | none => if i.1 = 0 ∧ c.1 = 0 then 1 else 0

private def unpackZ (x : Fin 70 → ℝ) (i : Fin 19) : ℂ :=
  ⟨orbitCoordR x i 0, orbitCoordR x i 1⟩

private def unpackW (x : Fin 70 → ℝ) (i : Fin 19) : ℂ :=
  ⟨orbitCoordR x i 2, orbitCoordR x i 3⟩

private def orbitCoordI (v : V70) (scale : Int) (i : Fin 19) (c : Fin 4) : Int :=
  match orbitVarIdx i c with
  | some k => v.get k
  | none => if i.1 = 0 ∧ c.1 = 0 then scale else 0

private def unpackZI (v : V70) (scale : Int) (i : Fin 19) : CInt :=
  (orbitCoordI v scale i 0, orbitCoordI v scale i 1)

private def unpackWI (v : V70) (scale : Int) (i : Fin 19) : CInt :=
  (orbitCoordI v scale i 2, orbitCoordI v scale i 3)

private lemma toC_unpackZI (v : V70) (scale : Int) (hs : (scale : ℝ) ≠ 0) (i : Fin 19) :
    toC (unpackZI v scale i) = (scale : ℂ) * unpackZ (fun k => (v.get k : ℝ) / scale) i := by
  have hcoord : ∀ c : Fin 4,
      (orbitCoordI v scale i c : ℝ) = (scale : ℝ) * orbitCoordR (fun k => (v.get k : ℝ) / scale) i c := by
    intro c
    dsimp only [orbitCoordI, orbitCoordR]
    cases orbitVarIdx i c with
    | none =>
      split_ifs <;> simp
    | some k =>
      field_simp
  apply Complex.ext
  · simp [toC, unpackZI, unpackZ, hcoord 0]
  · simp [toC, unpackZI, unpackZ, hcoord 1]

private lemma toC_unpackWI (v : V70) (scale : Int) (hs : (scale : ℝ) ≠ 0) (i : Fin 19) :
    toC (unpackWI v scale i) = (scale : ℂ) * unpackW (fun k => (v.get k : ℝ) / scale) i := by
  have hcoord : ∀ c : Fin 4,
      (orbitCoordI v scale i c : ℝ) = (scale : ℝ) * orbitCoordR (fun k => (v.get k : ℝ) / scale) i c := by
    intro c
    dsimp only [orbitCoordI, orbitCoordR]
    cases orbitVarIdx i c with
    | none =>
      split_ifs <;> simp
    | some k =>
      field_simp
  apply Complex.ext
  · simp [toC, unpackWI, unpackW, hcoord 2]
  · simp [toC, unpackWI, unpackW, hcoord 3]

private def monomC (q : EqSpec) (z w : ℂ) : ℂ :=
  z ^ q.a * (starRingEnd ℂ z) ^ q.b * w ^ q.c * (starRingEnd ℂ w) ^ q.d

private def monomI (q : EqSpec) (z w : CInt) : CInt :=
  cmul (cmul (cpow z q.a) (cpow (cconj z) q.b)) (cmul (cpow w q.c) (cpow (cconj w) q.d))

private lemma toC_monomI (q : EqSpec) (z w : CInt) :
    toC (monomI q z w) = monomC q (toC z) (toC w) := by
  dsimp only [monomI, monomC]
  rw [toC_mul, toC_mul, toC_mul, toC_pow, toC_pow, toC_pow, toC_pow, toC_conj, toC_conj]
  ring

private def monomDerivC (q : EqSpec) (z w : ℂ) (c : Fin 4) : ℂ :=
  let zb := starRingEnd ℂ z
  let wb := starRingEnd ℂ w
  let dz : ℂ := if q.a = 0 then 0 else (q.a : ℂ) * z ^ (q.a - 1) * zb ^ q.b * w ^ q.c * wb ^ q.d
  let dzb : ℂ := if q.b = 0 then 0 else (q.b : ℂ) * z ^ q.a * zb ^ (q.b - 1) * w ^ q.c * wb ^ q.d
  let dw : ℂ := if q.c = 0 then 0 else (q.c : ℂ) * z ^ q.a * zb ^ q.b * w ^ (q.c - 1) * wb ^ q.d
  let dwb : ℂ := if q.d = 0 then 0 else (q.d : ℂ) * z ^ q.a * zb ^ q.b * w ^ q.c * wb ^ (q.d - 1)
  match c.1 with
  | 0 => dz + dzb
  | 1 => Complex.I * (dz - dzb)
  | 2 => dw + dwb
  | _ => Complex.I * (dw - dwb)

private def monomDerivI (q : EqSpec) (z w : CInt) (c : Fin 4) : CInt :=
  let zb := cconj z
  let wb := cconj w
  let za := cpow z q.a
  let zbb := cpow zb q.b
  let wc := cpow w q.c
  let wbd := cpow wb q.d
  let dz : CInt := if q.a == 0 then (0, 0) else
    csmul (q.a : Int) (cmul (cmul (cpow z (q.a - 1)) zbb) (cmul wc wbd))
  let dzb : CInt := if q.b == 0 then (0, 0) else
    csmul (q.b : Int) (cmul (cmul za (cpow zb (q.b - 1))) (cmul wc wbd))
  let dw : CInt := if q.c == 0 then (0, 0) else
    csmul (q.c : Int) (cmul (cmul za zbb) (cmul (cpow w (q.c - 1)) wbd))
  let dwb : CInt := if q.d == 0 then (0, 0) else
    csmul (q.d : Int) (cmul (cmul za zbb) (cmul wc (cpow wb (q.d - 1))))
  match c.1 with
  | 0 => cadd dz dzb
  | 1 => cmulI (csub dz dzb)
  | 2 => cadd dw dwb
  | _ => cmulI (csub dw dwb)

private lemma toC_monomDerivI (q : EqSpec) (z w : CInt) (c : Fin 4) :
    toC (monomDerivI q z w c) = monomDerivC q (toC z) (toC w) c := by
  have h0 : toC (0, 0) = 0 := by apply Complex.ext <;> simp [toC]
  dsimp only [monomDerivI, monomDerivC]
  have hdz : toC (if q.a == 0 then (0, 0) else
      csmul (q.a : Int) (cmul (cmul (cpow z (q.a - 1)) (cpow (cconj z) q.b))
        (cmul (cpow w q.c) (cpow (cconj w) q.d)))) =
      if q.a = 0 then 0 else (q.a : ℂ) * (toC z) ^ (q.a - 1) * (starRingEnd ℂ (toC z)) ^ q.b *
        (toC w) ^ q.c * (starRingEnd ℂ (toC w)) ^ q.d := by
    by_cases h : q.a = 0
    · simp [h, h0]
    · simp only [beq_iff_eq, h, ↓reduceIte, toC_smul, toC_mul, toC_pow, toC_conj, Int.cast_natCast]
      ring
  have hdzb : toC (if q.b == 0 then (0, 0) else
      csmul (q.b : Int) (cmul (cmul (cpow z q.a) (cpow (cconj z) (q.b - 1)))
        (cmul (cpow w q.c) (cpow (cconj w) q.d)))) =
      if q.b = 0 then 0 else (q.b : ℂ) * (toC z) ^ q.a * (starRingEnd ℂ (toC z)) ^ (q.b - 1) *
        (toC w) ^ q.c * (starRingEnd ℂ (toC w)) ^ q.d := by
    by_cases h : q.b = 0
    · simp [h, h0]
    · simp only [beq_iff_eq, h, ↓reduceIte, toC_smul, toC_mul, toC_pow, toC_conj, Int.cast_natCast]
      ring
  have hdw : toC (if q.c == 0 then (0, 0) else
      csmul (q.c : Int) (cmul (cmul (cpow z q.a) (cpow (cconj z) q.b))
        (cmul (cpow w (q.c - 1)) (cpow (cconj w) q.d)))) =
      if q.c = 0 then 0 else (q.c : ℂ) * (toC z) ^ q.a * (starRingEnd ℂ (toC z)) ^ q.b *
        (toC w) ^ (q.c - 1) * (starRingEnd ℂ (toC w)) ^ q.d := by
    by_cases h : q.c = 0
    · simp [h, h0]
    · simp only [beq_iff_eq, h, ↓reduceIte, toC_smul, toC_mul, toC_pow, toC_conj, Int.cast_natCast]
      ring
  have hdwb : toC (if q.d == 0 then (0, 0) else
      csmul (q.d : Int) (cmul (cmul (cpow z q.a) (cpow (cconj z) q.b))
        (cmul (cpow w q.c) (cpow (cconj w) (q.d - 1))))) =
      if q.d = 0 then 0 else (q.d : ℂ) * (toC z) ^ q.a * (starRingEnd ℂ (toC z)) ^ q.b *
        (toC w) ^ q.c * (starRingEnd ℂ (toC w)) ^ (q.d - 1) := by
    by_cases h : q.d = 0
    · simp [h, h0]
    · simp only [beq_iff_eq, h, ↓reduceIte, toC_smul, toC_mul, toC_pow, toC_conj, Int.cast_natCast]
      ring
  fin_cases c <;> simp only [toC_add, toC_sub, toC_mulI, hdz, hdzb, hdw, hdwb]

-- The real system F_real : (Fin 70 → ℝ) → (Fin 70 → ℝ) and Jacobian DF_real
private noncomputable def F_real (x : Fin 70 → ℝ) (e : Fin 70) : ℝ :=
  if h : e.1 < 18 then
    let i : Fin 19 := ⟨e.1 + 1, by omega⟩
    (orbitCoordR x i 0) ^ 2 + (orbitCoordR x i 1) ^ 2 +
    (orbitCoordR x i 2) ^ 2 + (orbitCoordR x i 3) ^ 2 - 1
  else
    let q := eqSpecs ⟨e.1 - 18, by omega⟩
    (∑ i : Fin 19, rpart q.isImag (monomC q (unpackZ x i) (unpackW x i))) -
      19 * (q.num : ℝ) / (q.den : ℝ)

private noncomputable def DF_real (x : Fin 70 → ℝ) (e k : Fin 70) : ℝ :=
  let ic := varOrbit k
  if h : e.1 < 18 then
    if ic.1.1 = e.1 + 1 then 2 * orbitCoordR x ic.1 ic.2 else 0
  else
    let q := eqSpecs ⟨e.1 - 18, by omega⟩
    rpart q.isImag (monomDerivC q (unpackZ x ic.1) (unpackW x ic.1) ic.2)

-- Exact integer evaluators for F and DF (fast kernel reduction!)
private def sum19I (f : Fin 19 → Int) : Int :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
  f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18

private lemma sum19I_eq_sum (f : Fin 19 → Int) :
    (sum19I f : ℝ) = ∑ i : Fin 19, (f i : ℝ) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, sum19I]
  push_cast
  ring

private def evalF_int (v : V70) (scale : Int) (e : Fin 70) : Int :=
  if h : e.1 < 18 then
    let i : Fin 19 := ⟨e.1 + 1, by omega⟩
    let x0 := orbitCoordI v scale i 0
    let y0 := orbitCoordI v scale i 1
    let x1 := orbitCoordI v scale i 2
    let y1 := orbitCoordI v scale i 3
    x0 * x0 + y0 * y0 + x1 * x1 + y1 * y1 - scale * scale
  else
    let q := eqSpecs ⟨e.1 - 18, by omega⟩
    let s := sum19I fun i => cpart q.isImag (monomI q (unpackZI v scale i) (unpackWI v scale i))
    (q.den : Int) * s - 19 * (q.num : Int) * scale ^ q.deg

private def evalJ_int (v : V70) (scale : Int) (e k : Fin 70) : Int :=
  let ic := varOrbit k
  if h : e.1 < 18 then
    if ic.1.1 = e.1 + 1 then 2 * orbitCoordI v scale ic.1 ic.2 else 0
  else
    let q := eqSpecs ⟨e.1 - 18, by omega⟩
    cpart q.isImag (monomDerivI q (unpackZI v scale ic.1) (unpackWI v scale ic.1) ic.2)

private def eqDen (e : Fin 70) : Nat :=
  if h : e.1 < 18 then 1 else (eqSpecs ⟨e.1 - 18, by omega⟩).den

private def eqDeg (e : Fin 70) : Nat :=
  if h : e.1 < 18 then 2 else (eqSpecs ⟨e.1 - 18, by omega⟩).deg

private lemma monomC_scale (q : EqSpec) (s : ℝ) (z w : ℂ) :
    monomC q ((s : ℂ) * z) ((s : ℂ) * w) = ((s : ℂ) ^ q.deg) * monomC q z w := by
  dsimp only [monomC, EqSpec.deg]
  simp only [map_mul, Complex.conj_ofReal, mul_pow, pow_add]
  ring

private lemma monomDerivC_scale (q : EqSpec) (_hdeg : 1 ≤ q.deg) (s : ℝ) (z w : ℂ) (c : Fin 4) :
    monomDerivC q ((s : ℂ) * z) ((s : ℂ) * w) c =
      ((s : ℂ) ^ (q.deg - 1)) * monomDerivC q z w c := by
  dsimp only [monomDerivC]
  have hpow : ∀ p1 p2 p3 p4 : ℕ, p1 + p2 + p3 + p4 = q.deg - 1 →
      ((s : ℂ) * z) ^ p1 * (starRingEnd ℂ ((s : ℂ) * z)) ^ p2 *
        ((s : ℂ) * w) ^ p3 * (starRingEnd ℂ ((s : ℂ) * w)) ^ p4 =
      (s : ℂ) ^ (q.deg - 1) * (z ^ p1 * (starRingEnd ℂ z) ^ p2 * w ^ p3 * (starRingEnd ℂ w) ^ p4) := by
    intro p1 p2 p3 p4 hp
    simp only [map_mul, Complex.conj_ofReal, mul_pow]
    rw [← hp, pow_add, pow_add, pow_add]; ring
  have ha : (if q.a = 0 then (0 : ℂ) else (q.a : ℂ) * ((s : ℂ) * z) ^ (q.a - 1) *
        (starRingEnd ℂ ((s : ℂ) * z)) ^ q.b * ((s : ℂ) * w) ^ q.c *
        (starRingEnd ℂ ((s : ℂ) * w)) ^ q.d) =
      (s : ℂ) ^ (q.deg - 1) * (if q.a = 0 then 0 else (q.a : ℂ) * z ^ (q.a - 1) *
        (starRingEnd ℂ z) ^ q.b * w ^ q.c * (starRingEnd ℂ w) ^ q.d) := by
    split_ifs with h
    · ring
    · have hp : (q.a - 1) + q.b + q.c + q.d = q.deg - 1 := by dsimp only [EqSpec.deg]; omega
      have h1 := hpow (q.a - 1) q.b q.c q.d hp
      calc (q.a : ℂ) * ((s : ℂ) * z) ^ (q.a - 1) * (starRingEnd ℂ ((s : ℂ) * z)) ^ q.b *
              ((s : ℂ) * w) ^ q.c * (starRingEnd ℂ ((s : ℂ) * w)) ^ q.d
          = (q.a : ℂ) * (((s : ℂ) * z) ^ (q.a - 1) * (starRingEnd ℂ ((s : ℂ) * z)) ^ q.b *
              ((s : ℂ) * w) ^ q.c * (starRingEnd ℂ ((s : ℂ) * w)) ^ q.d) := by ring
        _ = (q.a : ℂ) * ((s : ℂ) ^ (q.deg - 1) * (z ^ (q.a - 1) * (starRingEnd ℂ z) ^ q.b *
              w ^ q.c * (starRingEnd ℂ w) ^ q.d)) := by rw [h1]
        _ = _ := by ring
  have hb : (if q.b = 0 then (0 : ℂ) else (q.b : ℂ) * ((s : ℂ) * z) ^ q.a *
        (starRingEnd ℂ ((s : ℂ) * z)) ^ (q.b - 1) * ((s : ℂ) * w) ^ q.c *
        (starRingEnd ℂ ((s : ℂ) * w)) ^ q.d) =
      (s : ℂ) ^ (q.deg - 1) * (if q.b = 0 then 0 else (q.b : ℂ) * z ^ q.a *
        (starRingEnd ℂ z) ^ (q.b - 1) * w ^ q.c * (starRingEnd ℂ w) ^ q.d) := by
    split_ifs with h
    · ring
    · have hp : q.a + (q.b - 1) + q.c + q.d = q.deg - 1 := by dsimp only [EqSpec.deg]; omega
      have h1 := hpow q.a (q.b - 1) q.c q.d hp
      calc (q.b : ℂ) * ((s : ℂ) * z) ^ q.a * (starRingEnd ℂ ((s : ℂ) * z)) ^ (q.b - 1) *
              ((s : ℂ) * w) ^ q.c * (starRingEnd ℂ ((s : ℂ) * w)) ^ q.d
          = (q.b : ℂ) * (((s : ℂ) * z) ^ q.a * (starRingEnd ℂ ((s : ℂ) * z)) ^ (q.b - 1) *
              ((s : ℂ) * w) ^ q.c * (starRingEnd ℂ ((s : ℂ) * w)) ^ q.d) := by ring
        _ = (q.b : ℂ) * ((s : ℂ) ^ (q.deg - 1) * (z ^ q.a * (starRingEnd ℂ z) ^ (q.b - 1) *
              w ^ q.c * (starRingEnd ℂ w) ^ q.d)) := by rw [h1]
        _ = _ := by ring
  have hc : (if q.c = 0 then (0 : ℂ) else (q.c : ℂ) * ((s : ℂ) * z) ^ q.a *
        (starRingEnd ℂ ((s : ℂ) * z)) ^ q.b * ((s : ℂ) * w) ^ (q.c - 1) *
        (starRingEnd ℂ ((s : ℂ) * w)) ^ q.d) =
      (s : ℂ) ^ (q.deg - 1) * (if q.c = 0 then 0 else (q.c : ℂ) * z ^ q.a *
        (starRingEnd ℂ z) ^ q.b * w ^ (q.c - 1) * (starRingEnd ℂ w) ^ q.d) := by
    split_ifs with h
    · ring
    · have hp : q.a + q.b + (q.c - 1) + q.d = q.deg - 1 := by dsimp only [EqSpec.deg]; omega
      have h1 := hpow q.a q.b (q.c - 1) q.d hp
      calc (q.c : ℂ) * ((s : ℂ) * z) ^ q.a * (starRingEnd ℂ ((s : ℂ) * z)) ^ q.b *
              ((s : ℂ) * w) ^ (q.c - 1) * (starRingEnd ℂ ((s : ℂ) * w)) ^ q.d
          = (q.c : ℂ) * (((s : ℂ) * z) ^ q.a * (starRingEnd ℂ ((s : ℂ) * z)) ^ q.b *
              ((s : ℂ) * w) ^ (q.c - 1) * (starRingEnd ℂ ((s : ℂ) * w)) ^ q.d) := by ring
        _ = (q.c : ℂ) * ((s : ℂ) ^ (q.deg - 1) * (z ^ q.a * (starRingEnd ℂ z) ^ q.b *
              w ^ (q.c - 1) * (starRingEnd ℂ w) ^ q.d)) := by rw [h1]
        _ = _ := by ring
  have hd : (if q.d = 0 then (0 : ℂ) else (q.d : ℂ) * ((s : ℂ) * z) ^ q.a *
        (starRingEnd ℂ ((s : ℂ) * z)) ^ q.b * ((s : ℂ) * w) ^ q.c *
        (starRingEnd ℂ ((s : ℂ) * w)) ^ (q.d - 1)) =
      (s : ℂ) ^ (q.deg - 1) * (if q.d = 0 then 0 else (q.d : ℂ) * z ^ q.a *
        (starRingEnd ℂ z) ^ q.b * w ^ q.c * (starRingEnd ℂ w) ^ (q.d - 1)) := by
    split_ifs with h
    · ring
    · have hp : q.a + q.b + q.c + (q.d - 1) = q.deg - 1 := by dsimp only [EqSpec.deg]; omega
      have h1 := hpow q.a q.b q.c (q.d - 1) hp
      calc (q.d : ℂ) * ((s : ℂ) * z) ^ q.a * (starRingEnd ℂ ((s : ℂ) * z)) ^ q.b *
              ((s : ℂ) * w) ^ q.c * (starRingEnd ℂ ((s : ℂ) * w)) ^ (q.d - 1)
          = (q.d : ℂ) * (((s : ℂ) * z) ^ q.a * (starRingEnd ℂ ((s : ℂ) * z)) ^ q.b *
              ((s : ℂ) * w) ^ q.c * (starRingEnd ℂ ((s : ℂ) * w)) ^ (q.d - 1)) := by ring
        _ = (q.d : ℂ) * ((s : ℂ) ^ (q.deg - 1) * (z ^ q.a * (starRingEnd ℂ z) ^ q.b *
              w ^ q.c * (starRingEnd ℂ w) ^ (q.d - 1))) := by rw [h1]
        _ = _ := by ring
  fin_cases c <;> simp only [ha, hb, hc, hd] <;> ring

private lemma rpart_ofReal_mul (isImag : Bool) (r : ℝ) (z : ℂ) :
    rpart isImag ((r : ℂ) * z) = r * rpart isImag z := by
  cases isImag <;> simp [rpart]

private lemma evalF_int_eq (v : V70) (scale : Int) (hs : (scale : ℝ) ≠ 0) (e : Fin 70) :
    (evalF_int v scale e : ℝ) =
      (eqDen e : ℝ) * (scale : ℝ) ^ (eqDeg e) *
        F_real (fun k => (v.get k : ℝ) / scale) e := by
  let x : Fin 70 → ℝ := fun k => (v.get k : ℝ) / scale
  have hcoord : ∀ (i : Fin 19) (c : Fin 4),
      (orbitCoordI v scale i c : ℝ) = (scale : ℝ) * orbitCoordR x i c := by
    intro i c
    dsimp only [orbitCoordI, orbitCoordR, x]
    cases orbitVarIdx i c with
    | none => split_ifs <;> simp
    | some k => field_simp
  dsimp only [evalF_int, eqDen, eqDeg, F_real]
  split_ifs with h
  · push_cast
    simp only [hcoord]
    ring
  · set q := eqSpecs ⟨e.1 - 18, by omega⟩
    have hden_pos : 1 ≤ q.den := (eqSpecs_bounds ⟨e.1 - 18, by omega⟩).2.2
    have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [sum19I_eq_sum]
    have hterm : ∀ i : Fin 19,
        (cpart q.isImag (monomI q (unpackZI v scale i) (unpackWI v scale i)) : ℝ) =
        (scale : ℝ) ^ q.deg * rpart q.isImag (monomC q (unpackZ x i) (unpackW x i)) := fun i => by
      rw [toC_part, toC_monomI, toC_unpackZI v scale hs i, toC_unpackWI v scale hs i,
        ← Complex.ofReal_intCast, monomC_scale, ← Complex.ofReal_pow, rpart_ofReal_mul]
    simp_rw [hterm, ← Finset.mul_sum]
    field_simp
    ring

private lemma evalJ_int_eq (v : V70) (scale : Int) (hs : (scale : ℝ) ≠ 0) (e k : Fin 70) :
    (evalJ_int v scale e k : ℝ) =
      (scale : ℝ) ^ (eqDeg e - 1) * DF_real (fun j => (v.get j : ℝ) / scale) e k := by
  let x : Fin 70 → ℝ := fun j => (v.get j : ℝ) / scale
  have hcoord : ∀ (i : Fin 19) (c : Fin 4),
      (orbitCoordI v scale i c : ℝ) = (scale : ℝ) * orbitCoordR x i c := by
    intro i c
    dsimp only [orbitCoordI, orbitCoordR, x]
    cases orbitVarIdx i c with
    | none => split_ifs <;> simp
    | some j => field_simp
  dsimp only [evalJ_int, eqDeg, DF_real]
  split_ifs with h1 h2
  · push_cast; rw [hcoord]; ring
  · simp
  · set q := eqSpecs ⟨e.1 - 18, by omega⟩
    have hdeg1 : 1 ≤ q.deg := (eqSpecs_bounds ⟨e.1 - 18, by omega⟩).1
    rw [toC_part, toC_monomDerivI, toC_unpackZI v scale hs _, toC_unpackWI v scale hs _,
      ← Complex.ofReal_intCast, monomDerivC_scale q hdeg1, ← Complex.ofReal_pow, rpart_ofReal_mul]

-- ============================================================================
-- Section 4: 1D Chain Rule along Segments, Lipschitz Bound, Banach Fixed Point
-- ============================================================================

private lemma hasDerivAt_orbitCoord_line (x h : Fin 70 → ℝ) (i : Fin 19) (c : Fin 4) (t : ℝ) :
    HasDerivAt (fun s => orbitCoordR (fun k => x k + s * h k) i c)
      (match orbitVarIdx i c with | some k => h k | none => 0) t := by
  dsimp only [orbitCoordR]
  cases hk : orbitVarIdx i c with
  | none => exact hasDerivAt_const t _
  | some k =>
    simpa using ((hasDerivAt_id t).mul_const (h k)).const_add (x k)

private lemma hasDerivAt_monomC_line (q : EqSpec) (z0 w0 dz0 dw0 : ℂ) (t : ℝ) :
    let z : ℝ → ℂ := fun s => z0 + (s : ℂ) * dz0
    let w : ℝ → ℂ := fun s => w0 + (s : ℂ) * dw0
    HasDerivAt (fun s => monomC q (z s) (w s))
      (monomDerivC q (z t) (w t) 0 * (dz0.re : ℂ) +
       monomDerivC q (z t) (w t) 1 * (dz0.im : ℂ) +
       monomDerivC q (z t) (w t) 2 * (dw0.re : ℂ) +
       monomDerivC q (z t) (w t) 3 * (dw0.im : ℂ)) t := by
  intro z w
  have hofR : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have hz : HasDerivAt z dz0 t := by
    have h1 := (hofR.mul_const dz0).const_add z0
    simpa only [one_mul] using h1
  have hw : HasDerivAt w dw0 t := by
    have h1 := (hofR.mul_const dw0).const_add w0
    simpa only [one_mul] using h1
  have hzb : HasDerivAt (fun s : ℝ => starRingEnd ℂ (z s)) (starRingEnd ℂ dz0) t := by
    have h1 : (fun s : ℝ => starRingEnd ℂ (z s)) = fun s : ℝ => starRingEnd ℂ z0 + (s : ℂ) * starRingEnd ℂ dz0 := by
      ext s; simp [z, map_add, map_mul]
    rw [h1]
    have h2 := (hofR.mul_const (starRingEnd ℂ dz0)).const_add (starRingEnd ℂ z0)
    simpa only [one_mul] using h2
  have hwb : HasDerivAt (fun s : ℝ => starRingEnd ℂ (w s)) (starRingEnd ℂ dw0) t := by
    have h1 : (fun s : ℝ => starRingEnd ℂ (w s)) = fun s : ℝ => starRingEnd ℂ w0 + (s : ℂ) * starRingEnd ℂ dw0 := by
      ext s; simp [w, map_add, map_mul]
    rw [h1]
    have h2 := (hofR.mul_const (starRingEnd ℂ dw0)).const_add (starRingEnd ℂ w0)
    simpa only [one_mul] using h2
  have hza := hz.fun_pow q.a
  have hzbb := hzb.fun_pow q.b
  have hwc := hw.fun_pow q.c
  have hwbd := hwb.fun_pow q.d
  have hprod := ((hza.fun_mul hzbb).fun_mul hwc).fun_mul hwbd
  refine hprod.congr_deriv ?_
  dsimp only [monomDerivC]
  have hdz_decomp : (dz0.re : ℂ) + Complex.I * (dz0.im : ℂ) = dz0 := by
    simpa [mul_comm] using Complex.re_add_im dz0
  have hdzb_decomp : (dz0.re : ℂ) - Complex.I * (dz0.im : ℂ) = starRingEnd ℂ dz0 := by
    apply Complex.ext <;> simp
  have hdw_decomp : (dw0.re : ℂ) + Complex.I * (dw0.im : ℂ) = dw0 := by
    simpa [mul_comm] using Complex.re_add_im dw0
  have hdwb_decomp : (dw0.re : ℂ) - Complex.I * (dw0.im : ℂ) = starRingEnd ℂ dw0 := by
    apply Complex.ext <;> simp
  set A := if q.a = 0 then (0 : ℂ) else (q.a : ℂ) * (z t) ^ (q.a - 1) * (starRingEnd ℂ (z t)) ^ q.b * (w t) ^ q.c * (starRingEnd ℂ (w t)) ^ q.d
  set B := if q.b = 0 then (0 : ℂ) else (q.b : ℂ) * (z t) ^ q.a * (starRingEnd ℂ (z t)) ^ (q.b - 1) * (w t) ^ q.c * (starRingEnd ℂ (w t)) ^ q.d
  set C0 := if q.c = 0 then (0 : ℂ) else (q.c : ℂ) * (z t) ^ q.a * (starRingEnd ℂ (z t)) ^ q.b * (w t) ^ (q.c - 1) * (starRingEnd ℂ (w t)) ^ q.d
  set D0 := if q.d = 0 then (0 : ℂ) else (q.d : ℂ) * (z t) ^ q.a * (starRingEnd ℂ (z t)) ^ q.b * (w t) ^ q.c * (starRingEnd ℂ (w t)) ^ (q.d - 1)
  have hA : A = (q.a : ℂ) * (z t) ^ (q.a - 1) * (starRingEnd ℂ (z t)) ^ q.b * (w t) ^ q.c * (starRingEnd ℂ (w t)) ^ q.d := by
    dsimp only [A]; split_ifs with h <;> simp [h]
  have hB : B = (q.b : ℂ) * (z t) ^ q.a * (starRingEnd ℂ (z t)) ^ (q.b - 1) * (w t) ^ q.c * (starRingEnd ℂ (w t)) ^ q.d := by
    dsimp only [B]; split_ifs with h <;> simp [h]
  have hC0 : C0 = (q.c : ℂ) * (z t) ^ q.a * (starRingEnd ℂ (z t)) ^ q.b * (w t) ^ (q.c - 1) * (starRingEnd ℂ (w t)) ^ q.d := by
    dsimp only [C0]; split_ifs with h <;> simp [h]
  have hD0 : D0 = (q.d : ℂ) * (z t) ^ q.a * (starRingEnd ℂ (z t)) ^ q.b * (w t) ^ q.c * (starRingEnd ℂ (w t)) ^ (q.d - 1) := by
    dsimp only [D0]; split_ifs with h <;> simp [h]
  symm
  calc ((A + B) * ↑dz0.re + Complex.I * (A - B) * ↑dz0.im +
          (C0 + D0) * ↑dw0.re + Complex.I * (C0 - D0) * ↑dw0.im)
      = A * ((dz0.re : ℂ) + Complex.I * (dz0.im : ℂ)) +
        B * ((dz0.re : ℂ) - Complex.I * (dz0.im : ℂ)) +
        C0 * ((dw0.re : ℂ) + Complex.I * (dw0.im : ℂ)) +
        D0 * ((dw0.re : ℂ) - Complex.I * (dw0.im : ℂ)) := by ring
    _ = A * dz0 + B * starRingEnd ℂ dz0 + C0 * dw0 + D0 * starRingEnd ℂ dw0 := by
        rw [hdz_decomp, hdzb_decomp, hdw_decomp, hdwb_decomp]
    _ = _ := by rw [hA, hB, hC0, hD0]; ring

private lemma hasDerivAt_rpart {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (isImag : Bool)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => rpart isImag (f s)) (rpart isImag f') t := by
  cases isImag
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma sum_orbit_eq_sum70' (g : Fin 19 → Fin 4 → ℝ) (h : Fin 70 → ℝ) :
    ∑ i : Fin 19, ∑ c : Fin 4,
      g i c * (match orbitVarIdx i c with | some k => h k | none => 0) =
    ∑ k : Fin 70, g (varOrbit k).1 (varOrbit k).2 * h k := by
  have h1 : ∀ i : Fin 19, ∀ c : Fin 4,
      g i c * (match orbitVarIdx i c with | some k => h k | none => 0) =
      ∑ k : Fin 70, if varOrbit k = (i, c) then g i c * h k else 0 := fun i c => by
    cases hk : orbitVarIdx i c with
    | none =>
      simp only [mul_zero]
      symm; refine Finset.sum_eq_zero fun k _ => ?_
      rw [if_neg]; intro hveq
      have := (orbitVarIdx_iff i c k).mpr hveq
      rw [hk] at this; cases this
    | some k0 =>
      rw [Finset.sum_eq_single k0]
      · rw [if_pos ((orbitVarIdx_iff i c k0).mp hk)]
      · intro k _ hne
        rw [if_neg]; intro hveq
        have := (orbitVarIdx_iff i c k).mpr hveq
        rw [hk] at this; exact hne (Option.some.inj this).symm
      · intro hni; exact (hni (Finset.mem_univ k0)).elim
  simp_rw [h1]
  rw [← Fintype.sum_prod_type', Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (varOrbit k)]
  · simp
  · intro p _ hp; rw [if_neg (Ne.symm hp)]
  · intro hp; exact (hp (Finset.mem_univ _)).elim

private lemma hasDerivAt_F_line (x h : Fin 70 → ℝ) (e : Fin 70) (t : ℝ) :
    HasDerivAt (fun s => F_real (fun k => x k + s * h k) e)
      (∑ k : Fin 70, DF_real (fun k => x k + t * h k) e k * h k) t := by
  let xt : Fin 70 → ℝ := fun k => x k + t * h k
  dsimp only [F_real]
  split_ifs with he
  · set i0 : Fin 19 := ⟨e.1 + 1, by omega⟩
    have hc : ∀ c : Fin 4,
        HasDerivAt (fun s => (orbitCoordR (fun k => x k + s * h k) i0 c) ^ 2)
          (2 * orbitCoordR xt i0 c * (match orbitVarIdx i0 c with | some k => h k | none => 0)) t := fun c => by
      have hd := (hasDerivAt_orbitCoord_line x h i0 c t).pow 2
      refine hd.congr_deriv ?_
      simp [xt]
    have hsum := (((hc 0).add (hc 1)).add (hc 2)).add (hc 3) |>.sub_const 1
    refine hsum.congr_deriv ?_
    have hsum4 : 2 * orbitCoordR xt i0 0 * (match orbitVarIdx i0 0 with | some k => h k | none => 0) +
        2 * orbitCoordR xt i0 1 * (match orbitVarIdx i0 1 with | some k => h k | none => 0) +
        2 * orbitCoordR xt i0 2 * (match orbitVarIdx i0 2 with | some k => h k | none => 0) +
        2 * orbitCoordR xt i0 3 * (match orbitVarIdx i0 3 with | some k => h k | none => 0) =
        ∑ i : Fin 19, ∑ c : Fin 4,
          (if i.1 = e.1 + 1 then 2 * orbitCoordR xt i c else 0) *
            (match orbitVarIdx i c with | some k => h k | none => 0) := by
      rw [Finset.sum_eq_single i0]
      · simp [i0, Fin.sum_univ_four]
      · intro i _ hne
        have hne1 : i.1 ≠ e.1 + 1 := fun h1 => hne (Fin.ext h1)
        simp [hne1]
      · intro hni; exact (hni (Finset.mem_univ i0)).elim
    rw [hsum4, sum_orbit_eq_sum70']
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [DF_real, xt]
    rw [dif_pos he]
  · set q := eqSpecs ⟨e.1 - 18, by omega⟩
    have hterm : ∀ i : Fin 19,
        HasDerivAt (fun s => rpart q.isImag (monomC q (unpackZ (fun k => x k + s * h k) i)
            (unpackW (fun k => x k + s * h k) i)))
          (∑ c : Fin 4, rpart q.isImag (monomDerivC q (unpackZ xt i) (unpackW xt i) c) *
            (match orbitVarIdx i c with | some k => h k | none => 0)) t := fun i => by
      let dz0 : ℂ := ⟨match orbitVarIdx i 0 with | some k => h k | none => 0,
                       match orbitVarIdx i 1 with | some k => h k | none => 0⟩
      let dw0 : ℂ := ⟨match orbitVarIdx i 2 with | some k => h k | none => 0,
                       match orbitVarIdx i 3 with | some k => h k | none => 0⟩
      have hz_eq : ∀ s : ℝ, unpackZ (fun k => x k + s * h k) i = unpackZ x i + (s : ℂ) * dz0 := fun s => by
        apply Complex.ext <;> dsimp only [unpackZ, orbitCoordR, dz0]
        · cases orbitVarIdx i 0 <;> simp
        · cases orbitVarIdx i 1 <;> simp
      have hw_eq : ∀ s : ℝ, unpackW (fun k => x k + s * h k) i = unpackW x i + (s : ℂ) * dw0 := fun s => by
        apply Complex.ext <;> dsimp only [unpackW, orbitCoordR, dw0]
        · cases orbitVarIdx i 2 <;> simp
        · cases orbitVarIdx i 3 <;> simp
      have hfun : (fun s : ℝ => rpart q.isImag (monomC q (unpackZ (fun k => x k + s * h k) i)
            (unpackW (fun k => x k + s * h k) i))) =
          fun s : ℝ => rpart q.isImag (monomC q (unpackZ x i + (s : ℂ) * dz0) (unpackW x i + (s : ℂ) * dw0)) :=
        funext fun s => by rw [hz_eq s, hw_eq s]
      rw [hfun]
      have hd := hasDerivAt_rpart q.isImag (hasDerivAt_monomC_line q (unpackZ x i) (unpackW x i) dz0 dw0 t)
      refine hd.congr_deriv ?_
      dsimp only
      rw [← hz_eq t, ← hw_eq t, Fin.sum_univ_four]
      cases q.isImag <;> simp [rpart, dz0, dw0, xt]
    have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i).sub_const
      (19 * (q.num : ℝ) / (q.den : ℝ))
    refine hsum.congr_deriv ?_
    rw [sum_orbit_eq_sum70']
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [DF_real, xt]
    rw [dif_neg he]

-- Complex product Lipschitz helper (zero sqrt needed!)
private lemma complex_pow_sub_bound {u v : ℂ} (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) :
    ∀ n : ℕ, ‖u ^ n - v ^ n‖ ≤ (n : ℝ) * (2 : ℝ) ^ (n - 1) * ‖u - v‖ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : u ^ (n + 1) - v ^ (n + 1) = (u - v) * u ^ n + v * (u ^ n - v ^ n) := by ring
    rw [hsplit]
    have hu_pow : ‖u ^ n‖ ≤ (2 : ℝ) ^ n := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hu n
    calc ‖(u - v) * u ^ n + v * (u ^ n - v ^ n)‖
        ≤ ‖(u - v) * u ^ n‖ + ‖v * (u ^ n - v ^ n)‖ := norm_add_le _ _
      _ = ‖u - v‖ * ‖u ^ n‖ + ‖v‖ * ‖u ^ n - v ^ n‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖u - v‖ * (2 : ℝ) ^ n + 2 * ((n : ℝ) * (2 : ℝ) ^ (n - 1) * ‖u - v‖) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hu_pow (norm_nonneg _)) ?_
          exact mul_le_mul hv ih (norm_nonneg _) (by positivity)
      _ ≤ ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n * ‖u - v‖ := by
          cases n with
          | zero => simp
          | succ m =>
            have hpow : 2 * (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 1) := by rw [pow_succ']
            have hsub : m + 1 - 1 = m := rfl
            rw [hsub]
            push_cast
            exact le_of_eq (calc ‖u - v‖ * (2 : ℝ) ^ (m + 1) + 2 * (((m : ℝ) + 1) * (2 : ℝ) ^ m * ‖u - v‖)
                = ‖u - v‖ * (2 : ℝ) ^ (m + 1) + ((m : ℝ) + 1) * (2 * (2 : ℝ) ^ m) * ‖u - v‖ := by ring
              _ = ‖u - v‖ * (2 : ℝ) ^ (m + 1) + ((m : ℝ) + 1) * (2 : ℝ) ^ (m + 1) * ‖u - v‖ := by rw [hpow]
              _ = ((m : ℝ) + 1 + 1) * (2 : ℝ) ^ (m + 1) * ‖u - v‖ := by ring)

private lemma complex_monom4_lip {z1 w1 z2 w2 : ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hz1 : ‖z1‖ ≤ 2) (hw1 : ‖w1‖ ≤ 2) (hz2 : ‖z2‖ ≤ 2) (hw2 : ‖w2‖ ≤ 2)
    (hdz : ‖z1 - z2‖ ≤ δ) (hdw : ‖w1 - w2‖ ≤ δ)
    (p1 p2 p3 p4 : ℕ) (hdeg : p1 + p2 + p3 + p4 ≤ 7) :
    ‖z1 ^ p1 * (starRingEnd ℂ z1) ^ p2 * w1 ^ p3 * (starRingEnd ℂ w1) ^ p4 -
      z2 ^ p1 * (starRingEnd ℂ z2) ^ p2 * w2 ^ p3 * (starRingEnd ℂ w2) ^ p4‖ ≤
    7 * (2 : ℝ) ^ 6 * δ := by
  set a1 := z1 ^ p1; set b1 := (starRingEnd ℂ z1) ^ p2; set c1 := w1 ^ p3; set d1 := (starRingEnd ℂ w1) ^ p4
  set a2 := z2 ^ p1; set b2 := (starRingEnd ℂ z2) ^ p2; set c2 := w2 ^ p3; set d2 := (starRingEnd ℂ w2) ^ p4
  have htel : a1 * b1 * c1 * d1 - a2 * b2 * c2 * d2 =
      (a1 - a2) * (b1 * c1 * d1) + (b1 - b2) * (a2 * c1 * d1) +
      (c1 - c2) * (a2 * b2 * d1) + (d1 - d2) * (a2 * b2 * c2) := by ring
  rw [htel]
  have ha1 : ‖a1‖ ≤ 2 ^ p1 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz1 _
  have hb1 : ‖b1‖ ≤ 2 ^ p2 := by rw [norm_pow, Complex.norm_conj]; exact pow_le_pow_left₀ (norm_nonneg _) hz1 _
  have hc1 : ‖c1‖ ≤ 2 ^ p3 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw1 _
  have hd1 : ‖d1‖ ≤ 2 ^ p4 := by rw [norm_pow, Complex.norm_conj]; exact pow_le_pow_left₀ (norm_nonneg _) hw1 _
  have ha2 : ‖a2‖ ≤ 2 ^ p1 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz2 _
  have hb2 : ‖b2‖ ≤ 2 ^ p2 := by rw [norm_pow, Complex.norm_conj]; exact pow_le_pow_left₀ (norm_nonneg _) hz2 _
  have hc2 : ‖c2‖ ≤ 2 ^ p3 := by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw2 _
  have hzb1 : ‖starRingEnd ℂ z1‖ ≤ 2 := by simpa using hz1
  have hzb2 : ‖starRingEnd ℂ z2‖ ≤ 2 := by simpa using hz2
  have hwb1 : ‖starRingEnd ℂ w1‖ ≤ 2 := by simpa using hw1
  have hwb2 : ‖starRingEnd ℂ w2‖ ≤ 2 := by simpa using hw2
  have hdzb : ‖starRingEnd ℂ z1 - starRingEnd ℂ z2‖ ≤ δ := by
    rw [← map_sub, Complex.norm_conj]; exact hdz
  have hdwb : ‖starRingEnd ℂ w1 - starRingEnd ℂ w2‖ ≤ δ := by
    rw [← map_sub, Complex.norm_conj]; exact hdw
  have hda : ‖a1 - a2‖ ≤ (p1 : ℝ) * 2 ^ (p1 - 1) * δ :=
    (complex_pow_sub_bound hz1 hz2 p1).trans (mul_le_mul_of_nonneg_left hdz (by positivity))
  have hdb : ‖b1 - b2‖ ≤ (p2 : ℝ) * 2 ^ (p2 - 1) * δ :=
    (complex_pow_sub_bound hzb1 hzb2 p2).trans (mul_le_mul_of_nonneg_left hdzb (by positivity))
  have hdc : ‖c1 - c2‖ ≤ (p3 : ℝ) * 2 ^ (p3 - 1) * δ :=
    (complex_pow_sub_bound hw1 hw2 p3).trans (mul_le_mul_of_nonneg_left hdw (by positivity))
  have hdd : ‖d1 - d2‖ ≤ (p4 : ℝ) * 2 ^ (p4 - 1) * δ :=
    (complex_pow_sub_bound hwb1 hwb2 p4).trans (mul_le_mul_of_nonneg_left hdwb (by positivity))
  have ht1 : ‖(a1 - a2) * (b1 * c1 * d1)‖ ≤ (p1 : ℝ) * (2 : ℝ) ^ 6 * δ := by
    by_cases hp1 : p1 = 0
    · simp [hp1, a1, a2]
    · rw [norm_mul, norm_mul, norm_mul]
      have h1 : ‖b1‖ * ‖c1‖ * ‖d1‖ ≤ 2 ^ p2 * 2 ^ p3 * 2 ^ p4 := by
        exact mul_le_mul (mul_le_mul hb1 hc1 (norm_nonneg _) (by positivity)) hd1 (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul hda h1 (by positivity) (by positivity)
      refine h2.trans ?_
      have hpow : (2 : ℝ) ^ (p1 - 1) * ((2 : ℝ) ^ p2 * (2 : ℝ) ^ p3 * (2 : ℝ) ^ p4) ≤ (2 : ℝ) ^ 6 := by
        rw [← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (p1 : ℝ) * 2 ^ (p1 - 1) * δ * (2 ^ p2 * 2 ^ p3 * 2 ^ p4)
          = (p1 : ℝ) * (2 ^ (p1 - 1) * (2 ^ p2 * 2 ^ p3 * 2 ^ p4)) * δ := by ring
        _ ≤ (p1 : ℝ) * (2 : ℝ) ^ 6 * δ := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hδ
  have ht2 : ‖(b1 - b2) * (a2 * c1 * d1)‖ ≤ (p2 : ℝ) * (2 : ℝ) ^ 6 * δ := by
    by_cases hp2 : p2 = 0
    · simp [hp2, b1, b2]
    · rw [norm_mul, norm_mul, norm_mul]
      have h1 : ‖a2‖ * ‖c1‖ * ‖d1‖ ≤ 2 ^ p1 * 2 ^ p3 * 2 ^ p4 :=
        mul_le_mul (mul_le_mul ha2 hc1 (norm_nonneg _) (by positivity)) hd1 (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul hdb h1 (by positivity) (by positivity)
      refine h2.trans ?_
      have hpow : (2 : ℝ) ^ (p2 - 1) * ((2 : ℝ) ^ p1 * (2 : ℝ) ^ p3 * (2 : ℝ) ^ p4) ≤ (2 : ℝ) ^ 6 := by
        rw [← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (p2 : ℝ) * 2 ^ (p2 - 1) * δ * (2 ^ p1 * 2 ^ p3 * 2 ^ p4)
          = (p2 : ℝ) * (2 ^ (p2 - 1) * (2 ^ p1 * 2 ^ p3 * 2 ^ p4)) * δ := by ring
        _ ≤ (p2 : ℝ) * (2 : ℝ) ^ 6 * δ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hδ
  have ht3 : ‖(c1 - c2) * (a2 * b2 * d1)‖ ≤ (p3 : ℝ) * (2 : ℝ) ^ 6 * δ := by
    by_cases hp3 : p3 = 0
    · simp [hp3, c1, c2]
    · rw [norm_mul, norm_mul, norm_mul]
      have h1 : ‖a2‖ * ‖b2‖ * ‖d1‖ ≤ 2 ^ p1 * 2 ^ p2 * 2 ^ p4 :=
        mul_le_mul (mul_le_mul ha2 hb2 (norm_nonneg _) (by positivity)) hd1 (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul hdc h1 (by positivity) (by positivity)
      refine h2.trans ?_
      have hpow : (2 : ℝ) ^ (p3 - 1) * ((2 : ℝ) ^ p1 * (2 : ℝ) ^ p2 * (2 : ℝ) ^ p4) ≤ (2 : ℝ) ^ 6 := by
        rw [← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (p3 : ℝ) * 2 ^ (p3 - 1) * δ * (2 ^ p1 * 2 ^ p2 * 2 ^ p4)
          = (p3 : ℝ) * (2 ^ (p3 - 1) * (2 ^ p1 * 2 ^ p2 * 2 ^ p4)) * δ := by ring
        _ ≤ (p3 : ℝ) * (2 : ℝ) ^ 6 * δ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hδ
  have ht4 : ‖(d1 - d2) * (a2 * b2 * c2)‖ ≤ (p4 : ℝ) * (2 : ℝ) ^ 6 * δ := by
    by_cases hp4 : p4 = 0
    · simp [hp4, d1, d2]
    · rw [norm_mul, norm_mul, norm_mul]
      have h1 : ‖a2‖ * ‖b2‖ * ‖c2‖ ≤ 2 ^ p1 * 2 ^ p2 * 2 ^ p3 :=
        mul_le_mul (mul_le_mul ha2 hb2 (norm_nonneg _) (by positivity)) hc2 (norm_nonneg _) (by positivity)
      have h2 := mul_le_mul hdd h1 (by positivity) (by positivity)
      refine h2.trans ?_
      have hpow : (2 : ℝ) ^ (p4 - 1) * ((2 : ℝ) ^ p1 * (2 : ℝ) ^ p2 * (2 : ℝ) ^ p3) ≤ (2 : ℝ) ^ 6 := by
        rw [← pow_add, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc (p4 : ℝ) * 2 ^ (p4 - 1) * δ * (2 ^ p1 * 2 ^ p2 * 2 ^ p3)
          = (p4 : ℝ) * (2 ^ (p4 - 1) * (2 ^ p1 * 2 ^ p2 * 2 ^ p3)) * δ := by ring
        _ ≤ (p4 : ℝ) * (2 : ℝ) ^ 6 * δ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) hδ
  have hsum_deg : (p1 : ℝ) + (p2 : ℝ) + (p3 : ℝ) + (p4 : ℝ) ≤ 7 := by exact_mod_cast hdeg
  calc ‖(a1 - a2) * (b1 * c1 * d1) + (b1 - b2) * (a2 * c1 * d1) +
          (c1 - c2) * (a2 * b2 * d1) + (d1 - d2) * (a2 * b2 * c2)‖
      ≤ ‖(a1 - a2) * (b1 * c1 * d1)‖ + ‖(b1 - b2) * (a2 * c1 * d1)‖ +
          ‖(c1 - c2) * (a2 * b2 * d1)‖ + ‖(d1 - d2) * (a2 * b2 * c2)‖ := by
        linarith [norm_add_le ((a1 - a2) * (b1 * c1 * d1) + (b1 - b2) * (a2 * c1 * d1) + (c1 - c2) * (a2 * b2 * d1))
            ((d1 - d2) * (a2 * b2 * c2)),
          norm_add_le ((a1 - a2) * (b1 * c1 * d1) + (b1 - b2) * (a2 * c1 * d1)) ((c1 - c2) * (a2 * b2 * d1)),
          norm_add_le ((a1 - a2) * (b1 * c1 * d1)) ((b1 - b2) * (a2 * c1 * d1))]
    _ ≤ ((p1 : ℝ) + (p2 : ℝ) + (p3 : ℝ) + (p4 : ℝ)) * (2 : ℝ) ^ 6 * δ := by linarith
    _ ≤ 7 * (2 : ℝ) ^ 6 * δ := by nlinarith

private lemma norm_complex_le_sum (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  have h := Complex.norm_le_abs_re_add_abs_im z
  exact h

private lemma unpack_norm_le_two {x : Fin 70 → ℝ} (hx : ∀ k, |x k| ≤ 11 / 10) (i : Fin 19) :
    ‖unpackZ x i‖ ≤ 2 ∧ ‖unpackW x i‖ ≤ 2 := by
  have hcoord : ∀ c : Fin 4, |orbitCoordR x i c| ≤ 11 / 10 := fun c => by
    dsimp only [orbitCoordR]
    cases orbitVarIdx i c with
    | none => split_ifs <;> norm_num
    | some k => exact hx k
  have hsq : ∀ a b : ℝ, |a| ≤ 11 / 10 → |b| ≤ 11 / 10 → ‖(⟨a, b⟩ : ℂ)‖ ≤ 2 := fun a b ha hb => by
    have h1 : ‖(⟨a, b⟩ : ℂ)‖ ^ 2 ≤ 4 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have ha2 : a * a ≤ (11 / 10 : ℝ) ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg a) ha 2
      have hb2 : b * b ≤ (11 / 10 : ℝ) ^ 2 := by
        rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg b) hb 2
      linarith
    have hnn : 0 ≤ ‖(⟨a, b⟩ : ℂ)‖ := norm_nonneg _
    nlinarith
  exact ⟨hsq _ _ (hcoord 0) (hcoord 1), hsq _ _ (hcoord 2) (hcoord 3)⟩

private lemma unpack_diff_le {x y : Fin 70 → ℝ} (i : Fin 19) :
    ‖unpackZ x i - unpackZ y i‖ ≤ 2 * ‖x - y‖ ∧ ‖unpackW x i - unpackW y i‖ ≤ 2 * ‖x - y‖ := by
  have hcoord : ∀ c : Fin 4, |orbitCoordR x i c - orbitCoordR y i c| ≤ ‖x - y‖ := fun c => by
    dsimp only [orbitCoordR]
    cases orbitVarIdx i c with
    | none => split_ifs <;> simp [norm_nonneg]
    | some k =>
      have h := norm_le_pi_norm (x - y) k
      simpa [Real.norm_eq_abs] using h
  constructor
  · calc ‖unpackZ x i - unpackZ y i‖
        ≤ |(unpackZ x i - unpackZ y i).re| + |(unpackZ x i - unpackZ y i).im| := norm_complex_le_sum _
      _ = |orbitCoordR x i 0 - orbitCoordR y i 0| + |orbitCoordR x i 1 - orbitCoordR y i 1| := by
          simp [unpackZ]
      _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add (hcoord 0) (hcoord 1)
      _ = 2 * ‖x - y‖ := by ring
  · calc ‖unpackW x i - unpackW y i‖
        ≤ |(unpackW x i - unpackW y i).re| + |(unpackW x i - unpackW y i).im| := norm_complex_le_sum _
      _ = |orbitCoordR x i 2 - orbitCoordR y i 2| + |orbitCoordR x i 3 - orbitCoordR y i 3| := by
          simp [unpackW]
      _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add (hcoord 2) (hcoord 3)
      _ = 2 * ‖x - y‖ := by ring

private lemma abs_rpart_le_norm (isImag : Bool) (z : ℂ) : |rpart isImag z| ≤ ‖z‖ := by
  cases isImag
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

private lemma DF_lipschitz {x y : Fin 70 → ℝ}
    (hx : ∀ k, |x k| ≤ 11 / 10) (hy : ∀ k, |y k| ≤ 11 / 10) (e : Fin 70) :
    ∑ k : Fin 70, |DF_real x e k - DF_real y e k| ≤ 600000 * ‖x - y‖ := by
  have hterm : ∀ k : Fin 70, |DF_real x e k - DF_real y e k| ≤ 7168 * ‖x - y‖ := fun k => by
    dsimp only [DF_real]
    split_ifs with he h1
    · have hcd : |orbitCoordR x (varOrbit k).1 (varOrbit k).2 -
          orbitCoordR y (varOrbit k).1 (varOrbit k).2| ≤ ‖x - y‖ := by
        dsimp only [orbitCoordR]
        cases orbitVarIdx (varOrbit k).1 (varOrbit k).2 with
        | none => split_ifs <;> simp [norm_nonneg]
        | some j => simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) j
      calc |2 * orbitCoordR x (varOrbit k).1 (varOrbit k).2 -
              2 * orbitCoordR y (varOrbit k).1 (varOrbit k).2|
          = 2 * |orbitCoordR x (varOrbit k).1 (varOrbit k).2 -
              orbitCoordR y (varOrbit k).1 (varOrbit k).2| := by rw [← mul_sub, abs_mul]; norm_num
        _ ≤ 2 * ‖x - y‖ := by linarith
        _ ≤ 7168 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]
    · simp
    · set q := eqSpecs ⟨e.1 - 18, by omega⟩
      have hdeg8 : q.deg ≤ 8 := (eqSpecs_bounds ⟨e.1 - 18, by omega⟩).2.1
      set i := (varOrbit k).1
      set c := (varOrbit k).2
      have hsub : rpart q.isImag (monomDerivC q (unpackZ x i) (unpackW x i) c) -
          rpart q.isImag (monomDerivC q (unpackZ y i) (unpackW y i) c) =
          rpart q.isImag (monomDerivC q (unpackZ x i) (unpackW x i) c -
            monomDerivC q (unpackZ y i) (unpackW y i) c) := by
        cases q.isImag <;> simp [rpart]
      rw [hsub]
      refine (abs_rpart_le_norm q.isImag _).trans ?_
      have hnx := unpack_norm_le_two hx i
      have hny := unpack_norm_le_two hy i
      have hdiff := unpack_diff_le (x := x) (y := y) i
      have hδ : 0 ≤ 2 * ‖x - y‖ := by positivity
      have hbound4 : ∀ p1 p2 p3 p4 : ℕ, p1 + p2 + p3 + p4 ≤ 7 →
          ‖(unpackZ x i) ^ p1 * (starRingEnd ℂ (unpackZ x i)) ^ p2 *
              (unpackW x i) ^ p3 * (starRingEnd ℂ (unpackW x i)) ^ p4 -
            (unpackZ y i) ^ p1 * (starRingEnd ℂ (unpackZ y i)) ^ p2 *
              (unpackW y i) ^ p3 * (starRingEnd ℂ (unpackW y i)) ^ p4‖ ≤ 896 * ‖x - y‖ := fun p1 p2 p3 p4 hp => by
        have hb := complex_monom4_lip hδ hnx.1 hnx.2 hny.1 hny.2 hdiff.1 hdiff.2 p1 p2 p3 p4 hp
        linarith
      have hA : ‖(if q.a = 0 then (0 : ℂ) else (q.a : ℂ) * (unpackZ x i) ^ (q.a - 1) * (starRingEnd ℂ (unpackZ x i)) ^ q.b * (unpackW x i) ^ q.c * (starRingEnd ℂ (unpackW x i)) ^ q.d) -
          (if q.a = 0 then (0 : ℂ) else (q.a : ℂ) * (unpackZ y i) ^ (q.a - 1) * (starRingEnd ℂ (unpackZ y i)) ^ q.b * (unpackW y i) ^ q.c * (starRingEnd ℂ (unpackW y i)) ^ q.d)‖ ≤
          (q.a : ℝ) * (896 * ‖x - y‖) := by
        split_ifs with h0
        · simp [h0]
        · have hfac : (q.a : ℂ) * (unpackZ x i) ^ (q.a - 1) * (starRingEnd ℂ (unpackZ x i)) ^ q.b * (unpackW x i) ^ q.c * (starRingEnd ℂ (unpackW x i)) ^ q.d -
              (q.a : ℂ) * (unpackZ y i) ^ (q.a - 1) * (starRingEnd ℂ (unpackZ y i)) ^ q.b * (unpackW y i) ^ q.c * (starRingEnd ℂ (unpackW y i)) ^ q.d =
              (q.a : ℂ) * ((unpackZ x i) ^ (q.a - 1) * (starRingEnd ℂ (unpackZ x i)) ^ q.b * (unpackW x i) ^ q.c * (starRingEnd ℂ (unpackW x i)) ^ q.d -
              (unpackZ y i) ^ (q.a - 1) * (starRingEnd ℂ (unpackZ y i)) ^ q.b * (unpackW y i) ^ q.c * (starRingEnd ℂ (unpackW y i)) ^ q.d) := by ring
          rw [hfac, norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hbound4 (q.a - 1) q.b q.c q.d (by dsimp only [EqSpec.deg] at hdeg8; omega)) (by positivity)
      have hB : ‖(if q.b = 0 then (0 : ℂ) else (q.b : ℂ) * (unpackZ x i) ^ q.a * (starRingEnd ℂ (unpackZ x i)) ^ (q.b - 1) * (unpackW x i) ^ q.c * (starRingEnd ℂ (unpackW x i)) ^ q.d) -
          (if q.b = 0 then (0 : ℂ) else (q.b : ℂ) * (unpackZ y i) ^ q.a * (starRingEnd ℂ (unpackZ y i)) ^ (q.b - 1) * (unpackW y i) ^ q.c * (starRingEnd ℂ (unpackW y i)) ^ q.d)‖ ≤
          (q.b : ℝ) * (896 * ‖x - y‖) := by
        split_ifs with h0
        · simp [h0]
        · have hfac : (q.b : ℂ) * (unpackZ x i) ^ q.a * (starRingEnd ℂ (unpackZ x i)) ^ (q.b - 1) * (unpackW x i) ^ q.c * (starRingEnd ℂ (unpackW x i)) ^ q.d -
              (q.b : ℂ) * (unpackZ y i) ^ q.a * (starRingEnd ℂ (unpackZ y i)) ^ (q.b - 1) * (unpackW y i) ^ q.c * (starRingEnd ℂ (unpackW y i)) ^ q.d =
              (q.b : ℂ) * ((unpackZ x i) ^ q.a * (starRingEnd ℂ (unpackZ x i)) ^ (q.b - 1) * (unpackW x i) ^ q.c * (starRingEnd ℂ (unpackW x i)) ^ q.d -
              (unpackZ y i) ^ q.a * (starRingEnd ℂ (unpackZ y i)) ^ (q.b - 1) * (unpackW y i) ^ q.c * (starRingEnd ℂ (unpackW y i)) ^ q.d) := by ring
          rw [hfac, norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hbound4 q.a (q.b - 1) q.c q.d (by dsimp only [EqSpec.deg] at hdeg8; omega)) (by positivity)
      have hC0 : ‖(if q.c = 0 then (0 : ℂ) else (q.c : ℂ) * (unpackZ x i) ^ q.a * (starRingEnd ℂ (unpackZ x i)) ^ q.b * (unpackW x i) ^ (q.c - 1) * (starRingEnd ℂ (unpackW x i)) ^ q.d) -
          (if q.c = 0 then (0 : ℂ) else (q.c : ℂ) * (unpackZ y i) ^ q.a * (starRingEnd ℂ (unpackZ y i)) ^ q.b * (unpackW y i) ^ (q.c - 1) * (starRingEnd ℂ (unpackW y i)) ^ q.d)‖ ≤
          (q.c : ℝ) * (896 * ‖x - y‖) := by
        split_ifs with h0
        · simp [h0]
        · have hfac : (q.c : ℂ) * (unpackZ x i) ^ q.a * (starRingEnd ℂ (unpackZ x i)) ^ q.b * (unpackW x i) ^ (q.c - 1) * (starRingEnd ℂ (unpackW x i)) ^ q.d -
              (q.c : ℂ) * (unpackZ y i) ^ q.a * (starRingEnd ℂ (unpackZ y i)) ^ q.b * (unpackW y i) ^ (q.c - 1) * (starRingEnd ℂ (unpackW y i)) ^ q.d =
              (q.c : ℂ) * ((unpackZ x i) ^ q.a * (starRingEnd ℂ (unpackZ x i)) ^ q.b * (unpackW x i) ^ (q.c - 1) * (starRingEnd ℂ (unpackW x i)) ^ q.d -
              (unpackZ y i) ^ q.a * (starRingEnd ℂ (unpackZ y i)) ^ q.b * (unpackW y i) ^ (q.c - 1) * (starRingEnd ℂ (unpackW y i)) ^ q.d) := by ring
          rw [hfac, norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hbound4 q.a q.b (q.c - 1) q.d (by dsimp only [EqSpec.deg] at hdeg8; omega)) (by positivity)
      have hD0 : ‖(if q.d = 0 then (0 : ℂ) else (q.d : ℂ) * (unpackZ x i) ^ q.a * (starRingEnd ℂ (unpackZ x i)) ^ q.b * (unpackW x i) ^ q.c * (starRingEnd ℂ (unpackW x i)) ^ (q.d - 1)) -
          (if q.d = 0 then (0 : ℂ) else (q.d : ℂ) * (unpackZ y i) ^ q.a * (starRingEnd ℂ (unpackZ y i)) ^ q.b * (unpackW y i) ^ q.c * (starRingEnd ℂ (unpackW y i)) ^ (q.d - 1))‖ ≤
          (q.d : ℝ) * (896 * ‖x - y‖) := by
        split_ifs with h0
        · simp [h0]
        · have hfac : (q.d : ℂ) * (unpackZ x i) ^ q.a * (starRingEnd ℂ (unpackZ x i)) ^ q.b * (unpackW x i) ^ q.c * (starRingEnd ℂ (unpackW x i)) ^ (q.d - 1) -
              (q.d : ℂ) * (unpackZ y i) ^ q.a * (starRingEnd ℂ (unpackZ y i)) ^ q.b * (unpackW y i) ^ q.c * (starRingEnd ℂ (unpackW y i)) ^ (q.d - 1) =
              (q.d : ℂ) * ((unpackZ x i) ^ q.a * (starRingEnd ℂ (unpackZ x i)) ^ q.b * (unpackW x i) ^ q.c * (starRingEnd ℂ (unpackW x i)) ^ (q.d - 1) -
              (unpackZ y i) ^ q.a * (starRingEnd ℂ (unpackZ y i)) ^ q.b * (unpackW y i) ^ q.c * (starRingEnd ℂ (unpackW y i)) ^ (q.d - 1)) := by ring
          rw [hfac, norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (hbound4 q.a q.b q.c (q.d - 1) (by dsimp only [EqSpec.deg] at hdeg8; omega)) (by positivity)
      have hab : (q.a : ℝ) + (q.b : ℝ) ≤ 8 := by dsimp only [EqSpec.deg] at hdeg8; exact_mod_cast (show q.a + q.b ≤ 8 by omega)
      have hcd : (q.c : ℝ) + (q.d : ℝ) ≤ 8 := by dsimp only [EqSpec.deg] at hdeg8; exact_mod_cast (show q.c + q.d ≤ 8 by omega)
      have h0 : ∀ z w : ℂ, monomDerivC q z w 0 =
          (if q.a = 0 then 0 else (q.a : ℂ) * z ^ (q.a - 1) * (starRingEnd ℂ z) ^ q.b * w ^ q.c * (starRingEnd ℂ w) ^ q.d) +
          (if q.b = 0 then 0 else (q.b : ℂ) * z ^ q.a * (starRingEnd ℂ z) ^ (q.b - 1) * w ^ q.c * (starRingEnd ℂ w) ^ q.d) := fun _ _ => rfl
      have h1 : ∀ z w : ℂ, monomDerivC q z w 1 =
          Complex.I * ((if q.a = 0 then 0 else (q.a : ℂ) * z ^ (q.a - 1) * (starRingEnd ℂ z) ^ q.b * w ^ q.c * (starRingEnd ℂ w) ^ q.d) -
          (if q.b = 0 then 0 else (q.b : ℂ) * z ^ q.a * (starRingEnd ℂ z) ^ (q.b - 1) * w ^ q.c * (starRingEnd ℂ w) ^ q.d)) := fun _ _ => rfl
      have h2 : ∀ z w : ℂ, monomDerivC q z w 2 =
          (if q.c = 0 then 0 else (q.c : ℂ) * z ^ q.a * (starRingEnd ℂ z) ^ q.b * w ^ (q.c - 1) * (starRingEnd ℂ w) ^ q.d) +
          (if q.d = 0 then 0 else (q.d : ℂ) * z ^ q.a * (starRingEnd ℂ z) ^ q.b * w ^ q.c * (starRingEnd ℂ w) ^ (q.d - 1)) := fun _ _ => rfl
      have h3 : ∀ z w : ℂ, monomDerivC q z w 3 =
          Complex.I * ((if q.c = 0 then 0 else (q.c : ℂ) * z ^ q.a * (starRingEnd ℂ z) ^ q.b * w ^ (q.c - 1) * (starRingEnd ℂ w) ^ q.d) -
          (if q.d = 0 then 0 else (q.d : ℂ) * z ^ q.a * (starRingEnd ℂ z) ^ q.b * w ^ q.c * (starRingEnd ℂ w) ^ (q.d - 1))) := fun _ _ => rfl
      have hc_eq : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by
        have hlt := c.2
        have hc_val : c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 2 ∨ c.1 = 3 := by omega
        rcases hc_val with h | h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
      rcases hc_eq with hc | hc | hc | hc
      · rw [hc, h0, h0]
        have hsplit : ∀ a1 b1 a2 b2 : ℂ, (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) := fun _ _ _ _ => by ring
        rw [hsplit]
        calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ ((q.a : ℝ) + (q.b : ℝ)) * (896 * ‖x - y‖) := by linarith [hA, hB]
          _ ≤ 7168 * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
      · rw [hc, h1, h1]
        have hsplit : ∀ a1 b1 a2 b2 : ℂ, Complex.I * (a1 - b1) - Complex.I * (a2 - b2) =
            Complex.I * ((a1 - a2) - (b1 - b2)) := fun _ _ _ _ => by ring
        rw [hsplit, norm_mul, Complex.norm_I, one_mul]
        calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ ((q.a : ℝ) + (q.b : ℝ)) * (896 * ‖x - y‖) := by linarith [hA, hB]
          _ ≤ 7168 * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
      · rw [hc, h2, h2]
        have hsplit : ∀ a1 b1 a2 b2 : ℂ, (a1 + b1) - (a2 + b2) = (a1 - a2) + (b1 - b2) := fun _ _ _ _ => by ring
        rw [hsplit]
        calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ ((q.c : ℝ) + (q.d : ℝ)) * (896 * ‖x - y‖) := by linarith [hC0, hD0]
          _ ≤ 7168 * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
      · rw [hc, h3, h3]
        have hsplit : ∀ a1 b1 a2 b2 : ℂ, Complex.I * (a1 - b1) - Complex.I * (a2 - b2) =
            Complex.I * ((a1 - a2) - (b1 - b2)) := fun _ _ _ _ => by ring
        rw [hsplit, norm_mul, Complex.norm_I, one_mul]
        calc ‖_‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ ((q.c : ℝ) + (q.d : ℝ)) * (896 * ‖x - y‖) := by linarith [hC0, hD0]
          _ ≤ 7168 * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
  calc ∑ k : Fin 70, |DF_real x e k - DF_real y e k|
      ≤ ∑ _k : Fin 70, (7168 * ‖x - y‖) := Finset.sum_le_sum fun k _ => hterm k
    _ = 70 * (7168 * ‖x - y‖) := by simp
    _ ≤ 600000 * ‖x - y‖ := by linarith [norm_nonneg (x - y)]

-- Elementary Banach Fixed Point Theorem on Fin 70 → ℝ for H(y) = y - F(a + A y)!
private lemma banach_fixed_point_70
    {a a_tilde : Fin 70 → ℝ} {J_apx A : Fin 70 → Fin 70 → ℝ}
    (ha_bound : ∀ k, |a k| ≤ 105 / 100)
    (ha_at : ∀ k, |a k - a_tilde k| ≤ (10 : ℝ) ^ (-10 : ℤ))
    (hA_norm : ∀ k, ∑ j : Fin 70, |A k j| ≤ 200)
    (hFa : ∀ e, |F_real a e| ≤ 5 * (10 : ℝ) ^ (-14 : ℤ))
    (hJ_apx : ∀ e k, |DF_real a_tilde e k - J_apx e k| ≤ (10 : ℝ) ^ (-6 : ℤ))
    (hJA_inv : ∀ e, ∑ j : Fin 70, |(∑ k : Fin 70, J_apx e k * A k j) - (if e = j then 1 else 0)| ≤ 1 / 5) :
    ∃ x : Fin 70 → ℝ, (∀ k, |x k - a k| ≤ 2 * (10 : ℝ) ^ (-11 : ℤ)) ∧ ∀ e, F_real x e = 0 := by
  let ρ : ℝ := (10 : ℝ) ^ (-13 : ℤ)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  let mulA : (Fin 70 → ℝ) → (Fin 70 → ℝ) := fun y k => ∑ j : Fin 70, A k j * y j
  let H : (Fin 70 → ℝ) → (Fin 70 → ℝ) := fun y e => y e - F_real (fun k => a k + mulA y k) e
  have hmulA_norm : ∀ y : Fin 70 → ℝ, ∀ k, |mulA y k| ≤ 200 * ‖y‖ := fun y k => by
    calc |∑ j : Fin 70, A k j * y j|
        ≤ ∑ j : Fin 70, |A k j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 70, |A k j| * ‖y‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y j) (abs_nonneg _)
      _ = (∑ j : Fin 70, |A k j|) * ‖y‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ 200 * ‖y‖ := mul_le_mul_of_nonneg_right (hA_norm k) (norm_nonneg _)
  have hat_bound : ∀ k, |a_tilde k| ≤ 11 / 10 := fun k => by
    have h1 := ha_bound k
    have h2 := ha_at k
    have h4 : |a_tilde k| - |a k| ≤ |a k - a_tilde k| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (a_tilde k) (a k)
    calc |a_tilde k| ≤ |a k| + |a k - a_tilde k| := by linarith only [h4]
      _ ≤ 105 / 100 + (10 : ℝ) ^ (-10 : ℤ) := add_le_add h1 h2
      _ ≤ 11 / 10 := by norm_num
  have hball_x : ∀ y : Fin 70 → ℝ, ‖y‖ ≤ ρ → ∀ k, |a k + mulA y k| ≤ 11 / 10 := fun y hy k => by
    have h1 := ha_bound k
    have h2 : |mulA y k| ≤ 200 * ρ := (hmulA_norm y k).trans (mul_le_mul_of_nonneg_left hy (by norm_num))
    calc |a k + mulA y k| ≤ |a k| + |mulA y k| := abs_add_le _ _
      _ ≤ 105 / 100 + 200 * ρ := add_le_add h1 h2
      _ ≤ 11 / 10 := by dsimp only [ρ]; norm_num
  -- Key contraction estimate: for any y1, y2 in closedBall 0 ρ, ‖H y2 - H y1‖ ≤ (1/2) * ‖y2 - y1‖!
  have hcontr : ∀ y1 y2 : Fin 70 → ℝ, ‖y1‖ ≤ ρ → ‖y2‖ ≤ ρ →
      ‖H y2 - H y1‖ ≤ (1 / 2) * ‖y2 - y1‖ := by
    intro y1 y2 hy1 hy2
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro e
    rw [Pi.sub_apply, Real.norm_eq_abs]
    let d : Fin 70 → ℝ := y2 - y1
    let g : ℝ → ℝ := fun s => H (fun j => y1 j + s * d j) e
    have hg_der : ∀ s : ℝ, HasDerivAt g
        (d e - ∑ k : Fin 70, DF_real (fun k => a k + mulA y1 k + s * mulA d k) e k * mulA d k) s := fun s => by
      have h1 : HasDerivAt (fun r => y1 e + r * d e) (d e) s := by
        simpa using ((hasDerivAt_id s).mul_const (d e)).const_add (y1 e)
      have h2 := hasDerivAt_F_line (fun k => a k + mulA y1 k) (mulA d) e s
      have hfun : g = fun r => (y1 e + r * d e) - F_real (fun k => (a k + mulA y1 k) + r * mulA d k) e := by
        ext r; dsimp only [g, H, mulA]
        congr 2; ext k
        simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (A k _) r, ← Finset.mul_sum]
        ring
      rw [hfun]
      exact h1.sub h2
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope g _ zero_lt_one
      (fun s _ => (hg_der s).continuousAt.continuousWithinAt)
      (fun s _ => hg_der s)
    have hgd : H y2 e - H y1 e = g 1 - g 0 := by
      dsimp only [g, d]
      have h1 : (fun j => y1 j + 1 * (y2 - y1) j) = y2 := funext fun j => by simp
      have h0 : (fun j => y1 j + 0 * (y2 - y1) j) = y1 := funext fun j => by simp
      rw [h1, h0]
    rw [sub_zero, div_one] at hslope
    rw [hgd, ← hslope]
    let yt : Fin 70 → ℝ := fun j => y1 j + t * d j
    have hyt_norm : ‖yt‖ ≤ ρ := by
      rw [pi_norm_le_iff_of_nonneg hρ_pos.le]
      intro j
      rw [Real.norm_eq_abs]
      have h1 : |y1 j| ≤ ρ := (show |y1 j| ≤ ‖y1‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm y1 j).trans hy1
      have h2 : |y2 j| ≤ ρ := (show |y2 j| ≤ ‖y2‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm y2 j).trans hy2
      have hcomb : yt j = (1 - t) * y1 j + t * y2 j := by dsimp only [yt, d]; simp; ring
      rw [hcomb]
      calc |(1 - t) * y1 j + t * y2 j|
          ≤ |(1 - t) * y1 j| + |t * y2 j| := abs_add_le _ _
        _ = (1 - t) * |y1 j| + t * |y2 j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1.le]
        _ ≤ (1 - t) * ρ + t * ρ := by nlinarith [ht.1, ht.2]
        _ = ρ := by ring
    let xt : Fin 70 → ℝ := fun k => a k + mulA yt k
    have hxt_eq : (fun k => a k + mulA y1 k + t * mulA d k) = xt := by
      ext k; dsimp only [xt, yt, mulA]
      simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (A k _) t, ← Finset.mul_sum]
      ring
    rw [hxt_eq]
    have hrewrite : d e - ∑ k : Fin 70, DF_real xt e k * mulA d k =
        ∑ j : Fin 70, ((if e = j then (1 : ℝ) else 0) - ∑ k : Fin 70, DF_real xt e k * A k j) * d j := by
      dsimp only [mulA]
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hrewrite]
    -- Bound row sum ∑ j, |δ_{e,j} - ∑ k, DF(xt)_{e,k} * A_{k,j}| ≤ 1/2!
    have hrow_sum : ∑ j : Fin 70, |(if e = j then (1 : ℝ) else 0) - ∑ k : Fin 70, DF_real xt e k * A k j| ≤ 1 / 2 := by
      have htri : ∀ j : Fin 70,
          |(if e = j then (1 : ℝ) else 0) - ∑ k : Fin 70, DF_real xt e k * A k j| ≤
          |(∑ k : Fin 70, J_apx e k * A k j) - (if e = j then 1 else 0)| +
          ∑ k : Fin 70, |DF_real xt e k - J_apx e k| * |A k j| := fun j => by
        have hsp : (if e = j then (1 : ℝ) else 0) - ∑ k : Fin 70, DF_real xt e k * A k j =
            -((∑ k : Fin 70, J_apx e k * A k j) - (if e = j then 1 else 0)) -
            ∑ k : Fin 70, (DF_real xt e k - J_apx e k) * A k j := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
        rw [hsp]
        calc |-((∑ k : Fin 70, J_apx e k * A k j) - (if e = j then 1 else 0)) -
                ∑ k : Fin 70, (DF_real xt e k - J_apx e k) * A k j|
            ≤ |-((∑ k : Fin 70, J_apx e k * A k j) - (if e = j then 1 else 0))| +
              |∑ k : Fin 70, (DF_real xt e k - J_apx e k) * A k j| := abs_sub _ _
          _ ≤ |(∑ k : Fin 70, J_apx e k * A k j) - (if e = j then 1 else 0)| +
              ∑ k : Fin 70, |(DF_real xt e k - J_apx e k) * A k j| := by
              rw [abs_neg]; exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
          _ = _ := by simp_rw [abs_mul]
      calc ∑ j : Fin 70, |(if e = j then (1 : ℝ) else 0) - ∑ k : Fin 70, DF_real xt e k * A k j|
          ≤ ∑ j : Fin 70, (|(∑ k : Fin 70, J_apx e k * A k j) - (if e = j then 1 else 0)| +
              ∑ k : Fin 70, |DF_real xt e k - J_apx e k| * |A k j|) := Finset.sum_le_sum fun j _ => htri j
        _ = (∑ j : Fin 70, |(∑ k : Fin 70, J_apx e k * A k j) - (if e = j then 1 else 0)|) +
            ∑ k : Fin 70, |DF_real xt e k - J_apx e k| * (∑ j : Fin 70, |A k j|) := by
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        _ ≤ 1 / 5 + (∑ k : Fin 70, |DF_real xt e k - J_apx e k|) * 200 := by
            refine add_le_add (hJA_inv e) ?_
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hA_norm k) (abs_nonneg _)
        _ ≤ 1 / 2 := by
            have hdiff_xt_at : ‖xt - a_tilde‖ ≤ 2 * (10 : ℝ) ^ (-10 : ℤ) := by
              rw [pi_norm_le_iff_of_nonneg (by positivity)]
              intro k; rw [Pi.sub_apply, Real.norm_eq_abs]
              have h1 : xt k - a_tilde k = (a k - a_tilde k) + mulA yt k := by dsimp only [xt]; ring
              rw [h1]
              have h2 : |mulA yt k| ≤ 200 * ρ := (hmulA_norm yt k).trans (mul_le_mul_of_nonneg_left hyt_norm (by norm_num))
              have h3 : 200 * ρ ≤ (10 : ℝ) ^ (-10 : ℤ) := by dsimp only [ρ]; norm_num
              calc |(a k - a_tilde k) + mulA yt k| ≤ |a k - a_tilde k| + |mulA yt k| := abs_add_le _ _
                _ ≤ 2 * (10 : ℝ) ^ (-10 : ℤ) := by linarith [ha_at k]
            have hlip : ∑ k : Fin 70, |DF_real xt e k - DF_real a_tilde e k| ≤ 600000 * (2 * (10 : ℝ) ^ (-10 : ℤ)) :=
              (DF_lipschitz (hball_x yt hyt_norm) hat_bound e).trans (mul_le_mul_of_nonneg_left hdiff_xt_at (by norm_num))
            have htot : ∑ k : Fin 70, |DF_real xt e k - J_apx e k| ≤
                600000 * (2 * (10 : ℝ) ^ (-10 : ℤ)) + 70 * (10 : ℝ) ^ (-6 : ℤ) := by
              calc ∑ k : Fin 70, |DF_real xt e k - J_apx e k|
                  ≤ ∑ k : Fin 70, (|DF_real xt e k - DF_real a_tilde e k| + |DF_real a_tilde e k - J_apx e k|) :=
                    Finset.sum_le_sum fun k _ => abs_sub_le _ _ _
                _ = (∑ k : Fin 70, |DF_real xt e k - DF_real a_tilde e k|) +
                    ∑ k : Fin 70, |DF_real a_tilde e k - J_apx e k| := Finset.sum_add_distrib
                _ ≤ 600000 * (2 * (10 : ℝ) ^ (-10 : ℤ)) + ∑ _k : Fin 70, (10 : ℝ) ^ (-6 : ℤ) :=
                    add_le_add hlip (Finset.sum_le_sum fun k _ => hJ_apx e k)
                _ = _ := by simp
            have hnum : (600000 * (2 * (10 : ℝ) ^ (-10 : ℤ)) + 70 * (10 : ℝ) ^ (-6 : ℤ)) * 200 ≤ 3 / 10 := by
              norm_num
            have hmul200 : (∑ k : Fin 70, |DF_real xt e k - J_apx e k|) * 200 ≤ 3 / 10 :=
              (mul_le_mul_of_nonneg_right htot (by norm_num)).trans hnum
            linarith only [hmul200]
    calc |∑ j : Fin 70, ((if e = j then (1 : ℝ) else 0) - ∑ k : Fin 70, DF_real xt e k * A k j) * d j|
        ≤ ∑ j : Fin 70, |((if e = j then (1 : ℝ) else 0) - ∑ k : Fin 70, DF_real xt e k * A k j) * d j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 70, |(if e = j then (1 : ℝ) else 0) - ∑ k : Fin 70, DF_real xt e k * A k j| * ‖d‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm d j) (abs_nonneg _)
      _ = (∑ j : Fin 70, |(if e = j then (1 : ℝ) else 0) - ∑ k : Fin 70, DF_real xt e k * A k j|) * ‖d‖ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / 2) * ‖y2 - y1‖ := mul_le_mul_of_nonneg_right hrow_sum (norm_nonneg _)
  -- Self-map on closedBall 0 ρ:
  have hH0 : ‖H 0‖ ≤ ρ / 2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro e
    have hm0 : mulA 0 = 0 := by ext k; simp [mulA]
    have hHe : H 0 e = -F_real a e := by
      dsimp only [H]; rw [hm0]; simp
    rw [hHe, Real.norm_eq_abs, abs_neg]
    have h1 := hFa e
    have h2 : 5 * (10 : ℝ) ^ (-14 : ℤ) = ρ / 2 := by dsimp only [ρ]; norm_num
    exact h1.trans h2.le
  have hself : ∀ y : Fin 70 → ℝ, ‖y‖ ≤ ρ → ‖H y‖ ≤ ρ := fun y hy => by
    calc ‖H y‖ = ‖(H y - H 0) + H 0‖ := by abel_nf
      _ ≤ ‖H y - H 0‖ + ‖H 0‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖y - 0‖ + ρ / 2 := add_le_add (hcontr 0 y (by simp [hρ_pos.le]) hy) hH0
      _ ≤ (1 / 2) * ρ + ρ / 2 := by
          rw [sub_zero]
          exact add_le_add (mul_le_mul_of_nonneg_left hy (by norm_num)) le_rfl
      _ = ρ := by ring
  -- Iterate y_{n+1} = H y_n starting from y_0 = 0
  let seq : ℕ → (Fin 70 → ℝ) := fun n => H^[n] 0
  have hseq_ball : ∀ n, ‖seq n‖ ≤ ρ := by
    intro n; induction n with
    | zero => simp [seq, hρ_pos.le]
    | succ n ih =>
      simp only [seq, Function.iterate_succ_apply']
      exact hself (seq n) ih
  have hseq_step : ∀ n, ‖seq (n + 1) - seq n‖ ≤ (ρ / 2) * (1 / 2) ^ n := by
    intro n; induction n with
    | zero => simpa [seq] using hH0
    | succ n ih =>
      have h1 : seq (n + 2) - seq (n + 1) = H (seq (n + 1)) - H (seq n) := by
        simp [seq, Function.iterate_succ_apply']
      rw [h1]
      calc ‖H (seq (n + 1)) - H (seq n)‖
          ≤ (1 / 2) * ‖seq (n + 1) - seq n‖ := hcontr (seq n) (seq (n + 1)) (hseq_ball n) (hseq_ball (n + 1))
        _ ≤ (1 / 2) * ((ρ / 2) * (1 / 2) ^ n) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (ρ / 2) * (1 / 2) ^ (n + 1) := by rw [pow_succ']; ring
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (1 / 2) (ρ / 2) (by norm_num) (fun n => by
      rw [dist_eq_norm, norm_sub_rev]; exact hseq_step n)
  obtain ⟨y_star, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hy_star_ball : ‖y_star‖ ≤ ρ := by
    have hclosed : IsClosed (Metric.closedBall (0 : Fin 70 → ℝ) ρ) := Metric.isClosed_closedBall
    have hmem : y_star ∈ Metric.closedBall (0 : Fin 70 → ℝ) ρ :=
      hclosed.mem_of_tendsto hy_lim (Filter.Eventually.of_forall fun n => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hseq_ball n)
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  -- H(y_star) = y_star by uniqueness of limits
  have hH_lim : Filter.Tendsto (fun n => H (seq n)) Filter.atTop (nhds (H y_star)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhds.mp hy_lim ε hε
    filter_upwards [h1] with n hn
    rw [dist_eq_norm] at hn ⊢
    calc ‖H (seq n) - H y_star‖ ≤ (1 / 2) * ‖seq n - y_star‖ := hcontr y_star (seq n) hy_star_ball (hseq_ball n)
      _ < ε := by linarith [norm_nonneg (seq n - y_star)]
  have hshift_lim : Filter.Tendsto (fun n => H (seq n)) Filter.atTop (nhds y_star) := by
    have h1 : (fun n => H (seq n)) = fun n => seq (n + 1) := funext fun n => by
      simp [seq, Function.iterate_succ_apply']
    rw [h1]
    exact hy_lim.comp (Filter.tendsto_add_atTop_nat 1)
  have hfix : H y_star = y_star := tendsto_nhds_unique hH_lim hshift_lim
  refine ⟨fun k => a k + mulA y_star k, fun k => ?_, fun e => ?_⟩
  · have h1 : (a k + mulA y_star k) - a k = mulA y_star k := by ring
    rw [h1]
    calc |mulA y_star k| ≤ 200 * ‖y_star‖ := hmulA_norm y_star k
      _ ≤ 200 * ρ := mul_le_mul_of_nonneg_left hy_star_ball (by norm_num)
      _ = 2 * (10 : ℝ) ^ (-11 : ℤ) := by dsimp only [ρ]; norm_num
  · have he := congrFun hfix e
    dsimp only [H] at he
    linarith


-- ============================================================================
-- Section 5: Explicit Rational Certificates (a, a_tilde, J_rows, A_cols)
-- ============================================================================

private def Da_val : Int := 100000000000000000
private def Dat_val : Int := 10000000000
private def SJ_val : Nat := 1000000
private def SA_val : Nat := 100000

private def a_int : V70 := ⟨
  ⟨75284943256223700, (-65819277714869962), (-32845798428663246), 13730203297124900, 48392189964129139, (-79942673169458642), (-77231787698589032), 1748037371903378, (-63178447662217286), (-6378015774437396)⟩,
  ⟨(-10797596402589913), (-42397582999295708), 47146352061885735, 76570740854463016, (-66365339368426349), 36626058439494608, 61804100299083214, 20842906705188404, (-9423439152581310), 39738731433559852⟩,
  ⟨(-69421294854198665), 59268168854414675, (-58727428460288117), 58453565687222738, (-55701535752297138), 5622163260422229, (-16188401309839646), (-86659428009895859), 7575765959349364, 46590631785353828⟩,
  ⟨(-73713260259170218), (-22992593434979639), 34226521484806538, (-53537287343940431), (-57350304086869934), (-58610896818455013), 52025732839596533, 23854318640088980, 21182290770618049, (-80864430962364760)⟩,
  ⟨(-40342822384237554), (-37211705751225572), (-25105435233986457), 95981255617748261, (-10006409120495293), 7562239632929382, 20203594605645579, 26030058188980065, (-31868402073035211), 88874382051299832⟩,
  ⟨(-30657288068302039), 80426542163530488, 48551799524294495, 15310936185214636, (-34145350527595346), (-15227540476129403), (-81219665878154622), 44783735027757687, (-9905262936738498), (-51592572012824650)⟩,
  ⟨(-48353569717826909), 70014459755102230, 66986551387253323, 19466833422752528, 69991249077126397, (-15331972552718983), (-16259444526961846), 28846619918577457, 78311393996773705, 52638660252991394⟩⟩

private def at_int : V70 := ⟨
  ⟨7528494326, (-6581927771), (-3284579843), 1373020330, 4839218996, (-7994267317), (-7723178770), 174803737, (-6317844766), (-637801577)⟩,
  ⟨(-1079759640), (-4239758300), 4714635206, 7657074085, (-6636533937), 3662605844, 6180410030, 2084290671, (-942343915), 3973873143⟩,
  ⟨(-6942129485), 5926816885, (-5872742846), 5845356569, (-5570153575), 562216326, (-1618840131), (-8665942801), 757576596, 4659063179⟩,
  ⟨(-7371326026), (-2299259343), 3422652148, (-5353728734), (-5735030409), (-5861089682), 5202573284, 2385431864, 2118229077, (-8086443096)⟩,
  ⟨(-4034282238), (-3721170575), (-2510543523), 9598125562, (-1000640912), 756223963, 2020359461, 2603005819, (-3186840207), 8887438205⟩,
  ⟨(-3065728807), 8042654216, 4855179952, 1531093619, (-3414535053), (-1522754048), (-8121966588), 4478373503, (-990526294), (-5159257201)⟩,
  ⟨(-4835356972), 7001445976, 6698655139, 1946683342, 6999124908, (-1533197255), (-1625944453), 2884661992, 7831139400, 5263866025⟩⟩

private def J_rows_m0 : M10 := ⟨
  ⟨⟨1505699, (-1316386), 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, (-656916), 274604, 967844, (-1598853), 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, (-1544636), 34961, (-1263569), (-127560)⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨(-215952), (-847952), 942927, 1531415, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, (-1327307), 732521, 1236082, 416858, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, (-188469), 794775⟩, ⟨(-1388426), 1185363, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, (-1174549), 1169071, (-1114031), 112443, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, (-323768), (-1733189), 151515, 931813⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨(-1474265), (-459852), 684530, (-1070746), 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, (-1147006), (-1172218), 1040515, 477086, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
⟩
private def J_rows_m1 : M10 := ⟨
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 423646, (-1617289)⟩, ⟨(-806856), (-744234), 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, (-502109), 1919625, (-200128), 151245, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 404072, 520601, (-637368), 1777488⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨(-613146), 1608531, 971036, 306219, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, (-682907), (-304551), (-1624393), 895675, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, (-198105), (-1031851)⟩, ⟨(-967071), 1400289, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 1339731, 389337, 1399825, (-306639), 0, 0, 0, 0⟩⟩,
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0, (-325189), 576932, 1566228, 1052773⟩⟩,
  ⟨⟨1505699, 0, (-656916), 274604, 0, 0, (-1544636), 34961, 0, 0⟩, ⟨(-215952), (-847952), 0, 0, (-1327307), 732521, 0, 0, (-188469), 794775⟩, ⟨0, 0, (-1174549), 1169071, 0, 0, (-323768), (-1733189), 0, 0⟩, ⟨(-1474265), (-459852), 0, 0, (-1147006), (-1172218), 0, 0, 423646, (-1617289)⟩, ⟨0, 0, (-502109), 1919625, 0, 0, 404072, 520601, 0, 0⟩, ⟨(-613146), 1608531, 0, 0, (-682907), (-304551), 0, 0, (-198105), (-1031851)⟩, ⟨0, 0, 1339731, 389337, 0, 0, (-325189), 576932, 0, 0⟩⟩,
  ⟨⟨1706807, 0, (-166510), 69605, 0, 0, (-1843617), 41728, 0, 0⟩, ⟨(-82673), (-324620), 0, 0, (-1525295), 841788, 0, 0, (-62872), 265132⟩, ⟨0, 0, (-1612827), 1605306, 0, 0, (-503260), (-2694041), 0, 0⟩, ⟨(-1758003), (-548355), 0, 0, (-1542561), (-1576468), 0, 0, 592066, (-2260240)⟩, ⟨0, 0, (-988419), 3778853, 0, 0, 87744, 113048, 0, 0⟩, ⟨(-908473), 2383295, 0, 0, (-190911), (-85139), 0, 0, (-109350), (-569563)⟩, ⟨0, 0, 1303868, 378915, 0, 0, (-71314), 126521, 0, 0⟩⟩
⟩
private def J_rows_m2 : M10 := ⟨
  ⟨⟨1451082, 0, (-31654), 13232, 0, 0, (-1650352), 37353, 0, 0⟩, ⟨(-23737), (-93205), 0, 0, (-1314612), 725515, 0, 0, (-15730), 66335⟩, ⟨0, 0, (-1660985), 1653239, 0, 0, (-586694), (-3140681), 0, 0⟩, ⟨(-1572263), (-490419), 0, 0, (-1555896), (-1590095), 0, 0, 620581, (-2369098)⟩, ⟨0, 0, (-1459305), 5579108, 0, 0, 14290, 18411, 0, 0⟩, ⟨(-1009536), 2648424, 0, 0, (-40028), (-17851), 0, 0, (-45270), (-235791)⟩, ⟨0, 0, 951724, 276579, 0, 0, (-11729), 20809, 0, 0⟩⟩,
  ⟨⟨1096597, 0, (-5349), 2236, 0, 0, (-1313197), 29722, 0, 0⟩, ⟨(-6058), (-23788), 0, 0, (-1007138), 555824, 0, 0, (-3498), 14753⟩, ⟨0, 0, (-1520517), 1513426, 0, 0, (-607966), (-3254550), 0, 0⟩, ⟨(-1249908), (-389870), 0, 0, (-1394973), (-1425636), 0, 0, 578195, (-2207287)⟩, ⟨0, 0, (-1915131), 7321787, 0, 0, 2069, 2665, 0, 0⟩, ⟨(-997193), 2616042, 0, 0, (-7460), (-3327), 0, 0, (-16659), (-86768)⟩, ⟨0, 0, 617498, 179450, 0, 0, (-1715), 3042, 0, 0⟩⟩,
  ⟨⟨0, 0, 483922, (-799427), (-328458), 137302, (-631784), (-63780), (-772318), 17480⟩, ⟨471464, 765707, (-107976), (-423976), 618041, 208429, (-663653), 366261, (-694213), 592682⟩, ⟨(-94234), 397387, (-557015), 56222, (-587274), 584536, 75758, 465906, (-161884), (-866594)⟩, ⟨342265, (-535373), (-737133), (-229926), 520257, 238543, (-573503), (-586109), (-403428), (-372117)⟩, ⟨211823, (-808644), (-100064), 75622, (-251054), 959813, (-318684), 888744, 202036, 260301⟩, ⟨485518, 153109, (-306573), 804265, (-812197), 447837, (-341454), (-152275), (-483536), 700145⟩, ⟨(-99053), (-515926), 699912, (-153320), 669866, 194668, 783114, 526387, (-162594), 288466⟩⟩,
  ⟨⟨(-658193), 752849, 799427, 483922, 137302, 328458, 63780, (-631784), 17480, 772318⟩, ⟨(-765707), 471464, (-423976), 107976, (-208429), 618041, 366261, 663653, (-592682), (-694213)⟩, ⟨397387, 94234, (-56222), (-557015), 584536, 587274, (-465906), 75758, (-866594), 161884⟩, ⟨535373, 342265, (-229926), 737133, (-238543), 520257, (-586109), 573503, 372117, (-403428)⟩, ⟨(-808644), (-211823), (-75622), (-100064), 959813, 251054, (-888744), (-318684), 260301, (-202036)⟩, ⟨(-153109), 485518, 804265, 306573, (-447837), (-812197), (-152275), 341454, (-700145), (-483536)⟩, ⟨(-515926), 99053, 153320, 699912, 194668, (-669866), (-526387), 783114, 288466, 162594⟩⟩,
  ⟨⟨0, 0, 237851, (-175106), (-41628), 17401, (-1129002), (-21043), (-460904), 10432⟩, ⟨171345, 465014, (-20668), (-81155), 798205, (-124775), (-381324), 210447, (-172511), 338039⟩, ⟨(-15718), 66283, (-805251), 459448, (-403207), 401326, 193571, 1083132, (-125815), (-673510)⟩, ⟨394542, (-259793), (-439501), (-137089), 852433, 674048, (-385640), (-394117), (-190629), (-608479)⟩, ⟨148016, (-565060), (-147548), 261989, (-247105), 944713, 32861, 183412, 21936, 28262⟩, ⟨375448, 72079, (-227118), 595824, (-256346), (-1094), (-47728), (-21285), (-71380), 516540⟩, ⟨(-27338), (-142391), 928731, 96311, 325967, 94729, 77896, 71861, (-17828), 31630⟩⟩,
  ⟨⟨(-1119156), 426702, 230161, 7471, 17401, 41628, 131208, (-379145), 10432, 460904⟩, ⟨(-121255), 189634, (-81155), 20668, (-603814), 622258, 210447, 381324, (-57390), (-290659)⟩, ⟨66283, 15718, 305047, (-724476), 401326, 403207, (-365262), 41942, (-673510), 125815⟩, ⟨1017029, 421734, (-137089), 439501, 32434, 546912, (-394117), 385640, 431625, (-936993)⟩, ⟨(-565060), (-148016), (-35742), (-246411), 944713, 247105, (-202569), (-171265), 28262, (-21936)⟩, ⟨(-381633), 1063297, 595824, 227118, (-251485), (-197764), (-21285), 47728, (-256393), (-462426)⟩, ⟨(-142391), 27338, 394742, 433622, 94729, (-325967), (-159011), 265577, 31630, 17828⟩⟩,
  ⟨⟨0, 0, 52516, (-31544), (-5276), 2205, (-1122524), (-2401), (-275059), 6226⟩, ⟨48322, 149966, (-3956), (-15534), 713226, (-212199), (-219102), 120919, (-38235), 96279⟩, ⟨(-2622), 11056, (-843160), 604387, (-276831), 275540, 255124, 1402184, (-97782), (-523447)⟩, ⟨348804, (-119473), (-262044), (-81737), 911162, 798639, (-259316), (-265016), (-69425), (-668680)⟩, ⟨103430, (-394850), (-193514), 442474, (-243218), 929851, 10893, 29351, 2382, 3069⟩, ⟨289820, 22766, (-168256), 441404, (-55794), (-9056), (-6671), (-2975), (-2569), 231790⟩, ⟨(-7545), (-39299), 738135, 130038, 158621, 46096, 7667, 9430, (-1955), 3468⟩⟩,
  ⟨⟨(-1057196), 241847, 45499, (-5879), 2205, 5276, 133890, (-227524), 6226, 275059⟩, ⟨(-18365), 55323, (-15534), 3956, (-625070), 511034, 120919, 219102, (-2656), (-77648)⟩, ⟨11056, 2622, 445375, (-732244), 275540, 276831, (-286338), 19435, (-523447), 97782⟩, ⟨1022447, 381229, (-81737), 262044, 151479, 500280, (-265016), 259316, 421517, (-1112505)⟩, ⟨(-394850), (-103430), 2903, (-388129), 929851, 243218, (-33511), (-33433), 3069, (-2382)⟩, ⟨(-481419), 1308978, 441404, 168256, (-61555), (-39418), (-2975), 6671, (-88194), (-218419)⟩, ⟨(-39299), 7545, 347870, 256279, 46096, (-158621), (-28542), 48825, 3468, 1955⟩⟩,
  ⟨⟨0, 0, 9491, (-5183), (-669), 280, (-937711), 4629, (-164150), 3715⟩, ⟨12221, 40373, (-757), (-2973), 556091, (-202657), (-125892), 69478, (-7955), 22713⟩, ⟨(-437), 1844, (-778200), 613336, (-190065), 189178, 279638, 1525290, (-75996), (-406819)⟩, ⟨275679, (-50113), (-156238), (-48734), 839947, 769278, (-174372), (-178204), (-3943), (-637401)⟩, ⟨72274, (-275911), (-237997), 617215, (-239391), 915223, 1978, 4211, 259, 333⟩, ⟨223357, (-5828), (-124649), 327005, (-10589), (-2510), (-933), (-416), 4019, 88599⟩, ⟨(-2082), (-10846), 498457, 103751, 77187, 22431, 745, 1204, (-214), 380⟩⟩,
  ⟨⟨(-838880), 137075, 7836, (-1610), 280, 669, 113076, (-136533), 3715, 164150⟩, ⟨(-2588), 14231, (-2973), 757, (-518962), 381827, 69478, 125892, 711, (-17816)⟩, ⟨1844, 437, 467772, (-663973), 189178, 190065, (-224451), 4875, (-406819), 75996⟩, ⟨857684, 304678, (-48734), 156238, 189052, 425513, (-178204), 174372, 378335, (-1097260)⟩, ⟨(-275911), (-72274), 40341, (-525327), 915223, 239391, (-4889), (-5241), 333, (-259)⟩, ⟨(-503848), 1355892, 327005, 124649, (-12294), (-7156), (-416), 933, (-29152), (-85340)⟩, ⟨(-10846), 2082, 245085, 146739, 22431, (-77187), (-4347), 7514, 380, 214⟩⟩
⟩
private def J_rows_m3 : M10 := ⟨
  ⟨⟨(-652295), 746104, 53520, 619457, 230380, 55055, (-607443), (-138296), (-749857), 110165⟩, ⟨(-533613), (-464598), (-18289), 343759, (-260612), (-589943), 175947, (-728588), (-678641), 51245⟩, ⟨118148, 280649, (-433932), (-285463), (-80775), 764494, (-53927), (-389129), 151629, 717870⟩, ⟨418383, 462352, (-27191), 757236, (-536143), (-34117), 305521, 706481, (-475295), 166471⟩, ⟨746364, (-176854), (-31208), (-644), 98863, 226248, (-573023), 129444, 204126, (-19157)⟩, ⟨108986, (-432627), (-687849), (-309554), (-91976), 636611, (-58582), (-252579), 749449, (-130427)⟩, ⟨391046, 260147, 541251, (-469109), 495109, 491054, 366323, (-462055), (-187680), (-87150)⟩⟩,
  ⟨⟨0, 0, (-619457), 53520, 55055, (-230380), 138296, (-607443), 110165, 749857⟩, ⟨464598, (-533613), 343759, 18289, 589943, (-260612), (-728588), (-175947), (-51245), (-678641)⟩, ⟨280649, (-118148), 285463, (-433932), 764494, 80775, 389129, (-53927), 717870, (-151629)⟩, ⟨(-462352), 418383, 757236, 27191, 34117, (-536143), 706481, (-305521), (-166471), (-475295)⟩, ⟨(-176854), (-746364), 644, (-31208), 226248, (-98863), (-129444), (-573023), (-19157), (-204126)⟩, ⟨432627, 108986, (-309554), 687849, (-636611), (-91976), (-252579), 58582, 130427, 749449⟩, ⟨260147, (-391046), 469109, 541251, 491054, (-495109), 462055, 366323, (-87150), 187680⟩⟩,
  ⟨⟨(-739419), 422879, (-15379), 87772, 29198, 6977, (-722967), (-74374), (-447500), 65744⟩, ⟨(-129631), (-196873), (-3501), 65800, (-121129), (-354763), 101096, (-418634), (-121141), 42053⟩, ⟨19707, 46811, (-349591), (-144567), (-55458), 524881, (-97915), (-602224), 117845, 557923⟩, ⟨555149, 371021, (-16212), 451487, (-548327), (-214878), 205441, 475059, (-381965), 306594⟩, ⟨521540, (-123581), (-32529), 6293, 97308, 222689, (-78798), (-7310), 22163, (-2080)⟩, ⟨197654, (-627216), (-509579), (-229327), 9521, 98964, (-8188), (-35305), 207529, (-32414)⟩, ⟨107925, 71798, 445079, (-175473), 240928, 238954, 71523, (-106295), (-20579), (-9556)⟩⟩,
  ⟨⟨0, 0, (-147751), 35728, 6977, (-29198), 173223, (-364563), 65744, 447500⟩, ⟨69919, (-176792), 65800, 3501, 662150, (-328101), (-418634), (-101096), 16411, (-218445)⟩, ⟨46811, (-19707), 443406, (-544187), 524881, 55458, 305060, (-27821), 557923, (-117845)⟩, ⟨(-455984), 193208, 451487, 16212, (-146054), (-533228), 475059, (-205441), (-42382), (-614408)⟩, ⟨(-123581), (-521540), 8195, (-59622), 222689, (-97308), (-49473), (-107849), (-2080), (-22163)⟩, ⟨334292, 44566, (-229327), 509579, (-167990), (-48090), (-35305), 8188, 75576, 412994⟩, ⟨71798, (-107925), 509355, 345065, 238954, (-240928), 45698, 48978, (-9556), 20579⟩⟩,
  ⟨⟨(-628634), 239680, (-4758), 12298, 3700, 884, (-646567), (-39516), (-267059), 39235⟩, ⟨(-30075), (-58346), (-670), 12595, (-53157), (-212914), 58088, (-240540), (-21531), 12603⟩, ⟨3287, 7808, (-275491), (-63950), (-38076), 360369, (-119624), (-701043), 91588, 433613⟩, ⟨513262, 278066, (-9666), 269190, (-494999), (-273554), 138145, 319444, (-301735), 347196⟩, ⟨364439, (-86355), (-33800), 13012, 95777, 219185, (-10356), (-3113), 2406, (-226)⟩, ⟨233042, (-691883), (-377511), (-169892), 4459, 15228, (-1145), (-4935), 57466, (-7957)⟩, ⟨29786, 19816, 304999, (-59693), 117239, 116279, 11281, (-17755), (-2256), (-1048)⟩⟩,
  ⟨⟨0, 0, (-27501), 8196, 884, (-3700), 157498, (-218789), 39235, 267059⟩, ⟨9744, (-48130), 12595, 670, 566153, (-291003), (-240540), (-58088), 6900, (-53991)⟩, ⟨7808, (-3287), 474299, (-542701), 360369, 38076, 239136, (-10670), 433613, (-91588)⟩, ⟨(-379381), 81662, 269190, 9666, (-211849), (-474694), 319444, (-138145), 22055, (-626585)⟩, ⟨(-86355), (-364439), 15507, (-87135), 219185, (-95777), (-9217), (-16664), (-226), (-2406)⟩, ⟨257869, 6217, (-169892), 377511, (-34524), (-11647), (-4935), 1145, 31782, 170879⟩, ⟨19816, (-29786), 384637, 207663, 116279, (-117239), 4466, 6337, (-1048), 2256⟩⟩,
  ⟨⟨0, 0, (-203818), (-233937), (-76661), (-89969), (-431067), (-155934), (-537607), 148274⟩, ⟨382280, 167900, 70741, (-190431), (-192220), 437971, 310458, 461081, (-323261), (-200840)⟩, ⟨145957, 87696, (-109033), (-344582), 291895, 448258, 27948, 243616, (-105142), (-445745)⟩, ⟨(-409354), 207451, 542911, (-127445), 360996, (-112782), (-22648), (-541398), (-52463), 342580⟩, ⟨348665, 396319, (-4499), (-3702), 40640, 21731, (-194474), (-193221), 43576, (-85176)⟩, ⟨(-288065), (-54828), 229633, (-439387), 235271, 237864, 86415, (-103539), (-414608), (-297109)⟩, ⟨(-308198), 64743, 188271, (-502911), 150021, 500822, (-202417), (-188150), 33818, (-90895)⟩⟩,
  ⟨⟨484838, (-554564), 233937, (-203818), (-89969), 76661, 155934, (-431067), 148274, 537607⟩, ⟨(-167900), 382280, (-190431), (-70741), (-437971), (-192220), 461081, (-310458), 200840, (-323261)⟩, ⟨87696, (-145957), 344582, (-109033), 448258, (-291895), (-243616), 27948, (-445745), 105142⟩, ⟨(-207451), (-409354), (-127445), (-542911), 112782, 360996, (-541398), 22648, (-342580), (-52463)⟩, ⟨396319, (-348665), 3702, (-4499), 21731, (-40640), 193221, (-194474), (-85176), (-43576)⟩, ⟨54828, (-288065), (-439387), (-229633), (-237864), 235271, (-103539), (-86415), 297109, (-414608)⟩, ⟨64743, 308198, 502911, 188271, 500822, (-150021), 188150, (-202417), (-90895), (-33818)⟩⟩,
  ⟨⟨0, 0, (-33457), (-26461), (-9716), (-11402), (-427263), (-89210), (-320833), 88487⟩, ⟨81269, 63926, 13541, (-36451), (-237858), 321967, 178384, 264929, (-50819), (-46573)⟩, ⟨24345, 14627, (-21069), (-290119), 200407, 307762, 44994, 313919, (-81716), (-346430)⟩, ⟨(-368915), 84747, 323700, (-75986), 296626, (-20772), (-15229), (-364052), (-77349), 394720⟩, ⟨243638, 276938, (-4023), (-5194), 40001, 21389, (-33181), (-36525), 4731, (-9248)⟩, ⟨(-222444), (-16910), 170119, (-325511), 59418, 45081, 12079, (-14472), (-127262), (-148848)⟩, ⟨(-85060), 17869, 104216, (-241062), 73002, 243708, (-19879), (-24739), 3708, (-9967)⟩⟩,
  ⟨⟨457996, (-314317), 52602, (-35426), (-11402), 9716, 158945, (-258744), 88487, 320833⟩, ⟨(-21777), 113861, (-36451), (-13541), (-349101), (-56665), 264929, (-178384), 42759, (-92965)⟩, ⟨14627, (-24345), 340762, (-178555), 307762, (-200407), (-190979), 12930, (-346430), 81716⟩, ⟨(-245089), (-281937), (-75986), (-323700), 181464, 350691, (-364052), 15229, (-243643), (-20410)⟩, ⟨276938, (-243638), 4522, (-7786), 21389, (-40001), 19419, (-23125), (-9248), (-4731)⟩, ⟨91405, (-346641), (-325511), (-170119), (-43582), 28277, (-14472), (-12079), 69817, (-177879)⟩, ⟨17869, 85060, 411535, 140092, 243708, (-73002), 30276, (-39307), (-9967), (-3708)⟩⟩
⟩
private def J_rows_m4 : M10 := ⟨
  ⟨⟨320329, (-366397), 134201, 30514, 3938, 52282, (-267267), (-135875), (-337038), 139469⟩, ⟨(-217659), (-24330), (-65183), 84299, 298521, (-101474), (-362387), (-54267), (-70792), (-175420)⟩, ⟨84293, (-7629), 82089, (-207926), 314971, 101285, (-12329), (-135495), 64129, 245879⟩, ⟨(-60408), (-294086), (-173957), (-320685), (-185627), 146814, (-108130), 321384, 169946, 126748⟩, ⟨(-113878), 302155, (-206), (-944), 7527, (-1345), 24339, (-111081), (-20112), (-34213)⟩, ⟨(-22104), 169888, 248394, 148989, 153326, (-20439), 62281, 2998, 46912, 300370⟩, ⟨101234, (-158061), (-50029), (-354355), (-71753), 340946, (-84758), 77918, 38856, 11074⟩⟩,
  ⟨⟨0, 0, (-30514), 134201, 52282, (-3938), 135875, (-267267), 139469, 337038⟩, ⟨24330, (-217659), 84299, 65183, 101474, 298521, (-54267), 362387, 175420, (-70792)⟩, ⟨(-7629), (-84293), 207926, 82089, 101285, (-314971), 135495, (-12329), 245879, (-64129)⟩, ⟨294086, (-60408), (-320685), 173957, (-146814), (-185627), 321384, 108130, (-126748), 169946⟩, ⟨302155, 113878, 944, (-206), (-1345), (-7527), 111081, 24339, (-34213), 20112⟩, ⟨(-169888), (-22104), 148989, (-248394), 20439, 153326, 2998, (-62281), (-300370), 46912⟩, ⟨(-158061), (-101234), 354355, (-50029), 340946, 71753, (-77918), (-84758), 11074, (-38856)⟩⟩,
  ⟨⟨0, 938388, 0, 0, (-2173484), (-3132814), 0, 0, 747981, (-318400)⟩, ⟨0, 0, (-1943876), 2628319, 0, 0, 241140, (-872178), 0, 0⟩, ⟨(-3300417), 1075194, 0, 0, 451954, 192348, 0, 0, 198385, 149182⟩, ⟨0, 0, (-527919), (-621104), 0, 0, (-79558), (-530581), 0, 0⟩, ⟨(-447787), (-72909), 0, 0, (-1053), 650, 0, 0, 764459, (-3898957)⟩, ⟨0, 0, 114804, (-315614), 0, 0, (-1592132), 3339824, 0, 0⟩, ⟨(-1963559), (-1736029), 0, 0, 857197, 1000928, 0, 0, (-2833417), (-2771645)⟩⟩,
  ⟨⟨0, 0, 0, 0, 3132814, (-2173484), 0, 0, 318400, 747981⟩, ⟨0, 0, (-2628319), (-1943876), 0, 0, 872178, 241140, 0, 0⟩, ⟨(-1075194), (-3300417), 0, 0, (-192348), 451954, 0, 0, (-149182), 198385⟩, ⟨0, 0, 621104, (-527919), 0, 0, 530581, (-79558), 0, 0⟩, ⟨72909, (-447787), 0, 0, (-650), (-1053), 0, 0, 3898957, 764459⟩, ⟨0, 0, 315614, 114804, 0, 0, (-3339824), (-1592132), 0, 0⟩, ⟨1736029, (-1963559), 0, 0, (-1000928), 857197, 0, 0, 2771645, (-2833417)⟩⟩,
  ⟨⟨0, 0, (-434697), (-626563), 1097943, 380665, 149596, (-63680), 760549, (-218045)⟩, ⟨(-388775), 525664, 417470, (-1202004), 48228, (-174436), (-749517), 382146, (-660083), 215039⟩, ⟨(-1180794), (-386544), 90391, 38470, 271628, 514248, 39677, 29836, (-291097), (-229796)⟩, ⟨(-105584), (-124221), 717632, (-336108), (-15912), (-106116), 302990, 535128, (-89557), (-14582)⟩, ⟨(-334660), 439986, (-211), 130, (-7779), (-897), 152892, (-779791), 1033090, (-404090)⟩, ⟨22961, (-63123), (-435262), (-129969), (-318426), 667965, 549445, 1059113, (-392712), (-347206)⟩, ⟨68238, 1292764, 171439, 200186, 959104, 365538, (-566683), (-554329), (-838141), 731967⟩⟩,
  ⟨⟨187678, (-858672), 626563, (-434697), (-380665), 1097943, 63680, 149596, 218045, 760549⟩, ⟨(-525664), (-388775), 1202004, 417470, 174436, 48228, (-382146), (-749517), (-215039), (-660083)⟩, ⟨386544, (-1180794), (-38470), 90391, (-514248), 271628, (-29836), 39677, 229796, (-291097)⟩, ⟨124221, (-105584), 336108, 717632, 106116, (-15912), (-535128), 302990, 14582, (-89557)⟩, ⟨(-439986), (-334660), (-130), (-211), 897, (-7779), 779791, 152892, 404090, 1033090⟩, ⟨63123, 22961, 129969, (-435262), (-667965), (-318426), (-1059113), 549445, 347206, (-392712)⟩, ⟨(-1292764), 68238, (-200186), 171439, (-365538), 959104, 554329, (-566683), (-731967), (-838141)⟩⟩,
  ⟨⟨429336, (-736620), 548972, 190332, (-317508), 97098, 380275, (-109022), 713138, (-112134)⟩, ⟨208735, (-601002), (-14740), 464091, (-374759), 191073, 686807, 256989, (-590397), (-193272)⟩, ⟨(-243312), (-338567), 135814, 257124, (-126048), 633147, (-145548), (-114898), 400083, 331372⟩, ⟨358816, (-168054), 123291, 711618, 151495, 267564, (-509963), (-420239), (-167330), 219993⟩, ⟨264205, 573537, (-3889), (-449), (-32937), (-32757), 516545, (-202045), 234365, 171411⟩, ⟨(-217631), (-64984), (-132141), 560641, 274723, 529556, 355592, 60614, 34119, 646382⟩, ⟨404806, (-442136), 479552, 182769, 742710, (-100379), (-419070), 365983, 174751, 235033⟩⟩,
  ⟨⟨0, 0, (-190332), 548972, (-97098), (-317508), 109022, 380275, 112134, 713138⟩, ⟨601002, 208735, (-464091), (-14740), (-191073), (-374759), (-256989), 686807, 193272, (-590397)⟩, ⟨338567, (-243312), (-257124), 135814, (-633147), (-126048), 114898, (-145548), (-331372), 400083⟩, ⟨168054, 358816, (-711618), 123291, (-267564), 151495, 420239, (-509963), (-219993), (-167330)⟩, ⟨(-573537), 264205, 449, (-3889), 32757, (-32937), 202045, 516545, (-171411), 234365⟩, ⟨64984, (-217631), (-560641), (-132141), (-529556), 274723, (-60614), 355592, (-646382), 34119⟩, ⟨442136, 404806, (-182769), 479552, 100379, 742710, (-365983), (-419070), (-235033), 174751⟩⟩,
  ⟨⟨0, 0, (-317508), 97098, 50595, (-67460), 713138, (-112134), 585181, (-19155)⟩, ⟨(-14740), 464091, (-40285), (-145123), 686807, 256989, (-212423), (-526950), (-243312), (-338567)⟩, ⟨1015, (-124358), (-126048), 633147, (-490534), 406355, 400083, 331372, (-488321), (-424179)⟩, ⟨123291, 711618, (-582450), (-55447), (-509963), (-420239), 598563, 200272, 264205, 573537⟩, ⟨640135, 36639, (-32937), (-32757), (-29406), (-243184), 234365, 171411, (-4389), 67414⟩, ⟨(-132141), 560641, 639567, 111612, 355592, 60614, 70626, (-66400), 404806, (-442136)⟩, ⟨(-246588), 8723, 742710, (-100379), 392252, (-287686), 174751, 235033, 58025, (-36444)⟩⟩,
  ⟨⟨(-736620), 561704, (-97098), (-317508), 67460, 50595, 112134, 713138, 19155, 585181⟩, ⟨(-464091), (-14740), 145123, (-40285), (-256989), 686807, 526950, (-212423), 338567, (-243312)⟩, ⟨124358, 1015, (-633147), (-126048), (-406355), (-490534), (-331372), 400083, 424179, (-488321)⟩, ⟨(-711618), 123291, 55447, (-582450), 420239, (-509963), (-200272), 598563, (-573537), 264205⟩, ⟨(-36639), 640135, 32757, (-32937), 243184, (-29406), (-171411), 234365, (-67414), (-4389)⟩, ⟨(-560641), (-132141), (-111612), 639567, (-60614), 355592, 66400, 70626, 442136, 404806⟩, ⟨(-8723), (-246588), 100379, 742710, 287686, 392252, (-235033), 174751, 36444, 58025⟩⟩
⟩
private def J_rows_m5 : M10 := ⟨
  ⟨⟨(-1123408), 321242, 101189, (-134920), (-208), 16061, 1170362, (-38310), 354689, 32194⟩, ⟨(-80570), (-290245), 19874, 30781, (-424846), (-1053899), (-142519), 297799, 2030, (-248715)⟩, ⟨16603, (-22324), (-981068), 812711, (-471362), 4407, (-976641), (-848357), 446582, 406711⟩, ⟨(-1164901), (-110895), 125687, (-332530), 1197127, 400543, (-451734), 19654, 1280269, 73277⟩, ⟨253565, (-417286), (-58813), (-486367), 504271, (-827196), (-8779), 134827, (-10337), 5667⟩, ⟨1279133, 223224, 62471, (-545262), 141253, (-132800), (-2090), (-19426), (-493176), 17445⟩, ⟨55278, 52405, 784505, (-575372), 100758, (-214288), 116051, (-72887), (-5576), (-10652)⟩⟩,
  ⟨⟨0, 0, 134920, 101189, (-16061), (-208), 38310, 1170362, (-32194), 354689⟩, ⟨290245, (-80570), (-30781), 19874, 1053899, (-424846), (-297799), (-142519), 248715, 2030⟩, ⟨22324, 16603, (-812711), (-981068), (-4407), (-471362), 848357, (-976641), (-406711), 446582⟩, ⟨110895, (-1164901), 332530, 125687, (-400543), 1197127, (-19654), (-451734), (-73277), 1280269⟩, ⟨417286, 253565, 486367, (-58813), 827196, 504271, (-134827), (-8779), (-5667), (-10337)⟩, ⟨(-223224), 1279133, 545262, 62471, 132800, 141253, 19426, (-2090), (-17445), (-493176)⟩, ⟨(-52405), 55278, 575372, 784505, 214288, 100758, 72887, 116051, 10652, (-5576)⟩⟩,
  ⟨⟨0, 0, (-1042), 80304, 0, 0, 1773444, 160971, 0, 0⟩, ⟨99368, 153907, 0, 0, (-712596), 1488994, 0, 0, 83013, (-111621)⟩, ⟨0, 0, (-2356810), 22033, 0, 0, 2232911, 2033553, 0, 0⟩, ⟨628435, (-1662652), 0, 0, (-2258670), 98272, 0, 0, 1267827, (-2086430)⟩, ⟨0, 0, 2521354, (-4135982), 0, 0, (-51686), 28333, 0, 0⟩, ⟨312353, (-2726309), 0, 0, (-10449), (-97129), 0, 0, 276391, 262027⟩, ⟨0, 0, 503790, (-1071442), 0, 0, (-27880), (-53259), 0, 0⟩⟩,
  ⟨⟨1606211, 0, (-80304), (-1042), 0, 0, (-160971), 1773444, 0, 0⟩, ⟨(-153907), 99368, 0, 0, (-1488994), (-712596), 0, 0, 111621, 83013⟩, ⟨0, 0, (-22033), (-2356810), 0, 0, (-2033553), 2232911, 0, 0⟩, ⟨1662652, 628435, 0, 0, (-98272), (-2258670), 0, 0, 2086430, 1267827⟩, ⟨0, 0, 4135982, 2521354, 0, 0, (-28333), (-51686), 0, 0⟩, ⟨2726309, 312353, 0, 0, 97129, (-10449), 0, 0, (-262027), 276391⟩, ⟨0, 0, 1071442, 503790, 0, 0, 53259, (-27880), 0, 0⟩⟩,
  ⟨⟨0, 0, 660794, 82637, (-36497), 1521740, 53971, 37215, 413922, (-240132)⟩, ⟨521058, (-89341), 1245705, (-911060), (-28614), 71477, 285090, 454916, (-263201), 515082⟩, ⟨(-908007), 1259678, 25350, (-17476), 262768, (-75587), (-6279), 9106, (-100787), (-72148)⟩, ⟨63419, 17642, (-270941), 396155, (-29740), 18735, (-65210), 295039, (-6553), (-26535)⟩, ⟨(-80335), (-236503), (-3), 3, (-63), 174, 336482, (-623342), (-1075071), (-1021956)⟩, ⟨(-4511), 16814, 162128, 69998, (-632112), (-75022), (-1508088), 309713, 335779, 176879⟩, ⟨1402460, (-98492), 36990, (-130155), 164561, 773087, (-647522), (-280840), 952653, (-1140631)⟩⟩,
  ⟨⟨(-81305), 557988, 82637, (-660794), (-1521740), (-36497), 37215, (-53971), 240132, 413922⟩, ⟨(-89341), (-521058), 911060, 1245705, 71477, 28614, (-454916), 285090, 515082, 263201⟩, ⟨(-1259678), (-908007), (-17476), (-25350), 75587, 262768, 9106, 6279, 72148, (-100787)⟩, ⟨17642, (-63419), (-396155), (-270941), 18735, 29740, (-295039), (-65210), (-26535), 6553⟩, ⟨236503, (-80335), 3, 3, (-174), (-63), (-623342), (-336482), 1021956, (-1075071)⟩, ⟨16814, 4511, (-69998), 162128, (-75022), 632112, (-309713), (-1508088), 176879, (-335779)⟩, ⟨98492, 1402460, (-130155), (-36990), (-773087), 164561, (-280840), 647522, 1140631, 952653⟩⟩,
  ⟨⟨(-185996), 531862, (-190855), 79781, (-275460), (-397042), 139714, (-3162), 446381, (-190015)⟩, ⟨(-47339), (-185881), (-372086), 503098, 8695, (-4798), 138555, (-501139), (-110384), 465490⟩, ⟨(-550499), 179339, 56597, (-56333), 310299, 132061, (-5474), (-29303), 154183, 115943⟩, ⟨(-44769), (-13964), (-314762), (-370321), 38530, 39376, (-53497), (-356778), 17605, (-67208)⟩, ⟨(-312902), (-50947), (-16), 59, (-1036), 640, (-299724), (-386161), 83001, (-423329)⟩, ⟨(-909), 2386, 85050, (-233817), (-380901), (-169868), (-222545), 466835, 10540, 54899⟩, ⟨(-541924), (-479128), 119638, 34768, 417125, 487067, 239199, (-424374), (-310683), (-303910)⟩⟩,
  ⟨⟨0, 0, (-427466), 178689, 397042, (-275460), 76882, (-1740), 190015, 446381⟩, ⟨117806, 462574, (-503098), (-372086), (-156437), 86335, 501139, 138555, 45598, (-192285)⟩, ⟨(-179339), (-550499), (-31137), 30992, (-132061), 310299, (-5253), (-28122), (-115943), 154183⟩, ⟨(-146016), (-45545), 370321, (-314762), (-58970), (-60266), 356778, (-53497), 11626, (-44383)⟩, ⟨50947, (-312902), 1, (-6), (-640), (-1036), (-45509), (-58633), 423329, 83001⟩, ⟨(-20947), 54952, 233817, 85050, (-273105), (-121795), (-466835), (-222545), 87729, 456947⟩, ⟨479128, (-541924), (-222928), (-64785), (-487067), 417125, (-44163), 78352, 303910, (-310683)⟩⟩,
  ⟨⟨0, 0, (-92373), (-63824), 139149, 48244, 269456, (-42081), 453881, (-130125)⟩, ⟨(-35354), 254006, 79910, (-230081), 154994, (-170473), (-430660), 219575, (-137928), 153221⟩, ⟨(-196953), (-64474), 97998, (-9358), 186493, 353069, 41288, 79134, (-226238), (-178596)⟩, ⟨(-219801), (-122988), 427874, (-200398), (-92505), (-154959), 203740, 359836, (-65622), 1421⟩, ⟨(-233852), 307451, (-296), 469, (-7656), (-883), (-52937), (-174256), 112168, (-43874)⟩, ⟨52454, (-139747), (-322455), (-96285), (-49298), 91231, 76801, 148041, (-151578), (-320802)⟩, ⟨18833, 356791, 289491, 157298, 466715, 177877, (-40100), (-99878), (-91902), 80260⟩⟩,
  ⟨⟨319117, (-486680), 253809, (-127995), (-48244), 139149, 109931, 87648, 130125, 453881⟩, ⟨(-148472), (-262315), 230081, 79910, 230438, (-44150), (-219575), (-430660), 9750, (-302471)⟩, ⟨64474, (-196953), (-115007), 150242, (-353069), 186493, (-13620), 82059, 178596, (-226238)⟩, ⟨173268, (-32009), 200398, 427874, 130463, 49707, (-359836), 203740, 42178, (-184700)⟩, ⟨(-307451), (-233852), (-43), (-533), 883, (-7656), 164407, 119338, 43874, 112168⟩, ⟨47306, 15586, 96285, (-322455), (-282237), (-128738), (-148041), 76801, 62501, (-281961)⟩, ⟨(-356791), 18833, (-232356), 44210, (-177877), 466715, 143250, (-208447), (-80260), (-91902)⟩⟩
⟩
private def J_rows_m6 : M10 := ⟨
  ⟨⟨486680, (-417503), 120217, 2953, (-40240), 12306, 455236, (-70230), 425587, (-66920)⟩, ⟨14875, (-213518), (-2822), 88834, (-426831), 226512, 394627, 147662, (-96482), (-40649)⟩, ⟨(-40584), (-56472), 51821, 217766, (-86541), 434701, (-133052), (-196003), 310941, 257540⟩, ⟨380422, (-48269), 73510, 424288, 241635, 322755, (-342914), (-282581), (-162116), 326242⟩, ⟨184619, 400773, (-3965), 82, (-32418), (-32241), 66543, (-8462), 25446, 18611⟩, ⟨(-165659), (-36517), (-97894), 415340, 97965, 100584, 49704, 8473, 42784, 352193⟩, ⟨111723, (-122025), 472375, 158399, 361414, (-48846), (-74196), 90240, 19161, 25771⟩⟩,
  ⟨⟨0, 0, (-69414), 88507, (-12306), (-40240), 124958, 225585, 66920, 425587⟩, ⟨131603, 104990, (-88834), (-2822), (-102850), (-219158), (-147662), 394627, 56062, (-198947)⟩, ⟨56472, (-40584), (-311837), 227918, (-434701), (-86541), 71890, (-206305), (-257540), 310941⟩, ⟨252328, 261389, (-424288), 73510, (-216998), 63974, 282581, (-342914), (-134935), (-188661)⟩, ⟨(-400773), 184619, 1407, (-7519), 32241, (-32418), 57349, 101709, (-18611), 25446⟩, ⟨107910, (-318024), (-415340), (-97894), (-121478), 17236, (-8473), 49704, (-182994), (-14534)⟩, ⟨122025, 111723, (-108416), 227697, 48846, 361414, (-30150), (-63657), (-25771), 19161⟩⟩,
  ⟨⟨0, 0, (-65995), 23072, 6412, (-8550), 710176, (-73361), 349225, (-11431)⟩, ⟨11228, 143999, (-7711), (-27779), 554646, 59350, (-122055), (-302776), (-33572), (-86041)⟩, ⟨169, (-20742), (-260422), 607771, (-336787), 278993, 348922, 460862, (-379519), (-329668)⟩, ⟨198577, 463299, (-347275), (-33059), (-548905), (-493100), 402492, 134669, 127029, 620629⟩, ⟨447310, 25602, (-28540), (-47068), (-28944), (-239358), 37833, 34571, (-477), 7319⟩, ⟨(-198330), 678825, 473810, 82685, 79444, 21736, 9872, (-9281), 99307, (-186692)⟩, ⟨(-68056), 2407, 574867, 13185, 190876, (-139992), 14892, 33346, 6362, (-3996)⟩⟩,
  ⟨⟨(-695839), 318364, (-9743), (-41311), 8550, 6412, 105091, 424723, 11431, 349225⟩, ⟨(-92891), (-18752), 27779, (-7711), (-334415), 497693, 302776, (-122055), 64550, (-74651)⟩, ⟨20742, 169, (-551432), 29646, (-278993), (-336787), (-225912), 480253, 329668, (-379519)⟩, ⟨(-668136), (-2551), 33059, (-347275), 260449, (-365532), (-134669), 402492, (-448100), 365290⟩, ⟨(-25602), 447310, 38909, (-57909), 239358, (-28944), (-15059), 30023, (-7319), (-477)⟩, ⟨(-428747), (-62720), (-82685), 473810, (-858), 53100, 9281, 9872, 138709, 198620⟩, ⟨(-2407), (-68056), 143441, 388904, 139992, 190876, (-35378), 36205, 3996, 6362⟩⟩,
  ⟨⟨(-955092), 182074, 21325, (-20653), (-26), 2035, 1047753, (-30769), 211671, 19213⟩, ⟨(-22536), (-83488), 3804, 5892, (-209582), (-624607), (-81889), 171110, 5005, (-61161)⟩, ⟨2769, (-3724), (-982250), 865221, (-323624), 3025, (-831342), (-1046394), 347080, 316092⟩, ⟨(-1020430), (-167767), 74938, (-198265), 1069173, 539334, (-303759), 13216, 917066, (-34486)⟩, ⟨177185, (-291589), (-1142), (-695660), 496338, (-814183), 2413, 18976, (-1122), 615⟩, ⟨980211, 79871, 46280, (-403946), 24526, (-16430), (-292), (-2715), (-138086), (-5465)⟩, ⟨15256, 14463, 520249, (-239737), 49030, (-104276), 15968, (-13746), (-611), (-1168)⟩⟩,
  ⟨⟨0, 0, 22095, 10736, (-2035), (-26), 26388, 698369, (-19213), 211671⟩, ⟨55405, (-16020), (-5892), 3804, 889273, (-400691), (-171110), (-81889), 42551, (-4158)⟩, ⟨3724, 2769, (-529742), (-701686), (-3025), (-323624), 601947, (-1066253), (-316092), 347080⟩, ⟨(-2470), (-715944), 198265, 74938, (-134009), 943286, (-13216), (-303759), (-162496), 1319483⟩, ⟨291589, 177185, 501129, (-143577), 814183, 496338, (-17621), (-4796), (-615), (-1122)⟩, ⟨(-333556), 1388839, 403946, 46280, 29976, 24834, 2715, (-292), (-17502), (-202195)⟩, ⟨(-14463), 15256, 460225, 434132, 104276, 49030, 6234, 15844, 1168, (-611)⟩⟩,
  ⟨⟨0, 0, (-1626), 10802, 0, 0, 1480614, 86507, 0, 0⟩, ⟨22302, 42346, 0, 0, (-679759), 1004732, 0, 0, 15813, (-26912)⟩, ⟨0, 0, (-1946284), 341759, 0, 0, 1872921, 2316629, 0, 0⟩, ⟨398561, (-983878), 0, 0, (-1802739), (-224103), 0, 0, 1051633, (-2090542)⟩, ⟨0, 0, 2943907, (-5838034), 0, 0, (-5860), 2757, 0, 0⟩, ⟨512029, (-2755935), 0, 0, (-3968), (-14695), 0, 0, 82722, 105866⟩, ⟨0, 0, 279689, (-511344), 0, 0, (-2353), (-7090), 0, 0⟩⟩,
  ⟨⟨1274520, 0, (-13624), 1309, 0, 0, (-144047), 1059443, 0, 0⟩, ⟨(-28358), 23347, 0, 0, (-1048588), (-302911), 0, 0, 17771, 17418⟩, ⟨0, 0, 305454, (-1937208), 0, 0, (-1476478), 2292042, 0, 0⟩, ⟨1395298, 500699, 0, 0, (-382698), (-1842372), 0, 0, 1408525, 1074588⟩, ⟨0, 0, 3932167, 3012147, 0, 0, (-4626), (-7609), 0, 0⟩, ⟨2091420, 43332, 0, 0, 17889, 463, 0, 0, (-67696), 100353⟩, ⟨0, 0, 739969, 308676, 0, 0, 6926, (-4984), 0, 0⟩⟩,
  ⟨⟨955092, (-182074), (-18564), (-26140), (-1467), (-1411), 1024377, 222369, 210585, (-28770)⟩, ⟨(-66428), (-55383), (-522), 6994, 937083, (-284626), (-188424), (-21928), 59449, (-18392)⟩, ⟨(-802), (-4571), (-1025833), (-817942), (-4538), 323607, (-1090866), (-1041371), (-209561), 420075⟩, ⟨846961, 614728, (-51069), 205710, 1167823, (-507353), 19817, (-303400), (-686346), (-1155683)⟩, ⟨(-11477), (-341009), 678068, (-251780), (-34120), (-952933), (-19280), (-10605), 874, (-935)⟩, ⟨(-1440701), (-79858), 234349, (-332257), (-34861), (-20907), (-2215), 1597, (-3673), (-204263)⟩, ⟨(-8815), 19085, (-41834), (-708896), (-14493), 114313, (-20728), 8855, 1316, (-82)⟩⟩,
  ⟨⟨0, 0, 26140, (-18564), (-1411), 1467, (-222369), 1024377, (-28770), (-210585)⟩, ⟨55383, (-66428), 6994, 522, 284626, 937083, (-21928), 188424, 18392, 59449⟩, ⟨(-4571), 802, 817942, (-1025833), 323607, 4538, 1041371, (-1090866), 420075, 209561⟩, ⟨(-614728), 846961, 205710, 51069, 507353, 1167823, (-303400), (-19817), 1155683, (-686346)⟩, ⟨(-341009), 11477, 251780, 678068, (-952933), 34120, 10605, (-19280), (-935), (-874)⟩, ⟨79858, (-1440701), (-332257), (-234349), 20907, (-34861), 1597, 2215, 204263, (-3673)⟩, ⟨19085, 8815, 708896, (-41834), 114313, 14493, (-8855), (-20728), (-82), (-1316)⟩⟩
⟩
private def J_rows : M70 := ⟨J_rows_m0, J_rows_m1, J_rows_m2, J_rows_m3, J_rows_m4, J_rows_m5, J_rows_m6⟩

private def A_cols_m0 : M10 := ⟨
  ⟨⟨9765, (-64796), (-136239), (-39111), (-13322), 41195, 11555, 102780, (-15464), 41432⟩, ⟨57230, (-70231), (-78968), 17806, 4143, 1071, (-68126), 213321, 65605, 44667⟩, ⟨2756, (-16289), 11607, 9697, 7255, 92293, 11249, 25517, (-31534), 56498⟩, ⟨(-73328), 7214, (-78409), 47738, (-9654), (-73548), (-123954), 66419, 4574, 30323⟩, ⟨48862, (-116264), (-22979), (-2712), 74882, 57217, (-54573), (-30341), 18420, 27898⟩, ⟨(-18691), (-11940), 498, 23716, 18659, (-2516), 43485, 92235, 170048, (-18355)⟩, ⟨(-59111), (-30292), (-83086), (-32285), 71832, (-76086), (-11034), (-109805), 65809, (-41139)⟩⟩,
  ⟨⟨(-29243), (-33449), 55703, 36675, 21739, (-65973), (-22581), (-59899), 31985, (-59818)⟩, ⟨(-61518), 19240, 57096, (-33177), (-3435), 8569, 6434, (-45072), (-11432), (-15231)⟩, ⟨(-23558), (-19199), (-31697), (-35406), (-10170), (-63742), (-7198), 5536, (-34694), 13438⟩, ⟨(-2128), 17711, 31961, 15756, (-8392), 21259, 30000, (-33370), 29192, 3231⟩, ⟨12868, (-4355), (-122), (-263), (-34059), (-42139), (-1234), 14098, (-54982), (-23564)⟩, ⟨(-3927), 8510, (-32050), 49067, (-732), (-9879), (-51931), (-98098), (-55599), (-3152)⟩, ⟨(-32134), (-32381), (-206), 15928, 12422, 76026, (-28106), 15888, (-56020), 65953⟩⟩,
  ⟨⟨(-41867), (-47887), (-19505), (-4719), 53097, 39345, (-14647), 76514, (-73465), 142102⟩, ⟨69078, 59469, 79364, (-6197), (-37066), (-79788), 35347, (-82627), (-113052), 14737⟩, ⟨(-73763), (-114256), 34983, 28067, 12051, 193000, 125841, 6672, 124502, 35890⟩, ⟨37671, (-126586), (-132459), (-82184), 98196, (-55436), 33997, 25725, (-28289), (-11980)⟩, ⟨(-86629), 103848, 45216, 11739, (-46583), (-60528), (-138136), 55135, (-133216), (-32515)⟩, ⟨(-59895), 39486, (-52238), (-161696), (-34391), 86463, 37703, 71556, (-36182), (-9223)⟩, ⟨(-26334), (-30103), 24910, 44170, (-97609), (-280675), (-47311), 22897, 62886, (-120718)⟩⟩,
  ⟨⟨(-14075), (-16099), (-17793), (-37080), 39127, 24627, (-7373), 7454, 9995, (-7678)⟩, ⟨(-29911), 35857, (-2463), 82452, 5671, 39383, 4341, (-64023), (-11442), (-8979)⟩, ⟨9510, 15340, (-1630), (-2960), (-1463), (-744), (-2294), 1045, 8879, (-298)⟩, ⟨3420, (-7346), 8656, 3979, 1957, 20092, 31284, (-14160), (-33819), (-14550)⟩, ⟨(-3469), 16128, 7578, 2441, (-13888), (-24199), 6138, 1729, (-8638), (-4999)⟩, ⟨32450, 15200, (-747), (-12500), (-5911), 13250, (-2251), (-4083), (-86550), 3503⟩, ⟨47967, 23463, 4605, (-2663), (-5235), (-7159), 1525, 16512, 16064, (-32476)⟩⟩,
  ⟨⟨(-5730), (-6554), 150537, 48148, 165780, 46771, 5064, (-229968), 8961, (-213117)⟩, ⟨73141, 35759, 11133, 23259, (-69757), (-40455), 23605, 18873, (-135960), (-143851)⟩, ⟨(-105103), (-48275), (-145286), (-139675), (-1561), (-80885), 106190, (-10764), 116764, (-2111)⟩, ⟨95799, 30193, 1751, (-143749), 47840, (-1565), 45998, 10850, 90530, 36089⟩, ⟨30381, (-59830), (-24241), (-11775), (-113581), (-81322), 23124, 108275, (-104938), (-74597)⟩, ⟨(-37210), 71466, (-139972), (-6052), 99600, (-169423), (-177340), (-303291), 51098, (-117962)⟩, ⟨(-99081), (-148123), (-27345), 232007, 7978, 211525, (-160572), 42331, (-232188), 272633⟩⟩,
  ⟨⟨17655, 20194, (-47943), (-45841), (-46616), (-16393), (-34867), 17929, 40679, 24171⟩, ⟨30457, 7636, (-3314), 10563, (-5302), (-19390), (-13421), 56990, 9788, (-4025)⟩, ⟨83019, 185858, 12844, 2905, (-3262), 71647, 56833, 18956, 17016, 52239⟩, ⟨1284, (-52924), (-46716), (-8905), 45031, (-44881), (-22939), 48019, 38665, 14497⟩, ⟨19720, (-30874), (-9389), 5651, 48688, (-38475), 73739, (-13540), 172543, 49073⟩, ⟨(-49088), (-22384), 17944, (-37613), (-12368), (-11358), 9690, 4282, 51074, 25315⟩, ⟨(-3378), 23547, (-25916), 56092, 2546, (-30384), (-1517), (-41223), 35350, (-30469)⟩⟩,
  ⟨⟨(-33738), (-38590), 193013, 111317, 110948, 6977, (-16421), (-423170), 20844, (-123606)⟩, ⟨(-12075), 96012, 93405, (-6052), (-52090), (-75241), 59050, (-208738), (-77180), (-4121)⟩, ⟨(-121785), (-152156), (-156112), (-181406), (-138446), (-226936), (-33432), (-50938), 88086, (-120685)⟩, ⟨84626, 80247, 103000, (-85134), (-24206), 118008, 145829, (-86294), 226818, 39899⟩, ⟨(-3929), 46668, 23601, (-11654), (-195713), (-32706), (-89752), 55325, (-183715), (-61677)⟩, ⟨(-119813), 24466, (-145745), 93746, 74194, (-54306), (-126104), (-190598), (-145176), (-104896)⟩, ⟨(-7047), (-102701), 11300, 156331, (-4098), 229152, (-87279), 141879, (-188760), 176110⟩⟩,
  ⟨⟨(-10506), (-12017), (-120473), 2118, (-121443), (-23652), 41516, 97356, (-60130), 119584⟩, ⟨29657, (-99666), (-16905), (-40594), 35320, 57317, (-66560), 209109, 121959, 36931⟩, ⟨53650, 57470, 79487, 76936, 9273, 122272, 20765, (-10605), (-79106), 107670⟩, ⟨(-52727), (-96797), (-93246), 54557, 97937, (-194940), (-121188), 20792, 112175, 56606⟩, ⟨85701, (-152068), 2148, (-7296), 38660, 150889, (-48836), (-57076), 156269, 83853⟩, ⟨(-58537), (-21187), (-34696), 104107, 58137, (-108974), 103599, 195160, 213526, (-103957)⟩, ⟨52160, (-10373), (-130770), (-43163), 131330, (-26618), 7245, (-150404), 92721, (-53281)⟩⟩,
  ⟨⟨37116, 42454, (-32833), 71209, (-75426), (-19938), 51785, 206311, (-62933), 52875⟩, ⟨(-82915), (-45638), 33934, (-57856), 50973, 71699, 13019, (-2294), 93443, 5026⟩, ⟨(-2253), 8849, 65651, 71115, 16068, 105579, (-96071), 7602, (-25487), (-15096)⟩, ⟨(-54132), 47901, 28213, (-21396), (-108389), 84763, (-23162), (-1808), (-215404), (-68105)⟩, ⟨(-34318), 62589, 2159, 1891, 52154, 52177, 86459, (-59328), 18730, 4438⟩, ⟨149226, 14119, 82802, (-37933), (-63329), 111084, 50686, 81409, (-91065), 63023⟩, ⟨(-8264), 27850, 27131, (-145285), (-22927), (-170595), 84662, (-52277), 97746, (-90619)⟩⟩,
  ⟨⟨(-8544), (-9773), 36955, (-75683), (-19469), (-39967), 12910, (-120105), (-19224), 1186⟩, ⟨85655, (-79128), (-6116), (-27969), (-17305), (-108584), (-2027), 141719, (-84759), (-23584)⟩, ⟨1901, 4563, (-14853), (-37858), (-23783), 2819, (-86578), (-19302), 53911, (-74750)⟩, ⟨23146, (-65316), (-57801), (-40770), (-7685), (-6631), 78302, 4064, 258133, 63958⟩, ⟨89369, (-88936), 4557, (-10499), (-51583), 80133, (-50102), 45086, 31995, 9657⟩, ⟨(-228044), (-66721), (-48843), 48746, 25786, (-168265), 38743, 32711, 200065, (-73265)⟩, ⟨4919, (-22287), (-53826), 162129, 25396, 86618, (-12927), (-66533), (-16097), 56415⟩⟩
⟩
private def A_cols_m1 : M10 := ⟨
  ⟨⟨(-18236), (-20859), (-77948), (-21477), 61575, 65611, 16870, 53237, (-28207), 89718⟩, ⟨109387, (-21914), (-21503), 16531, (-95504), (-107496), (-92687), 159645, 11189, 31693⟩, ⟨63150, 54497, 27730, 41835, 36952, 220814, 94432, 7888, 119039, 28127⟩, ⟨2266, (-119619), (-173563), (-62707), 82984, (-122993), (-59559), 27208, 175050, 115880⟩, ⟨(-20424), (-264396), 27911, 4997, 24469, 61620, (-45219), (-16398), 40932, 29760⟩, ⟨(-251786), (-27865), (-107838), (-15823), 175974, (-12082), (-68166), 6437, 198477, (-120182)⟩, ⟨(-62964), (-103965), (-112928), 106244, 68776, (-44530), (-173789), (-21355), (-57571), 43671⟩⟩,
  ⟨⟨(-195214), (-223289), (-112240), (-180964), 464660, 296310, 154557, (-353115), (-167736), (-306786)⟩, ⟨215434, 202009, (-139048), 227848, (-168636), (-123657), (-96837), (-32507), (-709136), (-396324)⟩, ⟨(-247405), (-136806), (-214180), (-395928), (-158467), 309182, 347752, 83225, 708307, 160457⟩, ⟨184314, (-342414), (-444161), (-390671), 228633, (-228512), (-10119), 10284, (-2235), 9727⟩, ⟨(-76830), 60884, (-54771), (-9660), (-473421), (-24483), (-228827), 65113, (-451076), (-128798)⟩, ⟨(-238962), 255039, (-289063), (-901533), 141552, (-81689), (-214352), (-308598), 142898, (-77269)⟩, ⟨(-52694), (-73114), 153821, 917877, (-445145), (-194632), (-405054), 343884, (-205983), (-7125)⟩⟩,
  ⟨⟨18515, 21177, (-20420), (-23238), (-19477), (-7392), 33811, 15642, (-43231), 23109⟩, ⟨16298, (-8773), (-15209), 6805, 16530, 13541, (-11004), 61467, (-66003), (-1608)⟩, ⟨(-36464), (-52126), 70, 12450, 14272, 12684, (-34977), 6038, 82972, (-14414)⟩, ⟨26546, 3535, (-11604), (-45487), (-31812), 2754, (-30663), (-2840), 8798, 10568⟩, ⟨12438, (-31440), (-15434), (-7539), (-4507), 38481, (-34193), 641, (-48593), 46420⟩, ⟨(-21012), 8998, (-9431), (-59434), 29326, (-38019), 37774, 77939, 61344, (-23715)⟩, ⟨57106, 30642, (-4406), 41111, (-10002), (-12710), 22430, 9375, 25157, (-35635)⟩⟩,
  ⟨⟨(-54152), (-61940), (-67576), 20113, (-271601), (-133191), (-23180), 290212, 2264, 337808⟩, ⟨(-128889), 71040, 185284, (-92924), (-5119), (-16813), 81331, (-227920), 104006, 182360⟩, ⟨140297, 58597, 162542, 145909, (-708), 173847, 15611, (-37613), 45020, (-71858)⟩, ⟨(-34009), (-67696), (-72603), 29484, 3422, 58705, 78049, (-17755), (-312224), (-125882)⟩, ⟨(-132649), 239634, 107073, 25321, (-9214), 21891, (-152530), (-120745), 166329, 129680⟩, ⟨164179, 16040, 224319, (-140285), (-157784), 225159, 266373, 439351, (-222748), 106916⟩, ⟨217955, 197796, 98017, (-306507), (-98577), (-410934), 142821, 77321, 296988, (-440091)⟩⟩,
  ⟨⟨(-16648), (-19042), 12819, 62, 65036, 34113, (-1289), 27943, (-1571), 38834⟩, ⟨30365, (-18746), (-32732), 14056, (-26630), (-27308), (-4932), (-22179), 1527, 18276⟩, ⟨(-25967), (-42427), 10960, 7474, (-990), 26973, 38361, (-15974), (-32626), (-11078)⟩, ⟨(-7589), (-13043), (-13414), 7475, 32810, (-21152), 10125, 4825, (-33025), (-11088)⟩, ⟨(-24877), 32267, 17099, 2647, (-13966), 4693, (-35330), (-3042), (-81565), (-20325)⟩, ⟨24132, 7906, (-1758), 12364, 27658, 17707, (-104682), (-51095), 15328, (-13272)⟩, ⟨(-54256), (-45082), 732, (-46804), 539, (-53769), (-83976), (-4919), (-68484), 78640⟩⟩,
  ⟨⟨31070, 35538, (-12282), (-26888), (-35812), (-21250), (-36080), 105633, 41125, 58479⟩, ⟨(-40689), (-27395), (-49128), 9343, 62400, 71925, 68786, (-131670), 90216, 83850⟩, ⟨53813, 21154, 63232, 69219, 566, (-53552), (-12316), (-1143), (-177372), 22436⟩, ⟨(-53684), 38887, 88730, 113940, (-3851), 25072, 16338, 16713, (-175071), (-70740)⟩, ⟨(-85624), 146895, (-502), 12545, 99249, (-29563), 57060, (-47056), 8018, 3686⟩, ⟨182851, (-29405), 161287, 9133, (-117860), 179184, 68075, 94525, (-148166), 185053⟩, ⟨5747, 190784, 93384, (-209848), (-46679), (-71533), 160248, 57793, 111975, (-148760)⟩⟩,
  ⟨⟨62157, 71096, 25524, 9464, (-89175), (-62843), (-9910), (-3137), 26966, (-147975)⟩, ⟨(-109781), (-348), (-27758), 1418, 108864, 135185, 65937, (-86440), 90895, (-23449)⟩, ⟨25418, 59946, 4963, 25285, (-4055), (-251229), (-130740), 13871, (-174099), 8683⟩, ⟨(-31365), 140358, 211722, 118261, (-105244), 91590, (-78), (-27815), (-133455), (-66816)⟩, ⟨(-22727), 93869, (-55679), (-2938), 97089, (-19085), 157718, (-9315), 97727, 1918⟩, ⟨207640, (-33346), 166335, 63465, (-88424), (-2000), 7737, (-54068), (-134871), 143254⟩, ⟨78146, 140450, 96917, (-132625), 54011, 175493, 173826, 21154, 11630, 24798⟩⟩,
  ⟨⟨4531, 5182, 24437, 38822, 37094, 19082, 27979, (-87344), (-26501), (-100223)⟩, ⟨15276, 5063, (-10209), 11243, (-23524), (-31667), (-35190), 85090, (-553), (-61722)⟩, ⟨(-44805), (-11185), (-38616), (-29892), 1763, (-75116), (-34531), (-1044), 25153, (-18030)⟩, ⟨18432, 39234, 34625, (-20093), (-31468), 8823, (-18242), (-14193), 102140, 42498⟩, ⟨54174, (-92944), (-15387), (-9092), (-27601), 27794, 22502, 25936, (-494), (-12889)⟩, ⟨(-81709), (-5847), (-66340), 77475, 29768, (-74385), (-21160), (-40971), 77122, (-78604)⟩, ⟨(-52340), (-83159), (-22429), 69394, 34167, 146086, (-21088), (-18477), (-13580), 118802⟩⟩,
  ⟨⟨(-121727), (-139233), 27149, 127655, 392996, 248665, 134794, (-467245), (-161908), (-156474)⟩, ⟨325812, 19597, 17402, 46081, (-102127), (-270944), (-26974), 230918, (-273062), (-193375)⟩, ⟨(-338072), (-309746), (-243055), (-270628), (-23326), 43732, (-15576), (-23538), 447478, (-121954)⟩, ⟨136714, (-49097), (-207158), (-299586), (-30493), (-58786), (-74859), (-54483), 500551, 171666⟩, ⟨96577, (-192817), 11938, (-53401), (-427100), 152265, (-253903), 234308, (-316321), (-124332)⟩, ⟨(-464585), 141640, (-496508), (-99810), 258043, (-382347), (-204484), (-304114), 394693, (-388430)⟩, ⟨(-195651), (-365510), (-159794), 536614, 44437, 186037, (-388699), 105400, (-356828), 353035⟩⟩,
  ⟨⟨519156, 593818, (-170177), (-529657), (-1788439), (-1103656), (-573903), 1972694, 691050, 644784⟩, ⟨(-1466247), (-212329), (-114547), (-253801), 321862, 1071884, (-55812), (-693232), 1105012, 859429⟩, ⟨1566567, 1434387, 1037169, 1180178, 125576, (-192188), 87308, 85760, (-1863521), 492865⟩, ⟨(-505284), 166940, 874412, 1183023, 165800, 179261, 291584, 203129, (-1814080), (-595730)⟩, ⟨(-191782), 469853, (-73179), 225588, 1866852, (-635919), 1181800, (-968780), 1503025, 554038⟩, ⟨1713121, (-689182), 1998798, 712099, (-1054126), 1337751, 845174, 1183955, (-1420035), 1347041⟩, ⟨825602, 1361894, 494034, (-2172448), 11702, (-546438), 1414827, (-561796), 1400843, (-1339162)⟩⟩
⟩
private def A_cols_m2 : M10 := ⟨
  ⟨⟨(-774057), (-885376), 241202, 547986, 2790038, 1683926, 743974, (-2891728), (-886022), (-1024736)⟩, ⟨2168419, 560102, 114677, 545301, (-403332), (-1367992), 156606, 655284, (-1934503), (-1350862)⟩, ⟨(-2280958), (-2073544), (-1580411), (-1847895), (-240357), 322713, 20550, 4201, 2928336, (-461201)⟩, ⟨761574, (-339759), (-1331975), (-1754198), (-174428), (-261347), (-364088), (-267430), 2230869, 735900⟩, ⟨5418, (-335158), 37735, (-337752), (-2815561), 686513, (-1744544), 1428134, (-2392204), (-879489)⟩, ⟨(-2230940), 1188001, (-2840470), (-1700188), 1438835, (-1619218), (-1277714), (-1770792), 1774509, (-1649888)⟩, ⟨(-1125541), (-1742053), (-384953), 3335783, (-451580), 492030, (-1982699), 1086046, (-1969542), 1722521⟩⟩,
  ⟨⟨402614, 460516, (-89085), (-134459), (-1418012), (-844865), (-316504), 1399967, 372999, 521461⟩, ⟨(-1051037), (-403163), (-36086), (-349226), 184177, 570970, (-87734), (-156747), 1152277, 701020⟩, ⟨1069884, 966345, 791624, 969646, 160024, (-226905), (-118004), (-78450), (-1591614), 71881⟩, ⟨(-408494), 262616, 717158, 908134, 15650, 152512, 134479, 119055, (-891312), (-309800)⟩, ⟨130294, 24598, 20215, 170136, 1427869, (-202915), 869761, (-691031), 1238363, 448722⟩, ⟨987453, (-672078), 1358636, 1199227, (-651695), 637117, 631550, 865127, (-738136), 682816⟩, ⟨479013, 729547, 27058, (-1750913), 448743, (-56361), 972760, (-670641), 912193, (-689091)⟩⟩,
  ⟨⟨(-53656), (-61372), 41635, 60917, (-31550), (-25743), (-9164), (-28279), 17099, (-66161)⟩, ⟨(-164041), 32197, 52392, (-37564), 38427, 89644, 60114, (-213424), 52740, (-20034)⟩, ⟨(-53511), (-40859), (-9777), (-16889), (-18776), (-112558), (-66406), (-15529), (-85309), (-38085)⟩, ⟨(-23497), 48910, 83731, 64877, (-47599), 93025, 87848, (-77465), (-107071), (-56359)⟩, ⟨(-40487), 105418, 28904, 3728, (-62723), (-34349), (-29545), (-9254), (-66588), (-14450)⟩, ⟨132952, 34597, 9797, 53410, (-52243), 91501, (-16094), (-37909), (-271059), 42052⟩, ⟨52388, 28820, 61401, (-104348), (-18938), 49324, 77372, 91991, (-6221), (-17257)⟩⟩,
  ⟨⟨7773, 8891, (-94181), (-94748), (-159579), (-74176), (-45714), 106396, 46339, 123698⟩, ⟨(-76049), 42719, 31872, (-6694), 68020, 90638, 21387, (-6109), (-112709), 67306⟩, ⟨154236, 117610, 34255, 34883, 12276, 116765, 17990, 50335, 99458, 83703⟩, ⟨19838, (-82643), (-59184), (-29658), 9952, (-12986), (-13977), 22501, (-59945), (-21274)⟩, ⟨(-5766), 18358, (-14889), 6895, 46663, (-75201), 11548, (-11579), 134822, 49110⟩, ⟨18095, 11867, 55521, (-202163), (-16774), 31778, 111440, 200123, (-63047), 105783⟩, ⟨157186, 177586, 662, 60709, (-53673), (-165047), 118017, (-1023), 175681, (-224348)⟩⟩,
  ⟨⟨249466, 285343, 79192, (-336120), 257869, 65831, (-69207), 97793, 55632, 313767⟩, ⟨627752, 70356, (-134527), 210310, (-159095), (-260127), (-169220), 452313, (-291111), 274077⟩, ⟨242353, 53819, (-13539), 73558, 123550, 317865, 323277, 98300, 246548, 255076⟩, ⟨91477, (-87812), (-174509), (-199802), 214087, (-237466), (-166996), 295457, 275254, 169702⟩, ⟨18201, (-231825), (-119230), 5966, 306913, (-65441), 190544, 199732, 66765, (-77874)⟩, ⟨(-347729), (-112528), 33024, (-209885), 80911, (-99430), (-30521), (-27471), 673778, 15712⟩, ⟨(-250296), (-65960), (-157968), 245616, 31265, (-235590), (-240566), (-206432), (-27690), 80014⟩⟩,
  ⟨⟨(-89002), (-101802), 382039, 433048, 619808, 292601, 231590, (-391113), (-237692), (-557031)⟩, ⟨225609, (-93164), (-54857), 14005, (-373649), (-410808), (-202493), 132604, 394213, (-459465)⟩, ⟨(-613687), (-348071), (-127351), (-178568), (-79843), (-264747), (-11584), (-193055), (-130854), (-341833)⟩, ⟨(-50741), 206026, 23558, (-3557), 6073, 2648, 64887, (-120410), 361816, 135389⟩, ⟨176328, (-279418), 93433, (-30235), (-261553), 347838, (-191055), (-75000), (-430842), (-89092)⟩, ⟨(-273656), 2358, (-411006), 742989, 91580, (-351952), (-448130), (-862574), 306001, (-641353)⟩, ⟨(-611310), (-851496), (-147318), (-32928), 292472, 649700, (-757617), 61990, (-765991), 871586⟩⟩,
  ⟨⟨(-412035), (-471291), (-568691), 419917, (-367334), 83417, 337629, (-114573), (-343532), (-716868)⟩, ⟨(-675693), (-638413), (-298614), (-264911), 95065, 162073, (-207229), 632375, 422752, (-812812)⟩, ⟨(-387118), 158764, 92757, (-208760), (-325682), (-87299), (-448482), (-227676), (-284718), (-533015)⟩, ⟨(-153853), (-172034), (-189702), 164440, (-249069), (-104907), (-262152), (-284822), 76298, (-16259)⟩, ⟨534743, (-500975), 125463, (-59979), (-519678), 490134, (-308829), (-575350), 158259, 295466⟩, ⟨(-18322), 69357, (-284507), 501177, 210508, (-584934), 71523, 91325, 233155, (-443845)⟩, ⟨153657, (-187958), (-147906), 224337, 227927, 679124, 14352, (-187463), (-28721), 149894⟩⟩,
  ⟨⟨289413, 331035, (-616988), (-591337), (-775456), (-317474), (-313816), 424180, 296849, 975784⟩, ⟨(-105382), (-131935), (-86554), (-34620), 757663, 567705, 471560, 16572, (-266285), 974032⟩, ⟨679477, 100460, 87854, 258190, 189306, 108846, (-338791), 237042, (-387895), 386259⟩, ⟨(-131479), 50006, 283259, 340640, (-300873), 153188, (-292905), 291852, (-493632), (-170673)⟩, ⟨(-442415), 569534, (-205243), 22516, 458333, (-360674), 470252, 292086, 333672, (-72802)⟩, ⟨592152, (-161850), 830361, (-597268), (-136724), 778313, 656161, 1350413, (-303400), 1070359⟩, ⟨625521, 1177807, 267196, (-346539), (-364204), (-935211), 1536727, (-430619), 1169267, (-1028876)⟩⟩,
  ⟨⟨243437, 278446, 483761, (-142101), 59915, (-186898), (-288552), 115636, 300468, 549455⟩, ⟨194705, 547906, 447394, 55364, 93277, 51682, 381491, (-925026), (-122115), 632388⟩, ⟨246308, (-154924), (-47303), 223980, 270801, (-139861), 138795, 159155, 64490, 333770⟩, ⟨68575, 244950, 325699, 8604, 72483, 291509, 377029, 68217, (-297009), (-132454)⟩, ⟨(-537239), 701211, (-31560), 54778, 327790, (-366290), 171583, 411082, (-80739), (-188357)⟩, ⟨313589, (-4189), 301173, (-305129), (-304647), 637757, 49712, 74733, (-703028), 434087⟩, ⟨94780, 285869, 272761, (-503513), (-238613), (-536874), 259752, 287107, 133044, (-275036)⟩⟩,
  ⟨⟨(-246714), (-282195), 368261, 258149, 365333, 114180, 143885, (-213555), (-117072), (-641161)⟩, ⟨(-59941), 206354, 99829, 44340, (-483672), (-228588), (-332488), (-152457), (-106767), (-671521)⟩, ⟨(-267164), 120341, (-22461), (-182053), (-164560), 27808, 345084, (-82097), 495690, (-113400)⟩, ⟨208626, (-184968), (-264830), (-377116), 299448, (-142717), 268325, (-215942), 235433, 47574⟩, ⟨324888, (-321589), 112257, (-6095), (-279668), 79971, (-329582), (-209193), (-96888), 101451⟩, ⟨(-381866), 189397, (-552172), (-8528), 59430, (-527077), (-357571), (-782396), 58422, (-571880)⟩, ⟨(-182292), (-539039), (-117194), 451724, 96530, 502183, (-979407), 417064, (-636758), 416232⟩⟩
⟩
private def A_cols_m3 : M10 := ⟨
  ⟨⟨16737, 19144, 73501, 96163, 109149, 52389, 47690, (-86590), (-54975), (-56654)⟩, ⟨103423, (-12549), (-9366), 13403, (-44002), (-105302), (-20402), 105432, (-72062), (-56517)⟩, ⟨(-99928), (-90610), (-28929), (-9731), 12467, (-77494), (-15345), (-25866), 61338, (-63417)⟩, ⟨53395, 43449, 26776, (-75060), (-16005), (-20688), (-35345), (-12223), 103625, 44050⟩, ⟨3917, (-40985), (-15467), (-13125), (-27853), 78377, (-67206), 68436, (-72932), (-30918)⟩, ⟨(-99844), (-19605), (-42315), 37249, 22417, (-47030), (-38831), (-69324), 180912, (-97340)⟩, ⟨(-72804), (-96414), 18104, 55842, (-13036), 90490, (-49384), (-413), (-99885), 133572⟩⟩,
  ⟨⟨121949, 139487, (-214525), (-126591), (-259827), (-90884), 9610, 229798, (-29916), 242957⟩, ⟨103220, (-30704), 26861, (-18985), 123478, 30550, 62708, 153536, 10880, 120287⟩, ⟨251589, 215767, 130025, 129810, 20604, 212702, (-17075), 42340, 117527, 53709⟩, ⟨(-8074), (-83525), (-110739), (-23808), (-16538), (-61087), (-142977), 121975, (-93275), (-29281)⟩, ⟨(-47221), 61728, (-38202), 4959, 192853, 65415, 92581, (-112977), 359886, 141090⟩, ⟨18887, (-56969), 192055, (-271948), (-104617), 97374, 297123, 492206, 118253, 157911⟩, ⟨227792, 290411, 37388, (-38383), (-88128), (-287692), 336511, (-6723), 333525, (-388562)⟩⟩,
  ⟨⟨21643, 24756, (-389496), (-281381), (-279448), (-57456), (-22684), 320472, 24578, 119049⟩, ⟨(-260866), (-209438), (-221512), (-16362), 110217, 310434, (-128624), 186832, 403213, 153369⟩, ⟨251173, 255479, 91930, 15116, (-50148), 306266, (-34084), 101673, (-389033), 240530⟩, ⟨(-327675), (-83068), (-114742), 413483, (-7082), (-20385), (-100321), 151685, (-118278), (-27391)⟩, ⟨244654, (-273044), 4097, 19749, 127262, (-68659), 294892, (-314379), 218224, 103291⟩, ⟨183608, 41391, (-25093), 229789, 97065, (-33709), 34190, 124553, (-124176), 129832⟩, ⟨7070, 82987, (-319365), (-184052), 346230, (-48461), 63034, (-295188), 228643, (-158919)⟩⟩,
  ⟨⟨(-398401), (-455696), 725603, 300295, 949475, 328201, (-94555), (-819376), 174282, (-805971)⟩, ⟨(-165872), (-2232), (-195391), 95680, (-591087), (-178772), (-411801), (-346832), (-189471), (-491371)⟩, ⟨(-749251), (-578270), (-499830), (-465996), (-20156), (-575817), 305922, (-134039), (-350781), (-85981)⟩, ⟨103684, 176312, 274035, (-43288), 260959, 55458, 495521, (-317063), 483610, 215437⟩, ⟨230733, (-443023), 116193, (-9509), (-625749), (-321565), (-287672), 388320, (-1168412), (-467305)⟩, ⟨(-257757), 176220, (-734852), 888484, 398517, (-426411), (-1082175), (-1803771), (-124785), (-537085)⟩, ⟨(-912275), (-1043461), (-259319), 371487, 355151, 959973, (-1335411), (-21676), (-1187898), 1366641⟩⟩,
  ⟨⟨(-69386), (-79364), 340275, 233025, 105223, (-36091), (-65665), (-87146), 73825, 39967⟩, ⟨93559, 338076, 355246, (-18346), (-78107), (-203703), 216575, (-532937), (-328161), (-29960)⟩, ⟨(-83392), (-129766), (-23388), 57296, 69470, (-151736), 78012, (-84368), 449041, (-202836)⟩, ⟨310672, 71164, 87247, (-402536), (-19421), 121935, 187845, (-156778), (-258113), (-97776)⟩, ⟨(-386152), 484192, 46859, 9128, (-66051), (-47694), (-279718), 225429, (-100033), (-38307)⟩, ⟨58133, (-2697), 190163, (-472449), (-209731), 288953, 78752, 81166, (-281789), 72276⟩, ⟨169179, 130232, 442025, (-13155), (-476913), (-262593), 38909, 447150, (-33103), (-183777)⟩⟩,
  ⟨⟨288881, 330426, (-468639), (-100160), (-748862), (-277967), 98171, 483061, (-171195), 639426⟩, ⟨25804, 157876, 323043, (-107849), 568300, 168582, 522705, (-36675), 164845, 439115⟩, ⟨469351, 281542, 349247, 285979, (-38057), 297771, (-334143), 81026, 370025, (-25559)⟩, ⟨(-68932), (-37399), (-117738), 35701, (-310517), 91849, (-301199), 136045, (-490869), (-268420)⟩, ⟨(-298120), 627086, (-75774), 538, 380585, 245204, 147624, (-261298), 801552, 330390⟩, ⟨369821, (-67273), 575318, (-730489), (-352099), 424053, 885624, 1481896, (-210014), 416757⟩, ⟨850674, 864885, 351403, (-382346), (-397273), (-763725), 1175264, 166497, 932967, (-1116208)⟩⟩,
  ⟨⟨(-6021), (-6886), (-42320), (-78623), 47990, 32934, 17937, (-54857), (-18255), (-51398)⟩, ⟨90154, 29929, (-28169), 46629, (-41589), (-45399), (-60491), 126725, (-192934), (-90619)⟩, ⟨12202, 44376, (-51515), (-47798), 6543, 23673, 24464, 20606, 161451, 20575⟩, ⟨71974, (-35932), (-39945), (-109203), 1850, (-21780), (-29869), 16076, 118730, 48854⟩, ⟨76083, (-121063), (-25752), (-11768), (-65266), (-22488), (-13026), 26584, (-10808), (-8701)⟩, ⟨(-130275), 30447, (-120442), (-38860), 93403, (-125244), (-94738), (-143187), 126242, (-122839)⟩, ⟨(-62049), (-115511), (-58270), 191902, 15705, 60765, (-195291), (-67755), (-82350), 99322⟩⟩,
  ⟨⟨(-56161), (-64238), (-36200), (-96340), 51649, 29592, (-16941), (-95306), 28324, (-101550)⟩, ⟨(-44599), 70108, (-75144), 78798, (-44026), (-466), (-104358), 170082, (-170714), (-116989)⟩, ⟨37767, 95535, (-85321), (-88291), 3506, 61462, 45786, 51437, 219103, 75956⟩, ⟨77335, (-84926), (-82091), (-122487), 22128, (-54320), (-25938), (-23695), 207784, 91690⟩, ⟨132398, (-224512), (-30105), (-11636), (-89184), (-70273), 57188, 9557, (-9510), (-19210)⟩, ⟨(-212776), 47214, (-194635), (-56856), 80600, (-145077), (-99645), (-168592), 130341, (-160394)⟩, ⟨2379, (-98110), (-121598), 301494, 53158, 94201, (-141893), (-62181), (-74998), 101823⟩⟩,
  ⟨⟨(-11852), (-13556), 8211, 91012, (-138599), (-71641), (-12418), 28265, (-1367), 171658⟩, ⟨(-91651), (-94564), 44486, (-92676), 40684, 28110, 45840, (-55781), 346199, 187498⟩, ⟨61854, 1779, 91673, 78200, (-10565), 39877, (-60786), (-47494), (-225616), (-72774)⟩, ⟨(-130434), 3419, (-3269), 176031, 33516, (-60072), 8369, (-85273), 32750, 12768⟩, ⟨(-50420), 45560, 48691, 11524, 105107, 154466, (-40873), (-75350), 140407, 81707⟩, ⟨19306, (-99233), 143474, 104953, (-34042), 94102, 181550, 335300, (-11211), 82763⟩, ⟨152377, 164636, (-8289), (-249139), 73115, (-18772), 249486, 57933, 136151, (-157239)⟩⟩,
  ⟨⟨18872, 21586, 112017, 174759, (-138469), (-99829), 19515, 55440, (-58033), 353745⟩, ⟨60820, (-29153), 265888, (-171279), 15369, (-112385), 234798, (-449807), 203709, 255882⟩, ⟨(-50723), (-198589), 153979, 131814, (-29438), (-53716), (-66357), (-126966), (-229275), (-221934)⟩, ⟨(-64760), 38606, 43800, 100587, 8580, 115000, 148338, (-20334), (-211251), (-134708)⟩, ⟨(-226671), 418226, 131025, 23574, (-4800), 129424, (-261459), (-17990), (-247), 64618⟩, ⟨184327, (-70717), 222595, 34687, (-124681), 244548, 238090, 419889, (-288883), 178958⟩, ⟨115010, 170430, 210602, (-434597), (-138603), (-264397), 202505, 185999, 166111, (-286504)⟩⟩
⟩
private def A_cols_m4 : M10 := ⟨
  ⟨⟨21672, 24788, 211312, 41247, 196835, 39414, (-23491), (-359457), 46335, (-273039)⟩, ⟨28207, 39710, (-35644), 47912, (-36483), (-29882), 10488, (-94752), (-97620), (-116639)⟩, ⟨(-81698), (-33009), (-165247), (-149702), (-9568), (-264465), (-3731), (-12928), 13679, (-27567)⟩, ⟨85374, 111599, 124320, (-85998), (-18253), 83086, 85280, (-25735), 173655, 46025⟩, ⟨11739, (-13893), (-41209), (-12304), (-84570), (-92546), 105072, 96318, (-123797), (-96487)⟩, ⟨(-50153), 8037, (-81648), 116271, 99775, (-131031), (-231360), (-388075), (-45021), (-45293)⟩, ⟨(-83482), (-97399), 27045, 183126, 14396, 416395, (-101300), 120013, (-295213), 342135⟩⟩,
  ⟨⟨(-3304), (-3779), (-25788), 77340, 39686, 47902, 30266, 90982, (-43456), 88899⟩, ⟨(-24179), 3947, 10374, (-7611), (-14978), 1982, (-22461), 15428, 48809, 33675⟩, ⟨(-47598), (-70570), 39380, 42208, 10424, 75787, 10468, (-6783), 45788, (-16425)⟩, ⟨(-8578), (-14692), (-41507), (-8415), (-3816), 9698, (-3283), 21816, (-75654), (-13054)⟩, ⟨(-13687), 142, 31176, 4421, (-10941), 32909, (-19887), (-44339), (-91267), (-15219)⟩, ⟨16230, 25482, (-19905), (-38237), 16386, 107351, (-21305), 10357, (-64101), (-14631)⟩, ⟨(-68259), (-66992), (-2648), (-67999), (-4872), (-120148), (-26829), 2247, 8117, (-21594)⟩⟩,
  ⟨⟨6914, 7909, (-2362), 1525, (-14772), (-7710), 8905, 5137, (-10051), (-6868)⟩, ⟨(-7352), (-167), (-5495), 2254, 4795, 8492, (-5632), 17049, 1508, (-6036)⟩, ⟨(-3009), 762, 2437, 7128, 3613, (-12856), (-13513), 1300, 2915, (-2751)⟩, ⟨2349, 9512, 13544, 1340, (-11389), 3983, (-7906), (-353), (-2232), 1817⟩, ⟨6978, (-12784), (-4832), (-1457), 5226, 9364, 9341, (-829), 8263, 1082⟩, ⟨1845, (-1210), 2117, 3338, 3029, (-4685), 11430, 21446, 8031, (-3090)⟩, ⟨11036, 6481, 2340, (-2153), 1567, 14643, 14475, 3444, 7690, (-8857)⟩⟩,
  ⟨⟨967, 1107, (-5545), (-6834), (-6803), (-3013), 3730, 3562, (-6134), 16575⟩, ⟨11504, (-2720), 6085, (-3630), (-2552), (-6204), (-421), 4025, (-2623), 3108⟩, ⟨12092, 11662, 1316, (-486), 949, 28199, 6269, (-1673), 26497, (-5241)⟩, ⟨4460, (-12395), (-24333), (-16373), 5319, (-4995), (-1511), 3808, 3286, 2240⟩, ⟨(-4146), 1498, 3185, (-85), (-3105), 7542, (-5326), (-1523), 28528, 11886⟩, ⟨(-10521), 2603, (-3915), (-22326), 3627, (-382), 13200, 26574, 10176, (-6931)⟩, ⟨14673, 6466, (-5721), 12806, (-4057), (-27254), (-839), (-1595), 20505, (-29891)⟩⟩,
  ⟨⟨6535, 7474, 14042, 467, 42965, 20319, 21205, (-37963), (-22569), (-43607)⟩, ⟨1996, (-8495), (-10590), 2098, 1853, 8055, (-11874), 26956, (-26715), (-29636)⟩, ⟨(-50001), (-42943), (-23730), (-17949), 1931, (-42134), (-44267), 761, 29701, (-18795)⟩, ⟨11730, 29611, 15227, (-19133), (-37146), 23450, (-3815), (-23368), 36482, 14326⟩, ⟨27688, (-40383), (-13787), (-7096), (-17449), 21200, 3876, 12134, (-28747), (-14743)⟩, ⟨(-22058), 2098, (-23766), 20177, 26825, (-46060), (-13472), (-19641), 24971, (-33404)⟩, ⟨3633, (-18573), (-11033), 37962, 14221, 64915, (-14495), (-4815), (-45092), 65246⟩⟩,
  ⟨⟨(-303), (-346), 19934, 25856, (-7766), (-8450), (-13872), (-89580), 23159, (-85988)⟩, ⟨(-1071), 15983, 36046, (-13495), (-19124), (-30284), (-22214), 58194, 7598, (-33752)⟩, ⟨14614, 40956, (-39304), (-41044), (-6836), (-51549), (-1455), 11933, (-78), 21702⟩, ⟨5269, 16176, 12236, (-6380), (-6612), (-476), (-6422), (-3060), 106756, 38477⟩, ⟨48371, (-75285), (-14770), (-2769), (-6371), (-22322), 38669, 16334, 66905, 10416⟩, ⟨(-82851), (-15259), (-47415), 64612, 15400, (-50949), (-33354), (-66072), 44706, (-31848)⟩, ⟨(-54102), (-54507), (-27365), 76869, 31112, 120067, (-22678), (-16467), (-42478), 65215⟩⟩,
  ⟨⟨(-16754), (-19163), (-5613), (-159), (-83519), (-48278), (-54665), 152761, 57964, 129638⟩, ⟨(-59239), (-29305), (-176), (-24472), 48356, 58674, 67935, (-150580), 66451, 107377⟩, ⟨48687, (-4403), 74642, 63855, (-10536), 11396, 43113, (-5788), (-189838), 35082⟩, ⟨(-65565), (-10217), 34793, 116905, 41065, (-19480), 16600, 14660, (-202669), (-83970)⟩, ⟨(-96869), 172127, 21038, 15245, 62135, (-41428), 4263, (-75749), 1213, 21652⟩, ⟨198501, (-2656), 136317, (-20857), (-111263), 204635, 68212, 108458, (-147739), 156190⟩, ⟨21429, 108992, 69975, (-240445), (-39508), (-179919), 78854, 36741, 103668, (-150005)⟩⟩,
  ⟨⟨21333, 24401, (-10266), (-8054), (-38794), (-20649), (-27881), (-97418), 38961, (-75019)⟩, ⟨41618, 22393, 14253, 9492, (-13771), (-19516), (-10869), 22677, 5233, (-52758)⟩, ⟨74509, 123478, (-38511), (-55422), (-14865), 26667, 28411, 9271, 49105, 19131⟩, ⟨11322, (-29565), (-44012), (-31029), 29925, (-10408), 5899, 33507, 117566, 35869⟩, ⟨47920, (-62976), (-12411), 1170, 17091, (-33435), 72601, 40703, 140957, 22119⟩, ⟨(-92019), (-24924), (-19194), 7539, (-3497), (-45973), (-7899), (-32624), 7253, (-12404)⟩, ⟨23227, 7927, (-48057), 136051, 24405, 74186, (-26529), (-54516), (-973), 23128⟩⟩,
  ⟨⟨(-16963), (-19403), (-4620), (-14172), 121870, 73237, (-17970), (-64386), 21844, (-16424)⟩, ⟨75336, 23301, (-10426), 29945, (-107133), (-91025), (-69737), 25620, (-97993), (-78931)⟩, ⟨(-60067), (-33015), (-46807), (-78478), (-21434), 114642, 85694, (-20918), 93528, (-24341)⟩, ⟨16470, (-66036), (-123806), (-73466), 73809, (-19615), 50444, 19237, 98942, 32489⟩, ⟨47416, (-65685), 22382, 2408, (-46583), (-17891), (-10226), 65186, (-99809), (-52557)⟩, ⟨(-109336), 890, (-77707), 22811, 102741, (-84242), (-123254), (-173843), 88726, (-120651)⟩, ⟨(-107618), (-150677), (-100201), 135779, 52288, (-26694), (-180591), (-54229), (-101251), 124569⟩⟩,
  ⟨⟨57922, 66252, (-131539), (-164637), (-155719), (-68494), (-84628), 208217, 86873, 221302⟩, ⟨11919, (-39151), 2262, (-21390), 55427, 11711, 52829, (-747), 90414, 143269⟩, ⟨224830, 181660, 115021, 95579, (-2851), 179489, 107256, 24754, (-99926), 99557⟩, ⟨(-53649), (-93068), (-72988), 67176, 85080, (-81393), (-46471), 105916, (-144219), (-57414)⟩, ⟨(-81218), 130723, (-4040), 21749, 176506, (-55903), 21803, (-37469), 206304, 79994⟩, ⟨105714, (-54377), 204108, (-149926), (-143414), 229588, 175522, 287044, 22489, 217113⟩, ⟨51813, 198952, 36248, (-139269), (-59515), (-290147), 126642, (-22264), 248084, (-317760)⟩⟩
⟩
private def A_cols_m5 : M10 := ⟨
  ⟨⟨2265, 2591, (-5557), (-84045), 225697, 124471, (-18817), (-173769), 25842, (-75754)⟩, ⟨277902, (-126021), (-131855), 50596, (-127031), (-233805), (-142640), 429335, (-117259), (-109792)⟩, ⟨(-97991), (-59807), (-81086), (-103346), (-17739), 51736, 147028, 16652, 51024, 73764⟩, ⟨32196, (-67366), (-125651), (-95727), 104667, (-206844), (-159387), 91035, 421344, 174440⟩, ⟨168471, (-321876), (-46444), (-16217), (-16234), 30157, (-73754), 143681, (-97699), (-60349)⟩, ⟨(-383442), (-50892), (-202420), 141445, 167101, (-285265), (-128321), (-202313), 465773, (-203103)⟩, ⟨(-245556), (-253355), (-183331), 263888, 139253, 169768, (-221314), (-166147), (-182922), 294826⟩⟩,
  ⟨⟨(-53156), (-60801), 145098, 20391, 333742, 145912, 6170, (-345578), 9787, (-266376)⟩, ⟨226777, (-7244), (-81238), 77988, (-144154), (-134207), (-172083), 287105, (-206924), (-187192)⟩, ⟨(-172187), (-109074), (-208987), (-212194), (-10007), (-75981), 58238, 29257, 216346, 39475⟩, ⟨125785, (-19673), (-50041), (-196731), 30022, (-68309), (-31757), (-26399), 456495, 170005⟩, ⟨237610, (-367185), (-64957), (-31974), (-192778), (-64915), (-92111), 163575, (-203332), (-99880)⟩, ⟨(-367008), 41582, (-340658), 126955, 280713, (-380227), (-292591), (-445899), 361209, (-340807)⟩, ⟨(-226577), (-356512), (-206055), 490699, 152102, 417122, (-368895), (-25682), (-395253), 488151⟩⟩,
  ⟨⟨(-8651), (-9895), (-99531), 2532, (-218238), (-90778), (-36944), 254194, 25790, 261556⟩, ⟨(-93246), 56504, 126903, (-60000), 86680, 113988, 87905, (-184968), 110410, 136830⟩, ⟨122901, 69767, 113757, 106839, 5353, 130500, (-18302), 17018, (-9787), 26886⟩, ⟨(-35009), (-72370), (-30249), 59945, (-11791), 27888, 23107, (-10221), (-251190), (-82750)⟩, ⟨(-153048), 202763, 21887, 13807, 60589, (-22413), (-65116), (-77588), 157540, 94018⟩, ⟨192205, 31337, 114922, (-144179), (-151377), 219893, 218486, 355597, (-180051), 136202⟩, ⟨172465, 194001, 97445, (-308227), (-87386), (-364531), 157969, 33697, 270056, (-371438)⟩⟩,
  ⟨⟨11392, 13030, (-6327), 112598, (-125204), (-53852), 32132, 147240, (-47377), 120570⟩, ⟨(-160581), 31841, 92474, (-61952), 21971, 49811, 69207, (-222786), 124235, 77121⟩, ⟨9581, (-20734), 60475, 58661, (-402), 17823, (-59426), (-42928), (-78832), (-87677)⟩, ⟨(-24580), 27160, 50776, 54640, (-29124), 68054, 64799, (-44133), (-170508), (-77146)⟩, ⟨(-87486), 165433, 14181, (-930), (-4243), 53266, 22512, (-104106), 10665, 29198⟩, ⟨174806, 7163, 93032, 17384, (-78603), 175608, 73392, 132883, (-266734), 77024⟩, ⟨86195, 78550, 68078, (-220147), (-38302), (-156929), 108795, 42053, 112711, (-157122)⟩⟩,
  ⟨⟨(-2496), (-2855), 11743, 10291, (-4121), (-5552), (-767), (-9249), 1714, (-10231)⟩, ⟨(-18002), 2950, 20697, (-13649), 9203, 13744, 10273, (-25312), (-5474), (-911)⟩, ⟨(-15928), (-18915), (-5287), (-5315), (-1900), (-18789), (-15972), 71, (-5237), (-4567)⟩, ⟨(-1680), 10722, 10437, 4380, (-12401), 15511, 9515, (-12457), (-6736), (-5269)⟩, ⟨(-3440), 11345, (-838), (-566), (-5579), (-2976), (-4818), 2546, (-31869), (-11078)⟩, ⟨13668, 2445, 3525, 3344, (-10042), 10003, 5284, 5328, (-31559), 8535⟩, ⟨17416, 13853, 7055, (-6136), (-2692), 10746, 15826, 11264, 13676, (-21630)⟩⟩,
  ⟨⟨2399, 2744, 3788, (-1453), (-13161), (-9773), 2378, (-14120), (-2969), (-3252)⟩, ⟨6809, (-916), 12752, (-7399), (-2936), (-5917), (-5711), 17985, (-20764), (-4657)⟩, ⟨(-14226), (-16842), (-9264), (-9280), 797, 7609, (-203), 2380, 25798, 162⟩, ⟨7941, (-3305), (-13717), (-18283), (-1820), (-1700), (-3862), (-130), 21659, 8349⟩, ⟨8693, (-15238), (-4157), (-1775), (-5436), 1529, (-11950), 9415, (-5827), (-2131)⟩, ⟨(-20748), 1101, (-11362), (-11296), 16315, (-24200), (-14570), (-22213), 23454, (-11997)⟩, ⟨4046, (-2728), (-10436), 31896, 2641, 6958, (-17655), (-4443), (-16145), 21000⟩⟩,
  ⟨⟨(-30179), (-34520), 20557, 7817, 79260, 40875, (-12823), (-81673), 13369, 469⟩, ⟨60741, (-4539), 9997, (-103), (-29732), (-63057), 16615, (-33129), (-51506), 8649⟩, ⟨(-66985), (-92448), (-40778), (-56674), (-12994), 34552, 31253, (-8872), 48770, (-13573)⟩, ⟨10660, (-24020), (-70330), (-49323), 23394, (-8033), 23718, (-15224), 74660, 17633⟩, ⟨(-13544), 18866, 14382, (-1734), (-59140), (-8501), (-95465), 27917, (-110966), (-26265)⟩, ⟨(-65813), 12535, (-58465), (-12226), 5792, (-21536), (-29856), (-57054), 21381, (-39000)⟩, ⟨(-69296), (-73571), (-23754), 67478, 410, (-16237), (-63434), (-14338), (-39732), 47373⟩⟩,
  ⟨⟨21833, 24973, (-20512), (-14285), 23028, 19914, (-35508), 47150, 51176, (-64034)⟩, ⟨(-76585), 17343, (-97131), 58609, 58139, 88773, 28217, (-54548), 50702, 10535⟩, ⟨(-28727), (-32651), 30340, 44822, (-1950), (-168423), (-46179), 19126, (-206054), 53035⟩, ⟨(-43752), 75638, 177909, 141493, (-34340), 33212, (-966), 1151, (-97149), (-43140)⟩, ⟨1618, 36692, (-27757), 5767, 81393, (-57645), 74873, (-15806), (-76099), (-39679)⟩, ⟨138018, (-30782), 105821, 102488, (-78867), 64342, (-25143), (-83854), (-118561), 125546⟩, ⟨(-21383), 60972, 67919, (-143918), 2269, 124367, 102478, 21627, (-14330), 41122⟩⟩,
  ⟨⟨(-63951), (-73149), (-40152), 3962, (-26269), 1276, (-45877), 63214, 42563, 151240⟩, ⟨49082, 82393, 70238, 9296, (-68425), (-87937), (-3202), (-53849), (-24013), 71327⟩, ⟨54784, 12527, 39321, 21855, 3432, 217510, 220803, (-13649), 54474, 42476⟩, ⟨22992, (-159618), (-121938), (-41061), 176801, (-117053), 21184, 91257, (-44489), (-8933)⟩, ⟨(-84841), 86067, 70822, 19014, (-47677), (-69303), (-142760), 327, (-9922), 28800⟩, ⟨(-31759), 47103, (-59035), (-123816), (-8343), 89084, 28306, 75266, (-29765), (-23580)⟩, ⟨(-8122), (-27196), (-5493), 1796, (-45485), (-229363), (-70427), 41322, 74957, (-155914)⟩⟩,
  ⟨⟨13045, 14921, (-13868), (-32929), (-36710), (-22180), 41326, 208572, (-61615), 167077⟩, ⟨(-22118), (-43123), (-26269), (-10822), 65675, 85101, 65019, (-133229), (-22670), 15463⟩, ⟨(-33292), (-52967), 97022, 100359, 13286, 101664, (-14409), (-26043), (-577), (-53354)⟩, ⟨883, (-37720), 5823, 18706, 4531, 5638, 5647, 12432, (-254658), (-101340)⟩, ⟨(-100484), 184199, 21152, 3323, 16461, 49831, (-26201), (-15285), (-75590), (-16672)⟩, ⟨213506, 35223, 127775, (-162697), (-74659), 54695, 95157, 134250, (-94905), 75959⟩, ⟨116864, 123255, 75368, (-151243), (-77814), (-217964), 92123, 860, 106221, (-130042)⟩⟩
⟩
private def A_cols_m6 : M10 := ⟨
  ⟨⟨15312, 17514, (-8077), (-25227), 146455, 87640, 90761, (-152788), (-107688), (-74194)⟩, ⟨142195, 30412, 28038, 19628, (-113399), (-179733), (-93383), 231666, (-144305), (-135337)⟩, ⟨(-65557), (-8989), (-56022), (-44051), 30699, 176966, (-48272), 8370, 381451, (-63229)⟩, ⟨110050, (-84933), (-151017), (-211593), (-34676), 18496, (-3914), (-29388), 348718, 145824⟩, ⟨113625, (-241571), 6100, (-14636), (-96700), 78058, (-52377), 121606, (-38964), (-37681)⟩, ⟨(-425389), (-18759), (-232514), (-15908), 176238, (-245636), (-82579), (-98914), 255814, (-236259)⟩, ⟨(-62171), (-180841), (-105956), 394972, 14492, 104719, (-155626), (-55025), (-118942), 159035⟩⟩,
  ⟨⟨(-36095), (-41286), (-36812), 12369, (-67745), (-23759), 43068, 367649, (-71381), 286324⟩, ⟨(-131845), (-20349), 43021, (-56349), 52731, 67001, 54641, (-111861), 49656, 136006⟩, ⟨(-45802), (-136944), 148904, 179187, 37200, 60953, (-51365), (-7957), (-96431), (-16967)⟩, ⟨(-54930), 42107, 19865, 70247, (-75946), 52037, 12325, (-81612), (-411751), (-136836)⟩, ⟨(-174901), 252590, 43489, 10022, 23009, 47625, (-116224), (-113971), (-124267), 15242⟩, ⟨294322, 54017, 133581, (-118010), (-96092), 195645, 143546, 253594, (-119313), 113941⟩, ⟨60391, 108789, 141935, (-386388), (-101229), (-332585), 146907, 96546, 165400, (-253599)⟩⟩,
  ⟨⟨11462, 13110, (-15876), 29190, (-100982), (-49592), 44904, 139006, (-57270), 61653⟩, ⟨(-29825), (-21960), 28784, (-34088), 127541, 118076, 68934, (-5793), 92879, 77209⟩, ⟨67004, 41482, 68405, 128469, 62709, 137, (-12507), 46750, (-62248), 92732⟩, ⟨(-3104), 40144, 49998, 18996, (-33606), (-65344), (-107019), (-7943), (-100755), (-3260)⟩, ⟨(-69394), 24963, (-33424), (-3278), 59186, 8957, (-10320), (-59261), 115980, 61291⟩, ⟨91794, 36138, 29489, (-99539), (-71763), 105328, 131316, 219254, (-47063), 100707⟩, ⟨107872, 142050, 106372, (-113339), (-80126), (-44935), 155034, 66448, 107233, (-148059)⟩⟩,
  ⟨⟨(-105291), (-120433), 93265, 181724, 217623, 124627, 122044, (-198269), (-133995), (-204872)⟩, ⟨50712, 17397, (-43133), 43342, (-96900), (-41444), (-117938), 114007, (-116211), (-167318)⟩, ⟨(-287023), (-242485), (-129123), (-99234), 16829, (-150317), (-99933), (-22749), 158002, (-102729)⟩, ⟨43007, 62964, (-1039), (-86919), (-53563), 718, (-14041), (-96389), 249771, 122387⟩, ⟨126077, (-260464), 13646, (-27314), (-205246), 120387, (-98058), 37908, (-260565), (-82245)⟩, ⟨(-242368), 55710, (-314892), 220606, 239594, (-333652), (-208745), (-309351), 108572, (-337115)⟩, ⟨(-86229), (-292606), (-104515), 198271, 117616, 332031, (-216880), (-18660), (-303885), 395329⟩⟩,
  ⟨⟨(-22191), (-25382), (-22041), 23327, (-253114), (-140157), 8338, 228445, (-15729), 117457⟩, ⟨(-274145), 156479, 141416, (-39088), 140802, 244425, 161410, (-459809), 70403, 129790⟩, ⟨143400, 92136, 95770, 126705, 32877, 8766, (-131737), 1094, 7992, (-45038)⟩, ⟨(-36804), 22552, 77525, 90550, (-82472), 212998, 183631, (-75431), (-486804), (-201942)⟩, ⟨(-200627), 379239, 53458, 23640, 35200, (-75996), 51790, (-142929), 126695, 75519⟩, ⟨422874, 64318, 246872, (-273975), (-213434), 340525, 180479, 280370, (-485552), 259621⟩, ⟨292088, 324340, 228907, (-253242), (-207958), (-270768), 250733, 203097, 247813, (-402526)⟩⟩,
  ⟨⟨66494, 76057, (-142204), (-53473), (-265557), (-111508), (-1770), 294675, (-13538), 236305⟩, ⟨(-178179), 389, 48049, (-54496), 131750, 81617, 181819, (-263055), 150769, 170191⟩, ⟨147431, 82548, 175007, 181059, 13412, 78484, (-16230), (-37092), (-203769), (-41498)⟩, ⟨(-121536), 3235, 31557, 186123, (-9547), 59760, 34637, 48337, (-408351), (-138645)⟩, ⟨(-256496), 346918, 72044, 34255, 204159, 74547, 115792, (-129720), 142956, 62931⟩, ⟨307563, (-47725), 320531, (-149890), (-248866), 378683, 240591, 375349, (-325296), 341281⟩, ⟨176924, 327651, 209718, (-413111), (-173514), (-400348), 343631, 24150, 348835, (-426058)⟩⟩,
  ⟨⟨11704, 13387, 65800, (-10280), 176595, 78098, 48470, (-198259), (-41061), (-234532)⟩, ⟨73499, (-77816), (-134835), 50299, (-89592), (-114184), (-94004), 194128, (-81169), (-128433)⟩, ⟨(-103366), (-47865), (-85600), (-76889), (-221), (-96929), 40335, (-24834), (-28824), (-27490)⟩, ⟨16531, 53811, 16250, (-35482), 25307, (-51025), (-39900), 22494, 214004, 61499⟩, ⟨160087, (-185382), (-9001), (-8722), (-27310), 44681, 75311, 51534, (-123791), (-76603)⟩, ⟨(-167901), (-53031), (-64422), 146658, 123608, (-200931), (-180448), (-301336), 177042, (-108118)⟩, ⟨(-158453), (-164055), (-98123), 271063, 88680, 320289, (-128453), (-58393), (-219474), 318838⟩⟩,
  ⟨⟨(-14082), (-16107), 5899, (-112506), 124380, 53545, (-35839), (-147045), 51573, (-117186)⟩, ⟨163608, (-27790), (-89158), 62580, (-18651), (-41875), (-71294), 225604, (-122681), (-74048)⟩, ⟨(-4815), 24503, (-58319), (-56265), 779, (-16481), 51166, 48457, 88276, 93555⟩, ⟨26000, (-26404), (-51833), (-57596), 25297, (-67224), (-66561), 40814, 172100, 80617⟩, ⟨87115, (-171668), 1912, 5275, 3082, (-56531), (-29293), 105036, (-4171), (-25600)⟩, ⟨(-172087), (-511), (-101070), (-21391), 83229, (-177980), (-72458), (-128468), 272692, (-82669)⟩, ⟨(-82026), (-78988), (-70618), 219426, 41309, 158646, (-113387), (-38425), (-113818), 155362⟩⟩,
  ⟨⟨4474, 5117, 53970, 6473, 53523, 11337, (-5671), (-64963), 11815, (-66174)⟩, ⟨10369, 25794, 7674, 11019, (-2134), (-9715), 15405, (-35401), (-56881), (-39543)⟩, ⟨(-37062), (-25942), (-50844), (-48755), (-1520), (-39260), 5443, 4581, 28172, 5831⟩, ⟨29825, 18401, 20002, (-36180), 5418, 22048, 32360, (-3380), (-8), (-8035)⟩, ⟨(-5184), 23075, (-7031), (-1401), (-32435), (-48476), 18741, 40184, (-53626), (-35259)⟩, ⟨(-12939), 12373, (-20629), (-25485), (-2954), (-15149), (-45491), (-89906), (-32571), (-1175)⟩, ⟨(-25298), (-22945), 24249, 56518, (-30605), 37990, (-16727), 28842, (-53995), 59357⟩⟩,
  ⟨⟨(-13952), (-15959), 43705, 10199, 4350, (-13572), (-5167), (-39989), 6078, (-8593)⟩, ⟨(-12209), 16317, 18919, (-4336), (-1609), (-9732), 15144, (-32927), (-23875), 3225⟩, ⟨(-17357), (-26290), (-11900), (-19288), (-12226), (-44896), (-17281), (-12485), 22836, (-32940)⟩, ⟨11543, 29368, 21705, (-14630), (-17979), 43343, 35160, (-13413), 41684, 1⟩, ⟨8943, 14030, 13967, (-806), (-48375), (-7408), (-26357), 5673, (-27169), (-5412)⟩, ⟨(-29481), 636, (-23256), 11376, (-10450), (-13826), 1328, (-10260), (-32078), (-10789)⟩, ⟨12835, (-3625), 15650, 14615, (-12003), 32136, 4379, 29368, (-17463), 11239⟩⟩
⟩
private def A_cols : M70 := ⟨A_cols_m0, A_cols_m1, A_cols_m2, A_cols_m3, A_cols_m4, A_cols_m5, A_cols_m6⟩

-- Unrolled zero-recursion boolean quantifiers for fast kernel `by rfl`
private def all5 (base : Nat) (h : base + 4 < 70) (f : Fin 70 → Bool) : Bool :=
  f ⟨base, by omega⟩ && f ⟨base + 1, by omega⟩ && f ⟨base + 2, by omega⟩ &&
  f ⟨base + 3, by omega⟩ && f ⟨base + 4, by omega⟩

private def all10_base (base : Nat) (h : base + 9 < 70) (f : Fin 70 → Bool) : Bool :=
  all5 base (by omega) f && all5 (base + 5) (by omega) f

private def all70 (f : Fin 70 → Bool) : Bool :=
  all10_base 0  (by omega) f && all10_base 10 (by omega) f &&
  all10_base 20 (by omega) f && all10_base 30 (by omega) f &&
  all10_base 40 (by omega) f && all10_base 50 (by omega) f &&
  all10_base 60 (by omega) f

private def all19 (f : Fin 19 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8 && f 9 &&
  f 10 && f 11 && f 12 && f 13 && f 14 && f 15 && f 16 && f 17 && f 18

-- Cert 1: |a_int[k]| <= 105 * 10^15  (|a k| <= 105/100)
private def check_a_bound : Bool := all70 fun k => (a_int.get k).natAbs ≤ 105000000000000000
private theorem cert_a_bound : check_a_bound = true := by rfl

-- Cert 2: |a_int[k] - at_int[k] * 10^7| <= 10^7  (|a k - at k| <= 10^-10)
private def check_a_at : Bool := all70 fun k => (a_int.get k - at_int.get k * 10000000).natAbs ≤ 10000000
private theorem cert_a_at : check_a_at = true := by rfl

-- Cert 3: rowSumA k A_cols <= 200 * SA_val  (||A||_inf <= 200)
private def check_A_norm : Bool := all70 fun k => rowSumA k A_cols ≤ 20000000
private theorem cert_A_norm : check_A_norm = true := by rfl

-- Cert 4: |evalF_int a_int Da_val e| <= 5 * eqDen e * 10^(17 * eqDeg e - 14)  (|F(a)_e| <= 5e-14)
private def check_Fa_one (e : Fin 70) : Bool :=
  (evalF_int a_int Da_val e).natAbs ≤ 5 * eqDen e * (10 ^ (17 * eqDeg e - 14))
private theorem cert_Fa_0 : all10_base 0  (by omega) check_Fa_one = true := by rfl
private theorem cert_Fa_1 : all10_base 10 (by omega) check_Fa_one = true := by rfl
private theorem cert_Fa_2 : all10_base 20 (by omega) check_Fa_one = true := by rfl
private theorem cert_Fa_3 : all10_base 30 (by omega) check_Fa_one = true := by rfl
private theorem cert_Fa_4 : all10_base 40 (by omega) check_Fa_one = true := by rfl
private theorem cert_Fa_5 : all10_base 50 (by omega) check_Fa_one = true := by rfl
private theorem cert_Fa_6 : all10_base 60 (by omega) check_Fa_one = true := by rfl

-- Cert 5: |evalJ_int at_int Dat_val e k * SJ - J_rows.get e k * Dat^(deg-1)| <= Dat^(deg-1)
private def check_J_row (e : Fin 70) : Bool :=
  let sc : Int := Dat_val ^ (eqDeg e - 1)
  let row := J_rows.getRow e
  all70 fun k =>
    (evalJ_int at_int Dat_val e k * (SJ_val : Int) - row.get k * sc).natAbs ≤ sc.natAbs
private theorem cert_J_0  : all5 0  (by omega) check_J_row = true := by rfl
private theorem cert_J_1  : all5 5  (by omega) check_J_row = true := by rfl
private theorem cert_J_2  : all5 10 (by omega) check_J_row = true := by rfl
private theorem cert_J_3  : all5 15 (by omega) check_J_row = true := by rfl
private theorem cert_J_4  : all5 20 (by omega) check_J_row = true := by rfl
private theorem cert_J_5  : all5 25 (by omega) check_J_row = true := by rfl
private theorem cert_J_6  : all5 30 (by omega) check_J_row = true := by rfl
private theorem cert_J_7  : all5 35 (by omega) check_J_row = true := by rfl
private theorem cert_J_8  : all5 40 (by omega) check_J_row = true := by rfl
private theorem cert_J_9  : all5 45 (by omega) check_J_row = true := by rfl
private theorem cert_J_10 : all5 50 (by omega) check_J_row = true := by rfl
private theorem cert_J_11 : all5 55 (by omega) check_J_row = true := by rfl
private theorem cert_J_12 : all5 60 (by omega) check_J_row = true := by rfl
private theorem cert_J_13 : all5 65 (by omega) check_J_row = true := by rfl

-- Cert 6: errRow i (SJ * SA) (J_rows.getRow i) A_cols <= (SJ * SA) / 5  (||I - J*A||_inf <= 1/5)
private def check_JA_5 (b : Nat) (r0 r1 r2 r3 r4 : V70) : Bool :=
  (errRow b       100000000000 r0 A_cols ≤ 20000000000) &&
  (errRow (b + 1) 100000000000 r1 A_cols ≤ 20000000000) &&
  (errRow (b + 2) 100000000000 r2 A_cols ≤ 20000000000) &&
  (errRow (b + 3) 100000000000 r3 A_cols ≤ 20000000000) &&
  (errRow (b + 4) 100000000000 r4 A_cols ≤ 20000000000)
private theorem cert_JA_0 : check_JA_5 0 J_rows_m0.c0 J_rows_m0.c1 J_rows_m0.c2 J_rows_m0.c3 J_rows_m0.c4 = true := by rfl
private theorem cert_JA_1 : check_JA_5 5 J_rows_m0.c5 J_rows_m0.c6 J_rows_m0.c7 J_rows_m0.c8 J_rows_m0.c9 = true := by rfl
private theorem cert_JA_2 : check_JA_5 10 J_rows_m1.c0 J_rows_m1.c1 J_rows_m1.c2 J_rows_m1.c3 J_rows_m1.c4 = true := by rfl
private theorem cert_JA_3 : check_JA_5 15 J_rows_m1.c5 J_rows_m1.c6 J_rows_m1.c7 J_rows_m1.c8 J_rows_m1.c9 = true := by rfl
private theorem cert_JA_4 : check_JA_5 20 J_rows_m2.c0 J_rows_m2.c1 J_rows_m2.c2 J_rows_m2.c3 J_rows_m2.c4 = true := by rfl
private theorem cert_JA_5 : check_JA_5 25 J_rows_m2.c5 J_rows_m2.c6 J_rows_m2.c7 J_rows_m2.c8 J_rows_m2.c9 = true := by rfl
private theorem cert_JA_6 : check_JA_5 30 J_rows_m3.c0 J_rows_m3.c1 J_rows_m3.c2 J_rows_m3.c3 J_rows_m3.c4 = true := by rfl
private theorem cert_JA_7 : check_JA_5 35 J_rows_m3.c5 J_rows_m3.c6 J_rows_m3.c7 J_rows_m3.c8 J_rows_m3.c9 = true := by rfl
private theorem cert_JA_8 : check_JA_5 40 J_rows_m4.c0 J_rows_m4.c1 J_rows_m4.c2 J_rows_m4.c3 J_rows_m4.c4 = true := by rfl
private theorem cert_JA_9 : check_JA_5 45 J_rows_m4.c5 J_rows_m4.c6 J_rows_m4.c7 J_rows_m4.c8 J_rows_m4.c9 = true := by rfl
private theorem cert_JA_10 : check_JA_5 50 J_rows_m5.c0 J_rows_m5.c1 J_rows_m5.c2 J_rows_m5.c3 J_rows_m5.c4 = true := by rfl
private theorem cert_JA_11 : check_JA_5 55 J_rows_m5.c5 J_rows_m5.c6 J_rows_m5.c7 J_rows_m5.c8 J_rows_m5.c9 = true := by rfl
private theorem cert_JA_12 : check_JA_5 60 J_rows_m6.c0 J_rows_m6.c1 J_rows_m6.c2 J_rows_m6.c3 J_rows_m6.c4 = true := by rfl
private theorem cert_JA_13 : check_JA_5 65 J_rows_m6.c5 J_rows_m6.c6 J_rows_m6.c7 J_rows_m6.c8 J_rows_m6.c9 = true := by rfl

-- Cert 7: Orbit separation at at_int (Dat = 10^10): Re(alpha^5) <= (1/2) * Dat^10 = 5 * 10^99
private def alpha5ReI (v : V70) (scale : Int) (i j : Fin 19) : Int :=
  let zi := unpackZI v scale i; let wi := unpackWI v scale i
  let zj := unpackZI v scale j; let wj := unpackWI v scale j
  let al := cadd (cmul zi (cconj zj)) (cmul wi (cconj wj))
  (cpow al 5).1
private def check_sep : Bool :=
  all19 fun i => all19 fun j =>
    if i.1 < j.1 then alpha5ReI at_int Dat_val i j ≤ 5 * (Dat_val ^ 10) / 10 else true
private theorem cert_sep : check_sep = true := by rfl

-- ============================================================================
-- Section 6: Certificate Bridges, DesignEqs, Separation & Final Theorem
-- ============================================================================

private lemma all5_spec (base : Nat) (h : base + 4 < 70) (f : Fin 70 → Bool)
    (hall : all5 base h f = true) :
    ∀ k : Fin 70, base ≤ k.1 → k.1 < base + 5 → f k = true := by
  intro k hlo hhi
  simp only [all5, Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  have hc : k.1 = base ∨ k.1 = base + 1 ∨ k.1 = base + 2 ∨ k.1 = base + 3 ∨ k.1 = base + 4 := by omega
  rcases hc with he | he | he | he | he
  · have hk : k = ⟨base, by omega⟩ := Fin.ext he; rwa [hk]
  · have hk : k = ⟨base + 1, by omega⟩ := Fin.ext he; rwa [hk]
  · have hk : k = ⟨base + 2, by omega⟩ := Fin.ext he; rwa [hk]
  · have hk : k = ⟨base + 3, by omega⟩ := Fin.ext he; rwa [hk]
  · have hk : k = ⟨base + 4, by omega⟩ := Fin.ext he; rwa [hk]

private lemma all10_base_spec (base : Nat) (h : base + 9 < 70) (f : Fin 70 → Bool)
    (hall : all10_base base h f = true) :
    ∀ k : Fin 70, base ≤ k.1 → k.1 < base + 10 → f k = true := by
  intro k hlo hhi
  simp only [all10_base, Bool.and_eq_true] at hall
  by_cases hlt : k.1 < base + 5
  · exact all5_spec base (by omega) f hall.1 k hlo hlt
  · exact all5_spec (base + 5) (by omega) f hall.2 k (by omega) (by omega)

private lemma all70_spec (f : Fin 70 → Bool) (hall : all70 f = true) (k : Fin 70) : f k = true := by
  simp only [all70, Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  by_cases c0 : k.1 < 10
  · exact all10_base_spec 0 _ f h0 k (by omega) c0
  · by_cases c1 : k.1 < 20
    · exact all10_base_spec 10 _ f h1 k (by omega) c1
    · by_cases c2 : k.1 < 30
      · exact all10_base_spec 20 _ f h2 k (by omega) c2
      · by_cases c3 : k.1 < 40
        · exact all10_base_spec 30 _ f h3 k (by omega) c3
        · by_cases c4 : k.1 < 50
          · exact all10_base_spec 40 _ f h4 k (by omega) c4
          · by_cases c5 : k.1 < 60
            · exact all10_base_spec 50 _ f h5 k (by omega) c5
            · exact all10_base_spec 60 _ f h6 k (by omega) (by omega)

private lemma all19_spec (f : Fin 19 → Bool) (hall : all19 f = true) (i : Fin 19) : f i = true := by
  simp only [all19, Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩
  fin_cases i <;> assumption

private lemma check_JA_10 (b : Nat) (m : M10)
    (hlo : check_JA_5 b m.c0 m.c1 m.c2 m.c3 m.c4 = true)
    (hhi : check_JA_5 (b + 5) m.c5 m.c6 m.c7 m.c8 m.c9 = true)
    (j : Fin 10) :
    errRow (b + j.1) 100000000000 (m.getRow j) A_cols ≤ 20000000000 := by
  simp only [check_JA_5, Bool.and_eq_true, decide_eq_true_eq] at hlo hhi
  rcases hlo with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  rcases hhi with ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩
  fin_cases j <;> simpa [M10.getRow, Nat.add_assoc]

private lemma errRow_J_le_block (b : Fin 7) (j : Fin 10) :
    errRow (10 * b.1 + j.1) 100000000000 ((J_rows.getBlock b).getRow j) A_cols ≤ 20000000000 := by
  have h0 := check_JA_10 0  J_rows_m0 cert_JA_0  cert_JA_1  j
  simp only [zero_add] at h0
  have h1 := check_JA_10 10 J_rows_m1 cert_JA_2  cert_JA_3  j
  have h2 := check_JA_10 20 J_rows_m2 cert_JA_4  cert_JA_5  j
  have h3 := check_JA_10 30 J_rows_m3 cert_JA_6  cert_JA_7  j
  have h4 := check_JA_10 40 J_rows_m4 cert_JA_8  cert_JA_9  j
  have h5 := check_JA_10 50 J_rows_m5 cert_JA_10 cert_JA_11 j
  have h6 := check_JA_10 60 J_rows_m6 cert_JA_12 cert_JA_13 j
  fin_cases b <;> simpa [J_rows, M70.getBlock]

private lemma errRow_J_le (e : Fin 70) :
    errRow e.1 100000000000 (J_rows.getRow e) A_cols ≤ 20000000000 := by
  have he : 10 * (e.1 / 10) + (e.1 % 10) = e.1 := Nat.div_add_mod e.1 10
  dsimp only [M70.getRow]
  simpa only [he] using errRow_J_le_block ⟨e.1 / 10, by omega⟩ ⟨e.1 % 10, by omega⟩

private lemma check_Fa_all (e : Fin 70) : check_Fa_one e = true := by
  by_cases c0 : e.1 < 10
  · exact all10_base_spec 0 _ _ cert_Fa_0 e (by omega) c0
  · by_cases c1 : e.1 < 20
    · exact all10_base_spec 10 _ _ cert_Fa_1 e (by omega) c1
    · by_cases c2 : e.1 < 30
      · exact all10_base_spec 20 _ _ cert_Fa_2 e (by omega) c2
      · by_cases c3 : e.1 < 40
        · exact all10_base_spec 30 _ _ cert_Fa_3 e (by omega) c3
        · by_cases c4 : e.1 < 50
          · exact all10_base_spec 40 _ _ cert_Fa_4 e (by omega) c4
          · by_cases c5 : e.1 < 60
            · exact all10_base_spec 50 _ _ cert_Fa_5 e (by omega) c5
            · exact all10_base_spec 60 _ _ cert_Fa_6 e (by omega) (by omega)

private lemma check_J_all (e : Fin 70) : check_J_row e = true := by
  by_cases c0 : e.1 < 5
  · exact all5_spec 0 _ _ cert_J_0 e (by omega) c0
  · by_cases c1 : e.1 < 10
    · exact all5_spec 5 _ _ cert_J_1 e (by omega) c1
    · by_cases c2 : e.1 < 15
      · exact all5_spec 10 _ _ cert_J_2 e (by omega) c2
      · by_cases c3 : e.1 < 20
        · exact all5_spec 15 _ _ cert_J_3 e (by omega) c3
        · by_cases c4 : e.1 < 25
          · exact all5_spec 20 _ _ cert_J_4 e (by omega) c4
          · by_cases c5 : e.1 < 30
            · exact all5_spec 25 _ _ cert_J_5 e (by omega) c5
            · by_cases c6 : e.1 < 35
              · exact all5_spec 30 _ _ cert_J_6 e (by omega) c6
              · by_cases c7 : e.1 < 40
                · exact all5_spec 35 _ _ cert_J_7 e (by omega) c7
                · by_cases c8 : e.1 < 45
                  · exact all5_spec 40 _ _ cert_J_8 e (by omega) c8
                  · by_cases c9 : e.1 < 50
                    · exact all5_spec 45 _ _ cert_J_9 e (by omega) c9
                    · by_cases c10 : e.1 < 55
                      · exact all5_spec 50 _ _ cert_J_10 e (by omega) c10
                      · by_cases c11 : e.1 < 60
                        · exact all5_spec 55 _ _ cert_J_11 e (by omega) c11
                        · by_cases c12 : e.1 < 65
                          · exact all5_spec 60 _ _ cert_J_12 e (by omega) c12
                          · exact all5_spec 65 _ _ cert_J_13 e (by omega) (by omega)

-- Rational objects bridged to ℝ
private noncomputable def a_vec : Fin 70 → ℝ := fun k => (a_int.get k : ℝ) / (Da_val : ℝ)
private noncomputable def at_vec : Fin 70 → ℝ := fun k => (at_int.get k : ℝ) / (Dat_val : ℝ)
private noncomputable def J_mat : Fin 70 → Fin 70 → ℝ := fun e k => ((J_rows.getRow e).get k : ℝ) / (SJ_val : ℝ)
private noncomputable def A_mat : Fin 70 → Fin 70 → ℝ := fun k j => ((A_cols.getRow j).get k : ℝ) / (SA_val : ℝ)

private lemma a_vec_bound (k : Fin 70) : |a_vec k| ≤ 105 / 100 := by
  have h0 : (a_int.get k).natAbs ≤ 105000000000000000 :=
    decide_eq_true_eq.mp (all70_spec _ cert_a_bound k)
  have h1 : |(a_int.get k : ℝ)| ≤ (105000000000000000 : ℝ) := by
    rw [← natAbs_cast_real]; exact_mod_cast h0
  dsimp only [a_vec, Da_val]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (100000000000000000 : Int))]
  push_cast at h1 ⊢
  linarith

private lemma a_at_diff (k : Fin 70) : |a_vec k - at_vec k| ≤ (10 : ℝ) ^ (-10 : ℤ) := by
  have h0 : (a_int.get k - at_int.get k * 10000000).natAbs ≤ 10000000 :=
    decide_eq_true_eq.mp (all70_spec _ cert_a_at k)
  have h1 : |((a_int.get k - at_int.get k * 10000000 : Int) : ℝ)| ≤ (10000000 : ℝ) := by
    rw [← natAbs_cast_real]; exact_mod_cast h0
  have hsub : a_vec k - at_vec k =
      ((a_int.get k - at_int.get k * 10000000 : Int) : ℝ) / 100000000000000000 := by
    dsimp only [a_vec, at_vec, Da_val, Dat_val]
    push_cast; ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100000000000000000)]
  have h2 : (10000000 : ℝ) / 100000000000000000 = (10 : ℝ) ^ (-10 : ℤ) := by norm_num
  linarith

private lemma A_mat_norm (k : Fin 70) : ∑ j : Fin 70, |A_mat k j| ≤ 200 := by
  have h0 : rowSumA k A_cols ≤ 20000000 :=
    decide_eq_true_eq.mp (all70_spec _ cert_A_norm k)
  have h1 : (rowSumA k A_cols : ℝ) ≤ 20000000 := by exact_mod_cast h0
  have hsum : ∑ j : Fin 70, |A_mat k j| = (rowSumA k A_cols : ℝ) / (SA_val : ℝ) := by
    rw [rowSumA_eq_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [A_mat, SA_val]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (100000 : Nat))]
  rw [hsum]
  dsimp only [SA_val]
  push_cast
  linarith

private lemma F_a_vec_bound (e : Fin 70) : |F_real a_vec e| ≤ 5 * (10 : ℝ) ^ (-14 : ℤ) := by
  have h0 : (evalF_int a_int Da_val e).natAbs ≤ 5 * eqDen e * (10 ^ (17 * eqDeg e - 14)) :=
    decide_eq_true_eq.mp (check_Fa_all e)
  have h1 : |(evalF_int a_int Da_val e : ℝ)| ≤
      5 * (eqDen e : ℝ) * (10 : ℝ) ^ (17 * eqDeg e - 14) := by
    rw [← natAbs_cast_real]; exact_mod_cast h0
  have hdeg1 : 1 ≤ eqDeg e := by
    dsimp only [eqDeg]; split_ifs with h
    · omega
    · exact (eqSpecs_bounds ⟨e.1 - 18, by omega⟩).1
  have hden1 : 1 ≤ eqDen e := by
    dsimp only [eqDen]; split_ifs with h
    · omega
    · exact (eqSpecs_bounds ⟨e.1 - 18, by omega⟩).2.2
  have hDa_ne : (Da_val : ℝ) ≠ 0 := by dsimp only [Da_val]; norm_num
  have heq := evalF_int_eq a_int Da_val hDa_ne e
  change (evalF_int a_int Da_val e : ℝ) = (eqDen e : ℝ) * (Da_val : ℝ) ^ (eqDeg e) * F_real a_vec e at heq
  rw [heq, abs_mul, abs_mul] at h1
  have hden_pos : (0 : ℝ) < (eqDen e : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDa_eq : (Da_val : ℝ) ^ (eqDeg e) = (10 : ℝ) ^ (17 * eqDeg e) := by
    have h17 : (Da_val : ℝ) = (10 : ℝ) ^ (17 : ℕ) := by dsimp only [Da_val]; norm_num
    rw [h17, ← pow_mul]
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ (17 * eqDeg e) := by positivity
  rw [hDa_eq, abs_of_pos hden_pos, abs_of_pos hpow_pos] at h1
  have hpow_split : (10 : ℝ) ^ (17 * eqDeg e - 14) = (10 : ℝ) ^ (17 * eqDeg e) * (10 : ℝ) ^ (-14 : ℤ) := by
    have hadd : (17 * eqDeg e - 14) + 14 = 17 * eqDeg e := by omega
    calc (10 : ℝ) ^ (17 * eqDeg e - 14)
        = (10 : ℝ) ^ (17 * eqDeg e - 14) * ((10 : ℝ) ^ (14 : ℕ) * (10 : ℝ) ^ (-14 : ℤ)) := by norm_num
      _ = ((10 : ℝ) ^ (17 * eqDeg e - 14) * (10 : ℝ) ^ (14 : ℕ)) * (10 : ℝ) ^ (-14 : ℤ) := by ring
      _ = (10 : ℝ) ^ (17 * eqDeg e) * (10 : ℝ) ^ (-14 : ℤ) := by rw [← pow_add, hadd]
  rw [hpow_split] at h1
  have hprod_pos : 0 < (eqDen e : ℝ) * (10 : ℝ) ^ (17 * eqDeg e) := mul_pos hden_pos hpow_pos
  have h1' : (eqDen e : ℝ) * (10 : ℝ) ^ (17 * eqDeg e) * |F_real a_vec e| ≤
      (eqDen e : ℝ) * (10 : ℝ) ^ (17 * eqDeg e) * (5 * (10 : ℝ) ^ (-14 : ℤ)) := by linarith only [h1]
  exact le_of_mul_le_mul_left h1' hprod_pos

private lemma J_mat_approx (e k : Fin 70) :
    |DF_real at_vec e k - J_mat e k| ≤ (10 : ℝ) ^ (-6 : ℤ) := by
  have hrow := all70_spec _ (check_J_all e) k
  have h0 : (evalJ_int at_int Dat_val e k * (SJ_val : Int) -
      (J_rows.getRow e).get k * Dat_val ^ (eqDeg e - 1)).natAbs ≤
      (Dat_val ^ (eqDeg e - 1)).natAbs := decide_eq_true_eq.mp hrow
  have h1 : |((evalJ_int at_int Dat_val e k * (SJ_val : Int) -
      (J_rows.getRow e).get k * Dat_val ^ (eqDeg e - 1) : Int) : ℝ)| ≤
      |((Dat_val ^ (eqDeg e - 1) : Int) : ℝ)| := by
    rw [← natAbs_cast_real, ← natAbs_cast_real]; exact_mod_cast h0
  have hDat_pos : (0 : ℝ) < (Dat_val : ℝ) := by dsimp only [Dat_val]; norm_num
  have hsc_pos : (0 : ℝ) < (Dat_val : ℝ) ^ (eqDeg e - 1) := pow_pos hDat_pos _
  have hSJ_pos : (0 : ℝ) < (SJ_val : ℝ) := by dsimp only [SJ_val]; norm_num
  have heq := evalJ_int_eq at_int Dat_val (ne_of_gt hDat_pos) e k
  change (evalJ_int at_int Dat_val e k : ℝ) =
    (Dat_val : ℝ) ^ (eqDeg e - 1) * DF_real at_vec e k at heq
  push_cast at h1
  rw [heq, abs_of_pos hsc_pos] at h1
  have hfac : (Dat_val : ℝ) ^ (eqDeg e - 1) * DF_real at_vec e k * (SJ_val : ℝ) -
      ((J_rows.getRow e).get k : ℝ) * (Dat_val : ℝ) ^ (eqDeg e - 1) =
      ((Dat_val : ℝ) ^ (eqDeg e - 1) * (SJ_val : ℝ)) * (DF_real at_vec e k - J_mat e k) := by
    dsimp only [J_mat]
    have hne : (SJ_val : ℝ) ≠ 0 := ne_of_gt hSJ_pos
    field_simp
  rw [hfac, abs_mul, abs_of_pos (mul_pos hsc_pos hSJ_pos)] at h1
  have h1' : (Dat_val : ℝ) ^ (eqDeg e - 1) * (SJ_val : ℝ) * |DF_real at_vec e k - J_mat e k| ≤
      (Dat_val : ℝ) ^ (eqDeg e - 1) * (SJ_val : ℝ) * (10 : ℝ) ^ (-6 : ℤ) := by
    have hS : (SJ_val : ℝ) * (10 : ℝ) ^ (-6 : ℤ) = 1 := by dsimp only [SJ_val]; norm_num
    calc (Dat_val : ℝ) ^ (eqDeg e - 1) * (SJ_val : ℝ) * |DF_real at_vec e k - J_mat e k|
        ≤ (Dat_val : ℝ) ^ (eqDeg e - 1) := h1
      _ = (Dat_val : ℝ) ^ (eqDeg e - 1) * ((SJ_val : ℝ) * (10 : ℝ) ^ (-6 : ℤ)) := by rw [hS, mul_one]
      _ = _ := by ring
  exact le_of_mul_le_mul_left h1' (mul_pos hsc_pos hSJ_pos)

private lemma JA_inv_bound (e : Fin 70) :
    ∑ j : Fin 70, |(∑ k : Fin 70, J_mat e k * A_mat k j) - (if e = j then 1 else 0)| ≤ 1 / 5 := by
  have h0 : (errRow e.1 100000000000 (J_rows.getRow e) A_cols : ℝ) ≤ 20000000000 := by
    exact_mod_cast errRow_J_le e
  rw [errRow_eq_sum] at h0
  have hterm : ∀ j : Fin 70,
      |(dot70 (J_rows.getRow e) (A_cols.getRow j) : ℝ) - (if e = j then (100000000000 : ℝ) else 0)| =
      100000000000 * |(∑ k : Fin 70, J_mat e k * A_mat k j) - (if e = j then 1 else 0)| := fun j => by
    rw [dot70_eq_sum]
    have hsum : ∑ k : Fin 70, ((J_rows.getRow e).get k : ℝ) * ((A_cols.getRow j).get k : ℝ) =
        100000000000 * ∑ k : Fin 70, J_mat e k * A_mat k j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [J_mat, A_mat, SJ_val, SA_val]
      push_cast; ring
    rw [hsum]
    have hif : (if e = j then (100000000000 : ℝ) else 0) = 100000000000 * (if e = j then 1 else 0) := by
      split_ifs <;> ring
    rw [hif, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100000000000)]
  push_cast at h0
  simp_rw [hterm, ← Finset.mul_sum] at h0
  linarith

-- Bridge F_real x = 0 to DesignEqs (unpackZ x) (unpackW x)
private lemma F_zero_spec_re {x : Fin 70 → ℝ} (hx : ∀ e, F_real x e = 0) (idx : Fin 52)
    (hre : (eqSpecs idx).isImag = false) :
    (∑ i : Fin 19, monomC (eqSpecs idx) (unpackZ x i) (unpackW x i)).re =
      19 * ((eqSpecs idx).num : ℝ) / ((eqSpecs idx).den : ℝ) := by
  have h0 := hx ⟨18 + idx.1, by omega⟩
  dsimp only [F_real] at h0
  rw [dif_neg (by omega)] at h0
  have hidx : (⟨18 + idx.1 - 18, by omega⟩ : Fin 52) = idx := Fin.ext (by dsimp; omega)
  rw [hidx, hre] at h0
  simp only [rpart, Bool.false_eq_true, ↓reduceIte] at h0
  rw [Complex.re_sum]
  linarith

private lemma F_zero_spec_im {x : Fin 70 → ℝ} (hx : ∀ e, F_real x e = 0) (idx : Fin 52)
    (him : (eqSpecs idx).isImag = true) :
    (∑ i : Fin 19, monomC (eqSpecs idx) (unpackZ x i) (unpackW x i)).im =
      19 * ((eqSpecs idx).num : ℝ) / ((eqSpecs idx).den : ℝ) := by
  have h0 := hx ⟨18 + idx.1, by omega⟩
  dsimp only [F_real] at h0
  rw [dif_neg (by omega)] at h0
  have hidx : (⟨18 + idx.1 - 18, by omega⟩ : Fin 52) = idx := Fin.ext (by dsimp; omega)
  rw [hidx, him] at h0
  simp only [rpart, ↓reduceIte] at h0
  rw [Complex.im_sum]
  linarith

private lemma F_zero_pair {x : Fin 70 → ℝ} (hx : ∀ e, F_real x e = 0)
    (n : ℕ) (hn : n + 1 < 52) {a b c d : ℕ}
    (hq0 : eqSpecs ⟨n, by omega⟩ = ⟨a, b, c, d, false, 0, 1⟩)
    (hq1 : eqSpecs ⟨n + 1, hn⟩ = ⟨a, b, c, d, true, 0, 1⟩) :
    ∑ i : Fin 19, (unpackZ x i) ^ a * (starRingEnd ℂ (unpackZ x i)) ^ b *
      (unpackW x i) ^ c * (starRingEnd ℂ (unpackW x i)) ^ d = 0 := by
  have hre := F_zero_spec_re hx ⟨n, by omega⟩ (by rw [hq0])
  have him := F_zero_spec_im hx ⟨n + 1, hn⟩ (by rw [hq1])
  rw [hq0] at hre
  rw [hq1] at him
  dsimp only [monomC] at hre him
  apply Complex.ext
  · rw [Complex.zero_re, hre]; norm_num
  · rw [Complex.zero_im, him]; norm_num

private lemma designEqs_even_tpos {x : Fin 70 → ℝ} (hx : ∀ e : Fin 70, F_real x e = 0)
    (t s : ℕ) (ht1 : 1 ≤ t) (hst4 : s + t ≤ 4) :
    ∑ q : Fin 19, (unpackZ x q) ^ (s + t) * (starRingEnd ℂ (unpackZ x q)) ^ s *
      (starRingEnd ℂ (unpackW x q)) ^ t = 0 := by
  have hc : (t = 1 ∧ s = 0) ∨ (t = 1 ∧ s = 1) ∨ (t = 1 ∧ s = 2) ∨ (t = 1 ∧ s = 3) ∨
            (t = 2 ∧ s = 0) ∨ (t = 2 ∧ s = 1) ∨ (t = 2 ∧ s = 2) ∨
            (t = 3 ∧ s = 0) ∨ (t = 3 ∧ s = 1) ∨ (t = 4 ∧ s = 0) := by omega
  have hmul1 : ∀ (a b d : ℕ),
      (∑ i : Fin 19, (unpackZ x i) ^ a * (starRingEnd ℂ (unpackZ x i)) ^ b *
        (unpackW x i) ^ 0 * (starRingEnd ℂ (unpackW x i)) ^ d = 0) →
      ∑ i : Fin 19, (unpackZ x i) ^ a * (starRingEnd ℂ (unpackZ x i)) ^ b *
        (starRingEnd ℂ (unpackW x i)) ^ d = 0 := fun a b d h => by
    simp only [pow_zero, mul_one] at h; exact h
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                 ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hmul1 1 0 1 (F_zero_pair hx 4  (by omega) rfl rfl)
  · exact hmul1 2 1 1 (F_zero_pair hx 6  (by omega) rfl rfl)
  · exact hmul1 3 2 1 (F_zero_pair hx 8  (by omega) rfl rfl)
  · exact hmul1 4 3 1 (F_zero_pair hx 10 (by omega) rfl rfl)
  · exact hmul1 2 0 2 (F_zero_pair hx 12 (by omega) rfl rfl)
  · exact hmul1 3 1 2 (F_zero_pair hx 14 (by omega) rfl rfl)
  · exact hmul1 4 2 2 (F_zero_pair hx 16 (by omega) rfl rfl)
  · exact hmul1 3 0 3 (F_zero_pair hx 18 (by omega) rfl rfl)
  · exact hmul1 4 1 3 (F_zero_pair hx 20 (by omega) rfl rfl)
  · exact hmul1 4 0 4 (F_zero_pair hx 22 (by omega) rfl rfl)

private lemma designEqs_odd5 {x : Fin 70 → ℝ} (hx : ∀ e : Fin 70, F_real x e = 0)
    (a : ℕ) (ha5 : a ≤ 5) :
    ∑ q : Fin 19, (unpackZ x q) ^ a * (unpackW x q) ^ (5 - a) = 0 := by
  have hmul1 : ∀ (a c : ℕ),
      (∑ i : Fin 19, (unpackZ x i) ^ a * (starRingEnd ℂ (unpackZ x i)) ^ 0 *
        (unpackW x i) ^ c * (starRingEnd ℂ (unpackW x i)) ^ 0 = 0) →
      ∑ i : Fin 19, (unpackZ x i) ^ a * (unpackW x i) ^ c = 0 := fun a c h => by
    simp only [pow_zero, mul_one] at h; exact h
  have hc : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmul1 0 5 (F_zero_pair hx 24 (by omega) rfl rfl)
  · exact hmul1 1 4 (F_zero_pair hx 26 (by omega) rfl rfl)
  · exact hmul1 2 3 (F_zero_pair hx 28 (by omega) rfl rfl)
  · exact hmul1 3 2 (F_zero_pair hx 30 (by omega) rfl rfl)
  · exact hmul1 4 1 (F_zero_pair hx 32 (by omega) rfl rfl)
  · exact hmul1 5 0 (F_zero_pair hx 34 (by omega) rfl rfl)

private lemma designEqs_odd7a {x : Fin 70 → ℝ} (hx : ∀ e : Fin 70, F_real x e = 0)
    (a : ℕ) (ha6 : a ≤ 6) :
    ∑ q : Fin 19, (unpackZ x q) ^ a * starRingEnd ℂ (unpackZ x q) * (unpackW x q) ^ (6 - a) = 0 := by
  have hmul1 : ∀ (a c : ℕ),
      (∑ i : Fin 19, (unpackZ x i) ^ a * (starRingEnd ℂ (unpackZ x i)) ^ 1 *
        (unpackW x i) ^ c * (starRingEnd ℂ (unpackW x i)) ^ 0 = 0) →
      ∑ i : Fin 19, (unpackZ x i) ^ a * starRingEnd ℂ (unpackZ x i) * (unpackW x i) ^ c = 0 := fun a c h => by
    simp only [pow_zero, pow_one, mul_one] at h; exact h
  have hc : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmul1 0 6 (F_zero_pair hx 36 (by omega) rfl rfl)
  · exact hmul1 1 5 (F_zero_pair hx 38 (by omega) rfl rfl)
  · exact hmul1 2 4 (F_zero_pair hx 40 (by omega) rfl rfl)
  · exact hmul1 3 3 (F_zero_pair hx 42 (by omega) rfl rfl)
  · exact hmul1 4 2 (F_zero_pair hx 44 (by omega) rfl rfl)
  · exact hmul1 5 1 (F_zero_pair hx 46 (by omega) rfl rfl)
  · exact hmul1 6 0 (F_zero_pair hx 48 (by omega) rfl rfl)

private lemma designEqs_of_F_zero {x : Fin 70 → ℝ} (hx : ∀ e : Fin 70, F_real x e = 0) :
    DesignEqs (unpackZ x) (unpackW x) := by
  constructor
  · -- unit
    intro q
    by_cases hq0 : q.1 = 0
    · have hq : q = 0 := Fin.ext hq0
      subst hq
      have hz0 : unpackZ x 0 = 1 := by
        apply Complex.ext <;> simp [unpackZ, orbitCoordR, orbitVarIdx]
      have hw0 : unpackW x 0 = 0 := by
        apply Complex.ext <;> simp [unpackW, orbitCoordR, orbitVarIdx]
      rw [hz0, hw0]; simp
    · have h0 := hx ⟨q.1 - 1, by omega⟩
      dsimp only [F_real] at h0
      rw [dif_pos (by omega)] at h0
      have hqeq : (⟨q.1 - 1 + 1, by omega⟩ : Fin 19) = q := Fin.ext (by dsimp; omega)
      rw [hqeq] at h0
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
          unpackZ, unpackW]
        linarith
      · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_im,
          unpackZ, unpackW]
        ring
  · -- even_t0
    intro s hs1 hs4
    have hreal : ∀ z : ℂ, (z * starRingEnd ℂ z) ^ s = (((z.re ^ 2 + z.im ^ 2) ^ s : ℝ) : ℂ) := fun z => by
      have h1 : z * starRingEnd ℂ z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]; ring
        · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]; ring
      rw [h1, Complex.ofReal_pow]
    have him0 : (∑ q : Fin 19, (unpackZ x q * starRingEnd ℂ (unpackZ x q)) ^ s).im = 0 := by
      simp_rw [hreal, ← Complex.ofReal_sum, Complex.ofReal_im]
    have hcases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hre := F_zero_spec_re hx ⟨0, by omega⟩ rfl
      simp only [eqSpecs, monomC, pow_one, pow_zero, mul_one] at hre
      apply Complex.ext
      · simp only [pow_one]; rw [hre]; norm_num
      · rw [him0]; norm_num
    · have hre := F_zero_spec_re hx ⟨1, by omega⟩ rfl
      simp only [eqSpecs, monomC, pow_zero, mul_one] at hre
      have hre' : (∑ i : Fin 19, (unpackZ x i * starRingEnd ℂ (unpackZ x i)) ^ 2).re = 19 / 3 := by
        simp_rw [mul_pow]; rw [hre]; norm_num
      apply Complex.ext
      · rw [hre']; norm_num
      · rw [him0]; norm_num
    · have hre := F_zero_spec_re hx ⟨2, by omega⟩ rfl
      simp only [eqSpecs, monomC, pow_zero, mul_one] at hre
      have hre' : (∑ i : Fin 19, (unpackZ x i * starRingEnd ℂ (unpackZ x i)) ^ 3).re = 19 / 4 := by
        simp_rw [mul_pow]; rw [hre]; norm_num
      apply Complex.ext
      · rw [hre']; norm_num
      · rw [him0]; norm_num
    · have hre := F_zero_spec_re hx ⟨3, by omega⟩ rfl
      simp only [eqSpecs, monomC, pow_zero, mul_one] at hre
      have hre' : (∑ i : Fin 19, (unpackZ x i * starRingEnd ℂ (unpackZ x i)) ^ 4).re = 19 / 5 := by
        simp_rw [mul_pow]; rw [hre]; norm_num
      apply Complex.ext
      · rw [hre']; norm_num
      · rw [him0]; norm_num
  · exact designEqs_even_tpos hx
  · exact designEqs_odd5 hx
  · exact designEqs_odd7a hx
  · have h50 := F_zero_pair hx 50 (by omega) rfl rfl
    simp only [pow_zero, pow_one, mul_one] at h50
    exact h50

-- Orbit separation bridge: cert_sep + ‖x - at_vec‖ ≤ 2e-10 => Re(alpha(x)^5) < 1!
private lemma alpha5_at_vec_le (i j : Fin 19) (hij : i < j) :
    ((unpackZ at_vec i * starRingEnd ℂ (unpackZ at_vec j) +
      unpackW at_vec i * starRingEnd ℂ (unpackW at_vec j)) ^ 5).re ≤ 1 / 2 := by
  have hcert := all19_spec _ (all19_spec _ cert_sep i) j
  have hlt : i.1 < j.1 := hij
  simp only [hlt, ↓reduceIte, decide_eq_true_eq] at hcert
  have hDat_pos : (0 : ℝ) < (Dat_val : ℝ) := by dsimp only [Dat_val]; norm_num
  have hDat_ne : (Dat_val : ℝ) ≠ 0 := ne_of_gt hDat_pos
  have h_eq : (alpha5ReI at_int Dat_val i j : ℝ) =
      (Dat_val : ℝ) ^ 10 *
      ((unpackZ at_vec i * starRingEnd ℂ (unpackZ at_vec j) +
        unpackW at_vec i * starRingEnd ℂ (unpackW at_vec j)) ^ 5).re := by
    have hC : toC (cpow (cadd (cmul (unpackZI at_int Dat_val i) (cconj (unpackZI at_int Dat_val j)))
        (cmul (unpackWI at_int Dat_val i) (cconj (unpackWI at_int Dat_val j)))) 5) =
        (((Dat_val : ℝ) ^ 10 : ℝ) : ℂ) *
        (unpackZ at_vec i * starRingEnd ℂ (unpackZ at_vec j) +
         unpackW at_vec i * starRingEnd ℂ (unpackW at_vec j)) ^ 5 := by
      rw [toC_pow, toC_add, toC_mul, toC_mul, toC_conj, toC_conj,
        toC_unpackZI at_int Dat_val hDat_ne i, toC_unpackZI at_int Dat_val hDat_ne j,
        toC_unpackWI at_int Dat_val hDat_ne i, toC_unpackWI at_int Dat_val hDat_ne j]
      simp only [map_mul, ← Complex.ofReal_intCast, Complex.conj_ofReal, Complex.ofReal_pow]
      change (((Dat_val : ℝ) : ℂ) * unpackZ at_vec i * (((Dat_val : ℝ) : ℂ) * starRingEnd ℂ (unpackZ at_vec j)) +
          ((Dat_val : ℝ) : ℂ) * unpackW at_vec i * (((Dat_val : ℝ) : ℂ) * starRingEnd ℂ (unpackW at_vec j))) ^ 5 = _
      ring
    have hre := congrArg Complex.re hC
    rw [Complex.re_ofReal_mul] at hre
    exact hre
  have hbound : (alpha5ReI at_int Dat_val i j : ℝ) ≤ (Dat_val : ℝ) ^ 10 * (1 / 2) := by
    have hnum : ((5 * (Dat_val ^ 10) / 10 : Int) : ℝ) = (Dat_val : ℝ) ^ 10 * (1 / 2) := by
      dsimp only [Dat_val]; norm_num
    have hcast : (alpha5ReI at_int Dat_val i j : ℝ) ≤ ((5 * (Dat_val ^ 10) / 10 : Int) : ℝ) := by
      exact_mod_cast hcert
    linarith
  rw [h_eq] at hbound
  exact le_of_mul_le_mul_left hbound (pow_pos hDat_pos 10)

private lemma re_alpha5_lt_one_of_approx {x : Fin 70 → ℝ}
    (hx_a : ∀ k, |x k - a_vec k| ≤ 2 * (10 : ℝ) ^ (-11 : ℤ))
    (i j : Fin 19) (hij : i < j) :
    ((unpackZ x i * starRingEnd ℂ (unpackZ x j) +
      unpackW x i * starRingEnd ℂ (unpackW x j)) ^ 5).re < 1 := by
  have hx_at_pt : ∀ k, |x k - at_vec k| ≤ 2 * (10 : ℝ) ^ (-10 : ℤ) := fun k => by
    calc |x k - at_vec k| = |(x k - a_vec k) + (a_vec k - at_vec k)| := by ring_nf
      _ ≤ |x k - a_vec k| + |a_vec k - at_vec k| := abs_add_le _ _
      _ ≤ 2 * (10 : ℝ) ^ (-11 : ℤ) + (10 : ℝ) ^ (-10 : ℤ) := add_le_add (hx_a k) (a_at_diff k)
      _ ≤ 2 * (10 : ℝ) ^ (-10 : ℤ) := by norm_num
  have hx_at : ‖x - at_vec‖ ≤ 2 * (10 : ℝ) ^ (-10 : ℤ) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k; rw [Pi.sub_apply, Real.norm_eq_abs]; exact hx_at_pt k
  have hx_b : ∀ k, |x k| ≤ 11 / 10 := fun k => by
    have h1 := a_vec_bound k
    have h2 := hx_a k
    have h3 : |x k| - |a_vec k| ≤ |x k - a_vec k| := abs_sub_abs_le_abs_sub (x k) (a_vec k)
    calc |x k| ≤ |a_vec k| + |x k - a_vec k| := by linarith only [h3]
      _ ≤ 105 / 100 + 2 * (10 : ℝ) ^ (-11 : ℤ) := add_le_add h1 h2
      _ ≤ 11 / 10 := by norm_num
  have hat_b : ∀ k, |at_vec k| ≤ 11 / 10 := fun k => by
    have h1 := a_vec_bound k
    have h2 := a_at_diff k
    have h3 : |at_vec k| - |a_vec k| ≤ |a_vec k - at_vec k| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (at_vec k) (a_vec k)
    calc |at_vec k| ≤ |a_vec k| + |a_vec k - at_vec k| := by linarith only [h3]
      _ ≤ 105 / 100 + (10 : ℝ) ^ (-10 : ℤ) := add_le_add h1 h2
      _ ≤ 11 / 10 := by norm_num
  set al := unpackZ x i * starRingEnd ℂ (unpackZ x j) + unpackW x i * starRingEnd ℂ (unpackW x j)
  set alt := unpackZ at_vec i * starRingEnd ℂ (unpackZ at_vec j) + unpackW at_vec i * starRingEnd ℂ (unpackW at_vec j)
  have hal_norm : ‖al‖ ≤ 8 := by
    calc ‖al‖ ≤ ‖unpackZ x i‖ * ‖starRingEnd ℂ (unpackZ x j)‖ + ‖unpackW x i‖ * ‖starRingEnd ℂ (unpackW x j)‖ := by
          simpa [norm_mul] using norm_add_le (unpackZ x i * starRingEnd ℂ (unpackZ x j)) (unpackW x i * starRingEnd ℂ (unpackW x j))
      _ = ‖unpackZ x i‖ * ‖unpackZ x j‖ + ‖unpackW x i‖ * ‖unpackW x j‖ := by
          simp only [RCLike.norm_conj]
      _ ≤ 2 * 2 + 2 * 2 := add_le_add
          (mul_le_mul (unpack_norm_le_two hx_b i).1 (unpack_norm_le_two hx_b j).1 (norm_nonneg _) (by norm_num))
          (mul_le_mul (unpack_norm_le_two hx_b i).2 (unpack_norm_le_two hx_b j).2 (norm_nonneg _) (by norm_num))
      _ = 8 := by norm_num
  have halt_norm : ‖alt‖ ≤ 8 := by
    calc ‖alt‖ ≤ ‖unpackZ at_vec i‖ * ‖starRingEnd ℂ (unpackZ at_vec j)‖ + ‖unpackW at_vec i‖ * ‖starRingEnd ℂ (unpackW at_vec j)‖ := by
          simpa [norm_mul] using norm_add_le (unpackZ at_vec i * starRingEnd ℂ (unpackZ at_vec j)) (unpackW at_vec i * starRingEnd ℂ (unpackW at_vec j))
      _ = ‖unpackZ at_vec i‖ * ‖unpackZ at_vec j‖ + ‖unpackW at_vec i‖ * ‖unpackW at_vec j‖ := by
          simp only [RCLike.norm_conj]
      _ ≤ 2 * 2 + 2 * 2 := add_le_add
          (mul_le_mul (unpack_norm_le_two hat_b i).1 (unpack_norm_le_two hat_b j).1 (norm_nonneg _) (by norm_num))
          (mul_le_mul (unpack_norm_le_two hat_b i).2 (unpack_norm_le_two hat_b j).2 (norm_nonneg _) (by norm_num))
      _ = 8 := by norm_num
  have hdiff_al : ‖al - alt‖ ≤ 16 * ‖x - at_vec‖ := by
    have hsp : al - alt =
        (unpackZ x i - unpackZ at_vec i) * starRingEnd ℂ (unpackZ x j) +
        unpackZ at_vec i * starRingEnd ℂ (unpackZ x j - unpackZ at_vec j) +
        ((unpackW x i - unpackW at_vec i) * starRingEnd ℂ (unpackW x j) +
         unpackW at_vec i * starRingEnd ℂ (unpackW x j - unpackW at_vec j)) := by
      dsimp only [al, alt]; simp only [map_sub]; ring
    rw [hsp]
    have ht1 : ‖(unpackZ x i - unpackZ at_vec i) * starRingEnd ℂ (unpackZ x j)‖ ≤ 4 * ‖x - at_vec‖ := by
      rw [norm_mul, RCLike.norm_conj]
      calc ‖unpackZ x i - unpackZ at_vec i‖ * ‖unpackZ x j‖
          ≤ (2 * ‖x - at_vec‖) * 2 := mul_le_mul (unpack_diff_le i).1 (unpack_norm_le_two hx_b j).1 (norm_nonneg _) (by positivity)
        _ = 4 * ‖x - at_vec‖ := by ring
    have ht2 : ‖unpackZ at_vec i * starRingEnd ℂ (unpackZ x j - unpackZ at_vec j)‖ ≤ 4 * ‖x - at_vec‖ := by
      rw [norm_mul, RCLike.norm_conj]
      calc ‖unpackZ at_vec i‖ * ‖unpackZ x j - unpackZ at_vec j‖
          ≤ 2 * (2 * ‖x - at_vec‖) := mul_le_mul (unpack_norm_le_two hat_b i).1 (unpack_diff_le j).1 (norm_nonneg _) (by norm_num)
        _ = 4 * ‖x - at_vec‖ := by ring
    have ht3 : ‖(unpackW x i - unpackW at_vec i) * starRingEnd ℂ (unpackW x j)‖ ≤ 4 * ‖x - at_vec‖ := by
      rw [norm_mul, RCLike.norm_conj]
      calc ‖unpackW x i - unpackW at_vec i‖ * ‖unpackW x j‖
          ≤ (2 * ‖x - at_vec‖) * 2 := mul_le_mul (unpack_diff_le i).2 (unpack_norm_le_two hx_b j).2 (norm_nonneg _) (by positivity)
        _ = 4 * ‖x - at_vec‖ := by ring
    have ht4 : ‖unpackW at_vec i * starRingEnd ℂ (unpackW x j - unpackW at_vec j)‖ ≤ 4 * ‖x - at_vec‖ := by
      rw [norm_mul, RCLike.norm_conj]
      calc ‖unpackW at_vec i‖ * ‖unpackW x j - unpackW at_vec j‖
          ≤ 2 * (2 * ‖x - at_vec‖) := mul_le_mul (unpack_norm_le_two hat_b i).2 (unpack_diff_le j).2 (norm_nonneg _) (by norm_num)
        _ = 4 * ‖x - at_vec‖ := by ring
    calc ‖_‖ ≤ ‖(unpackZ x i - unpackZ at_vec i) * starRingEnd ℂ (unpackZ x j) +
                unpackZ at_vec i * starRingEnd ℂ (unpackZ x j - unpackZ at_vec j)‖ +
              ‖(unpackW x i - unpackW at_vec i) * starRingEnd ℂ (unpackW x j) +
                unpackW at_vec i * starRingEnd ℂ (unpackW x j - unpackW at_vec j)‖ := norm_add_le _ _
      _ ≤ (4 * ‖x - at_vec‖ + 4 * ‖x - at_vec‖) + (4 * ‖x - at_vec‖ + 4 * ‖x - at_vec‖) :=
          add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ((norm_add_le _ _).trans (add_le_add ht3 ht4))
      _ = 16 * ‖x - at_vec‖ := by ring
  have hdiff5 : ‖al ^ 5 - alt ^ 5‖ ≤ 20480 * ‖al - alt‖ := by
    have hfac : al ^ 5 - alt ^ 5 = (al - alt) * (al ^ 4 + al ^ 3 * alt + al ^ 2 * alt ^ 2 + al * alt ^ 3 + alt ^ 4) := by ring
    rw [hfac, norm_mul]
    have hsum4 : ‖al ^ 4 + al ^ 3 * alt + al ^ 2 * alt ^ 2 + al * alt ^ 3 + alt ^ 4‖ ≤ 20480 := by
      have hp : ∀ a b : ℕ, a + b = 4 → ‖al ^ a * alt ^ b‖ ≤ 4096 := fun a b hab => by
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖al‖ ^ a * ‖alt‖ ^ b ≤ (8 : ℝ) ^ a * (8 : ℝ) ^ b :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hal_norm a) (pow_le_pow_left₀ (norm_nonneg _) halt_norm b) (by positivity) (by positivity)
          _ = (8 : ℝ) ^ (a + b) := (pow_add 8 a b).symm
          _ = 4096 := by rw [hab]; norm_num
      have h40 : ‖al ^ 4‖ ≤ 4096 := by simpa using hp 4 0 rfl
      have h31 : ‖al ^ 3 * alt‖ ≤ 4096 := by simpa using hp 3 1 rfl
      have h22 : ‖al ^ 2 * alt ^ 2‖ ≤ 4096 := hp 2 2 rfl
      have h13 : ‖al * alt ^ 3‖ ≤ 4096 := by simpa using hp 1 3 rfl
      have h04 : ‖alt ^ 4‖ ≤ 4096 := by simpa using hp 0 4 rfl
      calc ‖al ^ 4 + al ^ 3 * alt + al ^ 2 * alt ^ 2 + al * alt ^ 3 + alt ^ 4‖
          ≤ ‖al ^ 4 + al ^ 3 * alt + al ^ 2 * alt ^ 2 + al * alt ^ 3‖ + ‖alt ^ 4‖ := norm_add_le _ _
        _ ≤ ‖al ^ 4 + al ^ 3 * alt + al ^ 2 * alt ^ 2‖ + ‖al * alt ^ 3‖ + ‖alt ^ 4‖ := by linarith [norm_add_le (al ^ 4 + al ^ 3 * alt + al ^ 2 * alt ^ 2) (al * alt ^ 3)]
        _ ≤ ‖al ^ 4 + al ^ 3 * alt‖ + ‖al ^ 2 * alt ^ 2‖ + ‖al * alt ^ 3‖ + ‖alt ^ 4‖ := by linarith [norm_add_le (al ^ 4 + al ^ 3 * alt) (al ^ 2 * alt ^ 2)]
        _ ≤ ‖al ^ 4‖ + ‖al ^ 3 * alt‖ + ‖al ^ 2 * alt ^ 2‖ + ‖al * alt ^ 3‖ + ‖alt ^ 4‖ := by linarith [norm_add_le (al ^ 4) (al ^ 3 * alt)]
        _ ≤ 20480 := by linarith
    calc ‖al - alt‖ * ‖al ^ 4 + al ^ 3 * alt + al ^ 2 * alt ^ 2 + al * alt ^ 3 + alt ^ 4‖
        ≤ ‖al - alt‖ * 20480 := mul_le_mul_of_nonneg_left hsum4 (norm_nonneg _)
      _ = 20480 * ‖al - alt‖ := by ring
  have hre_diff : |(al ^ 5).re - (alt ^ 5).re| ≤ 1 / 4 := by
    calc |(al ^ 5).re - (alt ^ 5).re| = |(al ^ 5 - alt ^ 5).re| := by simp
      _ ≤ ‖al ^ 5 - alt ^ 5‖ := Complex.abs_re_le_norm _
      _ ≤ 20480 * ‖al - alt‖ := hdiff5
      _ ≤ 20480 * (16 * ‖x - at_vec‖) := mul_le_mul_of_nonneg_left hdiff_al (by norm_num)
      _ ≤ 20480 * (16 * (2 * (10 : ℝ) ^ (-10 : ℤ))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx_at (by norm_num)) (by norm_num)
      _ ≤ 1 / 4 := by norm_num
  have hat_le := alpha5_at_vec_le i j hij
  have hre_le := (abs_le.mp hre_diff).2
  linarith

private lemma H1_proof : OMA.R_fewest_points_spherical_8_design_s3_R1.H1 := by
  obtain ⟨x, hx_a, hx_zero⟩ :=
    banach_fixed_point_70 a_vec_bound a_at_diff A_mat_norm F_a_vec_bound J_mat_approx JA_inv_bound
  have hdes : DesignEqs (unpackZ x) (unpackW x) := designEqs_of_F_zero hx_zero
  refine ⟨orbitPoint (unpackZ x) (unpackW x), ?_, ?_, ?_⟩
  · exact orbitPoint_injective hdes.unit (fun i j hij => re_alpha5_lt_one_of_approx hx_a i j hij)
  · intro i
    exact orbitPoint_norm_eq_one hdes.unit i
  · exact energy_of_designEqs hdes

end OMA.P_fewest_points_spherical_8_design_s3_R1_H1

theorem OMA.solution : OMA.R_fewest_points_spherical_8_design_s3_R1.H1 :=
  OMA.P_fewest_points_spherical_8_design_s3_R1_H1.H1_proof
