import OMAStatements.S_mo_263432_c2
import Mathlib

namespace OMA.P_mo_263432_c2

open OMA.S_mo_263432_c2 Metric Set
open scoped ENNReal RealInnerProductSpace

/-- Growth lemma: a direction of perturbation of the unit disc that stays inside `C`. -/
lemma grow {C : Set Plane} (hcl : IsClosed C) (hcv : Convex ℝ C) (hB : ∀ u : Plane, ‖u‖ ≤ 1 → u ∈ C)
    (H : Plane →L[ℝ] Plane) (z : Plane) (K δ : ℝ) (hK : 0 ≤ K) (hδ : 0 < δ)
    (h : ∀ u : Plane, ‖u‖ = 1 → ∃ p ∈ C, 1 ≤ ⟪p, u⟫ ∧ ⟪H u, u⟫ + ⟪z, u⟫ ≤ K * (⟪p, u⟫ - 1) - δ) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e ≤ e0 → ∀ v : Plane, ‖v‖ ≤ 1 → v + e • (H v + z) ∈ C := by
  set M := ‖ContinuousLinearMap.adjoint H‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  refine ⟨min (1 / (K + 1)) (δ / (M ^ 2 + 1)), by positivity, fun e he hee v hv => ?_⟩
  have he1 : e * K ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (hee.trans (min_le_left _ _)); nlinarith
  have he2 : e * M ^ 2 ≤ δ := by
    have := (le_div_iff₀ (by positivity)).1 (hee.trans (min_le_right _ _)); nlinarith
  by_contra hw
  obtain ⟨f, s, hfs, hsw⟩ := geometric_hahn_banach_closed_point hcv hcl hw
  set n := (InnerProductSpace.toDual ℝ Plane).symm f with hn
  have hf : ∀ x, f x = ⟪x, n⟫ := fun x => by
    rw [real_inner_comm, hn, InnerProductSpace.toDual_symm_apply]
  have hn0 : n ≠ 0 := by
    intro h0
    have h1 := hfs 0 (hB 0 (by simp))
    rw [hf, h0, inner_zero_right] at h1 hsw
    linarith
  have hnn : 0 < ‖n‖ := norm_pos_iff.2 hn0
  set u := ‖n‖⁻¹ • n with hu
  have hu1 : ‖u‖ = 1 := by rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnn.ne']
  obtain ⟨p, hp, hp1, hp2⟩ := h u hu1
  have hlt : ⟪p, u⟫ < ⟪v + e • (H v + z), u⟫ := by
    rw [hu, inner_smul_right, inner_smul_right, ← hf, ← hf]
    exact mul_lt_mul_of_pos_left ((hfs p hp).trans hsw) (inv_pos.2 hnn)
  set g := ContinuousLinearMap.adjoint H u with hg
  have h1 : ⟪v + e • (H v + z), u⟫ = ⟪v, u + e • g⟫ + e * ⟪z, u⟫ := by
    have h0 : ⟪v, g⟫ = ⟪H v, u⟫ := by rw [hg, ContinuousLinearMap.adjoint_inner_right]
    rw [inner_add_left, inner_smul_left, inner_add_left, inner_add_right,
      inner_smul_right v g e, h0]
    simp only [conj_trivial]; ring
  have hgn : ‖g‖ ≤ M := by
    have := (ContinuousLinearMap.adjoint H).le_opNorm u; rwa [hu1, mul_one] at this
  have hug : ⟪u, g⟫ = ⟪H u, u⟫ := by rw [hg, ContinuousLinearMap.adjoint_inner_right]
  have h2 : ‖u + e • g‖ ≤ 1 + e * ⟪H u, u⟫ + e ^ 2 * M ^ 2 / 2 := by
    have hq : ‖u + e • g‖ ^ 2 = 1 + 2 * (e * ⟪H u, u⟫) + e ^ 2 * ‖g‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, hug, hu1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hgn2 : ‖g‖ ^ 2 ≤ M ^ 2 := by gcongr
    have : e ^ 2 * ‖g‖ ^ 2 ≤ e ^ 2 * M ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖u + e • g‖ - 1)]
  have h3 : ⟪v, u + e • g⟫ ≤ ‖u + e • g‖ := by
    refine (real_inner_le_norm _ _).trans ?_
    nlinarith [norm_nonneg (u + e • g)]
  nlinarith [mul_le_mul_of_nonneg_left hp2 he.le,
    mul_le_mul_of_nonneg_right he1 (sub_nonneg.2 hp1), mul_le_mul_of_nonneg_left he2 he.le]

/-- The operators used for the perturbations: `u ↦ -k u + m ⟪x, u⟫ y`. -/
noncomputable def HH (k m : ℝ) (x y : Plane) : Plane →L[ℝ] Plane :=
  (-k) • ContinuousLinearMap.id ℝ Plane + m • (innerSL ℝ x).smulRight y

lemma HH_apply (k m : ℝ) (x y u : Plane) : HH k m x y u = (-k) • u + (m * ⟪x, u⟫) • y := by
  simp [HH, smul_smul]

lemma HH_inner (k m : ℝ) (x y u : Plane) :
    ⟪HH k m x y u, u⟫ = -k * ‖u‖ ^ 2 + m * ⟪x, u⟫ * ⟪y, u⟫ := by
  rw [HH_apply, inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp

/-- `1 + e H`. -/
noncomputable def AA (e k m : ℝ) (x y : Plane) : Plane →L[ℝ] Plane :=
  ContinuousLinearMap.id ℝ Plane + e • HH k m x y

lemma AA_apply (e k m : ℝ) (x y u : Plane) : AA e k m x y u = u + e • HH k m x y u := by
  simp [AA]

lemma inner2 (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma normsq2 (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner2]; ring

lemma det_AA (e k m : ℝ) (x y : Plane) : LinearMap.det (AA e k m x y : Plane →ₗ[ℝ] Plane) =
    (1 - e * k) ^ 2 + (1 - e * k) * (e * (m * ⟪x, y⟫)) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, AA_apply, HH_apply, inner2]
  ring

/-- The unit disc is an ellipse of maximal area in `C`. -/
structure Pos (C : Set Plane) : Prop where
  cpt : IsCompact C
  cvx : Convex ℝ C
  ball : ∀ u : Plane, ‖u‖ ≤ 1 → u ∈ C
  maxl : ∀ (A : Plane →L[ℝ] Plane) (c : Plane), (∀ u : Plane, ‖u‖ ≤ 1 → A u + c ∈ C) →
    |LinearMap.det (A : Plane →ₗ[ℝ] Plane)| ≤ 1

lemma Pos.cert {C : Set Plane} (hC : Pos C) (k m : ℝ) (x y z : Plane) (K δ : ℝ) (hK : 0 ≤ K)
    (hδ : 0 < δ) (hpos : 2 * k < m * ⟪x, y⟫)
    (h : ∀ u : Plane, ‖u‖ = 1 → ∃ p ∈ C, 1 ≤ ⟪p, u⟫ ∧
      -k + m * ⟪x, u⟫ * ⟪y, u⟫ + ⟪z, u⟫ ≤ K * (⟪p, u⟫ - 1) - δ) : False := by
  obtain ⟨e0, he0, h0⟩ := grow hC.cpt.isClosed hC.cvx hC.ball (HH k m x y) z K δ hK hδ (by
    intro u hu
    obtain ⟨p, hp, h1, h2⟩ := h u hu
    refine ⟨p, hp, h1, ?_⟩
    rw [HH_inner, hu]; simpa using h2)
  set τ := m * ⟪x, y⟫ - 2 * k with hτ
  set Q := k ^ 2 - k * (m * ⟪x, y⟫) with hQ
  have hτ0 : 0 < τ := by linarith
  set e := min e0 (τ / (2 * (|Q| + 1))) with he
  have hepos : 0 < e := by positivity
  have h1 := hC.maxl (AA e k m x y) (e • z) (by
    intro u hu
    have := h0 e hepos (min_le_left _ _) u hu
    rwa [smul_add, ← add_assoc, ← AA_apply] at this)
  rw [det_AA] at h1
  have h2 := (abs_le.1 h1).2
  have h3 : e * (2 * (|Q| + 1)) ≤ τ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h4 : (1 - e * k) ^ 2 + (1 - e * k) * (e * (m * ⟪x, y⟫)) = 1 + e * (τ + e * Q) := by
    rw [hτ, hQ]; ring
  have h5 : 0 < τ + e * Q := by nlinarith [neg_abs_le Q, abs_nonneg Q]
  nlinarith [mul_pos hepos h5]

lemma Pos.norm_le {C : Set Plane} (hC : Pos C) {x : Plane} (hx : x ∈ C) : ‖x‖ ≤ 2 := by
  by_contra hlt
  push Not at hlt
  set r := ‖x‖ with hr
  set δ := (r ^ 2 - 2 * r) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; nlinarith
  refine hC.cert (r + δ) 1 x x ((r - 1) • x) (2 * r) δ (by positivity) hδ0 ?_ ?_
  · rw [real_inner_self_eq_norm_sq, ← hr]; nlinarith
  · intro u hu
    have hab : |⟪x, u⟫| ≤ r := by simpa [hu] using abs_real_inner_le_norm x u
    have ⟨ha1, ha2⟩ := abs_le.1 hab
    rw [inner_smul_left]
    simp only [conj_trivial]
    rcases le_total ⟪x, u⟫ 1 with h | h
    · refine ⟨u, hC.ball u hu.le, ?_, ?_⟩
      · rw [real_inner_self_eq_norm_sq, hu]; norm_num
      · rw [real_inner_self_eq_norm_sq, hu]
        nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ r + ⟪x, u⟫)]
    · refine ⟨x, hx, h, ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ r - ⟪x, u⟫)]

/-- The estimate for the pair perturbation. -/
lemma pair_est {C : Set Plane} (hC : Pos C) {x y : Plane} (hx : x ∈ C) (hy : y ∈ C) (δ : ℝ)
    {u : Plane} (hu : ‖u‖ = 1) : ∃ p ∈ C, 1 ≤ ⟪p, u⟫ ∧
      -(1 + δ) + (-1) * ⟪x, u⟫ * ⟪y, u⟫ + ⟪x + y, u⟫ ≤ 3 * (⟪p, u⟫ - 1) - δ := by
  have hab : |⟪x, u⟫| ≤ 2 := by
    simpa [hu] using (abs_real_inner_le_norm x u).trans (by rw [hu, mul_one]; exact hC.norm_le hx)
  have hbb : |⟪y, u⟫| ≤ 2 := by
    simpa [hu] using (abs_real_inner_le_norm y u).trans (by rw [hu, mul_one]; exact hC.norm_le hy)
  have ⟨ha1, ha2⟩ := abs_le.1 hab
  have ⟨hb1, hb2⟩ := abs_le.1 hbb
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  rw [inner_add_left]
  rcases le_total ⟪x, u⟫ 1 with h | h <;> rcases le_total ⟪y, u⟫ 1 with h' | h'
  · refine ⟨u, hC.ball u hu.le, huu.ge, ?_⟩
    rw [huu]; nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  · refine ⟨y, hy, h', ?_⟩
    nlinarith [mul_nonneg (by linarith : 0 ≤ ⟪x, u⟫ + 2) (sub_nonneg.2 h')]
  · refine ⟨x, hx, h, ?_⟩
    nlinarith [mul_nonneg (by linarith : 0 ≤ ⟪y, u⟫ + 2) (sub_nonneg.2 h)]
  · refine ⟨u, hC.ball u hu.le, huu.ge, ?_⟩
    rw [huu]; nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]

lemma Pos.inner_ge {C : Set Plane} (hC : Pos C) {x y : Plane} (hx : x ∈ C) (hy : y ∈ C) :
    -2 ≤ ⟪x, y⟫ := by
  by_contra hlt
  push Not at hlt
  set δ := (-2 - ⟪x, y⟫) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  exact hC.cert (1 + δ) (-1) x y (x + y) 3 δ (by norm_num) hδ0 (by linarith)
    (fun u hu => pair_est hC hx hy δ hu)

lemma Pos.dist_sq {C : Set Plane} (hC : Pos C) {x y : Plane} (hx : x ∈ C) (hy : y ∈ C) :
    ‖x - y‖ ^ 2 ≤ 12 := by
  rw [norm_sub_sq_real]
  nlinarith [hC.norm_le hx, hC.norm_le hy, hC.inner_ge hx hy, norm_nonneg x, norm_nonneg y]

/-! ### Pairs at the extreme distance -/

lemma gram (x y p q : Plane) : ⟪p, q⟫ * (‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2) =
    ⟪p, x⟫ * ⟪q, x⟫ * ‖y‖ ^ 2 - (⟪p, x⟫ * ⟪q, y⟫ + ⟪p, y⟫ * ⟪q, x⟫) * ⟪x, y⟫ +
      ⟪p, y⟫ * ⟪q, y⟫ * ‖x‖ ^ 2 := by
  simp only [normsq2, inner2]; ring

lemma Pos.extreme {C : Set Plane} (hC : Pos C) {x y : Plane} (hx : x ∈ C) (hy : y ∈ C)
    (h : ‖x - y‖ ^ 2 = 12) : ‖x‖ ^ 2 = 4 ∧ ‖y‖ ^ 2 = 4 ∧ ⟪x, y⟫ = -2 := by
  rw [norm_sub_sq_real] at h
  have h1 : ‖x‖ ^ 2 ≤ 4 := by nlinarith [hC.norm_le hx, norm_nonneg x]
  have h2 : ‖y‖ ^ 2 ≤ 4 := by nlinarith [hC.norm_le hy, norm_nonneg y]
  have h3 := hC.inner_ge hx hy
  refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma eq_zero_of_inner {x y w : Plane} (hx : ‖x‖ ^ 2 = 4) (hy : ‖y‖ ^ 2 = 4) (hxy : ⟪x, y⟫ = -2)
    (h1 : ⟪w, x⟫ = 0) (h2 : ⟪w, y⟫ = 0) : w = 0 := by
  have := gram x y w w
  rw [hx, hy, hxy, h1, h2, real_inner_self_eq_norm_sq] at this
  have h3 : ‖w‖ ^ 2 = 0 := by linarith
  simpa using h3

lemma Pos.triangle {C : Set Plane} (hC : Pos C) {x y : Plane} (hx : x ∈ C) (hy : y ∈ C)
    (h : ‖x - y‖ ^ 2 = 12) (hz : -(x + y) ∈ C) : IsTriangle C := by
  obtain ⟨hx4, hy4, hxy⟩ := hC.extreme hx hy h
  have hyx : ⟪y, x⟫ = -2 := by rw [real_inner_comm]; exact hxy
  have hxx : ⟪x, x⟫ = 4 := by rw [real_inner_self_eq_norm_sq, hx4]
  have hyy : ⟪y, y⟫ = 4 := by rw [real_inner_self_eq_norm_sq, hy4]
  have hEq : C = convexHull ℝ (Set.range ![x, y, -(x + y)]) := by
    apply Set.Subset.antisymm
    · intro p hp
      have a1 := hC.inner_ge hp hx
      have a2 := hC.inner_ge hp hy
      have a3 := hC.inner_ge hp hz
      rw [inner_neg_right, inner_add_right] at a3
      have hsum : p = ((2 + ⟪p, x⟫) / 6) • x + ((2 + ⟪p, y⟫) / 6) • y +
          ((2 - ⟪p, x⟫ - ⟪p, y⟫) / 6) • (-(x + y)) := by
        rw [← sub_eq_zero]
        apply eq_zero_of_inner hx4 hy4 hxy
        · simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_neg_left, hxx, hyx,
            conj_trivial]; ring
        · simp only [inner_sub_left, inner_add_left, inner_smul_left, inner_neg_left, hyy, hxy,
            conj_trivial]; ring
      have hv := convex_convexHull ℝ (Set.range ![x, y, -(x + y)])
      have m1 : x ∈ convexHull ℝ (Set.range ![x, y, -(x + y)]) := subset_convexHull _ _ ⟨0, rfl⟩
      have m2 : y ∈ convexHull ℝ (Set.range ![x, y, -(x + y)]) := subset_convexHull _ _ ⟨1, rfl⟩
      have m3 : -(x + y) ∈ convexHull ℝ (Set.range ![x, y, -(x + y)]) :=
        subset_convexHull _ _ ⟨2, rfl⟩
      rw [hsum]
      have := hv.sum_mem (t := Finset.univ) (w := ![(2 + ⟪p, x⟫) / 6, (2 + ⟪p, y⟫) / 6,
        (2 - ⟪p, x⟫ - ⟪p, y⟫) / 6]) (z := ![x, y, -(x + y)])
        (by intro i _; fin_cases i <;> simp <;> linarith)
        (by simp [Fin.sum_univ_three]; ring)
        (by intro i _; fin_cases i <;> assumption)
      simpa only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] using this
    · apply convexHull_min _ hC.cvx
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> assumption
  refine ⟨_, ?_, hEq⟩
  have hint : (interior (convexHull ℝ (Set.range ![x, y, -(x + y)]))).Nonempty := by
    rw [← hEq]
    refine ⟨0, mem_interior.2 ⟨Metric.ball 0 1, fun u hu => hC.ball u ?_, isOpen_ball, by simp⟩⟩
    exact (mem_ball_zero_iff.1 hu).le
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top] at hint
  rw [affineIndependent_iff_finrank_vectorSpan_eq (n := 2) ℝ _ (by simp),
    ← direction_affineSpan, hint, AffineSubspace.direction_top, finrank_top]
  simp

lemma alg4 {a b c d : ℝ} (p1 : 2 ≤ a + b) (p2 : a ^ 2 + a * b + b ^ 2 = 12) (q1 : 2 ≤ c + d)
    (q2 : c ^ 2 + c * d + d ^ 2 = 12) (g : 4 * a * c + 2 * a * d + 2 * b * c + 4 * b * d = -24) :
    (a - c) * (b - d) = -36 := by
  have h1 : (a - b) ^ 2 = 48 - 3 * (a + b) ^ 2 := by linarith
  have h2 : (c - d) ^ 2 = 48 - 3 * (c + d) ^ 2 := by linarith
  have h3 : (a - b) * (c - d) = -24 - 3 * ((a + b) * (c + d)) := by linarith
  have h4 : ((a - b) * (c - d)) ^ 2 = (a - b) ^ 2 * (c - d) ^ 2 := mul_pow _ _ _
  rw [h1, h2, h3] at h4
  have h5 : (a + b) ^ 2 + (a + b) * (c + d) + (c + d) ^ 2 = 12 := by linarith
  have h6 : a + b = 2 := by nlinarith
  have h7 : c + d = 2 := by nlinarith
  rw [h6] at h1
  rw [h7] at h2
  rw [h6, h7] at h3
  have hb : b = 2 - a := by linarith
  have hd : d = 2 - c := by linarith
  subst hb hd
  linarith

lemma Pos.pair_unique {C : Set Plane} (hC : Pos C) {x y : Plane} (hx : x ∈ C) (hy : y ∈ C)
    (h : ‖x - y‖ ^ 2 = 12) (hz : -(x + y) ∉ C) {p q : Plane} (hp : p ∈ C) (hq : q ∈ C)
    (hpq : ‖p - q‖ ^ 2 = 12) : ⟪x, p - q⟫ * ⟪y, p - q⟫ = -36 := by
  obtain ⟨hx4, hy4, hxy⟩ := hC.extreme hx hy h
  obtain ⟨hp4, hq4, hpq2⟩ := hC.extreme hp hq hpq
  have key : ∀ p ∈ C, ‖p‖ ^ 2 = 4 → 2 ≤ ⟪p, x⟫ + ⟪p, y⟫ ∧
      ⟪p, x⟫ ^ 2 + ⟪p, x⟫ * ⟪p, y⟫ + ⟪p, y⟫ ^ 2 = 12 := by
    intro p hp hp4
    have g := gram x y p p
    rw [hx4, hy4, hxy, real_inner_self_eq_norm_sq, hp4] at g
    have a1 := hC.inner_ge hp hx
    have a2 := hC.inner_ge hp hy
    refine ⟨?_, by linarith⟩
    by_contra hlt
    push Not at hlt
    have e1 : (⟪p, x⟫ + 2) * (4 - ⟪p, x⟫) = 0 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ ⟪p, x⟫ + 2) (by linarith : 0 ≤ 4 - ⟪p, x⟫),
        mul_nonneg (by linarith : 0 ≤ ⟪p, y⟫ + 2) (by linarith : 0 ≤ 4 - ⟪p, y⟫),
        mul_nonneg (by linarith : 0 ≤ 2 - ⟪p, x⟫ - ⟪p, y⟫)
          (by linarith : 0 ≤ 4 + ⟪p, x⟫ + ⟪p, y⟫)]
    have e2 : (⟪p, y⟫ + 2) * (4 - ⟪p, y⟫) = 0 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ ⟪p, x⟫ + 2) (by linarith : 0 ≤ 4 - ⟪p, x⟫),
        mul_nonneg (by linarith : 0 ≤ ⟪p, y⟫ + 2) (by linarith : 0 ≤ 4 - ⟪p, y⟫),
        mul_nonneg (by linarith : 0 ≤ 2 - ⟪p, x⟫ - ⟪p, y⟫)
          (by linarith : 0 ≤ 4 + ⟪p, x⟫ + ⟪p, y⟫)]
    have f1 : ⟪p, x⟫ = -2 := by
      rcases mul_eq_zero.1 e1 with h | h <;> linarith
    have f2 : ⟪p, y⟫ = -2 := by
      rcases mul_eq_zero.1 e2 with h | h <;> linarith
    apply hz
    have : p + (x + y) = 0 := by
      apply eq_zero_of_inner hx4 hy4 hxy
      · rw [inner_add_left, inner_add_left, f1, real_inner_self_eq_norm_sq, hx4, real_inner_comm,
          hxy]; norm_num
      · rw [inner_add_left, inner_add_left, f2, real_inner_self_eq_norm_sq, hy4, hxy]; norm_num
    rwa [← eq_neg_of_add_eq_zero_left this]
  obtain ⟨p1, p2⟩ := key p hp hp4
  obtain ⟨q1, q2⟩ := key q hq hq4
  have g := gram x y p q
  rw [hx4, hy4, hxy, hpq2] at g
  rw [inner_sub_right, inner_sub_right, real_inner_comm p x, real_inner_comm q x,
    real_inner_comm p y, real_inner_comm q y]
  generalize ⟪p, x⟫ = a at *
  generalize ⟪p, y⟫ = b at *
  generalize ⟪q, x⟫ = c at *
  generalize ⟪q, y⟫ = d at *
  exact alg4 p1 p2 q1 q2 (by linarith)

/-- The new length of a chord `d`, measured in the ellipse `1 + e H`. -/
lemma chord_est (H : Plane →L[ℝ] Plane) {M κ N e : ℝ} (hM : M = ‖H‖) (hM0 : 0 ≤ M) (hκ0 : 0 < κ)
    (hN : N = 128 * M ^ 2 + 32 * M + 2 * κ) (hepos : 0 < e) (e2 : e * N ≤ κ) {d w : Plane}
    (hw : w + e • H w = d) (hwd : ‖w‖ ≤ 2 * ‖d‖) (hd : ‖d‖ ^ 2 ≤ 12)
    (hk : κ ≤ 12 - ‖d‖ ^ 2 ∨ κ ≤ ⟪H d, d⟫) : ‖w‖ ^ 2 ≤ 12 - e * κ := by
  have hop : ∀ v, ‖H v‖ ≤ M * ‖v‖ := fun v => hM ▸ H.le_opNorm v
  have hd4 : ‖d‖ ≤ 4 := by nlinarith [norm_nonneg d]
  have hw8 : ‖w‖ ≤ 8 := by linarith
  have hHw : ‖H w‖ ≤ M * 8 := (hop w).trans (by gcongr)
  have hHHw : ‖H (H w)‖ ≤ M * (M * 8) := (hop _).trans (by gcongr)
  have hw' : w = d - e • H w := by rw [← hw]; abel
  have i1 : ⟪d, H w⟫ = ⟪H d, d⟫ - e * ⟪d, H (H w)⟫ := by
    have : H w = H d - e • H (H w) := by
      conv_lhs => rw [hw']
      rw [map_sub, map_smul]
    conv_lhs => rw [this]
    rw [inner_sub_right, inner_smul_right, real_inner_comm]
  have i2 : ‖w‖ ^ 2 = ‖d‖ ^ 2 - 2 * e * ⟪H d, d⟫ + 2 * e ^ 2 * ⟪d, H (H w)⟫ +
      e ^ 2 * ‖H w‖ ^ 2 := by
    conv_lhs => rw [hw']
    rw [norm_sub_sq_real, inner_smul_right, i1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have i3 : ⟪d, H (H w)⟫ ≤ 32 * M ^ 2 := by
    calc _ ≤ ‖d‖ * ‖H (H w)‖ := real_inner_le_norm _ _
      _ ≤ 4 * (M * (M * 8)) := by gcongr
      _ = _ := by ring
  have i4 : ‖H w‖ ^ 2 ≤ 64 * M ^ 2 := by
    calc _ ≤ (M * 8) ^ 2 := by gcongr
      _ = _ := by ring
  have i5 : -(16 * M) ≤ ⟪H d, d⟫ := by
    have : |⟪H d, d⟫| ≤ 16 * M := by
      calc _ ≤ ‖H d‖ * ‖d‖ := abs_real_inner_le_norm _ _
        _ ≤ (M * 4) * 4 := by gcongr; exact (hop d).trans (by gcongr)
        _ = _ := by ring
    exact (abs_le.1 this).1
  have i6 : ‖w‖ ^ 2 ≤ ‖d‖ ^ 2 - 2 * e * ⟪H d, d⟫ + e * (e * (128 * M ^ 2)) := by
    rw [i2]
    nlinarith [mul_le_mul_of_nonneg_left i3 (sq_nonneg e), mul_le_mul_of_nonneg_left i4 (sq_nonneg e)]
  have i7 : e * (128 * M ^ 2) ≤ κ := by
    refine le_trans ?_ e2
    gcongr
    rw [hN]; nlinarith
  have i8 := mul_le_mul_of_nonneg_left i7 hepos.le
  rcases hk with h1 | h1
  · have i9 := mul_le_mul_of_nonneg_left i5 hepos.le
    have i10 : e * (32 * M) + 2 * (e * κ) ≤ κ := by
      refine le_trans ?_ e2
      rw [hN]; nlinarith [mul_nonneg hepos.le (sq_nonneg M)]
    nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h1 hepos.le]

/-- If the third vertex is missing, some ellipse in `C` gives a smaller diameter. -/
lemma Pos.improve {C : Set Plane} (hC : Pos C) {x y : Plane} (hx : x ∈ C) (hy : y ∈ C)
    (h : ‖x - y‖ ^ 2 = 12) (hz : -(x + y) ∉ C) :
    ∃ (A : Plane →L[ℝ] Plane) (c : Plane) (s : ℝ), 0 < s ∧ Function.Injective A ∧
      (∀ u : Plane, ‖u‖ ≤ 1 → A u + c ∈ C) ∧
      ∀ p ∈ C, ∀ q ∈ C, ∀ w, A w = p - q → ‖w‖ ^ 2 ≤ 12 - s := by
  set H := HH (3 / 2) (-1) x y with hH
  obtain ⟨e0, he0, h0⟩ := grow hC.cpt.isClosed hC.cvx hC.ball H (x + y) 3 (1 / 2) (by norm_num)
    (by norm_num) (by
      intro u hu
      obtain ⟨p, hp, h1, h2⟩ := pair_est hC hx hy (1 / 2) hu
      refine ⟨p, hp, h1, ?_⟩
      rw [hH, HH_inner, hu]
      norm_num at h2 ⊢
      exact h2)
  have hcont : Continuous fun z : Plane × Plane =>
      max (12 - ‖z.1 - z.2‖ ^ 2) ⟪H (z.1 - z.2), z.1 - z.2⟫ := by fun_prop
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmin⟩ := (hC.cpt.prod hC.cpt).exists_isMinOn ⟨(x, y), hx, hy⟩
    hcont.continuousOn
  set κ := max (12 - ‖a - b‖ ^ 2) ⟪H (a - b), a - b⟫ with hκ
  have hκ0 : 0 < κ := by
    rcases (hC.dist_sq ha hb).lt_or_eq with h1 | h1
    · exact lt_max_of_lt_left (by linarith)
    · apply lt_max_of_lt_right
      rw [hH, HH_inner, h1, mul_assoc, hC.pair_unique hx hy h hz ha hb h1]; norm_num
  set M := ‖H‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  set N := 128 * M ^ 2 + 32 * M + 2 * κ with hN
  have hN0 : 0 < N := by positivity
  set e := min e0 (min (1 / (2 * (M + 1))) (κ / N)) with he
  have hepos : 0 < e := by positivity
  have e1 : e * M ≤ 1 / 2 := by
    have : e * (2 * (M + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1
      ((min_le_right _ _).trans (min_le_left _ _))
    nlinarith
  have e2 : e * N ≤ κ := (le_div_iff₀ hN0).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hhalf : ∀ w : Plane, ‖w‖ ≤ 2 * ‖w + e • H w‖ := by
    intro w
    have h1 : ‖e • H w‖ ≤ ‖w‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hepos]
      calc e * ‖H w‖ ≤ e * (M * ‖w‖) := by gcongr; exact H.le_opNorm w
        _ = (e * M) * ‖w‖ := by ring
        _ ≤ 1 / 2 * ‖w‖ := by gcongr
        _ = _ := by ring
    have h2 := norm_sub_norm_le w (-(e • H w))
    rw [sub_neg_eq_add, norm_neg] at h2
    linarith
  refine ⟨AA e (3 / 2) (-1) x y, e • (x + y), e * κ, by positivity, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro w hw
    have := hhalf w
    rw [AA_apply] at hw
    rw [hw, norm_zero, mul_zero] at this
    simpa using this
  · intro u hu
    have := h0 e hepos (min_le_left _ _) u hu
    rwa [smul_add, ← add_assoc, hH, ← AA_apply] at this
  · intro p hp q hq w hw
    rw [AA_apply, ← hH] at hw
    have hk : κ ≤ max (12 - ‖p - q‖ ^ 2) ⟪H (p - q), p - q⟫ := isMinOn_iff.1 hmin (p, q) ⟨hp, hq⟩
    have hwd := hhalf w
    rw [hw] at hwd
    exact chord_est H hM hM0 hκ0 hN hepos e2 hw hwd (hC.dist_sq hp hq) (le_max_iff.1 hk)

/-! ### From ellipses in `C` to affine images of `C` -/

lemma reduce {C : Set Plane} (A : Plane →L[ℝ] Plane) (c : Plane) (D : ℝ)
    (hA : Function.Injective A) (hC : ∀ u : Plane, ‖u‖ ≤ 1 → A u + c ∈ C)
    (hD : ∀ p ∈ C, ∀ q ∈ C, ∀ w, A w = p - q → ‖w‖ ≤ D) :
    ∃ T : Plane ≃ᵃ[ℝ] Plane, ContainsUnitDiameterDisc (T '' C) ∧
      ediam (T '' C) ≤ ENNReal.ofReal (D / 2) := by
  have hinj : Function.Injective (((2 : ℝ) • A : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane) := by
    intro u v huv
    apply hA
    simpa using huv
  let S : Plane ≃ᵃ[ℝ] Plane := (LinearEquiv.ofInjectiveEndo _ hinj).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ Plane c)
  have hS : ∀ u, S u = A ((2 : ℝ) • u) + c := by
    intro u
    simp [S, add_comm]
  refine ⟨S.symm, ⟨0, ?_⟩, ?_⟩
  · intro u hu
    refine ⟨S u, ?_, S.symm_apply_apply u⟩
    rw [hS]
    apply hC
    rw [mem_closedBall_zero_iff] at hu
    rw [norm_smul]; norm_num; linarith
  · rw [ediam_le_iff]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    have := hD p hp q hq ((2 : ℝ) • (S.symm p - S.symm q)) (by
      have h1 := hS (S.symm p)
      have h2 := hS (S.symm q)
      rw [S.apply_symm_apply] at h1 h2
      rw [smul_sub, map_sub]
      conv_rhs => rw [h1, h2]
      abel)
    rw [norm_smul, ← dist_eq_norm] at this
    norm_num at this
    linarith

lemma sqrt12 : √12 / 2 = √3 := by
  rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]
  ring

lemma Pos.upper {C : Set Plane} (hC : Pos C) :
    ∃ T : Plane ≃ᵃ[ℝ] Plane, ContainsUnitDiameterDisc (T '' C) ∧
      ediam (T '' C) ≤ ENNReal.ofReal (√3) := by
  obtain ⟨T, h1, h2⟩ := reduce (C := C) (ContinuousLinearMap.id ℝ Plane) 0 (√12)
    (fun _ _ h => h) (fun u hu => by simpa using hC.ball u hu) (fun p hp q hq w hw => by
      apply Real.le_sqrt_of_sq_le
      have : w = p - q := hw
      rw [this]; exact hC.dist_sq hp hq)
  exact ⟨T, h1, by rwa [sqrt12] at h2⟩

lemma Pos.strict {C : Set Plane} (hC : Pos C) (hT : ¬ IsTriangle C) :
    ∃ T : Plane ≃ᵃ[ℝ] Plane, ContainsUnitDiameterDisc (T '' C) ∧
      ediam (T '' C) < ENNReal.ofReal (√3) := by
  suffices h : ∃ (A : Plane →L[ℝ] Plane) (c : Plane) (s : ℝ), 0 < s ∧ Function.Injective A ∧
      (∀ u : Plane, ‖u‖ ≤ 1 → A u + c ∈ C) ∧
      ∀ p ∈ C, ∀ q ∈ C, ∀ w, A w = p - q → ‖w‖ ^ 2 ≤ 12 - s by
    obtain ⟨A, c, s, hs, h1, h2, h3⟩ := h
    obtain ⟨T, h4, h5⟩ := reduce A c (√(12 - s)) h1 h2
      (fun p hp q hq w hw => Real.le_sqrt_of_sq_le (h3 p hp q hq w hw))
    refine ⟨T, h4, h5.trans_lt ?_⟩
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), ← sqrt12]
    have := (Real.sqrt_lt_sqrt_iff_of_pos (x := 12 - s) (y := 12) (by norm_num)).2 (by linarith)
    linarith
  have h0 : (0 : Plane) ∈ C := hC.ball 0 (by simp)
  have hcont : Continuous fun z : Plane × Plane => ‖z.1 - z.2‖ ^ 2 := by fun_prop
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ := (hC.cpt.prod hC.cpt).exists_isMaxOn ⟨(0, 0), h0, h0⟩
    hcont.continuousOn
  rcases (hC.dist_sq hx hy).lt_or_eq with h | h
  · refine ⟨ContinuousLinearMap.id ℝ Plane, 0, 12 - ‖x - y‖ ^ 2, by linarith, fun _ _ h => h,
      fun u hu => by simpa using hC.ball u hu, fun p hp q hq w hw => ?_⟩
    have hw' : w = p - q := hw
    have : ‖p - q‖ ^ 2 ≤ ‖x - y‖ ^ 2 := isMaxOn_iff.1 hmax (p, q) ⟨hp, hq⟩
    rw [hw']; linarith
  · exact hC.improve hx hy h (fun hz => hT (hC.triangle hx hy h hz))

/-! ### The ellipse of maximal area -/

lemma exists_max {C : Set Plane} (hC : IsFigure C) :
    ∃ (A : Plane →L[ℝ] Plane) (c : Plane), LinearMap.det (A : Plane →ₗ[ℝ] Plane) ≠ 0 ∧
      (∀ u : Plane, ‖u‖ ≤ 1 → A u + c ∈ C) ∧
      ∀ (A' : Plane →L[ℝ] Plane) (c' : Plane), (∀ u : Plane, ‖u‖ ≤ 1 → A' u + c' ∈ C) →
        |LinearMap.det (A' : Plane →ₗ[ℝ] Plane)| ≤ |LinearMap.det (A : Plane →ₗ[ℝ] Plane)| := by
  obtain ⟨hcpt, -, hint⟩ := hC
  let S : Set ((Plane →L[ℝ] Plane) × Plane) := {q | ∀ u : Plane, ‖u‖ ≤ 1 → q.1 u + q.2 ∈ C}
  have hScl : IsClosed S := by
    have : S = ⋂ (u : Plane) (_ : ‖u‖ ≤ 1), {q | q.1 u + q.2 ∈ C} := by
      ext q; simp [S]
    rw [this]
    refine isClosed_iInter fun u => isClosed_iInter fun _ => ?_
    exact hcpt.isClosed.preimage (f := fun q : (Plane →L[ℝ] Plane) × Plane => q.1 u + q.2)
      (by fun_prop)
  obtain ⟨R, hR⟩ := hcpt.isBounded.exists_norm_le
  have hSb : Bornology.IsBounded S := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2 * R, fun q hq => ?_⟩
    have h0 : ‖q.2‖ ≤ R := by simpa using hR _ (hq 0 (by simp))
    have hR0 : 0 ≤ R := (norm_nonneg _).trans h0
    refine max_le ?_ (by linarith)
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun u hu => ?_
    have h1 := hR _ (hq u hu.le)
    calc ‖q.1 u‖ = ‖(q.1 u + q.2) - q.2‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖q.1 u + q.2‖ + ‖q.2‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith
  have hSc : IsCompact S := isCompact_of_isClosed_isBounded hScl hSb
  obtain ⟨c, hc⟩ := hint
  obtain ⟨r, hr, hrc⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hmem : ((r • ContinuousLinearMap.id ℝ Plane, c) : (Plane →L[ℝ] Plane) × Plane) ∈ S := by
    intro u hu
    apply hrc
    rw [mem_closedBall, dist_eq_norm]
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, add_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    nlinarith
  have hcont : Continuous fun q : (Plane →L[ℝ] Plane) × Plane => |q.1.det| :=
    (ContinuousLinearMap.continuous_det.comp continuous_fst).abs
  obtain ⟨⟨A, a⟩, hA, hmax⟩ := hSc.exists_isMaxOn ⟨_, hmem⟩ hcont.continuousOn
  refine ⟨A, a, ?_, hA, fun A' c' h' => hmax (a := (A', c')) h'⟩
  have h1 : |LinearMap.det ((r • ContinuousLinearMap.id ℝ Plane : Plane →L[ℝ] Plane) :
      Plane →ₗ[ℝ] Plane)| ≤ |LinearMap.det (A : Plane →ₗ[ℝ] Plane)| := hmax hmem
  have h2 : LinearMap.det ((r • ContinuousLinearMap.id ℝ Plane : Plane →L[ℝ] Plane) :
      Plane →ₗ[ℝ] Plane) = r ^ 2 := by
    have : ((r • ContinuousLinearMap.id ℝ Plane : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane) =
      r • LinearMap.id := by ext; simp
    rw [this, LinearMap.det_smul, LinearMap.det_id]; simp
  rw [h2] at h1
  intro h3
  rw [h3, abs_zero] at h1
  have := abs_pos.2 (pow_pos hr 2).ne'
  linarith

lemma normalise {C : Set Plane} (hC : IsFigure C) : ∃ S : Plane ≃ᵃ[ℝ] Plane, Pos (S '' C) := by
  obtain ⟨A, c, hdet, hin, hmax⟩ := exists_max hC
  let S : Plane ≃ᵃ[ℝ] Plane := (LinearMap.equivOfDetNeZero _ hdet).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ Plane c)
  have hS : ∀ u, S u = A u + c := by
    intro u
    simp [S, add_comm, LinearMap.equivOfDetNeZero]
  refine ⟨S.symm, ?_, ?_, ?_, ?_⟩
  · exact hC.1.image S.symm.continuous_of_finiteDimensional
  · exact hC.2.1.affine_image S.symm.toAffineMap
  · intro u hu
    exact ⟨S u, by rw [hS]; exact hin u hu, S.symm_apply_apply u⟩
  · intro A' c' h'
    have h1 := hmax (A.comp A') (A c' + c) (by
      intro u hu
      obtain ⟨p, hp, h2⟩ := h' u hu
      have h3 : S (A' u + c') = p := by rw [← h2, S.apply_symm_apply]
      rw [hS, map_add] at h3
      rw [ContinuousLinearMap.comp_apply, ← add_assoc, h3]
      exact hp)
    rw [show ((A.comp A' : Plane →L[ℝ] Plane) : Plane →ₗ[ℝ] Plane) =
      (A : Plane →ₗ[ℝ] Plane) ∘ₗ (A' : Plane →ₗ[ℝ] Plane) from rfl, LinearMap.det_comp,
      abs_mul] at h1
    have h4 : 0 < |LinearMap.det (A : Plane →ₗ[ℝ] Plane)| := abs_pos.2 hdet
    nlinarith

lemma tri_image {C : Set Plane} (hC : IsTriangle C) (T : Plane ≃ᵃ[ℝ] Plane) :
    IsTriangle (T '' C) := by
  obtain ⟨p, hp, rfl⟩ := hC
  refine ⟨T ∘ p, hp.map' T.toAffineMap T.injective, ?_⟩
  have := T.toAffineMap.image_convexHull (Set.range p)
  rw [Set.range_comp]
  exact this

lemma transfer {C : Set Plane} (S : Plane ≃ᵃ[ℝ] Plane) {P : Set Plane → Prop}
    (h : ∃ T : Plane ≃ᵃ[ℝ] Plane, P (T '' (S '' C))) : ∃ T : Plane ≃ᵃ[ℝ] Plane, P (T '' C) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨S.trans T, ?_⟩
  rw [Set.image_image] at hT
  exact hT

lemma upper {C : Set Plane} (hC : IsFigure C) :
    ∃ T : Plane ≃ᵃ[ℝ] Plane, ContainsUnitDiameterDisc (T '' C) ∧
      ediam (T '' C) ≤ ENNReal.ofReal (√3) := by
  obtain ⟨S, hS⟩ := normalise hC
  exact transfer S (P := fun D => ContainsUnitDiameterDisc D ∧ ediam D ≤ ENNReal.ofReal (√3))
    hS.upper

lemma strict {C : Set Plane} (hC : IsFigure C) (hT : ¬ IsTriangle C) :
    ∃ T : Plane ≃ᵃ[ℝ] Plane, ContainsUnitDiameterDisc (T '' C) ∧
      ediam (T '' C) < ENNReal.ofReal (√3) := by
  obtain ⟨S, hS⟩ := normalise hC
  refine transfer S (P := fun D => ContainsUnitDiameterDisc D ∧ ediam D < ENNReal.ofReal (√3))
    (hS.strict fun h => hT ?_)
  have := tri_image h S.symm
  rw [Set.image_image] at this
  simpa using this

/-! ### The lower bound for triangles -/

/-- Twice the oriented area of the triangle `a b c`. -/
noncomputable def cr (a b c : Plane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

lemma cr_convex (a b : Plane) : Convex ℝ {w | 0 ≤ cr a b w} := by
  intro v hv w hw s t hs ht hst
  simp only [Set.mem_ofPred_eq, cr] at hv hw ⊢
  have ht' : t = 1 - s := by linarith
  subst ht'
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg hs hv, mul_nonneg ht hw]

lemma side {a b c o : Plane} {r : ℝ} (hr : 0 ≤ r) (h : closedBall o r ⊆ convexHull ℝ {a, b, c})
    (hS : 0 ≤ cr a b c) : r * dist a b ≤ cr a b o := by
  have hsub : convexHull ℝ {a, b, c} ⊆ {w | 0 ≤ cr a b w} := by
    apply convexHull_min _ (cr_convex a b)
    rintro w (rfl | rfl | rfl)
    · simp [cr]
    · simp only [Set.mem_ofPred_eq, cr]; nlinarith
    · exact hS
  rcases eq_or_ne a b with rfl | hab
  · simp [cr]
  have hl : 0 < dist a b := dist_pos.2 hab
  have hl2 : dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    rw [dist_eq_norm, normsq2]; simp
  set l := dist a b with hldef
  let n : Plane := !₂[-(b 1 - a 1), b 0 - a 0]
  have hn : ‖n‖ = l := by
    have : ‖n‖ ^ 2 = l ^ 2 := by rw [normsq2, hl2]; simp [n]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) hl.le).1 this
  have hq : o - (r / l) • n ∈ closedBall o r := by
    rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hn, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_mul_cancel₀ _ hl.ne']
  have h1 : 0 ≤ cr a b (o - (r / l) • n) := hsub (h hq)
  have h2 : cr a b (o - (r / l) • n) = cr a b o - r / l * l ^ 2 := by
    rw [hl2]; simp [cr, n]; ring
  rw [h2] at h1
  have h3 : r / l * l ^ 2 = r * l := by field_simp
  linarith

lemma amgm {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg (a - b)),
    mul_nonneg ha (sq_nonneg (a - c)), mul_nonneg hb (sq_nonneg (b - a)),
    mul_nonneg hb (sq_nonneg (b - c)), mul_nonneg hc (sq_nonneg (c - a)),
    mul_nonneg hc (sq_nonneg (c - b))]

lemma perim {a b c o : Plane} (hab : a ≠ b) (h : closedBall o (1 / 2) ⊆ convexHull ℝ {a, b, c})
    (hS : 0 ≤ cr a b c) : 27 ≤ (dist a b + dist b c + dist c a) ^ 2 := by
  have s1 := side (by norm_num) h hS
  have e2 : ({a, b, c} : Set Plane) = {b, c, a} := by ext; simp; tauto
  have e3 : ({a, b, c} : Set Plane) = {c, a, b} := by ext; simp; tauto
  have s2 := side (a := b) (b := c) (c := a) (by norm_num) (e2 ▸ h)
    (by have : cr b c a = cr a b c := by simp only [cr]; ring
        rw [this]; exact hS)
  have s3 := side (a := c) (b := a) (c := b) (by norm_num) (e3 ▸ h)
    (by have : cr c a b = cr a b c := by simp only [cr]; ring
        rw [this]; exact hS)
  have hsum : cr a b o + cr b c o + cr c a o = cr a b c := by simp only [cr]; ring
  have hx : 0 < dist a b := dist_pos.2 hab
  have hy : 0 ≤ dist b c := dist_nonneg
  have hz : 0 ≤ dist c a := dist_nonneg
  have t1 : dist a b ≤ dist b c + dist c a := by
    have := dist_triangle a c b; rw [dist_comm a c, dist_comm c b] at this; linarith
  have t2 : dist b c ≤ dist a b + dist c a := by
    have := dist_triangle b a c; rw [dist_comm b a, dist_comm a c] at this; linarith
  have t3 : dist c a ≤ dist a b + dist b c := by
    have := dist_triangle c b a; rw [dist_comm c b, dist_comm b a] at this; linarith
  have q : ∀ u v : Plane, dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
    intro u v; rw [dist_eq_norm, normsq2]; simp
  have heron : 4 * cr a b c ^ 2 = 4 * (dist a b ^ 2 * dist b c ^ 2) -
      (dist a b ^ 2 + dist b c ^ 2 - dist c a ^ 2) ^ 2 := by
    rw [q, q, q]; simp only [cr]; ring
  set x := dist a b
  set y := dist b c
  set z := dist c a
  have hP : (x + y + z) / 2 ≤ cr a b c := by linarith
  have h1 : (x + y + z) ^ 2 ≤ 4 * cr a b c ^ 2 := by nlinarith
  have h2 : 4 * cr a b c ^ 2 = (x + y + z) * ((y + z - x) * (x + z - y) * (x + y - z)) := by
    rw [heron]; ring
  have h3 := amgm (a := y + z - x) (b := x + z - y) (c := x + y - z) (by linarith) (by linarith)
    (by linarith)
  have h4 : y + z - x + (x + z - y) + (x + y - z) = x + y + z := by ring
  rw [h4] at h3
  have hP0 : 0 < x + y + z := by linarith
  have h5 : 27 * (x + y + z) ^ 2 ≤ (x + y + z) ^ 2 * (x + y + z) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hP0.le]
  have h6 : 0 < (x + y + z) ^ 2 := by positivity
  nlinarith

lemma lower {C : Set Plane} (hC : IsTriangle C) (hd : ContainsUnitDiameterDisc C) :
    ENNReal.ofReal (√3) ≤ ediam C := by
  obtain ⟨p, hp, rfl⟩ := hC
  obtain ⟨o, ho⟩ := hd
  rw [convexHull_ediam]
  have hr : Set.range p = {p 0, p 1, p 2} := by
    ext x; simp [Fin.exists_fin_succ, eq_comm]
  rw [hr] at ho
  have h01 : p 0 ≠ p 1 := fun h => by simpa using hp.injective h
  have hP : 27 ≤ (dist (p 0) (p 1) + dist (p 1) (p 2) + dist (p 2) (p 0)) ^ 2 := by
    rcases le_total 0 (cr (p 0) (p 1) (p 2)) with h | h
    · exact perim h01 ho h
    · have := perim (a := p 1) (b := p 0) (c := p 2) h01.symm (by rwa [Set.insert_comm]) (by
        have : cr (p 1) (p 0) (p 2) = - cr (p 0) (p 1) (p 2) := by simp only [cr]; ring
        rw [this]; linarith)
      rw [dist_comm (p 1) (p 0), dist_comm (p 0) (p 2), dist_comm (p 2) (p 1)] at this
      linarith
  have hex : ∃ i j, √3 ≤ dist (p i) (p j) := by
    by_contra hcon
    push Not at hcon
    have a1 := hcon 0 1
    have a2 := hcon 1 2
    have a3 := hcon 2 0
    have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h4 : 0 ≤ dist (p 0) (p 1) + dist (p 1) (p 2) + dist (p 2) (p 0) := by positivity
    nlinarith [Real.sqrt_nonneg 3]
  obtain ⟨i, j, hij⟩ := hex
  refine (ENNReal.ofReal_le_ofReal hij).trans ?_
  rw [← edist_dist]
  exact edist_le_ediam_of_mem ⟨i, rfl⟩ ⟨j, rfl⟩

/-! ### Conclusion -/

lemma minDiam_le {C : Set Plane} (hC : IsFigure C) : minDiam C ≤ ENNReal.ofReal (√3) := by
  obtain ⟨T, h1, h2⟩ := upper hC
  exact (iInf₂_le T h1).trans h2

lemma minDiam_triangle {C : Set Plane} (hC : IsFigure C) (hT : IsTriangle C) :
    minDiam C = ENNReal.ofReal (√3) :=
  le_antisymm (minDiam_le hC) (le_iInf₂ fun T h => lower (tri_image hT T) h)

lemma exists_triangle : ∃ C : Set Plane, IsFigure C ∧ IsTriangle C := by
  obtain ⟨b⟩ : Nonempty (AffineBasis (Fin 3) ℝ Plane) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (k := ℝ) (by simp)
  refine ⟨convexHull ℝ (Set.range b), ⟨?_, convex_convexHull _ _, ?_⟩, b, b.ind, rfl⟩
  · exact (Set.finite_range b).isCompact_convexHull ℝ
  · rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]; exact b.tot

end OMA.P_mo_263432_c2

open OMA.P_mo_263432_c2 OMA.S_mo_263432_c2

theorem OMA.solution : type_of% @OMA.S_mo_263432_c2.main := by
  refine ⟨le_antisymm (iSup₂_le fun C hC => minDiam_le hC) ?_, fun C hC => ⟨fun h => ?_, fun h =>
    minDiam_triangle hC h⟩, fun C hC => upper hC⟩
  · obtain ⟨C, hC, hT⟩ := exists_triangle
    rw [← minDiam_triangle hC hT]
    exact le_iSup₂ (f := fun (C : Set Plane) (_ : IsFigure C) => minDiam C) C hC
  · by_contra hT
    obtain ⟨T, h1, h2⟩ := strict hC hT
    exact absurd h ((iInf₂_le T h1).trans_lt h2).ne
