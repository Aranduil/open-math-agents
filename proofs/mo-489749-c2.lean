import OMAStatements.S_mo_489749_c2

/-! # Proof of `mo-489749-c2`

Self-contained proof of the quaternionic Kähler structure on the open unit ball
`𝔹_n = Sp(n, 1) / (Sp(n) Sp(1))`:
1. Coordinate expressions `J_1, J_2, J_3` equal right multiplication by `i, j, -k`
   and satisfy the quaternion relations (while `J_1` differs from left multiplication).
2. The corrected Wolf-space metric `g` is symmetric, positive definite with sharp lower
   bound `4 / (1 - |q|^2) * |u|^2`, and `J_ν`-Hermitian.
3. The fundamental 2-forms `ω_ν(u, v) = g_q(J_ν u, v)` match the imaginary components
   of `hMetric`, so `omegaQ = i ω_1 + j ω_2 - k ω_3 = hMetric - g`, and are alternating,
   `J_ν`-invariant, and non-degenerate.
4. Full `Sp(n, 1)`-Möbius invariance via orthogonal projection on `(ℍ^n × ℍ, hFormN1)`
   yields `hMetric (φ q) (dφ u) (dφ v) = star μ * hMetric q u v * μ` with `|μ| = 1`,
   implying invariance of `g` and the Kraines 4-form `kraines`.
5. Explicit 1D radial witnesses show `dω_ν ≠ 0` for all `ν ∈ {1, 2, 3}` and `n ≥ 1`.
6. Explicit `Sp(n, 1)` transvections `transv q` mapping `0 ↦ q`, `d_0 hMetric = 0`, and
   naturality of the exterior derivative via symmetry of the second Fréchet derivative
   prove `d(kraines) = 0` everywhere on `𝔹_n`.
-/

open scoped Quaternion
open OMA.S_mo_489749_c2

section Helpers

private abbrev QVec (n : ℕ) := Fin n → ℍ
private abbrev QPair (n : ℕ) := (Fin n → ℍ) × ℍ

private noncomputable def qI : ℍ := { re := 0, imI := 1, imJ := 0, imK := 0 }
private noncomputable def qJ : ℍ := { re := 0, imI := 0, imJ := 1, imK := 0 }
private noncomputable def qK : ℍ := { re := 0, imI := 0, imJ := 0, imK := 1 }

private theorem qI_re : qI.re = 0 := rfl
private theorem qI_imI : qI.imI = 1 := rfl
private theorem qI_imJ : qI.imJ = 0 := rfl
private theorem qI_imK : qI.imK = 0 := rfl
private theorem qJ_re : qJ.re = 0 := rfl
private theorem qJ_imI : qJ.imI = 0 := rfl
private theorem qJ_imJ : qJ.imJ = 1 := rfl
private theorem qJ_imK : qJ.imK = 0 := rfl
private theorem qK_re : qK.re = 0 := rfl
private theorem qK_imI : qK.imI = 0 := rfl
private theorem qK_imJ : qK.imJ = 0 := rfl
private theorem qK_imK : qK.imK = 1 := rfl

private theorem q_ext {a b : ℍ} (h1 : a.re = b.re) (h2 : a.imI = b.imI)
    (h3 : a.imJ = b.imJ) (h4 : a.imK = b.imK) : a = b := by
  cases a; cases b; simp_all; rfl

private noncomputable def pRe : ℍ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : ℍ => x.re
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def pImI : ℍ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : ℍ => x.imI
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def pImJ : ℍ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : ℍ => x.imJ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def pNegImK : ℍ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : ℍ => -x.imK
      map_add' := fun _ _ => by change -(_ + _) = _ + _; ring
      map_smul' := fun r x => by change -(r * x.imK) = r * -x.imK; ring }

private noncomputable def pStar : ℍ →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x => q_ext (by simp) (by simp) (by simp) (by simp) }

private noncomputable def pCoord {n : ℕ} (j : Fin n) : QVec n →L[ℝ] ℍ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℍ) j

private noncomputable def smulR {n : ℕ} (U : QPair n) (a : ℍ) : QPair n :=
  (fun j => U.1 j * a, U.2 * a)

private theorem re_mul_comm (a b : ℍ) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]; ring

private theorem re_star_mul_mul (μ x : ℍ) (hμ : Quaternion.normSq μ = 1) :
    (star μ * x * μ).re = x.re := by
  rw [re_mul_comm, ← mul_assoc, Quaternion.self_mul_star, hμ]
  simp only [Quaternion.coe_one, one_mul]

private theorem re_star_mul_self (a : ℍ) : (star a * a).re = Quaternion.normSq a := by
  rw [Quaternion.star_mul_self, Quaternion.re_coe]

private theorem normSq_eq_sum_sq (a : ℍ) :
    Quaternion.normSq a = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 :=
  Quaternion.normSq_def' a

private theorem normSq_pos' {a : ℍ} (ha : a ≠ 0) : 0 < Quaternion.normSq a :=
  lt_of_le_of_ne Quaternion.normSq_nonneg fun h => ha (Quaternion.normSq_eq_zero.mp h.symm)

private theorem normSq_eq_one_star_mul {μ : ℍ} (hμ : Quaternion.normSq μ = 1) :
    star μ * μ = 1 := by
  rw [Quaternion.star_mul_self, hμ, Quaternion.coe_one]

private theorem normSq_eq_one_mul_star {μ : ℍ} (hμ : Quaternion.normSq μ = 1) :
    μ * star μ = 1 := by
  rw [Quaternion.self_mul_star, hμ, Quaternion.coe_one]

private theorem star_real_smul (r : ℝ) (a : ℍ) : star (r • a) = r • star a :=
  q_ext (by simp) (by simp) (by simp) (by simp)

private theorem radiusSq_nonneg {n : ℕ} (q : QVec n) : 0 ≤ radiusSq q :=
  Finset.sum_nonneg fun _ _ => Quaternion.normSq_nonneg

private theorem radiusSq_eq_zero {n : ℕ} (q : QVec n) : radiusSq q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have hall : ∀ j ∈ (Finset.univ : Finset (Fin n)), Quaternion.normSq (q j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Quaternion.normSq_nonneg).mp h
    funext j
    exact Quaternion.normSq_eq_zero.mp (hall j (Finset.mem_univ j))
  · intro h; subst h; simp [radiusSq]

private theorem radiusSq_pos {n : ℕ} {q : QVec n} (hq : q ≠ 0) : 0 < radiusSq q :=
  lt_of_le_of_ne (radiusSq_nonneg q) (fun h => hq ((radiusSq_eq_zero q).mp h.symm))

private theorem radiusSq_mul_right {n : ℕ} (q : QVec n) (a : ℍ) :
    radiusSq (fun j => q j * a) = radiusSq q * Quaternion.normSq a := by
  simp only [radiusSq, map_mul, Finset.sum_mul]

private theorem hInner_star {n : ℕ} (u v : QVec n) : star (hInner u v) = hInner v u := by
  simp [hInner, star_sum, star_mul]

private theorem hInner_self {n : ℕ} (u : QVec n) : hInner u u = (radiusSq u : ℍ) := by
  simp only [hInner, radiusSq, Quaternion.star_mul_self]
  have hsum : ∀ s : Finset (Fin n),
      ∑ j ∈ s, ((Quaternion.normSq (u j) : ℝ) : ℍ) =
        ((∑ j ∈ s, Quaternion.normSq (u j) : ℝ) : ℍ) := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Quaternion.coe_add]
  exact hsum Finset.univ

private theorem hInner_add_left {n : ℕ} (u1 u2 v : QVec n) :
    hInner (u1 + u2) v = hInner u1 v + hInner u2 v := by
  simp [hInner, Pi.add_apply, star_add, add_mul, Finset.sum_add_distrib]

private theorem hInner_add_right {n : ℕ} (u v1 v2 : QVec n) :
    hInner u (v1 + v2) = hInner u v1 + hInner u v2 := by
  simp [hInner, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem hInner_zero_left {n : ℕ} (v : QVec n) : hInner 0 v = 0 := by
  simp [hInner]

private theorem hInner_zero_right {n : ℕ} (u : QVec n) : hInner u 0 = 0 := by
  simp [hInner]

private theorem hInner_smul_real_left {n : ℕ} (r : ℝ) (u v : QVec n) :
    hInner (r • u) v = r • hInner u v := by
  simp [hInner, Pi.smul_apply, Finset.smul_sum]

private theorem hInner_smul_real_right {n : ℕ} (r : ℝ) (u v : QVec n) :
    hInner u (r • v) = r • hInner u v := by
  simp [hInner, Pi.smul_apply, Finset.smul_sum]

private theorem hInner_mul_right {n : ℕ} (u v : QVec n) (a : ℍ) :
    hInner u (fun j => v j * a) = hInner u v * a := by
  simp [hInner, mul_assoc, Finset.sum_mul]

private theorem hInner_mul_left {n : ℕ} (u v : QVec n) (a : ℍ) :
    hInner (fun j => u j * a) v = star a * hInner u v := by
  simp [hInner, star_mul, mul_assoc, Finset.mul_sum]

private theorem hInner_add_mul_right {n : ℕ} (u v q : QVec n) (a : ℍ) :
    hInner u (fun j => v j + q j * a) = hInner u v + hInner u q * a := by
  change hInner u (v + fun j => q j * a) = _
  rw [hInner_add_right, hInner_mul_right]

private theorem hInner_mul_right_add {n : ℕ} (u q v : QVec n) (a : ℍ) :
    hInner (fun j => u j + q j * a) v = hInner u v + star a * hInner q v := by
  change hInner (u + fun j => q j * a) v = _
  rw [hInner_add_left, hInner_mul_left]

private theorem hFormN1_star {n : ℕ} (U V : QPair n) :
    star (hFormN1 U V) = hFormN1 V U := by
  simp [hFormN1, hInner_star, star_mul]

private theorem hFormN1_add_right {n : ℕ} (U V1 V2 : QPair n) :
    hFormN1 U (V1 + V2) = hFormN1 U V1 + hFormN1 U V2 := by
  simp only [hFormN1, Prod.fst_add, Prod.snd_add, hInner_add_right, mul_add]
  abel

private theorem hFormN1_sub_left {n : ℕ} (U1 U2 V : QPair n) :
    hFormN1 (U1 - U2) V = hFormN1 U1 V - hFormN1 U2 V := by
  simp only [hFormN1, Prod.fst_sub, Prod.snd_sub, star_sub, sub_mul]
  have hsub : hInner (U1.1 - U2.1) V.1 = hInner U1.1 V.1 - hInner U2.1 V.1 := by
    simp only [hInner, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [star_sub, sub_mul]
  rw [hsub]; abel

private theorem hFormN1_sub_right {n : ℕ} (U V1 V2 : QPair n) :
    hFormN1 U (V1 - V2) = hFormN1 U V1 - hFormN1 U V2 := by
  simp only [hFormN1, Prod.fst_sub, Prod.snd_sub, mul_sub]
  have hsub : hInner U.1 (V1.1 - V2.1) = hInner U.1 V1.1 - hInner U.1 V2.1 := by
    simp only [hInner, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
  rw [hsub]; abel

private theorem hFormN1_smulR_left {n : ℕ} (U V : QPair n) (a : ℍ) :
    hFormN1 (smulR U a) V = star a * hFormN1 U V := by
  simp [hFormN1, smulR, hInner_mul_left, star_mul, mul_sub, mul_assoc]

private theorem hFormN1_smulR_right {n : ℕ} (U V : QPair n) (a : ℍ) :
    hFormN1 U (smulR V a) = hFormN1 U V * a := by
  simp [hFormN1, smulR, hInner_mul_right, sub_mul, mul_assoc]

private theorem hFormN1_self {n : ℕ} (U : QPair n) :
    hFormN1 U U = ((radiusSq U.1 - Quaternion.normSq U.2 : ℝ) : ℍ) := by
  rw [hFormN1, hInner_self, Quaternion.star_mul_self, Quaternion.coe_sub]

private theorem one_sub_radiusSq_pos {n : ℕ} {q : QVec n} (hq : inBall q) :
    0 < 1 - radiusSq q := sub_pos.mpr hq

/-! ### Part 1: Coordinate almost-complex structures `J_1, J_2, J_3` -/

private theorem quatJ1_eq_mul {n : ℕ} (u : QVec n) : quatJ1 u = fun j => u j * qI := by
  funext j
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp [quatJ1, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      qI_re, qI_imI, qI_imJ, qI_imK]

private theorem quatJ2_eq_mul {n : ℕ} (u : QVec n) : quatJ2 u = fun j => u j * qJ := by
  funext j
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp [quatJ2, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      qJ_re, qJ_imI, qJ_imJ, qJ_imK]

private theorem quatJ3_eq_mul {n : ℕ} (u : QVec n) : quatJ3 u = fun j => u j * (-qK) := by
  funext j
  refine q_ext ?_ ?_ ?_ ?_ <;>
    simp [quatJ3, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      qK_re, qK_imI, qK_imJ, qK_imK]

private theorem quatJ_props {n : ℕ} (u : QVec n) :
    quatJ1 u = (fun j => u j * ⟨0, 1, 0, 0⟩) ∧
    quatJ2 u = (fun j => u j * ⟨0, 0, 1, 0⟩) ∧
    quatJ3 u = (fun j => u j * ⟨0, 0, 0, -1⟩) ∧
    quatJ1 (quatJ1 u) = -u ∧ quatJ2 (quatJ2 u) = -u ∧ quatJ3 (quatJ3 u) = -u ∧
    quatJ1 (quatJ2 u) = quatJ3 u ∧ quatJ2 (quatJ1 u) = -quatJ3 u ∧
    quatJ2 (quatJ3 u) = quatJ1 u ∧ quatJ3 (quatJ2 u) = -quatJ1 u ∧
    quatJ3 (quatJ1 u) = quatJ2 u ∧ quatJ1 (quatJ3 u) = -quatJ2 u := by
  have h1 : quatJ1 u = fun j => u j * ⟨0, 1, 0, 0⟩ := quatJ1_eq_mul u
  have h2 : quatJ2 u = fun j => u j * ⟨0, 0, 1, 0⟩ := quatJ2_eq_mul u
  have h3 : quatJ3 u = fun j => u j * ⟨0, 0, 0, -1⟩ := by
    rw [quatJ3_eq_mul u]
    funext j
    congr 1
    exact q_ext (by simp [Quaternion.re_neg, qK_re]) (by simp [Quaternion.imI_neg, qK_imI])
      (by simp [Quaternion.imJ_neg, qK_imJ]) (by simp [Quaternion.imK_neg, qK_imK])
  refine ⟨h1, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext j; exact q_ext (by simp [quatJ1]) (by simp [quatJ1]) (by simp [quatJ1]) (by simp [quatJ1])
  · funext j; exact q_ext (by simp [quatJ2]) (by simp [quatJ2]) (by simp [quatJ2]) (by simp [quatJ2])
  · funext j; exact q_ext (by simp [quatJ3]) (by simp [quatJ3]) (by simp [quatJ3]) (by simp [quatJ3])
  · funext j; exact q_ext (by simp [quatJ1, quatJ2, quatJ3]) (by simp [quatJ1, quatJ2, quatJ3])
      (by simp [quatJ1, quatJ2, quatJ3]) (by simp [quatJ1, quatJ2, quatJ3])
  · funext j; exact q_ext
      (by change _ = -(quatJ3 u j).re; simp [quatJ1, quatJ2, quatJ3])
      (by change _ = -(quatJ3 u j).imI; simp [quatJ1, quatJ2, quatJ3])
      (by change _ = -(quatJ3 u j).imJ; simp [quatJ1, quatJ2, quatJ3])
      (by change _ = -(quatJ3 u j).imK; simp [quatJ1, quatJ2, quatJ3])
  · funext j; exact q_ext (by simp [quatJ1, quatJ2, quatJ3]) (by simp [quatJ1, quatJ2, quatJ3])
      (by simp [quatJ1, quatJ2, quatJ3]) (by simp [quatJ1, quatJ2, quatJ3])
  · funext j; exact q_ext
      (by change _ = -(quatJ1 u j).re; simp [quatJ1, quatJ2, quatJ3])
      (by change _ = -(quatJ1 u j).imI; simp [quatJ1, quatJ2, quatJ3])
      (by change _ = -(quatJ1 u j).imJ; simp [quatJ1, quatJ2, quatJ3])
      (by change _ = -(quatJ1 u j).imK; simp [quatJ1, quatJ2, quatJ3])
  · funext j; exact q_ext (by simp [quatJ1, quatJ2, quatJ3]) (by simp [quatJ1, quatJ2, quatJ3])
      (by simp [quatJ1, quatJ2, quatJ3]) (by simp [quatJ1, quatJ2, quatJ3])
  · funext j; exact q_ext
      (by change _ = -(quatJ2 u j).re; simp [quatJ1, quatJ2, quatJ3])
      (by change _ = -(quatJ2 u j).imI; simp [quatJ1, quatJ2, quatJ3])
      (by change _ = -(quatJ2 u j).imJ; simp [quatJ1, quatJ2, quatJ3])
      (by change _ = -(quatJ2 u j).imK; simp [quatJ1, quatJ2, quatJ3])

private theorem quatJ1_ne_left_mul {n : ℕ} (hn : 0 < n) :
    ∃ u : QVec n, quatJ1 u ≠ fun j => ⟨0, 1, 0, 0⟩ * u j := by
  refine ⟨fun _ => qJ, fun h => ?_⟩
  have h0 : (quatJ1 (fun _ => qJ) ⟨0, hn⟩).imK = (qI * qJ).imK :=
    congr_arg QuaternionAlgebra.imK (congr_fun h ⟨0, hn⟩)
  rw [show (quatJ1 (fun _ => qJ) ⟨0, hn⟩).imK = -1 by simp [quatJ1, qJ_imJ],
      Quaternion.imK_mul, qI_re, qI_imI, qI_imJ, qI_imK, qJ_re, qJ_imI, qJ_imJ, qJ_imK] at h0
  norm_num at h0

/-! ### Part 2–3: Metric `g`, fundamental 2-forms `ω_ν`, `omegaQ`, and Kraines 4-form -/

private theorem hMetric_star {n : ℕ} (q u v : QVec n) :
    star (hMetric q u v) = hMetric q v u := by
  simp only [hMetric, star_real_smul, star_add, hInner_star, star_mul]

private theorem hMetric_mul_left {n : ℕ} (q u v : QVec n) (a : ℍ) :
    hMetric q (fun j => u j * a) v = star a * hMetric q u v := by
  simp only [hMetric, hInner_mul_left, mul_assoc, mul_smul_comm, mul_add]

private theorem hMetric_mul_right {n : ℕ} (q u v : QVec n) (a : ℍ) :
    hMetric q u (fun j => v j * a) = hMetric q u v * a := by
  simp only [hMetric, hInner_mul_right, mul_assoc, smul_mul_assoc, add_mul]

private theorem hMetric_mul_both {n : ℕ} (q u v : QVec n) (a : ℍ) :
    hMetric q (fun j => u j * a) (fun j => v j * a) = star a * hMetric q u v * a := by
  rw [hMetric_mul_right, hMetric_mul_left]

private theorem g_symm {n : ℕ} (q u v : QVec n) : g q u v = g q v u := by
  have h := congr_arg QuaternionAlgebra.re (hMetric_star q u v)
  simpa [g] using h

private theorem g_mul_both {n : ℕ} (q u v : QVec n) (a : ℍ) (ha : Quaternion.normSq a = 1) :
    g q (fun j => u j * a) (fun j => v j * a) = g q u v := by
  simp only [g, hMetric_mul_both, re_star_mul_mul a _ ha]

private theorem g_pos_bound {n : ℕ} {q : QVec n} (hq : inBall q) (u : QVec n) :
    4 / (1 - radiusSq q) * radiusSq u ≤ g q u u := by
  have ha : 0 < 1 - radiusSq q := one_sub_radiusSq_pos hq
  have hre : g q u u =
      4 / (1 - radiusSq q) ^ 2 * ((1 - radiusSq q) * radiusSq u + Quaternion.normSq (hInner q u)) := by
    simp only [g, hMetric, Quaternion.re_smul, Quaternion.re_add, smul_eq_mul]
    rw [show (hInner u u).re = radiusSq u by rw [hInner_self, Quaternion.re_coe]]
    rw [show (hInner u q * hInner q u).re = Quaternion.normSq (hInner q u) by
      rw [← hInner_star q u, re_star_mul_self]]
  rw [hre]
  have hcoef : 0 ≤ 4 / (1 - radiusSq q) ^ 2 := by positivity
  have hnn : 0 ≤ Quaternion.normSq (hInner q u) := Quaternion.normSq_nonneg
  have heq : 4 / (1 - radiusSq q) ^ 2 * ((1 - radiusSq q) * radiusSq u) =
      4 / (1 - radiusSq q) * radiusSq u := by field_simp [ha.ne']
  nlinarith

private theorem g_pos {n : ℕ} {q : QVec n} (hq : inBall q) {u : QVec n} (hu : u ≠ 0) :
    0 < g q u u := by
  have ha : 0 < 1 - radiusSq q := one_sub_radiusSq_pos hq
  have hr : 0 < radiusSq u := radiusSq_pos hu
  exact lt_of_lt_of_le (mul_pos (div_pos (by norm_num) ha) hr) (g_pos_bound hq u)

private theorem omega1_eq_imI {n : ℕ} (q u v : QVec n) :
    omega1 q u v = (hMetric q u v).imI := by
  rw [omega1, g, quatJ1_eq_mul, hMetric_mul_left, Quaternion.re_mul]
  simp [qI_re, qI_imI, qI_imJ, qI_imK]

private theorem omega2_eq_imJ {n : ℕ} (q u v : QVec n) :
    omega2 q u v = (hMetric q u v).imJ := by
  rw [omega2, g, quatJ2_eq_mul, hMetric_mul_left, Quaternion.re_mul]
  simp [qJ_re, qJ_imI, qJ_imJ, qJ_imK]

private theorem omega3_eq_neg_imK {n : ℕ} (q u v : QVec n) :
    omega3 q u v = -(hMetric q u v).imK := by
  rw [omega3, g, quatJ3_eq_mul, hMetric_mul_left, Quaternion.re_mul]
  simp [qK_re, qK_imI, qK_imJ, qK_imK]

private theorem omegaQ_eq_sub {n : ℕ} (q u v : QVec n) :
    omegaQ q u v = hMetric q u v - (g q u v : ℍ) :=
  q_ext (by simp [omegaQ, g]) (by simp [omegaQ, omega1_eq_imI])
    (by simp [omegaQ, omega2_eq_imJ]) (by simp [omegaQ, omega3_eq_neg_imK])

private theorem omega1_skew {n : ℕ} (q u v : QVec n) : omega1 q v u = -omega1 q u v := by
  rw [omega1_eq_imI, omega1_eq_imI, ← hMetric_star q u v]; simp

private theorem omega2_skew {n : ℕ} (q u v : QVec n) : omega2 q v u = -omega2 q u v := by
  rw [omega2_eq_imJ, omega2_eq_imJ, ← hMetric_star q u v]; simp

private theorem omega3_skew {n : ℕ} (q u v : QVec n) : omega3 q v u = -omega3 q u v := by
  rw [omega3_eq_neg_imK, omega3_eq_neg_imK, ← hMetric_star q u v]; simp

private theorem omega1_self {n : ℕ} (q u : QVec n) : omega1 q u u = 0 := by
  linarith [omega1_skew q u u]

private theorem omega2_self {n : ℕ} (q u : QVec n) : omega2 q u u = 0 := by
  linarith [omega2_skew q u u]

private theorem omega3_self {n : ℕ} (q u : QVec n) : omega3 q u u = 0 := by
  linarith [omega3_skew q u u]

private theorem normSq_qI : Quaternion.normSq qI = 1 := by
  rw [normSq_eq_sum_sq, qI_re, qI_imI, qI_imJ, qI_imK]; norm_num
private theorem normSq_qJ : Quaternion.normSq qJ = 1 := by
  rw [normSq_eq_sum_sq, qJ_re, qJ_imI, qJ_imJ, qJ_imK]; norm_num
private theorem normSq_qK : Quaternion.normSq qK = 1 := by
  rw [normSq_eq_sum_sq, qK_re, qK_imI, qK_imJ, qK_imK]; norm_num
private theorem normSq_neg_qK : Quaternion.normSq (-qK) = 1 := by
  rw [Quaternion.normSq_neg, normSq_qK]

private theorem omega1_J1 {n : ℕ} (q u v : QVec n) :
    omega1 q (quatJ1 u) (quatJ1 v) = omega1 q u v := by
  rw [omega1_eq_imI, omega1_eq_imI, quatJ1_eq_mul, quatJ1_eq_mul, hMetric_mul_both,
      Quaternion.imI_mul]
  simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    qI_re, qI_imI, qI_imJ, qI_imK]

private theorem omega2_J2 {n : ℕ} (q u v : QVec n) :
    omega2 q (quatJ2 u) (quatJ2 v) = omega2 q u v := by
  rw [omega2_eq_imJ, omega2_eq_imJ, quatJ2_eq_mul, quatJ2_eq_mul, hMetric_mul_both,
      Quaternion.imJ_mul]
  simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    qJ_re, qJ_imI, qJ_imJ, qJ_imK]

private theorem omega3_J3 {n : ℕ} (q u v : QVec n) :
    omega3 q (quatJ3 u) (quatJ3 v) = omega3 q u v := by
  rw [omega3_eq_neg_imK, omega3_eq_neg_imK, quatJ3_eq_mul, quatJ3_eq_mul, hMetric_mul_both,
      Quaternion.imK_mul]
  simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    qK_re, qK_imI, qK_imJ, qK_imK]

private theorem omega1_pos {n : ℕ} {q : QVec n} (hq : inBall q) {u : QVec n} (hu : u ≠ 0) :
    0 < omega1 q u (quatJ1 u) := by
  have heq : omega1 q u (quatJ1 u) = g q u u := by
    rw [omega1, quatJ1_eq_mul, g_mul_both q u u qI normSq_qI]
  rw [heq]; exact g_pos hq hu

private theorem omega2_pos {n : ℕ} {q : QVec n} (hq : inBall q) {u : QVec n} (hu : u ≠ 0) :
    0 < omega2 q u (quatJ2 u) := by
  have heq : omega2 q u (quatJ2 u) = g q u u := by
    rw [omega2, quatJ2_eq_mul, g_mul_both q u u qJ normSq_qJ]
  rw [heq]; exact g_pos hq hu

private theorem omega3_pos {n : ℕ} {q : QVec n} (hq : inBall q) {u : QVec n} (hu : u ≠ 0) :
    0 < omega3 q u (quatJ3 u) := by
  have heq : omega3 q u (quatJ3 u) = g q u u := by
    rw [omega3, quatJ3_eq_mul, g_mul_both q u u (-qK) normSq_neg_qK]
  rw [heq]; exact g_pos hq hu

private theorem re_star_omegaQ_mul {n : ℕ} (q a b c d : QVec n) :
    (star (omegaQ q a b) * omegaQ q c d).re =
      omega1 q a b * omega1 q c d + omega2 q a b * omega2 q c d +
      omega3 q a b * omega3 q c d := by
  rw [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
  change 0 * 0 - (-omega1 q a b) * omega1 q c d - (-omega2 q a b) * omega2 q c d -
      (-(-omega3 q a b)) * (-omega3 q c d) = _
  ring

private theorem kraines_eq_re_omegaQ {n : ℕ} (q v0 v1 v2 v3 : QVec n) :
    kraines q v0 v1 v2 v3 =
      (star (omegaQ q v0 v1) * omegaQ q v2 v3 -
        star (omegaQ q v0 v2) * omegaQ q v1 v3 +
        star (omegaQ q v0 v3) * omegaQ q v1 v2).re := by
  rw [Quaternion.re_add, Quaternion.re_sub, re_star_omegaQ_mul, re_star_omegaQ_mul,
      re_star_omegaQ_mul]
  simp only [kraines, wedge2]; ring

private theorem star_conj_mul_conj {μ x y : ℍ} (hμ : Quaternion.normSq μ = 1) :
    star (star μ * x * μ) * (star μ * y * μ) = star μ * (star x * y) * μ := by
  calc star (star μ * x * μ) * (star μ * y * μ)
      = (star μ * (star x * μ)) * (star μ * y * μ) := by simp only [star_mul, star_star]
    _ = star μ * star x * (μ * star μ) * y * μ := by simp only [mul_assoc]
    _ = star μ * star x * 1 * y * μ := by rw [normSq_eq_one_mul_star hμ]
    _ = star μ * (star x * y) * μ := by simp only [mul_one, mul_assoc]

private theorem kraines_of_omegaQ_conj {n : ℕ} {q q' : QVec n} {f : QVec n → QVec n}
    {μ : ℍ} (hμ : Quaternion.normSq μ = 1)
    (hω : ∀ u v, omegaQ q' (f u) (f v) = star μ * omegaQ q u v * μ)
    (v0 v1 v2 v3 : QVec n) :
    kraines q' (f v0) (f v1) (f v2) (f v3) = kraines q v0 v1 v2 v3 := by
  rw [kraines_eq_re_omegaQ, kraines_eq_re_omegaQ, hω, hω, hω, hω, hω, hω]
  rw [star_conj_mul_conj hμ, star_conj_mul_conj hμ, star_conj_mul_conj hμ]
  rw [show star μ * (star (omegaQ q v0 v1) * omegaQ q v2 v3) * μ -
      star μ * (star (omegaQ q v0 v2) * omegaQ q v1 v3) * μ +
      star μ * (star (omegaQ q v0 v3) * omegaQ q v1 v2) * μ =
      star μ * (star (omegaQ q v0 v1) * omegaQ q v2 v3 -
        star (omegaQ q v0 v2) * omegaQ q v1 v3 +
        star (omegaQ q v0 v3) * omegaQ q v1 v2) * μ by noncomm_ring]
  exact re_star_mul_mul μ _ hμ

private theorem kraines_skew_01 {n : ℕ} (q v0 v1 v2 v3 : QVec n) :
    kraines q v1 v0 v2 v3 = -kraines q v0 v1 v2 v3 := by
  simp only [kraines, wedge2, omega1_skew q v0 v1, omega2_skew q v0 v1, omega3_skew q v0 v1]
  ring

private theorem kraines_skew_12 {n : ℕ} (q v0 v1 v2 v3 : QVec n) :
    kraines q v0 v2 v1 v3 = -kraines q v0 v1 v2 v3 := by
  simp only [kraines, wedge2, omega1_skew q v1 v2, omega2_skew q v1 v2, omega3_skew q v1 v2]
  ring

private theorem kraines_skew_23 {n : ℕ} (q v0 v1 v2 v3 : QVec n) :
    kraines q v0 v1 v3 v2 = -kraines q v0 v1 v2 v3 := by
  simp only [kraines, wedge2, omega1_skew q v2 v3, omega2_skew q v2 v3, omega3_skew q v2 v3]
  ring

private theorem kraines_swap_02 {n : ℕ} (q v0 v1 v2 v3 : QVec n) :
    kraines q v2 v1 v0 v3 = -kraines q v0 v1 v2 v3 := by
  rw [kraines_skew_01 q v1 v2 v0 v3, kraines_skew_12 q v1 v0 v2 v3, kraines_skew_01 q v0 v1 v2 v3]
  ring

private theorem kraines_swap_13 {n : ℕ} (q v0 v1 v2 v3 : QVec n) :
    kraines q v0 v3 v2 v1 = -kraines q v0 v1 v2 v3 := by
  rw [kraines_skew_12 q v0 v2 v3 v1, kraines_skew_23 q v0 v2 v1 v3, kraines_skew_12 q v0 v1 v2 v3]
  ring

private theorem kraines_swap_03 {n : ℕ} (q v0 v1 v2 v3 : QVec n) :
    kraines q v3 v1 v2 v0 = -kraines q v0 v1 v2 v3 := by
  rw [kraines_skew_01 q v1 v3 v2 v0, kraines_swap_13 q v1 v0 v2 v3, kraines_skew_01 q v0 v1 v2 v3]
  ring

/-! ### Part 4: Full `Sp(n, 1)`-invariance via orthogonal projection -/

private noncomputable def projN1 {n : ℕ} (Q U : QPair n) : QPair n :=
  U - smulR Q ((hFormN1 Q Q)⁻¹ * hFormN1 Q U)

private theorem hFormN1_projN1 {n : ℕ} {Q U V : QPair n} (hQ : hFormN1 Q Q ≠ 0) :
    hFormN1 (projN1 Q U) (projN1 Q V) =
      hFormN1 U V - hFormN1 U Q * (hFormN1 Q Q)⁻¹ * hFormN1 Q V := by
  set α := (hFormN1 Q Q)⁻¹ * hFormN1 Q U
  set β := (hFormN1 Q Q)⁻¹ * hFormN1 Q V
  have hQself : star (hFormN1 Q Q) = hFormN1 Q Q := hFormN1_star Q Q
  have hαstar : star α = hFormN1 U Q * (hFormN1 Q Q)⁻¹ := by
    simp only [α, star_mul, star_inv₀, hQself, hFormN1_star]
  change hFormN1 (U - smulR Q α) (V - smulR Q β) = _
  rw [hFormN1_sub_left, hFormN1_sub_right, hFormN1_sub_right,
      hFormN1_smulR_right, hFormN1_smulR_left, hFormN1_smulR_left, hFormN1_smulR_right]
  have hcancel : star α * (hFormN1 Q Q * β) = star α * hFormN1 Q V := by
    simp only [β, ← mul_assoc, mul_inv_cancel₀ hQ, mul_one]
  rw [hcancel, hαstar]
  simp only [β, mul_assoc]
  abel

private theorem projN1_smulR_self {n : ℕ} {Q : QPair n} (hQ : hFormN1 Q Q ≠ 0) (a : ℍ) :
    projN1 Q (smulR Q a) = 0 := by
  simp only [projN1, hFormN1_smulR_right, ← mul_assoc, inv_mul_cancel₀ hQ, one_mul]
  exact sub_self _

private theorem projN1_sub {n : ℕ} (Q U V : QPair n) :
    projN1 Q (U - V) = projN1 Q U - projN1 Q V := by
  unfold projN1
  rw [hFormN1_sub_right, mul_sub]
  refine Prod.ext (funext fun j => ?_) ?_
  · change (U.1 j - V.1 j) - Q.1 j * (_ - _) = (U.1 j - Q.1 j * _) - (V.1 j - Q.1 j * _)
    rw [mul_sub]; abel
  · change (U.2 - V.2) - Q.2 * (_ - _) = (U.2 - Q.2 * _) - (V.2 - Q.2 * _)
    rw [mul_sub]; abel

private theorem projN1_smulR_arg {n : ℕ} (Q U : QPair n) (a : ℍ) :
    projN1 Q (smulR U a) = smulR (projN1 Q U) a := by
  unfold projN1
  rw [hFormN1_smulR_right]
  refine Prod.ext (funext fun j => ?_) ?_
  · change U.1 j * a - Q.1 j * ((hFormN1 Q Q)⁻¹ * (hFormN1 Q U * a)) =
      (U.1 j - Q.1 j * ((hFormN1 Q Q)⁻¹ * hFormN1 Q U)) * a
    rw [sub_mul, mul_assoc, mul_assoc]
  · change U.2 * a - Q.2 * ((hFormN1 Q Q)⁻¹ * (hFormN1 Q U * a)) =
      (U.2 - Q.2 * ((hFormN1 Q Q)⁻¹ * hFormN1 Q U)) * a
    rw [sub_mul, mul_assoc, mul_assoc]

private theorem projN1_smulR_base {n : ℕ} {Q : QPair n} {a : ℍ} (ha : a ≠ 0) (U : QPair n) :
    projN1 (smulR Q a) U = projN1 Q U := by
  have hsa : star a ≠ 0 := star_ne_zero.mpr ha
  unfold projN1
  rw [hFormN1_smulR_left, hFormN1_smulR_right, hFormN1_smulR_left]
  have heq : a * ((star a * (hFormN1 Q Q * a))⁻¹ * (star a * hFormN1 Q U)) =
      (hFormN1 Q Q)⁻¹ * hFormN1 Q U := by
    rw [mul_inv_rev, mul_inv_rev]
    calc a * ((a⁻¹ * (hFormN1 Q Q)⁻¹ * (star a)⁻¹) * (star a * hFormN1 Q U))
        = (a * a⁻¹) * (hFormN1 Q Q)⁻¹ * ((star a)⁻¹ * star a) * hFormN1 Q U := by
          simp only [mul_assoc]
      _ = (hFormN1 Q Q)⁻¹ * hFormN1 Q U := by
          rw [mul_inv_cancel₀ ha, inv_mul_cancel₀ hsa, one_mul, mul_one]
  refine Prod.ext (funext fun j => ?_) ?_
  · change U.1 j - Q.1 j * a * _ = U.1 j - Q.1 j * _
    rw [mul_assoc, heq]
  · change U.2 - Q.2 * a * _ = U.2 - Q.2 * _
    rw [mul_assoc, heq]

private theorem hFormN1_projN1_ball {n : ℕ} {q : QVec n} (hq : inBall q) (u v : QVec n) :
    hFormN1 (projN1 (q, 1) (u, 0)) (projN1 (q, 1) (v, 0)) =
      ((1 - radiusSq q) / 4) • hMetric q u v := by
  have ha : 0 < 1 - radiusSq q := one_sub_radiusSq_pos hq
  have hQeq : hFormN1 (q, (1 : ℍ)) (q, (1 : ℍ)) = ((-(1 - radiusSq q) : ℝ) : ℍ) := by
    rw [hFormN1_self, show Quaternion.normSq (1 : ℍ) = 1 by rw [map_one]]
    congr 1; ring
  have hQne : hFormN1 (q, (1 : ℍ)) (q, (1 : ℍ)) ≠ 0 := by
    intro h; rw [hQeq] at h
    have hr := congr_arg QuaternionAlgebra.re h
    rw [Quaternion.re_coe] at hr
    change -(1 - radiusSq q) = 0 at hr
    linarith
  rw [hFormN1_projN1 hQne, hQeq, ← Quaternion.coe_inv, inv_neg]
  simp only [hFormN1, star_zero, zero_mul, mul_zero, sub_zero]
  change hInner u v - hInner u q * ((-(1 - radiusSq q)⁻¹ : ℝ) : ℍ) * hInner q v =
    ((1 - radiusSq q) / 4) • ((4 / (1 - radiusSq q) ^ 2) •
      ((1 - radiusSq q) • hInner u v + hInner u q * hInner q v))
  rw [smul_smul, show (1 - radiusSq q) / 4 * (4 / (1 - radiusSq q) ^ 2) = (1 - radiusSq q)⁻¹ by
    field_simp [ha.ne']]
  have hcomm : hInner u q * ((-(1 - radiusSq q)⁻¹ : ℝ) : ℍ) * hInner q v =
      (-(1 - radiusSq q)⁻¹) • (hInner u q * hInner q v) := by
    rw [← Quaternion.coe_commutes, mul_assoc, Quaternion.coe_mul_eq_smul]
  rw [hcomm, smul_add, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, neg_smul, sub_neg_eq_add]

private theorem IsSpN1_projN1 {n : ℕ} {L : QPair n →ₗ[ℝ] QPair n} (hL : IsSpN1 L)
    (Q U : QPair n) :
    projN1 (L Q) (L U) = L (projN1 Q U) := by
  have hRlin : ∀ X a, L (smulR X a) = smulR (L X) a := hL.1
  simp only [projN1, map_sub, hRlin, hL.2]

private theorem IsSpN1_mobius_ball_and_denom {n : ℕ} {L : QPair n →ₗ[ℝ] QPair n}
    (hL : IsSpN1 L) {q : QVec n} (hq : inBall q) :
    (L (q, 1)).2 ≠ 0 ∧ inBall (mobius L q) ∧
    1 - radiusSq (mobius L q) = (1 - radiusSq q) / Quaternion.normSq (L (q, 1)).2 := by
  set y := L (q, 1)
  have heq : hFormN1 y y = hFormN1 (q, 1) (q, 1) := hL.2 (q, 1) (q, 1)
  have hre : radiusSq y.1 - Quaternion.normSq y.2 = radiusSq q - 1 := by
    have := congr_arg QuaternionAlgebra.re heq
    rw [hFormN1_self, hFormN1_self, Quaternion.re_coe, Quaternion.re_coe,
        show Quaternion.normSq (1 : ℍ) = 1 by rw [map_one]] at this
    exact this
  have ha : 0 < 1 - radiusSq q := one_sub_radiusSq_pos hq
  have hden_pos : 0 < Quaternion.normSq y.2 := by
    have := radiusSq_nonneg y.1; linarith
  have hden_ne : y.2 ≠ 0 := Quaternion.normSq_ne_zero.mp hden_pos.ne'
  have hrad : radiusSq (mobius L q) = radiusSq y.1 / Quaternion.normSq y.2 := by
    change radiusSq (fun j => y.1 j * y.2⁻¹) = _
    rw [radiusSq_mul_right, Quaternion.normSq_inv, div_eq_mul_inv]
  have h1sub : 1 - radiusSq (mobius L q) = (1 - radiusSq q) / Quaternion.normSq y.2 := by
    rw [hrad]; field_simp [hden_pos.ne']; linarith
  exact ⟨hden_ne, by rw [inBall]; linarith [div_pos ha hden_pos], h1sub⟩

private noncomputable def mobiusDerivLin {n : ℕ} (L : QPair n →ₗ[ℝ] QPair n)
    (q : QVec n) : QVec n →ₗ[ℝ] QVec n where
  toFun u := fun j => ((L (u, 0)).1 j - mobius L q j * (L (u, 0)).2) * (L (q, 1)).2⁻¹
  map_add' u v := by
    funext j
    have hadd : L (u + v, 0) = L (u, 0) + L (v, 0) := by
      rw [show ((u + v, (0 : ℍ)) : QPair n) = (u, 0) + (v, 0) by ext <;> simp, map_add]
    simp only [hadd, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    noncomm_ring
  map_smul' r u := by
    funext j
    have hsmul : L (r • u, 0) = r • L (u, 0) := by
      rw [show ((r • u, (0 : ℍ)) : QPair n) = r • (u, 0) from Prod.ext rfl (smul_zero r).symm,
          map_smul]
    simp only [hsmul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
    rw [mul_smul_comm r (mobius L q j) (L (u, 0)).2, ← smul_sub, smul_mul_assoc]

private theorem hasFDerivAt_mobius {n : ℕ} {L : QPair n →ₗ[ℝ] QPair n}
    (hL : IsSpN1 L) {q : QVec n} (hq : inBall q) :
    HasFDerivAt (mobius L) (LinearMap.toContinuousLinearMap (mobiusDerivLin L q)) q := by
  have hy2 : (L (q, 1)).2 ≠ 0 := (IsSpN1_mobius_ball_and_denom hL hq).1
  set CL := L.toContinuousLinearMap
  have hlin : HasFDerivAt (fun p : QVec n => L (p, 1))
      (CL.comp (ContinuousLinearMap.inl ℝ (QVec n) ℍ)) q := by
    have h1 : HasFDerivAt (fun p : QVec n => (p, (1 : ℍ)))
        (ContinuousLinearMap.inl ℝ (QVec n) ℍ) q :=
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const (1 : ℍ) q)
    exact CL.hasFDerivAt.comp q h1
  have hcomp_j : ∀ j : Fin n,
      HasFDerivAt (fun p : QVec n => mobius L p j)
        ((pCoord j).comp (LinearMap.toContinuousLinearMap (mobiusDerivLin L q))) q := by
    intro j
    have hfst : HasFDerivAt (fun p : QVec n => (L (p, 1)).1 j)
        (((pCoord j).comp (ContinuousLinearMap.fst ℝ (QVec n) ℍ)).comp
          (CL.comp (ContinuousLinearMap.inl ℝ (QVec n) ℍ))) q :=
      (((pCoord j).comp (ContinuousLinearMap.fst ℝ (QVec n) ℍ)).hasFDerivAt).comp q hlin
    have hsnd : HasFDerivAt (fun p : QVec n => (L (p, 1)).2)
        ((ContinuousLinearMap.snd ℝ (QVec n) ℍ).comp
          (CL.comp (ContinuousLinearMap.inl ℝ (QVec n) ℍ))) q :=
      ((ContinuousLinearMap.snd ℝ (QVec n) ℍ).hasFDerivAt).comp q hlin
    have hinv : HasFDerivAt (fun p : QVec n => (L (p, 1)).2⁻¹)
        ((-ContinuousLinearMap.mulLeftRight ℝ ℍ (L (q, 1)).2⁻¹ (L (q, 1)).2⁻¹).comp
          ((ContinuousLinearMap.snd ℝ (QVec n) ℍ).comp
            (CL.comp (ContinuousLinearMap.inl ℝ (QVec n) ℍ)))) q :=
      (hasFDerivAt_inv' (𝕜 := ℝ) hy2).comp q hsnd
    refine (hfst.mul' hinv).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    simp only [ContinuousLinearMap.comp_apply, pCoord, ContinuousLinearMap.proj_apply,
      add_apply, neg_apply, smul_apply, ContinuousLinearMap.mulLeftRight_apply,
      ContinuousLinearMap.inl_apply, LinearMap.coe_toContinuousLinearMap', mobiusDerivLin,
      LinearMap.coe_mk, AddHom.coe_mk, mobius, CL]
    dsimp only [ContinuousLinearMap.fst, ContinuousLinearMap.snd]
    change (L (q, 1)).1 j • (-((L (q, 1)).2⁻¹ * (L (u, 0)).2 * (L (q, 1)).2⁻¹)) +
        MulOpposite.op (L (q, 1)).2⁻¹ • (L (u, 0)).1 j =
      ((L (u, 0)).1 j - (L (q, 1)).1 j * (L (q, 1)).2⁻¹ * (L (u, 0)).2) * (L (q, 1)).2⁻¹
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      mul_neg, sub_mul, mul_assoc]
    abel
  have hpi : HasFDerivAt (fun p j => mobius L p j)
      (ContinuousLinearMap.pi fun j =>
        (pCoord j).comp (LinearMap.toContinuousLinearMap (mobiusDerivLin L q))) q :=
    hasFDerivAt_pi.mpr hcomp_j
  exact hpi.congr_fderiv (ContinuousLinearMap.ext fun u => funext fun j => rfl)

private theorem IsSpN1_invariance {n : ℕ} {L : QPair n →ₗ[ℝ] QPair n} (hL : IsSpN1 L)
    {q : QVec n} (hq : inBall q) :
    inBall (mobius L q) ∧
    (∃ μ : ℍ, Quaternion.normSq μ = 1 ∧
      ∀ u v, hMetric (mobius L q) (fderiv ℝ (mobius L) q u) (fderiv ℝ (mobius L) q v) =
        star μ * hMetric q u v * μ ∧
      omegaQ (mobius L q) (fderiv ℝ (mobius L) q u) (fderiv ℝ (mobius L) q v) =
        star μ * omegaQ q u v * μ) ∧
    (∀ u v, g (mobius L q) (fderiv ℝ (mobius L) q u) (fderiv ℝ (mobius L) q v) = g q u v) ∧
    (∀ v0 v1 v2 v3,
      kraines (mobius L q)
        (fderiv ℝ (mobius L) q v0) (fderiv ℝ (mobius L) q v1)
        (fderiv ℝ (mobius L) q v2) (fderiv ℝ (mobius L) q v3) =
      kraines q v0 v1 v2 v3) := by
  obtain ⟨hy2, hq', h1sub⟩ := IsSpN1_mobius_ball_and_denom hL hq
  set y := L (q, 1)
  have hden_pos : 0 < Quaternion.normSq y.2 := normSq_pos' hy2
  have ha : 0 < 1 - radiusSq q := one_sub_radiusSq_pos hq
  have ha' : 0 < 1 - radiusSq (mobius L q) := one_sub_radiusSq_pos hq'
  have hfderiv : ∀ u, fderiv ℝ (mobius L) q u =
      fun j => ((L (u, 0)).1 j - mobius L q j * (L (u, 0)).2) * y.2⁻¹ := by
    intro u; rw [(hasFDerivAt_mobius hL hq).fderiv]; rfl
  set P : QPair n := (mobius L q, 1)
  have hPeq : P = smulR y y.2⁻¹ := by
    refine Prod.ext rfl ?_
    simp [P, smulR, mul_inv_cancel₀ hy2]
  have hPQ : hFormN1 P P ≠ 0 := by
    intro h; rw [hFormN1_self] at h
    have hr := congr_arg QuaternionAlgebra.re h
    rw [Quaternion.re_coe, show Quaternion.normSq (1 : ℍ) = 1 by rw [map_one]] at hr
    change radiusSq (mobius L q) - 1 = 0 at hr
    linarith [show radiusSq (mobius L q) < 1 from hq']
  have hproj_eq : ∀ u, projN1 P (fderiv ℝ (mobius L) q u, 0) =
      smulR (L (projN1 (q, 1) (u, 0))) y.2⁻¹ := by
    intro u
    have hvec : (fderiv ℝ (mobius L) q u, (0 : ℍ)) =
        smulR (L (u, 0) - smulR P (L (u, 0)).2) y.2⁻¹ := by
      refine Prod.ext (funext fun j => ?_) ?_
      · simp [hfderiv u, smulR, P]
      · simp [smulR, P]
    rw [hvec, projN1_smulR_arg, projN1_sub, projN1_smulR_self hPQ, sub_zero,
        hPeq, projN1_smulR_base (inv_ne_zero hy2), IsSpN1_projN1 hL]
  set μ : ℍ := ‖y.2‖ • y.2⁻¹
  have hμ : Quaternion.normSq μ = 1 := by
    rw [Quaternion.normSq_smul, Quaternion.normSq_inv,
        show ‖y.2‖ ^ 2 = Quaternion.normSq y.2 by rw [sq, Quaternion.normSq_eq_norm_mul_self]]
    exact mul_inv_cancel₀ hden_pos.ne'
  have hhMetric : ∀ u v, hMetric (mobius L q) (fderiv ℝ (mobius L) q u) (fderiv ℝ (mobius L) q v) =
      star μ * hMetric q u v * μ := by
    intro u v
    have h1 := hFormN1_projN1_ball hq' (fderiv ℝ (mobius L) q u) (fderiv ℝ (mobius L) q v)
    rw [hproj_eq u, hproj_eq v, hFormN1_smulR_left, hFormN1_smulR_right, hL.2,
        hFormN1_projN1_ball hq u v] at h1
    have h2 : hMetric (mobius L q) (fderiv ℝ (mobius L) q u) (fderiv ℝ (mobius L) q v) =
        (4 / (1 - radiusSq (mobius L q)) * ((1 - radiusSq q) / 4)) •
          (star y.2⁻¹ * hMetric q u v * y.2⁻¹) := by
      have hc := congr_arg ((4 / (1 - radiusSq (mobius L q))) • ·) h1
      rw [smul_smul, show 4 / (1 - radiusSq (mobius L q)) *
        ((1 - radiusSq (mobius L q)) / 4) = 1 by field_simp [ha'.ne'], one_smul] at hc
      rw [← hc, smul_mul_assoc ((1 - radiusSq q) / 4) (hMetric q u v) y.2⁻¹,
          mul_smul_comm ((1 - radiusSq q) / 4) (star y.2⁻¹) (hMetric q u v * y.2⁻¹),
          smul_smul, mul_assoc]
    rw [h2, h1sub]
    have hscal : 4 / ((1 - radiusSq q) / Quaternion.normSq y.2) * ((1 - radiusSq q) / 4) =
        Quaternion.normSq y.2 := by field_simp [ha.ne', hden_pos.ne']
    rw [hscal, show μ = ‖y.2‖ • y.2⁻¹ from rfl, star_real_smul,
        smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
        Quaternion.normSq_eq_norm_mul_self]
  have hω : ∀ u v, omegaQ (mobius L q) (fderiv ℝ (mobius L) q u) (fderiv ℝ (mobius L) q v) =
      star μ * omegaQ q u v * μ := by
    intro u v
    rw [omegaQ_eq_sub, omegaQ_eq_sub, hhMetric u v]
    have hg : g (mobius L q) (fderiv ℝ (mobius L) q u) (fderiv ℝ (mobius L) q v) = g q u v := by
      simp only [g, hhMetric u v, re_star_mul_mul μ _ hμ]
    rw [hg, mul_sub, sub_mul]
    congr 1
    rw [← Quaternion.coe_commutes, mul_assoc, normSq_eq_one_star_mul hμ, mul_one]
  have hg : ∀ u v, g (mobius L q) (fderiv ℝ (mobius L) q u) (fderiv ℝ (mobius L) q v) = g q u v := by
    intro u v; simp only [g, hhMetric u v, re_star_mul_mul μ _ hμ]
  refine ⟨hq', ⟨μ, hμ, fun u v => ⟨hhMetric u v, hω u v⟩⟩, hg,
    fun v0 v1 v2 v3 => kraines_of_omegaQ_conj hμ hω v0 v1 v2 v3⟩

/-! ### Part 5: Non-closedness of individual 2-forms `ω_1, ω_2, ω_3` -/

private noncomputable def singleE {n : ℕ} (hn : 0 < n) (a : ℍ) : QVec n :=
  fun j => if j = ⟨0, hn⟩ then a else 0

private theorem radiusSq_singleE {n : ℕ} (hn : 0 < n) (a : ℍ) :
    radiusSq (singleE hn a) = Quaternion.normSq a := by
  unfold radiusSq singleE
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem hInner_singleE {n : ℕ} (hn : 0 < n) (a b : ℍ) :
    hInner (singleE hn a) (singleE hn b) = star a * b := by
  unfold hInner singleE
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro c _ hc; simp [hc]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem hMetric_singleE {n : ℕ} (hn : 0 < n) (q0 u0 v0 : ℍ) :
    hMetric (singleE hn q0) (singleE hn u0) (singleE hn v0) =
      (4 / (1 - Quaternion.normSq q0) ^ 2) • (star u0 * v0) := by
  simp only [hMetric, radiusSq_singleE, hInner_singleE]
  congr 1
  have hassoc : star u0 * q0 * (star q0 * v0) = (Quaternion.normSq q0) • (star u0 * v0) := by
    calc star u0 * q0 * (star q0 * v0)
        = star u0 * (q0 * star q0) * v0 := by noncomm_ring
      _ = star u0 * ((Quaternion.normSq q0 : ℝ) : ℍ) * v0 := by rw [Quaternion.self_mul_star]
      _ = star u0 * (((Quaternion.normSq q0 : ℝ) : ℍ) * v0) := mul_assoc _ _ _
      _ = star u0 * (Quaternion.normSq q0 • v0) := by rw [Quaternion.coe_mul_eq_smul]
      _ = Quaternion.normSq q0 • (star u0 * v0) := mul_smul_comm _ _ _
  rw [hassoc, ← add_smul, show 1 - Quaternion.normSq q0 + Quaternion.normSq q0 = 1 by ring,
      one_smul]

private theorem hasDerivAt_radial {r s : ℝ} (hr : r ^ 2 < 1) :
    HasDerivAt (fun t : ℝ => 4 / (1 - (r + t * s) ^ 2) ^ 2)
      (16 * r * s / (1 - r ^ 2) ^ 3) 0 := by
  have ha : 1 - r ^ 2 ≠ 0 := by linarith
  have hlin : HasDerivAt (fun t : ℝ => r + t * s) s 0 :=
    ((hasDerivAt_const (0 : ℝ) r).add ((hasDerivAt_id (0 : ℝ)).mul_const s)).congr_deriv (by ring)
  have hsq : HasDerivAt (fun t : ℝ => 1 - (r + t * s) ^ 2) (-(2 * r * s)) 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hlin.pow 2)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ => (1 - (r + t * s) ^ 2) ^ 2)
      (2 * (1 - r ^ 2) * (-(2 * r * s))) 0 :=
    (hsq.pow 2).congr_deriv (by ring)
  exact ((hasDerivAt_const (0 : ℝ) (4 : ℝ)).div hden (by simpa using pow_ne_zero 2 ha)).congr_deriv
    (by field_simp [ha]; ring)

private theorem fderiv_line_eq_deriv {n : ℕ} (f : QVec n → ℝ) (q v : QVec n)
    (hf : DifferentiableAt ℝ f q) :
    fderiv ℝ f q v = deriv (fun t : ℝ => f (q + t • v)) 0 := by
  have hcomp : HasDerivAt (fun t : ℝ => f (q + t • v)) (fderiv ℝ f q v) 0 := by
    have h0 : q + (0 : ℝ) • v = q := by simp
    have hg : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
      have hg_j : ∀ j : Fin n, HasDerivAt (fun t : ℝ => q j + t • v j) (v j) 0 := fun j => by
        have hsm : HasDerivAt (fun t : ℝ => t • v j) ((1 : ℝ) • v j) 0 :=
          (hasDerivAt_id (0 : ℝ)).smul_const (v j)
        rw [one_smul] at hsm
        exact hsm.const_add (q j)
      exact hasDerivAt_pi.mpr hg_j
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (h0.symm ▸ hf.hasFDerivAt) hg
  exact hcomp.deriv.symm

private theorem diffAt_radiusSq {n : ℕ} (q : QVec n) :
    DifferentiableAt ℝ (fun p : QVec n => radiusSq p) q := by
  unfold radiusSq
  refine DifferentiableAt.fun_sum fun j _ => ?_
  have hj : DifferentiableAt ℝ (fun p : QVec n => p j) q := differentiableAt_apply j q
  have hst : DifferentiableAt ℝ (fun p : QVec n => star (p j)) q :=
    pStar.differentiableAt.comp q hj
  have hmul : DifferentiableAt ℝ (fun p : QVec n => p j * star (p j)) q := hj.mul hst
  exact pRe.differentiableAt.comp q hmul

private theorem diffAt_hMetric {n : ℕ} {q : QVec n} (hq : inBall q) (u v : QVec n) :
    DifferentiableAt ℝ (fun p : QVec n => hMetric p u v) q := by
  have ha : 1 - radiusSq q ≠ 0 := (one_sub_radiusSq_pos hq).ne'
  have h1sub : DifferentiableAt ℝ (fun p : QVec n => 1 - radiusSq p) q :=
    (differentiableAt_const (1 : ℝ)).sub (diffAt_radiusSq q)
  have hsq : DifferentiableAt ℝ (fun p : QVec n => (1 - radiusSq p) ^ 2) q := by
    rw [show (fun p : QVec n => (1 - radiusSq p) ^ 2) = fun p => (1 - radiusSq p) * (1 - radiusSq p) by
      funext p; ring]
    exact h1sub.mul h1sub
  have hcoef : DifferentiableAt ℝ (fun p : QVec n => 4 / (1 - radiusSq p) ^ 2) q := by
    rw [show (fun p : QVec n => 4 / (1 - radiusSq p) ^ 2) =
        fun p => (4 : ℝ) * ((1 - radiusSq p) ^ 2)⁻¹ by funext p; ring]
    exact (differentiableAt_const (4 : ℝ)).mul (hsq.inv (pow_ne_zero 2 ha))
  have huq : DifferentiableAt ℝ (fun p : QVec n => hInner u p) q := by
    unfold hInner
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (differentiableAt_const (star (u j))).mul (differentiableAt_apply j q)
  have hqv : DifferentiableAt ℝ (fun p : QVec n => hInner p v) q := by
    unfold hInner
    refine DifferentiableAt.fun_sum fun j _ => ?_
    have hst : DifferentiableAt ℝ (fun p : QVec n => star (p j)) q :=
      pStar.differentiableAt.comp q (differentiableAt_apply j q)
    exact hst.mul (differentiableAt_const (v j))
  exact hcoef.smul ((h1sub.smul (differentiableAt_const (hInner u v))).add (huq.mul hqv))

private theorem diffAt_omega1 {n : ℕ} {q : QVec n} (hq : inBall q) (u v : QVec n) :
    DifferentiableAt ℝ (fun p : QVec n => omega1 p u v) q := by
  rw [show (fun p : QVec n => omega1 p u v) = fun p => pImI (hMetric p u v) from
    funext fun p => omega1_eq_imI p u v]
  exact pImI.differentiableAt.comp q (diffAt_hMetric hq u v)

private theorem diffAt_omega2 {n : ℕ} {q : QVec n} (hq : inBall q) (u v : QVec n) :
    DifferentiableAt ℝ (fun p : QVec n => omega2 p u v) q := by
  rw [show (fun p : QVec n => omega2 p u v) = fun p => pImJ (hMetric p u v) from
    funext fun p => omega2_eq_imJ p u v]
  exact pImJ.differentiableAt.comp q (diffAt_hMetric hq u v)

private theorem diffAt_omega3 {n : ℕ} {q : QVec n} (hq : inBall q) (u v : QVec n) :
    DifferentiableAt ℝ (fun p : QVec n => omega3 p u v) q := by
  rw [show (fun p : QVec n => omega3 p u v) = fun p => pNegImK (hMetric p u v) from
    funext fun p => omega3_eq_neg_imK p u v]
  exact pNegImK.differentiableAt.comp q (diffAt_hMetric hq u v)

private theorem singleE_line {n : ℕ} (hn : 0 < n) (a b : ℍ) (t : ℝ) :
    singleE hn a + t • singleE hn b = singleE hn (a + t • b) := by
  funext j; simp only [singleE, Pi.add_apply, Pi.smul_apply]
  split_ifs <;> simp

private theorem normSq_half_add_smul {e : ℍ} (he : Quaternion.normSq e = 1) (t : ℝ) :
    Quaternion.normSq ((1/2 : ℝ) • e + t • e) = (1/2 + t * 1) ^ 2 := by
  rw [← add_smul, Quaternion.normSq_smul, he]; ring

private theorem exists_extDeriv2_omega1_ne {n : ℕ} (hn : 0 < n) :
    ∃ q v0 v1 v2 : QVec n, inBall q ∧ extDeriv2 omega1 q v0 v1 v2 ≠ 0 := by
  have hq : inBall (singleE hn ((1/2 : ℝ) • qK)) := by
    rw [inBall, radiusSq_singleE, Quaternion.normSq_smul, normSq_qK]; norm_num
  refine ⟨singleE hn ((1/2 : ℝ) • qK), singleE hn qK, singleE hn 1, singleE hn qI, hq, ?_⟩
  rw [extDeriv2,
      fderiv_line_eq_deriv _ _ _ (diffAt_omega1 hq _ _),
      fderiv_line_eq_deriv _ _ _ (diffAt_omega1 hq _ _),
      fderiv_line_eq_deriv _ _ _ (diffAt_omega1 hq _ _)]
  have h1 : (fun t : ℝ => omega1 (singleE hn ((1/2 : ℝ) • qK) + t • singleE hn qK)
      (singleE hn 1) (singleE hn qI)) = fun t => 4 / (1 - (1/2 + t * 1) ^ 2) ^ 2 := by
    funext t
    rw [singleE_line, omega1_eq_imI, hMetric_singleE, normSq_half_add_smul normSq_qK,
        star_one, one_mul, Quaternion.imI_smul, qI_imI, smul_eq_mul, mul_one]
  have h2 : (fun t : ℝ => omega1 (singleE hn ((1/2 : ℝ) • qK) + t • singleE hn 1)
      (singleE hn qK) (singleE hn qI)) = fun _ => 0 := by
    funext t
    rw [singleE_line, omega1_eq_imI, hMetric_singleE, Quaternion.imI_smul,
        Quaternion.imI_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, qK_re, qK_imI, qK_imJ, qK_imK, qI_re, qI_imI, qI_imJ, qI_imK]
    simp
  have h3 : (fun t : ℝ => omega1 (singleE hn ((1/2 : ℝ) • qK) + t • singleE hn qI)
      (singleE hn qK) (singleE hn 1)) = fun _ => 0 := by
    funext t
    rw [singleE_line, omega1_eq_imI, hMetric_singleE, mul_one, Quaternion.imI_smul,
        Quaternion.imI_star, qK_imI]
    simp
  rw [h1, h2, h3, (hasDerivAt_radial (r := 1/2) (s := 1) (by norm_num)).deriv,
      deriv_const 0 (0 : ℝ)]
  norm_num

private theorem exists_extDeriv2_omega2_ne {n : ℕ} (hn : 0 < n) :
    ∃ q v0 v1 v2 : QVec n, inBall q ∧ extDeriv2 omega2 q v0 v1 v2 ≠ 0 := by
  have hq : inBall (singleE hn ((1/2 : ℝ) • qK)) := by
    rw [inBall, radiusSq_singleE, Quaternion.normSq_smul, normSq_qK]; norm_num
  refine ⟨singleE hn ((1/2 : ℝ) • qK), singleE hn qK, singleE hn 1, singleE hn qJ, hq, ?_⟩
  rw [extDeriv2,
      fderiv_line_eq_deriv _ _ _ (diffAt_omega2 hq _ _),
      fderiv_line_eq_deriv _ _ _ (diffAt_omega2 hq _ _),
      fderiv_line_eq_deriv _ _ _ (diffAt_omega2 hq _ _)]
  have h1 : (fun t : ℝ => omega2 (singleE hn ((1/2 : ℝ) • qK) + t • singleE hn qK)
      (singleE hn 1) (singleE hn qJ)) = fun t => 4 / (1 - (1/2 + t * 1) ^ 2) ^ 2 := by
    funext t
    rw [singleE_line, omega2_eq_imJ, hMetric_singleE, normSq_half_add_smul normSq_qK,
        star_one, one_mul, Quaternion.imJ_smul, qJ_imJ, smul_eq_mul, mul_one]
  have h2 : (fun t : ℝ => omega2 (singleE hn ((1/2 : ℝ) • qK) + t • singleE hn 1)
      (singleE hn qK) (singleE hn qJ)) = fun _ => 0 := by
    funext t
    rw [singleE_line, omega2_eq_imJ, hMetric_singleE, Quaternion.imJ_smul,
        Quaternion.imJ_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, qK_re, qK_imI, qK_imJ, qK_imK, qJ_re, qJ_imI, qJ_imJ, qJ_imK]
    simp
  have h3 : (fun t : ℝ => omega2 (singleE hn ((1/2 : ℝ) • qK) + t • singleE hn qJ)
      (singleE hn qK) (singleE hn 1)) = fun _ => 0 := by
    funext t
    rw [singleE_line, omega2_eq_imJ, hMetric_singleE, mul_one, Quaternion.imJ_smul,
        Quaternion.imJ_star, qK_imJ]
    simp
  rw [h1, h2, h3, (hasDerivAt_radial (r := 1/2) (s := 1) (by norm_num)).deriv,
      deriv_const 0 (0 : ℝ)]
  norm_num

private theorem exists_extDeriv2_omega3_ne {n : ℕ} (hn : 0 < n) :
    ∃ q v0 v1 v2 : QVec n, inBall q ∧ extDeriv2 omega3 q v0 v1 v2 ≠ 0 := by
  have hq : inBall (singleE hn ((1/2 : ℝ) • qI)) := by
    rw [inBall, radiusSq_singleE, Quaternion.normSq_smul, normSq_qI]; norm_num
  refine ⟨singleE hn ((1/2 : ℝ) • qI), singleE hn qI, singleE hn 1, singleE hn qK, hq, ?_⟩
  rw [extDeriv2,
      fderiv_line_eq_deriv _ _ _ (diffAt_omega3 hq _ _),
      fderiv_line_eq_deriv _ _ _ (diffAt_omega3 hq _ _),
      fderiv_line_eq_deriv _ _ _ (diffAt_omega3 hq _ _)]
  have h1 : (fun t : ℝ => omega3 (singleE hn ((1/2 : ℝ) • qI) + t • singleE hn qI)
      (singleE hn 1) (singleE hn qK)) = fun t => -(4 / (1 - (1/2 + t * 1) ^ 2) ^ 2) := by
    funext t
    rw [singleE_line, omega3_eq_neg_imK, hMetric_singleE, normSq_half_add_smul normSq_qI,
        star_one, one_mul, Quaternion.imK_smul, qK_imK, smul_eq_mul, mul_one]
  have h2 : (fun t : ℝ => omega3 (singleE hn ((1/2 : ℝ) • qI) + t • singleE hn 1)
      (singleE hn qI) (singleE hn qK)) = fun _ => 0 := by
    funext t
    rw [singleE_line, omega3_eq_neg_imK, hMetric_singleE, Quaternion.imK_smul,
        Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
        Quaternion.imK_star, qI_re, qI_imI, qI_imJ, qI_imK, qK_re, qK_imI, qK_imJ, qK_imK]
    simp
  have h3 : (fun t : ℝ => omega3 (singleE hn ((1/2 : ℝ) • qI) + t • singleE hn qK)
      (singleE hn qI) (singleE hn 1)) = fun _ => 0 := by
    funext t
    rw [singleE_line, omega3_eq_neg_imK, hMetric_singleE, mul_one, Quaternion.imK_smul,
        Quaternion.imK_star, qI_imK]
    simp
  have h1neg : HasDerivAt (fun t : ℝ => -(4 / (1 - (1/2 + t * 1) ^ 2) ^ 2))
      (-(16 * (1/2) * 1 / (1 - (1/2) ^ 2) ^ 3)) 0 :=
    (hasDerivAt_radial (r := 1/2) (s := 1) (by norm_num)).neg
  rw [h1, h2, h3, h1neg.deriv, deriv_const 0 (0 : ℝ)]
  norm_num

/-! ### Part 6: Closedness of the Kraines 4-form `d(kraines) = 0` -/

private theorem hasFDerivAt_hMetric_zero {n : ℕ} (u v : QVec n) :
    HasFDerivAt (fun p : QVec n => hMetric p u v) (0 : QVec n →L[ℝ] ℍ) 0 := by
  have hrad : HasFDerivAt (fun p : QVec n => radiusSq p) (0 : QVec n →L[ℝ] ℝ) 0 := by
    have hsum : HasFDerivAt (fun p : QVec n => ∑ j : Fin n, Quaternion.normSq (p j))
        (∑ _j : Fin n, (0 : QVec n →L[ℝ] ℝ)) 0 := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hj : HasFDerivAt (fun p : QVec n => p j) (pCoord j) 0 := (pCoord j).hasFDerivAt
      have hst : HasFDerivAt (fun p : QVec n => star (p j)) (pStar.comp (pCoord j)) 0 :=
        pStar.hasFDerivAt.comp 0 hj
      have hmul : HasFDerivAt (fun p : QVec n => p j * star (p j)) (0 : QVec n →L[ℝ] ℍ) 0 :=
        (hj.mul' hst).congr_fderiv (ContinuousLinearMap.ext fun x => by simp)
      exact (pRe.hasFDerivAt.comp 0 hmul).congr_fderiv (ContinuousLinearMap.ext fun x => by simp)
    exact hsum.congr_fderiv (ContinuousLinearMap.ext fun x => by simp)
  have h1sub : HasFDerivAt (fun p : QVec n => 1 - radiusSq p) (0 : QVec n →L[ℝ] ℝ) 0 :=
    ((hasFDerivAt_const (1 : ℝ) (0 : QVec n)).sub hrad).congr_fderiv
      (ContinuousLinearMap.ext fun x => by simp)
  have hcoef : HasFDerivAt (fun p : QVec n => 4 / (1 - radiusSq p) ^ 2) (0 : QVec n →L[ℝ] ℝ) 0 := by
    have hsq : HasFDerivAt (fun p : QVec n => (1 - radiusSq p) * (1 - radiusSq p)) (0 : QVec n →L[ℝ] ℝ) 0 :=
      (h1sub.mul h1sub).congr_fderiv (ContinuousLinearMap.ext fun x => by simp)
    have hsq' : HasFDerivAt (fun p : QVec n => (1 - radiusSq p) ^ 2) (0 : QVec n →L[ℝ] ℝ) 0 := by
      convert hsq using 1; funext p; ring
    have hinv : HasFDerivAt (fun p : QVec n => ((1 - radiusSq p) ^ 2)⁻¹) (0 : QVec n →L[ℝ] ℝ) 0 :=
      ((hasFDerivAt_inv (by simp [radiusSq] : (1 - radiusSq (0 : QVec n)) ^ 2 ≠ 0)).comp 0 hsq').congr_fderiv
        (ContinuousLinearMap.ext fun x => by simp)
    have hmul : HasFDerivAt (fun p : QVec n => (4 : ℝ) * ((1 - radiusSq p) ^ 2)⁻¹)
        (0 : QVec n →L[ℝ] ℝ) 0 :=
      ((hasFDerivAt_const (4 : ℝ) (0 : QVec n)).mul hinv).congr_fderiv
        (ContinuousLinearMap.ext fun x => by simp)
    convert hmul using 1; funext p; ring
  have hup : HasFDerivAt (fun p : QVec n => hInner u p)
      (∑ j : Fin n, (ContinuousLinearMap.mul ℝ ℍ (star (u j))).comp (pCoord j)) 0 := by
    unfold hInner
    refine HasFDerivAt.fun_sum fun j _ => ?_
    exact (ContinuousLinearMap.mul ℝ ℍ (star (u j))).hasFDerivAt.comp 0 (pCoord j).hasFDerivAt
  have hpv : HasFDerivAt (fun p : QVec n => hInner p v)
      (∑ j : Fin n, ((ContinuousLinearMap.mul ℝ ℍ).flip (v j)).comp (pStar.comp (pCoord j))) 0 := by
    unfold hInner
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have hst : HasFDerivAt (fun p : QVec n => star (p j)) (pStar.comp (pCoord j)) 0 :=
      pStar.hasFDerivAt.comp 0 (pCoord j).hasFDerivAt
    exact ((ContinuousLinearMap.mul ℝ ℍ).flip (v j)).hasFDerivAt.comp 0 hst
  have hprod : HasFDerivAt (fun p : QVec n => hInner u p * hInner p v) (0 : QVec n →L[ℝ] ℍ) 0 :=
    (hup.mul' hpv).congr_fderiv (ContinuousLinearMap.ext fun x => by
      change hInner u 0 * _ + _ * hInner 0 v = 0
      rw [hInner_zero_right, hInner_zero_left, zero_mul, mul_zero, add_zero])
  have hinner : HasFDerivAt
      (fun p : QVec n => (1 - radiusSq p) • hInner u v + hInner u p * hInner p v)
      (0 : QVec n →L[ℝ] ℍ) 0 :=
    ((h1sub.smul_const (hInner u v)).add hprod).congr_fderiv (ContinuousLinearMap.ext fun x => by simp)
  exact (hcoef.smul hinner).congr_fderiv (ContinuousLinearMap.ext fun x => by simp)

private theorem hasFDerivAt_omega_zero {n : ℕ} (u v : QVec n) :
    HasFDerivAt (fun p : QVec n => omega1 p u v) (0 : QVec n →L[ℝ] ℝ) 0 ∧
    HasFDerivAt (fun p : QVec n => omega2 p u v) (0 : QVec n →L[ℝ] ℝ) 0 ∧
    HasFDerivAt (fun p : QVec n => omega3 p u v) (0 : QVec n →L[ℝ] ℝ) 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun p : QVec n => omega1 p u v) = fun p => pImI (hMetric p u v) from
      funext fun p => omega1_eq_imI p u v]
    exact (pImI.hasFDerivAt.comp 0 (hasFDerivAt_hMetric_zero u v)).congr_fderiv (by ext x; simp)
  · rw [show (fun p : QVec n => omega2 p u v) = fun p => pImJ (hMetric p u v) from
      funext fun p => omega2_eq_imJ p u v]
    exact (pImJ.hasFDerivAt.comp 0 (hasFDerivAt_hMetric_zero u v)).congr_fderiv (by ext x; simp)
  · rw [show (fun p : QVec n => omega3 p u v) = fun p => pNegImK (hMetric p u v) from
      funext fun p => omega3_eq_neg_imK p u v]
    exact (pNegImK.hasFDerivAt.comp 0 (hasFDerivAt_hMetric_zero u v)).congr_fderiv (by ext x; simp)

private theorem hasFDerivAt_kraines_zero {n : ℕ} (v0 v1 v2 v3 : QVec n) :
    HasFDerivAt (fun p : QVec n => kraines p v0 v1 v2 v3) (0 : QVec n →L[ℝ] ℝ) 0 := by
  have hw : ∀ w : QVec n → QVec n → QVec n → ℝ,
      (∀ u v, HasFDerivAt (fun p => w p u v) (0 : QVec n →L[ℝ] ℝ) 0) →
      HasFDerivAt (fun p => wedge2 w p v0 v1 v2 v3) (0 : QVec n →L[ℝ] ℝ) 0 := by
    intro w hwd
    unfold wedge2
    have t1 : HasFDerivAt (fun p => w p v0 v1 * w p v2 v3) (0 : QVec n →L[ℝ] ℝ) 0 :=
      ((hwd v0 v1).mul (hwd v2 v3)).congr_fderiv (by ext x; simp)
    have t2 : HasFDerivAt (fun p => w p v0 v2 * w p v1 v3) (0 : QVec n →L[ℝ] ℝ) 0 :=
      ((hwd v0 v2).mul (hwd v1 v3)).congr_fderiv (by ext x; simp)
    have t3 : HasFDerivAt (fun p => w p v0 v3 * w p v1 v2) (0 : QVec n →L[ℝ] ℝ) 0 :=
      ((hwd v0 v3).mul (hwd v1 v2)).congr_fderiv (by ext x; simp)
    exact ((t1.sub t2).add t3).congr_fderiv (by ext x; simp)
  unfold kraines
  have s1 := hw omega1 fun u v => (hasFDerivAt_omega_zero u v).1
  have s2 := hw omega2 fun u v => (hasFDerivAt_omega_zero u v).2.1
  have s3 := hw omega3 fun u v => (hasFDerivAt_omega_zero u v).2.2
  exact ((s1.add s2).add s3).congr_fderiv (by ext x; simp)

private theorem extDeriv4_kraines_zero {n : ℕ} (v0 v1 v2 v3 v4 : QVec n) :
    extDeriv4 kraines 0 v0 v1 v2 v3 v4 = 0 := by
  simp only [extDeriv4, (hasFDerivAt_kraines_zero _ _ _ _).fderiv, zero_apply, sub_zero, add_zero]

private noncomputable def transv {n : ℕ} (q : QVec n) : QPair n →ₗ[ℝ] QPair n :=
  let s := Real.sqrt (1 - radiusSq q)
  let c := (s * (1 + s))⁻¹
  let d := s⁻¹
  { toFun := fun U =>
      (fun j => U.1 j + q j * (c • hInner q U.1 + d • U.2), d • (hInner q U.1 + U.2))
    map_add' := fun U V => by
      refine Prod.ext (funext fun j => ?_) ?_
      · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, hInner_add_right, smul_add, mul_add]
        abel
      · simp only [Prod.fst_add, Prod.snd_add, hInner_add_right, smul_add]; abel
    map_smul' := fun r U => by
      refine Prod.ext (funext fun j => ?_) ?_
      · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hInner_smul_real_right,
          RingHom.id_apply, smul_add]
        rw [smul_comm c r, smul_comm d r, ← smul_add, mul_smul_comm]
      · simp only [Prod.smul_fst, Prod.smul_snd, hInner_smul_real_right,
          RingHom.id_apply, smul_add]
        rw [smul_comm d r, smul_comm d r] }

private theorem transv_isSpN1 {n : ℕ} {q : QVec n} (hq : inBall q) :
    IsSpN1 (transv q) := by
  set s := Real.sqrt (1 - radiusSq q)
  have ha : 0 < 1 - radiusSq q := one_sub_radiusSq_pos hq
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ha
  have hs_sq : s ^ 2 = 1 - radiusSq q := Real.sq_sqrt ha.le
  have hr_sq : radiusSq q = 1 - s ^ 2 := by linarith
  have hs1 : 0 < 1 + s := by linarith
  set c : ℝ := (s * (1 + s))⁻¹
  set d : ℝ := s⁻¹
  constructor
  · intro U a
    refine Prod.ext (funext fun j => ?_) ?_
    · change U.1 j * a + q j * (c • hInner q (fun k => U.1 k * a) + d • (U.2 * a)) =
        (U.1 j + q j * (c • hInner q U.1 + d • U.2)) * a
      rw [hInner_mul_right, add_mul, mul_assoc, add_mul, smul_mul_assoc, smul_mul_assoc]
    · change d • (hInner q (fun k => U.1 k * a) + U.2 * a) =
        d • (hInner q U.1 + U.2) * a
      rw [hInner_mul_right, ← add_mul, smul_mul_assoc]
  · intro U V
    change hInner (fun j => U.1 j + q j * (c • hInner q U.1 + d • U.2))
        (fun j => V.1 j + q j * (c • hInner q V.1 + d • V.2)) -
        star (d • (hInner q U.1 + U.2)) * (d • (hInner q V.1 + V.2)) =
      hInner U.1 V.1 - star U.2 * V.2
    set α := c • hInner q U.1 + d • U.2
    set β := c • hInner q V.1 + d • V.2
    rw [hInner_mul_right_add, hInner_add_mul_right, hInner_add_mul_right,
        hInner_self, star_real_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
    have hq_mid : star α * ((radiusSq q : ℍ) * β) = radiusSq q • (star α * β) := by
      rw [Quaternion.coe_mul_eq_smul, mul_smul_comm]
    rw [mul_add (star α), hq_mid, show hInner U.1 q = star (hInner q U.1) by rw [hInner_star]]
    set x := hInner q U.1
    set y := hInner q V.1
    set u0 := U.2
    set v0 := V.2
    have hα : star α = c • star x + d • star u0 := by
      dsimp only [α]; rw [star_add, star_real_smul, star_real_smul]
    have hβ : β = c • y + d • v0 := rfl
    rw [hα, hβ]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, star_add]
    have hxx_c : c + c + radiusSq q * (c * c) - d * d = 0 := by
      rw [hr_sq]; dsimp [c, d]; field_simp [hs_pos.ne', hs1.ne']; ring
    have hxu_c : d + radiusSq q * (c * d) - d * d = 0 := by
      rw [hr_sq]; dsimp [c, d]; field_simp [hs_pos.ne', hs1.ne']; ring
    have hux_c : d + radiusSq q * (d * c) - d * d = 0 := by
      rw [hr_sq]; dsimp [c, d]; field_simp [hs_pos.ne', hs1.ne']; ring
    have huu_c : radiusSq q * (d * d) - d * d = -1 := by
      rw [hr_sq]; dsimp [d]; field_simp [hs_pos.ne']; ring
    have hrew : hInner U.1 V.1 + (c • (star x * y) + d • (star x * v0)) +
        (c • (star x * y) + d • (star u0 * y) +
          ((radiusSq q * (c * c)) • (star x * y) + (radiusSq q * (c * d)) • (star x * v0) +
          ((radiusSq q * (d * c)) • (star u0 * y) + (radiusSq q * (d * d)) • (star u0 * v0)))) -
        ((d * d) • (star x * y) + (d * d) • (star x * v0) +
          ((d * d) • (star u0 * y) + (d * d) • (star u0 * v0))) =
        hInner U.1 V.1 +
          (c + c + radiusSq q * (c * c) - d * d) • (star x * y) +
          (d + radiusSq q * (c * d) - d * d) • (star x * v0) +
          (d + radiusSq q * (d * c) - d * d) • (star u0 * y) +
          (radiusSq q * (d * d) - d * d) • (star u0 * v0) := by
      simp only [add_smul, sub_smul]; abel
    have hgoal_eq : hInner U.1 V.1 + (c • (star x * y) + d • (star x * v0)) +
        (c • (star x * y) + d • (star u0 * y) +
          ((radiusSq q * (c * c)) • (star x * y) + (radiusSq q * (c * d)) • (star x * v0) +
          ((radiusSq q * (d * c)) • (star u0 * y) + (radiusSq q * (d * d)) • (star u0 * v0)))) -
        ((d * d) • (star x * y) + (d * d) • (star x * v0) +
          ((d * d) • (star u0 * y) + (d * d) • (star u0 * v0))) =
        hInner U.1 V.1 - star u0 * v0 := by
      rw [hrew, hxx_c, hxu_c, hux_c, huu_c]
      simp only [zero_smul, add_zero, neg_one_smul, sub_eq_add_neg]
    calc hInner U.1 V.1 + (c • (star x * y) + d • (star x * v0)) +
          (c • (star x * y) + d • (star u0 * y) +
            ((radiusSq q * (c * c)) • (star x * y) + (radiusSq q * (c * d)) • (star u0 * y) +
            ((radiusSq q * (d * c)) • (star x * v0) + (radiusSq q * (d * d)) • (star u0 * v0)))) -
          ((d * d) • (star x * y) + (d * d) • (star u0 * y) +
            ((d * d) • (star x * v0) + (d * d) • (star u0 * v0)))
        = hInner U.1 V.1 + (c • (star x * y) + d • (star x * v0)) +
          (c • (star x * y) + d • (star u0 * y) +
            ((radiusSq q * (c * c)) • (star x * y) + (radiusSq q * (c * d)) • (star x * v0) +
            ((radiusSq q * (d * c)) • (star u0 * y) + (radiusSq q * (d * d)) • (star u0 * v0)))) -
          ((d * d) • (star x * y) + (d * d) • (star x * v0) +
            ((d * d) • (star u0 * y) + (d * d) • (star u0 * v0))) := by
          rw [mul_comm c d]; abel
      _ = hInner U.1 V.1 - star u0 * v0 := hgoal_eq

private theorem mobius_transv_zero {n : ℕ} {q : QVec n} (hq : inBall q) :
    mobius (transv q) 0 = q := by
  have hs : 0 < Real.sqrt (1 - radiusSq q) := Real.sqrt_pos.mpr (one_sub_radiusSq_pos hq)
  set d : ℝ := (Real.sqrt (1 - radiusSq q))⁻¹
  funext j
  simp only [mobius, transv, LinearMap.coe_mk, AddHom.coe_mk, hInner_zero_right,
    Pi.zero_apply, zero_add, smul_zero]
  have hd : d • (1 : ℍ) = (d : ℍ) := by rw [← Quaternion.coe_mul_eq_smul, mul_one]
  rw [hd, show q j * (d : ℍ) = (d : ℍ) * q j from (Quaternion.coe_commutes d (q j)).symm,
      ← Quaternion.coe_inv d, mul_assoc,
      show (d : ℍ) * (q j * ((d⁻¹ : ℝ) : ℍ)) = (d * d⁻¹ : ℝ) • q j by
        rw [← Quaternion.coe_commutes d⁻¹ (q j), ← mul_assoc,
            ← Quaternion.coe_mul, Quaternion.coe_mul_eq_smul],
      mul_inv_cancel₀ (inv_ne_zero hs.ne'), one_smul]

private theorem fderiv_mobius_transv_surjective {n : ℕ} {q : QVec n} (hq : inBall q) :
    Function.Surjective (fderiv ℝ (mobius (transv q)) 0) := by
  set s := Real.sqrt (1 - radiusSq q)
  have ha : 0 < 1 - radiusSq q := one_sub_radiusSq_pos hq
  have hs : 0 < s := Real.sqrt_pos.mpr ha
  have hs_sq : s ^ 2 = 1 - radiusSq q := Real.sq_sqrt ha.le
  have hs1 : 0 < 1 + s := by linarith
  have hL := transv_isSpN1 hq
  have hzero : inBall (0 : QVec n) := by simp [inBall, radiusSq]
  have hf : ∀ u, fderiv ℝ (mobius (transv q)) 0 u =
      fun j => s • u j - (s * (1 + s)⁻¹) • (q j * hInner q u) := by
    intro u
    rw [(hasFDerivAt_mobius hL hzero).fderiv]
    funext j
    have hm0 : mobius (transv q) 0 j = q j := congr_fun (mobius_transv_zero hq) j
    change ((transv q (u, 0)).1 j - mobius (transv q) 0 j * (transv q (u, 0)).2) *
      (transv q (0, 1)).2⁻¹ = _
    rw [hm0]
    simp only [transv, LinearMap.coe_mk, AddHom.coe_mk, hInner_zero_right,
      zero_add, add_zero, smul_zero]
    rw [show (s⁻¹ • (1 : ℍ))⁻¹ = (s : ℍ) by
      rw [← Quaternion.coe_mul_eq_smul, mul_one, ← Quaternion.coe_inv, inv_inv]]
    rw [Quaternion.mul_coe_eq_smul, smul_sub, smul_add, mul_smul_comm, mul_smul_comm,
        smul_smul, smul_smul,
        show s * (s * (1 + s))⁻¹ = (1 + s)⁻¹ by field_simp [hs.ne', hs1.ne'],
        show s * s⁻¹ = 1 by field_simp [hs.ne'], one_smul]
    have hcoeff : (1 + s)⁻¹ - 1 = -(s * (1 + s)⁻¹) := by field_simp [hs1.ne']; ring
    rw [show s • u j + (1 + s)⁻¹ • (q j * hInner q u) - q j * hInner q u =
        s • u j + ((1 + s)⁻¹ - 1) • (q j * hInner q u) by rw [sub_smul, one_smul]; abel,
        hcoeff, neg_smul, ← sub_eq_add_neg]
  intro w
  set a : ℝ := (s ^ 2 * (1 + s))⁻¹
  refine ⟨fun j => s⁻¹ • w j + a • (q j * hInner q w), ?_⟩
  rw [hf]
  funext j
  have hqw : hInner q (fun k => s⁻¹ • w k + a • (q k * hInner q w)) =
      (s⁻¹ + a * radiusSq q) • hInner q w := by
    change hInner q (s⁻¹ • w + a • (fun k => q k * hInner q w)) = _
    rw [hInner_add_right, hInner_smul_real_right, hInner_smul_real_right,
        hInner_mul_right, hInner_self, Quaternion.coe_mul_eq_smul, smul_smul, ← add_smul]
  rw [hqw, mul_smul_comm, smul_add, smul_smul, smul_smul, smul_smul]
  have h1 : s * s⁻¹ = 1 := by field_simp [hs.ne']
  have h2 : s * a - s * (1 + s)⁻¹ * (s⁻¹ + a * radiusSq q) = 0 := by
    have hr : radiusSq q = 1 - s ^ 2 := by linarith
    rw [hr]; dsimp [a]; field_simp [hs.ne', hs1.ne']; ring
  rw [h1, one_smul, add_sub_assoc, ← sub_smul, h2, zero_smul, add_zero]

private theorem contDiffAt_mobius {n : ℕ} {L : QPair n →ₗ[ℝ] QPair n} (hL : IsSpN1 L)
    {q : QVec n} (hq : inBall q) :
    ContDiffAt ℝ 2 (mobius L) q := by
  have hy2 : (L (q, 1)).2 ≠ 0 := (IsSpN1_mobius_ball_and_denom hL hq).1
  set CL := L.toContinuousLinearMap
  have hlin : ContDiffAt ℝ 2 (fun p : QVec n => L (p, 1)) q :=
    CL.contDiff.contDiffAt.comp q (contDiffAt_id.prodMk contDiffAt_const)
  rw [contDiffAt_pi]
  intro j
  have hfst : ContDiffAt ℝ 2 (fun p : QVec n => (L (p, 1)).1 j) q :=
    (((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (QVec n) ℍ)).contDiff.contDiffAt).comp q hlin
  have hsnd : ContDiffAt ℝ 2 (fun p : QVec n => (L (p, 1)).2) q :=
    ((ContinuousLinearMap.snd ℝ (QVec n) ℍ).contDiff.contDiffAt).comp q hlin
  have hinv : ContDiffAt ℝ 2 (fun p : QVec n => (L (p, 1)).2⁻¹) q := by
    have hri : ContDiffAt ℝ 2 (Ring.inverse : ℍ → ℍ) (L (q, 1)).2 :=
      contDiffAt_ringInverse ℝ (Units.mk0 (L (q, 1)).2 hy2)
    have hcomp : ContDiffAt ℝ 2 (fun p : QVec n => Ring.inverse (L (p, 1)).2) q :=
      ContDiffAt.comp (g := Ring.inverse) (f := fun p : QVec n => (L (p, 1)).2) q hri hsnd
    simpa only [Ring.inverse_eq_inv'] using hcomp
  exact hfst.mul hinv

private theorem kraines_add_arg {n : ℕ} (q : QVec n) :
    (∀ u1 u2 v1 v2 v3, kraines q (u1 + u2) v1 v2 v3 = kraines q u1 v1 v2 v3 + kraines q u2 v1 v2 v3) ∧
    (∀ v0 u1 u2 v2 v3, kraines q v0 (u1 + u2) v2 v3 = kraines q v0 u1 v2 v3 + kraines q v0 u2 v2 v3) ∧
    (∀ v0 v1 u1 u2 v3, kraines q v0 v1 (u1 + u2) v3 = kraines q v0 v1 u1 v3 + kraines q v0 v1 u2 v3) ∧
    (∀ v0 v1 v2 u1 u2, kraines q v0 v1 v2 (u1 + u2) = kraines q v0 v1 v2 u1 + kraines q v0 v1 v2 u2) := by
  have h1a : ∀ u1 u2 v, omega1 q (u1 + u2) v = omega1 q u1 v + omega1 q u2 v := by
    intro u1 u2 v; simp only [omega1_eq_imI, hMetric, hInner_add_left, add_mul, smul_add,
      Quaternion.imI_add, Quaternion.imI_smul]; ring
  have h2a : ∀ u1 u2 v, omega2 q (u1 + u2) v = omega2 q u1 v + omega2 q u2 v := by
    intro u1 u2 v; simp only [omega2_eq_imJ, hMetric, hInner_add_left, add_mul, smul_add,
      Quaternion.imJ_add, Quaternion.imJ_smul]; ring
  have h3a : ∀ u1 u2 v, omega3 q (u1 + u2) v = omega3 q u1 v + omega3 q u2 v := by
    intro u1 u2 v; simp only [omega3_eq_neg_imK, hMetric, hInner_add_left, add_mul, smul_add,
      Quaternion.imK_add, Quaternion.imK_smul]; ring
  have h1b : ∀ u v1 v2, omega1 q u (v1 + v2) = omega1 q u v1 + omega1 q u v2 := by
    intro u v1 v2; rw [omega1_skew, h1a, omega1_skew q u v1, omega1_skew q u v2]; ring
  have h2b : ∀ u v1 v2, omega2 q u (v1 + v2) = omega2 q u v1 + omega2 q u v2 := by
    intro u v1 v2; rw [omega2_skew, h2a, omega2_skew q u v1, omega2_skew q u v2]; ring
  have h3b : ∀ u v1 v2, omega3 q u (v1 + v2) = omega3 q u v1 + omega3 q u v2 := by
    intro u v1 v2; rw [omega3_skew, h3a, omega3_skew q u v1, omega3_skew q u v2]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [kraines, wedge2, h1a, h2a, h3a, h1b, h2b, h3b] <;> ring

private theorem kraines_smul_arg {n : ℕ} (q : QVec n) (r : ℝ) :
    (∀ u v1 v2 v3, kraines q (r • u) v1 v2 v3 = r * kraines q u v1 v2 v3) ∧
    (∀ v0 u v2 v3, kraines q v0 (r • u) v2 v3 = r * kraines q v0 u v2 v3) ∧
    (∀ v0 v1 u v3, kraines q v0 v1 (r • u) v3 = r * kraines q v0 v1 u v3) ∧
    (∀ v0 v1 v2 u, kraines q v0 v1 v2 (r • u) = r * kraines q v0 v1 v2 u) := by
  have h1a : ∀ u v, omega1 q (r • u) v = r * omega1 q u v := by
    intro u v
    rw [omega1_eq_imI, omega1_eq_imI, hMetric, hMetric, hInner_smul_real_left,
        hInner_smul_real_left, smul_mul_assoc, smul_comm (1 - radiusSq q) r,
        ← smul_add, smul_comm (4 / (1 - radiusSq q) ^ 2) r,
        Quaternion.imI_smul, smul_eq_mul]
  have h2a : ∀ u v, omega2 q (r • u) v = r * omega2 q u v := by
    intro u v
    rw [omega2_eq_imJ, omega2_eq_imJ, hMetric, hMetric, hInner_smul_real_left,
        hInner_smul_real_left, smul_mul_assoc, smul_comm (1 - radiusSq q) r,
        ← smul_add, smul_comm (4 / (1 - radiusSq q) ^ 2) r,
        Quaternion.imJ_smul, smul_eq_mul]
  have h3a : ∀ u v, omega3 q (r • u) v = r * omega3 q u v := by
    intro u v
    rw [omega3_eq_neg_imK, omega3_eq_neg_imK, hMetric, hMetric, hInner_smul_real_left,
        hInner_smul_real_left, smul_mul_assoc, smul_comm (1 - radiusSq q) r,
        ← smul_add, smul_comm (4 / (1 - radiusSq q) ^ 2) r,
        Quaternion.imK_smul, smul_eq_mul]
    ring
  have h1b : ∀ u v, omega1 q u (r • v) = r * omega1 q u v := by
    intro u v; rw [omega1_skew, h1a, omega1_skew]; ring
  have h2b : ∀ u v, omega2 q u (r • v) = r * omega2 q u v := by
    intro u v; rw [omega2_skew, h2a, omega2_skew]; ring
  have h3b : ∀ u v, omega3 q u (r • v) = r * omega3 q u v := by
    intro u v; rw [omega3_skew, h3a, omega3_skew]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [kraines, wedge2, h1a, h2a, h3a, h1b, h2b, h3b] <;> ring

private theorem hasFDerivAt_kraines_comp {n : ℕ} {q : QVec n} (hq : inBall q)
    {φ a b c d : QVec n → QVec n} {x : QVec n} (hφx : φ x = q)
    (hφ : DifferentiableAt ℝ φ x)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hc : DifferentiableAt ℝ c x) (hd : DifferentiableAt ℝ d x) :
    HasFDerivAt (fun p => kraines (φ p) (a p) (b p) (c p) (d p))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun w =>
            fderiv ℝ (fun y => kraines y (a x) (b x) (c x) (d x)) q (fderiv ℝ φ x w) +
            kraines q (fderiv ℝ a x w) (b x) (c x) (d x) +
            kraines q (a x) (fderiv ℝ b x w) (c x) (d x) +
            kraines q (a x) (b x) (fderiv ℝ c x w) (d x) +
            kraines q (a x) (b x) (c x) (fderiv ℝ d x w)
           map_add' := fun w1 w2 => by
             simp only [map_add, (kraines_add_arg q).1, (kraines_add_arg q).2.1,
               (kraines_add_arg q).2.2.1, (kraines_add_arg q).2.2.2]
             ring
           map_smul' := fun (r : ℝ) w => by
             simp only [map_smul, RingHom.id_apply, smul_eq_mul,
               (kraines_smul_arg q r).1, (kraines_smul_arg q r).2.1,
               (kraines_smul_arg q r).2.2.1, (kraines_smul_arg q r).2.2.2]
             ring } : QVec n →ₗ[ℝ] ℝ)) x := by
  have hrad_diff : DifferentiableAt ℝ (fun y : QVec n => radiusSq y) q := diffAt_radiusSq q
  have h1sub_diff : DifferentiableAt ℝ (fun z : QVec n => 1 - radiusSq z) q :=
    (differentiableAt_const (1 : ℝ)).sub hrad_diff
  have hsq_diff : DifferentiableAt ℝ (fun z : QVec n => (1 - radiusSq z) ^ 2) q := by
    rw [show (fun z : QVec n => (1 - radiusSq z) ^ 2) = fun z => (1 - radiusSq z) * (1 - radiusSq z) by
      funext z; ring]
    exact h1sub_diff.mul h1sub_diff
  have hcoef_diff : DifferentiableAt ℝ (fun z : QVec n => 4 / (1 - radiusSq z) ^ 2) q := by
    rw [show (fun z : QVec n => 4 / (1 - radiusSq z) ^ 2) =
        fun z => (4 : ℝ) * ((1 - radiusSq z) ^ 2)⁻¹ by funext z; ring]
    exact (differentiableAt_const (4 : ℝ)).mul (hsq_diff.inv (pow_ne_zero 2 (one_sub_radiusSq_pos hq).ne'))
  have hcoef : HasFDerivAt (fun p => 4 / (1 - radiusSq (φ p)) ^ 2)
      ((fderiv ℝ (fun z => 4 / (1 - radiusSq z) ^ 2) q).comp (fderiv ℝ φ x)) x := by
    have h1 := hcoef_diff
    rw [← hφx] at h1
    have hcomp := h1.hasFDerivAt.comp x hφ.hasFDerivAt
    rwa [hφx] at hcomp
  have h1sub : HasFDerivAt (fun p => 1 - radiusSq (φ p))
      ((fderiv ℝ (fun z => 1 - radiusSq z) q).comp (fderiv ℝ φ x)) x := by
    have h1 := h1sub_diff
    rw [← hφx] at h1
    have hcomp := h1.hasFDerivAt.comp x hφ.hasFDerivAt
    rwa [hφx] at hcomp
  have hInner_fderiv : ∀ {u v : QVec n → QVec n}, DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
      ∃ L : QVec n →L[ℝ] ℍ,
        HasFDerivAt (fun p => hInner (u p) (v p)) L x ∧
        ∀ w, L w = hInner (fderiv ℝ u x w) (v x) + hInner (u x) (fderiv ℝ v x w) := by
    intro u v hu hv
    unfold hInner
    have hsum : HasFDerivAt (fun p => ∑ j : Fin n, star (u p j) * v p j)
        (∑ j : Fin n,
          ((ContinuousLinearMap.mul ℝ ℍ (star (u x j))).comp
            ((pCoord j).comp (fderiv ℝ v x)) +
           ((ContinuousLinearMap.mul ℝ ℍ).flip (v x j)).comp
             (pStar.comp ((pCoord j).comp (fderiv ℝ u x))))) x := by
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have huj : HasFDerivAt (fun p => star (u p j))
          (pStar.comp ((pCoord j).comp (fderiv ℝ u x))) x :=
        pStar.hasFDerivAt.comp x ((pCoord j).hasFDerivAt.comp x hu.hasFDerivAt)
      have hvj : HasFDerivAt (fun p => v p j)
          ((pCoord j).comp (fderiv ℝ v x)) x :=
        (pCoord j).hasFDerivAt.comp x hv.hasFDerivAt
      refine (huj.mul' hvj).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp only [ContinuousLinearMap.comp_apply, pCoord, ContinuousLinearMap.proj_apply,
        add_apply, smul_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
      rfl
    refine ⟨_, hsum, fun w => ?_⟩
    simp only [sum_apply, add_apply,
      ContinuousLinearMap.comp_apply, pCoord, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
      Finset.sum_add_distrib, add_comm]
    rfl
  have hM_fderiv : ∀ {u v : QVec n → QVec n}, DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
      ∃ L : QVec n →L[ℝ] ℍ,
        HasFDerivAt (fun p => hMetric (φ p) (u p) (v p)) L x ∧
        ∀ w, L w = fderiv ℝ (fun y => hMetric y (u x) (v x)) q (fderiv ℝ φ x w) +
          hMetric q (fderiv ℝ u x w) (v x) + hMetric q (u x) (fderiv ℝ v x w) := by
    intro u v hu hv
    obtain ⟨L1, hD1, e1⟩ := hInner_fderiv hu hv
    obtain ⟨L2, hD2, e2⟩ := hInner_fderiv hu hφ
    obtain ⟨L3, hD3, e3⟩ := hInner_fderiv hφ hv
    have htot := hcoef.smul ((h1sub.smul hD1).add (hD2.mul' hD3))
    refine ⟨_, htot, fun w => ?_⟩
    have huq0 : HasFDerivAt (fun z => hInner (u x) z)
        (∑ j : Fin n, (ContinuousLinearMap.mul ℝ ℍ (star (u x j))).comp (pCoord j)) q := by
      unfold hInner
      exact HasFDerivAt.fun_sum fun j _ =>
        (ContinuousLinearMap.mul ℝ ℍ (star (u x j))).hasFDerivAt.comp q (pCoord j).hasFDerivAt
    have hqv0 : HasFDerivAt (fun z => hInner z (v x))
        (∑ j : Fin n, ((ContinuousLinearMap.mul ℝ ℍ).flip (v x j)).comp (pStar.comp (pCoord j))) q := by
      unfold hInner
      exact HasFDerivAt.fun_sum fun j _ =>
        ((ContinuousLinearMap.mul ℝ ℍ).flip (v x j)).hasFDerivAt.comp q
          (pStar.hasFDerivAt.comp q (pCoord j).hasFDerivAt)
    have hM_fix := hcoef_diff.hasFDerivAt.smul
      ((h1sub_diff.hasFDerivAt.smul_const (hInner (u x) (v x))).add (huq0.mul' hqv0))
    have hM_eq : fderiv ℝ (fun y => hMetric y (u x) (v x)) q = _ := hM_fix.fderiv
    rw [hM_eq]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, sum_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply,
      pCoord, ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.mul_apply,
      hφx, hMetric, e1 w, e2 w, e3 w, smul_add]
    have hsum1 : ∑ j : Fin n, star (u x j) * (fderiv ℝ φ x w) j = hInner (u x) (fderiv ℝ φ x w) := rfl
    have hsum2 : ∑ j : Fin n, pStar ((fderiv ℝ φ x w) j) * v x j = hInner (fderiv ℝ φ x w) (v x) := rfl
    have hsm_ev : ((fun p => 1 - radiusSq (φ p)) • fun p => hInner (u p) (v p)) x =
        (1 - radiusSq q) • hInner (u x) (v x) := by
      change (1 - radiusSq (φ x)) • hInner (u x) (v x) = _
      rw [hφx]
    have hsm_ev2 : ((fun p => 1 + -1 • radiusSq (φ p)) • fun p => hInner (u p) (v p)) x =
        (1 + -1 • radiusSq q) • hInner (u x) (v x) := by
      change (1 + -1 • radiusSq (φ x)) • hInner (u x) (v x) = _
      rw [hφx]
    rw [hsum1, hsum2]
    try rw [hsm_ev]
    try rw [hsm_ev2]
    simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    abel
  have hω_fderiv : ∀ (proj : ℍ →L[ℝ] ℝ)
      (w : QVec n → QVec n → QVec n → ℝ)
      (hw : ∀ p u v, w p u v = proj (hMetric p u v))
      {u v : QVec n → QVec n}, DifferentiableAt ℝ u x → DifferentiableAt ℝ v x →
      ∃ L : QVec n →L[ℝ] ℝ,
        HasFDerivAt (fun p => w (φ p) (u p) (v p)) L x ∧
        ∀ wv, L wv = fderiv ℝ (fun y => w y (u x) (v x)) q (fderiv ℝ φ x wv) +
          w q (fderiv ℝ u x wv) (v x) + w q (u x) (fderiv ℝ v x wv) := by
    intro proj w hw u v hu hv
    obtain ⟨L, hL, hLeq⟩ := hM_fderiv hu hv
    refine ⟨proj.comp L, ?_, fun wv => ?_⟩
    · rw [show (fun p => w (φ p) (u p) (v p)) = fun p => proj (hMetric (φ p) (u p) (v p)) from
        funext fun p => hw _ _ _]
      exact proj.hasFDerivAt.comp x hL
    · rw [ContinuousLinearMap.comp_apply, hLeq wv, map_add, map_add]
      have hfix : HasFDerivAt (fun y => w y (u x) (v x))
          (proj.comp (fderiv ℝ (fun y => hMetric y (u x) (v x)) q)) q := by
        rw [show (fun y => w y (u x) (v x)) = fun y => proj (hMetric y (u x) (v x)) from
          funext fun y => hw _ _ _]
        exact proj.hasFDerivAt.comp q (diffAt_hMetric hq (u x) (v x)).hasFDerivAt
      rw [hfix.fderiv, ContinuousLinearMap.comp_apply,
          hw q (fderiv ℝ u x wv) (v x), hw q (u x) (fderiv ℝ v x wv)]
  have hwd_fderiv : ∀ (proj : ℍ →L[ℝ] ℝ)
      (w : QVec n → QVec n → QVec n → ℝ)
      (hw : ∀ p u v, w p u v = proj (hMetric p u v)),
      ∃ L : QVec n →L[ℝ] ℝ,
        HasFDerivAt (fun p => wedge2 w (φ p) (a p) (b p) (c p) (d p)) L x ∧
        ∀ wv, L wv =
          fderiv ℝ (fun y => wedge2 w y (a x) (b x) (c x) (d x)) q (fderiv ℝ φ x wv) +
          wedge2 w q (fderiv ℝ a x wv) (b x) (c x) (d x) +
          wedge2 w q (a x) (fderiv ℝ b x wv) (c x) (d x) +
          wedge2 w q (a x) (b x) (fderiv ℝ c x wv) (d x) +
          wedge2 w q (a x) (b x) (c x) (fderiv ℝ d x wv) := by
    intro proj w hw
    obtain ⟨L01, h01, e01⟩ := hω_fderiv proj w hw ha hb
    obtain ⟨L23, h23, e23⟩ := hω_fderiv proj w hw hc hd
    obtain ⟨L02, h02, e02⟩ := hω_fderiv proj w hw ha hc
    obtain ⟨L13, h13, e13⟩ := hω_fderiv proj w hw hb hd
    obtain ⟨L03, h03, e03⟩ := hω_fderiv proj w hw ha hd
    obtain ⟨L12, h12, e12⟩ := hω_fderiv proj w hw hb hc
    refine ⟨_, ((h01.mul h23).sub (h02.mul h13)).add (h03.mul h12), fun wv => ?_⟩
    have dw : ∀ u v, DifferentiableAt ℝ (fun y => w y u v) q := fun u v => by
      rw [show (fun y => w y u v) = fun y => proj (hMetric y u v) from funext fun y => hw y u v]
      exact proj.differentiableAt.comp q (diffAt_hMetric hq u v)
    have hfix := (((dw (a x) (b x)).hasFDerivAt.mul (dw (c x) (d x)).hasFDerivAt).sub
        ((dw (a x) (c x)).hasFDerivAt.mul (dw (b x) (d x)).hasFDerivAt)).add
        ((dw (a x) (d x)).hasFDerivAt.mul (dw (b x) (c x)).hasFDerivAt)
    have hfix_eq : fderiv ℝ (fun y => wedge2 w y (a x) (b x) (c x) (d x)) q = _ := hfix.fderiv
    rw [hfix_eq]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul,
      e01 wv, e23 wv, e02 wv, e13 wv, e03 wv, e12 wv, hφx, wedge2]
    ring
  obtain ⟨L1, h1, e1⟩ := hwd_fderiv pImI omega1 omega1_eq_imI
  obtain ⟨L2, h2, e2⟩ := hwd_fderiv pImJ omega2 omega2_eq_imJ
  obtain ⟨L3, h3, e3⟩ := hwd_fderiv pNegImK omega3 omega3_eq_neg_imK
  have htot : HasFDerivAt (fun p => kraines (φ p) (a p) (b p) (c p) (d p)) (L1 + L2 + L3) x :=
    (h1.add h2).add h3
  refine htot.congr_fderiv ?_
  ext wv
  have dwk : ∀ (proj : ℍ →L[ℝ] ℝ) (w : QVec n → QVec n → QVec n → ℝ)
      (hw : ∀ p u v, w p u v = proj (hMetric p u v)),
      DifferentiableAt ℝ (fun y => wedge2 w y (a x) (b x) (c x) (d x)) q := by
    intro proj w hw
    have dw : ∀ u v, DifferentiableAt ℝ (fun y => w y u v) q := fun u v => by
      rw [show (fun y => w y u v) = fun y => proj (hMetric y u v) from funext fun y => hw y u v]
      exact proj.differentiableAt.comp q (diffAt_hMetric hq u v)
    exact (((dw _ _).mul (dw _ _)).sub ((dw _ _).mul (dw _ _))).add ((dw _ _).mul (dw _ _))
  have hf_k : fderiv ℝ (fun y => kraines y (a x) (b x) (c x) (d x)) q =
      fderiv ℝ (fun y => wedge2 omega1 y (a x) (b x) (c x) (d x)) q +
      fderiv ℝ (fun y => wedge2 omega2 y (a x) (b x) (c x) (d x)) q +
      fderiv ℝ (fun y => wedge2 omega3 y (a x) (b x) (c x) (d x)) q :=
    (((dwk pImI omega1 omega1_eq_imI).hasFDerivAt.add
      (dwk pImJ omega2 omega2_eq_imJ).hasFDerivAt).add
      (dwk pNegImK omega3 omega3_eq_neg_imK).hasFDerivAt).fderiv
  simp only [add_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, e1 wv, e2 wv, e3 wv]
  rw [hf_k]
  simp only [add_apply, kraines]
  ring

private theorem extDeriv4_kraines_eq_zero {n : ℕ} {q : QVec n} (hq : inBall q)
    (v0 v1 v2 v3 v4 : QVec n) :
    extDeriv4 kraines q v0 v1 v2 v3 v4 = 0 := by
  set L := transv q
  have hL : IsSpN1 L := transv_isSpN1 hq
  set φ := mobius L
  have hφ0 : φ 0 = q := mobius_transv_zero hq
  have hsurj : Function.Surjective (fderiv ℝ φ 0) := fderiv_mobius_transv_surjective hq
  obtain ⟨u0, hu0⟩ := hsurj v0
  obtain ⟨u1, hu1⟩ := hsurj v1
  obtain ⟨u2, hu2⟩ := hsurj v2
  obtain ⟨u3, hu3⟩ := hsurj v3
  obtain ⟨u4, hu4⟩ := hsurj v4
  have hzero : inBall (0 : QVec n) := by simp [inBall, radiusSq]
  have hball_nhds : ∀ᶠ p : QVec n in nhds 0, inBall p := by
    have hcont : Continuous (fun p : QVec n => radiusSq p) := by
      unfold radiusSq
      refine continuous_finsetSum _ fun j _ => ?_
      change Continuous (fun p : QVec n => (p j * star (p j)).re)
      have hc : Continuous (fun p : QVec n => p j) := continuous_apply j
      exact pRe.continuous.comp (hc.mul (continuous_star.comp hc))
    exact (isOpen_lt hcont continuous_const).mem_nhds hzero
  have hC2 : ContDiffAt ℝ 2 φ 0 := contDiffAt_mobius hL hzero
  have hφ_diff : DifferentiableAt ℝ φ 0 := hC2.differentiableAt (by norm_num)
  have hdφ_diff : DifferentiableAt ℝ (fderiv ℝ φ) 0 :=
    (hC2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm : ∀ a b, fderiv ℝ (fderiv ℝ φ) 0 a b = fderiv ℝ (fderiv ℝ φ) 0 b a := by
    intro a b; exact hC2.isSymmSndFDerivAt (by norm_num) a b
  have hvec_diff : ∀ u : QVec n, DifferentiableAt ℝ (fun p => fderiv ℝ φ p u) 0 := fun u =>
    (ContinuousLinearMap.apply ℝ (QVec n) u).differentiableAt.comp 0 hdφ_diff
  have hvec_fderiv : ∀ u w : QVec n,
      fderiv ℝ (fun p => fderiv ℝ φ p u) 0 w = fderiv ℝ (fderiv ℝ φ) 0 w u := fun u w => by
    have hcomp : HasFDerivAt (fun p => (ContinuousLinearMap.apply ℝ (QVec n) u) (fderiv ℝ φ p))
        ((ContinuousLinearMap.apply ℝ (QVec n) u).comp (fderiv ℝ (fderiv ℝ φ) 0)) 0 :=
      (ContinuousLinearMap.apply ℝ (QVec n) u).hasFDerivAt.comp 0 hdφ_diff.hasFDerivAt
    change fderiv ℝ (fun p => (ContinuousLinearMap.apply ℝ (QVec n) u) (fderiv ℝ φ p)) 0 w = _
    rw [hcomp.fderiv]; rfl
  have hterm : ∀ (a b c d : QVec n) (w : QVec n),
      fderiv ℝ (fun p => kraines p a b c d) 0 w =
        fderiv ℝ (fun y => kraines y (fderiv ℝ φ 0 a) (fderiv ℝ φ 0 b)
          (fderiv ℝ φ 0 c) (fderiv ℝ φ 0 d)) q (fderiv ℝ φ 0 w) +
        kraines q (fderiv ℝ (fderiv ℝ φ) 0 w a) (fderiv ℝ φ 0 b) (fderiv ℝ φ 0 c) (fderiv ℝ φ 0 d) +
        kraines q (fderiv ℝ φ 0 a) (fderiv ℝ (fderiv ℝ φ) 0 w b) (fderiv ℝ φ 0 c) (fderiv ℝ φ 0 d) +
        kraines q (fderiv ℝ φ 0 a) (fderiv ℝ φ 0 b) (fderiv ℝ (fderiv ℝ φ) 0 w c) (fderiv ℝ φ 0 d) +
        kraines q (fderiv ℝ φ 0 a) (fderiv ℝ φ 0 b) (fderiv ℝ φ 0 c) (fderiv ℝ (fderiv ℝ φ) 0 w d) := by
    intro a b c d w
    have hev : (fun p => kraines p a b c d) =ᶠ[nhds 0]
        fun p => kraines (φ p) (fderiv ℝ φ p a) (fderiv ℝ φ p b) (fderiv ℝ φ p c) (fderiv ℝ φ p d) :=
      hball_nhds.mono fun p hp => ((IsSpN1_invariance hL hp).2.2.2 a b c d).symm
    have hd := hasFDerivAt_kraines_comp hq hφ0 hφ_diff
      (hvec_diff a) (hvec_diff b) (hvec_diff c) (hvec_diff d)
    rw [hev.fderiv_eq, hd.fderiv]
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      hvec_fderiv]
  have hsum := extDeriv4_kraines_zero u0 u1 u2 u3 u4
  rw [extDeriv4, hterm u1 u2 u3 u4 u0, hterm u0 u2 u3 u4 u1, hterm u0 u1 u3 u4 u2,
      hterm u0 u1 u2 u4 u3, hterm u0 u1 u2 u3 u4] at hsum
  rw [hu0, hu1, hu2, hu3, hu4] at hsum
  set B := fderiv ℝ (fderiv ℝ φ) 0
  have c01 : kraines q (B u0 u1) v2 v3 v4 - kraines q (B u1 u0) v2 v3 v4 = 0 := by
    rw [hsymm u0 u1, sub_self]
  have c02 : kraines q v1 (B u0 u2) v3 v4 + kraines q (B u2 u0) v1 v3 v4 = 0 := by
    rw [hsymm u2 u0, kraines_skew_01, neg_add_cancel]
  have c03 : kraines q v1 v2 (B u0 u3) v4 - kraines q (B u3 u0) v1 v2 v4 = 0 := by
    have h1 := kraines_swap_02 q v1 v2 (B u0 u3) v4
    have h2 := kraines_skew_12 q (B u0 u3) v1 v2 v4
    rw [hsymm u3 u0]; linarith
  have c04 : kraines q v1 v2 v3 (B u0 u4) + kraines q (B u4 u0) v1 v2 v3 = 0 := by
    have h1 := kraines_swap_03 q v1 v2 v3 (B u0 u4)
    have h2 := kraines_skew_12 q (B u0 u4) v1 v2 v3
    have h3 := kraines_skew_23 q (B u0 u4) v2 v1 v3
    have h4 := kraines_skew_12 q (B u0 u4) v2 v3 v1
    have h5 := kraines_skew_23 q (B u0 u4) v1 v3 v2
    rw [hsymm u4 u0]; linarith
  have c12 : -kraines q v0 (B u1 u2) v3 v4 + kraines q v0 (B u2 u1) v3 v4 = 0 := by
    rw [hsymm u1 u2]; ring
  have c13 : -kraines q v0 v2 (B u1 u3) v4 - kraines q v0 (B u3 u1) v2 v4 = 0 := by
    rw [hsymm u3 u1, kraines_skew_12]; ring
  have c14 : -kraines q v0 v2 v3 (B u1 u4) + kraines q v0 (B u4 u1) v2 v3 = 0 := by
    have h1 := kraines_swap_13 q v0 v2 v3 (B u1 u4)
    have h2 := kraines_skew_23 q v0 (B u1 u4) v2 v3
    rw [hsymm u4 u1]; linarith
  have c23 : kraines q v0 v1 (B u2 u3) v4 - kraines q v0 v1 (B u3 u2) v4 = 0 := by
    rw [hsymm u2 u3]; ring
  have c24 : kraines q v0 v1 v3 (B u2 u4) + kraines q v0 v1 (B u4 u2) v3 = 0 := by
    rw [hsymm u4 u2, kraines_skew_23]; ring
  have c34 : -kraines q v0 v1 v2 (B u3 u4) + kraines q v0 v1 v2 (B u4 u3) = 0 := by
    rw [hsymm u3 u4]; ring
  rw [extDeriv4]
  linarith [hsum, c01, c02, c03, c04, c12, c13, c14, c23, c24, c34]

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_489749_c2.main := by
  intro n hn
  refine ⟨fun u => quatJ_props u, quatJ1_ne_left_mul hn, ?_, ?_,
    exists_extDeriv2_omega1_ne hn, exists_extDeriv2_omega2_ne hn,
    exists_extDeriv2_omega3_ne hn, fun q v0 v1 v2 v3 v4 hq => extDeriv4_kraines_eq_zero hq v0 v1 v2 v3 v4⟩
  · intro q hq
    refine ⟨fun u v => g_symm q u v,
      fun u hu => ⟨g_pos_bound hq u, g_pos hq hu⟩,
      fun u v => ⟨by rw [quatJ1_eq_mul u, quatJ1_eq_mul v, g_mul_both q u v qI normSq_qI],
        by rw [quatJ2_eq_mul u, quatJ2_eq_mul v, g_mul_both q u v qJ normSq_qJ],
        by rw [quatJ3_eq_mul u, quatJ3_eq_mul v, g_mul_both q u v (-qK) normSq_neg_qK]⟩,
      fun u v => ⟨omega1_eq_imI q u v, omega2_eq_imJ q u v, omega3_eq_neg_imK q u v,
        omegaQ_eq_sub q u v, omega1_self q u, omega2_self q u, omega3_self q u,
        omega1_skew q u v, omega2_skew q u v, omega3_skew q u v,
        omega1_J1 q u v, omega2_J2 q u v, omega3_J3 q u v⟩,
      fun u hu => ⟨omega1_pos hq hu, omega2_pos hq hu, omega3_pos hq hu⟩⟩
  · intro L hL q hq
    exact IsSpN1_invariance hL hq
