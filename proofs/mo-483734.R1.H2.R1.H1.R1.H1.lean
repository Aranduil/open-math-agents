import OMAReductions.R_mo_483734_R1_H2_R1_H1_R1

-- Step mo-483734.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction mo-483734.R1.H2.R1.H1.R1
-- Credit: @CainMinami

section Helpers

open OMA.S_mo_483734

private abbrev P3 := EuclideanSpace ℝ (Fin 3)

private def dot3 (u v : P3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

private def distSq (u v : P3) : ℝ :=
  (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2

private def cross3 (u v : P3) : P3 :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private lemma distSq_vec (x1 y1 z1 x2 y2 z2 : ℝ) :
    distSq (!₂[x1, y1, z1]) (!₂[x2, y2, z2]) =
      (x1 - x2) ^ 2 + (y1 - y2) ^ 2 + (z1 - z2) ^ 2 := by
  simp [distSq]

private lemma distSq_scale {c0 : ℝ} (hc0 : c0 ^ 2 = 1 / 162) (x1 y1 z1 x2 y2 z2 k : ℝ)
    (hk : ((x1 - x2) ^ 2 + (y1 - y2) ^ 2 + (z1 - z2) ^ 2) / 162 = k) :
    distSq (!₂[x1 * c0, y1 * c0, z1 * c0]) (!₂[x2 * c0, y2 * c0, z2 * c0]) = k := by
  rw [distSq_vec]
  have h : (x1 * c0 - x2 * c0) ^ 2 + (y1 * c0 - y2 * c0) ^ 2 + (z1 * c0 - z2 * c0) ^ 2 =
      ((x1 - x2) ^ 2 + (y1 - y2) ^ 2 + (z1 - z2) ^ 2) * c0 ^ 2 := by ring
  rw [h, hc0]
  linarith

private lemma dot3_cross3_left (u v : P3) : dot3 u (cross3 u v) = 0 := by
  simp [dot3, cross3]; ring

private lemma dot3_cross3_right (u v : P3) : dot3 v (cross3 u v) = 0 := by
  simp [dot3, cross3]; ring

private lemma dot3_cross3_self (u v : P3) :
    dot3 (cross3 u v) (cross3 u v) = dot3 u u * dot3 v v - dot3 u v ^ 2 := by
  simp [dot3, cross3]; ring

private lemma dist_eq_one_of_distSq {u v : P3} (h : distSq u v = 1) : dist u v = 1 := by
  have hd : dist u v ^ 2 = 1 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simpa [distSq, Fin.sum_univ_three, Real.dist_eq, sq_abs] using h
  nlinarith [dist_nonneg (x := u) (y := v)]

private lemma dist_ne_one_of_distSq {u v : P3} (h : distSq u v ≠ 1) : dist u v ≠ 1 := by
  intro h1
  apply h
  have hd : dist u v ^ 2 = 1 := by rw [h1]; norm_num
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hd
  simpa [distSq, Fin.sum_univ_three, Real.dist_eq, sq_abs] using hd

private lemma adj_of_distSq {t : Finset P3} {u v : ↥t} (h : distSq u.val v.val = 1) :
    ((unitDistanceGraph 3).induce (t : Set _)).Adj u v := by
  change (unitDistanceGraph 3).Adj u.val v.val
  rw [unitDistanceGraph, SimpleGraph.fromRel_adj]
  have hd := dist_eq_one_of_distSq h
  exact ⟨fun heq => by rw [heq, dist_self] at hd; norm_num at hd, Or.inl hd⟩

private lemma color_ne_of_distSq {t : Finset P3}
    (c : ((unitDistanceGraph 3).induce (t : Set _)).Coloring (Fin 5))
    {u v : P3} (hu : u ∈ t) (hv : v ∈ t) (h : distSq u v = 1) :
    c ⟨u, hu⟩ ≠ c ⟨v, hv⟩ :=
  c.valid (adj_of_distSq (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) h)

private lemma parseval3 {e1 e2 e3 : P3}
    (h11 : dot3 e1 e1 = 1) (h22 : dot3 e2 e2 = 1) (h33 : dot3 e3 e3 = 1)
    (h12 : dot3 e1 e2 = 0) (h13 : dot3 e1 e3 = 0) (h23 : dot3 e2 e3 = 0)
    (z : P3) :
    dot3 z e1 ^ 2 + dot3 z e2 ^ 2 + dot3 z e3 ^ 2 = dot3 z z := by
  let E : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => match i with | 0 => e1 j | 1 => e2 j | 2 => e3 j
  have hEE : E * E.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
        Fin.sum_univ_three, Fin.isValue, ↓reduceIte]
    · exact h11
    · exact h12
    · exact h13
    · rw [show e2 0 * e1 0 + e2 1 * e1 1 + e2 2 * e1 2 = dot3 e1 e2 by unfold dot3; ring]; exact h12
    · exact h22
    · exact h23
    · rw [show e3 0 * e1 0 + e3 1 * e1 1 + e3 2 * e1 2 = dot3 e1 e3 by unfold dot3; ring]; exact h13
    · rw [show e3 0 * e2 0 + e3 1 * e2 1 + e3 2 * e2 2 = dot3 e2 e3 by unfold dot3; ring]; exact h23
    · exact h33
  have hEtE : E.transpose * E = 1 := mul_eq_one_comm.mp hEE
  have entry : ∀ i j : Fin 3,
      e1 i * e1 j + e2 i * e2 j + e3 i * e3 j = if i = j then 1 else 0 := fun i j => by
    have h := congrFun (congrFun hEtE i) j
    simpa [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_three] using h
  have h00 := entry 0 0
  have h11' := entry 1 1
  have h22' := entry 2 2
  have h01 := entry 0 1
  have h02 := entry 0 2
  have h12' := entry 1 2
  simp only [↓reduceIte, Fin.reduceEq] at h00 h11' h22' h01 h02 h12'
  unfold dot3
  linear_combination
    z 0 ^ 2 * h00 + z 1 ^ 2 * h11' + z 2 ^ 2 * h22' +
    2 * z 0 * z 1 * h01 + 2 * z 0 * z 2 * h02 + 2 * z 1 * z 2 * h12'

private noncomputable def triFrame (a b c : P3) : P3 × P3 × P3 :=
  let u := b - a
  let v := c - a
  let w := v - (1 / 2 : ℝ) • u
  let e1 := (Real.sqrt (32 / 27))⁻¹ • u
  let e2 := (Real.sqrt (64 / 27))⁻¹ • w
  let e3 := cross3 e1 e2
  (e1, e2, e3)

private lemma triFrame_spec {a b c : P3}
    (hab : distSq a b = 32 / 27) (hac : distSq a c = 8 / 3) (hbc : distSq b c = 8 / 3) :
    let f := triFrame a b c
    let e1 := f.1
    let e2 := f.2.1
    let e3 := f.2.2
    dot3 e1 e1 = 1 ∧ dot3 e2 e2 = 1 ∧ dot3 e3 e3 = 1 ∧
    dot3 e1 e2 = 0 ∧ dot3 e1 e3 = 0 ∧ dot3 e2 e3 = 0 ∧
    b - a = Real.sqrt (32 / 27) • e1 ∧
    c - a = (Real.sqrt (32 / 27) / 2) • e1 + Real.sqrt (64 / 27) • e2 := by
  dsimp only [triFrame]
  set r1 := Real.sqrt (32 / 27)
  set r2 := Real.sqrt (64 / 27)
  have hr1sq : r1 ^ 2 = 32 / 27 := Real.sq_sqrt (by norm_num)
  have hr2sq : r2 ^ 2 = 64 / 27 := Real.sq_sqrt (by norm_num)
  have hr1ne : r1 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hr2ne : r2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  set u := b - a
  set v := c - a
  set w := v - (1 / 2 : ℝ) • u
  set e1 := r1⁻¹ • u
  set e2 := r2⁻¹ • w
  set e3 := cross3 e1 e2
  have huu : dot3 u u = 32 / 27 := by
    have : dot3 u u = distSq a b := by
      simp only [u, dot3, distSq, PiLp.sub_apply]; ring
    linarith
  have hvv : dot3 v v = 8 / 3 := by
    have : dot3 v v = distSq a c := by
      simp only [v, dot3, distSq, PiLp.sub_apply]; ring
    linarith
  have huv : dot3 u v = 16 / 27 := by
    have hpol : distSq b c = dot3 u u - 2 * dot3 u v + dot3 v v := by
      simp only [u, v, dot3, distSq, PiLp.sub_apply]; ring
    linarith
  have hww : dot3 w w = 64 / 27 := by
    have : dot3 w w = dot3 v v - dot3 u v + (1 / 4) * dot3 u u := by
      simp only [w, dot3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    linarith
  have huw : dot3 u w = 0 := by
    have : dot3 u w = dot3 u v - (1 / 2) * dot3 u u := by
      simp only [w, dot3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    linarith
  have h11 : dot3 e1 e1 = 1 := by
    have : dot3 e1 e1 = (r1 ^ 2)⁻¹ * dot3 u u := by
      simp only [e1, dot3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, hr1sq, huu]; norm_num
  have h22 : dot3 e2 e2 = 1 := by
    have : dot3 e2 e2 = (r2 ^ 2)⁻¹ * dot3 w w := by
      simp only [e2, dot3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, hr2sq, hww]; norm_num
  have h12 : dot3 e1 e2 = 0 := by
    have : dot3 e1 e2 = r1⁻¹ * r2⁻¹ * dot3 u w := by
      simp only [e1, e2, dot3, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, huw, mul_zero]
  have h13 : dot3 e1 e3 = 0 := dot3_cross3_left e1 e2
  have h23 : dot3 e2 e3 = 0 := dot3_cross3_right e1 e2
  have h33 : dot3 e3 e3 = 1 := by
    rw [dot3_cross3_self e1 e2, h11, h22, h12]; norm_num
  have hba : b - a = r1 • e1 := by
    change u = r1 • (r1⁻¹ • u)
    rw [smul_smul, mul_inv_cancel₀ hr1ne, one_smul]
  have hca : c - a = (r1 / 2) • e1 + r2 • e2 := by
    change v = (r1 / 2) • (r1⁻¹ • u) + r2 • (r2⁻¹ • w)
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hr2ne, one_smul]
    have : r1 / 2 * r1⁻¹ = (1 / 2 : ℝ) := by field_simp [hr1ne]
    rw [this]
    simp [w]
  exact ⟨h11, h22, h33, h12, h13, h23, hba, hca⟩

private lemma exists_isometry_tri {p0 p1 p2 q0 q1 q2 : P3}
    (hp01 : distSq p0 p1 = 32 / 27) (hp02 : distSq p0 p2 = 8 / 3) (hp12 : distSq p1 p2 = 8 / 3)
    (hq01 : distSq q0 q1 = 32 / 27) (hq02 : distSq q0 q2 = 8 / 3) (hq12 : distSq q1 q2 = 8 / 3) :
    ∃ Φ : P3 → P3,
      Φ p0 = q0 ∧ Φ p1 = q1 ∧ Φ p2 = q2 ∧ ∀ x y : P3, distSq (Φ x) (Φ y) = distSq x y := by
  obtain ⟨he11, he22, he33, he12, he13, he23, hpba, hpca⟩ := triFrame_spec hp01 hp02 hp12
  obtain ⟨hf11, hf22, hf33, hf12, hf13, hf23, hqba, hqca⟩ := triFrame_spec hq01 hq02 hq12
  set e1 := (triFrame p0 p1 p2).1
  set e2 := (triFrame p0 p1 p2).2.1
  set e3 := (triFrame p0 p1 p2).2.2
  set f1 := (triFrame q0 q1 q2).1
  set f2 := (triFrame q0 q1 q2).2.1
  set f3 := (triFrame q0 q1 q2).2.2
  let Φ : P3 → P3 := fun x =>
    q0 + dot3 (x - p0) e1 • f1 + dot3 (x - p0) e2 • f2 + dot3 (x - p0) e3 • f3
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · have h0 : ∀ e, dot3 0 e = 0 := fun e => by simp [dot3]
    simp [Φ, h0]
  · have h1 : dot3 (p1 - p0) e1 = Real.sqrt (32 / 27) := by
      rw [hpba]
      have : dot3 (Real.sqrt (32 / 27) • e1) e1 = Real.sqrt (32 / 27) * dot3 e1 e1 := by
        simp only [dot3, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, he11, mul_one]
    have h2 : dot3 (p1 - p0) e2 = 0 := by
      rw [hpba]
      have : dot3 (Real.sqrt (32 / 27) • e1) e2 = Real.sqrt (32 / 27) * dot3 e1 e2 := by
        simp only [dot3, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, he12, mul_zero]
    have h3 : dot3 (p1 - p0) e3 = 0 := by
      rw [hpba]
      have : dot3 (Real.sqrt (32 / 27) • e1) e3 = Real.sqrt (32 / 27) * dot3 e1 e3 := by
        simp only [dot3, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, he13, mul_zero]
    simp only [Φ, h1, h2, h3, zero_smul, add_zero]
    rw [← hqba]; abel
  · have h1 : dot3 (p2 - p0) e1 = Real.sqrt (32 / 27) / 2 := by
      rw [hpca]
      have : dot3 ((Real.sqrt (32 / 27) / 2) • e1 + Real.sqrt (64 / 27) • e2) e1 =
          (Real.sqrt (32 / 27) / 2) * dot3 e1 e1 + Real.sqrt (64 / 27) * dot3 e1 e2 := by
        simp only [dot3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, he11, he12]; ring
    have h2 : dot3 (p2 - p0) e2 = Real.sqrt (64 / 27) := by
      rw [hpca]
      have : dot3 ((Real.sqrt (32 / 27) / 2) • e1 + Real.sqrt (64 / 27) • e2) e2 =
          (Real.sqrt (32 / 27) / 2) * dot3 e1 e2 + Real.sqrt (64 / 27) * dot3 e2 e2 := by
        simp only [dot3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, he12, he22]; ring
    have h3 : dot3 (p2 - p0) e3 = 0 := by
      rw [hpca]
      have : dot3 ((Real.sqrt (32 / 27) / 2) • e1 + Real.sqrt (64 / 27) • e2) e3 =
          (Real.sqrt (32 / 27) / 2) * dot3 e1 e3 + Real.sqrt (64 / 27) * dot3 e2 e3 := by
        simp only [dot3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, he13, he23]; ring
    simp only [Φ, h1, h2, h3, zero_smul, add_zero]
    rw [add_assoc, ← hqca]; abel
  · intro x y
    set z := x - y
    have hsub : ∀ i : Fin 3, Φ x i - Φ y i =
        dot3 z e1 * f1 i + dot3 z e2 * f2 i + dot3 z e3 * f3 i := fun i => by
      simp only [Φ, z, dot3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hLHS : distSq (Φ x) (Φ y) =
        dot3 z e1 ^ 2 * dot3 f1 f1 + dot3 z e2 ^ 2 * dot3 f2 f2 + dot3 z e3 ^ 2 * dot3 f3 f3 +
        2 * dot3 z e1 * dot3 z e2 * dot3 f1 f2 +
        2 * dot3 z e1 * dot3 z e3 * dot3 f1 f3 +
        2 * dot3 z e2 * dot3 z e3 * dot3 f2 f3 := by
      simp only [distSq, hsub, dot3]; ring
    rw [hLHS, hf11, hf22, hf33, hf12, hf13, hf23]
    have hsimp : dot3 z e1 ^ 2 * 1 + dot3 z e2 ^ 2 * 1 + dot3 z e3 ^ 2 * 1 +
        2 * dot3 z e1 * dot3 z e2 * 0 + 2 * dot3 z e1 * dot3 z e3 * 0 +
        2 * dot3 z e2 * dot3 z e3 * 0 =
        dot3 z e1 ^ 2 + dot3 z e2 ^ 2 + dot3 z e3 ^ 2 := by ring
    rw [hsimp, parseval3 he11 he22 he33 he12 he13 he23 z]
    simp only [z, dot3, distSq, PiLp.sub_apply]; ring

private lemma fin5_eq_of_ne4 {k a b c x y : Fin 5}
    (ha : a ≠ k) (hb : b ≠ k) (hc : c ≠ k) (hx : x ≠ k) (hy : y ≠ k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c) : x = y := by
  have huniv : ({k, a, b, c, x} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Finset.card_insert_of_notMem, ha.symm, hb.symm, hc.symm, hx.symm,
      hab, hac, hbc, hxa.symm, hxb.symm, hxc.symm]
  have hyin : y ∈ ({k, a, b, c, x} : Finset (Fin 5)) := by
    rw [huniv]; exact Finset.mem_univ y
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyin
  rcases hyin with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hy
  · exact absurd rfl hya
  · exact absurd rfl hyb
  · exact absurd rfl hyc
  · rfl

private noncomputable def nD0 : P3 := !₂[0, 0, -5 / 6]
private noncomputable def nQ1 : P3 := !₂[0, 0, 5 / 6]
private noncomputable def nQ2 : P3 := !₂[Real.sqrt 23 / 6, 1 / 2, 1 / 2]
private noncomputable def nQ3 : P3 := !₂[Real.sqrt 23 / 6, -1 / 2, 1 / 2]
private noncomputable def nQ4 : P3 := !₂[Real.sqrt 23 / 6, 1 / 2, -1 / 2]
private noncomputable def nQ5 : P3 := !₂[Real.sqrt 23 / 6, -1 / 2, -1 / 2]
private noncomputable def nQ6 : P3 :=
  !₂[Real.sqrt 23 / 24 - 3 * Real.sqrt 2 / 16, 1 / 8 + Real.sqrt 2 * Real.sqrt 23 / 16, 0]
private noncomputable def nQ8 : P3 :=
  !₂[Real.sqrt 23 / 24 + 3 * Real.sqrt 2 / 16, 1 / 8 - Real.sqrt 2 * Real.sqrt 23 / 16, 0]
private noncomputable def nQ7 : P3 :=
  !₂[Real.sqrt 23 / 24 - 3 * Real.sqrt 2 / 16, -1 / 8 - Real.sqrt 2 * Real.sqrt 23 / 16, 0]
private noncomputable def nQ9 : P3 :=
  !₂[Real.sqrt 23 / 24 + 3 * Real.sqrt 2 / 16, -1 / 8 + Real.sqrt 2 * Real.sqrt 23 / 16, 0]

private lemma nechushtan_core_edges :
    distSq nD0 nQ4 = 1 ∧ distSq nD0 nQ5 = 1 ∧
    distSq nD0 nQ6 = 1 ∧ distSq nD0 nQ7 = 1 ∧
    distSq nD0 nQ8 = 1 ∧ distSq nD0 nQ9 = 1 ∧
    distSq nQ4 nQ5 = 1 ∧
    distSq nQ1 nQ2 = 1 ∧ distSq nQ1 nQ6 = 1 ∧ distSq nQ1 nQ8 = 1 ∧
    distSq nQ4 nQ2 = 1 ∧ distSq nQ4 nQ6 = 1 ∧ distSq nQ4 nQ8 = 1 ∧
    distSq nQ2 nQ6 = 1 ∧ distSq nQ2 nQ8 = 1 ∧ distSq nQ6 nQ8 = 1 ∧
    distSq nQ1 nQ3 = 1 ∧ distSq nQ1 nQ7 = 1 ∧ distSq nQ1 nQ9 = 1 ∧
    distSq nQ5 nQ3 = 1 ∧ distSq nQ5 nQ7 = 1 ∧ distSq nQ5 nQ9 = 1 ∧
    distSq nQ3 nQ7 = 1 ∧ distSq nQ3 nQ9 = 1 ∧ distSq nQ7 nQ9 = 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs23 : Real.sqrt 23 ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nD0 nQ4; rw [distSq_vec]; ring_nf; rw [hs23]; norm_num
  · unfold nD0 nQ5; rw [distSq_vec]; ring_nf; rw [hs23]; norm_num
  · unfold nD0 nQ6; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nD0 nQ7; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nD0 nQ8; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nD0 nQ9; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ4 nQ5; rw [distSq_vec]; norm_num
  · unfold nQ1 nQ2; rw [distSq_vec]; ring_nf; rw [hs23]; norm_num
  · unfold nQ1 nQ6; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ1 nQ8; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ4 nQ2; rw [distSq_vec]; norm_num
  · unfold nQ4 nQ6; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ4 nQ8; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ2 nQ6; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ2 nQ8; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ6 nQ8; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ1 nQ3; rw [distSq_vec]; ring_nf; rw [hs23]; norm_num
  · unfold nQ1 nQ7; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ1 nQ9; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ5 nQ3; rw [distSq_vec]; norm_num
  · unfold nQ5 nQ7; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ5 nQ9; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ3 nQ7; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ3 nQ9; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num
  · unfold nQ7 nQ9; rw [distSq_vec]; ring_nf; rw [hs2, hs23]; norm_num

private lemma nechushtan_attach_exists :
    ∃ G0 C0 : P3,
      distSq nD0 G0 = 32 / 27 ∧ distSq nD0 C0 = 8 / 3 ∧ distSq G0 C0 = 8 / 3 ∧
      distSq C0 nQ1 = 1 ∧ distSq G0 nQ2 = 1 ∧ distSq G0 nQ3 = 1 := by
  set s23 := Real.sqrt 23
  set s2423 := Real.sqrt 2423
  have hs23 : s23 ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  have hs2423 : s2423 ^ 2 = 2423 := Real.sq_sqrt (by norm_num)
  have hs23_lo : (47 : ℝ) / 10 ≤ s23 := by nlinarith [Real.sqrt_nonneg 23, hs23]
  have hs23_hi : s23 ≤ 48 / 10 := by nlinarith [Real.sqrt_nonneg 23, hs23]
  have hs2423_lo : (49 : ℝ) ≤ s2423 := by nlinarith [Real.sqrt_nonneg 2423, hs2423]
  have hs2423_hi : s2423 ≤ 50 := by nlinarith [Real.sqrt_nonneg 2423, hs2423]
  let xG : ℝ := (77 * s23 + 8 * s2423) / 783
  let zG : ℝ := (-73 - 2 * s23 * s2423) / 1566
  have hxG_lo : (9 : ℝ) / 10 ≤ xG := by dsimp only [xG]; linarith
  have hxG_hi : xG ≤ 1 := by dsimp only [xG]; linarith
  have hxG_ne : xG ≠ 0 := by linarith
  have hzG_lo : (-4 : ℝ) / 10 ≤ zG := by dsimp only [zG]; nlinarith
  have hzG_hi : zG ≤ -3 / 10 := by dsimp only [zG]; nlinarith
  let xC : ℝ := (xG ^ 2 + (1 / 2 - zG) ^ 2 - 16 / 9) / (2 * xG)
  have hrad : 0 ≤ (8 : ℝ) / 9 - xC ^ 2 := by
    have hrhs_lo : -(1 : ℝ) / 2 ≤ xG ^ 2 + (1 / 2 - zG) ^ 2 - 16 / 9 := by nlinarith
    have hrhs_hi : xG ^ 2 + (1 / 2 - zG) ^ 2 - 16 / 9 ≤ 1 / 2 := by nlinarith
    have hxC_lo : -(1 : ℝ) / 2 ≤ xC := by
      dsimp only [xC]
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * xG)]
      linarith
    have hxC_hi : xC ≤ 1 / 2 := by
      dsimp only [xC]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * xG)]
      linarith
    nlinarith
  set yC := Real.sqrt (8 / 9 - xC ^ 2)
  have hyC : yC ^ 2 = 8 / 9 - xC ^ 2 := Real.sq_sqrt hrad
  refine ⟨!₂[xG, 0, zG], !₂[xC, yC, 1 / 2], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nD0; rw [distSq_vec]; dsimp only [xG, zG]; ring_nf; rw [hs23, hs2423]; ring
  · unfold nD0; rw [distSq_vec]; linarith [hyC]
  · rw [distSq_vec]
    have hmul : 2 * xG * xC = xG ^ 2 + (1 / 2 - zG) ^ 2 - 16 / 9 := by
      dsimp only [xC]; field_simp [hxG_ne]
    nlinarith [hyC, hmul]
  · unfold nQ1; rw [distSq_vec]; linarith [hyC]
  · unfold nQ2; rw [distSq_vec]; dsimp only [xG, zG]
    rw [show Real.sqrt 23 = s23 from rfl]
    ring_nf; rw [hs23, hs2423]; ring
  · unfold nQ3; rw [distSq_vec]; dsimp only [xG, zG]
    rw [show Real.sqrt 23 = s23 from rfl]
    ring_nf; rw [hs23, hs2423]; ring

private lemma exists_blocker (p q r : P3)
    (hpq : distSq p q = 32 / 27) (hpr : distSq p r = 8 / 3) (hqr : distSq q r = 8 / 3) :
    ∃ s : Finset P3,
      ∀ (t : Finset P3), s ⊆ t →
        ∀ (hp : p ∈ t) (hq : q ∈ t) (hr : r ∈ t)
          (c : ((unitDistanceGraph 3).induce (t : Set _)).Coloring (Fin 5)),
          ¬ (c ⟨p, hp⟩ = c ⟨q, hq⟩ ∧ c ⟨q, hq⟩ = c ⟨r, hr⟩) := by
  obtain ⟨hD0Q4, hD0Q5, hD0Q6, hD0Q7, hD0Q8, hD0Q9, hQ4Q5,
    hQ1Q2, hQ1Q6, hQ1Q8, hQ4Q2, hQ4Q6, hQ4Q8, hQ2Q6, hQ2Q8, hQ6Q8,
    hQ1Q3, hQ1Q7, hQ1Q9, hQ5Q3, hQ5Q7, hQ5Q9, hQ3Q7, hQ3Q9, hQ7Q9⟩ := nechushtan_core_edges
  obtain ⟨G0, C0, hD0G0, hD0C0, hG0C0, hC0Q1, hG0Q2, hG0Q3⟩ := nechushtan_attach_exists
  obtain ⟨Φ, hΦD, hΦG, hΦC, hΦd⟩ := exists_isometry_tri hD0G0 hD0C0 hG0C0 hpq hpr hqr
  let s : Finset P3 := {Φ nQ1, Φ nQ2, Φ nQ3, Φ nQ4, Φ nQ5, Φ nQ6, Φ nQ7, Φ nQ8, Φ nQ9}
  refine ⟨s, fun t hst hp hq hr c ⟨hcpq, hcqr⟩ => ?_⟩
  have hm1 : Φ nQ1 ∈ t := hst (by simp [s])
  have hm2 : Φ nQ2 ∈ t := hst (by simp [s])
  have hm3 : Φ nQ3 ∈ t := hst (by simp [s])
  have hm4 : Φ nQ4 ∈ t := hst (by simp [s])
  have hm5 : Φ nQ5 ∈ t := hst (by simp [s])
  have hm6 : Φ nQ6 ∈ t := hst (by simp [s])
  have hm7 : Φ nQ7 ∈ t := hst (by simp [s])
  have hm8 : Φ nQ8 ∈ t := hst (by simp [s])
  have hm9 : Φ nQ9 ∈ t := hst (by simp [s])
  let k : Fin 5 := c ⟨p, hp⟩
  have hcq : c ⟨q, hq⟩ = k := hcpq.symm
  have hcr : c ⟨r, hr⟩ = k := hcqr.symm.trans hcq
  have hne1 : c ⟨Φ nQ1, hm1⟩ ≠ k := by
    rw [← hcr]
    exact (color_ne_of_distSq c hr hm1 (by rw [← hΦC, hΦd]; exact hC0Q1)).symm
  have hne2 : c ⟨Φ nQ2, hm2⟩ ≠ k := by
    rw [← hcq]
    exact (color_ne_of_distSq c hq hm2 (by rw [← hΦG, hΦd]; exact hG0Q2)).symm
  have hne3 : c ⟨Φ nQ3, hm3⟩ ≠ k := by
    rw [← hcq]
    exact (color_ne_of_distSq c hq hm3 (by rw [← hΦG, hΦd]; exact hG0Q3)).symm
  have hne4 : c ⟨Φ nQ4, hm4⟩ ≠ k :=
    (color_ne_of_distSq c hp hm4 (by rw [← hΦD, hΦd]; exact hD0Q4)).symm
  have hne5 : c ⟨Φ nQ5, hm5⟩ ≠ k :=
    (color_ne_of_distSq c hp hm5 (by rw [← hΦD, hΦd]; exact hD0Q5)).symm
  have hne6 : c ⟨Φ nQ6, hm6⟩ ≠ k :=
    (color_ne_of_distSq c hp hm6 (by rw [← hΦD, hΦd]; exact hD0Q6)).symm
  have hne7 : c ⟨Φ nQ7, hm7⟩ ≠ k :=
    (color_ne_of_distSq c hp hm7 (by rw [← hΦD, hΦd]; exact hD0Q7)).symm
  have hne8 : c ⟨Φ nQ8, hm8⟩ ≠ k :=
    (color_ne_of_distSq c hp hm8 (by rw [← hΦD, hΦd]; exact hD0Q8)).symm
  have hne9 : c ⟨Φ nQ9, hm9⟩ ≠ k :=
    (color_ne_of_distSq c hp hm9 (by rw [← hΦD, hΦd]; exact hD0Q9)).symm
  have heq14 : c ⟨Φ nQ1, hm1⟩ = c ⟨Φ nQ4, hm4⟩ :=
    fin5_eq_of_ne4 hne2 hne6 hne8 hne1 hne4
      (color_ne_of_distSq c hm2 hm6 (by rw [hΦd]; exact hQ2Q6))
      (color_ne_of_distSq c hm2 hm8 (by rw [hΦd]; exact hQ2Q8))
      (color_ne_of_distSq c hm6 hm8 (by rw [hΦd]; exact hQ6Q8))
      (color_ne_of_distSq c hm1 hm2 (by rw [hΦd]; exact hQ1Q2))
      (color_ne_of_distSq c hm1 hm6 (by rw [hΦd]; exact hQ1Q6))
      (color_ne_of_distSq c hm1 hm8 (by rw [hΦd]; exact hQ1Q8))
      (color_ne_of_distSq c hm4 hm2 (by rw [hΦd]; exact hQ4Q2))
      (color_ne_of_distSq c hm4 hm6 (by rw [hΦd]; exact hQ4Q6))
      (color_ne_of_distSq c hm4 hm8 (by rw [hΦd]; exact hQ4Q8))
  have heq15 : c ⟨Φ nQ1, hm1⟩ = c ⟨Φ nQ5, hm5⟩ :=
    fin5_eq_of_ne4 hne3 hne7 hne9 hne1 hne5
      (color_ne_of_distSq c hm3 hm7 (by rw [hΦd]; exact hQ3Q7))
      (color_ne_of_distSq c hm3 hm9 (by rw [hΦd]; exact hQ3Q9))
      (color_ne_of_distSq c hm7 hm9 (by rw [hΦd]; exact hQ7Q9))
      (color_ne_of_distSq c hm1 hm3 (by rw [hΦd]; exact hQ1Q3))
      (color_ne_of_distSq c hm1 hm7 (by rw [hΦd]; exact hQ1Q7))
      (color_ne_of_distSq c hm1 hm9 (by rw [hΦd]; exact hQ1Q9))
      (color_ne_of_distSq c hm5 hm3 (by rw [hΦd]; exact hQ5Q3))
      (color_ne_of_distSq c hm5 hm7 (by rw [hΦd]; exact hQ5Q7))
      (color_ne_of_distSq c hm5 hm9 (by rw [hΦd]; exact hQ5Q9))
  exact color_ne_of_distSq c hm4 hm5 (by rw [hΦd]; exact hQ4Q5) (heq14.symm.trans heq15)

private lemma scaffold_four_triples
    {cA cB cC cD cE cF cG cH cI cJ cK : Fin 5}
    (hGH : cG ≠ cH) (hGI : cG ≠ cI) (hGJ : cG ≠ cJ)
    (hHI : cH ≠ cI) (hHJ : cH ≠ cJ) (hIJ : cI ≠ cJ)
    (hDE : cD ≠ cE) (hDF : cD ≠ cF) (hDK : cD ≠ cK)
    (hEF : cE ≠ cF) (hEK : cE ≠ cK) (hFK : cF ≠ cK)
    (hAG : cA ≠ cG) (hAH : cA ≠ cH) (hAJ : cA ≠ cJ)
    (hBG : cB ≠ cG) (hBI : cB ≠ cI) (hBJ : cB ≠ cJ)
    (hCH : cC ≠ cH) (hCI : cC ≠ cI) (hCJ : cC ≠ cJ)
    (hAD : cA ≠ cD) (hAE : cA ≠ cE) (hAK : cA ≠ cK)
    (hBD : cB ≠ cD) (hBF : cB ≠ cF) (hBK : cB ≠ cK)
    (hCE : cC ≠ cE) (hCF : cC ≠ cF) (hCK : cC ≠ cK) :
    (cA = cB ∧ cB = cC) ∨ (cD = cG ∧ cG = cC) ∨
    (cE = cH ∧ cH = cB) ∨ (cF = cI ∧ cI = cA) := by
  have hS_lt : ({cG, cH, cI, cJ} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
    simp [Finset.card_insert_of_notMem, hGH, hGI, hGJ, hHI, hHJ, hIJ]
  obtain ⟨u, _, hu_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hS_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
  obtain ⟨huG, huH, huI, huJ⟩ := hu_not
  have huniv : ({cG, cH, cI, cJ, u} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Finset.card_insert_of_notMem, hGH, hGI, hGJ, hHI, hHJ, hIJ,
      Ne.symm huG, Ne.symm huH, Ne.symm huI, Ne.symm huJ]
  have mem_u : ∀ x : Fin 5, x = cG ∨ x = cH ∨ x = cI ∨ x = cJ ∨ x = u := fun x => by
    have hx : x ∈ ({cG, cH, cI, cJ, u} : Finset (Fin 5)) := by rw [huniv]; exact Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  have hA_cases : cA = cI ∨ cA = u := by
    rcases mem_u cA with h | h | h | h | h
    · exact absurd h hAG
    · exact absurd h hAH
    · exact Or.inl h
    · exact absurd h hAJ
    · exact Or.inr h
  have hB_cases : cB = cH ∨ cB = u := by
    rcases mem_u cB with h | h | h | h | h
    · exact absurd h hBG
    · exact Or.inl h
    · exact absurd h hBI
    · exact absurd h hBJ
    · exact Or.inr h
  have hC_cases : cC = cG ∨ cC = u := by
    rcases mem_u cC with h | h | h | h | h
    · exact Or.inl h
    · exact absurd h hCH
    · exact absurd h hCI
    · exact absurd h hCJ
    · exact Or.inr h
  have hT_lt : ({cD, cE, cF, cK} : Finset (Fin 5)).card < (Finset.univ : Finset (Fin 5)).card := by
    simp [Finset.card_insert_of_notMem, hDE, hDF, hDK, hEF, hEK, hFK]
  obtain ⟨v, _, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hT_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
  obtain ⟨hvD, hvE, hvF, hvK⟩ := hv_not
  have hunivT : ({cD, cE, cF, cK, v} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    simp [Finset.card_insert_of_notMem, hDE, hDF, hDK, hEF, hEK, hFK,
      Ne.symm hvD, Ne.symm hvE, Ne.symm hvF, Ne.symm hvK]
  have mem_v : ∀ x : Fin 5, x = cD ∨ x = cE ∨ x = cF ∨ x = cK ∨ x = v := fun x => by
    have hx : x ∈ ({cD, cE, cF, cK, v} : Finset (Fin 5)) := by rw [hunivT]; exact Finset.mem_univ x
    simpa [Finset.mem_insert, Finset.mem_singleton] using hx
  rcases hA_cases with hAI | hAu <;> rcases hB_cases with hBH | hBu <;> rcases hC_cases with hCG | hCu
  · rcases mem_v cG with h | h | h | h | h
    · exact Or.inr (Or.inl ⟨h.symm, hCG.symm⟩)
    · exact absurd (hCG.trans h) hCE
    · exact absurd (hCG.trans h) hCF
    · exact absurd (hCG.trans h) hCK
    · rcases mem_v cH with h2 | h2 | h2 | h2 | h2
      · exact absurd (hBH.trans h2) hBD
      · exact Or.inr (Or.inr (Or.inl ⟨h2.symm, hBH.symm⟩))
      · exact absurd (hBH.trans h2) hBF
      · exact absurd (hBH.trans h2) hBK
      · exact absurd (h.trans h2.symm) hGH
  · rcases mem_v cI with h | h | h | h | h
    · exact absurd (hAI.trans h) hAD
    · exact absurd (hAI.trans h) hAE
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hAI.symm⟩))
    · exact absurd (hAI.trans h) hAK
    · rcases mem_v cH with h2 | h2 | h2 | h2 | h2
      · exact absurd (hBH.trans h2) hBD
      · exact Or.inr (Or.inr (Or.inl ⟨h2.symm, hBH.symm⟩))
      · exact absurd (hBH.trans h2) hBF
      · exact absurd (hBH.trans h2) hBK
      · exact absurd (h2.trans h.symm) hHI
  · rcases mem_v cG with h | h | h | h | h
    · exact Or.inr (Or.inl ⟨h.symm, hCG.symm⟩)
    · exact absurd (hCG.trans h) hCE
    · exact absurd (hCG.trans h) hCF
    · exact absurd (hCG.trans h) hCK
    · rcases mem_v cI with h2 | h2 | h2 | h2 | h2
      · exact absurd (hAI.trans h2) hAD
      · exact absurd (hAI.trans h2) hAE
      · exact Or.inr (Or.inr (Or.inr ⟨h2.symm, hAI.symm⟩))
      · exact absurd (hAI.trans h2) hAK
      · exact absurd (h.trans h2.symm) hGI
  · rcases mem_v cI with h | h | h | h | h
    · exact absurd (hAI.trans h) hAD
    · exact absurd (hAI.trans h) hAE
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hAI.symm⟩))
    · exact absurd (hAI.trans h) hAK
    · rcases mem_v u with h2 | h2 | h2 | h2 | h2
      · exact absurd (hBu.trans h2) hBD
      · exact absurd (hCu.trans h2) hCE
      · exact absurd (hBu.trans h2) hBF
      · exact absurd (hBu.trans h2) hBK
      · exact absurd (h2.trans h.symm) huI
  · rcases mem_v cG with h | h | h | h | h
    · exact Or.inr (Or.inl ⟨h.symm, hCG.symm⟩)
    · exact absurd (hCG.trans h) hCE
    · exact absurd (hCG.trans h) hCF
    · exact absurd (hCG.trans h) hCK
    · rcases mem_v cH with h2 | h2 | h2 | h2 | h2
      · exact absurd (hBH.trans h2) hBD
      · exact Or.inr (Or.inr (Or.inl ⟨h2.symm, hBH.symm⟩))
      · exact absurd (hBH.trans h2) hBF
      · exact absurd (hBH.trans h2) hBK
      · exact absurd (h.trans h2.symm) hGH
  · rcases mem_v cH with h | h | h | h | h
    · exact absurd (hBH.trans h) hBD
    · exact Or.inr (Or.inr (Or.inl ⟨h.symm, hBH.symm⟩))
    · exact absurd (hBH.trans h) hBF
    · exact absurd (hBH.trans h) hBK
    · rcases mem_v u with h2 | h2 | h2 | h2 | h2
      · exact absurd (hAu.trans h2) hAD
      · exact absurd (hAu.trans h2) hAE
      · exact absurd (hCu.trans h2) hCF
      · exact absurd (hAu.trans h2) hAK
      · exact absurd (h2.trans h.symm) huH
  · rcases mem_v cG with h | h | h | h | h
    · exact Or.inr (Or.inl ⟨h.symm, hCG.symm⟩)
    · exact absurd (hCG.trans h) hCE
    · exact absurd (hCG.trans h) hCF
    · exact absurd (hCG.trans h) hCK
    · rcases mem_v u with h2 | h2 | h2 | h2 | h2
      · exact absurd (hAu.trans h2) hAD
      · exact absurd (hAu.trans h2) hAE
      · exact absurd (hBu.trans h2) hBF
      · exact absurd (hAu.trans h2) hAK
      · exact absurd (h2.trans h.symm) huG
  · exact Or.inl ⟨hAu.trans hBu.symm, hBu.trans hCu.symm⟩

end Helpers

theorem OMA.solution : OMA.R_mo_483734_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_mo_483734_R1_H2_R1_H1_R1.H1
  set s2 := Real.sqrt 2
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  let c0 : ℝ := 1 / (9 * s2)
  have hc0sq : c0 ^ 2 = 1 / 162 := by
    dsimp only [c0]; field_simp [ne_of_gt hs2pos]; linarith [hs2]
  let A : P3 := !₂[15 * c0, 0 * c0, 0 * c0]
  let B : P3 := !₂[0 * c0, 15 * c0, 0 * c0]
  let C : P3 := !₂[0 * c0, 0 * c0, 15 * c0]
  let D : P3 := !₂[4 * c0, 4 * c0, (-5) * c0]
  let E : P3 := !₂[4 * c0, (-5) * c0, 4 * c0]
  let F : P3 := !₂[(-5) * c0, 4 * c0, 4 * c0]
  let G : P3 := !₂[12 * c0, 12 * c0, 3 * c0]
  let H : P3 := !₂[12 * c0, 3 * c0, 12 * c0]
  let I : P3 := !₂[3 * c0, 12 * c0, 12 * c0]
  let J : P3 := !₂[3 * c0, 3 * c0, 3 * c0]
  let K : P3 := !₂[7 * c0, 7 * c0, 7 * c0]
  have hDG : distSq D G = 32 / 27 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have hDC : distSq D C = 8 / 3 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have hGC : distSq G C = 8 / 3 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have hEH : distSq E H = 32 / 27 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have hEB : distSq E B = 8 / 3 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have hHB : distSq H B = 8 / 3 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have hFI : distSq F I = 32 / 27 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have hFA : distSq F A = 8 / 3 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have hIA : distSq I A = 8 / 3 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  obtain ⟨s1, hs1⟩ := exists_blocker D G C hDG hDC hGC
  obtain ⟨s2b, hs2b⟩ := exists_blocker E H B hEH hEB hHB
  obtain ⟨s3, hs3⟩ := exists_blocker F I A hFI hFA hIA
  let S : Finset P3 := {A, B, C, D, E, F, G, H, I, J, K}
  let t : Finset P3 := S ∪ s1 ∪ s2b ∪ s3
  have hmA : A ∈ t := by simp [t, S]
  have hmB : B ∈ t := by simp [t, S]
  have hmC : C ∈ t := by simp [t, S]
  have hmD : D ∈ t := by simp [t, S]
  have hmE : E ∈ t := by simp [t, S]
  have hmF : F ∈ t := by simp [t, S]
  have hmG : G ∈ t := by simp [t, S]
  have hmH : H ∈ t := by simp [t, S]
  have hmI : I ∈ t := by simp [t, S]
  have hmJ : J ∈ t := by simp [t, S]
  have hmK : K ∈ t := by simp [t, S]
  have hs1t : s1 ⊆ t := fun z hz => by simp [t, hz]
  have hs2t : s2b ⊆ t := fun z hz => by simp [t, hz]
  have hs3t : s3 ⊆ t := fun z hz => by simp [t, hz]
  have hAB_ne : (⟨A, hmA⟩ : ↥t) ≠ ⟨B, hmB⟩ := by
    intro h
    have h0 : A 0 = B 0 := congrArg (fun p : ↥t => p.val 0) h
    simp only [A, B, Matrix.cons_val_zero] at h0
    have hc0pos : 0 < c0 := by dsimp only [c0]; positivity
    linarith
  have hAB_d : dist A B ≠ 1 := dist_ne_one_of_distSq (by
    have hABsq : distSq A B = 25 / 9 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
    linarith)
  refine ⟨t, ⟨A, hmA⟩, ⟨B, hmB⟩, hAB_ne, hAB_d, fun c => ?_⟩
  have eGH : distSq G H = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eGI : distSq G I = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eGJ : distSq G J = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eHI : distSq H I = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eHJ : distSq H J = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eIJ : distSq I J = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eDE : distSq D E = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eDF : distSq D F = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eDK : distSq D K = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eEF : distSq E F = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eEK : distSq E K = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eFK : distSq F K = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eAG : distSq A G = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eAH : distSq A H = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eAJ : distSq A J = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eBG : distSq B G = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eBI : distSq B I = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eBJ : distSq B J = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eCH : distSq C H = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eCI : distSq C I = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eCJ : distSq C J = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eAD : distSq A D = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eAE : distSq A E = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eAK : distSq A K = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eBD : distSq B D = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eBF : distSq B F = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eBK : distSq B K = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eCE : distSq C E = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eCF : distSq C F = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have eCK : distSq C K = 1 := distSq_scale hc0sq _ _ _ _ _ _ _ (by norm_num)
  have hfour := scaffold_four_triples
    (color_ne_of_distSq c hmG hmH eGH) (color_ne_of_distSq c hmG hmI eGI)
    (color_ne_of_distSq c hmG hmJ eGJ) (color_ne_of_distSq c hmH hmI eHI)
    (color_ne_of_distSq c hmH hmJ eHJ) (color_ne_of_distSq c hmI hmJ eIJ)
    (color_ne_of_distSq c hmD hmE eDE) (color_ne_of_distSq c hmD hmF eDF)
    (color_ne_of_distSq c hmD hmK eDK) (color_ne_of_distSq c hmE hmF eEF)
    (color_ne_of_distSq c hmE hmK eEK) (color_ne_of_distSq c hmF hmK eFK)
    (color_ne_of_distSq c hmA hmG eAG) (color_ne_of_distSq c hmA hmH eAH)
    (color_ne_of_distSq c hmA hmJ eAJ) (color_ne_of_distSq c hmB hmG eBG)
    (color_ne_of_distSq c hmB hmI eBI) (color_ne_of_distSq c hmB hmJ eBJ)
    (color_ne_of_distSq c hmC hmH eCH) (color_ne_of_distSq c hmC hmI eCI)
    (color_ne_of_distSq c hmC hmJ eCJ) (color_ne_of_distSq c hmA hmD eAD)
    (color_ne_of_distSq c hmA hmE eAE) (color_ne_of_distSq c hmA hmK eAK)
    (color_ne_of_distSq c hmB hmD eBD) (color_ne_of_distSq c hmB hmF eBF)
    (color_ne_of_distSq c hmB hmK eBK) (color_ne_of_distSq c hmC hmE eCE)
    (color_ne_of_distSq c hmC hmF eCF) (color_ne_of_distSq c hmC hmK eCK)
  rcases hfour with ⟨hAB, _⟩ | hDGC | hEHB | hFIA
  · exact hAB
  · exact absurd hDGC (hs1 t hs1t hmD hmG hmC c)
  · exact absurd hEHB (hs2b t hs2t hmE hmH hmB c)
  · exact absurd hFIA (hs3 t hs3t hmF hmI hmA c)
