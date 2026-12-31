import OMAReductions.R_least_surface_cells_around_unit_spheres_fcc_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_least_surface_cells_around_unit_spheres_fcc_R1_H2

open OMA.S_least_surface_cells_around_unit_spheres_fcc
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise Matrix

abbrev R3 : Type := Fin 3 → ℝ
abbrev R2 : Type := Fin 2 → ℝ

def D : Set E3 :=
  { x : E3 | |x 0| + |x 1| ≤ Real.sqrt 2 ∧ |x 0| + |x 2| ≤ Real.sqrt 2 ∧ |x 1| + |x 2| ≤ Real.sqrt 2 }

lemma D_isClosed : IsClosed D := by
  have hc (i : Fin 3) : Continuous (fun x : E3 => |x i|) :=
    (EuclideanSpace.proj i).continuous.abs
  have h01 : IsClosed { x : E3 | |x 0| + |x 1| ≤ Real.sqrt 2 } :=
    isClosed_le ((hc 0).add (hc 1)) continuous_const
  have h02 : IsClosed { x : E3 | |x 0| + |x 2| ≤ Real.sqrt 2 } :=
    isClosed_le ((hc 0).add (hc 2)) continuous_const
  have h12 : IsClosed { x : E3 | |x 1| + |x 2| ≤ Real.sqrt 2 } :=
    isClosed_le ((hc 1).add (hc 2)) continuous_const
  exact h01.inter (h02.inter h12)

lemma D_isCompact : IsCompact D := by
  refine Metric.isCompact_of_isClosed_isBounded D_isClosed ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : E3)]
  refine ⟨3 * Real.sqrt 2, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 : |x 0| ≤ Real.sqrt 2 := by linarith [hx.1, abs_nonneg (x 1)]
  have h1 : |x 1| ≤ Real.sqrt 2 := by linarith [hx.1, abs_nonneg (x 0)]
  have h2 : |x 2| ≤ Real.sqrt 2 := by linarith [hx.2.1, abs_nonneg (x 0)]
  have hsq : ‖x‖ ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs]
    have s2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), Real.sqrt_nonneg 2]
  by_contra! hlt
  nlinarith [Real.sqrt_nonneg 2]

lemma pair_le_sqrt2_of_le {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    |a| + |b| ≤ Real.sqrt 2 := by
  have hsq : (|a| + |b|) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]
  by_contra! hlt
  nlinarith [Real.sqrt_nonneg 2]

lemma ball_subset_D : Metric.ball (0 : E3) 1 ⊆ D := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsq
  exact ⟨pair_le_sqrt2_of_le (by nlinarith [sq_nonneg (x 2)]),
    pair_le_sqrt2_of_le (by nlinarith [sq_nonneg (x 1)]),
    pair_le_sqrt2_of_le (by nlinarith [sq_nonneg (x 0)])⟩

lemma D_ball_ae : volume (Metric.ball (0 : E3) 1 \ D) = 0 := by
  rw [sdiff_eq_empty.mpr ball_subset_D, measure_empty]

lemma round_step (y : ℝ) :
    ∃ m m' : ℤ,
      |y - (m : ℝ)| ≤ 1 / 2 ∧
      |y - (m' : ℝ)| = 1 - |y - (m : ℝ)| ∧
      (m' = m + 1 ∨ m' = m - 1) := by
  let m : ℤ := ⌊y + 1 / 2⌋
  have h1 : (m : ℝ) ≤ y + 1 / 2 := Int.floor_le (y + 1 / 2)
  have h2 : y + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one (y + 1 / 2)
  have habs : |y - (m : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases h : (m : ℝ) ≤ y
  · refine ⟨m, m + 1, habs, ?_, Or.inl rfl⟩
    push_cast
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    ring
  · have hlt : y < (m : ℝ) := lt_of_not_ge h
    refine ⟨m, m - 1, habs, ?_, Or.inr rfl⟩
    push_cast
    rw [abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
    ring

lemma d3_round (y0 y1 y2 : ℝ) :
    ∃ n0 n1 n2 S : ℤ,
      n0 + n1 + n2 = 2 * S ∧
      |y0 - (n0 : ℝ)| + |y1 - (n1 : ℝ)| ≤ 1 ∧
      |y0 - (n0 : ℝ)| + |y2 - (n2 : ℝ)| ≤ 1 ∧
      |y1 - (n1 : ℝ)| + |y2 - (n2 : ℝ)| ≤ 1 := by
  obtain ⟨m0, m0', h0, h0', hp0⟩ := round_step y0
  obtain ⟨m1, m1', h1, h1', hp1⟩ := round_step y1
  obtain ⟨m2, m2', h2, h2', hp2⟩ := round_step y2
  rcases Int.even_or_odd (m0 + m1 + m2) with ⟨S, hS⟩ | ⟨S, hS⟩
  · exact ⟨m0, m1, m2, S, by omega, by linarith, by linarith, by linarith⟩
  · by_cases c10 : |y1 - (m1 : ℝ)| ≤ |y0 - (m0 : ℝ)|
    · by_cases c20 : |y2 - (m2 : ℝ)| ≤ |y0 - (m0 : ℝ)|
      · rcases hp0 with rfl | rfl
        · exact ⟨m0 + 1, m1, m2, S + 1, by omega, by linarith, by linarith, by linarith⟩
        · exact ⟨m0 - 1, m1, m2, S, by omega, by linarith, by linarith, by linarith⟩
      · rcases hp2 with rfl | rfl
        · exact ⟨m0, m1, m2 + 1, S + 1, by omega, by linarith, by linarith, by linarith⟩
        · exact ⟨m0, m1, m2 - 1, S, by omega, by linarith, by linarith, by linarith⟩
    · by_cases c21 : |y2 - (m2 : ℝ)| ≤ |y1 - (m1 : ℝ)|
      · rcases hp1 with rfl | rfl
        · exact ⟨m0, m1 + 1, m2, S + 1, by omega, by linarith, by linarith, by linarith⟩
        · exact ⟨m0, m1 - 1, m2, S, by omega, by linarith, by linarith, by linarith⟩
      · rcases hp2 with rfl | rfl
        · exact ⟨m0, m1, m2 + 1, S + 1, by omega, by linarith, by linarith, by linarith⟩
        · exact ⟨m0, m1, m2 - 1, S, by omega, by linarith, by linarith, by linarith⟩

lemma fcc_combo_coords (z0 z1 z2 : ℤ) :
    let v : E3 := z0 • fcc 0 + z1 • fcc 1 + z2 • fcc 2
    v 0 = Real.sqrt 2 * ((z0 + z1 : ℤ) : ℝ) ∧
    v 1 = Real.sqrt 2 * ((z0 + z2 : ℤ) : ℝ) ∧
    v 2 = Real.sqrt 2 * ((z1 + z2 : ℤ) : ℝ) := by
  refine ⟨?_, ?_, ?_⟩ <;> {
    simp [fcc]
    ring
  }

lemma D_covers (x : E3) : ∃ g : lattice fcc, g +ᵥ x ∈ D := by
  have hrho : 0 < Real.sqrt 2 := by positivity
  obtain ⟨n0, n1, n2, S, hS, h01, h02, h12⟩ :=
    d3_round (x 0 / Real.sqrt 2) (x 1 / Real.sqrt 2) (x 2 / Real.sqrt 2)
  let z0 : ℤ := S - n2
  let z1 : ℤ := S - n1
  let z2 : ℤ := S - n0
  let v : E3 := z0 • fcc 0 + z1 • fcc 1 + z2 • fcc 2
  have hv_mem : -v ∈ lattice fcc := by
    apply Submodule.neg_mem
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self 0))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self 1))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self 2))
  refine ⟨⟨-v, hv_mem⟩, ?_⟩
  obtain ⟨hc0, hc1, hc2⟩ := fcc_combo_coords z0 z1 z2
  have hz01 : z0 + z1 = n0 := by omega
  have hz02 : z0 + z2 = n1 := by omega
  have hz12 : z1 + z2 = n2 := by omega
  rw [hz01] at hc0
  rw [hz02] at hc1
  rw [hz12] at hc2
  have hx0 : (-v + x) 0 = Real.sqrt 2 * (x 0 / Real.sqrt 2 - (n0 : ℝ)) := by
    change -v 0 + x 0 = _
    rw [hc0]
    field_simp [hrho.ne']
    ring
  have hx1 : (-v + x) 1 = Real.sqrt 2 * (x 1 / Real.sqrt 2 - (n1 : ℝ)) := by
    change -v 1 + x 1 = _
    rw [hc1]
    field_simp [hrho.ne']
    ring
  have hx2 : (-v + x) 2 = Real.sqrt 2 * (x 2 / Real.sqrt 2 - (n2 : ℝ)) := by
    change -v 2 + x 2 = _
    rw [hc2]
    field_simp [hrho.ne']
    ring
  change |(-v + x) 0| + |(-v + x) 1| ≤ Real.sqrt 2 ∧ |(-v + x) 0| + |(-v + x) 2| ≤ Real.sqrt 2 ∧ |(-v + x) 1| + |(-v + x) 2| ≤ Real.sqrt 2
  simp only [hx0, hx1, hx2, abs_mul, abs_of_pos hrho]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

lemma hyperplane_volume_zero (L : E3 →ₗ[ℝ] ℝ) (x₀ : E3) (d : ℝ) (hx_ne : L x₀ ≠ 0) :
    volume { x : E3 | L x = d } = 0 := by
  have h_ne_top : LinearMap.ker L ≠ ⊤ := by
    intro h
    have hx : x₀ ∈ LinearMap.ker L := by rw [h]; trivial
    rw [LinearMap.mem_ker] at hx
    exact hx_ne hx
  have h_ker : volume (LinearMap.ker L : Set E3) = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker L) h_ne_top
  by_cases h_emp : ({ x : E3 | L x = d }).Nonempty
  · obtain ⟨p, hp⟩ := h_emp
    have h_sub : { x : E3 | L x = d } ⊆ (fun y => p + y) '' (LinearMap.ker L : Set E3) := by
      intro x hx
      refine ⟨x - p, ?_, by abel⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hx, hp, sub_self]
    have h_img : volume ((fun y => p + y) '' (LinearMap.ker L : Set E3)) = 0 := by
      rw [image_add_left, measure_preimage_add, h_ker]
    exact measure_mono_null h_sub h_img
  · rw [not_nonempty_iff_eq_empty.mp h_emp, measure_empty]

lemma pair_plane_volume_zero (i j : Fin 3) (hi : i ≠ j) (s1 s2 d : ℝ) (hs1 : s1 ≠ 0) :
    volume { x : E3 | s1 * x i + s2 * x j = d } = 0 := by
  let L : E3 →ₗ[ℝ] ℝ :=
    s1 • (EuclideanSpace.proj i).toLinearMap + s2 • (EuclideanSpace.proj j).toLinearMap
  let x₀ : E3 := EuclideanSpace.single i 1
  have hx₀ : L x₀ ≠ 0 := by
    simp [L, x₀, hi.symm, hs1]
  exact hyperplane_volume_zero L x₀ d hx₀

def D_int : Set E3 :=
  { x : E3 | |x 0| + |x 1| < Real.sqrt 2 ∧ |x 0| + |x 2| < Real.sqrt 2 ∧ |x 1| + |x 2| < Real.sqrt 2 }

lemma abs_add_eq_planes {a b d : ℝ} (h : |a| + |b| = d) :
    (1 * a + 1 * b = d ∨ 1 * a + (-1) * b = d) ∨
    ((-1) * a + 1 * b = d ∨ (-1) * a + (-1) * b = d) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · left; left; rw [abs_of_nonneg ha, abs_of_nonneg hb] at h; linarith
  · left; right; rw [abs_of_nonneg ha, abs_of_nonpos hb] at h; linarith
  · right; left; rw [abs_of_nonpos ha, abs_of_nonneg hb] at h; linarith
  · right; right; rw [abs_of_nonpos ha, abs_of_nonpos hb] at h; linarith

lemma pair_boundary_volume_zero (i j : Fin 3) (hi : i ≠ j) :
    volume { x : E3 | |x i| + |x j| = Real.sqrt 2 } = 0 := by
  let S (s1 s2 : ℝ) : Set E3 := { x : E3 | s1 * x i + s2 * x j = Real.sqrt 2 }
  have hsub : { x : E3 | |x i| + |x j| = Real.sqrt 2 } ⊆
      (S 1 1 ∪ S 1 (-1)) ∪ (S (-1) 1 ∪ S (-1) (-1)) := by
    intro x hx
    exact abs_add_eq_planes hx
  refine measure_mono_null hsub ?_
  refine measure_union_null (measure_union_null ?_ ?_) (measure_union_null ?_ ?_)
  · exact pair_plane_volume_zero i j hi 1 1 (Real.sqrt 2) (by norm_num)
  · exact pair_plane_volume_zero i j hi 1 (-1) (Real.sqrt 2) (by norm_num)
  · exact pair_plane_volume_zero i j hi (-1) 1 (Real.sqrt 2) (by norm_num)
  · exact pair_plane_volume_zero i j hi (-1) (-1) (Real.sqrt 2) (by norm_num)

lemma D_diff_int_volume_zero : volume (D \ D_int) = 0 := by
  have hsub : D \ D_int ⊆
      { x : E3 | |x 0| + |x 1| = Real.sqrt 2 } ∪
      ({ x : E3 | |x 0| + |x 2| = Real.sqrt 2 } ∪
       { x : E3 | |x 1| + |x 2| = Real.sqrt 2 }) := by
    rintro x ⟨⟨h01, h02, h12⟩, hnot⟩
    unfold D_int at hnot
    change ¬(|x 0| + |x 1| < Real.sqrt 2 ∧ |x 0| + |x 2| < Real.sqrt 2 ∧ |x 1| + |x 2| < Real.sqrt 2) at hnot
    rw [not_and_or] at hnot
    rcases hnot with h1 | hrest
    · left; exact le_antisymm h01 (not_lt.mp h1)
    · rw [not_and_or] at hrest
      rcases hrest with h2 | h3
      · right; left; exact le_antisymm h02 (not_lt.mp h2)
      · right; right; exact le_antisymm h12 (not_lt.mp h3)
  refine measure_mono_null hsub ?_
  refine measure_union_null (pair_boundary_volume_zero 0 1 (by decide))
    (measure_union_null (pair_boundary_volume_zero 0 2 (by decide))
      (pair_boundary_volume_zero 1 2 (by decide)))

lemma int_pair_bounds {a b : ℤ} (h : |(a : ℝ)| + |(b : ℝ)| < 2) :
    a + b < 2 ∧ a - b < 2 ∧ -a + b < 2 ∧ -a - b < 2 := by
  have ha1 : (a : ℝ) ≤ |(a : ℝ)| := le_abs_self (a : ℝ)
  have ha2 : -(a : ℝ) ≤ |(a : ℝ)| := neg_le_abs (a : ℝ)
  have hb1 : (b : ℝ) ≤ |(b : ℝ)| := le_abs_self (b : ℝ)
  have hb2 : -(b : ℝ) ≤ |(b : ℝ)| := neg_le_abs (b : ℝ)
  have c1 : ((a + b : ℤ) : ℝ) < 2 := by push_cast; linarith
  have c2 : ((a - b : ℤ) : ℝ) < 2 := by push_cast; linarith
  have c3 : ((-a + b : ℤ) : ℝ) < 2 := by push_cast; linarith
  have c4 : ((-a - b : ℤ) : ℝ) < 2 := by push_cast; linarith
  exact ⟨by exact_mod_cast c1, by exact_mod_cast c2, by exact_mod_cast c3, by exact_mod_cast c4⟩

lemma D_aedisjoint (g : lattice fcc) (hg : g ≠ 0) : AEDisjoint volume (g +ᵥ D) D := by
  change volume ((g +ᵥ D) ∩ D) = 0
  refine measure_mono_null ?_ D_diff_int_volume_zero
  rintro x ⟨hxg, hxD⟩
  refine ⟨hxD, ?_⟩
  intro hx_int
  obtain ⟨w, hwD, hgw⟩ := mem_vadd_set.mp hxg
  change (g : E3) + w = x at hgw
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp g.property
  rw [Fin.sum_univ_three] at hz
  have hgv : (g : E3) = z 0 • fcc 0 + z 1 • fcc 1 + z 2 • fcc 2 := hz.symm
  obtain ⟨hc0, hc1, hc2⟩ := fcc_combo_coords (z 0) (z 1) (z 2)
  rw [← hgv] at hc0 hc1 hc2
  have hrho : 0 < Real.sqrt 2 := by positivity
  have hw0 : (g : E3) 0 = x 0 - w 0 := by rw [← hgw, PiLp.add_apply]; ring
  have hw1 : (g : E3) 1 = x 1 - w 1 := by rw [← hgw, PiLp.add_apply]; ring
  have hw2 : (g : E3) 2 = x 2 - w 2 := by rw [← hgw, PiLp.add_apply]; ring
  have hb01 : |(g : E3) 0| + |(g : E3) 1| < 2 * Real.sqrt 2 := by
    rw [hw0, hw1]
    have t0 : |x 0 - w 0| ≤ |x 0| + |w 0| := abs_sub (x 0) (w 0)
    have t1 : |x 1 - w 1| ≤ |x 1| + |w 1| := abs_sub (x 1) (w 1)
    linarith [hx_int.1, hwD.1]
  have hb02 : |(g : E3) 0| + |(g : E3) 2| < 2 * Real.sqrt 2 := by
    rw [hw0, hw2]
    have t0 : |x 0 - w 0| ≤ |x 0| + |w 0| := abs_sub (x 0) (w 0)
    have t2 : |x 2 - w 2| ≤ |x 2| + |w 2| := abs_sub (x 2) (w 2)
    linarith [hx_int.2.1, hwD.2.1]
  have hb12 : |(g : E3) 1| + |(g : E3) 2| < 2 * Real.sqrt 2 := by
    rw [hw1, hw2]
    have t1 : |x 1 - w 1| ≤ |x 1| + |w 1| := abs_sub (x 1) (w 1)
    have t2 : |x 2 - w 2| ≤ |x 2| + |w 2| := abs_sub (x 2) (w 2)
    linarith [hx_int.2.2, hwD.2.2]
  rw [hc0, hc1, abs_mul, abs_mul, abs_of_pos hrho] at hb01
  rw [hc0, hc2, abs_mul, abs_mul, abs_of_pos hrho] at hb02
  rw [hc1, hc2, abs_mul, abs_mul, abs_of_pos hrho] at hb12
  obtain ⟨p1, p2, p3, p4⟩ := int_pair_bounds (a := z 0 + z 1) (b := z 0 + z 2) (by nlinarith)
  obtain ⟨q1, q2, q3, q4⟩ := int_pair_bounds (a := z 0 + z 1) (b := z 1 + z 2) (by nlinarith)
  obtain ⟨r1, r2, r3, r4⟩ := int_pair_bounds (a := z 0 + z 2) (b := z 1 + z 2) (by nlinarith)
  have hz0 : z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0 := by omega
  have hg0 : (g : E3) = 0 := by
    rw [hgv, hz0.1, hz0.2.1, hz0.2.2]
    simp
  exact hg (Subtype.ext hg0)

lemma D_isAddFundamentalDomain : IsAddFundamentalDomain (lattice fcc) D volume := by
  refine IsAddFundamentalDomain.mk'' D_isClosed.measurableSet.nullMeasurableSet
    (Eventually.of_forall D_covers) D_aedisjoint ?_
  intro g
  exact (measurePreserving_add_left volume (g : E3)).quasiMeasurePreserving

/-! ### Part C: Zonotope 4-rhombohedra decomposition and Divergence Theorem -/

def v4Signs : Fin 4 → Fin 3 → ℝ
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

lemma v4Signs_sq (m : Fin 4) (i : Fin 3) : v4Signs m i * v4Signs m i = 1 := by
  fin_cases m <;> fin_cases i <;> norm_num [v4Signs]

def rotEquiv (m : Fin 4) : E3 ≃ₗ[ℝ] E3 where
  toFun x := (WithLp.equiv 2 R3).symm fun i => v4Signs m i * x i
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp [mul_left_comm]
  invFun x := (WithLp.equiv 2 R3).symm fun i => v4Signs m i * x i
  left_inv x := by
    ext i
    change v4Signs m i * (v4Signs m i * x i) = x i
    rw [← mul_assoc, v4Signs_sq, one_mul]
  right_inv x := by
    ext i
    change v4Signs m i * (v4Signs m i * x i) = x i
    rw [← mul_assoc, v4Signs_sq, one_mul]

noncomputable def rot (m : Fin 4) : E3 ≃ₗᵢ[ℝ] E3 :=
  (rotEquiv m).isometryOfInner fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    change v4Signs m i * y i * (v4Signs m i * x i) = y i * x i
    have h := v4Signs_sq m i
    linear_combination y i * x i * h

@[simp]
lemma rot_apply (m : Fin 4) (x : E3) (i : Fin 3) :
    rot m x i = v4Signs m i * x i := rfl

lemma rot_symm (m : Fin 4) : (rot m).symm = rot m := by
  ext x i
  rfl

lemma rot_involutive (m : Fin 4) (x : E3) : rot m (rot m x) = x :=
  (rot m).symm_apply_apply x

def P0 : Set E3 :=
  { x : E3 |
    0 ≤ x 1 + x 2 ∧ x 1 + x 2 ≤ Real.sqrt 2 ∧
    0 ≤ x 0 + x 2 ∧ x 0 + x 2 ≤ Real.sqrt 2 ∧
    0 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ Real.sqrt 2 }

lemma P0_isClosed : IsClosed P0 := by
  have hc (i : Fin 3) : Continuous (fun x : E3 => x i) := (EuclideanSpace.proj i).continuous
  have c12 := (hc 1).add (hc 2)
  have c02 := (hc 0).add (hc 2)
  have c01 := (hc 0).add (hc 1)
  exact (isClosed_le continuous_const c12).inter <|
    (isClosed_le c12 continuous_const).inter <|
    (isClosed_le continuous_const c02).inter <|
    (isClosed_le c02 continuous_const).inter <|
    (isClosed_le continuous_const c01).inter (isClosed_le c01 continuous_const)

lemma D_eq_iUnion_P0 : D = ⋃ m : Fin 4, rot m ⁻¹' P0 := by
  ext x
  simp only [mem_iUnion]
  constructor
  · intro ⟨h01, h02, h12⟩
    obtain ⟨h01a, h01b⟩ := abs_le.mp (le_trans (abs_add_le _ _) h01)
    have p01 : x 0 + x 1 ≤ Real.sqrt 2 ∧ -(x 0 + x 1) ≤ Real.sqrt 2 ∧
        x 0 - x 1 ≤ Real.sqrt 2 ∧ x 1 - x 0 ≤ Real.sqrt 2 := by
      rcases le_total 0 (x 0) with a0 | a0 <;> rcases le_total 0 (x 1) with a1 | a1
      · rw [abs_of_nonneg a0, abs_of_nonneg a1] at h01; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [abs_of_nonneg a0, abs_of_nonpos a1] at h01; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [abs_of_nonpos a0, abs_of_nonneg a1] at h01; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [abs_of_nonpos a0, abs_of_nonpos a1] at h01; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have p02 : x 0 + x 2 ≤ Real.sqrt 2 ∧ -(x 0 + x 2) ≤ Real.sqrt 2 ∧
        x 0 - x 2 ≤ Real.sqrt 2 ∧ x 2 - x 0 ≤ Real.sqrt 2 := by
      rcases le_total 0 (x 0) with a0 | a0 <;> rcases le_total 0 (x 2) with a2 | a2
      · rw [abs_of_nonneg a0, abs_of_nonneg a2] at h02; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [abs_of_nonneg a0, abs_of_nonpos a2] at h02; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [abs_of_nonpos a0, abs_of_nonneg a2] at h02; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [abs_of_nonpos a0, abs_of_nonpos a2] at h02; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have p12 : x 1 + x 2 ≤ Real.sqrt 2 ∧ -(x 1 + x 2) ≤ Real.sqrt 2 ∧
        x 1 - x 2 ≤ Real.sqrt 2 ∧ x 2 - x 1 ≤ Real.sqrt 2 := by
      rcases le_total 0 (x 1) with a1 | a1 <;> rcases le_total 0 (x 2) with a2 | a2
      · rw [abs_of_nonneg a1, abs_of_nonneg a2] at h12; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [abs_of_nonneg a1, abs_of_nonpos a2] at h12; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [abs_of_nonpos a1, abs_of_nonneg a2] at h12; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [abs_of_nonpos a1, abs_of_nonpos a2] at h12; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    let a0 : ℝ := 0
    let a1 : ℝ := x 1 + x 2
    let a2 : ℝ := x 0 + x 2
    let a3 : ℝ := x 0 + x 1
    by_cases hm0 : a0 ≤ a1 ∧ a0 ≤ a2 ∧ a0 ≤ a3
    · refine ⟨0, ?_⟩
      simp [P0, rot_apply, v4Signs]
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · by_cases hm1 : a1 ≤ a0 ∧ a1 ≤ a2 ∧ a1 ≤ a3
      · refine ⟨1, ?_⟩
        simp [P0, rot_apply, v4Signs]
        exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
      · by_cases hm2 : a2 ≤ a0 ∧ a2 ≤ a1 ∧ a2 ≤ a3
        · refine ⟨2, ?_⟩
          simp [P0, rot_apply, v4Signs]
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        · refine ⟨3, ?_⟩
          have hm3 : a3 ≤ a0 ∧ a3 ≤ a1 ∧ a3 ≤ a2 := by
            refine ⟨?_, ?_, ?_⟩ <;> by_contra! hc
            · by_cases c1 : a0 ≤ a1
              · by_cases c2 : a0 ≤ a2
                · exact hm0 ⟨c1, c2, hc.le⟩
                · exact hm2 ⟨by linarith, by linarith, by linarith⟩
              · by_cases c2 : a1 ≤ a2
                · exact hm1 ⟨by linarith, c2, by linarith⟩
                · exact hm2 ⟨by linarith, by linarith, by linarith⟩
            · by_cases c0 : a1 ≤ a0
              · by_cases c2 : a1 ≤ a2
                · exact hm1 ⟨c0, c2, hc.le⟩
                · exact hm2 ⟨by linarith, by linarith, by linarith⟩
              · by_cases c2 : a0 ≤ a2
                · exact hm0 ⟨by linarith, c2, by linarith⟩
                · exact hm2 ⟨by linarith, by linarith, by linarith⟩
            · by_cases c0 : a2 ≤ a0
              · by_cases c1 : a2 ≤ a1
                · exact hm2 ⟨c0, c1, hc.le⟩
                · exact hm1 ⟨by linarith, by linarith, by linarith⟩
              · by_cases c1 : a0 ≤ a1
                · exact hm0 ⟨c1, by linarith, by linarith⟩
                · exact hm1 ⟨by linarith, by linarith, by linarith⟩
          simp [P0, rot_apply, v4Signs]
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨m, hm⟩
    have abs_pair_of_bounds {u v : ℝ}
        (h1 : u + v ≤ Real.sqrt 2) (h2 : -(u + v) ≤ Real.sqrt 2)
        (h3 : u - v ≤ Real.sqrt 2) (h4 : v - u ≤ Real.sqrt 2) :
        |u| + |v| ≤ Real.sqrt 2 := by
      rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
      · rw [abs_of_nonneg hu, abs_of_nonneg hv]; linarith
      · rw [abs_of_nonneg hu, abs_of_nonpos hv]; linarith
      · rw [abs_of_nonpos hu, abs_of_nonneg hv]; linarith
      · rw [abs_of_nonpos hu, abs_of_nonpos hv]; linarith
    fin_cases m <;> {
      simp [P0, rot_apply, v4Signs] at hm
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hm
      exact ⟨abs_pair_of_bounds (by linarith) (by linarith) (by linarith) (by linarith),
        abs_pair_of_bounds (by linarith) (by linarith) (by linarith) (by linarith),
        abs_pair_of_bounds (by linarith) (by linarith) (by linarith) (by linarith)⟩
    }

lemma P0_pieces_aedisjoint :
    Pairwise (Function.onFun (AEDisjoint volume) fun m : Fin 4 => rot m ⁻¹' P0) := by
  intro m1 m2 hne
  change volume ((rot m1 ⁻¹' P0) ∩ (rot m2 ⁻¹' P0)) = 0
  fin_cases m1 <;> fin_cases m2 <;> try exact (hne rfl).elim
  · refine measure_mono_null (t := { x : E3 | 1 * x 1 + 1 * x 2 = 0 }) ?_
      (pair_plane_volume_zero 1 2 (by decide) 1 1 0 (by norm_num))
    rintro x ⟨h1, h2⟩; simp [P0, rot_apply, v4Signs] at h1 h2 ⊢; linarith
  · refine measure_mono_null (t := { x : E3 | 1 * x 0 + 1 * x 2 = 0 }) ?_
      (pair_plane_volume_zero 0 2 (by decide) 1 1 0 (by norm_num))
    rintro x ⟨h1, h2⟩; simp [P0, rot_apply, v4Signs] at h1 h2 ⊢; linarith
  · refine measure_mono_null (t := { x : E3 | 1 * x 0 + 1 * x 1 = 0 }) ?_
      (pair_plane_volume_zero 0 1 (by decide) 1 1 0 (by norm_num))
    rintro x ⟨h1, h2⟩; simp [P0, rot_apply, v4Signs] at h1 h2 ⊢; linarith
  · refine measure_mono_null (t := { x : E3 | 1 * x 1 + 1 * x 2 = 0 }) ?_
      (pair_plane_volume_zero 1 2 (by decide) 1 1 0 (by norm_num))
    rintro x ⟨h1, h2⟩; simp [P0, rot_apply, v4Signs] at h1 h2 ⊢; linarith
  · refine measure_mono_null (t := { x : E3 | 1 * x 0 + (-1) * x 1 = 0 }) ?_
      (pair_plane_volume_zero 0 1 (by decide) 1 (-1) 0 (by norm_num))
    rintro x ⟨h1, h2⟩; simp [P0, rot_apply, v4Signs] at h1 h2 ⊢; linarith
  · refine measure_mono_null (t := { x : E3 | 1 * x 0 + (-1) * x 2 = 0 }) ?_
      (pair_plane_volume_zero 0 2 (by decide) 1 (-1) 0 (by norm_num))
    rintro x ⟨h1, h2⟩; simp [P0, rot_apply, v4Signs] at h1 h2 ⊢; linarith
  · refine measure_mono_null (t := { x : E3 | 1 * x 0 + 1 * x 2 = 0 }) ?_
      (pair_plane_volume_zero 0 2 (by decide) 1 1 0 (by norm_num))
    rintro x ⟨h1, h2⟩; simp [P0, rot_apply, v4Signs] at h1 h2 ⊢; linarith
  · refine measure_mono_null (t := { x : E3 | 1 * x 0 + (-1) * x 1 = 0 }) ?_
      (pair_plane_volume_zero 0 1 (by decide) 1 (-1) 0 (by norm_num))
    rintro x ⟨h1, h2⟩; simp [P0, rot_apply, v4Signs] at h1 h2 ⊢; linarith
  · refine measure_mono_null (t := { x : E3 | 1 * x 1 + (-1) * x 2 = 0 }) ?_
      (pair_plane_volume_zero 1 2 (by decide) 1 (-1) 0 (by norm_num))
    rintro x ⟨h1, h2⟩; simp [P0, rot_apply, v4Signs] at h1 h2 ⊢; linarith
  · refine measure_mono_null (t := { x : E3 | 1 * x 0 + 1 * x 1 = 0 }) ?_
      (pair_plane_volume_zero 0 1 (by decide) 1 1 0 (by norm_num))
    rintro x ⟨h1, h2⟩; simp [P0, rot_apply, v4Signs] at h1 h2 ⊢; linarith
  · refine measure_mono_null (t := { x : E3 | 1 * x 0 + (-1) * x 2 = 0 }) ?_
      (pair_plane_volume_zero 0 2 (by decide) 1 (-1) 0 (by norm_num))
    rintro x ⟨h1, h2⟩; simp [P0, rot_apply, v4Signs] at h1 h2 ⊢; linarith
  · refine measure_mono_null (t := { x : E3 | 1 * x 1 + (-1) * x 2 = 0 }) ?_
      (pair_plane_volume_zero 1 2 (by decide) 1 (-1) 0 (by norm_num))
    rintro x ⟨h1, h2⟩; simp [P0, rot_apply, v4Signs] at h1 h2 ⊢; linarith

lemma divergence_continuous {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ) :
    Continuous (divergence φ) := by
  unfold divergence
  refine continuous_finsetSum _ fun k _ => ?_
  exact (EuclideanSpace.proj k).continuous.comp
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)

lemma divergence_turn (e : E3 ≃ₗᵢ[ℝ] E3) {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ)
    (x : E3) : divergence (e ∘ φ ∘ e.symm) (e x) = divergence φ x := by
  have htrace (ψ : E3 → E3) (y : E3) :
      divergence ψ y = LinearMap.trace ℝ E3 (fderiv ℝ ψ y).toLinearMap := by
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    unfold divergence
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    simp [b]
  have h := (hφ.differentiable one_ne_zero (e.symm (e x))).hasFDerivAt
  have dh := e.hasFDerivAt.comp (e x) (h.comp (e x) e.symm.hasFDerivAt)
  rw [htrace, htrace, dh.fderiv, e.symm_apply_apply]
  exact LinearMap.trace_conj' (fderiv ℝ φ x).toLinearMap e.toLinearEquiv

noncomputable def symmetrize (φ : E3 → E3) (y : E3) : E3 :=
  ∑ m : Fin 4, (rot m ∘ φ ∘ (rot m).symm) y

lemma symmetrize_contDiff {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (symmetrize φ) := by
  unfold symmetrize
  refine ContDiff.sum fun m _ => ?_
  exact (rot m).contDiff.comp (hφ.comp (rot m).symm.contDiff)

lemma divergence_symmetrize {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ) (y : E3) :
    divergence (symmetrize φ) y = ∑ m : Fin 4, divergence (rot m ∘ φ ∘ (rot m).symm) y := by
  unfold divergence symmetrize
  have hd (m : Fin 4) : DifferentiableAt ℝ (fun z => (rot m ∘ φ ∘ (rot m).symm) z) y :=
    ((rot m).contDiff.comp (hφ.comp (rot m).symm.contDiff)).differentiable one_ne_zero y
  have hf : fderiv ℝ (fun z => ∑ m : Fin 4, (rot m ∘ φ ∘ (rot m).symm) z) y =
      ∑ m : Fin 4, fderiv ℝ (fun z => (rot m ∘ φ ∘ (rot m).symm) z) y := by
    have hsum : HasFDerivAt (fun z => ∑ m ∈ (Finset.univ : Finset (Fin 4)), (rot m ∘ φ ∘ (rot m).symm) z)
        (∑ m ∈ (Finset.univ : Finset (Fin 4)), fderiv ℝ (fun z => (rot m ∘ φ ∘ (rot m).symm) z) y) y :=
      HasFDerivAt.fun_sum fun m _ => (hd m).hasFDerivAt
    exact hsum.fderiv
  rw [hf]
  have hproj (v : Fin 4 → E3) (k : Fin 3) : (∑ m : Fin 4, v m) k = ∑ m : Fin 4, v m k := by
    simp [Fin.sum_univ_four]
  simp_rw [FunLike.coe_sum, Finset.sum_apply, hproj]
  rw [Finset.sum_comm]

lemma symmetrize_equivariant (φ : E3 → E3) (k : Fin 4) (y : E3) :
    symmetrize φ (rot k y) = rot k (symmetrize φ y) := by
  unfold symmetrize
  simp only [Function.comp_apply, rot_symm, Fin.sum_univ_four]
  fin_cases k
  · dsimp only
    have h0 (z : E3) : rot 0 z = z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    simp only [Fin.zero_eta, h0]
  · dsimp only
    simp only [Fin.mk_one, map_add]
    have r10 (z : E3) : rot 0 (rot 1 z) = rot 1 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have r11 (z : E3) : rot 1 (rot 1 z) = rot 0 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have r12 (z : E3) : rot 2 (rot 1 z) = rot 3 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have r13 (z : E3) : rot 3 (rot 1 z) = rot 2 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have l10 (z : E3) : rot 1 (rot 0 z) = rot 1 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have l12 (z : E3) : rot 1 (rot 2 z) = rot 3 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have l13 (z : E3) : rot 1 (rot 3 z) = rot 2 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    rw [r10, r11, r12, r13, l10, r11, l12, l13]
    abel
  · dsimp only
    simp only [Fin.reduceFinMk, map_add]
    have r20 (z : E3) : rot 0 (rot 2 z) = rot 2 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have r21 (z : E3) : rot 1 (rot 2 z) = rot 3 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have r22 (z : E3) : rot 2 (rot 2 z) = rot 0 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have r23 (z : E3) : rot 3 (rot 2 z) = rot 1 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have l20 (z : E3) : rot 2 (rot 0 z) = rot 2 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have l21 (z : E3) : rot 2 (rot 1 z) = rot 3 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have l23 (z : E3) : rot 2 (rot 3 z) = rot 1 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    rw [r20, r21, r22, r23, l20, l21, r22, l23]
    abel
  · dsimp only
    simp only [Fin.reduceFinMk, map_add]
    have r30 (z : E3) : rot 0 (rot 3 z) = rot 3 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have r31 (z : E3) : rot 1 (rot 3 z) = rot 2 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have r32 (z : E3) : rot 2 (rot 3 z) = rot 1 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have r33 (z : E3) : rot 3 (rot 3 z) = rot 0 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have l30 (z : E3) : rot 3 (rot 0 z) = rot 3 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have l31 (z : E3) : rot 3 (rot 1 z) = rot 2 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    have l32 (z : E3) : rot 3 (rot 2 z) = rot 1 z := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    rw [r30, r31, r32, r33, l30, l31, l32, r33]
    abel

lemma integral_D_eq_P0_symmetrize {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in D, divergence φ x = ∫ y in P0, divergence (symmetrize φ) y := by
  have hP0_sub : P0 ⊆ D := by
    rw [D_eq_iUnion_P0]
    intro x hx
    refine mem_iUnion.mpr ⟨0, ?_⟩
    have h0 : rot 0 x = x := by ext i; fin_cases i <;> simp [rot_apply, v4Signs]
    simpa [h0] using hx
  have hP0_compact : IsCompact P0 := D_isCompact.of_isClosed_subset P0_isClosed hP0_sub
  have hint_D : IntegrableOn (divergence φ) D volume :=
    (divergence_continuous hφ).continuousOn.integrableOn_compact D_isCompact
  have hm (m : Fin 4) : NullMeasurableSet (rot m ⁻¹' P0) volume :=
    (P0_isClosed.preimage (rot m).continuous).measurableSet.nullMeasurableSet
  rw [D_eq_iUnion_P0] at hint_D ⊢
  rw [integral_iUnion_ae hm P0_pieces_aedisjoint hint_D, tsum_fintype]
  have hpull (m : Fin 4) :
      ∫ x in rot m ⁻¹' P0, divergence φ x =
        ∫ y in P0, divergence (rot m ∘ φ ∘ (rot m).symm) y := by
    have he : MeasurableEmbedding (rot m) := (rot m).toMeasurableEquiv.measurableEmbedding
    have hi := ((rot m).measurePreserving.restrict_preimage_emb he P0).integral_comp he
      (divergence (rot m ∘ φ ∘ (rot m).symm))
    have hdiv (x : E3) : divergence (rot m ∘ φ ∘ (rot m).symm) (rot m x) = divergence φ x :=
      divergence_turn (rot m) hφ x
    simp_rw [hdiv] at hi
    exact hi
  simp_rw [hpull, divergence_symmetrize hφ]
  refine (integral_finsetSum Finset.univ fun m _ => ?_).symm
  have hψm : ContDiff ℝ 1 (rot m ∘ φ ∘ (rot m).symm) :=
    (rot m).contDiff.comp (hφ.comp (rot m).symm.contDiff)
  exact (divergence_continuous hψm).continuousOn.integrableOn_compact hP0_compact

/-! ### Pullback from `P0` to `[0, 1]^3` and Divergence Theorem -/

noncomputable def toE3 : R3 ≃L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm

noncomputable def ofE3 : E3 ≃L[ℝ] R3 :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)

noncomputable def L0_mat : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.sqrt 2 / 2) • !![(-1 : ℝ), 1, 1; 1, -1, 1; 1, 1, -1]

noncomputable def L0 : R3 →L[ℝ] R3 :=
  (Matrix.toLin' L0_mat).toContinuousLinearMap

noncomputable def M_mat : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(0 : ℝ), 1, 1; 1, 0, 1; 1, 1, 0]

noncomputable def M_piola : R3 →L[ℝ] R3 :=
  (Matrix.toLin' M_mat).toContinuousLinearMap

lemma L0_apply_coords (u : R3) :
    L0 u 0 = (Real.sqrt 2 / 2) * (-u 0 + u 1 + u 2) ∧
    L0 u 1 = (Real.sqrt 2 / 2) * (u 0 - u 1 + u 2) ∧
    L0 u 2 = (Real.sqrt 2 / 2) * (u 0 + u 1 - u 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> {
    simp [L0, L0_mat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  }

lemma M_piola_apply_coords (v : R3) :
    M_piola v 0 = v 1 + v 2 ∧
    M_piola v 1 = v 0 + v 2 ∧
    M_piola v 2 = v 0 + v 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> {
    simp [M_piola, M_mat, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  }

lemma L0_det : L0.det = Real.sqrt 2 := by
  change LinearMap.det (Matrix.toLin' L0_mat) = Real.sqrt 2
  rw [LinearMap.det_toLin', Matrix.det_fin_three]
  simp only [L0_mat, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, smul_eq_mul,
    Matrix.tail_cons]
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (Real.sqrt 2 / 2) * hs

noncomputable def L0_inv_fun (z : R3) : R3 :=
  ![(z 1 + z 2) / Real.sqrt 2, (z 0 + z 2) / Real.sqrt 2, (z 0 + z 1) / Real.sqrt 2]

lemma L0_left_inv (u : R3) : L0_inv_fun (L0 u) = u := by
  obtain ⟨c0, c1, c2⟩ := L0_apply_coords u
  have hrho : Real.sqrt 2 ≠ 0 := by positivity
  ext i
  fin_cases i <;> {
    simp only [L0_inv_fun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, c0, c1, c2]
    field_simp [hrho]
    ring
  }

lemma L0_right_inv (z : R3) : L0 (L0_inv_fun z) = z := by
  obtain ⟨c0, c1, c2⟩ := L0_apply_coords (L0_inv_fun z)
  have hrho : Real.sqrt 2 ≠ 0 := by positivity
  ext i
  fin_cases i <;> {
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at c0 c1 c2 ⊢
    try rw [c0]
    try rw [c1]
    try rw [c2]
    simp only [L0_inv_fun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hrho]
    ring
  }

lemma L0_image_Icc : L0 '' Icc (0 : R3) 1 = WithLp.toLp 2 ⁻¹' P0 := by
  have hrho : 0 < Real.sqrt 2 := by positivity
  ext z
  constructor
  · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
    obtain ⟨c0, c1, c2⟩ := L0_apply_coords u
    have u0a := hu0 0; have u1a := hu0 1; have u2a := hu0 2
    have u0b := hu1 0; have u1b := hu1 1; have u2b := hu1 2
    simp only [Pi.zero_apply, Pi.one_apply] at u0a u1a u2a u0b u1b u2b
    change WithLp.toLp 2 (L0 u) ∈ P0
    change 0 ≤ L0 u 1 + L0 u 2 ∧ L0 u 1 + L0 u 2 ≤ Real.sqrt 2 ∧
      0 ≤ L0 u 0 + L0 u 2 ∧ L0 u 0 + L0 u 2 ≤ Real.sqrt 2 ∧
      0 ≤ L0 u 0 + L0 u 1 ∧ L0 u 0 + L0 u 1 ≤ Real.sqrt 2
    rw [c0, c1, c2]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · intro hz
    refine ⟨L0_inv_fun z, ⟨?_, ?_⟩, L0_right_inv z⟩
    · intro i
      change 0 ≤ L0_inv_fun z i
      obtain ⟨b1, _, b3, _, b5, _⟩ := hz
      fin_cases i <;> simp only [L0_inv_fun, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> exact div_nonneg (by linarith) hrho.le
    · intro i
      change L0_inv_fun z i ≤ 1
      obtain ⟨_, b2, _, b4, _, b6⟩ := hz
      fin_cases i <;> simp only [L0_inv_fun, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] <;> exact (div_le_one hrho).mpr (by linarith)

lemma integral_P0_eq_cube (Φ : E3 → E3) :
    ∫ y in P0, divergence Φ y =
      ∫ u in Icc (0 : R3) 1, Real.sqrt 2 * divergence Φ (toE3 (L0 u)) := by
  let e : R3 ≃ᵐ E3 := (MeasurableEquiv.toLp 2 R3)
  have hmp : MeasurePreserving (WithLp.toLp 2) (volume : Measure R3) (volume : Measure E3) :=
    PiLp.volume_preserving_toLp (Fin 3)
  have he : MeasurableEmbedding (WithLp.toLp 2 : R3 → E3) := e.measurableEmbedding
  have hi := (hmp.restrict_preimage_emb he P0).integral_comp he (divergence Φ)
  rw [← hi]
  change ∫ z in WithLp.toLp 2 ⁻¹' P0, divergence Φ (toE3 z) = _
  rw [← L0_image_Icc]
  have hinj : InjOn L0 (Icc (0 : R3) 1) :=
    (Function.LeftInverse.injective L0_left_inv).injOn
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_Icc
    (fun u _ => L0.hasFDerivAt.hasFDerivWithinAt) hinj (fun z => divergence Φ (toE3 z))]
  simp_rw [L0_det, abs_of_pos (by positivity : 0 < Real.sqrt 2), smul_eq_mul]

noncomputable def piolaField (Φ : E3 → E3) (u : R3) : R3 :=
  M_piola (ofE3 (Φ (toE3 (L0 u))))

noncomputable def piolaDeriv (Φ : E3 → E3) (u : R3) : R3 →L[ℝ] R3 :=
  (M_piola.comp ofE3.toContinuousLinearMap).comp
    ((fderiv ℝ Φ (toE3 (L0 u))).comp (toE3.toContinuousLinearMap.comp L0))

lemma piola_hasFDerivAt {Φ : E3 → E3} (hΦ : ContDiff ℝ 1 Φ) (u : R3) :
    HasFDerivAt (piolaField Φ) (piolaDeriv Φ u) u := by
  have h1 := (toE3.toContinuousLinearMap.comp L0).hasFDerivAt (x := u)
  have h2 := (hΦ.differentiable one_ne_zero (toE3 (L0 u))).hasFDerivAt
  have h3 := (M_piola.comp ofE3.toContinuousLinearMap).hasFDerivAt (x := Φ (toE3 (L0 u)))
  exact h3.comp u (h2.comp u h1)

lemma piola_trace_eq {Φ : E3 → E3} (u : R3) :
    (∑ i : Fin 3, piolaDeriv Φ u (Pi.single i 1) i) =
      Real.sqrt 2 * divergence Φ (toE3 (L0 u)) := by
  let DΦ : E3 →L[ℝ] E3 := fderiv ℝ Φ (toE3 (L0 u))
  let e0 : E3 := EuclideanSpace.single 0 1
  let e1 : E3 := EuclideanSpace.single 1 1
  let e2 : E3 := EuclideanSpace.single 2 1
  have hvec (w : R3) : toE3 w = w 0 • e0 + w 1 • e1 + w 2 • e2 := by
    ext k
    fin_cases k <;> simp [toE3, e0, e1, e2]
  have hlin (w : R3) (k : Fin 3) :
      ofE3 (DΦ (toE3 w)) k = w 0 * (DΦ e0 k) + w 1 * (DΦ e1 k) + w 2 * (DΦ e2 k) := by
    rw [hvec w]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  obtain ⟨m0, _, _⟩ := M_piola_apply_coords (ofE3 (DΦ (toE3 (L0 (Pi.single 0 1)))))
  obtain ⟨_, m1, _⟩ := M_piola_apply_coords (ofE3 (DΦ (toE3 (L0 (Pi.single 1 1)))))
  obtain ⟨_, _, m2⟩ := M_piola_apply_coords (ofE3 (DΦ (toE3 (L0 (Pi.single 2 1)))))
  obtain ⟨l00, l01, l02⟩ := L0_apply_coords (Pi.single 0 1)
  obtain ⟨l10, l11, l12⟩ := L0_apply_coords (Pi.single 1 1)
  obtain ⟨l20, l21, l22⟩ := L0_apply_coords (Pi.single 2 1)
  unfold divergence
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  change M_piola (ofE3 (DΦ (toE3 (L0 (Pi.single 0 1))))) 0 +
      M_piola (ofE3 (DΦ (toE3 (L0 (Pi.single 1 1))))) 1 +
      M_piola (ofE3 (DΦ (toE3 (L0 (Pi.single 2 1))))) 2 =
    Real.sqrt 2 * ((DΦ e0 0) + (DΦ e1 1) + (DΦ e2 2))
  rw [m0, m1, m2]
  simp only [hlin, l00, l01, l02, l10, l11, l12, l20, l21, l22,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1),
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2)]
  ring

lemma integral_swap_antisymm {g : R2 → ℝ}
    (hanti : ∀ x : R2, g (x ∘ Equiv.swap 0 1) = -g x) :
    ∫ x in Icc (0 : R2) 1, g x = 0 := by
  let sw : R2 ≃ᵐ R2 := MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap 0 1)
  have hmp : MeasurePreserving sw volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap 0 1)
  have hsw_apply (x : R2) : sw x = x ∘ Equiv.swap 0 1 := by
    ext j
    fin_cases j <;> rfl
  have hpre : sw ⁻¹' Icc (0 : R2) 1 = Icc (0 : R2) 1 := by
    ext x
    simp only [mem_preimage, mem_Icc, hsw_apply]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨fun j => by fin_cases j <;> [exact h0 1; exact h0 0],
        fun j => by fin_cases j <;> [exact h1 1; exact h1 0]⟩
    · rintro ⟨h0, h1⟩
      exact ⟨fun j => by fin_cases j <;> [exact h0 1; exact h0 0],
        fun j => by fin_cases j <;> [exact h1 1; exact h1 0]⟩
  have he : MeasurableEmbedding sw := sw.measurableEmbedding
  have hi := (hmp.restrict_preimage_emb he (Icc (0 : R2) 1)).integral_comp he g
  rw [hpre] at hi
  simp_rw [hsw_apply, hanti] at hi
  rw [integral_neg] at hi
  linarith

lemma continuous_insertNth_const (i : Fin 3) (c : ℝ) :
    Continuous (fun x : R2 => @Fin.insertNth 2 (fun _ => ℝ) i c x) := by
  refine continuous_pi fun k => ?_
  fin_cases i <;> fin_cases k
  · exact continuous_const
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_apply 0
  · exact continuous_const
  · exact continuous_apply 1
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact continuous_const

lemma back_face_zero (φ : E3 → E3) (i : Fin 3) :
    ∫ x in Icc (0 : R2) 1, piolaField (symmetrize φ) (@Fin.insertNth 2 (fun _ => ℝ) i 0 x) i = 0 := by
  refine integral_swap_antisymm fun x => ?_
  fin_cases i
  · have hl : toE3 (L0 (Fin.insertNth 0 0 (x ∘ Equiv.swap 0 1))) =
        rot 1 (toE3 (L0 (Fin.insertNth 0 0 x))) := by
      obtain ⟨a0, a1, a2⟩ := L0_apply_coords (Fin.insertNth 0 0 (x ∘ Equiv.swap 0 1))
      obtain ⟨b0, b1, b2⟩ := L0_apply_coords (Fin.insertNth 0 0 x)
      ext k
      fin_cases k
      · change L0 (Fin.insertNth 0 0 (x ∘ Equiv.swap 0 1)) 0 = v4Signs 1 0 * L0 (Fin.insertNth 0 0 x) 0
        rw [a0, b0]; change (Real.sqrt 2 / 2) * (-0 + x 1 + x 0) = 1 * ((Real.sqrt 2 / 2) * (-0 + x 0 + x 1)); ring
      · change L0 (Fin.insertNth 0 0 (x ∘ Equiv.swap 0 1)) 1 = v4Signs 1 1 * L0 (Fin.insertNth 0 0 x) 1
        rw [a1, b1]; change (Real.sqrt 2 / 2) * (0 - x 1 + x 0) = (-1) * ((Real.sqrt 2 / 2) * (0 - x 0 + x 1)); ring
      · change L0 (Fin.insertNth 0 0 (x ∘ Equiv.swap 0 1)) 2 = v4Signs 1 2 * L0 (Fin.insertNth 0 0 x) 2
        rw [a2, b2]; change (Real.sqrt 2 / 2) * (0 + x 1 - x 0) = (-1) * ((Real.sqrt 2 / 2) * (0 + x 0 - x 1)); ring
    obtain ⟨m0a, _, _⟩ := M_piola_apply_coords (ofE3 (symmetrize φ (toE3 (L0 (Fin.insertNth 0 0 (x ∘ Equiv.swap 0 1))))))
    obtain ⟨m0b, _, _⟩ := M_piola_apply_coords (ofE3 (symmetrize φ (toE3 (L0 (Fin.insertNth 0 0 x)))))
    simp only [piolaField, Fin.zero_eta] at m0a m0b ⊢
    rw [m0a, m0b, hl, symmetrize_equivariant φ 1]
    change rot 1 (symmetrize φ (toE3 (L0 (Fin.insertNth 0 0 x)))) 1 +
        rot 1 (symmetrize φ (toE3 (L0 (Fin.insertNth 0 0 x)))) 2 = _
    simp [rot_apply, v4Signs, ofE3]
    ring
  · have hl : toE3 (L0 (Fin.insertNth 1 0 (x ∘ Equiv.swap 0 1))) =
        rot 2 (toE3 (L0 (Fin.insertNth 1 0 x))) := by
      obtain ⟨a0, a1, a2⟩ := L0_apply_coords (Fin.insertNth 1 0 (x ∘ Equiv.swap 0 1))
      obtain ⟨b0, b1, b2⟩ := L0_apply_coords (Fin.insertNth 1 0 x)
      ext k
      fin_cases k
      · change L0 (Fin.insertNth 1 0 (x ∘ Equiv.swap 0 1)) 0 = v4Signs 2 0 * L0 (Fin.insertNth 1 0 x) 0
        rw [a0, b0]; change (Real.sqrt 2 / 2) * (-x 1 + 0 + x 0) = (-1) * ((Real.sqrt 2 / 2) * (-x 0 + 0 + x 1)); ring
      · change L0 (Fin.insertNth 1 0 (x ∘ Equiv.swap 0 1)) 1 = v4Signs 2 1 * L0 (Fin.insertNth 1 0 x) 1
        rw [a1, b1]; change (Real.sqrt 2 / 2) * (x 1 - 0 + x 0) = 1 * ((Real.sqrt 2 / 2) * (x 0 - 0 + x 1)); ring
      · change L0 (Fin.insertNth 1 0 (x ∘ Equiv.swap 0 1)) 2 = v4Signs 2 2 * L0 (Fin.insertNth 1 0 x) 2
        rw [a2, b2]; change (Real.sqrt 2 / 2) * (x 1 + 0 - x 0) = (-1) * ((Real.sqrt 2 / 2) * (x 0 + 0 - x 1)); ring
    obtain ⟨_, m1a, _⟩ := M_piola_apply_coords (ofE3 (symmetrize φ (toE3 (L0 (Fin.insertNth 1 0 (x ∘ Equiv.swap 0 1))))))
    obtain ⟨_, m1b, _⟩ := M_piola_apply_coords (ofE3 (symmetrize φ (toE3 (L0 (Fin.insertNth 1 0 x)))))
    simp only [piolaField, Fin.mk_one] at m1a m1b ⊢
    rw [m1a, m1b, hl, symmetrize_equivariant φ 2]
    change rot 2 (symmetrize φ (toE3 (L0 (Fin.insertNth 1 0 x)))) 0 +
        rot 2 (symmetrize φ (toE3 (L0 (Fin.insertNth 1 0 x)))) 2 = _
    simp [rot_apply, v4Signs, ofE3]
    ring
  · have hl : toE3 (L0 (Fin.insertNth 2 0 (x ∘ Equiv.swap 0 1))) =
        rot 3 (toE3 (L0 (Fin.insertNth 2 0 x))) := by
      obtain ⟨a0, a1, a2⟩ := L0_apply_coords (Fin.insertNth 2 0 (x ∘ Equiv.swap 0 1))
      obtain ⟨b0, b1, b2⟩ := L0_apply_coords (Fin.insertNth 2 0 x)
      ext k
      fin_cases k
      · change L0 (Fin.insertNth 2 0 (x ∘ Equiv.swap 0 1)) 0 = v4Signs 3 0 * L0 (Fin.insertNth 2 0 x) 0
        rw [a0, b0]; change (Real.sqrt 2 / 2) * (-x 1 + x 0 + 0) = (-1) * ((Real.sqrt 2 / 2) * (-x 0 + x 1 + 0)); ring
      · change L0 (Fin.insertNth 2 0 (x ∘ Equiv.swap 0 1)) 1 = v4Signs 3 1 * L0 (Fin.insertNth 2 0 x) 1
        rw [a1, b1]; change (Real.sqrt 2 / 2) * (x 1 - x 0 + 0) = (-1) * ((Real.sqrt 2 / 2) * (x 0 - x 1 + 0)); ring
      · change L0 (Fin.insertNth 2 0 (x ∘ Equiv.swap 0 1)) 2 = v4Signs 3 2 * L0 (Fin.insertNth 2 0 x) 2
        rw [a2, b2]; change (Real.sqrt 2 / 2) * (x 1 + x 0 - 0) = 1 * ((Real.sqrt 2 / 2) * (x 0 + x 1 - 0)); ring
    obtain ⟨_, _, m2a⟩ := M_piola_apply_coords (ofE3 (symmetrize φ (toE3 (L0 (Fin.insertNth 2 0 (x ∘ Equiv.swap 0 1))))))
    obtain ⟨_, _, m2b⟩ := M_piola_apply_coords (ofE3 (symmetrize φ (toE3 (L0 (Fin.insertNth 2 0 x)))))
    simp only [piolaField, Fin.reduceFinMk] at m2a m2b ⊢
    rw [m2a, m2b, hl, symmetrize_equivariant φ 3]
    change rot 3 (symmetrize φ (toE3 (L0 (Fin.insertNth 2 0 x)))) 0 +
        rot 3 (symmetrize φ (toE3 (L0 (Fin.insertNth 2 0 x)))) 1 = _
    simp [rot_apply, v4Signs, ofE3]
    ring

lemma norm_le_one_pair_sum {v : E3} (hv : ‖v‖ ≤ 1) :
    v 1 + v 2 ≤ Real.sqrt 2 ∧ v 0 + v 2 ≤ Real.sqrt 2 ∧ v 0 + v 1 ≤ Real.sqrt 2 := by
  have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsq
  have p12 := pair_le_sqrt2_of_le (a := v 1) (b := v 2) (by nlinarith [sq_nonneg (v 0)])
  have p02 := pair_le_sqrt2_of_le (a := v 0) (b := v 2) (by nlinarith [sq_nonneg (v 1)])
  have p01 := pair_le_sqrt2_of_le (a := v 0) (b := v 1) (by nlinarith [sq_nonneg (v 2)])
  exact ⟨le_trans (add_le_add (le_abs_self _) (le_abs_self _)) p12,
    le_trans (add_le_add (le_abs_self _) (le_abs_self _)) p02,
    le_trans (add_le_add (le_abs_self _) (le_abs_self _)) p01⟩

lemma piolaField_le {φ : E3 → E3} (hb : ∀ x, ‖φ x‖ ≤ 1) (u : R3) (i : Fin 3) :
    piolaField (symmetrize φ) u i ≤ 4 * Real.sqrt 2 := by
  let y := toE3 (L0 u)
  have hm_bound (m : Fin 4) :
      let vm := (rot m ∘ φ ∘ (rot m).symm) y
      vm 1 + vm 2 ≤ Real.sqrt 2 ∧ vm 0 + vm 2 ≤ Real.sqrt 2 ∧ vm 0 + vm 1 ≤ Real.sqrt 2 := by
    apply norm_le_one_pair_sum
    simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]
    exact hb _
  obtain ⟨b0a, b0b, b0c⟩ := hm_bound 0
  obtain ⟨b1a, b1b, b1c⟩ := hm_bound 1
  obtain ⟨b2a, b2b, b2c⟩ := hm_bound 2
  obtain ⟨b3a, b3b, b3c⟩ := hm_bound 3
  obtain ⟨m0, m1, m2⟩ := M_piola_apply_coords (ofE3 (symmetrize φ y))
  have hc (k : Fin 3) : ofE3 (symmetrize φ y) k =
      ∑ m : Fin 4, (rot m ∘ φ ∘ (rot m).symm) y k := by
    unfold symmetrize
    simp [ofE3]
  fin_cases i
  · change M_piola (ofE3 (symmetrize φ y)) 0 ≤ 4 * Real.sqrt 2
    rw [m0, hc 1, hc 2, Fin.sum_univ_four, Fin.sum_univ_four]
    linarith
  · change M_piola (ofE3 (symmetrize φ y)) 1 ≤ 4 * Real.sqrt 2
    rw [m1, hc 0, hc 2, Fin.sum_univ_four, Fin.sum_univ_four]
    linarith
  · change M_piola (ofE3 (symmetrize φ y)) 2 ≤ 4 * Real.sqrt 2
    rw [m2, hc 0, hc 1, Fin.sum_univ_four, Fin.sum_univ_four]
    linarith

lemma front_face_le {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ) (hb : ∀ x, ‖φ x‖ ≤ 1) (i : Fin 3) :
    ∫ x in Icc (0 : R2) 1, piolaField (symmetrize φ) (@Fin.insertNth 2 (fun _ => ℝ) i 1 x) i ≤
      4 * Real.sqrt 2 := by
  let Φ := symmetrize φ
  have hΦ : ContDiff ℝ 1 Φ := symmetrize_contDiff hφ
  let g : R2 → ℝ := fun x => piolaField Φ (@Fin.insertNth 2 (fun _ => ℝ) i 1 x) i
  have hcont : Continuous g :=
    (continuous_apply i).comp <| M_piola.continuous.comp <| ofE3.continuous.comp <|
      hΦ.continuous.comp <| toE3.continuous.comp <| L0.continuous.comp <|
      continuous_insertNth_const i 1
  have hint_g : IntegrableOn g (Icc (0 : R2) 1) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hint_c : IntegrableOn (fun _ : R2 => 4 * Real.sqrt 2) (Icc (0 : R2) 1) volume :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hmono : ∫ x in Icc (0 : R2) 1, g x ≤ ∫ _ in Icc (0 : R2) 1, (4 * Real.sqrt 2) :=
    setIntegral_mono_on hint_g hint_c measurableSet_Icc fun x _ => piolaField_le hb _ i
  have hvol : volume.real (Icc (0 : R2) 1) = 1 := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal (a := (0 : R2)) (b := (1 : R2)) (fun _ => zero_le_one)]
    simp
  rw [setIntegral_const, hvol, smul_eq_mul, one_mul] at hmono
  exact hmono

lemma integral_divergence_D_le {φ : E3 → E3} (hφ : ContDiff ℝ 1 φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    ∫ x in D, divergence φ x ≤ 12 * Real.sqrt 2 := by
  rw [integral_D_eq_P0_symmetrize hφ, integral_P0_eq_cube]
  let Φ := symmetrize φ
  have hΦ : ContDiff ℝ 1 Φ := symmetrize_contDiff hφ
  have hle : (0 : R3) ≤ 1 := fun _ => zero_le_one
  have Hc : ContinuousOn (piolaField Φ) (Icc (0 : R3) 1) := by
    refine (M_piola.continuous.comp (ofE3.continuous.comp (hΦ.continuous.comp
      (toE3.continuous.comp L0.continuous)))).continuousOn
  have Hd : ∀ u ∈ (Set.pi univ fun j : Fin 3 => Ioo ((0 : R3) j) ((1 : R3) j)) \ (∅ : Set R3),
      HasFDerivAt (piolaField Φ) (piolaDeriv Φ u) u :=
    fun u _ => piola_hasFDerivAt hΦ u
  have htrace_fun : (fun u => ∑ i : Fin 3, piolaDeriv Φ u (Pi.single i 1) i) =
      fun u => Real.sqrt 2 * divergence Φ (toE3 (L0 u)) :=
    funext fun u => piola_trace_eq u
  have Hi : IntegrableOn (fun u => ∑ i : Fin 3, piolaDeriv Φ u (Pi.single i 1) i)
      (Icc (0 : R3) 1) volume := by
    rw [htrace_fun]
    exact (continuous_const.mul ((divergence_continuous hΦ).comp
      (toE3.continuous.comp L0.continuous))).continuousOn.integrableOn_compact isCompact_Icc
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable
    (0 : R3) (1 : R3) hle (piolaField Φ) (piolaDeriv Φ) ∅ countable_empty Hc Hd Hi
  rw [htrace_fun] at hdiv
  rw [hdiv, Fin.sum_univ_three]
  have b0 := back_face_zero φ 0
  have b1 := back_face_zero φ 1
  have b2 := back_face_zero φ 2
  have f0 := front_face_le hφ hb 0
  have f1 := front_face_le hφ hb 1
  have f2 := front_face_le hφ hb 2
  change ((∫ x in Icc (0 : R2) 1, piolaField Φ (@Fin.insertNth 2 (fun _ => ℝ) 0 1 x) 0) -
          ∫ x in Icc (0 : R2) 1, piolaField Φ (@Fin.insertNth 2 (fun _ => ℝ) 0 0 x) 0) +
         ((∫ x in Icc (0 : R2) 1, piolaField Φ (@Fin.insertNth 2 (fun _ => ℝ) 1 1 x) 1) -
          ∫ x in Icc (0 : R2) 1, piolaField Φ (@Fin.insertNth 2 (fun _ => ℝ) 1 0 x) 1) +
         ((∫ x in Icc (0 : R2) 1, piolaField Φ (@Fin.insertNth 2 (fun _ => ℝ) 2 1 x) 2) -
          ∫ x in Icc (0 : R2) 1, piolaField Φ (@Fin.insertNth 2 (fun _ => ℝ) 2 0 x) 2) ≤ 12 * Real.sqrt 2
  linarith

lemma D_perimeter_le : perimeter D ≤ ENNReal.ofReal (12 * Real.sqrt 2) := by
  refine iSup_le fun φ => iSup_le fun ⟨hφ, _, hb⟩ => ?_
  exact ENNReal.ofReal_le_ofReal (integral_divergence_D_le hφ hb)

theorem H2_proved : leastArea fcc ≤ ENNReal.ofReal (12 * Real.sqrt 2) :=
  iInf_le_of_le D (iInf_le_of_le ⟨D_isAddFundamentalDomain, 0, D_ball_ae⟩ D_perimeter_le)

end OMA.P_least_surface_cells_around_unit_spheres_fcc_R1_H2

theorem OMA.solution : OMA.R_least_surface_cells_around_unit_spheres_fcc_R1.H2 :=
  OMA.P_least_surface_cells_around_unit_spheres_fcc_R1_H2.H2_proved
