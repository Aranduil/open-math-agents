import OMAReductions.R_wp_in_parallelohedron_R2_H2_R1
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.ZLattice.Basic

/-
# Reduction of Odd-Dimensional Voronoi Conjecture for Centrally Symmetric Parallelohedra

Reduces `OMA.R_wp_in_parallelohedron_R2_H2_R1.H2` (`wp-in-parallelohedron.R2.H2.R1.H2`) by:
1. Proving an unconditional centering normalization: translating by `-c` produces an
   origin-symmetric parallelohedron `P0` with `0 ∈ interior P0`, reducing the affine
   equivalence `A` to a linear equivalence `L`.
2. Proving the `d = 1` case completely unconditionally via explicit interval characterization
   `P0 = [-r, r]`, scaled lattice basis `2 * r`, cover `F = {0, b 0}`, and lattice-free
   generator balls.
3. Splitting the remaining odd dimensions into `H1` (`d = 3`, Fedorov 1885) and `H2`
   (odd `d >= 5`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_wp_in_parallelohedron_R2_H2_R1_H2_R1

open OMA.S_wp_in_parallelohedron Filter Topology Metric Set

/-- Fedorov (1885) / 3D Voronoi conjecture for origin-symmetric parallelohedra with `0` in their
interior, reduced to a linear equivalence. -/
def H1 : Prop :=
  ∀ (P : Set (EuclideanSpace ℝ (Fin 3))) (S : Finset (EuclideanSpace ℝ (Fin 3))),
    IsParallelohedron P → P = convexHull ℝ (S : Set _) →
    0 ∈ interior P → (∀ x ∈ P, -x ∈ P) →
    ∃ (L : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
      (F : Finset (EuclideanSpace ℝ (Fin 3))),
      (∀ v ∈ F, v ∈ lattice b) ∧
      (∀ x ∈ ZSpan.fundamentalDomain b, ∃ v ∈ F, x - v ∈ L '' P) ∧
      ∀ s ∈ S, ball (L s) ‖L s‖ ∩ lattice b = ∅

/-- Higher odd-dimensional Voronoi conjecture (`d` odd, `5 ≤ d`) for origin-symmetric
parallelohedra with `0` in their interior, reduced to a linear equivalence. -/
def H2 : Prop :=
  ∀ (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))) (S : Finset (EuclideanSpace ℝ (Fin d))),
    d % 2 ≠ 0 → 5 ≤ d → IsParallelohedron P → P = convexHull ℝ (S : Set _) →
    0 ∈ interior P → (∀ x ∈ P, -x ∈ P) →
    ∃ (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (F : Finset (EuclideanSpace ℝ (Fin d))),
      (∀ v ∈ F, v ∈ lattice b) ∧
      (∀ x ∈ ZSpan.fundamentalDomain b, ∃ v ∈ F, x - v ∈ L '' P) ∧
      ∀ s ∈ S, ball (L s) ‖L s‖ ∩ lattice b = ∅

section

/-- Every centrally symmetric convex set with nonempty interior contains its center of symmetry
in its interior. -/
private lemma center_mem_interior {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hconv : Convex ℝ P) (hne : (interior P).Nonempty) {c : EuclideanSpace ℝ (Fin d)}
    (hsym : ∀ x ∈ P, c + (c - x) ∈ P) : c ∈ interior P := by
  obtain ⟨y, hy⟩ := hne
  have hmap_open : IsOpen ((fun x : EuclideanSpace ℝ (Fin d) => c + (c - x)) '' interior P) := by
    let e : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
      (Homeomorph.neg (EuclideanSpace ℝ (Fin d))).trans (Homeomorph.addLeft (c + c))
    have heq : (fun x : EuclideanSpace ℝ (Fin d) => c + (c - x)) = e := by
      ext x i; dsimp only [e]; simp [sub_eq_add_neg, add_assoc]
    rw [heq]
    exact e.isOpenMap _ isOpen_interior
  have hmap_sub : (fun x : EuclideanSpace ℝ (Fin d) => c + (c - x)) '' interior P ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact hsym x (interior_subset hx)
  have hy' : c + (c - y) ∈ interior P :=
    interior_maximal hmap_sub hmap_open ⟨y, hy, rfl⟩
  have hmid : (2⁻¹ : ℝ) • y + (2⁻¹ : ℝ) • (c + (c - y)) = c := by module
  rw [← hmid]
  exact hconv.interior hy hy' (by norm_num) (by norm_num) (by norm_num)

/-- Translating a centrally symmetric parallelohedron by `-c` yields an origin-symmetric
parallelohedron with `0` in its interior and matching generator set. -/
private lemma translate_to_origin {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : IsParallelohedron P) (hPS : P = convexHull ℝ (S : Set _))
    {c : EuclideanSpace ℝ (Fin d)} (hsym : ∀ x ∈ P, c + (c - x) ∈ P) :
    let T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-c)
    IsParallelohedron (T '' P) ∧
      T '' P = convexHull ℝ ((S.image T : Finset (EuclideanSpace ℝ (Fin d))) : Set _) ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (T '' P) ∧
      ∀ x ∈ T '' P, -x ∈ T '' P := by
  classical
  intro T
  have hT_apply : ∀ x, T x = -c + x := fun _ => rfl
  have hconv : Convex ℝ P := hPS ▸ convex_convexHull ℝ _
  have hc_int : c ∈ interior P := center_mem_interior hconv hP.2.1 hsym
  have hP0_eq : T '' P = convexHull ℝ ((S.image T : Finset _) : Set _) := by
    rw [hPS, Finset.coe_image]
    change T.toAffineMap '' convexHull ℝ (S : Set _) = convexHull ℝ (T.toAffineMap '' (S : Set _))
    exact AffineMap.image_convexHull T.toAffineMap (S : Set _)
  have hint_eq : interior (T '' P) = T '' interior P := by
    have heq : (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
        Homeomorph.addLeft (-c) := rfl
    rw [heq]
    exact ((Homeomorph.addLeft (-c)).image_interior P).symm
  have h0_int : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (T '' P) := by
    rw [hint_eq]
    exact ⟨c, hc_int, by rw [hT_apply, neg_add_cancel]⟩
  have hP0_para : IsParallelohedron (T '' P) := by
    obtain ⟨b₀, hcov₀, hdisj₀⟩ := hP.2.2
    refine ⟨⟨S.image T, hP0_eq⟩, ⟨0, h0_int⟩, ⟨b₀, ?_, ?_⟩⟩
    · intro x
      obtain ⟨v, hv, hxv⟩ := hcov₀ (x + c)
      refine ⟨v, hv, ⟨x + c - v, hxv, ?_⟩⟩
      rw [hT_apply]; abel
    · intro v hv w hw hne
      rw [Set.disjoint_left]
      rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hz⟩
      rw [hint_eq] at hx₁ hx₂
      rcases hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases hx₂ with ⟨y₂, hy₂, rfl⟩
      have heq : v + y₁ = w + y₂ := by
        have h1 : -c + (v + y₁) = -c + (w + y₂) := by
          have : v + (-c + y₁) = w + (-c + y₂) := hz.symm
          simpa [add_left_comm] using this
        exact add_left_cancel h1
      exact Set.disjoint_left.mp (hdisj₀ v hv w hw hne) ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq.symm⟩
  have hP0_sym : ∀ x ∈ T '' P, -x ∈ T '' P := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨c + (c - y), hsym y hy, ?_⟩
    rw [hT_apply, hT_apply]; abel
  exact ⟨hP0_para, hP0_eq, h0_int, hP0_sym⟩

/-- Pulling a linear solution for the centered parallelohedron `T '' P` back to an affine
solution for `P`. -/
private lemma pullback_linear {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {c : EuclideanSpace ℝ (Fin d)}
    (hsol : let T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
        AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-c)
      ∃ (L : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
        (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
        (F : Finset (EuclideanSpace ℝ (Fin d))),
        (∀ v ∈ F, v ∈ lattice b) ∧
        (∀ x ∈ ZSpan.fundamentalDomain b, ∃ v ∈ F, x - v ∈ L '' (T '' P)) ∧
        ∀ s ∈ S.image T, ball (L s) ‖L s‖ ∩ lattice b = ∅) :
    ∃ (A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
      (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
      (F : Finset (EuclideanSpace ℝ (Fin d))),
      (∀ v ∈ F, v ∈ lattice b) ∧
      (∀ x ∈ ZSpan.fundamentalDomain b, ∃ v ∈ F, x - v ∈ A '' P) ∧
      ∀ s ∈ S, ball (A s) ‖A s‖ ∩ lattice b = ∅ := by
  classical
  dsimp only at hsol
  obtain ⟨L, b, F, hF_lat, hcov, hball⟩ := hsol
  let T : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-c)
  let A : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    T.trans L.toAffineEquiv
  have hA_apply : ∀ x, A x = L (T x) := fun _ => rfl
  refine ⟨A, b, F, hF_lat, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hvF, hxv⟩ := hcov x hx
    refine ⟨v, hvF, ?_⟩
    rcases hxv with ⟨_, ⟨y, hyP, rfl⟩, hy⟩
    exact ⟨y, hyP, by rw [hA_apply]; exact hy⟩
  · intro s hs
    have hTs : T s ∈ S.image T := Finset.mem_image_of_mem T hs
    simpa [hA_apply] using hball (T s) hTs

/-- Unconditional 1D Voronoi theorem for origin-symmetric parallelohedra with `0 ∈ interior P`. -/
private lemma dim_one_case (P : Set (EuclideanSpace ℝ (Fin 1)))
    (S : Finset (EuclideanSpace ℝ (Fin 1)))
    (hPS : P = convexHull ℝ (S : Set _))
    (h0_int : (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior P)
    (hsym : ∀ x ∈ P, -x ∈ P) :
    ∃ (L : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (b : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)))
      (F : Finset (EuclideanSpace ℝ (Fin 1))),
      (∀ v ∈ F, v ∈ lattice b) ∧
      (∀ x ∈ ZSpan.fundamentalDomain b, ∃ v ∈ F, x - v ∈ L '' P) ∧
      ∀ s ∈ S, ball (L s) ‖L s‖ ∩ lattice b = ∅ := by
  classical
  have h0P : (0 : EuclideanSpace ℝ (Fin 1)) ∈ P := interior_subset h0_int
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hPS
    rw [hPS] at h0P
    exact h0P
  obtain ⟨s_max, hs_max, hmax⟩ := S.exists_max_image (fun s => |s.ofLp 0|) hS_ne
  set r : ℝ := |s_max.ofLp 0|
  have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ = |x.ofLp 0| := fun x => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
  have hP_le : ∀ x ∈ P, |x.ofLp 0| ≤ r := by
    rw [hPS]
    refine convexHull_min (fun s hs => hmax s hs) ?_
    intro x hx y hy a b ha hb hab
    change |a * x.ofLp 0 + b * y.ofLp 0| ≤ r
    calc |a * x.ofLp 0 + b * y.ofLp 0|
        ≤ |a * x.ofLp 0| + |b * y.ofLp 0| := abs_add_le _ _
      _ = a * |x.ofLp 0| + b * |y.ofLp 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * r + b * r := by
          have hx' : |x.ofLp 0| ≤ r := hx
          have hy' : |y.ofLp 0| ≤ r := hy
          nlinarith
      _ = r := by rw [← add_mul, hab, one_mul]
  have hr_pos : 0 < r := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
    let y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (ε / 2)
    have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) ε := by
      rw [Metric.mem_ball, dist_zero_right, hnorm_eq]
      have hy0 : y.ofLp 0 = ε / 2 := by simp [y]
      rw [hy0, abs_of_pos (half_pos hε)]
      linarith
    have hy_le := hP_le y (hball hy_ball)
    have hy0 : y.ofLp 0 = ε / 2 := by simp [y]
    rw [hy0, abs_of_pos (half_pos hε)] at hy_le
    linarith
  have hP_of_le : ∀ x : EuclideanSpace ℝ (Fin 1), |x.ofLp 0| ≤ r → x ∈ P := by
    intro x hx
    have hs_mem : s_max ∈ P := by rw [hPS]; exact subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 1))) (Finset.mem_coe.mpr hs_max)
    have hns_mem : -s_max ∈ P := hsym s_max hs_mem
    let e_pos : EuclideanSpace ℝ (Fin 1) := if 0 ≤ s_max.ofLp 0 then s_max else -s_max
    have he_pos_P : e_pos ∈ P := by dsimp only [e_pos]; split_ifs <;> assumption
    have he_neg_P : -e_pos ∈ P := hsym e_pos he_pos_P
    have he_pos_val : e_pos.ofLp 0 = r := by
      dsimp only [e_pos, r]
      split_ifs with h
      · exact (abs_of_nonneg h).symm
      · push Not at h
        change -(s_max.ofLp 0) = |s_max.ofLp 0|
        exact (abs_of_neg h).symm
    let a : ℝ := (r + x.ofLp 0) / (2 * r)
    let b : ℝ := (r - x.ofLp 0) / (2 * r)
    have hbounds := abs_le.mp hx
    have ha : 0 ≤ a := div_nonneg (by linarith) (by positivity)
    have hb : 0 ≤ b := div_nonneg (by linarith) (by positivity)
    have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hr_pos.ne']; ring
    have hx_eq : a • e_pos + b • (-e_pos) = x := by
      ext i
      fin_cases i
      change a * e_pos.ofLp 0 + b * (-e_pos.ofLp 0) = x.ofLp 0
      rw [he_pos_val]
      dsimp only [a, b]
      field_simp [hr_pos.ne']
      ring
    rw [← hx_eq]
    exact (hPS ▸ convex_convexHull ℝ _) he_pos_P he_neg_P ha hb hab
  let u2r : ℝˣ := Units.mk0 (2 * r) (by positivity)
  let b : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.unitsSMul (fun _ => u2r)
  have hb0 : (b 0).ofLp 0 = 2 * r := by
    simp only [b, Module.Basis.unitsSMul_apply, u2r, Units.smul_def, Units.val_mk0,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    simp
  have hbrepr : ∀ x : EuclideanSpace ℝ (Fin 1), (b.repr x) 0 = x.ofLp 0 / (2 * r) := fun x => by
    have hsum := b.sum_repr x
    rw [Fin.sum_univ_one] at hsum
    have h0' : (((b.repr x) 0 • b 0) : EuclideanSpace ℝ (Fin 1)).ofLp 0 = x.ofLp 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v.ofLp 0) hsum
    change (b.repr x) 0 * (b 0).ofLp 0 = x.ofLp 0 at h0'
    rw [hb0] at h0'
    exact eq_div_of_mul_eq (by positivity) h0'
  let F : Finset (EuclideanSpace ℝ (Fin 1)) := {0, b 0}
  refine ⟨LinearEquiv.refl ℝ _, b, F, ?_, ?_, ?_⟩
  · intro v hv
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨0, rfl⟩
  · intro x hx
    have hdom := (ZSpan.mem_fundamentalDomain b).mp hx 0
    rw [hbrepr x] at hdom
    have hlt2r : x.ofLp 0 < 2 * r := (div_lt_one (by positivity)).mp hdom.2
    have hnonneg : 0 ≤ x.ofLp 0 := by
      have h1 : 0 ≤ x.ofLp 0 / (2 * r) := hdom.1
      have h2 : 0 ≤ (x.ofLp 0 / (2 * r)) * (2 * r) := mul_nonneg h1 (by positivity)
      rwa [div_mul_cancel₀ _ (by positivity)] at h2
    by_cases hxr : x.ofLp 0 ≤ r
    · refine ⟨0, Finset.mem_insert_self 0 {b 0}, ⟨x, hP_of_le x ?_, by simp⟩⟩
      rw [abs_of_nonneg hnonneg]; exact hxr
    · push Not at hxr
      refine ⟨b 0, Finset.mem_insert_of_mem (Finset.mem_singleton_self (b 0)),
        ⟨x - b 0, hP_of_le (x - b 0) ?_, rfl⟩⟩
      change |x.ofLp 0 - (b 0).ofLp 0| ≤ r
      rw [hb0, abs_le]
      constructor <;> linarith
  · intro s hs
    ext v
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hv_ball hv_lat
    have hv_span : v ∈ Submodule.span ℤ (Set.range b) := hv_lat
    have hrange : Set.range b = {b 0} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨i, hi⟩ => by fin_cases i; exact hi.symm, fun h => ⟨0, h.symm⟩⟩
    rw [hrange] at hv_span
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.mp hv_span
    have hv0 : v.ofLp 0 = (m : ℝ) * (2 * r) := by
      rw [← hm]; change ((m : ℤ) • b 0).ofLp 0 = _; rw [← hb0]; simp
    have hdist : |v.ofLp 0 - s.ofLp 0| < |s.ofLp 0| := by
      have := Metric.mem_ball.mp hv_ball
      change dist v s < ‖s‖ at this
      rwa [dist_eq_norm, hnorm_eq, hnorm_eq] at this
    have hs_le : |s.ofLp 0| ≤ r := hP_le s (by rw [hPS]; exact subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 1))) (Finset.mem_coe.mpr hs))
    by_cases hm0 : m = 0
    · subst hm0; simp at hv0; rw [hv0, zero_sub, abs_neg] at hdist; linarith
    · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm0
        exact_mod_cast h1
      have hv_ge : 2 * r ≤ |v.ofLp 0| := by
        rw [hv0, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * r)]
        nlinarith
      have htri : |v.ofLp 0| ≤ |v.ofLp 0 - s.ofLp 0| + |s.ofLp 0| := by
        simpa [sub_add_cancel] using abs_add_le (v.ofLp 0 - s.ofLp 0) (s.ofLp 0)
      linarith

end

/-- Main reduction theorem: `H1` (`d = 3`) and `H2` (odd `d ≥ 5`) imply the full odd-dimensional
Voronoi conjecture for centrally symmetric parallelohedra (`wp-in-parallelohedron.R2.H2.R1.H2`). -/
theorem main : H1 → H2 → OMA.R_wp_in_parallelohedron_R2_H2_R1.H2 := by
  intro h₁ h₂ d P S hodd hP hPS ⟨c, hsym⟩
  obtain ⟨hP0, hP0S, h0_int, hP0_sym⟩ := translate_to_origin hP hPS hsym
  refine pullback_linear (c := c) ?_
  by_cases hd1 : d = 1
  · subst hd1
    exact dim_one_case _ _ hP0S h0_int hP0_sym
  · by_cases hd3 : d = 3
    · subst hd3
      exact h₁ _ _ hP0 hP0S h0_int hP0_sym
    · have hd5 : 5 ≤ d := by omega
      exact h₂ d _ _ hodd hd5 hP0 hP0S h0_int hP0_sym

end OMA.R_wp_in_parallelohedron_R2_H2_R1_H2_R1
