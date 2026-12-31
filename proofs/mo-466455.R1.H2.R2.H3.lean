import OMAReductions.R_mo_466455_R1_H2_R2

namespace OMA.Sol466455H3

open OMA.S_mo_466455

/-! ### Section 1: 3D Cross Product and Orthogonal Algebra in Space -/

def mkVec (a b c : ℝ) : Space :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![a, b, c]

@[simp] lemma mkVec_0 (a b c : ℝ) : mkVec a b c 0 = a := rfl
@[simp] lemma mkVec_1 (a b c : ℝ) : mkVec a b c 1 = b := rfl
@[simp] lemma mkVec_2 (a b c : ℝ) : mkVec a b c 2 = c := rfl

lemma inner_eq (x y : Space) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp only [star_trivial]
  ring

def cross (x y : Space) : Space :=
  mkVec (x 1 * y 2 - x 2 * y 1) (x 2 * y 0 - x 0 * y 2) (x 0 * y 1 - x 1 * y 0)

@[simp] lemma cross_0 (x y : Space) : cross x y 0 = x 1 * y 2 - x 2 * y 1 := rfl
@[simp] lemma cross_1 (x y : Space) : cross x y 1 = x 2 * y 0 - x 0 * y 2 := rfl
@[simp] lemma cross_2 (x y : Space) : cross x y 2 = x 0 * y 1 - x 1 * y 0 := rfl

lemma inner_cross_left (x y : Space) : inner ℝ x (cross x y) = 0 := by
  rw [inner_eq]; simp; ring

lemma inner_cross_right (x y : Space) : inner ℝ y (cross x y) = 0 := by
  rw [inner_eq]; simp; ring

lemma inner_cross_swap (g x y : Space) :
    inner ℝ x (cross g y) = - inner ℝ y (cross g x) := by
  rw [inner_eq, inner_eq]; simp; ring

lemma cross_sq_norm (x y : Space) :
    inner ℝ (cross x y) (cross x y) =
      inner ℝ x x * inner ℝ y y - (inner ℝ x y) ^ 2 := by
  simp only [inner_eq, cross_0, cross_1, cross_2]; ring

lemma gram_det_sq (g u r : Space) :
    (inner ℝ (cross g u) r) ^ 2 =
      inner ℝ g g * inner ℝ u u * inner ℝ r r +
      2 * inner ℝ g u * inner ℝ g r * inner ℝ u r -
      inner ℝ g g * (inner ℝ u r) ^ 2 -
      inner ℝ u u * (inner ℝ g r) ^ 2 -
      inner ℝ r r * (inner ℝ g u) ^ 2 := by
  simp only [inner_eq, cross_0, cross_1, cross_2]; ring

lemma inner_self_pos {x : Space} (hx : x ≠ 0) : 0 < inner ℝ x x :=
  real_inner_self_pos.mpr hx

lemma cross_ne_zero_of_ortho {x y : Space} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : inner ℝ x y = 0) : cross x y ≠ 0 := by
  intro h0
  have h1 := cross_sq_norm x y
  rw [h0, inner_zero_left, hxy] at h1
  have hx' := inner_self_pos hx
  have hy' := inner_self_pos hy
  nlinarith

lemma cross_ne_zero_of_not_parallel {x y : Space} (hx : x ≠ 0)
    (h : ∀ c : ℝ, y ≠ c • x) : cross x y ≠ 0 := by
  intro h0
  let c : ℝ := inner ℝ x y / inner ℝ x x
  have hx' : inner ℝ x x ≠ 0 := (inner_self_pos hx).ne'
  have hsq : inner ℝ (y - c • x) (y - c • x) = 0 := by
    have h1 := cross_sq_norm x y
    rw [h0, inner_zero_left, real_inner_comm y x] at h1
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm y x, c]
    field_simp [hx']
    linarith
  have heq : y - c • x = 0 := inner_self_eq_zero.mp hsq
  exact h c (sub_eq_zero.mp heq)

lemma lin_indep_of_not_parallel {e1 e2 : Space} (he1 : e1 ≠ 0)
    (hnp : ∀ t : ℝ, e2 ≠ t • e1) {a b : ℝ} (h : a • e1 + b • e2 = 0) :
    a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.mp h).resolve_right he1, hb⟩
  · exfalso
    apply hnp (-a / b)
    have h1 : b • e2 = (-a) • e1 := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h
    have h2 := congrArg (fun x : Space => b⁻¹ • x) h1
    simpa [smul_smul, inv_mul_cancel₀ hb, div_eq_inv_mul] using h2

lemma eq_zero_of_inner_ortho_basis {g u r : Space} (hg : g ≠ 0) (hu : u ≠ 0)
    (hgu : inner ℝ g u = 0) (h1 : inner ℝ g r = 0) (h2 : inner ℝ u r = 0)
    (h3 : inner ℝ (cross g u) r = 0) : r = 0 := by
  have hd := gram_det_sq g u r
  rw [hgu, h1, h2, h3] at hd
  have hpos : 0 < inner ℝ g g * inner ℝ u u := mul_pos (inner_self_pos hg) (inner_self_pos hu)
  have hr : inner ℝ r r = 0 := by
    have h0 : inner ℝ g g * inner ℝ u u * inner ℝ r r = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left hpos.ne'
  exact inner_self_eq_zero.mp hr

lemma ortho_basis_decomp {g u d : Space} (hg : g ≠ 0) (hu : u ≠ 0)
    (hgu : inner ℝ g u = 0) :
    d = (inner ℝ g d / inner ℝ g g) • g +
        (inner ℝ u d / inner ℝ u u) • u +
        (inner ℝ (cross g u) d / (inner ℝ g g * inner ℝ u u)) • cross g u := by
  set β := inner ℝ g d / inner ℝ g g
  set γ := inner ℝ u d / inner ℝ u u
  set α := inner ℝ (cross g u) d / (inner ℝ g g * inner ℝ u u)
  have hg' : inner ℝ g g ≠ 0 := (inner_self_pos hg).ne'
  have hu' : inner ℝ u u ≠ 0 := (inner_self_pos hu).ne'
  have hgu' : inner ℝ u g = 0 := by rw [real_inner_comm]; exact hgu
  have hc1 : inner ℝ (cross g u) g = 0 := by rw [real_inner_comm]; exact inner_cross_left g u
  have hc2 : inner ℝ (cross g u) u = 0 := by rw [real_inner_comm]; exact inner_cross_right g u
  have hcsq : inner ℝ (cross g u) (cross g u) = inner ℝ g g * inner ℝ u u := by
    rw [cross_sq_norm, hgu]; ring
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_ortho_basis hg hu hgu
  · simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hgu,
      inner_cross_left, mul_zero, add_zero, β]
    field_simp [hg']; ring
  · simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hgu',
      inner_cross_right, mul_zero, add_zero, zero_add, γ]
    field_simp [hu']; ring
  · simp only [inner_sub_right, inner_add_right, real_inner_smul_right, hc1, hc2,
      hcsq, mul_zero, add_zero, zero_add, α]
    field_simp [hg', hu']; ring

lemma ortho_to_two_eq_smul_cross {e1 e2 u : Space} (he1 : e1 ≠ 0)
    (hnp : ∀ c : ℝ, e2 ≠ c • e1) (h1 : inner ℝ u e1 = 0) (h2 : inner ℝ u e2 = 0) :
    ∃ c : ℝ, u = c • cross e1 e2 := by
  have hc : cross e1 e2 ≠ 0 := cross_ne_zero_of_not_parallel he1 hnp
  let c := inner ℝ (cross e1 e2) u / inner ℝ (cross e1 e2) (cross e1 e2)
  refine ⟨c, ?_⟩
  let r := u - c • cross e1 e2
  have hc' : inner ℝ (cross e1 e2) (cross e1 e2) ≠ 0 := (inner_self_pos hc).ne'
  have h1' : inner ℝ e1 u = 0 := by rw [real_inner_comm]; exact h1
  have h2' : inner ℝ e2 u = 0 := by rw [real_inner_comm]; exact h2
  have hr1 : inner ℝ e1 r = 0 := by
    simp only [r, inner_sub_right, real_inner_smul_right, h1', inner_cross_left, mul_zero, sub_self]
  have hr2 : inner ℝ e2 r = 0 := by
    simp only [r, inner_sub_right, real_inner_smul_right, h2', inner_cross_right, mul_zero, sub_self]
  have hr3 : inner ℝ (cross e1 e2) r = 0 := by
    simp only [r, inner_sub_right, real_inner_smul_right, c]
    field_simp [hc']; ring
  have hd := gram_det_sq e1 e2 r
  rw [hr1, hr2, hr3] at hd
  have hcsq : inner ℝ e1 e1 * inner ℝ e2 e2 - (inner ℝ e1 e2) ^ 2 =
      inner ℝ (cross e1 e2) (cross e1 e2) := (cross_sq_norm e1 e2).symm
  have hpos := inner_self_pos hc
  have hrr : inner ℝ r r = 0 := by
    have : inner ℝ (cross e1 e2) (cross e1 e2) * inner ℝ r r = 0 := by nlinarith
    exact (mul_eq_zero.mp this).resolve_left hpos.ne'
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hrr)

lemma four_vec_identity (g u1 u2 w : Space) :
    inner ℝ u2 (cross g u1) • w + inner ℝ w (cross g u2) • u1 -
      inner ℝ w (cross g u1) • u2 = inner ℝ (cross u1 u2) w • g := by
  ext i
  fin_cases i
  · change (inner ℝ u2 (cross g u1) • w + inner ℝ w (cross g u2) • u1 -
      inner ℝ w (cross g u1) • u2) 0 = (inner ℝ (cross u1 u2) w • g) 0
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_eq, cross_0, cross_1, cross_2]; ring
  · change (inner ℝ u2 (cross g u1) • w + inner ℝ w (cross g u2) • u1 -
      inner ℝ w (cross g u1) • u2) 1 = (inner ℝ (cross u1 u2) w • g) 1
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_eq, cross_0, cross_1, cross_2]; ring
  · change (inner ℝ u2 (cross g u1) • w + inner ℝ w (cross g u2) • u1 -
      inner ℝ w (cross g u1) • u2) 2 = (inner ℝ (cross u1 u2) w • g) 2
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_eq, cross_0, cross_1, cross_2]; ring

lemma cramer_perp {g u1 u2 w : Space} (hg : g ≠ 0)
    (h1 : inner ℝ g u1 = 0) (h2 : inner ℝ g u2 = 0) (hw : inner ℝ g w = 0) :
    inner ℝ u2 (cross g u1) • w =
      (- inner ℝ w (cross g u2)) • u1 + inner ℝ w (cross g u1) • u2 := by
  have hid := four_vec_identity g u1 u2 w
  have hcoef : inner ℝ (cross u1 u2) w = 0 := by
    have hi := congrArg (fun x => inner ℝ g x) hid
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, h1, h2, hw,
      mul_zero, add_zero, sub_self] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_right (inner_self_pos hg).ne'
  rw [hcoef, zero_smul] at hid
  rw [neg_smul]
  linear_combination (norm := module) hid

lemma exists_ortho_nonzero (u : Space) : ∃ z : Space, z ≠ 0 ∧ inner ℝ u z = 0 := by
  by_cases h0 : u 0 = 0
  · refine ⟨mkVec 1 0 0, ?_, ?_⟩
    · intro h
      have := congrArg (fun x : Space => x 0) h
      simp at this
    · rw [inner_eq]; simp [h0]
  · refine ⟨mkVec (-u 1) (u 0) 0, ?_, ?_⟩
    · intro h
      have := congrArg (fun x : Space => x 1) h
      simp at this
      exact h0 this
    · rw [inner_eq]; simp; ring

/-! ### Lexicographic Positivity -/

def IsLexPos (x : Space) : Prop :=
  0 < x 0 ∨ (x 0 = 0 ∧ 0 < x 1) ∨ (x 0 = 0 ∧ x 1 = 0 ∧ 0 < x 2)

lemma isLexPos_ne_zero {x : Space} (h : IsLexPos x) : x ≠ 0 := by
  intro h0
  rcases h with h1 | ⟨_, h2⟩ | ⟨_, _, h3⟩
  · rw [h0] at h1; simp at h1
  · rw [h0] at h2; simp at h2
  · rw [h0] at h3; simp at h3

lemma isLexPos_or_neg {x : Space} (hx : x ≠ 0) : IsLexPos x ∨ IsLexPos (-x) := by
  rcases lt_trichotomy (x 0) 0 with h0 | h0 | h0
  · right; left; simpa using h0
  · rcases lt_trichotomy (x 1) 0 with h1 | h1 | h1
    · right; right; left; exact ⟨by simp [h0], by simpa using h1⟩
    · rcases lt_trichotomy (x 2) 0 with h2 | h2 | h2
      · right; right; right; exact ⟨by simp [h0], by simp [h1], by simpa using h2⟩
      · exfalso; apply hx; ext i; fin_cases i
        · exact h0
        · exact h1
        · exact h2
      · left; right; right; exact ⟨h0, h1, h2⟩
    · left; right; left; exact ⟨h0, h1⟩
  · left; left; exact h0

lemma not_isLexPos_and_neg {x : Space} (h1 : IsLexPos x) (h2 : IsLexPos (-x)) : False := by
  rcases h1 with a | ⟨a0, a1⟩ | ⟨a0, a1, a2⟩ <;>
    rcases h2 with b | ⟨b0, b1⟩ | ⟨b0, b1, b2⟩
  all_goals simp only [PiLp.neg_apply] at *
  all_goals linarith

/-! ### Section 2: Basic Polytope Lemmas -/

section Polytope

variable {n : ℕ} {v : Fin n → Space}

lemma span_top (hv : HasVertices v) : affineSpan ℝ (Set.range v) = ⊤ :=
  interior_convexHull_nonempty_iff_affineSpan_eq_top.1 hv.2.1

lemma not_const_inner (hv : HasVertices v) {u : Space} (hu : u ≠ 0) :
    ∃ i j : Fin n, inner ℝ u (v i) ≠ inner ℝ u (v j) := by
  by_contra h
  push Not at h
  have hspan : vectorSpan ℝ (Set.range v) = ⊤ := by
    rw [← direction_affineSpan, span_top hv, AffineSubspace.direction_top]
  have horth : ∀ x ∈ vectorSpan ℝ (Set.range v), inner ℝ u x = 0 := by
    intro x hx
    rw [vectorSpan_def] at hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
      dsimp only
      rw [vsub_eq_sub, inner_sub_right, h i j, sub_self]
    · simp
    · intro a b _ _ ha hb; rw [inner_add_right, ha, hb, add_zero]
    · intro c a _ ha; rw [real_inner_smul_right, ha, mul_zero]
  have hu0 : inner ℝ u u = 0 := horth u (by rw [hspan]; trivial)
  exact hu (inner_self_eq_zero.mp hu0)

noncomputable def faceOf (v : Fin n → Space) (u : Space) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => ∀ k, inner ℝ u (v k) ≤ inner ℝ u (v i))

lemma faceOf_nonempty (hn : 0 < n) (u : Space) : (faceOf v u).Nonempty := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => inner ℝ u (v k))
    Finset.univ_nonempty
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => hi k (Finset.mem_univ _)⟩⟩

lemma face_faceOf (hn : 0 < n) {u : Space} (hu : u ≠ 0) : Face v (faceOf v u) := by
  classical
  obtain ⟨i0, hi0⟩ := faceOf_nonempty (v := v) hn u
  have hi0' := (Finset.mem_filter.mp hi0).2
  refine ⟨u, inner ℝ u (v i0), hu, fun i => ?_⟩
  refine ⟨hi0' i, ?_⟩
  simp only [faceOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi; exact le_antisymm (hi0' i) (hi i0)
  · intro heq k; rw [heq]; exact hi0' k

lemma eq_faceOf_of_face {F : Finset (Fin n)} {u : Space} {b : ℝ}
    (hF : F.Nonempty)
    (hu : ∀ i, inner ℝ u (v i) ≤ b ∧ (i ∈ F ↔ inner ℝ u (v i) = b)) :
    F = faceOf v u := by
  classical
  obtain ⟨i0, hi0⟩ := hF
  have hb : inner ℝ u (v i0) = b := (hu i0).2.mp hi0
  ext i
  simp only [faceOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi k
    rw [(hu i).2.mp hi]
    exact (hu k).1
  · intro hi
    apply (hu i).2.mpr
    exact le_antisymm (hu i).1 (hb ▸ hi i0)

lemma faceOf_smul_pos {u : Space} {c : ℝ} (hc : 0 < c) :
    faceOf v (c • u) = faceOf v u := by
  classical
  ext i
  simp only [faceOf, Finset.mem_filter, Finset.mem_univ, true_and, real_inner_smul_left]
  constructor <;> intro h k
  · exact le_of_mul_le_mul_left (h k) hc
  · exact mul_le_mul_of_nonneg_left (h k) hc.le

lemma face_ne_univ (hv : HasVertices v) {F : Finset (Fin n)} (hF : Face v F) :
    F ≠ Finset.univ := by
  intro h
  obtain ⟨u, b, hu, hspec⟩ := hF
  obtain ⟨i, j, hij⟩ := not_const_inner hv hu
  have hi : inner ℝ u (v i) = b := (hspec i).2.mp (h ▸ Finset.mem_univ i)
  have hj : inner ℝ u (v j) = b := (hspec j).2.mp (h ▸ Finset.mem_univ j)
  exact hij (hi.trans hj.symm)

lemma edge_symm {i j : Fin n} : Edge v i j ↔ Edge v j i := by
  simp only [Edge, ne_comm, Finset.pair_comm]

lemma edge_vec_ne_zero (hv : HasVertices v) {i j : Fin n} (h : Edge v i j) :
    v j - v i ≠ 0 := by
  intro h0
  exact h.1 (hv.1 (sub_eq_zero.mp h0).symm)

lemma convexHull_inner_le {u : Space} {b : ℝ} (h : ∀ i, inner ℝ u (v i) ≤ b)
    {x : Space} (hx : x ∈ convexHull ℝ (Set.range v)) : inner ℝ u x ≤ b := by
  have hconv : Convex ℝ {y : Space | inner ℝ u y ≤ b} := by
    intro x1 hx1 x2 hx2 a1 a2 ha1 ha2 hab
    change inner ℝ u (a1 • x1 + a2 • x2) ≤ b
    change inner ℝ u x1 ≤ b at hx1
    change inner ℝ u x2 ≤ b at hx2
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left hx1 ha1
    have h2 := mul_le_mul_of_nonneg_left hx2 ha2
    have h3 : a1 * b + a2 * b = b := by rw [← add_mul, hab, one_mul]
    linarith
  have hsub : Set.range v ⊆ {y : Space | inner ℝ u y ≤ b} := by
    rintro _ ⟨i, rfl⟩; exact h i
  exact convexHull_min hsub hconv hx

lemma ray_out_of_edge (hv : HasVertices v) {a b : Fin n} (he : Edge v a b) :
    ∀ t : ℝ, 0 < t → v b + t • (v b - v a) ∉ convexHull ℝ (Set.range v) := by
  classical
  intro t ht hx
  obtain ⟨u, M, _, hu⟩ := he.2
  have ha : inner ℝ u (v a) = M := (hu a).2.mp (by simp)
  have hb : inner ℝ u (v b) = M := (hu b).2.mp (by simp)
  rw [convexHull_range_eq_exists_affineCombination] at hx
  obtain ⟨s, w, hw0, hw1, hcomb⟩ := hx
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcomb
  have hinner_x : inner ℝ u (v b + t • (v b - v a)) = M := by
    rw [inner_add_right, real_inner_smul_right, inner_sub_right, ha, hb]; ring
  have hsum_zero : ∑ i ∈ s, w i * (M - inner ℝ u (v i)) = 0 := by
    have h1 : inner ℝ u (∑ i ∈ s, w i • v i) = M := by rw [hcomb]; exact hinner_x
    rw [inner_sum] at h1
    have h2 : ∑ i ∈ s, w i * (M - inner ℝ u (v i)) =
        (∑ i ∈ s, w i) * M - ∑ i ∈ s, w i * inner ℝ u (v i) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2, hw1, one_mul]
    simp_rw [real_inner_smul_right] at h1
    linarith
  have hw_out : ∀ i ∈ s, i ≠ a → i ≠ b → w i = 0 := by
    intro i hi hia hib
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun k hk =>
      mul_nonneg (hw0 k hk) (sub_nonneg.mpr (hu k).1))).mp hsum_zero i hi
    have hlt : inner ℝ u (v i) < M :=
      lt_of_le_of_ne (hu i).1 (fun eq => by
        have := (hu i).2.mpr eq
        simp [hia, hib] at this)
    exact (mul_eq_zero.mp hterm).resolve_right (by linarith)
  let wa : ℝ := if a ∈ s then w a else 0
  let wb : ℝ := if b ∈ s then w b else 0
  have hwa0 : 0 ≤ wa := by dsimp [wa]; split_ifs with h; exact hw0 a h; exact le_rfl
  have hab : a ≠ b := he.1
  have hsum_w : wa + wb = 1 := by
    rw [← hw1]
    have : ∑ i ∈ s, w i = ∑ i ∈ s, (if i = a ∨ i = b then w i else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      split_ifs with h
      · rfl
      · push Not at h; exact hw_out i hi h.1 h.2
    rw [this]
    rw [show (∑ i ∈ s, if i = a ∨ i = b then w i else 0) =
        (∑ i ∈ s, if i = a then w i else 0) + (∑ i ∈ s, if i = b then w i else 0) by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : i = a <;> by_cases h2 : i = b
      · exact absurd (h1.symm.trans h2) hab
      · simp [h1, hab]
      · simp [h2, hab.symm]
      · simp [h1, h2]]
    simp [wa, wb]
  have hsum_v : ∑ i ∈ s, w i • v i = wa • v a + wb • v b := by
    have : ∑ i ∈ s, w i • v i = ∑ i ∈ s, (if i = a ∨ i = b then w i • v i else 0) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      split_ifs with h
      · rfl
      · push Not at h; rw [hw_out i hi h.1 h.2, zero_smul]
    rw [this]
    rw [show (∑ i ∈ s, if i = a ∨ i = b then w i • v i else 0) =
        (∑ i ∈ s, if i = a then w i • v i else 0) +
        (∑ i ∈ s, if i = b then w i • v i else 0) by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : i = a <;> by_cases h2 : i = b
      · exact absurd (h1.symm.trans h2) hab
      · simp [h1, hab]
      · simp [h2, hab.symm]
      · simp [h1, h2]]
    simp [wa, wb]
  rw [hsum_v] at hcomb
  have hdiff : (t + wa) • (v b - v a) = 0 := by
    have hwb : wb = 1 - wa := by linarith
    rw [hwb] at hcomb
    linear_combination (norm := module) hcomb.symm
  rcases smul_eq_zero.mp hdiff with h0 | h0
  · linarith
  · exact edge_vec_ne_zero hv he h0

lemma face_finrank_le_two {F : Finset (Fin n)} (hF : Face v F) :
    Module.finrank ℝ (affineSpan ℝ (v '' (F : Set (Fin n)))).direction ≤ 2 := by
  obtain ⟨u, M, hu, hspec⟩ := hF
  set D := (affineSpan ℝ (v '' (F : Set (Fin n)))).direction
  let φ : Space →ₗ[ℝ] ℝ := innerSL ℝ u
  have hDle : D ≤ LinearMap.ker φ := by
    dsimp only [D]
    rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    dsimp only
    change inner ℝ u (v i -ᵥ v j) = 0
    rw [vsub_eq_sub, inner_sub_right, (hspec i).2.mp hi, (hspec j).2.mp hj, sub_self]
  have hker : Module.finrank ℝ (LinearMap.ker φ) = 2 := by
    have hsurj : LinearMap.range φ = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro r
      refine ⟨(r / inner ℝ u u) • u, ?_⟩
      change inner ℝ u ((r / inner ℝ u u) • u) = r
      rw [real_inner_smul_right]
      field_simp [(inner_self_pos hu).ne']
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self] at hrk
    have h3 : Module.finrank ℝ Space = 3 := by simp
    omega
  exact (Submodule.finrank_mono hDle).trans_eq hker

lemma facet_of_face_noncollinear {F : Finset (Fin n)} (hF : Face v F)
    {a b c : Fin n} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (hab : v b - v a ≠ 0) (hnp : ∀ t : ℝ, v c - v a ≠ t • (v b - v a)) :
    Facet v F := by
  refine ⟨hF, ?_⟩
  have hle := face_finrank_le_two hF
  set D := (affineSpan ℝ (v '' (F : Set (Fin n)))).direction
  have hge : 2 ≤ Module.finrank ℝ D := by
    have hlin : LinearIndependent ℝ ![v b - v a, v c - v a] := by
      rw [linearIndependent_fin2]
      exact ⟨fun h => hnp 0 (by simpa using h), fun t h => by
        by_cases ht : t = 0
        · rw [ht, zero_smul] at h; exact hab h.symm
        · exact hnp t⁻¹ (by
            have := congrArg (fun x : Space => t⁻¹ • x) h
            simpa [smul_smul, inv_mul_cancel₀ ht] using this)⟩
    have hsub : Submodule.span ℝ (Set.range ![v b - v a, v c - v a]) ≤ D := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have mem (j : Fin n) (hj : j ∈ F) : v j - v a ∈ D :=
        AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ _ ⟨j, hj, rfl⟩)
          (subset_affineSpan ℝ _ ⟨a, ha, rfl⟩)
      fin_cases k
      · exact mem b hb
      · exact mem c hc
    have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range ![v b - v a, v c - v a])) = 2 := by
      rw [finrank_span_eq_card hlin, Fintype.card_fin]
    exact hcard ▸ Submodule.finrank_mono hsub
  exact le_antisymm hle hge

/-! ### Parallelogram Facet Structure -/

def quadMap (a b c d : Fin n) : Bool × Bool → Fin n
  | (false, false) => a
  | (true, false)  => b
  | (false, true)  => d
  | (true, true)   => c

lemma facet_para_props (_hv : HasVertices v)
    {f : Finset (Fin n)} (hf : Facet v f)
    {a b c d : Fin n} (hset : f = {a, b, c, d})
    (hab : Edge v a b) (hbc : Edge v b c) (hcd : Edge v c d) (hda : Edge v d a)
    (hsum : v a + v c = v b + v d) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
    (v b - v a = v c - v d ∧ v d - v a = v c - v b) ∧
    (∀ t : ℝ, v d - v a ≠ t • (v b - v a)) ∧
    (¬ Edge v a c ∧ ¬ Edge v b d) := by
  have heq1 : v b - v a = v c - v d := by linear_combination (norm := abel) hsum.symm
  have heq2 : v d - v a = v c - v b := by linear_combination (norm := abel) hsum.symm
  have hnp : ∀ t : ℝ, v d - v a ≠ t • (v b - v a) := by
    intro t ht
    have hvc : v c - v a = (1 + t) • (v b - v a) := by
      have : v c - v a = (v b - v a) + (v d - v a) := by
        linear_combination (norm := abel) hsum
      rw [this, ht, add_smul, one_smul]
    have hsub : (affineSpan ℝ (v '' (f : Set (Fin n)))).direction ≤
        Submodule.span ℝ {v b - v a} := by
      rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      dsimp only
      have mem_span (k : Fin n) (hk : k ∈ f) : v k - v a ∈ Submodule.span ℝ {v b - v a} := by
        rw [hset] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl
        · rw [sub_self]; exact Submodule.zero_mem _
        · exact Submodule.subset_span (Set.mem_singleton _)
        · rw [hvc]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
        · rw [ht]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      have : v i -ᵥ v j = (v i - v a) - (v j - v a) := by rw [vsub_eq_sub]; abel
      rw [this]
      exact Submodule.sub_mem _ (mem_span i hi) (mem_span j hj)
    have hle := Submodule.finrank_mono hsub
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({v b - v a} : Set Space)) ≤ 1 := by
      have hcard := finrank_span_le_card (R := ℝ) ({v b - v a} : Set Space)
      simpa using hcard
    have h2 : Module.finrank ℝ (affineSpan ℝ (v '' (f : Set (Fin n)))).direction = 2 := hf.2
    omega
  have hac : a ≠ c := by
    intro h; subst h
    have : v d - v a = (-1 : ℝ) • (v b - v a) := by
      rw [neg_one_smul]; linear_combination (norm := abel) hsum.symm
    exact hnp (-1) this
  have hbd : b ≠ d := by
    intro h; subst h
    exact hnp 1 (by simp)
  have hdiag1 : ¬ Edge v a c := by
    intro ⟨_, u, M, _, hu⟩
    have h1 := (hu a).2.mp (by simp)
    have h2 := (hu c).2.mp (by simp)
    have h3 : inner ℝ u (v b) < M := lt_of_le_of_ne (hu b).1 fun eq => by
      have := (hu b).2.mpr eq; simp [hab.1.symm, hbc.1] at this
    have h4 : inner ℝ u (v d) < M := lt_of_le_of_ne (hu d).1 fun eq => by
      have := (hu d).2.mpr eq; simp [hda.1, hcd.1.symm] at this
    have h5 := congrArg (fun x => inner ℝ u x) hsum
    simp only [inner_add_right] at h5
    linarith
  have hdiag2 : ¬ Edge v b d := by
    intro ⟨_, u, M, _, hu⟩
    have h1 := (hu b).2.mp (by simp)
    have h2 := (hu d).2.mp (by simp)
    have h3 : inner ℝ u (v a) < M := lt_of_le_of_ne (hu a).1 fun eq => by
      have := (hu a).2.mpr eq; simp [hab.1, hda.1.symm] at this
    have h4 : inner ℝ u (v c) < M := lt_of_le_of_ne (hu c).1 fun eq => by
      have := (hu c).2.mpr eq; simp [hbc.1.symm, hcd.1] at this
    have h5 := congrArg (fun x => inner ℝ u x) hsum
    simp only [inner_add_right] at h5
    linarith
  exact ⟨⟨hab.1, hac, hda.1.symm, hbc.1, hbd, hcd.1⟩, ⟨heq1, heq2⟩, hnp, ⟨hdiag1, hdiag2⟩⟩

lemma quadMap_props (hv : HasVertices v)
    {f : Finset (Fin n)} (hf : Facet v f)
    {a b c d : Fin n} (hset : f = {a, b, c, d})
    (hab : Edge v a b) (hbc : Edge v b c) (hcd : Edge v c d) (hda : Edge v d a)
    (hsum : v a + v c = v b + v d) :
    let q := quadMap a b c d
    Function.Injective q ∧
    (∀ i, i ∈ f ↔ ∃ z, i = q z) ∧
    (∀ z i, (i ∈ f ∧ Edge v (q z) i) ↔ i = q (!z.1, z.2) ∨ i = q (z.1, !z.2)) ∧
    (∀ t s, v (q (t, s)) = v a + (if t then v b - v a else 0) + (if s then v d - v a else 0)) := by
  have hp := facet_para_props hv hf hset hab hbc hcd hda hsum
  obtain ⟨⟨h_ab, h_ac, h_ad, h_bc, h_bd, h_cd⟩, _, _, ⟨h_nac, h_nbd⟩⟩ := hp
  have hmem : ∀ i, i ∈ f ↔ ∃ z, i = quadMap a b c d z := by
    intro i; rw [hset]
    constructor
    · intro hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨(false, false), rfl⟩
      · exact ⟨(true, false), rfl⟩
      · exact ⟨(true, true), rfl⟩
      · exact ⟨(false, true), rfl⟩
    · rintro ⟨⟨t, s⟩, rfl⟩
      cases t <;> cases s <;> simp [quadMap]
  have hinj : Function.Injective (quadMap a b c d) := by
    rintro ⟨t1, s1⟩ ⟨t2, s2⟩ h
    cases t1 <;> cases s1 <;> cases t2 <;> cases s2
    all_goals simp [quadMap, h_ab, h_ab.symm, h_ac, h_ac.symm, h_ad, h_ad.symm,
      h_bc, h_bc.symm, h_bd, h_bd.symm, h_cd, h_cd.symm] at h ⊢
  have hnear : ∀ z i, (i ∈ f ∧ Edge v (quadMap a b c d z) i) ↔
      i = quadMap a b c d (!z.1, z.2) ∨ i = quadMap a b c d (z.1, !z.2) := by
    rintro ⟨t, s⟩ i
    constructor
    · rintro ⟨hi, he⟩
      obtain ⟨⟨t', s'⟩, rfl⟩ := (hmem i).mp hi
      cases t <;> cases s <;> cases t' <;> cases s'
      all_goals dsimp only at he ⊢
      all_goals simp only [Bool.not_false, Bool.not_true] at he ⊢
      all_goals dsimp only [quadMap] at he ⊢
      all_goals try exact Or.inl trivial
      all_goals try exact Or.inr trivial
      all_goals try exact absurd rfl he.1
      all_goals try exact absurd he h_nac
      all_goals try exact absurd (edge_symm.mp he) h_nac
      all_goals try exact absurd he h_nbd
      all_goals try exact absurd (edge_symm.mp he) h_nbd
    · rintro (rfl | rfl) <;>
        cases t <;> cases s <;>
        simp only [quadMap, Bool.not_false, Bool.not_true]
      · exact ⟨(hmem _).mpr ⟨(true, false), rfl⟩, hab⟩
      · exact ⟨(hmem _).mpr ⟨(true, true), rfl⟩, edge_symm.mp hcd⟩
      · exact ⟨(hmem _).mpr ⟨(false, false), rfl⟩, edge_symm.mp hab⟩
      · exact ⟨(hmem _).mpr ⟨(false, true), rfl⟩, hcd⟩
      · exact ⟨(hmem _).mpr ⟨(false, true), rfl⟩, edge_symm.mp hda⟩
      · exact ⟨(hmem _).mpr ⟨(false, false), rfl⟩, hda⟩
      · exact ⟨(hmem _).mpr ⟨(true, true), rfl⟩, hbc⟩
      · exact ⟨(hmem _).mpr ⟨(true, false), rfl⟩, edge_symm.mp hbc⟩
  have hvec : ∀ t s, v (quadMap a b c d (t, s)) =
      v a + (if t then v b - v a else 0) + (if s then v d - v a else 0) := by
    intro t s
    cases t <;> cases s <;> simp [quadMap]
    linear_combination (norm := abel) hsum
  exact ⟨hinj, hmem, hnear, hvec⟩

lemma bool_sub_eq_cases (t1 t2 s1 s2 : Bool)
    (h : (if t2 then (1 : ℝ) else 0) - (if t1 then 1 else 0) =
         (if s2 then (1 : ℝ) else 0) - (if s1 then 1 else 0)) :
    (t1 = t2 ∧ s1 = s2) ∨ (t1 = s1 ∧ t2 = s2) := by
  cases t1 <;> cases t2 <;> cases s1 <;> cases s2 <;>
    first | (left; exact ⟨rfl, rfl⟩) | (right; exact ⟨rfl, rfl⟩) | (exfalso; norm_num at h)

lemma xor_inj_left (b : Bool) : Function.Injective (fun x => xor x b) := by
  intro x y h; cases b <;> cases x <;> cases y <;> simp_all

lemma xor_invol (x b : Bool) : xor (xor x b) b = x := by
  cases x <;> cases b <;> rfl

lemma opp_edge_in_facet (hv : HasVertices v)
    (hpara : ∀ f, Facet v f → ∃ a b c d,
      f = {a, b, c, d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a + v c = v b + v d)
    {f : Finset (Fin n)} (hf : Facet v f)
    {i j : Fin n} (hij : Edge v i j) (hi : i ∈ f) (hj : j ∈ f) :
    ∃! p : Fin n × Fin n,
      Edge v p.1 p.2 ∧ p.1 ∈ f ∧ p.2 ∈ f ∧ p ≠ (i, j) ∧ v p.2 - v p.1 = v j - v i := by
  obtain ⟨a, b, c, d, hset, hab, hbc, hcd, hda, hsum⟩ := hpara f hf
  have hp := facet_para_props hv hf hset hab hbc hcd hda hsum
  have hq := quadMap_props hv hf hset hab hbc hcd hda hsum
  set q := quadMap a b c d
  obtain ⟨hinj, hmem, hnear, hvec⟩ := hq
  have hdiff_coord : ∀ z1 z2 : Bool × Bool,
      v (q z2) - v (q z1) =
        ((if z2.1 then (1 : ℝ) else 0) - (if z1.1 then 1 else 0)) • (v b - v a) +
        ((if z2.2 then (1 : ℝ) else 0) - (if z1.2 then 1 else 0)) • (v d - v a) := by
    rintro ⟨t1, s1⟩ ⟨t2, s2⟩
    rw [hvec t2 s2, hvec t1 s1]
    cases t1 <;> cases t2 <;> cases s1 <;> cases s2 <;> simp <;> abel
  have hdiff_eq : ∀ z1 z2 w1 w2 : Bool × Bool,
      v (q z2) - v (q z1) = v (q w2) - v (q w1) →
      ((if z2.1 then (1 : ℝ) else 0) - (if z1.1 then 1 else 0) =
       (if w2.1 then (1 : ℝ) else 0) - (if w1.1 then 1 else 0)) ∧
      ((if z2.2 then (1 : ℝ) else 0) - (if z1.2 then 1 else 0) =
       (if w2.2 then (1 : ℝ) else 0) - (if w1.2 then 1 else 0)) := by
    intro z1 z2 w1 w2 heq
    rw [hdiff_coord z1 z2, hdiff_coord w1 w2] at heq
    have h0 : (((if z2.1 then (1 : ℝ) else 0) - (if z1.1 then 1 else 0)) -
               ((if w2.1 then (1 : ℝ) else 0) - (if w1.1 then 1 else 0))) • (v b - v a) +
              (((if z2.2 then (1 : ℝ) else 0) - (if z1.2 then 1 else 0)) -
               ((if w2.2 then (1 : ℝ) else 0) - (if w1.2 then 1 else 0))) • (v d - v a) = 0 := by
      linear_combination (norm := module) heq
    have hli := lin_indep_of_not_parallel (edge_vec_ne_zero hv hab) hp.2.2.1 h0
    exact ⟨sub_eq_zero.mp hli.1, sub_eq_zero.mp hli.2⟩
  obtain ⟨z1, rfl⟩ := (hmem i).mp hi
  obtain ⟨z2, rfl⟩ := (hmem j).mp hj
  have hz_adj := (hnear z1 (q z2)).mp ⟨hj, hij⟩
  have h1 : z2 = (!z1.1, z1.2) ∨ z2 = (z1.1, !z1.2) := by
    rcases hz_adj with h | h
    · exact Or.inl (hinj h)
    · exact Or.inr (hinj h)
  rcases h1 with rfl | rfl
  · refine ⟨(q (z1.1, !z1.2), q (!z1.1, !z1.2)), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact ((hnear (z1.1, !z1.2) _).mpr (Or.inl rfl)).2
    · exact (hmem _).mpr ⟨_, rfl⟩
    · exact (hmem _).mpr ⟨_, rfl⟩
    · intro h
      have hf1 := congrArg Prod.snd (hinj (congrArg Prod.fst h))
      cases z1.2 <;> simp at hf1
    · rw [hdiff_coord, hdiff_coord]
      cases z1.1 <;> cases z1.2 <;> simp
    · rintro ⟨x, y⟩ ⟨_, hx, hy, hne, hvxy⟩
      obtain ⟨w1, rfl⟩ := (hmem x).mp hx
      obtain ⟨w2, rfl⟩ := (hmem y).mp hy
      have hde := hdiff_eq w1 w2 z1 (!z1.1, z1.2) hvxy
      have hne' : w1 ≠ z1 ∨ w2 ≠ (!z1.1, z1.2) := by
        by_contra hc; push Not at hc
        exact hne (by rw [hc.1, hc.2])
      have hfst := bool_sub_eq_cases w1.1 w2.1 z1.1 (!z1.1) hde.1
      have hsnd := bool_sub_eq_cases w1.2 w2.2 z1.2 z1.2 hde.2
      rcases z1 with ⟨t, s⟩; rcases w1 with ⟨tw1, sw1⟩; rcases w2 with ⟨tw2, sw2⟩
      cases t <;> cases s <;> cases tw1 <;> cases sw1 <;> cases tw2 <;> cases sw2
      all_goals simp at hfst hsnd hne' ⊢
  · refine ⟨(q (!z1.1, z1.2), q (!z1.1, !z1.2)), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact ((hnear (!z1.1, z1.2) _).mpr (Or.inr rfl)).2
    · exact (hmem _).mpr ⟨_, rfl⟩
    · exact (hmem _).mpr ⟨_, rfl⟩
    · intro h
      have hf1 := congrArg Prod.fst (hinj (congrArg Prod.fst h))
      cases z1.1 <;> simp at hf1
    · rw [hdiff_coord, hdiff_coord]
      cases z1.1 <;> cases z1.2 <;> simp
    · rintro ⟨x, y⟩ ⟨_, hx, hy, hne, hvxy⟩
      obtain ⟨w1, rfl⟩ := (hmem x).mp hx
      obtain ⟨w2, rfl⟩ := (hmem y).mp hy
      have hde := hdiff_eq w1 w2 z1 (z1.1, !z1.2) hvxy
      have hne' : w1 ≠ z1 ∨ w2 ≠ (z1.1, !z1.2) := by
        by_contra hc; push Not at hc
        exact hne (by rw [hc.1, hc.2])
      have hfst := bool_sub_eq_cases w1.1 w2.1 z1.1 z1.1 hde.1
      have hsnd := bool_sub_eq_cases w1.2 w2.2 z1.2 (!z1.2) hde.2
      rcases z1 with ⟨t, s⟩; rcases w1 with ⟨tw1, sw1⟩; rcases w2 with ⟨tw2, sw2⟩
      cases t <;> cases s <;> cases tw1 <;> cases sw1 <;> cases tw2 <;> cases sw2
      all_goals simp at hfst hsnd hne' ⊢

lemma facet_four_verts_of_opp (hv : HasVertices v)
    (hpara : ∀ f, Facet v f → ∃ a b c d,
      f = {a, b, c, d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a + v c = v b + v d)
    {f : Finset (Fin n)} (hf : Facet v f)
    {a1 b1 a2 b2 : Fin n}
    (he1 : Edge v a1 b1) (ha1 : a1 ∈ f) (hb1 : b1 ∈ f)
    (he2 : Edge v a2 b2) (ha2 : a2 ∈ f) (hb2 : b2 ∈ f)
    (hne : (a2, b2) ≠ (a1, b1)) (hvec : v b2 - v a2 = v b1 - v a1) :
    f = {a1, b1, a2, b2} ∧ (∀ t : ℝ, v a2 - v a1 ≠ t • (v b1 - v a1)) := by
  obtain ⟨a, b, c, d, hset, hab, hbc, hcd, hda, hsum⟩ := hpara f hf
  have hp := facet_para_props hv hf hset hab hbc hcd hda hsum
  have hq := quadMap_props hv hf hset hab hbc hcd hda hsum
  set q := quadMap a b c d
  obtain ⟨hinj, hmem, hnear, hvecq⟩ := hq
  have hdiff_coord : ∀ z1 z2 : Bool × Bool,
      v (q z2) - v (q z1) =
        ((if z2.1 then (1 : ℝ) else 0) - (if z1.1 then 1 else 0)) • (v b - v a) +
        ((if z2.2 then (1 : ℝ) else 0) - (if z1.2 then 1 else 0)) • (v d - v a) := by
    rintro ⟨t1, s1⟩ ⟨t2, s2⟩
    rw [hvecq t2 s2, hvecq t1 s1]
    cases t1 <;> cases t2 <;> cases s1 <;> cases s2 <;> simp <;> abel
  obtain ⟨z1, rfl⟩ := (hmem a1).mp ha1
  obtain ⟨z2, rfl⟩ := (hmem b1).mp hb1
  obtain ⟨w1, rfl⟩ := (hmem a2).mp ha2
  obtain ⟨w2, rfl⟩ := (hmem b2).mp hb2
  have hz_adj := (hnear z1 (q z2)).mp ⟨hb1, he1⟩
  have h1 : z2 = (!z1.1, z1.2) ∨ z2 = (z1.1, !z1.2) := by
    rcases hz_adj with h | h
    · exact Or.inl (hinj h)
    · exact Or.inr (hinj h)
  have hdiff_eq :
      ((if w2.1 then (1 : ℝ) else 0) - (if w1.1 then 1 else 0) =
       (if z2.1 then (1 : ℝ) else 0) - (if z1.1 then 1 else 0)) ∧
      ((if w2.2 then (1 : ℝ) else 0) - (if w1.2 then 1 else 0) =
       (if z2.2 then (1 : ℝ) else 0) - (if z1.2 then 1 else 0)) := by
    rw [hdiff_coord w1 w2, hdiff_coord z1 z2] at hvec
    have h0 : (((if w2.1 then (1 : ℝ) else 0) - (if w1.1 then 1 else 0)) -
               ((if z2.1 then (1 : ℝ) else 0) - (if z1.1 then 1 else 0))) • (v b - v a) +
              (((if w2.2 then (1 : ℝ) else 0) - (if w1.2 then 1 else 0)) -
               ((if z2.2 then (1 : ℝ) else 0) - (if z1.2 then 1 else 0))) • (v d - v a) = 0 := by
      linear_combination (norm := module) hvec
    have hli := lin_indep_of_not_parallel (edge_vec_ne_zero hv hab) hp.2.2.1 h0
    exact ⟨sub_eq_zero.mp hli.1, sub_eq_zero.mp hli.2⟩
  have hne' : w1 ≠ z1 ∨ w2 ≠ z2 := by
    by_contra hc; push Not at hc; exact hne (by rw [hc.1, hc.2])
  have hfst := bool_sub_eq_cases w1.1 w2.1 z1.1 z2.1 hdiff_eq.1
  have hsnd := bool_sub_eq_cases w1.2 w2.2 z1.2 z2.2 hdiff_eq.2
  have hw_eq : (z2 = (!z1.1, z1.2) ∧ w1 = (z1.1, !z1.2) ∧ w2 = (!z1.1, !z1.2)) ∨
               (z2 = (z1.1, !z1.2) ∧ w1 = (!z1.1, z1.2) ∧ w2 = (!z1.1, !z1.2)) := by
    rcases h1 with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      rcases z1 with ⟨t, s⟩; rcases w1 with ⟨tw1, sw1⟩; rcases w2 with ⟨tw2, sw2⟩
      cases t <;> cases s <;> cases tw1 <;> cases sw1 <;> cases tw2 <;> cases sw2
      all_goals simp at hfst hsnd hne' ⊢
    · right; refine ⟨rfl, ?_⟩
      rcases z1 with ⟨t, s⟩; rcases w1 with ⟨tw1, sw1⟩; rcases w2 with ⟨tw2, sw2⟩
      cases t <;> cases s <;> cases tw1 <;> cases sw1 <;> cases tw2 <;> cases sw2
      all_goals simp at hfst hsnd hne' ⊢
  constructor
  · ext x
    rw [hmem x]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hw_eq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    all_goals
      constructor
      · rintro ⟨⟨tx, sx⟩, rfl⟩
        rcases z1 with ⟨t, s⟩
        cases t <;> cases s <;> cases tx <;> cases sx <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  · intro t ht
    rw [hdiff_coord z1 w1, hdiff_coord z1 z2] at ht
    rcases hw_eq with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · rcases z1 with ⟨tz, sz⟩
      cases tz <;> cases sz <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, sub_zero, zero_sub, sub_self, one_smul, zero_smul, add_zero,
        zero_add, neg_smul, smul_neg] at ht
      · exact hp.2.2.1 t ht
      · exact hp.2.2.1 (-t) (by rw [neg_smul]; linear_combination (norm := module) ht.symm)
      · exact hp.2.2.1 (-t) (by rw [neg_smul]; linear_combination (norm := module) ht)
      · exact hp.2.2.1 t (by linear_combination (norm := module) ht.symm)
    · rcases z1 with ⟨tz, sz⟩
      cases tz <;> cases sz <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true, sub_zero, zero_sub, sub_self, one_smul, zero_smul, add_zero,
        zero_add, neg_smul, smul_neg] at ht
      · have h0 : (-1 : ℝ) • (v b - v a) + t • (v d - v a) = 0 := by
          linear_combination (norm := module) ht.symm
        have := (lin_indep_of_not_parallel (edge_vec_ne_zero hv hab) hp.2.2.1 h0).1
        norm_num at this
      · have h0 : (-1 : ℝ) • (v b - v a) + (-t) • (v d - v a) = 0 := by
          linear_combination (norm := module) ht.symm
        have := (lin_indep_of_not_parallel (edge_vec_ne_zero hv hab) hp.2.2.1 h0).1
        norm_num at this
      · have h0 : (1 : ℝ) • (v b - v a) + t • (v d - v a) = 0 := by
          linear_combination (norm := module) ht.symm
        have := (lin_indep_of_not_parallel (edge_vec_ne_zero hv hab) hp.2.2.1 h0).1
        norm_num at this
      · have h0 : (1 : ℝ) • (v b - v a) + (-t) • (v d - v a) = 0 := by
          linear_combination (norm := module) ht.symm
        have := (lin_indep_of_not_parallel (edge_vec_ne_zero hv hab) hp.2.2.1 h0).1
        norm_num at this

lemma facet_eq_of_three (hv : HasVertices v)
    {f1 f2 : Finset (Fin n)} (hf1 : Facet v f1) (hf2 : Facet v f2)
    {a b c : Fin n} (ha1 : a ∈ f1) (hb1 : b ∈ f1) (hc1 : c ∈ f1)
    (ha2 : a ∈ f2) (hb2 : b ∈ f2) (hc2 : c ∈ f2)
    (hab : v b - v a ≠ 0) (hnp : ∀ t : ℝ, v c - v a ≠ t • (v b - v a)) :
    f1 = f2 := by
  obtain ⟨u1, M1, hu1, h1⟩ := hf1.1
  obtain ⟨u2, M2, hu2, h2⟩ := hf2.1
  have o11 : inner ℝ u1 (v b - v a) = 0 := by
    rw [inner_sub_right, (h1 b).2.mp hb1, (h1 a).2.mp ha1, sub_self]
  have o12 : inner ℝ u1 (v c - v a) = 0 := by
    rw [inner_sub_right, (h1 c).2.mp hc1, (h1 a).2.mp ha1, sub_self]
  have o21 : inner ℝ u2 (v b - v a) = 0 := by
    rw [inner_sub_right, (h2 b).2.mp hb2, (h2 a).2.mp ha2, sub_self]
  have o22 : inner ℝ u2 (v c - v a) = 0 := by
    rw [inner_sub_right, (h2 c).2.mp hc2, (h2 a).2.mp ha2, sub_self]
  obtain ⟨c1, hc1'⟩ := ortho_to_two_eq_smul_cross hab hnp o11 o12
  obtain ⟨c2, hc2'⟩ := ortho_to_two_eq_smul_cross hab hnp o21 o22
  have hc10 : c1 ≠ 0 := fun h => hu1 (by rw [hc1', h, zero_smul])
  have hc20 : c2 ≠ 0 := fun h => hu2 (by rw [hc2', h, zero_smul])
  have hrel : u2 = (c2 / c1) • u1 := by
    rw [hc1', hc2', smul_smul, div_mul_cancel₀ _ hc10]
  have hpos : 0 < c2 / c1 := by
    rcases lt_or_gt_of_ne (div_ne_zero hc20 hc10) with hneg | hpos
    · exfalso
      obtain ⟨i, j, hij⟩ := not_const_inner hv hu1
      have hconst (k : Fin n) : inner ℝ u1 (v k) = M1 := by
        have l1 : inner ℝ u1 (v k) ≤ M1 := (h1 k).1
        have l2 : inner ℝ u2 (v k - v a) ≤ 0 := by
          rw [inner_sub_right, (h2 a).2.mp ha2]; linarith [(h2 k).1]
        rw [hrel, real_inner_smul_left, inner_sub_right, (h1 a).2.mp ha1] at l2
        nlinarith
      exact hij ((hconst i).trans (hconst j).symm)
    · exact hpos
  rw [eq_faceOf_of_face ⟨a, ha1⟩ h1, eq_faceOf_of_face ⟨a, ha2⟩ h2, hrel, faceOf_smul_pos hpos]

/-! ### Section 3: The Hinge Lemma (Exactly Two Facets per Edge) -/

lemma two_facets_of_edge (hn : 5 ≤ n) (hv : HasVertices v)
    (hpara : ∀ f, Facet v f → ∃ a b c d,
      f = {a, b, c, d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a + v c = v b + v d)
    {a b : Fin n} (he : Edge v a b) :
    ∃ f1 f2 : Finset (Fin n),
      Facet v f1 ∧ Facet v f2 ∧ f1 ≠ f2 ∧
      a ∈ f1 ∧ b ∈ f1 ∧ a ∈ f2 ∧ b ∈ f2 ∧
      ∀ f, Facet v f → a ∈ f → b ∈ f → f = f1 ∨ f = f2 := by
  classical
  obtain ⟨u0, M0, hu0, h0⟩ := he.2
  have ha0 : inner ℝ u0 (v a) = M0 := (h0 a).2.mp (by simp)
  have hb0 : inner ℝ u0 (v b) = M0 := (h0 b).2.mp (by simp)
  let e : Space := v b - v a
  have he0 : e ≠ 0 := edge_vec_ne_zero hv he
  have hu0e : inner ℝ u0 (v b - v a) = 0 := by
    rw [inner_sub_right, hb0, ha0, sub_self]
  have heu : inner ℝ e u0 = 0 := by
    rw [real_inner_comm]; exact hu0e
  let w : Space := cross e u0
  have hw0 : w ≠ 0 := cross_ne_zero_of_ortho he0 hu0 heu
  have hwe : inner ℝ w (v b - v a) = 0 := by rw [real_inner_comm]; exact inner_cross_left e u0
  have hwu : inner ℝ w u0 = 0 := by rw [real_inner_comm]; exact inner_cross_right e u0
  let S : Finset (Fin n) := Finset.univ.filter (fun k => k ≠ a ∧ k ≠ b)
  have hS : S.Nonempty := by
    have hcard : ((Finset.univ.erase a).erase b).card ≥ 3 := by
      have h1 : (Finset.univ : Finset (Fin n)).card = n := Finset.card_fin n
      have h2 : (Finset.univ.erase a).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), h1]
      have h3 : ((Finset.univ.erase a).erase b).card = n - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨he.1.symm, Finset.mem_univ b⟩), h2]
        omega
      omega
    have hsub : (Finset.univ.erase a).erase b ⊆ S := by
      intro k hk
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.2, hk.1⟩
    exact Finset.Nonempty.mono hsub (Finset.card_pos.mp (by omega))
  have hx_neg : ∀ k ∈ S, inner ℝ u0 (v k - v a) < 0 := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    rw [inner_sub_right, ha0]
    have hlt := lt_of_le_of_ne (h0 k).1 (fun eq => by
      have := (h0 k).2.mpr eq; simp [hk'.1, hk'.2] at this)
    linarith
  let slope (k : Fin n) : ℝ := inner ℝ w (v k - v a) / (- inner ℝ u0 (v k - v a))
  obtain ⟨kmax, hkmax, hmax⟩ := Finset.exists_max_image S slope hS
  obtain ⟨kmin, hkmin, hmin⟩ := Finset.exists_min_image S slope hS
  let uPlus : Space := slope kmax • u0 + w
  let uMinus : Space := (-slope kmin) • u0 - w
  have huPlus_ne : uPlus ≠ 0 := by
    intro h
    have := congrArg (fun x => inner ℝ w x) h
    simp only [uPlus, inner_add_right, real_inner_smul_right, hwu, mul_zero, zero_add,
      inner_zero_right] at this
    exact hw0 (inner_self_eq_zero.mp this)
  have huMinus_ne : uMinus ≠ 0 := by
    intro h
    have := congrArg (fun x => inner ℝ w x) h
    simp only [uMinus, inner_sub_right, real_inner_smul_right, hwu, mul_zero, zero_sub,
      neg_eq_zero, inner_zero_right] at this
    exact hw0 (inner_self_eq_zero.mp this)
  have hPlus_le : ∀ k : Fin n, inner ℝ uPlus (v k - v a) ≤ 0 := by
    intro k
    by_cases hka : k = a
    · rw [hka, sub_self, inner_zero_right]
    · by_cases hkb : k = b
      · rw [hkb]
        simp only [uPlus, inner_add_left, real_inner_smul_left, hu0e, hwe]
        norm_num
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka, hkb⟩
        have hpos : 0 < - inner ℝ u0 (v k - v a) := by linarith [hx_neg k hkS]
        have hsl : slope k ≤ slope kmax := hmax k hkS
        have hmul := (div_le_iff₀ hpos).mp hsl
        simp only [uPlus, inner_add_left, real_inner_smul_left]
        linarith
  have hMinus_le : ∀ k : Fin n, inner ℝ uMinus (v k - v a) ≤ 0 := by
    intro k
    by_cases hka : k = a
    · rw [hka, sub_self, inner_zero_right]
    · by_cases hkb : k = b
      · rw [hkb]
        simp only [uMinus, inner_sub_left, real_inner_smul_left, hu0e, hwe]
        norm_num
      · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka, hkb⟩
        have hpos : 0 < - inner ℝ u0 (v k - v a) := by linarith [hx_neg k hkS]
        have hsl : slope kmin ≤ slope k := hmin k hkS
        have hmul := (le_div_iff₀ hpos).mp hsl
        simp only [uMinus, inner_sub_left, real_inner_smul_left]
        linarith
  have hPlus_kmax : inner ℝ uPlus (v kmax - v a) = 0 := by
    have hne0 : inner ℝ u0 (v kmax - v a) ≠ 0 := (hx_neg kmax hkmax).ne
    simp only [uPlus, inner_add_left, real_inner_smul_left, slope]
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hne0]; ring
  have hMinus_kmin : inner ℝ uMinus (v kmin - v a) = 0 := by
    have hne0 : inner ℝ u0 (v kmin - v a) ≠ 0 := (hx_neg kmin hkmin).ne
    simp only [uMinus, inner_sub_left, real_inner_smul_left, slope]
    rw [div_neg, neg_neg, div_mul_cancel₀ _ hne0]; ring
  have hPlus_ab : inner ℝ uPlus (v b - v a) = 0 := by
    simp only [uPlus, inner_add_left, real_inner_smul_left, hu0e, hwe]; ring
  have hMinus_ab : inner ℝ uMinus (v b - v a) = 0 := by
    simp only [uMinus, inner_sub_left, real_inner_smul_left, hu0e, hwe]; ring
  let f1 := faceOf v uPlus
  let f2 := faceOf v uMinus
  have mem_of_zero {u : Space} (hle : ∀ k, inner ℝ u (v k - v a) ≤ 0) {k : Fin n}
      (hk : inner ℝ u (v k - v a) = 0) : k ∈ faceOf v u := by
    simp only [faceOf, Finset.mem_filter, Finset.mem_univ, true_and]
    intro j
    have h1 := hle j
    rw [inner_sub_right] at h1 hk
    linarith
  have ha1 : a ∈ f1 := mem_of_zero hPlus_le (by simp)
  have hb1 : b ∈ f1 := mem_of_zero hPlus_le hPlus_ab
  have hk1 : kmax ∈ f1 := mem_of_zero hPlus_le hPlus_kmax
  have ha2 : a ∈ f2 := mem_of_zero hMinus_le (by simp)
  have hb2 : b ∈ f2 := mem_of_zero hMinus_le hMinus_ab
  have hk2 : kmin ∈ f2 := mem_of_zero hMinus_le hMinus_kmin
  have hnp_S (k : Fin n) (hk : k ∈ S) : ∀ t : ℝ, v k - v a ≠ t • (v b - v a) := by
    intro t ht
    have h1 := congrArg (fun x => inner ℝ u0 x) ht
    rw [real_inner_smul_right, hu0e, mul_zero] at h1
    linarith [hx_neg k hk]
  have hf1 : Facet v f1 :=
    facet_of_face_noncollinear (face_faceOf (by omega) huPlus_ne) ha1 hb1 hk1 he0 (hnp_S kmax hkmax)
  have hf2 : Facet v f2 :=
    facet_of_face_noncollinear (face_faceOf (by omega) huMinus_ne) ha2 hb2 hk2 he0 (hnp_S kmin hkmin)
  have hsl_lt : slope kmin < slope kmax := by
    have hle : slope kmin ≤ slope kmax := hmax kmin hkmin
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      obtain ⟨i, j, hij⟩ := not_const_inner hv huPlus_ne
      have hzero : ∀ k : Fin n, inner ℝ uPlus (v k - v a) = 0 := by
        intro k
        by_cases hka : k = a
        · rw [hka, sub_self, inner_zero_right]
        · by_cases hkb : k = b
          · rw [hkb]; exact hPlus_ab
          · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hka, hkb⟩
            have hsl_eq : slope k = slope kmax :=
              le_antisymm (hmax k hkS) (heq ▸ hmin k hkS)
            have hne0 : inner ℝ u0 (v k - v a) ≠ 0 := (hx_neg k hkS).ne
            simp only [uPlus, inner_add_left, real_inner_smul_left, ← hsl_eq, slope]
            rw [div_neg, neg_mul, div_mul_cancel₀ _ hne0]; ring
      have hi := hzero i
      have hj := hzero j
      rw [inner_sub_right] at hi hj
      exact hij (by linarith)
  have hne_f : f1 ≠ f2 := by
    intro h
    have hkmin_in : kmin ∈ f1 := h ▸ hk2
    have hge : inner ℝ uPlus (v a) ≤ inner ℝ uPlus (v kmin) :=
      (Finset.mem_filter.mp hkmin_in).2 a
    have hpos : 0 < - inner ℝ u0 (v kmin - v a) := by linarith [hx_neg kmin hkmin]
    have hval : inner ℝ uPlus (v kmin - v a) =
        (- inner ℝ u0 (v kmin - v a)) * (slope kmin - slope kmax) := by
      simp only [uPlus, inner_add_left, real_inner_smul_left]
      have h1 : (- inner ℝ u0 (v kmin - v a)) * slope kmin = inner ℝ w (v kmin - v a) := by
        dsimp [slope]; exact mul_div_cancel₀ _ hpos.ne'
      linarith
    rw [inner_sub_right] at hval
    nlinarith
  refine ⟨f1, f2, hf1, hf2, hne_f, ha1, hb1, ha2, hb2, ?_⟩
  intro f hf haf hbf
  obtain ⟨u, M, hu, hspec⟩ := hf.1
  have hua : inner ℝ u (v a) = M := (hspec a).2.mp haf
  have hub : inner ℝ u (v b) = M := (hspec b).2.mp hbf
  have hue : inner ℝ e u = 0 := by
    rw [real_inner_comm, inner_sub_right, hub, hua, sub_self]
  have hdecomp := ortho_basis_decomp he0 hu0 heu (d := u)
  rw [hue, zero_div, zero_smul, zero_add] at hdecomp
  set lam := inner ℝ u0 u / inner ℝ u0 u0
  set mu := inner ℝ w u / (inner ℝ e e * inner ℝ u0 u0)
  have hu_eq : u = lam • u0 + mu • w := hdecomp
  have h_le_all : ∀ k : Fin n, inner ℝ u (v k - v a) ≤ 0 := by
    intro k; rw [inner_sub_right, hua]; linarith [(hspec k).1]
  have hex_S : ∃ k ∈ S, k ∈ f := by
    obtain ⟨a', b', c', d', hset, hab', hbc', hcd', hda', hsum'⟩ := hpara f hf
    have hp := facet_para_props hv hf hset hab' hbc' hcd' hda' hsum'
    have hcard : f.card = 4 := by
      rw [hset]
      simp [hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2.1, hp.1.2.2.2.2.2]
    have hsub : ¬ (f ⊆ {a, b}) := by
      intro hsub
      have := Finset.card_le_card hsub
      have h2 : ({a, b} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨k, hkf, hkab⟩ := Finset.not_subset.mp hsub
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hkab
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkab.1, hkab.2⟩, hkf⟩
  obtain ⟨k0, hk0S, hk0f⟩ := hex_S
  have hk0_eq : inner ℝ u (v k0 - v a) = 0 := by
    rw [inner_sub_right, (hspec k0).2.mp hk0f, hua, sub_self]
  rcases lt_trichotomy mu 0 with hmu_neg | hmu_zero | hmu_pos
  · right
    have h_ratio_le : ∀ k ∈ S, lam / mu ≤ slope k := by
      intro k hk
      have hle := h_le_all k
      rw [hu_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hle
      have hpos : 0 < - inner ℝ u0 (v k - v a) := by linarith [hx_neg k hk]
      rw [le_div_iff₀ hpos]
      have hmul : mu * ((lam / mu) * (-inner ℝ u0 (v k - v a))) =
          -(lam * inner ℝ u0 (v k - v a)) := by
        field_simp [hmu_neg.ne]
      nlinarith
    have h_ratio_eq : lam / mu = slope k0 := by
      rw [hu_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hk0_eq
      have hpos : 0 < - inner ℝ u0 (v k0 - v a) := by linarith [hx_neg k0 hk0S]
      dsimp [slope]
      rw [eq_div_iff hpos.ne']
      have hmul : mu * ((lam / mu) * (-inner ℝ u0 (v k0 - v a))) =
          -(lam * inner ℝ u0 (v k0 - v a)) := by
        field_simp [hmu_neg.ne]
      nlinarith
    have h_eq_min : lam / mu = slope kmin :=
      le_antisymm (h_ratio_le kmin hkmin) (h_ratio_eq ▸ hmin k0 hk0S)
    have hu_rel : u = (-mu) • uMinus := by
      have hlam : lam = (-mu) * (-slope kmin) := by
        have h1 : mu * (lam / mu) = mu * slope kmin := congrArg (fun x => mu * x) h_eq_min
        have h2 : mu * (lam / mu) = lam := mul_div_cancel₀ _ hmu_neg.ne
        linarith
      rw [hu_eq, hlam]
      dsimp [uMinus]
      module
    rw [eq_faceOf_of_face ⟨a, haf⟩ hspec, hu_rel, faceOf_smul_pos (by linarith)]
  · exfalso
    rw [hmu_zero, zero_smul, add_zero] at hu_eq
    have hlam0 : lam ≠ 0 := fun h => hu (by rw [hu_eq, h, zero_smul])
    rw [hu_eq, real_inner_smul_left] at hk0_eq
    rcases mul_eq_zero.mp hk0_eq with h | h
    · exact hlam0 h
    · linarith [hx_neg k0 hk0S]
  · left
    have h_ratio_ge : ∀ k ∈ S, slope k ≤ lam / mu := by
      intro k hk
      have hle := h_le_all k
      rw [hu_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hle
      have hpos : 0 < - inner ℝ u0 (v k - v a) := by linarith [hx_neg k hk]
      rw [div_le_iff₀ hpos]
      have hmul : mu * ((lam / mu) * (-inner ℝ u0 (v k - v a))) =
          - (lam * inner ℝ u0 (v k - v a)) := by
        field_simp [hmu_pos.ne']
      nlinarith
    have h_ratio_eq : lam / mu = slope k0 := by
      rw [hu_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left] at hk0_eq
      have hpos : 0 < - inner ℝ u0 (v k0 - v a) := by linarith [hx_neg k0 hk0S]
      dsimp [slope]
      rw [eq_div_iff hpos.ne']
      have hmul : mu * ((lam / mu) * (-inner ℝ u0 (v k0 - v a))) =
          - (lam * inner ℝ u0 (v k0 - v a)) := by
        field_simp [hmu_pos.ne']
      nlinarith
    have h_eq_max : lam / mu = slope kmax :=
      le_antisymm (h_ratio_eq ▸ hmax k0 hk0S) (h_ratio_ge kmax hkmax)
    have hu_rel : u = mu • uPlus := by
      have hlam : lam = mu * slope kmax := by
        have h1 : mu * (lam / mu) = mu * slope kmax := congrArg (fun x => mu * x) h_eq_max
        have h2 : mu * (lam / mu) = lam := mul_div_cancel₀ _ hmu_pos.ne'
        linarith
      rw [hu_eq, hlam]
      dsimp [uPlus]
      module
    rw [eq_faceOf_of_face ⟨a, haf⟩ hspec, hu_rel, faceOf_smul_pos hmu_pos]

lemma exists_other_facet_of_edge (hn : 5 ≤ n) (hv : HasVertices v)
    (hpara : ∀ f, Facet v f → ∃ a b c d,
      f = {a, b, c, d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a + v c = v b + v d)
    {f : Finset (Fin n)} (hf : Facet v f) {a b : Fin n}
    (he : Edge v a b) (ha : a ∈ f) (hb : b ∈ f) :
    ∃! f' : Finset (Fin n), Facet v f' ∧ f' ≠ f ∧ a ∈ f' ∧ b ∈ f' := by
  obtain ⟨f1, f2, hf1, hf2, hne, ha1, hb1, ha2, hb2, hunique⟩ := two_facets_of_edge hn hv hpara he
  rcases hunique f hf ha hb with rfl | rfl
  · refine ⟨f2, ⟨hf2, hne.symm, ha2, hb2⟩, fun f' ⟨hf', hnef', ha', hb'⟩ => ?_⟩
    rcases hunique f' hf' ha' hb' with h | h
    · exact absurd h hnef'
    · exact h
  · refine ⟨f1, ⟨hf1, hne, ha1, hb1⟩, fun f' ⟨hf', hnef', ha', hb'⟩ => ?_⟩
    rcases hunique f' hf' ha' hb' with h | h
    · exact h
    · exact absurd h hnef'

/-! ### Section 4: The Belt Theorem and Corollaries -/

lemma exists_period_of_inj {α : Type*} [Fintype α] {f : α → α} (hf : Function.Injective f)
    (x : α) : ∃ L : ℕ, 0 < L ∧ f^[L] x = x := by
  have hlt : Fintype.card α < Fintype.card (Fin (Fintype.card α + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card α + 1) => f^[k.val] x) hlt
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hval with h | h
  · refine ⟨j.val - i.val, by omega, ?_⟩
    apply hf.iterate i.val
    rw [← Function.iterate_add_apply, show i.val + (j.val - i.val) = j.val by omega]
    exact heq.symm
  · refine ⟨i.val - j.val, by omega, ?_⟩
    apply hf.iterate j.val
    rw [← Function.iterate_add_apply, show j.val + (i.val - j.val) = i.val by omega]
    exact heq

lemma exists_sign_change_cyclic {L : ℕ} (hL : 0 < L) (σ : Fin L → ℝ)
    (hpos : ∃ k1, 0 ≤ σ k1) (hneg : ∃ k2, σ k2 ≤ 0) :
    ∃ k : Fin L, 0 ≤ σ k ∧ σ ⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩ ≤ 0 := by
  let succ : Fin L → Fin L := fun k => ⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩
  by_contra h
  push Not at h
  obtain ⟨k1, hk1⟩ := hpos
  obtain ⟨k2, hk2⟩ := hneg
  have hiter : ∀ m : ℕ, 0 < m → 0 < σ (succ^[m] k1) := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    induction m' with
    | zero => exact h k1 hk1
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact h _ (ih (Nat.succ_pos d)).le
  have hval : ∀ m : ℕ, (succ^[m] k1).val = (k1.val + m) % L := by
    intro m
    induction m with
    | zero => simp [Nat.mod_eq_of_lt k1.isLt]
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [succ]
      rw [ih, Nat.mod_add_mod, add_assoc]
  let m : ℕ := L + k2.val - k1.val
  have hm_pos : 0 < m := by have := k1.isLt; omega
  have hmod : (k1.val + m) % L = k2.val := by
    have h1 : k1.val + m = L + k2.val := by have := k1.isLt; omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt k2.isLt]
  have heq : succ^[m] k1 = k2 := Fin.ext ((hval m).trans hmod)
  have hgt : 0 < σ k2 := heq ▸ hiter m hm_pos
  linarith

def OppStep (v : Fin n → Space) (e1 e2 : Fin n × Fin n) : Prop :=
  ∃ f : Finset (Fin n), Facet v f ∧
    Edge v e1.1 e1.2 ∧ e1.1 ∈ f ∧ e1.2 ∈ f ∧
    Edge v e2.1 e2.2 ∧ e2.1 ∈ f ∧ e2.2 ∈ f ∧
    e2 ≠ e1 ∧ v e2.2 - v e2.1 = v e1.2 - v e1.1

lemma belt_theorem (hn : 5 ≤ n) (hv : HasVertices v)
    (hpara : ∀ f, Facet v f → ∃ a b c d,
      f = {a, b, c, d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a + v c = v b + v d)
    {a0 b0 : Fin n} (he0 : Edge v a0 b0) :
    let g := v b0 - v a0
    ∃ (L : ℕ) (_ : 0 < L) (f : Fin L → Finset (Fin n)) (e : Fin L → Fin n × Fin n),
      (∀ k, Facet v (f k)) ∧
      (∀ k, Edge v (e k).1 (e k).2) ∧
      (∀ k, (e k).1 ∈ f k ∧ (e k).2 ∈ f k) ∧
      (∀ k, v (e k).2 - v (e k).1 = g) ∧
      (∀ k, f k = {(e k).1, (e k).2,
        (e ⟨(k.val + 1) % L, Nat.mod_lt _ ‹0 < L›⟩).1,
        (e ⟨(k.val + 1) % L, Nat.mod_lt _ ‹0 < L›⟩).2}) ∧
      (∀ k, Relation.ReflTransGen (OppStep v) (a0, b0) (e k)) ∧
      (∀ w : Space, w ≠ 0 → inner ℝ w g = 0 →
        ∃ k : Fin L,
          faceOf v w = f k ∨
          faceOf v w = {(e k).1, (e k).2}) := by
  classical
  set g := v b0 - v a0
  have hg : g ≠ 0 := edge_vec_ne_zero hv he0
  let State := { p : Finset (Fin n) × (Fin n × Fin n) //
    Facet v p.1 ∧ Edge v p.2.1 p.2.2 ∧ p.2.1 ∈ p.1 ∧ p.2.2 ∈ p.1 ∧ v p.2.2 - v p.2.1 = g }
  let across : State → State := fun s =>
    let hex := opp_edge_in_facet hv hpara s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
    let p := Classical.choose hex
    have hp := (Classical.choose_spec hex).1
    ⟨(s.1.1, p), s.2.1, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.trans s.2.2.2.2.2⟩
  have hacross_ne : ∀ s : State, (across s).1.2 ≠ s.1.2 := fun s =>
    (Classical.choose_spec (opp_edge_in_facet hv hpara s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1)).1.2.2.2.1
  have hacross_inv : ∀ s : State, across (across s) = s := by
    intro s
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have hex := opp_edge_in_facet hv hpara (across s).2.1 (across s).2.2.1
      (across s).2.2.2.1 (across s).2.2.2.2.1
    have huniq := (Classical.choose_spec hex).2
    have hspec : Edge v s.1.2.1 s.1.2.2 ∧ s.1.2.1 ∈ (across s).1.1 ∧ s.1.2.2 ∈ (across s).1.1 ∧
        s.1.2 ≠ (across s).1.2 ∧ v s.1.2.2 - v s.1.2.1 = v (across s).1.2.2 - v (across s).1.2.1 :=
      ⟨s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, (hacross_ne s).symm,
        s.2.2.2.2.2.trans (across s).2.2.2.2.2.symm⟩
    exact (huniq s.1.2 hspec).symm
  let hinge : State → State := fun s =>
    let hex := exists_other_facet_of_edge hn hv hpara s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1
    let f' := Classical.choose hex
    have hf' := (Classical.choose_spec hex).1
    ⟨(f', s.1.2), hf'.1, s.2.2.1, hf'.2.2.1, hf'.2.2.2, s.2.2.2.2.2⟩
  have hhinge_ne : ∀ s : State, (hinge s).1.1 ≠ s.1.1 := fun s =>
    (Classical.choose_spec (exists_other_facet_of_edge hn hv hpara s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1)).1.2.1
  have hhinge_inv : ∀ s : State, hinge (hinge s) = s := by
    intro s
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    have hex := exists_other_facet_of_edge hn hv hpara (hinge s).2.1 (hinge s).2.2.1
      (hinge s).2.2.2.1 (hinge s).2.2.2.2.1
    have huniq := (Classical.choose_spec hex).2
    exact (huniq s.1.1 ⟨s.2.1, (hhinge_ne s).symm, s.2.2.2.1, s.2.2.2.2.1⟩).symm
  let step : State → State := fun s => hinge (across s)
  have hstep_inj : Function.Injective step := by
    intro s1 s2 h
    have h1 := congrArg hinge h
    rw [hhinge_inv, hhinge_inv] at h1
    have h2 := congrArg across h1
    rw [hacross_inv, hacross_inv] at h2
    exact h2
  obtain ⟨f0, _, hf0, _, _, ha0f, hb0f, _, _, _⟩ := two_facets_of_edge hn hv hpara he0
  let s0 : State := ⟨(f0, (a0, b0)), hf0, he0, ha0f, hb0f, rfl⟩
  obtain ⟨L, hL, hper⟩ := exists_period_of_inj hstep_inj s0
  let st : Fin L → State := fun k => step^[k.val] s0
  let succ : Fin L → Fin L := fun k => ⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩
  have hst_succ : ∀ k : Fin L, st (succ k) = step (st k) := by
    intro k
    dsimp only [st, succ]
    by_cases hlt : k.val + 1 < L
    · rw [Nat.mod_eq_of_lt hlt, Function.iterate_succ_apply']
    · have heq : k.val + 1 = L := by have := k.isLt; omega
      rw [heq, Nat.mod_self, Function.iterate_zero_apply]
      have h1 : step (step^[k.val] s0) = step^[k.val + 1] s0 :=
        (Function.iterate_succ_apply' step k.val s0).symm
      rw [h1, heq, hper]
  let f : Fin L → Finset (Fin n) := fun k => (st k).1.1
  let e : Fin L → Fin n × Fin n := fun k => (st k).1.2
  have he_succ_eq : ∀ k : Fin L, e (succ k) = (across (st k)).1.2 := by
    intro k; dsimp only [e]; rw [hst_succ]
  have hf_succ_ne : ∀ k : Fin L, f (succ k) ≠ f k := by
    intro k; dsimp only [f]; rw [hst_succ]; exact hhinge_ne (across (st k))
  have he_succ_in_fk : ∀ k : Fin L, (e (succ k)).1 ∈ f k ∧ (e (succ k)).2 ∈ f k := by
    intro k; rw [he_succ_eq]; exact ⟨(across (st k)).2.2.2.1, (across (st k)).2.2.2.2.1⟩
  have he_succ_ne : ∀ k : Fin L, e (succ k) ≠ e k := by
    intro k; rw [he_succ_eq]; exact hacross_ne (st k)
  have hf_verts : ∀ k : Fin L,
      f k = {(e k).1, (e k).2, (e (succ k)).1, (e (succ k)).2} ∧
      (∀ t : ℝ, v (e (succ k)).1 - v (e k).1 ≠ t • g) := by
    intro k
    have h4 := facet_four_verts_of_opp hv hpara (st k).2.1 (st k).2.2.1
      (st k).2.2.2.1 (st k).2.2.2.2.1 (st (succ k)).2.2.1
      (he_succ_in_fk k).1 (he_succ_in_fk k).2 (he_succ_ne k)
      ((st (succ k)).2.2.2.2.2.trans (st k).2.2.2.2.2.symm)
    rw [(st k).2.2.2.2.2] at h4
    exact h4
  have hwalk : ∀ k : Fin L, Relation.ReflTransGen (OppStep v) (a0, b0) (e k) := by
    intro ⟨m, hm⟩
    induction m with
    | zero =>
      exact Relation.ReflTransGen.refl
    | succ d ih =>
      have hdm : d < L := by omega
      have hstep_d : Relation.ReflTransGen (OppStep v) (a0, b0) (e ⟨d, hdm⟩) := ih hdm
      have hsucc_eq : succ ⟨d, hdm⟩ = ⟨d + 1, hm⟩ := by
        apply Fin.ext; dsimp only [succ]; exact Nat.mod_eq_of_lt hm
      apply Relation.ReflTransGen.tail hstep_d
      refine ⟨f ⟨d, hdm⟩, (st ⟨d, hdm⟩).2.1, (st ⟨d, hdm⟩).2.2.1,
        (st ⟨d, hdm⟩).2.2.2.1, (st ⟨d, hdm⟩).2.2.2.2.1,
        (st ⟨d + 1, hm⟩).2.2.1, ?_, ?_, ?_, ?_⟩
      · rw [← hsucc_eq]; exact (he_succ_in_fk ⟨d, hdm⟩).1
      · rw [← hsucc_eq]; exact (he_succ_in_fk ⟨d, hdm⟩).2
      · rw [← hsucc_eq]; exact he_succ_ne ⟨d, hdm⟩
      · exact (st ⟨d + 1, hm⟩).2.2.2.2.2.trans (st ⟨d, hdm⟩).2.2.2.2.2.symm
  let u : Fin L → Space := fun k => Classical.choose (st k).2.1.1
  let M : Fin L → ℝ := fun k => Classical.choose (Classical.choose_spec (st k).2.1.1)
  have hu_ne : ∀ k, u k ≠ 0 := fun k => (Classical.choose_spec (Classical.choose_spec (st k).2.1.1)).1
  have hu_spec : ∀ k i, inner ℝ (u k) (v i) ≤ M k ∧ (i ∈ f k ↔ inner ℝ (u k) (v i) = M k) :=
    fun k => (Classical.choose_spec (Classical.choose_spec (st k).2.1.1)).2
  have hu_g : ∀ k, inner ℝ (u k) g = 0 := by
    intro k
    rw [← (st k).2.2.2.2.2, inner_sub_right,
      (hu_spec k _).2.mp (st k).2.2.2.2.1, (hu_spec k _).2.mp (st k).2.2.2.1, sub_self]
  let d : Fin L → Space := fun k => v (e (succ k)).1 - v (e k).1
  have hu_d_zero : ∀ k, inner ℝ (u k) (d k) = 0 := by
    intro k
    rw [inner_sub_right, (hu_spec k _).2.mp (he_succ_in_fk k).1,
      (hu_spec k _).2.mp (st k).2.2.2.1, sub_self]
  have ha_not_in_next : ∀ k, (e k).1 ∉ f (succ k) := by
    intro k hmem
    apply hf_succ_ne k
    apply Eq.symm
    refine facet_eq_of_three hv (st k).2.1 (st (succ k)).2.1
      (he_succ_in_fk k).1 (he_succ_in_fk k).2 (st k).2.2.2.1
      (st (succ k)).2.2.2.1 (st (succ k)).2.2.2.2.1 hmem
      (by rw [(st (succ k)).2.2.2.2.2]; exact hg) ?_
    intro t ht
    rw [(st (succ k)).2.2.2.2.2] at ht
    exact (hf_verts k).2 (-t) (by rw [neg_smul]; linear_combination (norm := abel) ht.symm)
  have ha_next_not_in_prev : ∀ k, (e (succ (succ k))).1 ∉ f k := by
    intro k hmem
    apply hf_succ_ne k
    apply Eq.symm
    refine facet_eq_of_three hv (st k).2.1 (st (succ k)).2.1
      (he_succ_in_fk k).1 (he_succ_in_fk k).2 hmem
      (st (succ k)).2.2.2.1 (st (succ k)).2.2.2.2.1 (he_succ_in_fk (succ k)).1
      (by rw [(st (succ k)).2.2.2.2.2]; exact hg) ?_
    rw [(st (succ k)).2.2.2.2.2]
    exact (hf_verts (succ k)).2
  have hu_next_d_pos : ∀ k, 0 < inner ℝ (u (succ k)) (d k) := by
    intro k
    have hlt : inner ℝ (u (succ k)) (v (e k).1) < M (succ k) :=
      lt_of_le_of_ne (hu_spec (succ k) _).1 fun eq =>
        ha_not_in_next k ((hu_spec (succ k) _).2.mpr eq)
    have heq : inner ℝ (u (succ k)) (v (e (succ k)).1) = M (succ k) :=
      (hu_spec (succ k) _).2.mp (st (succ k)).2.2.2.1
    dsimp only [d]; rw [inner_sub_right]; linarith
  have hu_prev_d_neg : ∀ k, inner ℝ (u k) (d (succ k)) < 0 := by
    intro k
    have hlt : inner ℝ (u k) (v (e (succ (succ k))).1) < M k :=
      lt_of_le_of_ne (hu_spec k _).1 fun eq =>
        ha_next_not_in_prev k ((hu_spec k _).2.mpr eq)
    have heq : inner ℝ (u k) (v (e (succ k)).1) = M k :=
      (hu_spec k _).2.mp (he_succ_in_fk k).1
    dsimp only [d]; rw [inner_sub_right]; linarith
  have hsum_d : ∑ k : Fin L, d k = 0 := by
    have hbij : Function.Bijective succ := by
      refine (Fintype.bijective_iff_injective_and_card succ).mpr ⟨?_, rfl⟩
      intro k1 k2 h
      have h1 : (k1.val + 1) % L = (k2.val + 1) % L := congrArg Fin.val h
      apply Fin.ext
      by_cases c1 : k1.val + 1 < L <;> by_cases c2 : k2.val + 1 < L
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
      · have e2 : k2.val + 1 = L := by have := k2.isLt; omega
        rw [Nat.mod_eq_of_lt c1, e2, Nat.mod_self] at h1; omega
      · have e1 : k1.val + 1 = L := by have := k1.isLt; omega
        rw [e1, Nat.mod_self, Nat.mod_eq_of_lt c2] at h1; omega
      · have e1 : k1.val + 1 = L := by have := k1.isLt; omega
        have e2 : k2.val + 1 = L := by have := k2.isLt; omega
        omega
    let eqv : Fin L ≃ Fin L := Equiv.ofBijective succ hbij
    have hsh : ∑ k : Fin L, v (e (succ k)).1 = ∑ k : Fin L, v (e k).1 :=
      Equiv.sum_comp eqv (fun k => v (e k).1)
    dsimp only [d]
    rw [Finset.sum_sub_distrib, hsh, sub_self]
  let α : Fin L → ℝ := fun k =>
    inner ℝ (cross g (u k)) (d k) / (inner ℝ g g * inner ℝ (u k) (u k))
  have hd_inner_perp : ∀ k (w : Space), inner ℝ w g = 0 →
      inner ℝ w (d k) = α k * inner ℝ w (cross g (u k)) := by
    intro k w hw
    have hgu : inner ℝ g (u k) = 0 := by rw [real_inner_comm]; exact hu_g k
    have hdec := ortho_basis_decomp hg (hu_ne k) hgu (d := d k)
    rw [hu_d_zero k, zero_div, zero_smul, add_zero] at hdec
    have h1 := congrArg (fun x => inner ℝ w x) hdec
    simp only [inner_add_right, real_inner_smul_right, hw, mul_zero, zero_add] at h1
    exact h1
  let Δ : Fin L → ℝ := fun k => inner ℝ (u (succ k)) (cross g (u k))
  have hαΔ : ∀ k, 0 < α k * Δ k := by
    intro k
    have h1 := hd_inner_perp k (u (succ k)) (hu_g (succ k))
    have h2 := hu_next_d_pos k
    linarith
  have hαsuccΔ : ∀ k, 0 < α (succ k) * Δ k := by
    intro k
    have h1 := hd_inner_perp (succ k) (u k) (hu_g k)
    have h2 := hu_prev_d_neg k
    have h3 : inner ℝ (u k) (cross g (u (succ k))) = - Δ k :=
      inner_cross_swap g (u k) (u (succ k))
    rw [h3] at h1
    linarith
  have hα_same_step : ∀ k, 0 < α k * α (succ k) := by
    intro k
    have h1 := hαΔ k
    have h2 := hαsuccΔ k
    have hΔ0 : Δ k ≠ 0 := fun h => by rw [h, mul_zero] at h1; linarith
    have hΔsq : 0 < Δ k ^ 2 := sq_pos_of_ne_zero hΔ0
    have hprod : 0 < (α k * α (succ k)) * (Δ k ^ 2) := by
      have : (α k * α (succ k)) * (Δ k ^ 2) = (α k * Δ k) * (α (succ k) * Δ k) := by ring
      rw [this]; exact mul_pos h1 h2
    nlinarith
  let k0 : Fin L := ⟨0, hL⟩
  have hα_sign : ∀ k : Fin L, 0 < α k0 * α k := by
    intro ⟨m, hm⟩
    induction m with
    | zero =>
      have hne : α k0 ≠ 0 := fun h => by
        have := hαΔ k0; rw [h, zero_mul] at this; linarith
      exact mul_self_pos.mpr hne
    | succ r ih =>
      have hr : r < L := by omega
      have h1 := ih hr
      have h2 := hα_same_step ⟨r, hr⟩
      have hsucc_eq : succ ⟨r, hr⟩ = ⟨r + 1, hm⟩ := Fin.ext (Nat.mod_eq_of_lt hm)
      rw [hsucc_eq] at h2
      have hr_ne : α ⟨r, hr⟩ ≠ 0 := fun h => by rw [h, mul_zero] at h1; linarith
      have hrsq : 0 < α ⟨r, hr⟩ ^ 2 := sq_pos_of_ne_zero hr_ne
      have hprod : 0 < (α k0 * α ⟨r + 1, hm⟩) * α ⟨r, hr⟩ ^ 2 := by
        have : (α k0 * α ⟨r + 1, hm⟩) * α ⟨r, hr⟩ ^ 2 =
            (α k0 * α ⟨r, hr⟩) * (α ⟨r, hr⟩ * α ⟨r + 1, hm⟩) := by ring
        rw [this]; exact mul_pos h1 h2
      nlinarith
  have hinter_eq : ∀ k, ∀ i : Fin n,
      (i ∈ f k ∧ i ∈ f (succ k)) ↔ i ∈ ({(e (succ k)).1, (e (succ k)).2} : Finset (Fin n)) := by
    intro k i
    constructor
    · rintro ⟨hi1, hi2⟩
      rw [(hf_verts k).1] at hi1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi1 ⊢
      rcases hi1 with rfl | rfl | rfl | rfl
      · exact absurd hi2 (ha_not_in_next k)
      · exfalso
        have hvb : v (e k).2 - v (e (succ k)).1 = g - d k := by
          have hg1 := (st k).2.2.2.2.2
          dsimp only [d]; linear_combination (norm := abel) hg1
        have h0 : inner ℝ (u (succ k)) (v (e k).2 - v (e (succ k)).1) = 0 := by
          rw [inner_sub_right, (hu_spec (succ k) _).2.mp hi2,
            (hu_spec (succ k) _).2.mp (st (succ k)).2.2.2.1, sub_self]
        rw [hvb, inner_sub_right, hu_g (succ k), zero_sub, neg_eq_zero] at h0
        linarith [hu_next_d_pos k]
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ⟨(he_succ_in_fk k).1, (st (succ k)).2.2.2.1⟩
      · exact ⟨(he_succ_in_fk k).2, (st (succ k)).2.2.2.2.1⟩
  have hcover : ∀ w : Space, w ≠ 0 → inner ℝ w g = 0 →
      ∃ k : Fin L, faceOf v w = f k ∨ faceOf v w = {(e k).1, (e k).2} := by
    intro w hw hwg
    let σ : Fin L → ℝ := fun k => inner ℝ w (cross g (u k))
    have hsum_σ : ∑ k : Fin L, α k * σ k = 0 := by
      have h1 : inner ℝ w (∑ k : Fin L, d k) = 0 := by rw [hsum_d, inner_zero_right]
      rw [inner_sum] at h1
      have h2 : ∑ k : Fin L, inner ℝ w (d k) = ∑ k : Fin L, α k * σ k :=
        Finset.sum_congr rfl fun k _ => hd_inner_perp k w hwg
      linarith
    have hcone : ∃ k : Fin L, ∃ lam mu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ w = lam • u k + mu • u (succ k) := by
      have hα0_ne : α k0 ≠ 0 := fun h => by
        have := hαΔ k0; rw [h, zero_mul] at this; linarith
      rcases lt_or_gt_of_ne hα0_ne with hα0_neg | hα0_pos
      · have hα_neg : ∀ k, α k < 0 := fun k => by nlinarith [hα_sign k]
        have hΔ_neg : ∀ k, Δ k < 0 := fun k => by nlinarith [hαΔ k, hα_neg k]
        have hpos : ∃ k1, 0 ≤ -σ k1 := by
          by_contra hc; push Not at hc
          have hlt : ∑ k : Fin L, α k * σ k < 0 :=
            Finset.sum_neg (fun k _ => mul_neg_of_neg_of_pos (hα_neg k) (by linarith [hc k]))
              ⟨k0, Finset.mem_univ k0⟩
          linarith
        have hneg : ∃ k2, -σ k2 ≤ 0 := by
          by_contra hc; push Not at hc
          have hgt : 0 < ∑ k : Fin L, α k * σ k :=
            Finset.sum_pos (fun k _ => mul_pos_of_neg_of_neg (hα_neg k) (by linarith [hc k]))
              ⟨k0, Finset.mem_univ k0⟩
          linarith
        obtain ⟨k, hk1, hk2⟩ := exists_sign_change_cyclic hL (fun k => -σ k) hpos hneg
        have hcram := cramer_perp hg
          (by rw [real_inner_comm]; exact hu_g k)
          (by rw [real_inner_comm]; exact hu_g (succ k))
          (by rw [real_inner_comm]; exact hwg)
        refine ⟨k, -σ (succ k) / Δ k, σ k / Δ k, ?_, ?_, ?_⟩
        · exact div_nonneg_of_nonpos (by linarith) (hΔ_neg k).le
        · exact div_nonneg_of_nonpos (by linarith) (hΔ_neg k).le
        · have hΔne : Δ k ≠ 0 := (hΔ_neg k).ne
          have h1 := congrArg (fun x : Space => (Δ k)⁻¹ • x) hcram
          simpa [smul_add, smul_smul, inv_mul_cancel₀ hΔne, div_eq_inv_mul, Δ, σ] using h1
      · have hα_pos : ∀ k, 0 < α k := fun k => by nlinarith [hα_sign k]
        have hΔ_pos : ∀ k, 0 < Δ k := fun k => by nlinarith [hαΔ k, hα_pos k]
        have hpos : ∃ k1, 0 ≤ σ k1 := by
          by_contra hc; push Not at hc
          have hlt : ∑ k : Fin L, α k * σ k < 0 :=
            Finset.sum_neg (fun k _ => mul_neg_of_pos_of_neg (hα_pos k) (hc k))
              ⟨k0, Finset.mem_univ k0⟩
          linarith
        have hneg : ∃ k2, σ k2 ≤ 0 := by
          by_contra hc; push Not at hc
          have hgt : 0 < ∑ k : Fin L, α k * σ k :=
            Finset.sum_pos (fun k _ => mul_pos (hα_pos k) (hc k))
              ⟨k0, Finset.mem_univ k0⟩
          linarith
        obtain ⟨k, hk1, hk2⟩ := exists_sign_change_cyclic hL σ hpos hneg
        have hcram := cramer_perp hg
          (by rw [real_inner_comm]; exact hu_g k)
          (by rw [real_inner_comm]; exact hu_g (succ k))
          (by rw [real_inner_comm]; exact hwg)
        refine ⟨k, -σ (succ k) / Δ k, σ k / Δ k, ?_, ?_, ?_⟩
        · exact div_nonneg (by linarith) (hΔ_pos k).le
        · exact div_nonneg hk1 (hΔ_pos k).le
        · have hΔne : Δ k ≠ 0 := (hΔ_pos k).ne'
          have h1 := congrArg (fun x : Space => (Δ k)⁻¹ • x) hcram
          simpa [smul_add, smul_smul, inv_mul_cancel₀ hΔne, div_eq_inv_mul, Δ, σ] using h1
    obtain ⟨k, lam, mu, hlam, hmu, hw_eq⟩ := hcone
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · have hmu_pos : 0 < mu := lt_of_le_of_ne hmu (fun h => hw (by rw [hw_eq, ← h]; simp))
      refine ⟨succ k, Or.inl ?_⟩
      rw [hw_eq, zero_smul, zero_add, faceOf_smul_pos hmu_pos]
      exact (eq_faceOf_of_face ⟨_, (st (succ k)).2.2.2.1⟩ (hu_spec (succ k))).symm
    · rcases eq_or_lt_of_le hmu with rfl | hmu_pos
      · refine ⟨k, Or.inl ?_⟩
        rw [hw_eq, zero_smul, add_zero, faceOf_smul_pos hlam_pos]
        exact (eq_faceOf_of_face ⟨_, (st k).2.2.2.1⟩ (hu_spec k)).symm
      · refine ⟨succ k, Or.inr ?_⟩
        have hM : ∀ i : Fin n, inner ℝ w (v i) ≤ lam * M k + mu * M (succ k) ∧
            (i ∈ ({(e (succ k)).1, (e (succ k)).2} : Finset (Fin n)) ↔
             inner ℝ w (v i) = lam * M k + mu * M (succ k)) := by
          intro i
          rw [hw_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
          have h1 := (hu_spec k i).1
          have h2 := (hu_spec (succ k) i).1
          constructor
          · nlinarith
          · rw [← hinter_eq k i, (hu_spec k i).2, (hu_spec (succ k) i).2]
            constructor
            · rintro ⟨e1, e2⟩; rw [e1, e2]
            · intro heq; constructor <;> nlinarith
        exact (eq_faceOf_of_face ⟨(e (succ k)).1, by simp⟩ hM).symm
  exact ⟨L, hL, f, e, fun k => (st k).2.1, fun k => (st k).2.2.1,
    fun k => ⟨(st k).2.2.2.1, (st k).2.2.2.2.1⟩, fun k => (st k).2.2.2.2.2,
    fun k => (hf_verts k).1, hwalk, hcover⟩

lemma belt_parallel_edge (hn : 5 ≤ n) (hv : HasVertices v)
    (hpara : ∀ f, Facet v f → ∃ a b c d,
      f = {a, b, c, d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a + v c = v b + v d)
    {a0 b0 i j : Fin n} (he0 : Edge v a0 b0) (hij : Edge v i j)
    {c : ℝ} (hpar : v j - v i = c • (v b0 - v a0)) :
    (v j - v i = v b0 - v a0 ∧ Relation.ReflTransGen (OppStep v) (a0, b0) (i, j)) ∨
    (v j - v i = -(v b0 - v a0) ∧ Relation.ReflTransGen (OppStep v) (a0, b0) (j, i)) := by
  have hc0 : c ≠ 0 := fun h => edge_vec_ne_zero hv hij (by rw [hpar, h, zero_smul])
  obtain ⟨L, hL, f, e, hf, he, _, hvec, _, hwalk, hcover⟩ := belt_theorem hn hv hpara he0
  obtain ⟨u, M, hu, hspec⟩ := hij.2
  have hug : inner ℝ u (v b0 - v a0) = 0 := by
    have h1 : inner ℝ u (v j - v i) = 0 := by
      rw [inner_sub_right, (hspec j).2.mp (by simp), (hspec i).2.mp (by simp), sub_self]
    rw [hpar, real_inner_smul_right] at h1
    exact (mul_eq_zero.mp h1).resolve_left hc0
  have hface_eq : faceOf v u = {i, j} := (eq_faceOf_of_face ⟨i, by simp⟩ hspec).symm
  obtain ⟨k, hk | hk⟩ := hcover u hu hug
  · exfalso
    rw [hface_eq] at hk
    obtain ⟨a, b, c', d, hset, hab, hbc, hcd, hda, hsum⟩ := hpara (f k) (hf k)
    have hp := facet_para_props hv (hf k) hset hab hbc hcd hda hsum
    have hcard4 : (f k).card = 4 := by
      rw [hset]
      simp [hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2.1, hp.1.2.2.2.2.2]
    have hcard2 : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    rw [hk] at hcard2
    omega
  · rw [hface_eq] at hk
    have hi_in : i ∈ ({(e k).1, (e k).2} : Finset (Fin n)) := hk ▸ by simp
    have hj_in : j ∈ ({(e k).1, (e k).2} : Finset (Fin n)) := hk ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi_in hj_in
    rcases hi_in with hi1 | hi2 <;> rcases hj_in with hj1 | hj2
    · exact absurd (hi1.trans hj1.symm) hij.1
    · left
      have heq : (i, j) = e k := Prod.ext hi1 hj2
      exact ⟨by rw [hi1, hj2]; exact hvec k, heq ▸ hwalk k⟩
    · right
      have heq : (j, i) = e k := Prod.ext hj1 hi2
      exact ⟨by rw [hj1, hi2, ← hvec k, neg_sub], heq ▸ hwalk k⟩
    · exact absurd (hi2.trans hj2.symm) hij.1

lemma belt_ortho_facet_has_edge (hn : 5 ≤ n) (hv : HasVertices v)
    (hpara : ∀ f, Facet v f → ∃ a b c d,
      f = {a, b, c, d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a + v c = v b + v d)
    {a0 b0 : Fin n} (he0 : Edge v a0 b0)
    {F : Finset (Fin n)} (hF : Facet v F)
    {u : Space} {M : ℝ} (hu : u ≠ 0)
    (hspec : ∀ i, inner ℝ u (v i) ≤ M ∧ (i ∈ F ↔ inner ℝ u (v i) = M))
    (hug : inner ℝ u (v b0 - v a0) = 0) :
    ∃ x y : Fin n, Edge v x y ∧ x ∈ F ∧ y ∈ F ∧ v y - v x = v b0 - v a0 := by
  obtain ⟨L, hL, f, e, _, he, hmem, hvec, _, _, hcover⟩ := belt_theorem hn hv hpara he0
  obtain ⟨a, b, c, d, hset, hab, hbc, hcd, hda, hsum⟩ := hpara F hF
  have hp := facet_para_props hv hF hset hab hbc hcd hda hsum
  have hFne : F.Nonempty := ⟨a, by rw [hset]; simp⟩
  have hface_eq : faceOf v u = F := (eq_faceOf_of_face hFne hspec).symm
  obtain ⟨k, hk | hk⟩ := hcover u hu hug
  · rw [hface_eq] at hk
    exact ⟨(e k).1, (e k).2, he k, hk ▸ (hmem k).1, hk ▸ (hmem k).2, hvec k⟩
  · exfalso
    rw [hface_eq] at hk
    have hcard4 : F.card = 4 := by
      rw [hset]
      simp [hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2.1, hp.1.2.2.2.2.2]
    have hcard2 : ({(e k).1, (e k).2} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    rw [← hk] at hcard2
    omega

lemma belt_ortho_face_mem (hn : 5 ≤ n) (hv : HasVertices v)
    (hpara : ∀ f, Facet v f → ∃ a b c d,
      f = {a, b, c, d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a + v c = v b + v d)
    {a0 b0 : Fin n} (he0 : Edge v a0 b0)
    {w : Space} (hw : w ≠ 0) (hwg : inner ℝ w (v b0 - v a0) = 0)
    {i : Fin n} (hi : i ∈ faceOf v w) :
    ∃ x y : Fin n, Edge v x y ∧ v y - v x = v b0 - v a0 ∧ (i = x ∨ i = y) := by
  obtain ⟨L, hL, f, e, _, he, _, hvec, hverts, _, hcover⟩ := belt_theorem hn hv hpara he0
  obtain ⟨k, hk | hk⟩ := hcover w hw hwg
  · rw [hk, hverts k] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact ⟨(e k).1, (e k).2, he k, hvec k, Or.inl rfl⟩
    · exact ⟨(e k).1, (e k).2, he k, hvec k, Or.inr rfl⟩
    · let k' : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩
      exact ⟨(e k').1, (e k').2, he k', hvec k', Or.inl rfl⟩
    · let k' : Fin L := ⟨(k.val + 1) % L, Nat.mod_lt _ hL⟩
      exact ⟨(e k').1, (e k').2, he k', hvec k', Or.inr rfl⟩
  · rw [hk] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    exact ⟨(e k).1, (e k).2, he k, hvec k, hi⟩

lemma exists_facet_of_pair (hn : 5 ≤ n) (hv : HasVertices v)
    (hpara : ∀ f, Facet v f → ∃ a b c d,
      f = {a, b, c, d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a + v c = v b + v d)
    {a1 b1 a2 b2 : Fin n} (he1 : Edge v a1 b1) (he2 : Edge v a2 b2)
    (hnp : ∀ c : ℝ, v b2 - v a2 ≠ c • (v b1 - v a1)) :
    ∃ F : Finset (Fin n), Facet v F ∧
      (∃ x1 y1, Edge v x1 y1 ∧ x1 ∈ F ∧ y1 ∈ F ∧ v y1 - v x1 = v b1 - v a1) ∧
      (∃ x2 y2, Edge v x2 y2 ∧ x2 ∈ F ∧ y2 ∈ F ∧ v y2 - v x2 = v b2 - v a2) := by
  let g1 := v b1 - v a1
  let g2 := v b2 - v a2
  let w := cross g1 g2
  have hw : w ≠ 0 := cross_ne_zero_of_not_parallel (edge_vec_ne_zero hv he1) hnp
  have hw1 : inner ℝ w g1 = 0 := by rw [real_inner_comm]; exact inner_cross_left g1 g2
  have hw2 : inner ℝ w g2 = 0 := by rw [real_inner_comm]; exact inner_cross_right g1 g2
  obtain ⟨L1, _, f1, e1, hf1, he1', hmem1, hvec1, _, _, hcov1⟩ := belt_theorem hn hv hpara he1
  obtain ⟨L2, _, f2, e2, hf2, he2', hmem2, hvec2, _, _, hcov2⟩ := belt_theorem hn hv hpara he2
  obtain ⟨k1, hk1 | hk1⟩ := hcov1 w hw hw1
  · obtain ⟨k2, hk2 | hk2⟩ := hcov2 w hw hw2
    · refine ⟨faceOf v w, hk1 ▸ hf1 k1,
        ⟨(e1 k1).1, (e1 k1).2, he1' k1, hk1 ▸ (hmem1 k1).1, hk1 ▸ (hmem1 k1).2, hvec1 k1⟩,
        ⟨(e2 k2).1, (e2 k2).2, he2' k2, hk2 ▸ (hmem2 k2).1, hk2 ▸ (hmem2 k2).2, hvec2 k2⟩⟩
    · exfalso
      obtain ⟨a, b, c, d, hset, hab, hbc, hcd, hda, hsum⟩ := hpara (f1 k1) (hf1 k1)
      have hp := facet_para_props hv (hf1 k1) hset hab hbc hcd hda hsum
      have hcard4 : (f1 k1).card = 4 := by
        rw [hset]
        simp [hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2.1, hp.1.2.2.2.2.2]
      have hcard2 : ({(e2 k2).1, (e2 k2).2} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      rw [← hk2, hk1] at hcard2
      omega
  · obtain ⟨k2, hk2 | hk2⟩ := hcov2 w hw hw2
    · exfalso
      obtain ⟨a, b, c, d, hset, hab, hbc, hcd, hda, hsum⟩ := hpara (f2 k2) (hf2 k2)
      have hp := facet_para_props hv (hf2 k2) hset hab hbc hcd hda hsum
      have hcard4 : (f2 k2).card = 4 := by
        rw [hset]
        simp [hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1, hp.1.2.2.2.2.1, hp.1.2.2.2.2.2]
      have hcard2 : ({(e1 k1).1, (e1 k1).2} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      rw [← hk1, hk2] at hcard2
      omega
    · exfalso
      have heq_set : ({(e1 k1).1, (e1 k1).2} : Finset (Fin n)) = {(e2 k2).1, (e2 k2).2} :=
        hk1.symm.trans hk2
      have h1 : (e2 k2).1 ∈ ({(e1 k1).1, (e1 k1).2} : Finset (Fin n)) := heq_set ▸ by simp
      have h2 : (e2 k2).2 ∈ ({(e1 k1).1, (e1 k1).2} : Finset (Fin n)) := heq_set ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
      · exact (he2' k2).1 (h1a.trans h2a.symm)
      · exact hnp 1 (by rw [one_smul, ← hvec2 k2, ← hvec1 k1, h1a, h2b])
      · exact hnp (-1) (by rw [neg_one_smul, ← hvec2 k2, ← hvec1 k1, h1b, h2a, neg_sub])
      · exact (he2' k2).1 (h1b.trans h2b.symm)

/-! ### Ray Inside Polytope When Facet Normal Has Negative Inner Product -/

lemma ray_in_of_facet_neg (hn : 5 ≤ n) (hv : HasVertices v)
    (hpara : ∀ f, Facet v f → ∃ a b c d,
      f = {a, b, c, d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a + v c = v b + v d)
    {a0 b0 : Fin n} (he0 : Edge v a0 b0)
    {F : Finset (Fin n)} (_hF : Facet v F)
    {uF : Space} {MF : ℝ} (huF : uF ≠ 0)
    (hspecF : ∀ i, inner ℝ uF (v i) ≤ MF ∧ (i ∈ F ↔ inner ℝ uF (v i) = MF))
    (hneg : inner ℝ uF (v b0 - v a0) < 0)
    {i : Fin n} (hi : i ∈ F) :
    ∃ t : ℝ, 0 < t ∧ v i + t • (v b0 - v a0) ∈ convexHull ℝ (Set.range v) := by
  let P := convexHull ℝ (Set.range v)
  let g := v b0 - v a0
  by_contra h_out
  push Not at h_out
  let Rplus : Set Space := {y | ∃ t : ℝ, 0 < t ∧ y = v i + t • g}
  have hR_conv : Convex ℝ Rplus := by
    rintro _ ⟨t1, ht1, rfl⟩ _ ⟨t2, ht2, rfl⟩ a1 a2 ha1 ha2 hab
    refine ⟨a1 * t1 + a2 * t2, ?_, ?_⟩
    · rcases eq_or_lt_of_le ha1 with rfl | h1
      · rw [zero_add] at hab; rw [hab]; nlinarith
      · nlinarith
    · have : a1 • (v i + t1 • g) + a2 • (v i + t2 • g) =
          (a1 + a2) • v i + (a1 * t1 + a2 * t2) • g := by module
      rw [this, hab, one_smul]
  have hdisj : Disjoint (interior P) Rplus := by
    refine Set.disjoint_left.mpr ?_
    rintro y hy ⟨t, ht, rfl⟩
    exact h_out t ht (interior_subset hy)
  obtain ⟨f_clm, c, hf_int, hf_ray⟩ :=
    geometric_hahn_banach_open (convex_convexHull ℝ (Set.range v)).interior isOpen_interior
      hR_conv hdisj
  let w : Space := (InnerProductSpace.toDual ℝ Space).symm f_clm
  have hw_apply : ∀ x, inner ℝ w x = f_clm x := fun x =>
    InnerProductSpace.toDual_symm_apply (x := x) (y := f_clm)
  obtain ⟨x0, hx0⟩ := hv.2.1
  have hw_ne : w ≠ 0 := by
    intro h0
    have h1 : inner ℝ w x0 < c := (hw_apply x0).symm ▸ hf_int x0 hx0
    have h2 : c ≤ inner ℝ w (v i + (1 : ℝ) • g) :=
      (hw_apply _).symm ▸ hf_ray _ ⟨1, one_pos, rfl⟩
    rw [h0, inner_zero_left] at h1 h2
    linarith
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x0 hx0
  have hP_le : ∀ x ∈ P, inner ℝ w x ≤ c := by
    intro x hx
    have hint_combo : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) • x + ε • x0 ∈ interior P := by
      intro ε hε0 hε1
      refine mem_interior.mpr ⟨Metric.ball ((1 - ε) • x + ε • x0) (ε * r), ?_, Metric.isOpen_ball,
        Metric.mem_ball_self (mul_pos hε0 hr_pos)⟩
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      let z : Space := x0 + ε⁻¹ • (y - ((1 - ε) • x + ε • x0))
      have hz_ball : z ∈ Metric.ball x0 r := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z - x0 = ε⁻¹ • (y - ((1 - ε) • x + ε • x0)) := by dsimp [z]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε0.le)]
        have := mul_lt_mul_of_pos_left hy (inv_pos.mpr hε0)
        simpa [← mul_assoc, inv_mul_cancel₀ hε0.ne'] using this
      have hzP : z ∈ P := interior_subset (hball hz_ball)
      have hy_eq : y = (1 - ε) • x + ε • z := by
        dsimp [z]
        have h1 : ε • (ε⁻¹ • (y - ((1 - ε) • x + ε • x0))) = y - ((1 - ε) • x + ε • x0) := by
          rw [smul_smul, mul_inv_cancel₀ hε0.ne', one_smul]
        rw [smul_add, h1]; abel
      rw [hy_eq]
      exact (convex_convexHull ℝ (Set.range v)) hx hzP (by linarith) hε0.le (by ring)
    by_contra hgt
    push Not at hgt
    let D := |inner ℝ w x - inner ℝ w x0| + 1
    have hD : 0 < D := by positivity
    let ε := min (1 / 2 : ℝ) ((inner ℝ w x - c) / (2 * D))
    have hε0 : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hε_le : ε ≤ (inner ℝ w x - c) / (2 * D) := min_le_right _ _
    have hlt := (hw_apply _).symm ▸ hf_int _ (hint_combo ε hε0 hε1)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hlt
    have hbound : ε * (inner ℝ w x - inner ℝ w x0) ≤ (inner ℝ w x - c) / 2 := by
      have h1 : inner ℝ w x - inner ℝ w x0 ≤ D := le_trans (le_abs_self _) (by dsimp [D]; linarith)
      have h2 : ε * (inner ℝ w x - inner ℝ w x0) ≤ ε * D :=
        mul_le_mul_of_nonneg_left h1 hε0.le
      have h3 : ε * D ≤ ((inner ℝ w x - c) / (2 * D)) * D :=
        mul_le_mul_of_nonneg_right hε_le hD.le
      have h4 : ((inner ℝ w x - c) / (2 * D)) * D = (inner ℝ w x - c) / 2 := by
        field_simp [hD.ne']
      linarith
    linarith
  have hvi_le : inner ℝ w (v i) ≤ c := hP_le (v i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hvi_ge : c ≤ inner ℝ w (v i) := by
    by_contra hlt
    push Not at hlt
    let D := |inner ℝ w g| + 1
    have hD : 0 < D := by positivity
    let t := (c - inner ℝ w (v i)) / (2 * D)
    have ht : 0 < t := div_pos (by linarith) (by linarith)
    have hge := (hw_apply _).symm ▸ hf_ray _ ⟨t, ht, rfl⟩
    rw [inner_add_right, real_inner_smul_right] at hge
    have h1 : t * inner ℝ w g ≤ t * D :=
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (by dsimp [D]; linarith)) ht.le
    have h2 : t * D = (c - inner ℝ w (v i)) / 2 := by dsimp [t]; field_simp [hD.ne']
    linarith
  have hvi_eq : inner ℝ w (v i) = c := le_antisymm hvi_le hvi_ge
  have hwg_nonneg : 0 ≤ inner ℝ w g := by
    have h1 := (hw_apply _).symm ▸ hf_ray _ ⟨1, one_pos, rfl⟩
    rw [inner_add_right, one_smul, hvi_eq] at h1
    linarith
  let α : ℝ := - inner ℝ uF g
  let β : ℝ := inner ℝ w g
  have hα : 0 < α := by dsimp [α]; linarith
  have hβ : 0 ≤ β := hwg_nonneg
  let z : Space := α • w + β • uF
  have hzg : inner ℝ z g = 0 := by
    simp only [z, inner_add_left, real_inner_smul_left, α, β]; ring
  have hz_ne : z ≠ 0 := by
    intro h0
    have hβ_pos : 0 < β := by
      rcases eq_or_lt_of_le hβ with h | h
      · exfalso
        dsimp only [z] at h0
        rw [← h, zero_smul, add_zero] at h0
        exact hw_ne ((smul_eq_zero.mp h0).resolve_left hα.ne')
      · exact h
    have hw_eq : w = (-(β / α)) • uF := by
      have h0' : α • w + β • uF = 0 := h0
      have h1 : α • w = (-β) • uF :=
        (eq_neg_of_add_eq_zero_left h0').trans (neg_smul β uF).symm
      have h2 := congrArg (fun x : Space => α⁻¹ • x) h1
      simpa [smul_smul, inv_mul_cancel₀ hα.ne', div_eq_inv_mul, neg_div] using h2
    obtain ⟨k1, k2, hk12⟩ := not_const_inner hv huF
    have hconst : ∀ k : Fin n, inner ℝ uF (v k) = MF := by
      intro k
      have h1 : inner ℝ uF (v k) ≤ MF := (hspecF k).1
      have h2 : inner ℝ w (v k) ≤ inner ℝ w (v i) := by
        rw [hvi_eq]; exact hP_le (v k) (subset_convexHull ℝ _ ⟨k, rfl⟩)
      rw [hw_eq, real_inner_smul_left, real_inner_smul_left, (hspecF i).2.mp hi] at h2
      have hneg_c : -(β / α) < 0 := neg_lt_zero.mpr (div_pos hβ_pos hα)
      nlinarith
    exact hk12 ((hconst k1).trans (hconst k2).symm)
  have hi_in_z : i ∈ faceOf v z := by
    classical
    simp only [faceOf, Finset.mem_filter, Finset.mem_univ, true_and]
    intro k
    simp only [z, inner_add_left, real_inner_smul_left]
    have h1 : inner ℝ w (v k) ≤ inner ℝ w (v i) := by
      rw [hvi_eq]; exact hP_le (v k) (subset_convexHull ℝ _ ⟨k, rfl⟩)
    have h2 : inner ℝ uF (v k) ≤ inner ℝ uF (v i) := by
      rw [(hspecF i).2.mp hi]; exact (hspecF k).1
    nlinarith
  obtain ⟨x, y, _, hxy_vec, hix | hiy⟩ := belt_ortho_face_mem hn hv hpara he0 hz_ne hzg hi_in_z
  · subst hix
    have hmem : v i + (1 : ℝ) • g ∈ P := by
      have : v i + (1 : ℝ) • g = v y := by
        rw [one_smul]; dsimp [g]; rw [← hxy_vec]; abel
      rw [this]; exact subset_convexHull ℝ _ ⟨y, rfl⟩
    exact h_out 1 one_pos hmem
  · subst hiy
    have hvx : v x = v i - g := by dsimp [g]; rw [← hxy_vec]; abel
    have h1 := (hspecF x).1
    rw [hvx, inner_sub_right, (hspecF i).2.mp hi] at h1
    linarith

/-! ### Section 5: Connectedness of the Edge Graph -/

lemma exists_separating_dir (hv : HasVertices v) :
    ∃ u : Space, u ≠ 0 ∧ ∀ a b : Fin n, a ≠ b → inner ℝ u (v a) ≠ inner ℝ u (v b) := by
  classical
  let p (t : ℝ) : Space := mkVec 1 t (t ^ 2)
  let pairs := Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2)
  let bad (q : Fin n × Fin n) : Set ℝ := {t : ℝ | inner ℝ (p t) (v q.1) = inner ℝ (p t) (v q.2)}
  have hfin_bad : ∀ q ∈ pairs, (bad q).Finite := by
    intro q hq
    have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
    let d := v q.1 - v q.2
    have hd : d ≠ 0 := fun h => hne (hv.1 (sub_eq_zero.mp h))
    let P : Polynomial ℝ :=
      Polynomial.C (d 0) + Polynomial.C (d 1) * Polynomial.X +
      Polynomial.C (d 2) * Polynomial.X ^ 2
    have hPne : P ≠ 0 := by
      intro h0
      apply hd; ext i; fin_cases i
      · have := congrArg (fun f : Polynomial ℝ => f.coeff 0) h0
        simpa [P] using this
      · have := congrArg (fun f : Polynomial ℝ => f.coeff 1) h0
        simpa [P] using this
      · have := congrArg (fun f : Polynomial ℝ => f.coeff 2) h0
        simpa [P] using this
    have hsub : bad q ⊆ {t : ℝ | P.IsRoot t} := by
      intro t ht
      change Polynomial.eval t P = 0
      change inner ℝ (p t) (v q.1) = inner ℝ (p t) (v q.2) at ht
      have h0 : inner ℝ (p t) d = 0 := by dsimp [d]; rw [inner_sub_right, ht, sub_self]
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow]
      rw [inner_eq] at h0
      simp only [p, mkVec_0, mkVec_1, mkVec_2] at h0
      linarith
    exact (Polynomial.finite_setOfPred_isRoot hPne).subset hsub
  have hunion : (⋃ q ∈ pairs, bad q).Finite := pairs.finite_toSet.biUnion hfin_bad
  have hne_univ : (⋃ q ∈ pairs, bad q) ≠ Set.univ := by
    intro h; exact Set.infinite_univ (h ▸ hunion)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ ⋃ q ∈ pairs, bad q := by
    by_contra hall; push Not at hall
    exact hne_univ (Set.eq_univ_iff_forall.mpr hall)
  refine ⟨p t, ?_, ?_⟩
  · intro h0
    have := congrArg (fun x : Space => x 0) h0
    simp [p] at this
  · intro a b hab heq
    apply ht
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩) heq

lemma vertex_exposed (hv : HasVertices v) (i : Fin n) :
    ∃ w : Space, ∀ k : Fin n, k ≠ i → inner ℝ w (v k) < inner ℝ w (v i) := by
  classical
  let S : Set Space := Set.range (fun k : {k : Fin n // k ≠ i} => v k.val)
  let Q : Set Space := convexHull ℝ S
  have hS_fin : S.Finite := Set.finite_range _
  have hQ_closed : IsClosed Q := (hS_fin.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hQ_conv : Convex ℝ Q := convex_convexHull ℝ S
  have hnot_mem : v i ∉ Q := by
    intro hmem
    dsimp only [Q, S] at hmem
    rw [convexHull_range_eq_exists_affineCombination] at hmem
    obtain ⟨s, w, hw0, hw1, hcomb⟩ := hmem
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcomb
    have hex_pos : ∃ x0 ∈ s, 0 < w x0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ x ∈ s, w x = 0 :=
        Finset.sum_eq_zero fun x hx => le_antisymm (hall x hx) (hw0 x hx)
      linarith
    obtain ⟨x0, hx0, hwx0⟩ := hex_pos
    have hle1 : w x0 ≤ 1 := by
      have h1 : w x0 ≤ ∑ x ∈ s, w x := Finset.single_le_sum hw0 hx0
      linarith
    rcases eq_or_lt_of_le hle1 with h1 | hlt1
    · have hrest : ∀ x ∈ s, x ≠ x0 → w x = 0 := by
        intro x hx hne
        have hsum_er : ∑ y ∈ s.erase x0, w y = 0 := by
          have := Finset.add_sum_erase s w hx0
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => hw0 y (Finset.mem_of_mem_erase hy))).mp
          hsum_er x (Finset.mem_erase.mpr ⟨hne, hx⟩)
      have hvi_eq : v i = v x0.val := by
        rw [← hcomb, ← Finset.add_sum_erase _ _ hx0]
        have hz : ∑ y ∈ s.erase x0, w y • v y.val = 0 :=
          Finset.sum_eq_zero fun y hy => by
            rw [hrest y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy), zero_smul]
        rw [hz, add_zero, h1, one_smul]
      exact x0.2 (hv.1 hvi_eq).symm
    · let a : ℝ := w x0
      let b : ℝ := 1 - a
      have hb : 0 < b := by dsimp [b, a]; linarith
      let y : Space := ∑ x ∈ s.erase x0, (w x / b) • v x.val
      have hy_sum : ∑ x ∈ s.erase x0, w x / b = 1 := by
        rw [← Finset.sum_div]
        have h1 : ∑ x ∈ s.erase x0, w x = b := by
          have := Finset.add_sum_erase s w hx0
          dsimp [b, a]; linarith
        rw [h1, div_self hb.ne']
      have hy_mem : y ∈ convexHull ℝ (Set.range v) := by
        apply (convex_convexHull ℝ (Set.range v)).sum_mem
        · intro x hx; exact div_nonneg (hw0 x (Finset.mem_of_mem_erase hx)) hb.le
        · exact hy_sum
        · intro x _; exact subset_convexHull ℝ _ ⟨x.val, rfl⟩
      have hvi_comb : a • v x0.val + b • y = v i := by
        rw [← hcomb, ← Finset.add_sum_erase _ _ hx0]
        congr 1
        dsimp only [y]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [smul_smul, mul_div_cancel₀ _ hb.ne']
      have hseg : v i ∈ openSegment ℝ (v x0.val) y :=
        ⟨a, b, hwx0, hb, by dsimp [b]; ring, hvi_comb⟩
      have hext : v i ∈ (convexHull ℝ (Set.range v)).extremePoints ℝ := by
        rw [hv.2.2]; exact ⟨i, rfl⟩
      have hvi_eq := hext.2 (subset_convexHull ℝ _ ⟨x0.val, rfl⟩) hy_mem hseg
      exact x0.2 (hv.1 hvi_eq)
  obtain ⟨f_clm, c, hfQ, hfi⟩ := geometric_hahn_banach_closed_point hQ_conv hQ_closed hnot_mem
  let w : Space := (InnerProductSpace.toDual ℝ Space).symm f_clm
  refine ⟨w, fun k hk => ?_⟩
  have h1 : inner ℝ w (v k) = f_clm (v k) := InnerProductSpace.toDual_symm_apply
  have h2 : inner ℝ w (v i) = f_clm (v i) := InnerProductSpace.toDual_symm_apply
  rw [h1, h2]
  exact lt_trans (hfQ (v k) (subset_convexHull ℝ S ⟨⟨k, hk⟩, rfl⟩)) hfi

lemma face_finrank_one_eq_pair (hv : HasVertices v) {F : Finset (Fin n)}
    (h1 : Module.finrank ℝ (affineSpan ℝ (v '' (F : Set (Fin n)))).direction = 1)
    {a b : Fin n} (hab : a ≠ b) (ha : a ∈ F) (hb : b ∈ F) :
    F = {a, b} := by
  ext m
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hm
    by_contra hne
    push Not at hne
    set D := (affineSpan ℝ (v '' (F : Set (Fin n)))).direction
    have hba_mem : v b - v a ∈ D :=
      AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ ⟨b, hb, rfl⟩)
        (subset_affineSpan ℝ _ ⟨a, ha, rfl⟩)
    have hma_mem : v m - v a ∈ D :=
      AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ ⟨m, hm, rfl⟩)
        (subset_affineSpan ℝ _ ⟨a, ha, rfl⟩)
    have hba_ne : v b - v a ≠ 0 := fun h => hab (hv.1 (sub_eq_zero.mp h).symm)
    have hspan_eq : Submodule.span ℝ {v b - v a} = D := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hba_mem
      · rw [finrank_span_singleton hba_ne, h1]
    rw [← hspan_eq, Submodule.mem_span_singleton] at hma_mem
    obtain ⟨t, ht⟩ := hma_mem
    have ht0 : t ≠ 0 := fun h => hne.1 (hv.1 (sub_eq_zero.mp (by rw [← ht, h, zero_smul])))
    have ht1 : t ≠ 1 := fun h => hne.2 (hv.1 (by
      rw [h, one_smul] at ht; linear_combination (norm := abel) ht.symm))
    have ext_pt (k : Fin n) : v k ∈ (convexHull ℝ (Set.range v)).extremePoints ℝ := by
      rw [hv.2.2]; exact ⟨k, rfl⟩
    have mem_P (k : Fin n) : v k ∈ convexHull ℝ (Set.range v) := subset_convexHull ℝ _ ⟨k, rfl⟩
    rcases lt_or_gt_of_ne ht0 with hneg | hpos
    · have hseg : v a ∈ openSegment ℝ (v m) (v b) := by
        refine ⟨1 / (1 - t), (-t) / (1 - t), div_pos one_pos (by linarith),
          div_pos (by linarith) (by linarith), ?_, ?_⟩
        · field_simp [show (1 : ℝ) - t ≠ 0 by linarith]; ring
        · have hvm : v m = v a + t • (v b - v a) := by linear_combination (norm := abel) ht.symm
          rw [hvm]
          have h1t : (1 : ℝ) - t ≠ 0 := by linarith
          have hsc : (1 / (1 - t)) * (1 - t) = 1 := by field_simp [h1t]
          have hsc2 : (1 / (1 - t)) * t + (-t) / (1 - t) = 0 := by field_simp [h1t]; ring
          linear_combination (norm := module) hsc • v a + hsc2 • v b
      exact hne.1 (hv.1 ((ext_pt a).2 (mem_P m) (mem_P b) hseg))
    · rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
      · have hseg : v m ∈ openSegment ℝ (v a) (v b) := by
          refine ⟨1 - t, t, by linarith, hpos, by ring, ?_⟩
          linear_combination (norm := module) ht
        exact hne.1 (hv.1 ((ext_pt m).2 (mem_P a) (mem_P b) hseg)).symm
      · have hseg : v b ∈ openSegment ℝ (v a) (v m) := by
          refine ⟨1 - t⁻¹, t⁻¹, by
            have : t⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
            linarith, inv_pos.mpr hpos, by ring, ?_⟩
          have hvm : v m = v a + t • (v b - v a) := by linear_combination (norm := abel) ht.symm
          rw [hvm]
          have hsc : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0
          linear_combination (norm := module) hsc • (v b - v a)
        exact hab (hv.1 ((ext_pt b).2 (mem_P a) (mem_P m) hseg))
  · rintro (rfl | rfl)
    · exact ha
    · exact hb

lemma edge_connected (hn : 5 ≤ n) (hv : HasVertices v)
    (hpara : ∀ f, Facet v f → ∃ a b c d,
      f = {a, b, c, d} ∧ Edge v a b ∧ Edge v b c ∧ Edge v c d ∧ Edge v d a ∧ v a + v c = v b + v d) :
    ∀ i j : Fin n, Relation.ReflTransGen (Edge v) i j := by
  classical
  obtain ⟨u, hu_ne, hu_inj⟩ := exists_separating_dir hv
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image Finset.univ (fun k => inner ℝ u (v k))
    Finset.univ_nonempty
  have hstep : ∀ i : Fin n, i ≠ j0 → ∃ i', Edge v i i' ∧ inner ℝ u (v i) < inner ℝ u (v i') := by
    intro i hi
    obtain ⟨w0, hw0⟩ := vertex_exposed hv i
    -- Perturb w0 slightly if needed so w and u are linearly independent (no t with w + t•u = 0)
    obtain ⟨z, hz_ne, huz⟩ := exists_ortho_nonzero u
    have hE : (Finset.univ.erase i).Nonempty := ⟨j0, Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩⟩
    obtain ⟨km, hkm, hmin_w⟩ :=
      Finset.exists_min_image (Finset.univ.erase i) (fun k => inner ℝ w0 (v i - v k)) hE
    have hδ : 0 < inner ℝ w0 (v i - v km) := by
      rw [inner_sub_right]; linarith [hw0 km (Finset.ne_of_mem_erase hkm)]
    obtain ⟨kz, hkz, hmax_z⟩ :=
      Finset.exists_max_image (Finset.univ.erase i) (fun k => |inner ℝ z (v k - v i)|) hE
    let Mz := |inner ℝ z (v kz - v i)| + 1
    have hMz : 0 < Mz := by positivity
    let ε := inner ℝ w0 (v i - v km) / (2 * Mz)
    have hε : 0 < ε := div_pos hδ (by linarith)
    let w : Space := if inner ℝ w0 z = 0 then w0 + ε • z else w0
    have hw_neg : ∀ k : Fin n, k ≠ i → inner ℝ w (v k - v i) < 0 := by
      intro k hk
      dsimp only [w]
      split_ifs with h0
      · rw [inner_add_left, real_inner_smul_left]
        have hkE : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
        have h1 : inner ℝ w0 (v i - v km) ≤ inner ℝ w0 (v i - v k) := hmin_w k hkE
        have h2 : |inner ℝ z (v k - v i)| ≤ |inner ℝ z (v kz - v i)| := hmax_z k hkE
        have h3 : inner ℝ z (v k - v i) ≤ Mz := le_trans (le_abs_self _) (by dsimp [Mz]; linarith)
        have h4 : ε * inner ℝ z (v k - v i) ≤ ε * Mz := mul_le_mul_of_nonneg_left h3 hε.le
        have h5 : ε * Mz = inner ℝ w0 (v i - v km) / 2 := by dsimp [ε]; field_simp [hMz.ne']
        have h6 : inner ℝ w0 (v k - v i) = - inner ℝ w0 (v i - v k) := by
          rw [inner_sub_right, inner_sub_right]; ring
        linarith
      · rw [inner_sub_right]; linarith [hw0 k hk]
    have hw_lin_ne : ∀ t : ℝ, w + t • u ≠ 0 := by
      intro t ht
      have h1 := congrArg (fun x => inner ℝ x z) ht
      rw [inner_add_left, real_inner_smul_left, huz, mul_zero, add_zero, inner_zero_left] at h1
      dsimp only [w] at h1
      split_ifs at h1 with h0
      · rw [inner_add_left, real_inner_smul_left, h0, zero_add] at h1
        have hzz := inner_self_pos hz_ne
        nlinarith
      · exact h0 h1
    let S := Finset.univ.filter (fun k : Fin n => inner ℝ u (v i) < inner ℝ u (v k))
    have hj0_S : j0 ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact lt_of_le_of_ne (hj0_max i (Finset.mem_univ i)) (hu_inj i j0 hi)
    let ratio (k : Fin n) : ℝ := (- inner ℝ w (v k - v i)) / inner ℝ u (v k - v i)
    obtain ⟨ks, hks, hmin_r⟩ := Finset.exists_min_image S ratio ⟨j0, hj0_S⟩
    have hks_gt : 0 < inner ℝ u (v ks - v i) := by
      rw [inner_sub_right]; linarith [(Finset.mem_filter.mp hks).2]
    have hks_ne : ks ≠ i := fun h => by rw [h, sub_self, inner_zero_right] at hks_gt; linarith
    have ht_pos : 0 < ratio ks := div_pos (by linarith [hw_neg ks hks_ne]) hks_gt
    let wStar := w + ratio ks • u
    have hwStar_ne : wStar ≠ 0 := hw_lin_ne (ratio ks)
    have hwStar_le : ∀ k : Fin n, inner ℝ wStar (v k - v i) ≤ 0 := by
      intro k
      by_cases hki : k = i
      · rw [hki, sub_self, inner_zero_right]
      · by_cases hkS : k ∈ S
        · have hk_gt : 0 < inner ℝ u (v k - v i) := by
            rw [inner_sub_right]; linarith [(Finset.mem_filter.mp hkS).2]
          have hr : ratio ks ≤ ratio k := hmin_r k hkS
          have hmul := (le_div_iff₀ hk_gt).mp hr
          simp only [wStar, inner_add_left, real_inner_smul_left]
          linarith
        · have hk_le : inner ℝ u (v k - v i) ≤ 0 := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hkS
            rw [inner_sub_right]; linarith
          simp only [wStar, inner_add_left, real_inner_smul_left]
          have h1 := hw_neg k hki
          nlinarith
    have hwStar_ks : inner ℝ wStar (v ks - v i) = 0 := by
      simp only [wStar, inner_add_left, real_inner_smul_left, ratio]
      rw [div_mul_cancel₀ _ hks_gt.ne']; ring
    let F := faceOf v wStar
    have hF : Face v F := face_faceOf (by omega) hwStar_ne
    have hiF : i ∈ F := by
      simp only [F, faceOf, Finset.mem_filter, Finset.mem_univ, true_and]
      intro k; have := hwStar_le k; rw [inner_sub_right] at this; linarith
    have hksF : ks ∈ F := by
      simp only [F, faceOf, Finset.mem_filter, Finset.mem_univ, true_and]
      intro k
      have h1 := hwStar_le k
      rw [inner_sub_right] at h1 hwStar_ks
      linarith
    set d := Module.finrank ℝ (affineSpan ℝ (v '' (F : Set (Fin n)))).direction
    have hd_le : d ≤ 2 := face_finrank_le_two hF
    have hd_ge : 1 ≤ d := by
      have hvec_ne : v ks - v i ≠ 0 := fun h => hks_ne (hv.1 (sub_eq_zero.mp h))
      have hmem : v ks - v i ∈ (affineSpan ℝ (v '' (F : Set (Fin n)))).direction :=
        AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ _ ⟨ks, hksF, rfl⟩)
          (subset_affineSpan ℝ _ ⟨i, hiF, rfl⟩)
      have hsub : Submodule.span ℝ {v ks - v i} ≤ (affineSpan ℝ (v '' (F : Set (Fin n)))).direction := by
        rw [Submodule.span_le, Set.singleton_subset_iff]; exact hmem
      have h1 : Module.finrank ℝ (Submodule.span ℝ {v ks - v i}) = 1 :=
        finrank_span_singleton hvec_ne
      exact h1 ▸ Submodule.finrank_mono hsub
    have hd_cases : d = 1 ∨ d = 2 := by omega
    rcases hd_cases with hd1 | hd2
    · have hFeq : F = {i, ks} := face_finrank_one_eq_pair hv hd1 hks_ne.symm hiF hksF
      exact ⟨ks, ⟨hks_ne.symm, hFeq ▸ hF⟩, (Finset.mem_filter.mp hks).2⟩
    · have hFac : Facet v F := ⟨hF, hd2⟩
      obtain ⟨a, b, c, d', hset, hab, hbc, hcd, hda, hsum⟩ := hpara F hFac
      have hq := quadMap_props hv hFac hset hab hbc hcd hda hsum
      set q := quadMap a b c d'
      obtain ⟨_, hmem, hnear, hvec⟩ := hq
      obtain ⟨zi, rfl⟩ := (hmem i).mp hiF
      obtain ⟨zks, hks_eq⟩ := (hmem ks).mp hksF
      have he1 : Edge v (q zi) (q (!zi.1, zi.2)) := ((hnear zi _).mpr (Or.inl rfl)).2
      have he2 : Edge v (q zi) (q (zi.1, !zi.2)) := ((hnear zi _).mpr (Or.inr rfl)).2
      have hdiag_sum : v (q (!zi.1, !zi.2)) - v (q zi) =
          (v (q (!zi.1, zi.2)) - v (q zi)) + (v (q (zi.1, !zi.2)) - v (q zi)) := by
        rcases zi with ⟨ti, si⟩
        rw [hvec (!ti) (!si), hvec ti si, hvec (!ti) si, hvec ti (!si)]
        cases ti <;> cases si <;> simp <;> abel
      rcases zi with ⟨ti, si⟩; rcases zks with ⟨tk, sk⟩
      by_cases h1 : tk = ti <;> by_cases h2 : sk = si
      · exfalso; subst h1 h2; exact hks_ne hks_eq
      · have hsk : sk = !si := by cases si <;> cases sk <;> simp_all
        rw [h1, hsk] at hks_eq
        exact ⟨q (ti, !si), he2, hks_eq ▸ (Finset.mem_filter.mp hks).2⟩
      · have htk : tk = !ti := by cases ti <;> cases tk <;> simp_all
        rw [htk, h2] at hks_eq
        exact ⟨q (!ti, si), he1, hks_eq ▸ (Finset.mem_filter.mp hks).2⟩
      · have htk : tk = !ti := by cases ti <;> cases tk <;> simp_all
        have hsk : sk = !si := by cases si <;> cases sk <;> simp_all
        rw [htk, hsk] at hks_eq
        have hgt_diag : 0 < inner ℝ u (v (q (!ti, !si)) - v (q (ti, si))) := by
          rw [← hks_eq]; exact hks_gt
        rw [hdiag_sum, inner_add_right] at hgt_diag
        by_cases hp1 : 0 < inner ℝ u (v (q (!ti, si)) - v (q (ti, si)))
        · rw [inner_sub_right] at hp1
          exact ⟨q (!ti, si), he1, by linarith⟩
        · have hp2 : 0 < inner ℝ u (v (q (ti, !si)) - v (q (ti, si))) := by linarith
          rw [inner_sub_right] at hp2
          exact ⟨q (ti, !si), he2, by linarith⟩
  -- Strong induction on the number of vertices strictly higher than i
  have hreach : ∀ k : ℕ, ∀ i : Fin n,
      (Finset.univ.filter (fun m => inner ℝ u (v i) < inner ℝ u (v m))).card = k →
      Relation.ReflTransGen (Edge v) i j0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hk
      by_cases hij : i = j0
      · subst hij; exact Relation.ReflTransGen.refl
      · obtain ⟨i', hei', hlt⟩ := hstep i hij
        have hss : Finset.univ.filter (fun m => inner ℝ u (v i') < inner ℝ u (v m)) ⊂
            Finset.univ.filter (fun m => inner ℝ u (v i) < inner ℝ u (v m)) :=
          (Finset.ssubset_iff_of_subset fun m hm =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hlt (Finset.mem_filter.mp hm).2⟩).mpr
            ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, by simp⟩
        have hcard_lt : (Finset.univ.filter (fun m => inner ℝ u (v i') < inner ℝ u (v m))).card < k := by
          rw [← hk]; exact Finset.card_lt_card hss
        exact Relation.ReflTransGen.head hei' (ih _ hcard_lt i' rfl)
  have hsymm : ∀ a b, Relation.ReflTransGen (Edge v) a b → Relation.ReflTransGen (Edge v) b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (edge_symm.mp hstep) ih
  intro i j
  exact (hreach _ i rfl).trans (hsymm j j0 (hreach _ j rfl))

end Polytope

/-! ### Section 6: Construction of the Zonotope Chart and Proof of H3 -/

lemma solve_H3 : OMA.R_mo_466455_R1_H2_R2.H3 := by
  classical
  intro n v hn hv hpara
  -- Step 1: Generator set G and enumeration g : Fin m → Space
  let G : Finset Space :=
    (Finset.univ.filter (fun p : Fin n × Fin n =>
      Edge v p.1 p.2 ∧ IsLexPos (v p.2 - v p.1))).image (fun p => v p.2 - v p.1)
  let m : ℕ := G.card
  let g : Fin m → Space := fun i => (G.equivFin.symm i).val
  have hg_inj : Function.Injective g := by
    intro i j h
    exact G.equivFin.symm.injective (Subtype.ext h)
  have hg_mem : ∀ i : Fin m, g i ∈ G := fun i => (G.equivFin.symm i).2
  have hg_edge : ∀ i : Fin m, ∃ a b : Fin n, Edge v a b ∧ IsLexPos (g i) ∧ v b - v a = g i := by
    intro i
    obtain ⟨⟨a, b⟩, hmem, heq⟩ := Finset.mem_image.mp (hg_mem i)
    have hf := (Finset.mem_filter.mp hmem).2
    exact ⟨a, b, hf.1, heq ▸ hf.2, heq⟩
  have hg_lex : ∀ i : Fin m, IsLexPos (g i) := fun i =>
    let ⟨_, _, _, hl, _⟩ := hg_edge i; hl
  have hg_ne : ∀ i : Fin m, g i ≠ 0 := fun i => isLexPos_ne_zero (hg_lex i)
  have hg_not_par : ∀ i j : Fin m, i ≠ j → ∀ c : ℝ, g j ≠ c • g i := by
    intro i j hij c hpar
    obtain ⟨a1, b1, he1, _, hv1⟩ := hg_edge i
    obtain ⟨a2, b2, he2, _, hv2⟩ := hg_edge j
    have hpar' : v b2 - v a2 = c • (v b1 - v a1) := by rw [hv1, hv2]; exact hpar
    rcases belt_parallel_edge hn hv hpara he1 he2 hpar' with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [hv1, hv2] at heq; exact hij (hg_inj heq.symm)
    · rw [hv1, hv2] at heq
      exact not_isLexPos_and_neg (hg_lex i) (heq ▸ hg_lex j)
  have edge_to_gen : ∀ a b : Fin n, Edge v a b →
      ∃! i : Fin m, v b - v a = g i ∨ v b - v a = - g i := by
    intro a b hab
    have hex : ∃ i : Fin m, v b - v a = g i ∨ v b - v a = - g i := by
      rcases isLexPos_or_neg (edge_vec_ne_zero hv hab) with hpos | hneg
      · have hmem : v b - v a ∈ G :=
          Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hpos⟩, rfl⟩
        refine ⟨G.equivFin ⟨v b - v a, hmem⟩, Or.inl ?_⟩
        simp [g]
      · have hneg' : IsLexPos (v a - v b) := by
          have : -(v b - v a) = v a - v b := by abel
          rwa [← this]
        have hmem : v a - v b ∈ G :=
          Finset.mem_image.mpr ⟨(b, a),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, edge_symm.mp hab, hneg'⟩, rfl⟩
        refine ⟨G.equivFin ⟨v a - v b, hmem⟩, Or.inr ?_⟩
        have : g (G.equivFin ⟨v a - v b, hmem⟩) = v a - v b := by simp [g]
        rw [this]; abel
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hji
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact hg_not_par j i hji 1 (by rw [one_smul, ← hi, hj])
    · exact hg_not_par j i hji (-1) (by rw [neg_one_smul, ← hj, hi])
    · exact hg_not_par j i hji (-1) (by rw [neg_one_smul, ← hj, hi, neg_neg])
    · exact hg_not_par j i hji 1 (by rw [one_smul]; linear_combination (norm := abel) hj.symm.trans hi)
  -- Step 2: Facets finset fs and per-facet chart (p f, q f, c f)
  let fs : Finset (Finset (Fin n)) := Finset.univ.filter (Facet v)
  have hfs_iff : ∀ f, f ∈ fs ↔ Facet v f := fun f => by simp [fs]
  have facet_chart_exists : ∀ f : fs,
      ∃ (p0 q0 : Fin m) (c0 : Bool × Bool → Fin n),
        p0 < q0 ∧ Function.Injective c0 ∧
        (∀ i, i ∈ f.val ↔ ∃ z, i = c0 z) ∧
        (∀ z i, (i ∈ f.val ∧ Edge v (c0 z) i) ↔ i = c0 (!z.1, z.2) ∨ i = c0 (z.1, !z.2)) ∧
        (∀ s, v (c0 (true, s)) - v (c0 (false, s)) = g p0) ∧
        (∀ t, v (c0 (t, true)) - v (c0 (t, false)) = g q0) := by
    intro f
    have hf : Facet v f.val := (hfs_iff f.val).mp f.2
    obtain ⟨a, b, c, d, hset, hab, hbc, hcd, hda, hsum⟩ := hpara f.val hf
    have hp := facet_para_props hv hf hset hab hbc hcd hda hsum
    have hq := quadMap_props hv hf hset hab hbc hcd hda hsum
    obtain ⟨r1, hr1, _⟩ := edge_to_gen a b hab
    obtain ⟨r2, hr2, _⟩ := edge_to_gen a d (edge_symm.mp hda)
    have hr12 : r1 ≠ r2 := by
      intro heq; subst heq
      rcases hr1 with h1 | h1 <;> rcases hr2 with h2 | h2
      · exact hp.2.2.1 1 (by rw [one_smul, h1, h2])
      · exact hp.2.2.1 (-1) (by rw [neg_one_smul, h1, h2])
      · exact hp.2.2.1 (-1) (by rw [neg_one_smul, h1, h2, neg_neg])
      · exact hp.2.2.1 1 (by rw [one_smul, h1, h2])
    let flip1 : Bool := decide (v b - v a = - g r1)
    let flip2 : Bool := decide (v d - v a = - g r2)
    let c1 : Bool × Bool → Fin n := fun z =>
      quadMap a b c d (xor z.1 flip1, xor z.2 flip2)
    have hc1_inj : Function.Injective c1 := by
      rintro ⟨t1, s1⟩ ⟨t2, s2⟩ h
      have h' := hq.1 h
      exact Prod.ext (xor_inj_left flip1 (congrArg Prod.fst h'))
        (xor_inj_left flip2 (congrArg Prod.snd h'))
    have hc1_mem : ∀ i, i ∈ f.val ↔ ∃ z, i = c1 z := by
      intro i
      rw [hq.2.1]
      constructor
      · rintro ⟨⟨t, s⟩, rfl⟩
        exact ⟨(xor t flip1, xor s flip2), by
          dsimp only [c1]; rw [xor_invol, xor_invol]⟩
      · rintro ⟨z, rfl⟩; exact ⟨_, rfl⟩
    have hc1_near : ∀ z i, (i ∈ f.val ∧ Edge v (c1 z) i) ↔
        i = c1 (!z.1, z.2) ∨ i = c1 (z.1, !z.2) := by
      rintro ⟨t, s⟩ i
      have h' := hq.2.2.1 (xor t flip1, xor s flip2) i
      have hb1 : (!(xor t flip1)) = xor (!t) flip1 := by cases t <;> cases flip1 <;> rfl
      have hb2 : (!(xor s flip2)) = xor (!s) flip2 := by cases s <;> cases flip2 <;> rfl
      dsimp only [c1]
      dsimp only at h'
      rw [← hb1, ← hb2]
      exact h'
    have hc1_dx : ∀ s, v (c1 (true, s)) - v (c1 (false, s)) = g r1 := by
      intro s
      dsimp only [c1]
      rw [hq.2.2.2, hq.2.2.2]
      rcases hr1 with h1 | h1
      · have hf1 : flip1 = false := by
          dsimp only [flip1]; rw [decide_eq_false_iff_not]
          intro hneg; exact not_isLexPos_and_neg (hg_lex r1) (by rw [← hneg, h1]; exact hg_lex r1)
        rw [hf1]; simp [h1]
      · have hf1 : flip1 = true := by simp [flip1, h1]
        rw [hf1]; simp; linear_combination (norm := abel) h1.symm
    have hc1_dy : ∀ t, v (c1 (t, true)) - v (c1 (t, false)) = g r2 := by
      intro t
      dsimp only [c1]
      rw [hq.2.2.2, hq.2.2.2]
      rcases hr2 with h2 | h2
      · have hf2 : flip2 = false := by
          dsimp only [flip2]; rw [decide_eq_false_iff_not]
          intro hneg; exact not_isLexPos_and_neg (hg_lex r2) (by rw [← hneg, h2]; exact hg_lex r2)
        rw [hf2]; simp [h2]
      · have hf2 : flip2 = true := by simp [flip2, h2]
        rw [hf2]; simp; linear_combination (norm := abel) h2.symm
    rcases lt_or_gt_of_ne hr12 with hlt | hgt
    · exact ⟨r1, r2, c1, hlt, hc1_inj, hc1_mem, hc1_near, hc1_dx, hc1_dy⟩
    · refine ⟨r2, r1, fun z => c1 (z.2, z.1), hgt, ?_, ?_, ?_, ?_, ?_⟩
      · intro z1 z2 h
        have h' := hc1_inj h
        exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
      · intro i; rw [hc1_mem]
        constructor
        · rintro ⟨⟨t, s⟩, rfl⟩; exact ⟨(s, t), rfl⟩
        · rintro ⟨⟨t, s⟩, rfl⟩; exact ⟨(s, t), rfl⟩
      · rintro ⟨t, s⟩ i
        rw [hc1_near (s, t) i, or_comm]
      · intro s; exact hc1_dy s
      · intro t; exact hc1_dx t
  let p : fs → Fin m := fun f => Classical.choose (facet_chart_exists f)
  let q : fs → Fin m := fun f => Classical.choose (Classical.choose_spec (facet_chart_exists f))
  let c : fs → Bool × Bool → Fin n := fun f =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (facet_chart_exists f)))
  have hchart_spec : ∀ f : fs,
      p f < q f ∧ Function.Injective (c f) ∧
      (∀ i, i ∈ f.val ↔ ∃ z, i = c f z) ∧
      (∀ z i, (i ∈ f.val ∧ Edge v (c f z) i) ↔ i = c f (!z.1, z.2) ∨ i = c f (z.1, !z.2)) ∧
      (∀ s, v (c f (true, s)) - v (c f (false, s)) = g (p f)) ∧
      (∀ t, v (c f (t, true)) - v (c f (t, false)) = g (q f)) := fun f =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (facet_chart_exists f)))
  -- Step 3: Outward normal for each facet f : fs, vertex signs b, facet constants k, representative edges r
  let uF : fs → Space := fun f => Classical.choose ((hfs_iff f.val).mp f.2).1
  let MF : fs → ℝ := fun f => Classical.choose (Classical.choose_spec ((hfs_iff f.val).mp f.2).1)
  have huF_ne : ∀ f : fs, uF f ≠ 0 := fun f =>
    (Classical.choose_spec (Classical.choose_spec ((hfs_iff f.val).mp f.2).1)).1
  have huF_spec : ∀ (f : fs) (i : Fin n),
      inner ℝ (uF f) (v i) ≤ MF f ∧ (i ∈ f.val ↔ inner ℝ (uF f) (v i) = MF f) := fun f =>
    (Classical.choose_spec (Classical.choose_spec ((hfs_iff f.val).mp f.2).1)).2
  let b : Fin n → Fin m → Bool := fun i j =>
    decide (∀ t : ℝ, 0 < t → v i + t • g j ∉ convexHull ℝ (Set.range v))
  let k : fs → Fin m → Bool := fun f j =>
    decide (0 < inner ℝ (uF f) (g j))
  let r : Fin m → Fin n × Fin n := fun j =>
    let a := Classical.choose (hg_edge j)
    let b' := Classical.choose (Classical.choose_spec (hg_edge j))
    (a, b')
  have hr_spec : ∀ j : Fin m, Edge v (r j).1 (r j).2 ∧ v (r j).2 - v (r j).1 = g j := by
    intro j
    have h := Classical.choose_spec (Classical.choose_spec (hg_edge j))
    exact ⟨h.1, h.2.2⟩
  -- Step 4: Verify all 12 conjuncts!
  refine ⟨m, fs, c, p, q, b, k, r, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. f ∈ fs ↔ Facet v f
  · exact hfs_iff
  -- 2. Function.Injective (c f)
  · exact fun f => (hchart_spec f).2.1
  -- 3. i ∈ f.val ↔ ∃ z, i = c f z
  · exact fun f => (hchart_spec f).2.2.1
  -- 4. Near neighbors in f
  · exact fun f => (hchart_spec f).2.2.2.1
  -- 5. p f < q f
  · exact fun f => (hchart_spec f).1
  -- 6. ∀ i j, i < j → ∃ f, i = p f ∧ j = q f
  · intro i j hij
    obtain ⟨F, hF, ⟨x1, y1, he1, hx1, hy1, hv1⟩, ⟨x2, y2, he2, hx2, hy2, hv2⟩⟩ :=
      exists_facet_of_pair hn hv hpara (hr_spec i).1 (hr_spec j).1
        (by rw [(hr_spec i).2, (hr_spec j).2]; exact hg_not_par i j hij.ne)
    rw [(hr_spec i).2] at hv1
    rw [(hr_spec j).2] at hv2
    let f : fs := ⟨F, (hfs_iff F).mpr hF⟩
    -- Any edge vector in f is ± g (p f) or ± g (q f)
    have edge_gen_in_f : ∀ (idx : Fin m) (x y : Fin n),
        Edge v x y → x ∈ f.val → y ∈ f.val → v y - v x = g idx → idx = p f ∨ idx = q f := by
      intro idx x y hexy hx hy hvxy
      obtain ⟨z1, rfl⟩ := (hchart_spec f).2.2.1 x |>.mp hx
      obtain ⟨z2, rfl⟩ := (hchart_spec f).2.2.1 y |>.mp hy
      have hadj := ((hchart_spec f).2.2.2.1 z1 (c f z2)).mp ⟨hy, hexy⟩
      rcases hadj with h1 | h2
      · have hz2 := (hchart_spec f).2.1 h1
        subst hz2
        rcases z1 with ⟨t1, s1⟩
        have hdx := (hchart_spec f).2.2.2.2.1 s1
        cases t1
        · left; exact hg_inj (hvxy.symm.trans hdx)
        · exfalso
          have hneg : g idx = - g (p f) := by
            rw [← hvxy, ← hdx]; simp [neg_sub]
          exact not_isLexPos_and_neg (hg_lex (p f)) (hneg ▸ hg_lex idx)
      · have hz2 := (hchart_spec f).2.1 h2
        subst hz2
        rcases z1 with ⟨t1, s1⟩
        have hdy := (hchart_spec f).2.2.2.2.2 t1
        cases s1
        · right; exact hg_inj (hvxy.symm.trans hdy)
        · exfalso
          have hneg : g idx = - g (q f) := by
            rw [← hvxy, ← hdy]; simp [neg_sub]
          exact not_isLexPos_and_neg (hg_lex (q f)) (hneg ▸ hg_lex idx)
    have hi_pq := edge_gen_in_f i x1 y1 he1 hx1 hy1 hv1
    have hj_pq := edge_gen_in_f j x2 y2 he2 hx2 hy2 hv2
    have hpq := (hchart_spec f).1
    refine ⟨f, ?_⟩
    rcases hi_pq with hi_eq | hi_eq <;> rcases hj_pq with hj_eq | hj_eq
    · exact absurd (hi_eq.trans hj_eq.symm) hij.ne
    · exact ⟨hi_eq, hj_eq⟩
    · omega
    · exact absurd (hi_eq.trans hj_eq.symm) hij.ne
  -- 7. Chart sign formula: b (c f (t, s)) j = if j = p f then t else if j = q f then s else k f j
  · intro f t s j
    have hmem_c : c f (t, s) ∈ f.val := ((hchart_spec f).2.2.1 _).mpr ⟨(t, s), rfl⟩
    by_cases hjp : j = p f
    · subst hjp
      simp only [↓reduceIte]
      have hedge : Edge v (c f (false, s)) (c f (true, s)) :=
        (((hchart_spec f).2.2.2.1 (false, s) (c f (true, s))).mpr (Or.inl rfl)).2
      have hvec : v (c f (true, s)) - v (c f (false, s)) = g (p f) :=
        (hchart_spec f).2.2.2.2.1 s
      cases t
      · dsimp only [b]
        rw [decide_eq_false_iff_not]
        push Not
        refine ⟨1, one_pos, ?_⟩
        have : v (c f (false, s)) + (1 : ℝ) • g (p f) = v (c f (true, s)) := by
          rw [one_smul, ← hvec]; abel
        rw [this]; exact subset_convexHull ℝ _ ⟨c f (true, s), rfl⟩
      · dsimp only [b]
        rw [decide_eq_true_iff]
        rw [← hvec]
        exact ray_out_of_edge hv hedge
    · simp only [hjp, ↓reduceIte]
      by_cases hjq : j = q f
      · subst hjq
        simp only [↓reduceIte]
        have hedge : Edge v (c f (t, false)) (c f (t, true)) :=
          (((hchart_spec f).2.2.2.1 (t, false) (c f (t, true))).mpr (Or.inr rfl)).2
        have hvec : v (c f (t, true)) - v (c f (t, false)) = g (q f) :=
          (hchart_spec f).2.2.2.2.2 t
        cases s
        · dsimp only [b]
          rw [decide_eq_false_iff_not]
          push Not
          refine ⟨1, one_pos, ?_⟩
          have : v (c f (t, false)) + (1 : ℝ) • g (q f) = v (c f (t, true)) := by
            rw [one_smul, ← hvec]; abel
          rw [this]; exact subset_convexHull ℝ _ ⟨c f (t, true), rfl⟩
        · dsimp only [b]
          rw [decide_eq_true_iff]
          rw [← hvec]
          exact ray_out_of_edge hv hedge
      · simp only [hjq, ↓reduceIte]
        have hne0 : inner ℝ (uF f) (g j) ≠ 0 := by
          intro h0
          obtain ⟨x, y, hexy, hx, hy, hvxy⟩ :=
            belt_ortho_facet_has_edge hn hv hpara (hr_spec j).1
              ((hfs_iff f.val).mp f.2) (huF_ne f) (huF_spec f)
              (by rw [(hr_spec j).2]; exact h0)
          rw [(hr_spec j).2] at hvxy
          obtain ⟨z1, rfl⟩ := (hchart_spec f).2.2.1 x |>.mp hx
          obtain ⟨z2, rfl⟩ := (hchart_spec f).2.2.1 y |>.mp hy
          have hadj := ((hchart_spec f).2.2.2.1 z1 (c f z2)).mp ⟨hy, hexy⟩
          rcases hadj with h1 | h2
          · have hz2 := (hchart_spec f).2.1 h1
            subst hz2
            rcases z1 with ⟨t1, s1⟩
            have hdx := (hchart_spec f).2.2.2.2.1 s1
            cases t1
            · exact hjp (hg_inj (hvxy.symm.trans hdx))
            · exact not_isLexPos_and_neg (hg_lex (p f))
                ((show g j = - g (p f) by rw [← hvxy, ← hdx]; simp [neg_sub]) ▸ hg_lex j)
          · have hz2 := (hchart_spec f).2.1 h2
            subst hz2
            rcases z1 with ⟨t1, s1⟩
            have hdy := (hchart_spec f).2.2.2.2.2 t1
            cases s1
            · exact hjq (hg_inj (hvxy.symm.trans hdy))
            · exact not_isLexPos_and_neg (hg_lex (q f))
                ((show g j = - g (q f) by rw [← hvxy, ← hdy]; simp [neg_sub]) ▸ hg_lex j)
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · have hk_f : k f j = false := by
            dsimp only [k]; rw [decide_eq_false_iff_not]; linarith
          rw [hk_f]
          dsimp only [b]; rw [decide_eq_false_iff_not]; push Not
          have := ray_in_of_facet_neg hn hv hpara (hr_spec j).1
            ((hfs_iff f.val).mp f.2) (huF_ne f) (huF_spec f)
            (by rw [(hr_spec j).2]; exact hlt) hmem_c
          rwa [(hr_spec j).2] at this
        · have hk_t : k f j = true := by
            dsimp only [k]; rw [decide_eq_true_iff]; exact hgt
          rw [hk_t]
          dsimp only [b]; rw [decide_eq_true_iff]
          intro τ hτ hmemP
          have hle := convexHull_inner_le (fun l => (huF_spec f l).1) hmemP
          rw [inner_add_right, real_inner_smul_right, (huF_spec f _).2.mp hmem_c] at hle
          nlinarith
  -- 8. ∀ i, Edge v (r i).1 (r i).2
  · exact fun j => (hr_spec j).1
  -- Helper for 9 and 10: OppStep preserving generator vector implies O!
  -- 9. ∀ f s, ReflTransGen O (r (p f)) (x f s)
  · intro f s
    let x (f : fs) (s : Bool) := (c f (false, s), c f (true, s))
    let y (f : fs) (t : Bool) := (c f (t, false), c f (t, true))
    let O (i j : Fin n × Fin n) := ∃ f s, (i = x f s ∧ j = x f (!s)) ∨ (i = y f s ∧ j = y f (!s))
    have hstep_to_O : ∀ (idx : Fin m) (e1 e2 : Fin n × Fin n),
        v e1.2 - v e1.1 = g idx → OppStep v e1 e2 → O e1 e2 := by
      intro idx e1 e2 hv1 ⟨F, hF, he1, h1a, h1b, he2, h2a, h2b, hne, hv21⟩
      let f' : fs := ⟨F, (hfs_iff F).mpr hF⟩
      have hv2 : v e2.2 - v e2.1 = g idx := hv21.trans hv1
      have classify : ∀ (e : Fin n × Fin n),
          Edge v e.1 e.2 → e.1 ∈ f'.val → e.2 ∈ f'.val → v e.2 - v e.1 = g idx →
          (idx = p f' ∧ ∃ s', e = x f' s') ∨ (idx = q f' ∧ ∃ t', e = y f' t') := by
        rintro ⟨u1, u2⟩ he hu1 hu2 hvu
        obtain ⟨z1, rfl⟩ := (hchart_spec f').2.2.1 u1 |>.mp hu1
        obtain ⟨z2, rfl⟩ := (hchart_spec f').2.2.1 u2 |>.mp hu2
        have hadj := ((hchart_spec f').2.2.2.1 z1 (c f' z2)).mp ⟨hu2, he⟩
        rcases hadj with h1 | h2
        · have hz2 := (hchart_spec f').2.1 h1
          subst hz2
          rcases z1 with ⟨t1, s1⟩
          have hdx := (hchart_spec f').2.2.2.2.1 s1
          cases t1
          · exact Or.inl ⟨hg_inj (hvu.symm.trans hdx), s1, rfl⟩
          · exfalso
            exact not_isLexPos_and_neg (hg_lex (p f'))
              ((show g idx = - g (p f') by rw [← hvu, ← hdx]; simp [neg_sub]) ▸ hg_lex idx)
        · have hz2 := (hchart_spec f').2.1 h2
          subst hz2
          rcases z1 with ⟨t1, s1⟩
          have hdy := (hchart_spec f').2.2.2.2.2 t1
          cases s1
          · exact Or.inr ⟨hg_inj (hvu.symm.trans hdy), t1, rfl⟩
          · exfalso
            exact not_isLexPos_and_neg (hg_lex (q f'))
              ((show g idx = - g (q f') by rw [← hvu, ← hdy]; simp [neg_sub]) ▸ hg_lex idx)
      have hc1 := classify e1 he1 h1a h1b hv1
      have hc2 := classify e2 he2 h2a h2b hv2
      have hpq := (hchart_spec f').1
      rcases hc1 with ⟨hp1, s1, rfl⟩ | ⟨hq1, t1, rfl⟩ <;>
        rcases hc2 with ⟨hp2, s2, rfl⟩ | ⟨hq2, t2, rfl⟩
      · have hs : s2 = !s1 := by
          cases s1 <;> cases s2 <;> simp_all
        exact ⟨f', s1, Or.inl ⟨rfl, hs ▸ rfl⟩⟩
      · omega
      · omega
      · have ht : t2 = !t1 := by
          cases t1 <;> cases t2 <;> simp_all
        exact ⟨f', t1, Or.inr ⟨rfl, ht ▸ rfl⟩⟩
    have hlift : ∀ (idx : Fin m) (e1 e2 : Fin n × Fin n),
        v e1.2 - v e1.1 = g idx →
        Relation.ReflTransGen (OppStep v) e1 e2 →
        Relation.ReflTransGen O e1 e2 := by
      intro idx e1 e2 hv1 hwalk
      induction hwalk with
      | refl => exact Relation.ReflTransGen.refl
      | tail hpre hst ih =>
        rename_i mid dst
        have hvmid : v mid.2 - v mid.1 = g idx := by
          have hpres : ∀ a b, Relation.ReflTransGen (OppStep v) a b → v b.2 - v b.1 = v a.2 - v a.1 := by
            intro a b hab
            induction hab with
            | refl => rfl
            | tail _ hs ih' =>
              obtain ⟨_, _, _, _, _, _, _, _, _, hveq⟩ := hs
              exact hveq.trans ih'
          exact (hpres e1 mid hpre).trans hv1
        exact Relation.ReflTransGen.tail ih (hstep_to_O idx mid dst hvmid hst)
    have hex_edge : Edge v (c f (false, s)) (c f (true, s)) :=
      (((hchart_spec f).2.2.2.1 (false, s) (c f (true, s))).mpr (Or.inl rfl)).2
    have hpar : v (c f (true, s)) - v (c f (false, s)) = (1 : ℝ) • (v (r (p f)).2 - v (r (p f)).1) := by
      rw [one_smul, (hr_spec (p f)).2, (hchart_spec f).2.2.2.2.1 s]
    rcases belt_parallel_edge hn hv hpara (hr_spec (p f)).1 hex_edge hpar with
      ⟨_, hwalk⟩ | ⟨hneg, _⟩
    · exact hlift (p f) (r (p f)) (x f s) (hr_spec (p f)).2 hwalk
    · exfalso
      rw [(hr_spec (p f)).2, (hchart_spec f).2.2.2.2.1 s] at hneg
      exact not_isLexPos_and_neg (hg_lex (p f)) (hneg ▸ hg_lex (p f))
  -- 10. ∀ f t, ReflTransGen O (r (q f)) (y f t)
  · intro f t
    let x (f : fs) (s : Bool) := (c f (false, s), c f (true, s))
    let y (f : fs) (t : Bool) := (c f (t, false), c f (t, true))
    let O (i j : Fin n × Fin n) := ∃ f s, (i = x f s ∧ j = x f (!s)) ∨ (i = y f s ∧ j = y f (!s))
    have hstep_to_O : ∀ (idx : Fin m) (e1 e2 : Fin n × Fin n),
        v e1.2 - v e1.1 = g idx → OppStep v e1 e2 → O e1 e2 := by
      intro idx e1 e2 hv1 ⟨F, hF, he1, h1a, h1b, he2, h2a, h2b, hne, hv21⟩
      let f' : fs := ⟨F, (hfs_iff F).mpr hF⟩
      have hv2 : v e2.2 - v e2.1 = g idx := hv21.trans hv1
      have classify : ∀ (e : Fin n × Fin n),
          Edge v e.1 e.2 → e.1 ∈ f'.val → e.2 ∈ f'.val → v e.2 - v e.1 = g idx →
          (idx = p f' ∧ ∃ s', e = x f' s') ∨ (idx = q f' ∧ ∃ t', e = y f' t') := by
        rintro ⟨u1, u2⟩ he hu1 hu2 hvu
        obtain ⟨z1, rfl⟩ := (hchart_spec f').2.2.1 u1 |>.mp hu1
        obtain ⟨z2, rfl⟩ := (hchart_spec f').2.2.1 u2 |>.mp hu2
        have hadj := ((hchart_spec f').2.2.2.1 z1 (c f' z2)).mp ⟨hu2, he⟩
        rcases hadj with h1 | h2
        · have hz2 := (hchart_spec f').2.1 h1
          subst hz2
          rcases z1 with ⟨t1, s1⟩
          have hdx := (hchart_spec f').2.2.2.2.1 s1
          cases t1
          · exact Or.inl ⟨hg_inj (hvu.symm.trans hdx), s1, rfl⟩
          · exfalso
            exact not_isLexPos_and_neg (hg_lex (p f'))
              ((show g idx = - g (p f') by rw [← hvu, ← hdx]; simp [neg_sub]) ▸ hg_lex idx)
        · have hz2 := (hchart_spec f').2.1 h2
          subst hz2
          rcases z1 with ⟨t1, s1⟩
          have hdy := (hchart_spec f').2.2.2.2.2 t1
          cases s1
          · exact Or.inr ⟨hg_inj (hvu.symm.trans hdy), t1, rfl⟩
          · exfalso
            exact not_isLexPos_and_neg (hg_lex (q f'))
              ((show g idx = - g (q f') by rw [← hvu, ← hdy]; simp [neg_sub]) ▸ hg_lex idx)
      have hc1 := classify e1 he1 h1a h1b hv1
      have hc2 := classify e2 he2 h2a h2b hv2
      have hpq := (hchart_spec f').1
      rcases hc1 with ⟨hp1, s1, rfl⟩ | ⟨hq1, t1, rfl⟩ <;>
        rcases hc2 with ⟨hp2, s2, rfl⟩ | ⟨hq2, t2, rfl⟩
      · have hs : s2 = !s1 := by
          cases s1 <;> cases s2 <;> simp_all
        exact ⟨f', s1, Or.inl ⟨rfl, hs ▸ rfl⟩⟩
      · omega
      · omega
      · have ht : t2 = !t1 := by
          cases t1 <;> cases t2 <;> simp_all
        exact ⟨f', t1, Or.inr ⟨rfl, ht ▸ rfl⟩⟩
    have hlift : ∀ (idx : Fin m) (e1 e2 : Fin n × Fin n),
        v e1.2 - v e1.1 = g idx →
        Relation.ReflTransGen (OppStep v) e1 e2 →
        Relation.ReflTransGen O e1 e2 := by
      intro idx e1 e2 hv1 hwalk
      induction hwalk with
      | refl => exact Relation.ReflTransGen.refl
      | tail hpre hst ih =>
        rename_i mid dst
        have hvmid : v mid.2 - v mid.1 = g idx := by
          have hpres : ∀ a b, Relation.ReflTransGen (OppStep v) a b → v b.2 - v b.1 = v a.2 - v a.1 := by
            intro a b hab
            induction hab with
            | refl => rfl
            | tail _ hs ih' =>
              obtain ⟨_, _, _, _, _, _, _, _, _, hveq⟩ := hs
              exact hveq.trans ih'
          exact (hpres e1 mid hpre).trans hv1
        exact Relation.ReflTransGen.tail ih (hstep_to_O idx mid dst hvmid hst)
    have hex_edge : Edge v (c f (t, false)) (c f (t, true)) :=
      (((hchart_spec f).2.2.2.1 (t, false) (c f (t, true))).mpr (Or.inr rfl)).2
    have hpar : v (c f (t, true)) - v (c f (t, false)) = (1 : ℝ) • (v (r (q f)).2 - v (r (q f)).1) := by
      rw [one_smul, (hr_spec (q f)).2, (hchart_spec f).2.2.2.2.2 t]
    rcases belt_parallel_edge hn hv hpara (hr_spec (q f)).1 hex_edge hpar with
      ⟨_, hwalk⟩ | ⟨hneg, _⟩
    · exact hlift (q f) (r (q f)) (y f t) (hr_spec (q f)).2 hwalk
    · exfalso
      rw [(hr_spec (q f)).2, (hchart_spec f).2.2.2.2.2 t] at hneg
      exact not_isLexPos_and_neg (hg_lex (q f)) (hneg ▸ hg_lex (q f))
  -- 11. Connectedness of the facet-edge graph
  · intro i j
    have hedge_to_adj : ∀ a b : Fin n, Edge v a b →
        ∃ (f : fs) (z : Bool × Bool), a = c f z ∧ (b = c f (!z.1, z.2) ∨ b = c f (z.1, !z.2)) := by
      intro a b hab
      obtain ⟨F, _, hF, _, _, haF, hbF, _, _, _⟩ := two_facets_of_edge hn hv hpara hab
      let f : fs := ⟨F, (hfs_iff F).mpr hF⟩
      obtain ⟨z, rfl⟩ := ((hchart_spec f).2.2.1 a).mp haF
      exact ⟨f, z, rfl, ((hchart_spec f).2.2.2.1 z b).mp ⟨hbF, hab⟩⟩
    exact Relation.ReflTransGen.mono hedge_to_adj i j (edge_connected hn hv hpara i j)
  -- 12. Equal opposite edge lengths
  · intro f
    constructor
    · change dist (v (c f (false, false))) (v (c f (true, false))) =
        dist (v (c f (false, true))) (v (c f (true, true)))
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (v (c f (false, false))),
        norm_sub_rev (v (c f (false, true))),
        (hchart_spec f).2.2.2.2.1 false, (hchart_spec f).2.2.2.2.1 true]
    · change dist (v (c f (false, false))) (v (c f (false, true))) =
        dist (v (c f (true, false))) (v (c f (true, true)))
      rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (v (c f (false, false))),
        norm_sub_rev (v (c f (true, false))),
        (hchart_spec f).2.2.2.2.2 false, (hchart_spec f).2.2.2.2.2 true]

end OMA.Sol466455H3

theorem OMA.solution : OMA.R_mo_466455_R1_H2_R2.H3 :=
  OMA.Sol466455H3.solve_H3
