import OMAStatements.S_floating_body_homothety_conjecture

-- Reduction floating-body-homothety-conjecture.R1 of the floating-body homothety conjecture for centrally symmetric convex bodies
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_floating_body_homothety_conjecture_R1

open MeasureTheory
open scoped Pointwise
open OMA.S_floating_body_homothety_conjecture (floatingBody)

-- Settled case (arXiv:2612.31613): normalized unit-area origin-symmetric planar convex body
-- with a reflection axis that is homothetic to a floating body is a linear image of the unit disk.
def H1 : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin 2))),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (∀ y ∈ K, -y ∈ K) → volume K = 1 →
    (∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ ∀ y ∈ K, y - (2 * inner ℝ y u) • u ∈ K) →
    (∃ t : ENNReal, 0 < t ∧ t < 1 / 2 ∧
      ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
        floatingBody K t = (fun y => lam • y) '' K) →
    ∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      K = L '' Metric.closedBall 0 1

-- Open planar symmetry core: every normalized unit-area origin-symmetric planar convex body
-- homothetic to a floating body has a reflection axis (feeding directly into H1).
def H2 : Prop :=
  ∀ (K : Set (EuclideanSpace ℝ (Fin 2))),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (∀ y ∈ K, -y ∈ K) → volume K = 1 →
    (∃ t : ENNReal, 0 < t ∧ t < 1 / 2 ∧
      ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
        floatingBody K t = (fun y => lam • y) '' K) →
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ ∀ y ∈ K, y - (2 * inner ℝ y u) • u ∈ K

-- Open higher-dimensional core (n >= 3): normalized unit-volume origin-symmetric convex body
-- homothetic to a floating body is a linear image of the Euclidean unit ball.
def H3 : Prop :=
  ∀ (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin n))),
    3 ≤ n → Convex ℝ K → IsCompact K → (interior K).Nonempty →
    (∀ y ∈ K, -y ∈ K) → volume K = 1 →
    (∃ t : ENNReal, 0 < t ∧ t < 1 / 2 ∧
      ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
        floatingBody K t = (fun y => lam • y) '' K) →
    ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      K = L '' Metric.closedBall 0 1

section Helpers

/-! ### Part 1: Translation, Negation, and Scaling Equivariance of `floatingBody` -/

private lemma volume_translate_image {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume ((fun y => v + y) '' S) = volume S := by
  have himg : (fun y => v + y) '' S = (fun y => -v + y) ⁻¹' S := by
    ext z
    simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨y, hy, h⟩ => by rwa [← h, neg_add_cancel_left],
      fun hz => ⟨-v + z, hz, add_neg_cancel_left v z⟩⟩
  rw [himg]
  exact measure_preimage_add volume (-v) S

private lemma floatingBody_translate {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (K : Set (EuclideanSpace ℝ (Fin n))) (t : ENNReal) :
    floatingBody ((fun y => v + y) '' K) t = (fun y => v + y) '' floatingBody K t := by
  ext z
  simp only [floatingBody, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro hz
    refine ⟨-v + z, ?_, add_neg_cancel_left v z⟩
    intro u hu a hvol
    have hinter : ((fun y => v + y) '' K) ∩ {y | a + inner ℝ v u ≤ inner ℝ y u} =
        (fun y => v + y) '' (K ∩ {y | a ≤ inner ℝ y u}) := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨y, hyK, rfl⟩, hle⟩
        refine ⟨y, ⟨hyK, ?_⟩, rfl⟩
        rw [inner_add_left] at hle
        linarith
      · rintro ⟨y, ⟨hyK, hle⟩, rfl⟩
        refine ⟨⟨y, hyK, rfl⟩, ?_⟩
        rw [inner_add_left]
        linarith
    have hvol' : volume (((fun y => v + y) '' K) ∩ {y | a + inner ℝ v u ≤ inner ℝ y u}) ≤ t := by
      rw [hinter, volume_translate_image]
      exact hvol
    have hle := hz u hu (a + inner ℝ v u) hvol'
    rw [inner_add_left, inner_neg_left]
    linarith
  · rintro ⟨w, hw, rfl⟩ u hu a hvol
    have hinter : ((fun y => v + y) '' K) ∩ {y | a ≤ inner ℝ y u} =
        (fun y => v + y) '' (K ∩ {y | a - inner ℝ v u ≤ inner ℝ y u}) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨y, hyK, rfl⟩, hle⟩
        refine ⟨y, ⟨hyK, ?_⟩, rfl⟩
        rw [inner_add_left] at hle
        linarith
      · rintro ⟨y, ⟨hyK, hle⟩, rfl⟩
        refine ⟨⟨y, hyK, rfl⟩, ?_⟩
        rw [inner_add_left]
        linarith
    rw [hinter, volume_translate_image] at hvol
    have hle := hw u hu (a - inner ℝ v u) hvol
    rw [inner_add_left]
    linarith

private lemma floatingBody_neg_mem {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hsym : ∀ y ∈ K, -y ∈ K) {t : ENNReal} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ floatingBody K t) :
    -z ∈ floatingBody K t := by
  intro u hu a hvol
  have hneg_u : -u ≠ 0 := neg_ne_zero.mpr hu
  have hinter : K ∩ {y | a ≤ inner ℝ y (-u)} = (-1 : ℝ) • (K ∩ {y | a ≤ inner ℝ y u}) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_smul_set, neg_one_smul]
    constructor
    · rintro ⟨hyK, hle⟩
      refine ⟨-y, ⟨hsym y hyK, ?_⟩, neg_neg y⟩
      rwa [inner_neg_left, ← inner_neg_right]
    · rintro ⟨w, ⟨hwK, hle⟩, rfl⟩
      refine ⟨hsym w hwK, ?_⟩
      rwa [inner_neg_left, inner_neg_right, neg_neg]
  have hvol' : volume (K ∩ {y | a ≤ inner ℝ y (-u)}) ≤ t := by
    rw [hinter, Measure.addHaar_smul]
    simpa using hvol
  have hle := hz (-u) hneg_u a hvol'
  rwa [inner_neg_left, ← inner_neg_right]

private lemma volume_smul_image {n : ℕ} {s : ℝ} (hs : 0 < s)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume ((fun y => s • y) '' S) = ENNReal.ofReal (s ^ n) * volume S := by
  have himg : (fun y => s • y) '' S = s • S := rfl
  rw [himg, Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hs n)]

private lemma floatingBody_smul {n : ℕ} {s : ℝ} (hs : 0 < s)
    (K : Set (EuclideanSpace ℝ (Fin n))) (t : ENNReal) :
    floatingBody ((fun y => s • y) '' K) (ENNReal.ofReal (s ^ n) * t) =
      (fun y => s • y) '' floatingBody K t := by
  ext z
  simp only [floatingBody, Set.mem_ofPred_eq, Set.mem_image]
  have hsne : s ≠ 0 := ne_of_gt hs
  have hspow_pos : 0 < s ^ n := pow_pos hs n
  have hofReal_ne : ENNReal.ofReal (s ^ n) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hofReal_top : ENNReal.ofReal (s ^ n) ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · intro hz
    refine ⟨s⁻¹ • z, ?_, smul_inv_smul₀ hsne z⟩
    intro u hu a hvol
    have hinter : ((fun y => s • y) '' K) ∩ {y | s * a ≤ inner ℝ y u} =
        (fun y => s • y) '' (K ∩ {y | a ≤ inner ℝ y u}) := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨y, hyK, rfl⟩, hle⟩
        refine ⟨y, ⟨hyK, ?_⟩, rfl⟩
        rw [real_inner_smul_left] at hle
        exact le_of_mul_le_mul_left hle hs
      · rintro ⟨y, ⟨hyK, hle⟩, rfl⟩
        refine ⟨⟨y, hyK, rfl⟩, ?_⟩
        rw [real_inner_smul_left]
        exact mul_le_mul_of_nonneg_left hle (le_of_lt hs)
    have hvol' : volume (((fun y => s • y) '' K) ∩ {y | s * a ≤ inner ℝ y u}) ≤
        ENNReal.ofReal (s ^ n) * t := by
      rw [hinter, volume_smul_image hs]
      gcongr
    have hle := hz u hu (s * a) hvol'
    rw [real_inner_smul_left]
    have hmul : s * (s⁻¹ * inner ℝ z u) ≤ s * a := by
      rw [← mul_assoc, mul_inv_cancel₀ hsne, one_mul]
      exact hle
    exact le_of_mul_le_mul_left hmul hs
  · rintro ⟨w, hw, rfl⟩ u hu a hvol
    have hinter : ((fun y => s • y) '' K) ∩ {y | a ≤ inner ℝ y u} =
        (fun y => s • y) '' (K ∩ {y | s⁻¹ * a ≤ inner ℝ y u}) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨y, hyK, rfl⟩, hle⟩
        refine ⟨y, ⟨hyK, ?_⟩, rfl⟩
        rw [real_inner_smul_left] at hle
        have : s * (s⁻¹ * a) ≤ s * inner ℝ y u := by
          rw [← mul_assoc, mul_inv_cancel₀ hsne, one_mul]; exact hle
        exact le_of_mul_le_mul_left this hs
      · rintro ⟨y, ⟨hyK, hle⟩, rfl⟩
        refine ⟨⟨y, hyK, rfl⟩, ?_⟩
        rw [real_inner_smul_left]
        have := mul_le_mul_of_nonneg_left hle (le_of_lt hs)
        rwa [← mul_assoc, mul_inv_cancel₀ hsne, one_mul] at this
    rw [hinter, volume_smul_image hs] at hvol
    have hvol' : volume (K ∩ {y | s⁻¹ * a ≤ inner ℝ y u}) ≤ t := by
      have hmul : (ENNReal.ofReal (s ^ n))⁻¹ * (ENNReal.ofReal (s ^ n) * volume (K ∩ {y | s⁻¹ * a ≤ inner ℝ y u})) ≤
          (ENNReal.ofReal (s ^ n))⁻¹ * (ENNReal.ofReal (s ^ n) * t) := by gcongr
      rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hofReal_ne hofReal_top,
        one_mul, one_mul] at hmul
    have hle := hw u hu (s⁻¹ * a) hvol'
    rw [real_inner_smul_left]
    have := mul_le_mul_of_nonneg_left hle (le_of_lt hs)
    rwa [← mul_assoc, mul_inv_cancel₀ hsne, one_mul] at this

/-! ### Part 2: Homothety Center-Pinning Theorem (`x = 0`) -/

private lemma homothety_center_eq_zero {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact K) (hne : K.Nonempty) (hsym : ∀ y ∈ K, -y ∈ K)
    {t : ENNReal} {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (heq : floatingBody K t = (fun y => x + lam • y) '' K) :
    x = 0 := by
  let T : Set (EuclideanSpace ℝ (Fin n)) := (fun y => lam • y) '' K
  have hT_ne : T.Nonempty := hne.image _
  have hT_comp : IsCompact T := hcomp.image (continuous_const_smul lam)
  have hT_sym : ∀ z ∈ T, -z ∈ T := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, hsym y hy, smul_neg lam y⟩
  have hstep : ∀ z ∈ T, (2 : ℝ) • x + z ∈ T := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hmem1 : x + lam • y ∈ floatingBody K t := by
      rw [heq]; exact ⟨y, hy, rfl⟩
    have hmem2 : -(x + lam • y) ∈ floatingBody K t := floatingBody_neg_mem hsym hmem1
    rw [heq] at hmem2
    obtain ⟨y', hy', hy'eq⟩ := hmem2
    have hneg : -(lam • y') ∈ T := hT_sym (lam • y') ⟨y', hy', rfl⟩
    have hcalc : (2 : ℝ) • x + lam • y = -(lam • y') := by
      have h : x + lam • y' = -(x + lam • y) := hy'eq
      have hsum : (2 : ℝ) • x + lam • y + lam • y' = 0 := by
        calc (2 : ℝ) • x + lam • y + lam • y'
            = (x + lam • y) + (x + lam • y') := by module
          _ = (x + lam • y) + -(x + lam • y) := by rw [h]
          _ = 0 := add_neg_cancel _
      exact eq_neg_of_add_eq_zero_left hsum
    rwa [hcalc]
  obtain ⟨z0, hz0⟩ := hT_ne
  have hiter : ∀ k : ℕ, ((2 * k : ℕ) : ℝ) • x + z0 ∈ T := by
    intro k
    induction k with
    | zero => simpa using hz0
    | succ k ih =>
      have h := hstep _ ih
      have hrew : (2 : ℝ) • x + (((2 * k : ℕ) : ℝ) • x + z0) =
          (((2 * (k + 1) : ℕ) : ℝ) • x) + z0 := by
        push_cast
        module
      rwa [hrew] at h
  by_contra hx0
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨R, hR⟩ := hT_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨k, hk⟩ := exists_nat_gt ((R + ‖z0‖) / (2 * ‖x‖))
  have hmem := hiter k
  have hnorm_le : ‖(((2 * k : ℕ) : ℝ) • x) + z0‖ ≤ R := by
    have := hR hmem
    simpa [Metric.mem_closedBall, dist_zero_right] using this
  have hnorm_ge : ‖(((2 * k : ℕ) : ℝ) • x)‖ - ‖z0‖ ≤ ‖(((2 * k : ℕ) : ℝ) • x) + z0‖ := by
    have htri := norm_add_le ((((2 * k : ℕ) : ℝ) • x) + z0) (-z0)
    simp only [add_neg_cancel_right, norm_neg] at htri
    linarith
  have hsmul_norm : ‖(((2 * k : ℕ) : ℝ) • x)‖ = 2 * (k : ℝ) * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    push_cast; ring
  have hk' : R + ‖z0‖ < 2 * (k : ℝ) * ‖x‖ := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * ‖x‖)).mp hk
    linarith
  linarith

/-! ### Part 3: Hahn–Banach Inclusion and Strict Contraction (`0 < lam < 1`) -/

private lemma floatingBody_subset {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hne : K.Nonempty) (t : ENNReal) :
    floatingBody K t ⊆ K := by
  intro z hz
  by_contra hzK
  obtain ⟨f, a, hfz, hfa⟩ := geometric_hahn_banach_point_closed hconv hcomp.isClosed hzK
  let u : EuclideanSpace ℝ (Fin n) := -((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f)
  have hfu : ∀ y : EuclideanSpace ℝ (Fin n), inner ℝ y u = -f y := by
    intro y
    dsimp only [u]
    rw [inner_neg_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hu0 : u ≠ 0 := by
    intro hu
    obtain ⟨y0, hy0⟩ := hne
    have h1 := hfa y0 hy0
    have hz0 : -f z = 0 := by rw [← hfu z, hu, inner_zero_right]
    have hy0' : -f y0 = 0 := by rw [← hfu y0, hu, inner_zero_right]
    linarith
  have hempty : K ∩ {y | -a ≤ inner ℝ y u} = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hyK
    have := hfa y hyK
    rw [hfu y]
    linarith
  have hvol : volume (K ∩ {y | -a ≤ inner ℝ y u}) ≤ t := by
    rw [hempty, measure_empty]
    exact zero_le
  have hle := hz u hu0 (-a) hvol
  rw [hfu z] at hle
  linarith

private lemma volume_hyperplane_eq_zero {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0)
    (M : ℝ) :
    volume ({y : EuclideanSpace ℝ (Fin n) | inner ℝ y u = M}) = 0 := by
  let φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := (innerSL ℝ u).toLinearMap
  have hφ : ∀ y, φ y = inner ℝ u y := fun _ => rfl
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker φ
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hu_mem : u ∈ H := by rw [htop]; trivial
    have h0 : inner ℝ u u = 0 := hu_mem
    exact hu (inner_self_eq_zero.mp h0)
  have hH_vol : volume (H : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
    Measure.addHaar_submodule volume H hH_ne_top
  let p : EuclideanSpace ℝ (Fin n) := (M / ‖u‖ ^ 2) • u
  have hp : inner ℝ p u = M := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    exact div_mul_cancel₀ M hnorm
  have heq : ({y : EuclideanSpace ℝ (Fin n) | inner ℝ y u = M}) =
      (fun y => p + y) '' (H : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, H, LinearMap.mem_ker, hφ]
    constructor
    · intro hy
      refine ⟨-p + y, ?_, add_neg_cancel_left p y⟩
      rw [real_inner_comm, inner_add_left, inner_neg_left, hp, hy]
      ring
    · rintro ⟨w, hw, rfl⟩
      rw [inner_add_left, hp, real_inner_comm, hw, add_zero]
  rw [heq, volume_translate_image, hH_vol]

private lemma floatingBody_ssubset {n : ℕ} (hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact K) (hne : K.Nonempty) {t : ENNReal} (ht : 0 < t) :
    ∃ p ∈ K, p ∉ floatingBody K t := by
  let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have hu : u ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, by omega⟩) h
    simp [u] at h0
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) => inner ℝ y u) :=
    continuous_id.inner continuous_const
  obtain ⟨p, hpK, hpmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  set M : ℝ := inner ℝ p u
  let S : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k => K ∩ {y | M - 1 / ((k : ℝ) + 1) ≤ inner ℝ y u}
  have hS_meas : ∀ k, NullMeasurableSet (S k) volume := fun k =>
    (hcomp.isClosed.inter (isClosed_le continuous_const hcont)).measurableSet.nullMeasurableSet
  have hS_anti : Antitone S := by
    intro k1 k2 h12 y ⟨hyK, hy⟩
    refine ⟨hyK, ?_⟩
    change M - 1 / ((k2 : ℝ) + 1) ≤ inner ℝ y u at hy
    change M - 1 / ((k1 : ℝ) + 1) ≤ inner ℝ y u
    have hfrac : (1 : ℝ) / ((k2 : ℝ) + 1) ≤ 1 / ((k1 : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (k1 : ℝ) ≤ (k2 : ℝ) := Nat.cast_le.mpr h12
      linarith
    linarith
  have hS0_fin : volume (S 0) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hcomp.measure_lt_top)
  have hInter_sub : (⋂ k : ℕ, S k) ⊆ {y : EuclideanSpace ℝ (Fin n) | inner ℝ y u = M} := by
    intro y hy
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, S] at hy
    have hyK : y ∈ K := (hy 0).1
    have hle : inner ℝ y u ≤ M := hpmax hyK
    have hge : M ≤ inner ℝ y u := by
      by_contra hlt
      push Not at hlt
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (M - inner ℝ y u))
      have hpos : 0 < M - inner ℝ y u := by linarith
      have hk' : 1 / ((k : ℝ) + 1) < M - inner ℝ y u := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have := (div_lt_iff₀ hpos).mp hk
        nlinarith
      have hky := (hy k).2
      linarith
    exact le_antisymm hle hge
  have hInter_vol : volume (⋂ k : ℕ, S k) = 0 :=
    measure_mono_null hInter_sub (volume_hyperplane_eq_zero hu M)
  have htend := tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, hS0_fin⟩
  rw [hInter_vol] at htend
  have hev := (ENNReal.tendsto_atTop_zero.mp htend) t ht
  obtain ⟨k, hk⟩ := hev
  refine ⟨p, hpK, ?_⟩
  intro hp_mem
  have hle := hp_mem u hu (M - 1 / ((k : ℝ) + 1)) (hk k le_rfl)
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith

private lemma homothety_lam_lt_one {n : ℕ} (hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hne : K.Nonempty) (hsym : ∀ y ∈ K, -y ∈ K)
    {t : ENNReal} (ht : 0 < t) {lam : ℝ} (hlam : 0 < lam)
    (heq : floatingBody K t = (fun y => lam • y) '' K) :
    lam < 1 := by
  by_contra hge
  push Not at hge
  obtain ⟨y0, hy0⟩ := hne
  have h0K : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := by
    have hmem := hconv hy0 (hsym y0 hy0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hcalc : (1 / 2 : ℝ) • y0 + (1 / 2 : ℝ) • (-y0) = 0 := by
      rw [smul_neg, add_neg_cancel]
    rwa [hcalc] at hmem
  obtain ⟨p, hpK, hp_not⟩ := floatingBody_ssubset hn hcomp ⟨y0, hy0⟩ ht
  apply hp_not
  rw [heq]
  have hinv_le : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
  have hinv_nonneg : 0 ≤ lam⁻¹ := inv_nonneg.mpr (le_of_lt hlam)
  have hmem : lam⁻¹ • p ∈ K := by
    have h := hconv h0K hpK (by linarith : 0 ≤ 1 - lam⁻¹) hinv_nonneg (by ring)
    simpa using h
  exact ⟨lam⁻¹ • p, hmem, smul_inv_smul₀ (ne_of_gt hlam) p⟩

/-! ### Part 4: Unconditional `n = 0` and `n = 1` Discharge -/

private lemma ellipsoid_of_dim_zero {K : Set (EuclideanSpace ℝ (Fin 0))}
    (hint : (interior K).Nonempty) :
    ∃ f : EuclideanSpace ℝ (Fin 0) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 0),
      K = f '' Metric.closedBall 0 1 := by
  refine ⟨AffineMap.id ℝ (EuclideanSpace ℝ (Fin 0)), ?_⟩
  obtain ⟨x0, hx0⟩ := hint
  have hx0K : x0 ∈ K := interior_subset hx0
  ext y
  simp only [AffineMap.id_apply, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro _
    exact ⟨0, by simp, Subsingleton.elim _ _⟩
  · rintro ⟨_, _, _⟩
    rwa [Subsingleton.elim y x0]

private lemma ellipsoid_of_dim_one {K : Set (EuclideanSpace ℝ (Fin 1))}
    (hconv : Convex ℝ K) (hcomp : IsCompact K) (hint : (interior K).Nonempty)
    {c : EuclideanSpace ℝ (Fin 1)} (hsym : ∀ y ∈ K, (2 : ℝ) • c - y ∈ K) :
    ∃ f : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1),
      K = f '' Metric.closedBall 0 1 := by
  let K0 : Set (EuclideanSpace ℝ (Fin 1)) := (fun y => -c + y) '' K
  have hK0_conv : Convex ℝ K0 := hconv.translate (-c)
  have hK0_comp : IsCompact K0 := hcomp.image (continuous_const_add (-c))
  have hK0_sym : ∀ y ∈ K0, -y ∈ K0 := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(2 : ℝ) • c - y, hsym y hy, ?_⟩
    module
  obtain ⟨w0, hw0⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w0 hw0
  have hK0_ne : K0.Nonempty := ⟨-c + w0, w0, interior_subset hw0, rfl⟩
  let S : Set ℝ := (EuclideanSpace.proj (0 : Fin 1)) '' K0
  have hS_comp : IsCompact S := hK0_comp.image (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hS_ne : S.Nonempty := hK0_ne.image _
  have hS_sym : ∀ r ∈ S, -r ∈ S := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, hK0_sym y hy, map_neg _ y⟩
  have hS_conv : Convex ℝ S := hK0_conv.linear_image (EuclideanSpace.proj (0 : Fin 1)).toLinearMap
  set R : ℝ := sSup S
  have hR_mem : R ∈ S := hS_comp.sSup_mem hS_ne
  have hR_ub : ∀ r ∈ S, r ≤ R := fun r hr => le_csSup hS_comp.bddAbove hr
  have hR_lb : ∀ r ∈ S, -R ≤ r := fun r hr => by
    have := hR_ub (-r) (hS_sym r hr)
    linarith
  have hR_pos : 0 < R := by
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    let w1 : EuclideanSpace ℝ (Fin 1) := w0 + (ε / 2) • e0
    have hw1_ball : w1 ∈ Metric.ball w0 ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : w1 - w0 = (ε / 2) • e0 := by simp [w1]
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), he0_norm, mul_one]
      linarith
    have hw0_K : w0 ∈ K := interior_subset hw0
    have hw1_K : w1 ∈ K := interior_subset (hball hw1_ball)
    have hr0 : (-c + w0) 0 ∈ S := ⟨-c + w0, ⟨w0, hw0_K, rfl⟩, rfl⟩
    have hr1 : (-c + w1) 0 ∈ S := ⟨-c + w1, ⟨w1, hw1_K, rfl⟩, rfl⟩
    have hdiff : (-c + w1) 0 - (-c + w0) 0 = ε / 2 := by
      simp [w1, e0]
    have h1 := hR_ub _ hr1
    have h2 := hR_lb _ hr0
    linarith
  have hS_eq : S = Set.Icc (-R) R := by
    ext r
    constructor
    · intro hr; exact ⟨hR_lb r hr, hR_ub r hr⟩
    · rintro ⟨h1, h2⟩
      exact hS_conv.ordConnected.out (hS_sym R hR_mem) hR_mem ⟨h1, h2⟩
  let f : EuclideanSpace ℝ (Fin 1) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    AffineMap.const ℝ (EuclideanSpace ℝ (Fin 1)) c + R • AffineMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  refine ⟨f, ?_⟩
  ext y
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  have hnorm1 : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := by
    intro z
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  constructor
  · intro hyK
    have hy0_mem : (-c + y) 0 ∈ Set.Icc (-R) R := by
      rw [← hS_eq]
      exact ⟨-c + y, ⟨y, hyK, rfl⟩, rfl⟩
    let z : EuclideanSpace ℝ (Fin 1) := R⁻¹ • (-c + y)
    refine ⟨z, ?_, ?_⟩
    · rw [hnorm1]
      have hz0 : z 0 = R⁻¹ * (-c + y) 0 := rfl
      rw [hz0, abs_mul, abs_of_pos (inv_pos.mpr hR_pos)]
      have habs : |(-c + y) 0| ≤ R := abs_le.mpr hy0_mem
      calc R⁻¹ * |(-c + y) 0| ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left habs (le_of_lt (inv_pos.mpr hR_pos))
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hR_pos)
    · change c + R • (R⁻¹ • (-c + y)) = y
      rw [smul_inv_smul₀ (ne_of_gt hR_pos), add_neg_cancel_left]
  · rintro ⟨z, hz, rfl⟩
    rw [hnorm1] at hz
    have hRz : R * z 0 ∈ Set.Icc (-R) R := by
      have habs := abs_le.mp hz
      constructor <;> nlinarith
    rw [← hS_eq] at hRz
    obtain ⟨w, ⟨y', hy'K, rfl⟩, hw0⟩ := hRz
    have heq : f z = y' := by
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      change c 0 + R * z 0 = y' 0
      have hw' : (-c + y') 0 = R * z 0 := hw0
      simp only [PiLp.add_apply, PiLp.neg_apply] at hw'
      linarith
    rwa [heq]

/-! ### Part 5: Affine Lift from Normalized Unit-Volume Origin-Symmetric Solution -/

private lemma exists_affine_of_normalized_linear {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (c : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s)
    (hlin : ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
      (fun y => s • y) '' ((fun y => -c + y) '' K) = L '' Metric.closedBall 0 1) :
    ∃ f : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      K = f '' Metric.closedBall 0 1 := by
  obtain ⟨L, hL⟩ := hlin
  let f : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n) :=
    AffineMap.const ℝ _ c + (s⁻¹ • L).toAffineMap
  refine ⟨f, ?_⟩
  ext y
  simp only [Set.mem_image]
  have hsne : s ≠ 0 := ne_of_gt hs
  constructor
  · intro hyK
    have hmem : s • (-c + y) ∈ L '' Metric.closedBall 0 1 := by
      rw [← hL]
      exact ⟨-c + y, ⟨y, hyK, rfl⟩, rfl⟩
    obtain ⟨z, hz, hLz⟩ := hmem
    refine ⟨z, hz, ?_⟩
    change c + s⁻¹ • L z = y
    rw [hLz, inv_smul_smul₀ hsne, add_neg_cancel_left]
  · rintro ⟨z, hz, rfl⟩
    have hmem : L z ∈ (fun y => s • y) '' ((fun y => -c + y) '' K) := by
      rw [hL]; exact ⟨z, hz, rfl⟩
    obtain ⟨w, ⟨y', hy'K, rfl⟩, hw⟩ := hmem
    have heq : f z = y' := by
      change c + s⁻¹ • L z = y'
      rw [← hw, inv_smul_smul₀ hsne, add_neg_cancel_left]
    rwa [heq]

end Helpers

theorem main : H1 → H2 → H3 → type_of% @OMA.S_floating_body_homothety_conjecture.main := by
  intro h1 h2 h3 n K hconv hcomp hint ⟨c, hsym⟩ ⟨t, ht0, ht_half, lam, hlam0, x, hfloat⟩
  by_cases hn0 : n = 0
  · subst hn0; exact ellipsoid_of_dim_zero hint
  by_cases hn1 : n = 1
  · subst hn1; exact ellipsoid_of_dim_one hconv hcomp hint hsym
  have hn2 : 2 ≤ n := by omega
  -- Step 1: Center K at the origin: K0 = (-c) + K
  let K0 : Set (EuclideanSpace ℝ (Fin n)) := (fun y => -c + y) '' K
  have hK0_conv : Convex ℝ K0 := hconv.translate (-c)
  have hK0_comp : IsCompact K0 := hcomp.image (continuous_const_add (-c))
  have hK0_int : (interior K0).Nonempty := by
    obtain ⟨w, hw⟩ := hint
    let hhomeo : Homeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
      Homeomorph.addLeft (-c)
    refine ⟨-c + w, ?_⟩
    have himg : K0 = hhomeo '' K := rfl
    rw [himg, ← hhomeo.image_interior]
    exact ⟨w, hw, rfl⟩
  have hK0_ne : K0.Nonempty := hK0_int.mono interior_subset
  have hK0_sym : ∀ y ∈ K0, -y ∈ K0 := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(2 : ℝ) • c - y, hsym y hy, ?_⟩
    module
  have hK0_vol : volume K0 = volume K := volume_translate_image (-c) K
  -- Step 2: Translate the floating-body homothety to K0 and pin its center to 0
  let x0 : EuclideanSpace ℝ (Fin n) := -c + x + lam • c
  have hK0_float : floatingBody K0 t = (fun y => x0 + lam • y) '' K0 := by
    rw [floatingBody_translate (-c) K t, hfloat]
    ext z
    simp only [Set.mem_image, K0]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨-c + y, ⟨y, hy, rfl⟩, ?_⟩
      simp only [x0, smul_add, smul_neg]
      abel
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨x + lam • y, ⟨y, hy, rfl⟩, ?_⟩
      simp only [x0, smul_add, smul_neg]
      abel
  have hx0_zero : x0 = 0 := homothety_center_eq_zero hK0_comp hK0_ne hK0_sym hK0_float
  have hK0_float0 : floatingBody K0 t = (fun y => lam • y) '' K0 := by
    rw [hK0_float, hx0_zero]
    simp only [zero_add]
  -- Step 3: Strict contraction 0 < lam < 1
  have hlam1 : lam < 1 := homothety_lam_lt_one (by omega) hK0_conv hK0_comp hK0_ne hK0_sym ht0 hlam0 hK0_float0
  -- Step 4: Normalize volume to 1 via positive scaling s = (vol K0)^(-1/n)
  have hvol_pos : 0 < volume K0 :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hK0_int) (measure_mono interior_subset)
  have hvol_lt_top : volume K0 < ⊤ := hK0_comp.measure_lt_top
  have hvol_toReal_pos : 0 < (volume K0).toReal :=
    ENNReal.toReal_pos (ne_of_gt hvol_pos) (ne_of_lt hvol_lt_top)
  let V : ℝ := (volume K0).toReal
  let s : ℝ := V ^ (-(1 / (n : ℝ)))
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hvol_toReal_pos _
  have hsn_mul : s ^ n * V = 1 := by
    have hsn : s ^ n = V ^ (-1 : ℝ) := by
      dsimp only [s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hvol_toReal_pos)]
      congr 1
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn_ne]
    rw [hsn, Real.rpow_neg_one, inv_mul_cancel₀ (ne_of_gt hvol_toReal_pos)]
  let K1 : Set (EuclideanSpace ℝ (Fin n)) := (fun y => s • y) '' K0
  let t1 : ENNReal := ENNReal.ofReal (s ^ n) * t
  have hK1_conv : Convex ℝ K1 := hK0_conv.smul s
  have hK1_comp : IsCompact K1 := hK0_comp.image (continuous_const_smul s)
  have hK1_int : (interior K1).Nonempty := by
    obtain ⟨w, hw⟩ := hK0_int
    let hhomeo : Homeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
      Homeomorph.smulOfNeZero s (ne_of_gt hs_pos)
    refine ⟨s • w, ?_⟩
    have himg : K1 = hhomeo '' K0 := rfl
    rw [himg, ← hhomeo.image_interior]
    exact ⟨w, hw, rfl⟩
  have hK1_sym : ∀ y ∈ K1, -y ∈ K1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-y, hK0_sym y hy, smul_neg s y⟩
  have hK1_vol : volume K1 = 1 := by
    rw [volume_smul_image hs_pos, ← ENNReal.ofReal_toReal (ne_of_lt hvol_lt_top),
        ← ENNReal.ofReal_mul (le_of_lt (pow_pos hs_pos n))]
    change ENNReal.ofReal (s ^ n * V) = 1
    rw [hsn_mul, ENNReal.ofReal_one]
  have ht1_pos : 0 < t1 := by
    apply ENNReal.mul_pos
    · rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [pow_pos hs_pos n]
    · exact ne_of_gt ht0
  have ht1_half : t1 < 1 / 2 := by
    have hofReal_pos : 0 < ENNReal.ofReal (s ^ n) :=
      ENNReal.ofReal_pos.mpr (pow_pos hs_pos n)
    have hofReal_ne_top : ENNReal.ofReal (s ^ n) ≠ ⊤ := ENNReal.ofReal_ne_top
    have ht_lt : t < volume K0 / 2 := by rwa [hK0_vol]
    have hmul : ENNReal.ofReal (s ^ n) * t < ENNReal.ofReal (s ^ n) * (volume K0 / 2) := by
      rw [mul_comm (ENNReal.ofReal (s ^ n)) t, mul_comm (ENNReal.ofReal (s ^ n)) (volume K0 / 2)]
      exact ENNReal.mul_lt_mul_left (ne_of_gt hofReal_pos) hofReal_ne_top ht_lt
    have hrhs : ENNReal.ofReal (s ^ n) * (volume K0 / 2) = 1 / 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← volume_smul_image hs_pos, hK1_vol]
    rwa [hrhs] at hmul
  have hK1_float : floatingBody K1 t1 = (fun y => lam • y) '' K1 := by
    rw [floatingBody_smul hs_pos K0 t, hK0_float0]
    ext z
    simp only [Set.mem_image, K1]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨s • y, ⟨y, hy, rfl⟩, (smul_comm s lam y).symm⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨lam • y, ⟨y, hy, rfl⟩, smul_comm s lam y⟩
  -- Step 5: Dispatch to planar (H2 -> H1) or higher-dimensional (H3)
  apply exists_affine_of_normalized_linear c hs_pos
  by_cases hn2_eq : n = 2
  · subst hn2_eq
    have hrefl := h2 K1 hK1_conv hK1_comp hK1_int hK1_sym hK1_vol ⟨t1, ht1_pos, ht1_half, lam, hlam0, hlam1, hK1_float⟩
    exact h1 K1 hK1_conv hK1_comp hK1_int hK1_sym hK1_vol hrefl ⟨t1, ht1_pos, ht1_half, lam, hlam0, hlam1, hK1_float⟩
  · exact h3 n K1 (by omega) hK1_conv hK1_comp hK1_int hK1_sym hK1_vol ⟨t1, ht1_pos, ht1_half, lam, hlam0, hlam1, hK1_float⟩

end OMA.R_floating_body_homothety_conjecture_R1
