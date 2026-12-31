import OMAReductions.R_Erdos99_erdos_99_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Proof_Erdos99_R2_H2_R1_H2_R1_H4

open EuclideanGeometry Metric Finset MeasureTheory
open scoped InnerProductSpace Classical

private abbrev det2 (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma inner_eq_coords (u v : ℝ²) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_eq_coords (u : ℝ²) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coords]
  ring

/-- Core rhombus algebra: four unit edges with distinct opposite vertices form a parallelogram. -/
private lemma rhombus_identities {a b c d : ℝ²}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : dist a c = 1) (hbd : dist b d = 1)
    (had : a ≠ d) (hbc : b ≠ c) :
    b + c = a + d ∧ b - a = d - c ∧ c - a = d - b ∧ midpoint ℝ a d = midpoint ℝ b c := by
  let u : ℝ² := b - a
  let v : ℝ² := c - a
  let w : ℝ² := d - a
  have hu : ‖u‖ ^ 2 = 1 := by
    dsimp only [u]; rw [← dist_eq_norm, dist_comm, hab]; norm_num
  have hv : ‖v‖ ^ 2 = 1 := by
    dsimp only [v]; rw [← dist_eq_norm, dist_comm, hac]; norm_num
  have hwu : ‖w - u‖ ^ 2 = 1 := by
    have : w - u = d - b := by dsimp only [w, u]; abel
    rw [this, ← dist_eq_norm, dist_comm, hbd]; norm_num
  have hwv : ‖w - v‖ ^ 2 = 1 := by
    have : w - v = d - c := by dsimp only [w, v]; abel
    rw [this, ← dist_eq_norm, dist_comm, hcd]; norm_num
  have h2wu : 2 * inner ℝ w u = ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real] at hwu; linarith
  have h2wv : 2 * inner ℝ w v = ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real] at hwv; linarith
  have horth1 : inner ℝ w (u - v) = 0 := by
    rw [inner_sub_right]; linarith
  have horth2 : inner ℝ (u + v) (u - v) = 0 := by
    rw [inner_add_left, inner_sub_right u u v, inner_sub_right v u v,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v u]
    linarith
  have huv_ne : u - v ≠ 0 := by
    have : u - v = b - c := by dsimp only [u, v]; abel
    rw [this]; exact sub_ne_zero.mpr hbc
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr had.symm
  have hdet0 : det2 w (u + v) = 0 := by
    rw [inner_eq_coords] at horth1 horth2
    have h01 : (u - v) 0 ≠ 0 ∨ (u - v) 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply huv_ne
      ext i; fin_cases i
      · exact h.1
      · exact h.2
    have hmul0 : det2 w (u + v) * (u - v) 0 = 0 := by
      dsimp only [det2]
      linear_combination (u + v) 1 * horth1 - w 1 * horth2
    have hmul1 : det2 w (u + v) * (u - v) 1 = 0 := by
      dsimp only [det2]
      linear_combination -(u + v) 0 * horth1 + w 0 * horth2
    rcases h01 with h0 | h1
    · exact (mul_eq_zero.mp hmul0).resolve_right h0
    · exact (mul_eq_zero.mp hmul1).resolve_right h1
  have hin_w : inner ℝ (u + v) w = ‖w‖ ^ 2 := by
    rw [inner_add_left, real_inner_comm w u, real_inner_comm w v]
    linarith
  have hlag : inner ℝ (u + v) w ^ 2 + det2 w (u + v) ^ 2 = ‖u + v‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [inner_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords, det2]
    ring
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hnorm_uv : ‖u + v‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [hin_w, hdet0] at hlag
    nlinarith
  have hdiff0 : ‖(u + v) - w‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hnorm_uv, hin_w]
    ring
  have huv_eq_w : u + v = w := by
    have : ‖(u + v) - w‖ = 0 := by nlinarith [norm_nonneg ((u + v) - w)]
    exact sub_eq_zero.mp (norm_eq_zero.mp this)
  have hbc_ad : b + c = a + d := by
    have h1 : b - a + (c - a) = d - a := huv_eq_w
    ext i
    have hi := congrArg (fun z : ℝ² => z i) h1
    simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  refine ⟨hbc_ad, ?_, ?_, ?_⟩
  · ext i
    have hi := congrArg (fun z : ℝ² => z i) hbc_ad
    simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  · ext i
    have hi := congrArg (fun z : ℝ² => z i) hbc_ad
    simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  · rw [midpoint_eq_smul_add, midpoint_eq_smul_add, hbc_ad]

/-- In a triangle-free unit-separated set, both diagonals of a rhombus exceed `1`
and `|inner (b - a) (c - a)| < 1/2`. -/
private lemma rhombus_diags_and_inner {X : Finset ℝ²}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (hnotri : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c)
    {a b c d : ℝ²} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : dist a c = 1) (hbd : dist b d = 1)
    (had : a ≠ d) (hbc : b ≠ c) :
    1 < dist a d ∧ 1 < dist b c ∧ |inner ℝ (b - a) (c - a)| < 1 / 2 := by
  obtain ⟨hsum, _, _, _⟩ := rhombus_identities hab hcd hac hbd had hbc
  have hdist_ad : 1 < dist a d := by
    have hge := hsep a ha d hd had
    refine lt_of_le_of_ne hge fun heq => hnotri ⟨a, ha, b, hb, d, hd, hab, hbd, heq.symm⟩
  have hdist_bc : 1 < dist b c := by
    have hge := hsep b hb c hc hbc
    refine lt_of_le_of_ne hge fun heq => hnotri ⟨a, ha, b, hb, c, hc, hab, heq.symm, hac⟩
  let u := b - a
  let v := c - a
  have hu : ‖u‖ ^ 2 = 1 := by dsimp only [u]; rw [← dist_eq_norm, dist_comm, hab]; norm_num
  have hv : ‖v‖ ^ 2 = 1 := by dsimp only [v]; rw [← dist_eq_norm, dist_comm, hac]; norm_num
  have huv_add : u + v = d - a := by
    ext i
    have hi := congrArg (fun z : ℝ² => z i) hsum
    simp only [u, v, PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  have huv_sub : u - v = b - c := by dsimp only [u, v]; abel
  have had_sq : 1 < ‖u + v‖ ^ 2 := by
    rw [huv_add, ← dist_eq_norm, dist_comm]; nlinarith
  have hbc_sq : 1 < ‖u - v‖ ^ 2 := by
    rw [huv_sub, ← dist_eq_norm]; nlinarith
  have hin : |inner ℝ u v| < 1 / 2 := by
    rw [norm_add_sq_real] at had_sq
    rw [norm_sub_sq_real] at hbc_sq
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨hdist_ad, hdist_bc, hin⟩

private def openRhombus (a u v : ℝ²) : Set ℝ² :=
  { x | ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1, x = a + s • u + t • v }

private def closedRhombus (a u v : ℝ²) : Set ℝ² :=
  { x | ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = a + s • u + t • v }

private noncomputable def linMap2 (u v : ℝ²) : ℝ² →ₗ[ℝ] ℝ² where
  toFun w := w 0 • u + w 1 • v
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  map_smul' c x := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma det_linMap2 (u v : ℝ²) : LinearMap.det (linMap2 u v) = det2 u v := by
  let ob := EuclideanSpace.basisFun (Fin 2) ℝ
  let b := ob.toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b (linMap2 u v) 0 0 = u 0 := by
    simp [LinearMap.toMatrix_apply, b, ob, linMap2, EuclideanSpace.basisFun_apply]
  have h10 : LinearMap.toMatrix b b (linMap2 u v) 1 0 = u 1 := by
    simp [LinearMap.toMatrix_apply, b, ob, linMap2, EuclideanSpace.basisFun_apply]
  have h01 : LinearMap.toMatrix b b (linMap2 u v) 0 1 = v 0 := by
    simp [LinearMap.toMatrix_apply, b, ob, linMap2, EuclideanSpace.basisFun_apply]
  have h11 : LinearMap.toMatrix b b (linMap2 u v) 1 1 = v 1 := by
    simp [LinearMap.toMatrix_apply, b, ob, linMap2, EuclideanSpace.basisFun_apply]
  rw [h00, h10, h01, h11]
  dsimp only [det2]
  ring

private def unitOpenSquare : Set ℝ² :=
  { w | w 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ w 1 ∈ Set.Ioo (0 : ℝ) 1 }

private def unitClosedSquare : Set ℝ² :=
  { w | w 0 ∈ Set.Icc (0 : ℝ) 1 ∧ w 1 ∈ Set.Icc (0 : ℝ) 1 }

private lemma isOpen_unitOpenSquare : IsOpen unitOpenSquare := by
  have h0 : Continuous (fun w : ℝ² => w 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun w : ℝ² => w 1) := PiLp.continuous_apply 2 _ 1
  exact (isOpen_Ioo.preimage h0).inter (isOpen_Ioo.preimage h1)

private lemma isCompact_unitClosedSquare : IsCompact unitClosedSquare := by
  have hpre : unitClosedSquare =
      (WithLp.toLp 2) '' (Set.univ.pi fun _ : Fin 2 => Set.Icc (0 : ℝ) 1) := by
    ext w
    simp only [unitClosedSquare, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨w.ofLp, fun i => by fin_cases i; exact h0; exact h1, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨hf 0, hf 1⟩
  rw [hpre]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private lemma volume_unitOpenSquare : volume unitOpenSquare = 1 := by
  have hpre : unitOpenSquare =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1) := by
    ext w
    simp only [unitOpenSquare, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi,
      MeasurableEquiv.coe_toLp_symm]
    constructor
    · rintro ⟨h0, h1⟩ i; fin_cases i; exact h0; exact h1
    · intro h; exact ⟨h 0, h 1⟩
  rw [hpre]
  have hmeas : MeasurableSet (Set.univ.pi fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    hmeas.nullMeasurableSet, MeasureTheory.volume_pi_pi, Fin.prod_univ_two, Real.volume_Ioo]
  simp

private lemma openRhombus_eq_image (a u v : ℝ²) :
    openRhombus a u v = (fun y => a + y) '' (linMap2 u v '' unitOpenSquare) := by
  ext x
  simp only [openRhombus, unitOpenSquare, Set.mem_ofPred_eq, Set.mem_image, linMap2,
    LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨s • u + t • v, ⟨WithLp.toLp 2 ![s, t], ⟨hs, ht⟩, rfl⟩, ?_⟩
    abel
  · rintro ⟨y, ⟨w, ⟨h0, h1⟩, rfl⟩, rfl⟩
    refine ⟨w 0, h0, w 1, h1, ?_⟩
    abel

private lemma closedRhombus_eq_image (a u v : ℝ²) :
    closedRhombus a u v = (fun y => a + y) '' (linMap2 u v '' unitClosedSquare) := by
  ext x
  simp only [closedRhombus, unitClosedSquare, Set.mem_ofPred_eq, Set.mem_image, linMap2,
    LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨s • u + t • v, ⟨WithLp.toLp 2 ![s, t], ⟨hs, ht⟩, rfl⟩, ?_⟩
    abel
  · rintro ⟨y, ⟨w, ⟨h0, h1⟩, rfl⟩, rfl⟩
    refine ⟨w 0, h0, w 1, h1, ?_⟩
    abel

private lemma openRhombus_isOpen_and_volume (a u v : ℝ²) (hdet : det2 u v ≠ 0) :
    IsOpen (openRhombus a u v) ∧ volume.real (openRhombus a u v) = |det2 u v| := by
  have hLdet : LinearMap.det (linMap2 u v) ≠ 0 := by rw [det_linMap2]; exact hdet
  let eL : ℝ² ≃L[ℝ] ℝ² := ((linMap2 u v).equivOfDetNeZero hLdet).toContinuousLinearEquiv
  have hopen : IsOpen (openRhombus a u v) := by
    rw [openRhombus_eq_image]
    have himg : linMap2 u v '' unitOpenSquare = eL '' unitOpenSquare := rfl
    rw [himg]
    exact (Homeomorph.addLeft a).isOpenMap _ (eL.toHomeomorph.isOpenMap _ isOpen_unitOpenSquare)
  have hvol : volume (openRhombus a u v) = ENNReal.ofReal |det2 u v| := by
    have hshift : (fun y => a + y) '' (linMap2 u v '' unitOpenSquare) =
        (fun y => (-a) + y) ⁻¹' (linMap2 u v '' unitOpenSquare) := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨(-a) + x, hx, by abel⟩
    rw [openRhombus_eq_image, hshift, measure_preimage_add, Measure.addHaar_image_linearMap,
      det_linMap2, volume_unitOpenSquare, mul_one]
  refine ⟨hopen, ?_⟩
  rw [measureReal_def, hvol, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma closedRhombus_isClosed (a u v : ℝ²) : IsClosed (closedRhombus a u v) := by
  rw [closedRhombus_eq_image]
  have h1 : IsCompact (linMap2 u v '' unitClosedSquare) :=
    isCompact_unitClosedSquare.image (linMap2 u v).continuous_of_finiteDimensional
  have h2 : IsCompact ((fun y => a + y) '' (linMap2 u v '' unitClosedSquare)) :=
    h1.image (continuous_const_add a)
  exact h2.isClosed

private lemma openRhombus_convex (a u v : ℝ²) : Convex ℝ (openRhombus a u v) := by
  rintro x ⟨sx, hsx, tx, htx, rfl⟩ y ⟨sy, hsy, ty, hty, rfl⟩ p q hp hq hpq
  refine ⟨p * sx + q * sy, convex_Ioo (0 : ℝ) 1 hsx hsy hp hq hpq,
    p * tx + q * ty, convex_Ioo (0 : ℝ) 1 htx hty hp hq hpq, ?_⟩
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination (a i) * hpq

private lemma openRhombus_subset_closedBall {a b c d : ℝ²}
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : dist a c = 1) (hbd : dist b d = 1)
    (had : a ≠ d) (hbc : b ≠ c) :
    openRhombus a (b - a) (c - a) ⊆ Metric.closedBall (midpoint ℝ a d) 1 := by
  obtain ⟨hsum, _, _, _⟩ := rhombus_identities hab hcd hac hbd had hbc
  let u := b - a
  let v := c - a
  have hu : ‖u‖ = 1 := by dsimp only [u]; rw [← dist_eq_norm, dist_comm, hab]
  have hv : ‖v‖ = 1 := by dsimp only [v]; rw [← dist_eq_norm, dist_comm, hac]
  have hz : midpoint ℝ a d = a + (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by
    rw [midpoint_eq_smul_add]
    ext i
    have hi := congrArg (fun z : ℝ² => z i) hsum
    simp only [u, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv] at hi ⊢
    linarith
  rintro x ⟨s, hs, t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hsub : a + s • u + t • v - midpoint ℝ a d = (s - 1 / 2) • u + (t - 1 / 2) • v := by
    rw [hz]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hsub]
  have h1 : ‖(s - 1 / 2) • u + (t - 1 / 2) • v‖ ≤ ‖(s - 1 / 2) • u‖ + ‖(t - 1 / 2) • v‖ :=
    norm_add_le _ _
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hv, mul_one, mul_one] at h1
  have hs' : |s - 1 / 2| < 1 / 2 := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht' : |t - 1 / 2| < 1 / 2 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  linarith

/-- Every point of a closed rhombus with unit sides has distance
strictly less than `1` to at least one of its four vertices. -/
private lemma closedRhombus_exists_vertex_dist_lt_one {a u v x : ℝ²}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : x ∈ closedRhombus a u v) :
    dist x a < 1 ∨ dist x (a + u) < 1 ∨ dist x (a + v) < 1 ∨ dist x (a + u + v) < 1 := by
  -- Helper for the acute-angle case `0 ≤ inner u v`
  have hacute : ∀ (a₀ u₀ v₀ : ℝ²) (s t : ℝ),
      ‖u₀‖ = 1 → ‖v₀‖ = 1 → 0 ≤ inner ℝ u₀ v₀ →
      0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      ‖(a₀ + s • u₀ + t • v₀) - a₀‖ ^ 2 < 1 ∨
      ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀)‖ ^ 2 < 1 ∨
      ‖(a₀ + s • u₀ + t • v₀) - (a₀ + v₀)‖ ^ 2 < 1 ∨
      ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀ + v₀)‖ ^ 2 < 1 := by
    intro a₀ u₀ v₀ s t hu₀ hv₀ hnn hs0 hs1 ht0 ht1
    have hnorm : ∀ p q : ℝ, ‖p • u₀ + q • v₀‖ ^ 2 = p ^ 2 + q ^ 2 + 2 * inner ℝ u₀ v₀ * p * q := by
      intro p q
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hu₀, hv₀, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      ring
    have hd_a : ‖(a₀ + s • u₀ + t • v₀) - a₀‖ ^ 2 = s ^ 2 + t ^ 2 + 2 * inner ℝ u₀ v₀ * s * t := by
      have : a₀ + s • u₀ + t • v₀ - a₀ = s • u₀ + t • v₀ := by abel
      rw [this, hnorm]
    have hd_b : ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀)‖ ^ 2 =
        (s - 1) ^ 2 + t ^ 2 + 2 * inner ℝ u₀ v₀ * (s - 1) * t := by
      have : a₀ + s • u₀ + t • v₀ - (a₀ + u₀) = (s - 1) • u₀ + t • v₀ := by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, hnorm]
    have hd_c : ‖(a₀ + s • u₀ + t • v₀) - (a₀ + v₀)‖ ^ 2 =
        s ^ 2 + (t - 1) ^ 2 + 2 * inner ℝ u₀ v₀ * s * (t - 1) := by
      have : a₀ + s • u₀ + t • v₀ - (a₀ + v₀) = s • u₀ + (t - 1) • v₀ := by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, hnorm]
    have hd_d : ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀ + v₀)‖ ^ 2 =
        (s - 1) ^ 2 + (t - 1) ^ 2 + 2 * inner ℝ u₀ v₀ * (s - 1) * (t - 1) := by
      have : a₀ + s • u₀ + t • v₀ - (a₀ + u₀ + v₀) = (s - 1) • u₀ + (t - 1) • v₀ := by
        ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this, hnorm]
    by_cases hst : s + t ≤ 1
    · by_contra hall
      push Not at hall
      have havg : (1 - s - t) * ‖(a₀ + s • u₀ + t • v₀) - a₀‖ ^ 2 +
          s * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀)‖ ^ 2 +
          t * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + v₀)‖ ^ 2 =
          (s + t) - s ^ 2 - t ^ 2 - 2 * inner ℝ u₀ v₀ * s * t := by
        rw [hd_a, hd_b, hd_c]; ring
      have h1 : 1 - s - t ≤ (1 - s - t) * ‖(a₀ + s • u₀ + t • v₀) - a₀‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hall.1 (by linarith : 0 ≤ 1 - s - t)
      have h2 : s ≤ s * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀)‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hall.2.1 hs0
      have h3 : t ≤ t * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + v₀)‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hall.2.2.1 ht0
      have hprod : 0 ≤ inner ℝ u₀ v₀ * (s * t) := mul_nonneg hnn (mul_nonneg hs0 ht0)
      have hsq1 : 0 ≤ (1 - s - t) ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (s - t) ^ 2 := sq_nonneg _
      have hid : (s + t) - s ^ 2 - t ^ 2 - 2 * inner ℝ u₀ v₀ * s * t =
          1 / 2 - (1 - s - t) ^ 2 / 2 - (s - t) ^ 2 / 2 - 2 * (inner ℝ u₀ v₀ * (s * t)) := by ring
      linarith
    · push Not at hst
      by_contra hall
      push Not at hall
      let s' := 1 - s
      let t' := 1 - t
      have hs'0 : 0 ≤ s' := by dsimp only [s']; linarith
      have ht'0 : 0 ≤ t' := by dsimp only [t']; linarith
      have hst' : 0 ≤ 1 - s' - t' := by dsimp only [s', t']; linarith
      have havg : (1 - s' - t') * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀ + v₀)‖ ^ 2 +
          s' * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + v₀)‖ ^ 2 +
          t' * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀)‖ ^ 2 =
          (s' + t') - s' ^ 2 - t' ^ 2 - 2 * inner ℝ u₀ v₀ * s' * t' := by
        rw [hd_d, hd_c, hd_b]; dsimp only [s', t']; ring
      have h1 : 1 - s' - t' ≤ (1 - s' - t') * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀ + v₀)‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hall.2.2.2 hst'
      have h2 : s' ≤ s' * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + v₀)‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hall.2.2.1 hs'0
      have h3 : t' ≤ t' * ‖(a₀ + s • u₀ + t • v₀) - (a₀ + u₀)‖ ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hall.2.1 ht'0
      have hprod : 0 ≤ inner ℝ u₀ v₀ * (s' * t') := mul_nonneg hnn (mul_nonneg hs'0 ht'0)
      have hsq1 : 0 ≤ (1 - s' - t') ^ 2 := sq_nonneg _
      have hsq2 : 0 ≤ (s' - t') ^ 2 := sq_nonneg _
      have hid : (s' + t') - s' ^ 2 - t' ^ 2 - 2 * inner ℝ u₀ v₀ * s' * t' =
          1 / 2 - (1 - s' - t') ^ 2 / 2 - (s' - t') ^ 2 / 2 - 2 * (inner ℝ u₀ v₀ * (s' * t')) := by ring
      linarith
  obtain ⟨s, hs, t, ht, rfl⟩ := hx
  have hsq_to_dist : ∀ p q : ℝ², ‖p - q‖ ^ 2 < 1 → dist p q < 1 := by
    intro p q h; rw [dist_eq_norm]; nlinarith [norm_nonneg (p - q)]
  rcases le_or_gt 0 (inner ℝ u v) with hnn | hneg
  · rcases hacute a u v s t hu hv hnn hs.1 hs.2 ht.1 ht.2 with h | h | h | h
    · exact Or.inl (hsq_to_dist _ _ h)
    · exact Or.inr (Or.inl (hsq_to_dist _ _ h))
    · exact Or.inr (Or.inr (Or.inl (hsq_to_dist _ _ h)))
    · exact Or.inr (Or.inr (Or.inr (hsq_to_dist _ _ h)))
  · have hnn' : 0 ≤ inner ℝ (-u) v := by rw [inner_neg_left]; linarith
    have heq_x : (a + u) + (1 - s) • (-u) + t • v = a + s • u + t • v := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    have heq_b : (a + u) + (-u) = a := by abel
    have heq_c : (a + u) + v = a + u + v := by abel
    have heq_d : (a + u) + (-u) + v = a + v := by abel
    rcases hacute (a + u) (-u) v (1 - s) t (by rw [norm_neg]; exact hu) hv hnn'
        (by linarith [hs.2]) (by linarith [hs.1]) ht.1 ht.2 with h | h | h | h
    · rw [heq_x] at h; exact Or.inr (Or.inl (hsq_to_dist _ _ h))
    · rw [heq_x, heq_b] at h; exact Or.inl (hsq_to_dist _ _ h)
    · rw [heq_x, heq_c] at h; exact Or.inr (Or.inr (Or.inr (hsq_to_dist _ _ h)))
    · rw [heq_x, heq_d] at h; exact Or.inr (Or.inr (Or.inl (hsq_to_dist _ _ h)))

/-- Two unit segments sharing an endpoint `p` cannot intersect at any point of the open segment
of one unless they are the same segment. -/
private lemma unit_segment_share_endpoint_eq {p q r y : ℝ²}
    (hpq : dist p q = 1) (hpr : dist p r = 1)
    (hy_open : y ∈ openSegment ℝ p q) (hy_seg : y ∈ segment ℝ p r) : q = r := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hy₁⟩ := hy_open
  obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hy₂⟩ := hy_seg
  have h1 : y - p = b₁ • (q - p) := by
    rw [← hy₁]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (p i) * hab₁
  have h2 : y - p = b₂ • (r - p) := by
    rw [← hy₂]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (p i) * hab₂
  have hnorm1 : ‖y - p‖ = b₁ := by
    rw [h1, norm_smul, Real.norm_of_nonneg hb₁.le, ← dist_eq_norm, dist_comm, hpq, mul_one]
  have hnorm2 : ‖y - p‖ = b₂ := by
    rw [h2, norm_smul, Real.norm_of_nonneg hb₂, ← dist_eq_norm, dist_comm, hpr, mul_one]
  have hb_eq : b₁ = b₂ := hnorm1.symm.trans hnorm2
  have hsmul : b₁ • (q - p) = b₁ • (r - p) := by rw [← h1, h2, hb_eq]
  have hdiff : q - p = r - p := smul_right_injective ℝ² hb₁.ne' hsmul
  ext i
  have hi := congrArg (fun z : ℝ² => z i) hdiff
  simp only [PiLp.sub_apply] at hi
  linarith

/-- No unit segment of `X` intersects the open rhombus of any rhombus in `X`. -/
private lemma unit_segment_disjoint_openRhombus {X : Finset ℝ²}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (hnotri : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c)
    {a b c d p q : ℝ²}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : dist a b = 1) (hcd : dist c d = 1)
    (hac : dist a c = 1) (hbd : dist b d = 1)
    (had : a ≠ d) (hbc : b ≠ c)
    (hp : p ∈ X) (hq : q ∈ X) (hpq : dist p q = 1) :
    Disjoint (segment ℝ p q) (openRhombus a (b - a) (c - a)) := by
  obtain ⟨hsum, _, _, _⟩ := rhombus_identities hab hcd hac hbd had hbc
  obtain ⟨hdad, hdbc, hin⟩ := rhombus_diags_and_inner hsep hnotri ha hb hc hd hab hcd hac hbd had hbc
  let u := b - a
  let v := c - a
  have hu : ‖u‖ = 1 := by dsimp only [u]; rw [← dist_eq_norm, dist_comm, hab]
  have hv : ‖v‖ = 1 := by dsimp only [v]; rw [← dist_eq_norm, dist_comm, hac]
  have hbu : a + u = b := by dsimp only [u]; abel
  have hcv : a + v = c := by dsimp only [v]; abel
  have hduv : a + u + v = d := by
    ext i
    have hi := congrArg (fun z : ℝ² => z i) hsum
    simp only [u, v, PiLp.add_apply, PiLp.sub_apply] at hi ⊢
    linarith
  have hdet_ne : det2 u v ≠ 0 := by
    have hlag : inner ℝ u v ^ 2 + det2 u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [inner_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords, det2]; ring
    rw [hu, hv] at hlag
    rw [abs_lt] at hin
    intro h0; rw [h0] at hlag; nlinarith
  have hdet_ne' : u 0 * v 1 - u 1 * v 0 ≠ 0 := hdet_ne
  -- Coordinate extraction via Cramer's rule
  let coordS : ℝ² → ℝ := fun x => det2 (x - a) v / det2 u v
  let coordT : ℝ² → ℝ := fun x => det2 u (x - a) / det2 u v
  have hdecomp : ∀ x : ℝ², x = a + coordS x • u + coordT x • v := by
    intro x
    ext i
    fin_cases i
    · apply mul_right_cancel₀ hdet_ne'
      change x 0 * (u 0 * v 1 - u 1 * v 0) =
        (a 0 + ((x 0 - a 0) * v 1 - (x 1 - a 1) * v 0) / (u 0 * v 1 - u 1 * v 0) * u 0 +
          (u 0 * (x 1 - a 1) - u 1 * (x 0 - a 0)) / (u 0 * v 1 - u 1 * v 0) * v 0) *
        (u 0 * v 1 - u 1 * v 0)
      have h1 : ((x 0 - a 0) * v 1 - (x 1 - a 1) * v 0) / (u 0 * v 1 - u 1 * v 0) *
          (u 0 * v 1 - u 1 * v 0) = (x 0 - a 0) * v 1 - (x 1 - a 1) * v 0 :=
        div_mul_cancel₀ _ hdet_ne'
      have h2 : (u 0 * (x 1 - a 1) - u 1 * (x 0 - a 0)) / (u 0 * v 1 - u 1 * v 0) *
          (u 0 * v 1 - u 1 * v 0) = u 0 * (x 1 - a 1) - u 1 * (x 0 - a 0) :=
        div_mul_cancel₀ _ hdet_ne'
      linear_combination -u 0 * h1 - v 0 * h2
    · apply mul_right_cancel₀ hdet_ne'
      change x 1 * (u 0 * v 1 - u 1 * v 0) =
        (a 1 + ((x 0 - a 0) * v 1 - (x 1 - a 1) * v 0) / (u 0 * v 1 - u 1 * v 0) * u 1 +
          (u 0 * (x 1 - a 1) - u 1 * (x 0 - a 0)) / (u 0 * v 1 - u 1 * v 0) * v 1) *
        (u 0 * v 1 - u 1 * v 0)
      have h1 : ((x 0 - a 0) * v 1 - (x 1 - a 1) * v 0) / (u 0 * v 1 - u 1 * v 0) *
          (u 0 * v 1 - u 1 * v 0) = (x 0 - a 0) * v 1 - (x 1 - a 1) * v 0 :=
        div_mul_cancel₀ _ hdet_ne'
      have h2 : (u 0 * (x 1 - a 1) - u 1 * (x 0 - a 0)) / (u 0 * v 1 - u 1 * v 0) *
          (u 0 * v 1 - u 1 * v 0) = u 0 * (x 1 - a 1) - u 1 * (x 0 - a 0) :=
        div_mul_cancel₀ _ hdet_ne'
      linear_combination -u 1 * h1 - v 1 * h2
  have hcoord_uniq : ∀ (s t : ℝ),
      coordS (a + s • u + t • v) = s ∧ coordT (a + s • u + t • v) = t := by
    intro s t
    constructor
    · dsimp only [coordS, det2]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_eq_iff hdet_ne']; ring
    · dsimp only [coordT, det2]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_eq_iff hdet_ne']; ring
  have hmem_open : ∀ x : ℝ², x ∈ openRhombus a u v ↔
      coordS x ∈ Set.Ioo (0 : ℝ) 1 ∧ coordT x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      rw [(hcoord_uniq s t).1, (hcoord_uniq s t).2]; exact ⟨hs, ht⟩
    · rintro ⟨hs, ht⟩
      exact ⟨coordS x, hs, coordT x, ht, hdecomp x⟩
  have hmem_closed : ∀ x : ℝ², x ∈ closedRhombus a u v ↔
      coordS x ∈ Set.Icc (0 : ℝ) 1 ∧ coordT x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      rw [(hcoord_uniq s t).1, (hcoord_uniq s t).2]; exact ⟨hs, ht⟩
    · rintro ⟨hs, ht⟩
      exact ⟨coordS x, hs, coordT x, ht, hdecomp x⟩
  -- Any X-vertex in closedRhombus must be one of {a, b, c, d}
  have hX_in_closed : ∀ w ∈ X, w ∈ closedRhombus a u v →
      w = a ∨ w = b ∨ w = c ∨ w = d := by
    intro w hw hwc
    rcases closedRhombus_exists_vertex_dist_lt_one hu hv hwc with h | h | h | h
    · left; by_contra hne; linarith [hsep w hw a ha hne]
    · right; left; rw [hbu] at h; by_contra hne; linarith [hsep w hw b hb hne]
    · right; right; left; rw [hcv] at h; by_contra hne; linarith [hsep w hw c hc hne]
    · right; right; right; rw [hduv] at h; by_contra hne; linarith [hsep w hw d hd hne]
  have hdisj_ab : Disjoint (segment ℝ a b) (openRhombus a u v) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    obtain ⟨α, β, _, _, hαβ, rfl⟩ := hz1
    have heq : α • a + β • b = a + β • u + (0 : ℝ) • v := by
      ext i; simp only [u, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (a i) * hαβ
    rw [heq, hmem_open, (hcoord_uniq β 0).2] at hz2
    exact lt_irrefl _ hz2.2.1
  have hdisj_ac : Disjoint (segment ℝ a c) (openRhombus a u v) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    obtain ⟨α, β, _, _, hαβ, rfl⟩ := hz1
    have heq : α • a + β • c = a + (0 : ℝ) • u + β • v := by
      ext i; simp only [u, v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (a i) * hαβ
    rw [heq, hmem_open, (hcoord_uniq 0 β).1] at hz2
    exact lt_irrefl _ hz2.1.1
  have hdisj_bd : Disjoint (segment ℝ b d) (openRhombus a u v) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    obtain ⟨α, β, _, _, hαβ, rfl⟩ := hz1
    have heq : α • b + β • d = a + (1 : ℝ) • u + β • v := by
      rw [← hbu, ← hduv]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (a i + u i) * hαβ
    rw [heq, hmem_open, (hcoord_uniq 1 β).1] at hz2
    exact lt_irrefl _ hz2.1.2
  have hdisj_cd : Disjoint (segment ℝ c d) (openRhombus a u v) := by
    rw [Set.disjoint_left]
    intro z hz1 hz2
    obtain ⟨α, β, _, _, hαβ, rfl⟩ := hz1
    have heq : α • c + β • d = a + β • u + (1 : ℝ) • v := by
      rw [← hcv, ← hduv]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (a i + v i) * hαβ
    rw [heq, hmem_open, (hcoord_uniq β 1).2] at hz2
    exact lt_irrefl _ hz2.2.2
  -- Helper: if w ∈ openSegment p q lies on a boundary segment of the rhombus, contradiction!
  have hno_bdy_hit : ∀ y ∈ segment ℝ p q, y ∈ openRhombus a u v →
      ∀ w ∈ openSegment ℝ p q, ∀ v₁ v₂ : ℝ²,
        v₁ ∈ X → v₂ ∈ X → dist v₁ v₂ = 1 →
        Disjoint (segment ℝ v₁ v₂) (openRhombus a u v) →
        w ∈ segment ℝ v₁ v₂ → False := by
    intro y hy_seg hy_open w hw_open v₁ v₂ hv₁ hv₂ hv12 hdisj_side hw_side
    by_cases hp1 : p = v₁
    · have hq2 : q = v₂ := unit_segment_share_endpoint_eq (hp1 ▸ hpq) hv12 (hp1 ▸ hw_open) hw_side
      exact Set.disjoint_left.mp hdisj_side (hp1 ▸ hq2 ▸ hy_seg) hy_open
    · by_cases hp2 : p = v₂
      · have hq1 : q = v₁ := unit_segment_share_endpoint_eq (hp2 ▸ hpq) (by rwa [dist_comm])
          (hp2 ▸ hw_open) (by rwa [segment_symm])
        have hy' : y ∈ segment ℝ v₁ v₂ := by rw [segment_symm]; exact hp2 ▸ hq1 ▸ hy_seg
        exact Set.disjoint_left.mp hdisj_side hy' hy_open
      · by_cases hq1 : q = v₁
        · have hp2' : p = v₂ := unit_segment_share_endpoint_eq (by rw [dist_comm]; exact hq1 ▸ hpq)
            hv12 (by rw [openSegment_symm]; exact hq1 ▸ hw_open) hw_side
          have hy' : y ∈ segment ℝ v₁ v₂ := by rw [segment_symm]; exact hp2' ▸ hq1 ▸ hy_seg
          exact Set.disjoint_left.mp hdisj_side hy' hy_open
        · by_cases hq2 : q = v₂
          · have hp1' : p = v₁ := unit_segment_share_endpoint_eq (by rw [dist_comm]; exact hq2 ▸ hpq)
              (by rwa [dist_comm]) (by rw [openSegment_symm]; exact hq2 ▸ hw_open)
              (by rwa [segment_symm])
            exact Set.disjoint_left.mp hdisj_side (hp1' ▸ hq2 ▸ hy_seg) hy_open
          · have hdisj := OMA.R_Erdos99_erdos_99_R2.unit_segments_disjoint X hsep hnotri
              hp hq hv₁ hv₂ hpq hv12 hp1 hp2 hq1 hq2
            exact Set.disjoint_left.mp hdisj (openSegment_subset_segment ℝ p q hw_open) hw_side
  -- Now assume y ∈ segment p q ∩ openRhombus a u v
  rw [Set.disjoint_left]
  intro y hy_seg hy_open
  -- Check whether BOTH p and q lie in closedRhombus a u v
  by_cases hboth : p ∈ closedRhombus a u v ∧ q ∈ closedRhombus a u v
  · have hp4 := hX_in_closed p hp hboth.1
    have hq4 := hX_in_closed q hq hboth.2
    -- Any pair from {a, b, c, d} at distance 1 must be one of the 4 boundary sides!
    have hpq_ne : p ≠ q := fun h => by rw [h, dist_self] at hpq; norm_num at hpq
    have hside : (p = a ∧ q = b) ∨ (p = b ∧ q = a) ∨
        (p = a ∧ q = c) ∨ (p = c ∧ q = a) ∨
        (p = b ∧ q = d) ∨ (p = d ∧ q = b) ∨
        (p = c ∧ q = d) ∨ (p = d ∧ q = c) := by
      rcases hp4 with rfl | rfl | rfl | rfl <;> rcases hq4 with rfl | rfl | rfl | rfl
      · exact (hpq_ne rfl).elim
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · linarith
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact (hpq_ne rfl).elim
      · linarith
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      · rw [dist_comm] at hpq; linarith
      · exact (hpq_ne rfl).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      · rw [dist_comm] at hpq; linarith
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))
      · exact (hpq_ne rfl).elim
    -- In every case, y lies on a boundary side, contradicting y ∈ openRhombus!
    rcases hside with ⟨hp', hq'⟩ | ⟨hp', hq'⟩ | ⟨hp', hq'⟩ | ⟨hp', hq'⟩ |
        ⟨hp', hq'⟩ | ⟨hp', hq'⟩ | ⟨hp', hq'⟩ | ⟨hp', hq'⟩
    · exact Set.disjoint_left.mp hdisj_ab (hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_ab (by rw [segment_symm]; exact hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_ac (hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_ac (by rw [segment_symm]; exact hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_bd (hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_bd (by rw [segment_symm]; exact hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_cd (hp' ▸ hq' ▸ hy_seg) hy_open
    · exact Set.disjoint_left.mp hdisj_cd (by rw [segment_symm]; exact hp' ▸ hq' ▸ hy_seg) hy_open
  · -- At least one of p, q is OUTSIDE closedRhombus!
    -- Reduce to finding a boundary crossing point w ∈ openSegment p q on one of the 4 sides.
    have hex_bdy : ∀ (p₀ q₀ : ℝ²), p₀ ∉ closedRhombus a u v →
        y ∈ segment ℝ p₀ q₀ →
        ∃ w ∈ openSegment ℝ p₀ q₀,
          w ∈ segment ℝ a b ∨ w ∈ segment ℝ a c ∨ w ∈ segment ℝ b d ∨ w ∈ segment ℝ c d := by
      intro p₀ q₀ hp₀_out hy_pq₀
      obtain ⟨α, β, hα0, hβ0, hαβ, hy_eq⟩ := hy_pq₀
      let g : ℝ → ℝ² := fun r => (1 - r) • p₀ + r • q₀
      have hg_cont : Continuous g :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hβ_pos : 0 < β := by
        rcases eq_or_lt_of_le hβ0 with rfl | hpos
        · exfalso
          have hα1 : α = 1 := by linarith
          rw [hα1, one_smul, zero_smul, add_zero] at hy_eq
          subst hy_eq
          apply hp₀_out
          obtain ⟨s, hs, t, ht, h⟩ := hy_open
          exact ⟨s, ⟨hs.1.le, hs.2.le⟩, t, ⟨ht.1.le, ht.2.le⟩, h⟩
        · exact hpos
      have hβ_le1 : β ≤ 1 := by linarith
      have hgβ : g β = y := by
        dsimp only [g]; rw [show 1 - β = α by linarith, hy_eq]
      let I : Set ℝ := { r | r ∈ Set.Icc (0 : ℝ) β ∧ g r ∈ closedRhombus a u v }
      have hI_closed : IsClosed I :=
        isClosed_Icc.inter ((closedRhombus_isClosed a u v).preimage hg_cont)
      have hI_ne : I.Nonempty := by
        refine ⟨β, ⟨hβ_pos.le, le_rfl⟩, ?_⟩
        rw [hgβ]
        obtain ⟨s, hs, t, ht, h⟩ := hy_open
        exact ⟨s, ⟨hs.1.le, hs.2.le⟩, t, ⟨ht.1.le, ht.2.le⟩, h⟩
      have hI_bdd : BddBelow I := ⟨0, fun r hr => hr.1.1⟩
      let r₁ := sInf I
      have hr₁_mem : r₁ ∈ I := hI_closed.csInf_mem hI_ne hI_bdd
      have hr₁_pos : 0 < r₁ := by
        rcases eq_or_lt_of_le hr₁_mem.1.1 with h0 | hpos
        · exfalso
          have hg0 : g 0 = p₀ := by dsimp only [g]; simp
          have := hr₁_mem.2
          rw [← h0, hg0] at this
          exact hp₀_out this
        · exact hpos
      have hr₁_not_open : g r₁ ∉ openRhombus a u v := by
        intro hopen_r1
        have hopen_pre : IsOpen (g ⁻¹' openRhombus a u v) :=
          (openRhombus_isOpen_and_volume a u v hdet_ne).1.preimage hg_cont
        obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen_pre r₁ hopen_r1
        let r' := max (r₁ / 2) (r₁ - ε / 2)
        have hr'_lt : r' < r₁ := max_lt (by linarith) (by linarith)
        have hr'_pos : 0 ≤ r' := le_trans (by linarith) (le_max_left _ _)
        have hr'_leβ : r' ≤ β := le_trans hr'_lt.le hr₁_mem.1.2
        have hr'_dist : dist r' r₁ < ε := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr'_lt)]
          have : r₁ - ε / 2 ≤ r' := le_max_right _ _
          linarith
        have hr'_open : g r' ∈ openRhombus a u v := hball hr'_dist
        have hr'_I : r' ∈ I := by
          refine ⟨⟨hr'_pos, hr'_leβ⟩, ?_⟩
          obtain ⟨s, hs, t, ht, h⟩ := hr'_open
          exact ⟨s, ⟨hs.1.le, hs.2.le⟩, t, ⟨ht.1.le, ht.2.le⟩, h⟩
        exact not_lt_of_ge (csInf_le hI_bdd hr'_I) hr'_lt
      have hr₁_ltβ : r₁ < β := by
        rcases eq_or_lt_of_le hr₁_mem.1.2 with hEq | hlt
        · exfalso; rw [hEq, hgβ] at hr₁_not_open; exact hr₁_not_open hy_open
        · exact hlt
      have hr₁_lt1 : r₁ < 1 := lt_of_lt_of_le hr₁_ltβ hβ_le1
      refine ⟨g r₁, ⟨1 - r₁, r₁, by linarith, hr₁_pos, by ring, rfl⟩, ?_⟩
      obtain ⟨s, hs, t, ht, hg_eq⟩ := hr₁_mem.2
      have hnot_both : ¬ (s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1) := by
        intro ⟨hso, hto⟩
        exact hr₁_not_open ⟨s, hso, t, hto, hg_eq⟩
      have hcases : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 := by
        by_contra h
        push Not at h
        exact hnot_both ⟨⟨lt_of_le_of_ne hs.1 (Ne.symm h.1), lt_of_le_of_ne hs.2 h.2.1⟩,
          ⟨lt_of_le_of_ne ht.1 (Ne.symm h.2.2.1), lt_of_le_of_ne ht.2 h.2.2.2⟩⟩
      rcases hcases with rfl | rfl | rfl | rfl
      · right; left
        refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
        rw [hg_eq, zero_smul, add_zero, ← hcv]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · right; right; left
        refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
        rw [hg_eq, one_smul, ← hbu, ← hduv]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · left
        refine ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, ?_⟩
        rw [hg_eq, zero_smul, add_zero, ← hbu]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · right; right; right
        refine ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, ?_⟩
        rw [hg_eq, one_smul, ← hcv, ← hduv]
        ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    by_cases hp_out : p ∉ closedRhombus a u v
    · obtain ⟨w, hw_open, hw_bdy⟩ := hex_bdy p q hp_out hy_seg
      rcases hw_bdy with h | h | h | h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open a b ha hb hab hdisj_ab h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open a c ha hc hac hdisj_ac h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open b d hb hd hbd hdisj_bd h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open c d hc hd hcd hdisj_cd h
    · push Not at hp_out
      have hq_out : q ∉ closedRhombus a u v := fun hq_in => hboth ⟨hp_out, hq_in⟩
      obtain ⟨w, hw_open, hw_bdy⟩ := hex_bdy q p hq_out (by rwa [segment_symm])
      rw [openSegment_symm] at hw_open
      rcases hw_bdy with h | h | h | h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open a b ha hb hab hdisj_ab h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open a c ha hc hac hdisj_ac h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open b d hb hd hbd hdisj_bd h
      · exact hno_bdy_hit y hy_seg hy_open w hw_open c d hc hd hcd hdisj_cd h

/-- Two open rhombi in a triangle-free unit-separated set with distinct centers are disjoint. -/
private lemma openRhombus_disjoint {X : Finset ℝ²}
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → 1 ≤ dist x y)
    (hnotri : ¬ ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, Erdos99.FormsEquilateralTriangle a b c)
    {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ²}
    (ha₁ : a₁ ∈ X) (hb₁ : b₁ ∈ X) (hc₁ : c₁ ∈ X) (hd₁ : d₁ ∈ X)
    (hab₁ : dist a₁ b₁ = 1) (hcd₁ : dist c₁ d₁ = 1)
    (hac₁ : dist a₁ c₁ = 1) (hbd₁ : dist b₁ d₁ = 1) (had₁ : a₁ ≠ d₁) (hbc₁ : b₁ ≠ c₁)
    (ha₂ : a₂ ∈ X) (hb₂ : b₂ ∈ X) (hc₂ : c₂ ∈ X) (hd₂ : d₂ ∈ X)
    (hab₂ : dist a₂ b₂ = 1) (hcd₂ : dist c₂ d₂ = 1)
    (hac₂ : dist a₂ c₂ = 1) (hbd₂ : dist b₂ d₂ = 1) (had₂ : a₂ ≠ d₂) (hbc₂ : b₂ ≠ c₂)
    (hne : midpoint ℝ a₁ d₁ ≠ midpoint ℝ a₂ d₂) :
    Disjoint (openRhombus a₁ (b₁ - a₁) (c₁ - a₁)) (openRhombus a₂ (b₂ - a₂) (c₂ - a₂)) := by
  let W₁ := openRhombus a₁ (b₁ - a₁) (c₁ - a₁)
  let W₂ := openRhombus a₂ (b₂ - a₂) (c₂ - a₂)
  let K₁ := closedRhombus a₁ (b₁ - a₁) (c₁ - a₁)
  let K₂ := closedRhombus a₂ (b₂ - a₂) (c₂ - a₂)
  have hdet_ne : ∀ {a b c d : ℝ²}, a ∈ X → b ∈ X → c ∈ X → d ∈ X →
      dist a b = 1 → dist c d = 1 → dist a c = 1 → dist b d = 1 → a ≠ d → b ≠ c →
      det2 (b - a) (c - a) ≠ 0 := by
    intro a b c d ha hb hc hd hab hcd hac hbd had hbc
    have hin := (rhombus_diags_and_inner hsep hnotri ha hb hc hd hab hcd hac hbd had hbc).2.2
    have hlag : inner ℝ (b - a) (c - a) ^ 2 + det2 (b - a) (c - a) ^ 2 =
        ‖b - a‖ ^ 2 * ‖c - a‖ ^ 2 := by
      rw [inner_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords, det2]; ring
    have hu : ‖b - a‖ = 1 := by rw [← dist_eq_norm, dist_comm, hab]
    have hv : ‖c - a‖ = 1 := by rw [← dist_eq_norm, dist_comm, hac]
    rw [hu, hv] at hlag
    rw [abs_lt] at hin
    intro h0; rw [h0] at hlag; nlinarith
  -- Helper: if W₁ ∩ W₂ is nonempty then W₂ ⊆ W₁ (using connectedness of W₂)
  have hsub_of_inter : ∀ {a b c d a' b' c' d' : ℝ²},
      a ∈ X → b ∈ X → c ∈ X → d ∈ X →
      dist a b = 1 → dist c d = 1 → dist a c = 1 → dist b d = 1 → a ≠ d → b ≠ c →
      a' ∈ X → b' ∈ X → c' ∈ X → d' ∈ X →
      dist a' b' = 1 → dist c' d' = 1 → dist a' c' = 1 → dist b' d' = 1 → a' ≠ d' → b' ≠ c' →
      (openRhombus a (b - a) (c - a) ∩ openRhombus a' (b' - a') (c' - a')).Nonempty →
      openRhombus a' (b' - a') (c' - a') ⊆ openRhombus a (b - a) (c - a) := by
    intro a b c d a' b' c' d' ha hb hc hd hab hcd hac hbd had hbc
      ha' hb' hc' hd' hab' hcd' hac' hbd' had' hbc' ⟨x₀, hx₀1, hx₀2⟩
    obtain ⟨hsum, _, _, _⟩ := rhombus_identities hab hcd hac hbd had hbc
    have hbu : a + (b - a) = b := by abel
    have hcv : a + (c - a) = c := by abel
    have hduv : a + (b - a) + (c - a) = d := by
      ext i; have hi := congrArg (fun z : ℝ² => z i) hsum
      simp only [PiLp.add_apply, PiLp.sub_apply] at hi ⊢; linarith
    have hcov : openRhombus a' (b' - a') (c' - a') ⊆
        openRhombus a (b - a) (c - a) ∪ (closedRhombus a (b - a) (c - a))ᶜ := by
      intro y hy2
      by_cases hyK : y ∈ closedRhombus a (b - a) (c - a)
      · left
        by_contra hyO
        obtain ⟨s, hs, t, ht, rfl⟩ := hyK
        have hcases : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 := by
          by_contra h
          push Not at h
          exact hyO ⟨s, ⟨lt_of_le_of_ne hs.1 (Ne.symm h.1), lt_of_le_of_ne hs.2 h.2.1⟩,
            t, ⟨lt_of_le_of_ne ht.1 (Ne.symm h.2.2.1), lt_of_le_of_ne ht.2 h.2.2.2⟩, rfl⟩
        rcases hcases with rfl | rfl | rfl | rfl
        · have hmem : a + (0 : ℝ) • (b - a) + t • (c - a) ∈ segment ℝ a c := by
            refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
            rw [zero_smul, add_zero, ← hcv]
            ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          exact Set.disjoint_left.mp (unit_segment_disjoint_openRhombus hsep hnotri
            ha' hb' hc' hd' hab' hcd' hac' hbd' had' hbc' ha hc hac) hmem hy2
        · have hmem : a + (1 : ℝ) • (b - a) + t • (c - a) ∈ segment ℝ b d := by
            refine ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, ?_⟩
            rw [one_smul, ← hbu, ← hduv]
            ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          exact Set.disjoint_left.mp (unit_segment_disjoint_openRhombus hsep hnotri
            ha' hb' hc' hd' hab' hcd' hac' hbd' had' hbc' hb hd hbd) hmem hy2
        · have hmem : a + s • (b - a) + (0 : ℝ) • (c - a) ∈ segment ℝ a b := by
            refine ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, ?_⟩
            rw [zero_smul, add_zero, ← hbu]
            ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          exact Set.disjoint_left.mp (unit_segment_disjoint_openRhombus hsep hnotri
            ha' hb' hc' hd' hab' hcd' hac' hbd' had' hbc' ha hb hab) hmem hy2
        · have hmem : a + s • (b - a) + (1 : ℝ) • (c - a) ∈ segment ℝ c d := by
            refine ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, ?_⟩
            rw [one_smul, ← hcv, ← hduv]
            ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          exact Set.disjoint_left.mp (unit_segment_disjoint_openRhombus hsep hnotri
            ha' hb' hc' hd' hab' hcd' hac' hbd' had' hbc' hc hd hcd) hmem hy2
      · exact Or.inr hyK
    have hpreconn : IsPreconnected (openRhombus a' (b' - a') (c' - a')) :=
      (openRhombus_convex a' (b' - a') (c' - a')).isPreconnected
    have hopenU : IsOpen (openRhombus a (b - a) (c - a)) :=
      (openRhombus_isOpen_and_volume a (b - a) (c - a)
        (hdet_ne ha hb hc hd hab hcd hac hbd had hbc)).1
    have hopenV : IsOpen (closedRhombus a (b - a) (c - a))ᶜ :=
      (closedRhombus_isClosed a (b - a) (c - a)).isOpen_compl
    have hdisjUV : openRhombus a' (b' - a') (c' - a') ∩
        (openRhombus a (b - a) (c - a) ∩ (closedRhombus a (b - a) (c - a))ᶜ) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hyO hyC
      obtain ⟨s, hs, t, ht, rfl⟩ := hyO
      exact hyC ⟨s, ⟨hs.1.le, hs.2.le⟩, t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    have hdisj_or := hpreconn (openRhombus a (b - a) (c - a))
      (closedRhombus a (b - a) (c - a))ᶜ hopenU hopenV hcov
    have hV_empty : ¬ (openRhombus a' (b' - a') (c' - a') ∩
        (closedRhombus a (b - a) (c - a))ᶜ).Nonempty := by
      intro hneV
      have hneU : (openRhombus a' (b' - a') (c' - a') ∩ openRhombus a (b - a) (c - a)).Nonempty :=
        ⟨x₀, hx₀2, hx₀1⟩
      obtain ⟨w, hw⟩ := hdisj_or hneU hneV
      rw [hdisjUV] at hw
      exact hw
    intro y hy2
    rcases hcov hy2 with hy1 | hyC
    · exact hy1
    · exact (hV_empty ⟨y, hy2, hyC⟩).elim
  -- Now prove W₁ and W₂ are disjoint!
  rw [Set.disjoint_left]
  intro x₀ hx₀1 hx₀2
  have h12 : W₂ ⊆ W₁ := hsub_of_inter ha₁ hb₁ hc₁ hd₁ hab₁ hcd₁ hac₁ hbd₁ had₁ hbc₁
    ha₂ hb₂ hc₂ hd₂ hab₂ hcd₂ hac₂ hbd₂ had₂ hbc₂ ⟨x₀, hx₀1, hx₀2⟩
  have h21 : W₁ ⊆ W₂ := hsub_of_inter ha₂ hb₂ hc₂ hd₂ hab₂ hcd₂ hac₂ hbd₂ had₂ hbc₂
    ha₁ hb₁ hc₁ hd₁ hab₁ hcd₁ hac₁ hbd₁ had₁ hbc₁ ⟨x₀, hx₀2, hx₀1⟩
  have heqW : W₁ = W₂ := Set.Subset.antisymm h21 h12
  -- Central symmetry of openRhombus around midpoint a d
  have hsym : ∀ {a b c d : ℝ²},
      dist a b = 1 → dist c d = 1 → dist a c = 1 → dist b d = 1 → a ≠ d → b ≠ c →
      ∀ x ∈ openRhombus a (b - a) (c - a),
        (2 : ℝ) • midpoint ℝ a d - x ∈ openRhombus a (b - a) (c - a) := by
    rintro a b c d hab hcd hac hbd had hbc x ⟨s, hs, t, ht, rfl⟩
    obtain ⟨hsum, _, _, _⟩ := rhombus_identities hab hcd hac hbd had hbc
    refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [midpoint_eq_smul_add]
    ext i
    have hi := congrArg (fun z : ℝ² => z i) hsum
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, invOf_eq_inv] at hi ⊢
    linarith
  let z₁ := midpoint ℝ a₁ d₁
  let z₂ := midpoint ℝ a₂ d₂
  have hiter : ∀ n : ℕ, x₀ + (2 * (n : ℝ)) • (z₂ - z₁) ∈ W₁ := by
    intro n
    induction n with
    | zero => simpa using hx₀1
    | succ n ih =>
      have hstep1 : (2 : ℝ) • z₁ - (x₀ + (2 * (n : ℝ)) • (z₂ - z₁)) ∈ W₁ :=
        hsym hab₁ hcd₁ hac₁ hbd₁ had₁ hbc₁ _ ih
      rw [heqW] at hstep1
      have hstep2 : (2 : ℝ) • z₂ - ((2 : ℝ) • z₁ - (x₀ + (2 * (n : ℝ)) • (z₂ - z₁))) ∈ W₂ :=
        hsym hab₂ hcd₂ hac₂ hbd₂ had₂ hbc₂ _ hstep1
      rw [← heqW] at hstep2
      have heq_n : (2 : ℝ) • z₂ - ((2 : ℝ) • z₁ - (x₀ + (2 * (n : ℝ)) • (z₂ - z₁))) =
          x₀ + (2 * ((n + 1 : ℕ) : ℝ)) • (z₂ - z₁) := by
        push_cast
        ext i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rwa [heq_n] at hstep2
  have hball := openRhombus_subset_closedBall hab₁ hcd₁ hac₁ hbd₁ had₁ hbc₁
  have hdz_pos : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 + ‖x₀ - z₁‖) / (2 * ‖z₂ - z₁‖))
  have hmemN := hball (hiter N)
  rw [Metric.mem_closedBall, dist_eq_norm] at hmemN
  have htri : ‖(2 * (N : ℝ)) • (z₂ - z₁)‖ ≤
      ‖x₀ + (2 * (N : ℝ)) • (z₂ - z₁) - z₁‖ + ‖x₀ - z₁‖ := by
    calc ‖(2 * (N : ℝ)) • (z₂ - z₁)‖
        = ‖(x₀ + (2 * (N : ℝ)) • (z₂ - z₁) - z₁) - (x₀ - z₁)‖ := by congr 1; abel
      _ ≤ ‖x₀ + (2 * (N : ℝ)) • (z₂ - z₁) - z₁‖ + ‖x₀ - z₁‖ := norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at htri
  have hgt : 1 + ‖x₀ - z₁‖ < (2 * (N : ℝ)) * ‖z₂ - z₁‖ := by
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ‖z₂ - z₁‖)).mp hN
    linarith
  linarith

end OMA.Proof_Erdos99_R2_H2_R1_H2_R1_H4

open EuclideanGeometry Metric Finset MeasureTheory
open scoped InnerProductSpace Classical
open OMA.Proof_Erdos99_R2_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R2_H2_R1_H2_R1.H4 := by
  intro X E A F hsep hnotri
  have hE_mem : ∀ e, e ∈ E ↔ e.1 ∈ X ∧ e.2 ∈ X ∧ dist e.1 e.2 = 1 := by
    intro e; simp [E, and_assoc]
  -- For each z ∈ F E, choose a witnessing rhombus (e, f) ∈ E × E with A e f and midpoint e.1 f.2 = z
  have hwit : ∀ z ∈ F E, ∃ a b c d : ℝ²,
      a ∈ X ∧ b ∈ X ∧ c ∈ X ∧ d ∈ X ∧
      dist a b = 1 ∧ dist c d = 1 ∧ dist a c = 1 ∧ dist b d = 1 ∧
      a ≠ d ∧ b ≠ c ∧ midpoint ℝ a d = z := by
    intro z hz
    obtain ⟨⟨e, f⟩, hef, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hprod, hAef⟩ := Finset.mem_filter.mp hef
    obtain ⟨heE, hfE⟩ := Finset.mem_product.mp hprod
    have he' := (hE_mem e).mp heE
    have hf' := (hE_mem f).mp hfE
    exact ⟨e.1, e.2, f.1, f.2, he'.1, he'.2.1, hf'.1, hf'.2.1,
      he'.2.2, hf'.2.2, hAef.2.2.1, hAef.2.2.2, hAef.1, hAef.2.1, rfl⟩
  let W : ℝ² → Set ℝ² := fun z =>
    if h : z ∈ F E then
      let a := (hwit z h).choose
      let b := (hwit z h).choose_spec.choose
      let c := (hwit z h).choose_spec.choose_spec.choose
      openRhombus a (b - a) (c - a)
    else ∅
  refine ⟨W, ?_, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ hne
    have hz₁' : z₁ ∈ F E := Finset.mem_coe.mp hz₁
    have hz₂' : z₂ ∈ F E := Finset.mem_coe.mp hz₂
    dsimp only [Function.onFun, W]
    rw [dif_pos hz₁', dif_pos hz₂']
    obtain ⟨ha₁, hb₁, hc₁, hd₁, hab₁, hcd₁, hac₁, hbd₁, had₁, hbc₁, hmid₁⟩ :=
      (hwit z₁ hz₁').choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨ha₂, hb₂, hc₂, hd₂, hab₂, hcd₂, hac₂, hbd₂, had₂, hbc₂, hmid₂⟩ :=
      (hwit z₂ hz₂').choose_spec.choose_spec.choose_spec.choose_spec
    exact openRhombus_disjoint hsep hnotri
      ha₁ hb₁ hc₁ hd₁ hab₁ hcd₁ hac₁ hbd₁ had₁ hbc₁
      ha₂ hb₂ hc₂ hd₂ hab₂ hcd₂ hac₂ hbd₂ had₂ hbc₂
      (by rw [hmid₁, hmid₂]; exact hne)
  · intro z hz
    dsimp only [W]
    rw [dif_pos hz]
    obtain ⟨ha, hb, hc, hd, hab, hcd, hac, hbd, had, hbc, hmid⟩ :=
      (hwit z hz).choose_spec.choose_spec.choose_spec.choose_spec
    set a := (hwit z hz).choose
    set b := (hwit z hz).choose_spec.choose
    set c := (hwit z hz).choose_spec.choose_spec.choose
    set d := (hwit z hz).choose_spec.choose_spec.choose_spec.choose
    have hin := (rhombus_diags_and_inner hsep hnotri ha hb hc hd hab hcd hac hbd had hbc).2.2
    have hlag : inner ℝ (b - a) (c - a) ^ 2 + det2 (b - a) (c - a) ^ 2 =
        ‖b - a‖ ^ 2 * ‖c - a‖ ^ 2 := by
      rw [inner_eq_coords, norm_sq_eq_coords, norm_sq_eq_coords, det2]; ring
    have hu : ‖b - a‖ = 1 := by rw [← dist_eq_norm, dist_comm, hab]
    have hv : ‖c - a‖ = 1 := by rw [← dist_eq_norm, dist_comm, hac]
    rw [hu, hv] at hlag
    rw [abs_lt] at hin
    have hdet_sq : 3 / 4 < det2 (b - a) (c - a) ^ 2 := by nlinarith
    have hdet_ne : det2 (b - a) (c - a) ≠ 0 := by intro h0; rw [h0] at hdet_sq; norm_num at hdet_sq
    obtain ⟨hopen, hvol⟩ := openRhombus_isOpen_and_volume a (b - a) (c - a) hdet_ne
    refine ⟨hopen.measurableSet, ?_, ?_⟩
    · have hsub := openRhombus_subset_closedBall hab hcd hac hbd had hbc
      rwa [hmid] at hsub
    · rw [hvol]
      have hsq : (Real.sqrt 3 / 2) ^ 2 < |det2 (b - a) (c - a)| ^ 2 := by
        rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        linarith
      nlinarith [abs_nonneg (det2 (b - a) (c - a)), Real.sqrt_nonneg 3]
