import OMAReductions.R_mo_281938_R2_H3_R1

/-!
OpenAI, openai/math (Apache-2.0), lean/OAI/NumberTheory/Transcendence
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
Lean port by laurilehtinen, https://github.com/lefttosolve2/open-math-agents/pull/383012
Modified for this result. Modules are regrouped by their mathematical dependencies.
-/

-- Arith.Geometry.Transfer
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Module Matrix
open scoped InnerProductSpace
public def gaussian : Subring ℂ := GaussianInt.toComplex.range
theorem mem_gaussian {z : ℂ} :
    z ∈ gaussian ↔ ∃ a b : ℤ, z = a + b * Complex.I := by
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_, _, GaussianInt.toComplex_def w⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨⟨a,b⟩, GaussianInt.toComplex_def' ..⟩
theorem I_mem_gaussian : Complex.I ∈ gaussian :=
  mem_gaussian.mpr ⟨0, 1, by simp⟩
public class TransferLaws : Prop where
  euclidean {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
      (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : E, ‖y‖ ≤ H →
        (∀ z ∈ Γ, ∃ n : ℤ, ⟪y,z⟫_ℝ = n) → ∃ n : ℤ, |⟪y,x⟫_ℝ - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (finrank ℝ E : ℝ)^2 / H
  real {ι : Type} [Fintype ι]
      (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
      (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
        (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → ∃ n : ℤ, |y ⬝ᵥ x - n| ≤ 1/8) :
      ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H
  torus {ι κ : Type} [Fintype ι] [Fintype κ]
      (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
        (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
        p ⬝ᵥ y = 0) :
      ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
        ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- Arith.Geometry.Transference
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open Real
open Module (Basis finrank)
open scoped Classical
open scoped RealInnerProductSpace
namespace TransferProof
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
section Blichfeldt
open MeasureTheory ZSpan
open scoped Pointwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]
private theorem exists_short (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E)
    {r : ℝ} (hr : 0 < r) (hd : |e.toBasis.det b| < r ^ finrank ℝ E) :
    ∃ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 ∧ ‖x‖ ≤ r * √(finrank ℝ E) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hm : MeasurableSet (r • fundamentalDomain e.toBasis) :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.measurableSet_image'
      (fundamentalDomain_measurableSet _)
  have (p : Submodule ℤ E) : VAddInvariantMeasure p E μ :=
    inferInstanceAs (VAddInvariantMeasure p.toAddSubgroup E μ)
  have hmeas (p : Submodule ℤ E) : MeasurableVAdd p E :=
    inferInstanceAs (MeasurableVAdd p.toAddSubgroup E)
  have hlt : μ (fundamentalDomain b) < μ (r • fundamentalDomain e.toBasis) := by
    rw [measure_fundamentalDomain b μ e.toBasis, μ.addHaar_smul_of_nonneg hr.le]
    exact (ENNReal.mul_lt_mul_iff_left
      ((ZSpan.isAddFundamentalDomain e.toBasis μ).measure_ne_zero (NeZero.ne μ))
      (fundamentalDomain_isBounded _).measure_lt_top.ne).mpr
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hd)
  obtain ⟨x, y, hxy, h⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (ZSpan.isAddFundamentalDomain b μ) hm.nullMeasurableSet hlt
  obtain ⟨_, ⟨_, ⟨s, hs, rfl⟩, rfl⟩, _, ⟨t, ht, rfl⟩, he⟩ := Set.not_disjoint_iff.mp h
  refine ⟨_, (x-y).property, fun h => sub_ne_zero.mpr hxy (Subtype.ext h), ?_⟩
  change y.val + r • t = x.val + r • s at he
  rw [show (x-y).val = r • (t-s) by
       rw [Submodule.coe_sub, smul_sub]; linear_combination (norm := abel) -he,
      norm_smul, Real.norm_of_nonneg hr.le]
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [le_sqrt (norm_nonneg _) (by positivity), ← e.sum_sq_norm_inner_right]
  rw [Module.finrank_eq_card_basis b]
  apply le_trans (b := ∑ _i : ι, (1 : ℝ)) _ (by simp)
  apply Finset.sum_le_sum
  intro i _
  apply pow_le_one₀ (norm_nonneg _)
  have hs := hs i
  have ht := ht i
  simp only [e.coe_toBasis_repr_apply, e.repr_apply_apply, Set.mem_Ico] at hs ht
  rw [Real.norm_eq_abs, abs_le, inner_sub_right]
  constructor <;> linarith
private theorem dual_basis (e : OrthonormalBasis ι ℝ E) (b : Basis ι ℝ E) :
    ∃ c : Basis ι ℝ E, (∀ i x, ⟪c i, x⟫ = b.repr x i) ∧
      |e.toBasis.det c| * |e.toBasis.det b| = 1 := by
  let D : E ≃ₗ[ℝ] StrongDual ℝ E := (InnerProductSpace.toDual ℝ E).toLinearEquiv
  let c := b.dualBasis.map (LinearMap.toContinuousLinearMap.trans D.symm)
  have h (i : ι) (x : E) : ⟪c i, x⟫ = b.repr x i := by
    change D (c i) x = _
    rw [Basis.map_apply, LinearEquiv.trans_apply, D.apply_symm_apply]
    exact b.dualBasis_apply i x
  refine ⟨c, h, ?_⟩
  have hd : (e.toBasis.toMatrix c).transpose * e.toBasis.toMatrix b = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Basis.toMatrix_apply,
      e.coe_toBasis_repr_apply, e.repr_apply_apply, real_inner_comm (c i)]
    rw [e.sum_inner_mul_inner, h]
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [← abs_mul, Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose,
    ← Matrix.det_mul, hd, Matrix.det_one, abs_one]
end Blichfeldt
private def Dual (Γ : Submodule ℤ E) (y : E) : Prop :=
  ∀ z ∈ Γ, ∃ n : ℤ, ⟪y, z⟫ = n
private theorem short_dual [Nontrivial E] (Γ : Submodule ℤ E)
    (hspan : Submodule.span ℝ (Γ : Set E) = ⊤)
    {h : ℝ} (hh : 0 < h) (hΓ : ∀ x ∈ Γ, x ≠ 0 → 2 * finrank ℝ E < ‖x‖ * h) :
    ∃ y, Dual Γ y ∧ y ≠ 0 ∧ ‖y‖ ≤ h := by
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have : DiscreteTopology Γ := by
    apply discreteTopology_of_isOpen_singleton_zero
    rw [Metric.isOpen_iff]
    rintro _ rfl
    refine ⟨2 * finrank ℝ E / h, by positivity, fun x hx => Subtype.ext ?_⟩
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ hh] at hx
    exact of_not_not (fun h => hx.asymm (hΓ _ x.property h))
  have : IsZLattice ℝ Γ := ⟨hspan⟩
  let b := Module.finBasisOfFinrankEq ℤ Γ (ZLattice.rank ℝ Γ)
  let a := b.ofZLatticeBasis ℝ Γ
  let e := stdOrthonormalBasis ℝ E
  let s := √(finrank ℝ E)
  have hs : 0 < s := by positivity
  have hs' : s ^ 2 = (finrank ℝ E : ℝ) := sq_sqrt hn.le
  have hd : (2*s/h) ^ finrank ℝ E ≤ |e.toBasis.det a| := by
    by_contra! hh'
    obtain ⟨x, hx, hx0, hxn⟩ := exists_short _ _ (by positivity) hh'
    rw [b.ofZLatticeBasis_span ℝ] at hx
    refine (hΓ x hx hx0).not_ge ((mul_le_mul_of_nonneg_right hxn hh.le).trans ?_)
    change 2*s/h*s*h ≤ _
    rw [mul_right_comm, div_mul_cancel₀ _ hh.ne', mul_assoc, ← sq, hs']
  obtain ⟨c, hc, hcd⟩ := dual_basis e a
  have hd' : |e.toBasis.det c| < (h/s) ^ finrank ℝ E := by
    by_contra! hh'
    have := mul_le_mul hh' hd (by positivity) (abs_nonneg _)
    rw [hcd, ← mul_pow, show h / s * (2*s/h) = 2 by field_simp] at this
    exact (one_lt_pow₀ (by norm_num) Module.finrank_pos.ne').not_ge this
  obtain ⟨y, hy, hy0, hyn⟩ := exists_short _ _ (by positivity) hd'
  refine ⟨y, ?_, hy0, hyn.trans (div_mul_cancel₀ _ hs.ne').le⟩
  obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hy
  suffices ∀ z : Γ, ∃ n : ℤ, ⟪∑ i, m i • c i, (z : E)⟫ = n from
    fun z hz => this ⟨z, hz⟩
  intro z
  use ∑ i, m i * b.repr z i
  rw [sum_inner, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, hc,
    b.ofZLatticeBasis_repr_apply ℝ, Int.cast_mul]
omit [FiniteDimensional ℝ E] in
private theorem primitive (Γ : Submodule ℤ E) (hs : Submodule.span ℝ (Γ : Set E) = ⊤)
    {y : E} (hd : Dual Γ y) (hy : y ≠ 0) :
    ∃ w, Dual Γ w ∧ ‖w‖ ≤ ‖y‖ ∧ ∃ z ∈ Γ, ⟪w, z⟫ = 1 := by
  let f := innerₛₗ ℝ y
  let H := ((f.toAddMonoidHom).comp Γ.toAddSubgroup.subtype).range.comap (Int.castAddHom ℝ)
  obtain ⟨d, hd'⟩ := IsAddCyclic.exists_generator (α := H)
  obtain ⟨z, hz⟩ := d.property
  change ⟪y, (z : E)⟫ = d.val at hz
  have ha (x : E) (hx : x ∈ Γ) : ∃ m : ℤ, ⟪y, x⟫ = m * (d.val : ℝ) := by
    obtain ⟨n, hn⟩ := hd x hx
    obtain ⟨m, hm⟩ := hd' ⟨n, ⟨⟨x, hx⟩, hn⟩⟩
    refine ⟨m, hn.trans ?_⟩
    have hm' : n = m * d.val := congrArg Subtype.val hm.symm
    exact_mod_cast hm'
  have hd0 : d.val ≠ 0 := by
    intro h
    have : Submodule.span ℝ (Γ : Set E) ≤ LinearMap.ker f :=
      Submodule.span_le.mpr fun x hx => by
        obtain ⟨m, hm⟩ := ha x hx
        exact show ⟪y, x⟫ = 0 by simp [hm, h]
    exact hy (inner_self_eq_zero.mp (@this y (by simp [hs])))
  have hd1 : 1 ≤ |(d.val : ℝ)| := by exact_mod_cast (show 1 ≤ |d.val| by have := abs_pos.mpr hd0; omega)
  have hd2 : (d.val : ℝ) ≠ 0 := by exact_mod_cast hd0
  refine ⟨(d.val : ℝ)⁻¹ • y, ?_, ?_, z, z.property, by
    rw [real_inner_smul_left, hz, inv_mul_cancel₀ hd2]⟩
  · intro x hx
    obtain ⟨m, hm⟩ := ha x hx
    exact ⟨m, by rw [real_inner_smul_left, hm]; field_simp⟩
  · rw [norm_smul, norm_inv, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd1)
open Submodule
private def Near (r : ℝ) := ∃ n : ℤ, |r-n| ≤ 1/8
private def Hyp (n : ℕ) (h : ℝ) (Γ : Submodule ℤ E) (x : E) :=
  ∀ y, Dual Γ y → ‖y‖^2 ≤ n * h^2 → Near ⟪y, x⟫
private def Claim (h : ℝ) (n : ℕ) : Prop :=
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F], finrank ℝ F = n →
  ∀ (Λ : Submodule ℤ F) (u : F), Hyp n h Λ u →
  ∃ z ∈ Λ, ‖u-z‖^2 * h^2 ≤ (n:ℝ)^3
variable {n : ℕ} {h : ℝ} {Γ : Submodule ℤ E} {x : E}
omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
private theorem short_sq (hh : 0 < h) {w : E} (hw : ‖w‖ ≤ h) :
    ‖w‖^2 ≤ (↑(n+1 : ℕ):ℝ) * h^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) hw _).trans
    (le_mul_of_one_le_left (by positivity) (by simp))
omit [FiniteDimensional ℝ E] in
private theorem combine (hh : 0 < h) {w : E} (hw : w ≠ 0)
    (ho : ‖(ℝ ∙ w)ᗮ.orthogonalProjectionOnto x‖^2 * h^2 ≤ (n:ℝ)^3)
    (hi : |⟪w, x⟫| * h ≤ (n+1) * ‖w‖) :
    ‖x‖^2 * h^2 ≤ (↑(n+1 : ℕ):ℝ)^3 := by
  have hpos := norm_pos_iff.mpr hw
  have hl : ‖(ℝ ∙ w).orthogonalProjectionOnto x‖ * h ≤ n + 1 := by
    change ‖(ℝ ∙ w).starProjection x‖ * h ≤ _
    rw [starProjection_singleton, RCLike.ofReal_real_eq_id, norm_smul,
      Real.norm_eq_abs, abs_div, id_eq, abs_of_pos (sq_pos_of_pos hpos)]
    field_simp
    rwa [mul_comm ‖w‖]
  rw [norm_sq_eq_add_norm_sq_projection x (ℝ ∙ w), add_mul, ← mul_pow]
  refine (add_le_add (pow_le_pow_left₀ (by positivity) hl _) ho).trans ?_
  push_cast
  nlinarith
private theorem near_small {r : ℝ} (hn : Near r) (hb : |r| ≤ 1/2) : |r| ≤ 1/8 := by
  obtain ⟨m, hm⟩ := hn
  have h : |m| < 1 := by
    have : |(m:ℝ)| < 1 := by rw [abs_le] at hb hm; rw [abs_lt]; constructor <;> linarith
    exact_mod_cast this
  have hm0 : m = 0 := by rw [abs_lt] at h; omega
  simpa [hm0] using hm
private theorem project (hh : 0 < h) (ih : Claim h n) (hn : finrank ℝ E = n+1)
    (hx : Hyp (n+1) h Γ x) {w : E} (hw : w ≠ 0)
    (he : (w ∈ Γ ∧ ‖w‖ * h ≤ 2 * (n+1)) ∨ (∀ z ∈ Γ, ⟪w, z⟫ = 0)) :
    ∃ z ∈ Γ, ‖x-z‖^2 * h^2 ≤ (↑(n+1 : ℕ):ℝ)^3 := by
  have hpos := norm_pos_iff.mpr hw
  have : Fact (finrank ℝ E = n+1) := ⟨hn⟩
  let W := (ℝ ∙ w)ᗮ
  let P := W.orthogonalProjectionOnto
  let Λ := Γ.map (P.toLinearMap.restrictScalars ℤ)
  have h₁ : Hyp n h Λ (P x) := by
    intro u hu hn
    rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
    apply hx u.val _ (hn.trans (by gcongr; omega))
    intro z hz
    rw [← inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact hu _ ⟨_, hz, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hb⟩ := ih (finrank_orthogonal_span_singleton hw) _ _ h₁
  change ‖P x - P z‖^2 * _ ≤ _ at hb
  rcases he with ⟨hwΓ, hwh⟩ | he
  · let r := ⟪w, x-z⟫ / ‖w‖^2
    refine ⟨_, Γ.add_mem hz (Γ.smul_mem (round r) hwΓ), combine hh hw ?_ ?_⟩
    · rwa [map_sub, map_add, map_zsmul,
        orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
    · have hr : r * ‖w‖^2 = ⟪w, x-z⟫ := div_mul_cancel₀ _ (by positivity)
      rw [← sub_sub, inner_sub_right, ← hr, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right,
        real_inner_self_eq_norm_sq, ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]
      calc
        _ = |r - (round r : ℝ)| * (‖w‖ * h) * ‖w‖ := by ring
        _ ≤ 1/2 * (2 * (n+1)) * ‖w‖ := by gcongr; exact abs_sub_round r
        _ = _ := by ring
  · refine ⟨_, hz, combine hh hw (by rwa [map_sub]) ?_⟩
    rw [inner_sub_right, he _ hz, sub_zero]
    refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg _) (by simp))
    by_contra! hbig
    have hne : ⟪w, x⟫ ≠ 0 := by intro h; rw [h, abs_zero, zero_mul] at hbig; exact hpos.asymm hbig
    let t := 1/2 / ⟪w, x⟫
    have hd : Dual Γ (t • w) := fun u hu =>
      ⟨0, by rw [real_inner_smul_left, he _ hu, mul_zero, Int.cast_zero]⟩
    have hs : ‖t • w‖ ≤ h := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      field_simp
      linarith
    have hnear := hx _ hd (short_sq hh hs)
    rw [real_inner_smul_left, div_mul_cancel₀ _ hne] at hnear
    have := near_small hnear (by norm_num)
    norm_num at this
omit [FiniteDimensional ℝ E] in
private theorem residue (hh : 0 < h) (hx : Hyp (n+1) h Γ x)
    {w : E} (hw : Dual Γ w) (hd : |⟪w, x⟫| ≤ 1/8) :
    |⟪w, x⟫| * h ≤ ‖w‖ := by
  by_contra! hbig
  have hd0 : 0 < |⟪w, x⟫| := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hbig) hh.le
  let m := ⌈1/4 / |⟪w, x⟫|⌉
  have hm : 1/4 ≤ m * |⟪w, x⟫| := (div_le_iff₀ hd0).mp (Int.le_ceil _)
  have hm' : m * |⟪w, x⟫| ≤ 1/2 := by
    have : ((m:ℝ)-1) * |⟪w, x⟫| < 1/4 :=
      (lt_div_iff₀ hd0).mp (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))
    linarith
  have hm0 : 0 < (m:ℝ) := pos_of_mul_pos_left (by linarith : 0 < m * |⟪w, x⟫|) hd0.le
  have hd : Dual Γ ((m:ℝ) • w) := by
    intro z hz
    obtain ⟨k, hk⟩ := hw z hz
    use m*k
    rw [real_inner_smul_left, hk, Int.cast_mul]
  have hs : ‖(m:ℝ) • w‖ ≤ h := by
    rw [norm_smul, Real.norm_of_nonneg hm0.le]
    linarith [mul_le_mul_of_nonneg_left hbig.le hm0.le,
      mul_le_mul_of_nonneg_right hm' hh.le]
  have hb := near_small (hx _ hd (short_sq hh hs))
  rw [real_inner_smul_left, abs_mul, abs_of_pos hm0] at hb
  linarith [hb hm']
private theorem interpolate {t a d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hd : |d| ≤ 1/8) (h₁ : Near (a + t*d)) (h₂ : Near (a + (t-1)*d)) : Near a := by
  obtain ⟨m, hm⟩ := h₁
  have hk : |a+(t-1)*d-m| ≤ 1/8 := near_small (by
      obtain ⟨k, hk⟩ := h₂
      exact ⟨k-m, by rwa [Int.cast_sub, sub_sub_sub_cancel_right]⟩)
    (by rw [abs_le] at *; constructor <;> linarith)
  use m
  rcases le_total d 0 with h|h <;> rw [abs_le] at * <;>
    constructor <;> nlinarith
omit [FiniteDimensional ℝ E] in
private theorem restrict (hx : Hyp (n+1) h Γ x)
    {w z : E} (hw : Dual Γ w) (hs : ‖w‖ ≤ h) (hd : |⟪w, x⟫| ≤ 1/8)
    (hz : z ∈ Γ) (ho : ⟪w, z⟫ = 1) :
    let W := (ℝ ∙ w)ᗮ
    Hyp n h (Γ.comap (W.subtype.restrictScalars ℤ)) (W.orthogonalProjectionOnto x) := by
  intro W u hu hn
  have step (s : ℝ) (k : ℤ) (hk : ⟪(u:E), z⟫ + s = k) (hs' : |s| ≤ 1) :
      Near (⟪(u:E), x⟫ + s*⟪w, x⟫) := by
    rw [← real_inner_smul_left, ← inner_add_left]
    apply hx
    · intro v hv
      obtain ⟨m, hm⟩ := hw v hv
      have hv' : v - m • z ∈ W := mem_orthogonal_singleton_iff_inner_right.mpr (by
        rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, hm, ho]
        ring)
      obtain ⟨l, hl⟩ := hu ⟨_, hv'⟩ (Γ.sub_mem hv (Γ.smul_mem m hz))
      change ⟪(u:E), v - m • z⟫ = _ at hl
      rw [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right] at hl
      use l + k*m
      rw [inner_add_left, real_inner_smul_left, hm, Int.cast_add, Int.cast_mul, ← hl, ← hk]
      ring
    · have hsw : ‖s • w‖ ≤ h := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) hs').trans hs
      have : ⟪w, (u:E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp u.property
      rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm w, this,
        mul_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add hn (pow_le_pow_left₀ (norm_nonneg _) hsw 2)
  let k := ⌈⟪(u:E), z⟫⌉
  let t := k - ⟪(u:E), z⟫
  have ht : 0 ≤ t := sub_nonneg.mpr (Int.le_ceil _)
  have ht' : t ≤ 1 := sub_le_iff_le_add'.mpr (Int.ceil_lt_add_one _).le
  rw [inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact interpolate ht ht' hd
    (step _ k (by dsimp [t]; ring) (by rwa [abs_of_nonneg ht]))
    (step _ (k-1) (by dsimp [t]; push_cast; ring) (by rw [abs_le]; constructor <;> linarith))
private theorem main (hh : 0 < h) (N : ℕ) : Claim h N := by
  induction N with
  | zero =>
      intro E _ _ _ hn Γ x hx
      have : Subsingleton E := Module.finrank_zero_iff.mp hn
      exact ⟨0, Γ.zero_mem, by simp [Subsingleton.elim x 0]⟩
  | succ n ih =>
      intro E _ _ _ hn Γ x hx
      have : Fact (finrank ℝ E = n+1) := ⟨hn⟩
      have : Nontrivial E := Module.finrank_pos_iff.mp (by rw [hn]; omega)
      by_cases hopen : Submodule.span ℝ (Γ : Set E) ≠ ⊤
      · have horth := mt orthogonal_eq_bot_iff.mp hopen
        obtain ⟨w, hw, hw0⟩ := exists_mem_ne_zero_of_ne_bot horth
        exact project hh ih hn hx hw0 (.inr fun z hz => by
          rw [real_inner_comm]; exact hw z (subset_span hz))
      rw [not_ne_iff] at hopen
      by_cases hΓ : ∀ u ∈ Γ, u ≠ 0 → 2 * finrank ℝ E < ‖u‖ * h
      swap
      · push Not at hΓ
        obtain ⟨u, hu, hu0, hs⟩ := hΓ
        exact project hh ih hn hx hu0 (.inl ⟨hu, by simpa [hn] using hs⟩)
      obtain ⟨y, hd, hy, hys⟩ := short_dual Γ hopen hh hΓ
      obtain ⟨w, hw, hws, z, hz, ho⟩ := primitive Γ hopen hd hy
      have hw0 : w ≠ 0 := by rintro rfl; simp at ho
      have hs := hws.trans hys
      obtain ⟨m, hm⟩ := hx w hw (short_sq hh hs)
      let x' := x - m • z
      have hd : |⟪w, x'⟫| ≤ 1/8 := by
        dsimp [x']
        rwa [inner_sub_right, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right, ho, mul_one]
      have hx' : Hyp (n+1) h Γ x' := by
        intro u hu hs
        obtain ⟨k, hk⟩ := hx _ hu hs
        obtain ⟨l, hl⟩ := hu _ (Γ.smul_mem m hz)
        exact ⟨k-l, by dsimp [x']; rwa [inner_sub_right, hl, Int.cast_sub,
          sub_sub_sub_cancel_right]⟩
      obtain ⟨u, hu, hb⟩ := ih (finrank_orthogonal_span_singleton hw0) _ _
        (restrict hx' hw hs hd hz ho)
      refine ⟨m • z + (u:E), Γ.add_mem (Γ.smul_mem m hz) hu, ?_⟩
      rw [← sub_sub]
      apply combine hh hw0
      · rwa [map_sub, orthogonalProjectionOnto_mem_subspace_eq_self]
      · rw [inner_sub_right, mem_orthogonal_singleton_iff_inner_right.mp u.property, sub_zero]
        exact (residue hh hx' hw hd).trans (le_mul_of_one_le_left (norm_nonneg _) (by simp))
private theorem euclidean (Γ : Submodule ℤ E) (x : E) (H : ℝ) (hH : 0 < H)
    (hx : ∀ y, ‖y‖ ≤ H → Dual Γ y → Near ⟪y, x⟫) :
    ∃ z ∈ Γ, ‖z-x‖ ≤ (finrank ℝ E : ℝ)^2 / H := by
  cases subsingleton_or_nontrivial E
  · exact ⟨0, Γ.zero_mem, by rw [Subsingleton.elim x 0, sub_zero, norm_zero]; positivity⟩
  let n : ℝ := finrank ℝ E
  have hn : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  let h := H / √n
  have he : n * h^2 = H^2 := by
    rw [div_pow, sq_sqrt hn.le]
    field_simp
  have hx' : Hyp (finrank ℝ E) h Γ x := fun y hd hs =>
    hx y ((sq_le_sq₀ (norm_nonneg _) hH.le).mp (hs.trans_eq he)) hd
  obtain ⟨z, hz, hs⟩ := main (by positivity : 0 < h) _ rfl Γ x hx'
  refine ⟨z, hz, ?_⟩
  change ‖z-x‖ ≤ n^2 / H
  rw [norm_sub_rev, le_div_iff₀ hH, ← sq_le_sq₀ (by positivity) (by positivity),
    mul_pow, ← he]
  change _ ≤ n^3 at hs
  linear_combination n * hs
private theorem ellipsoid {F : Type} [AddCommGroup F] [Module ℝ F]
    (T : E →ₗ[ℝ] F) (hs : Function.Surjective T)
    (Γ : Submodule ℤ F) (x : F) (H : ℝ) (hH : 0 < H)
    (hx : ∀ f : Module.Dual ℝ F, (∀ u, f (T u) ≤ H * ‖u‖) →
      (∀ z ∈ Γ, ∃ n : ℤ, f z = n) → Near (f x)) :
    ∃ u, x - T u ∈ Γ ∧ ‖u‖ ≤ (finrank ℝ F : ℝ)^2 / H := by
  let W := T.kerᗮ
  let P := W.orthogonalProjectionOnto
  let S := T.domRestrict W
  have hp (u : E) : S (P u) = T u := by
    have h : u - W.starProjection u ∈ Wᗮ := sub_starProjection_mem_orthogonal u
    rw [orthogonal_orthogonal] at h
    exact (sub_eq_zero.mp (by rw [← map_sub]; exact h) : T u = T (P u)).symm
  have hb : Function.Bijective S := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun w hw => Subtype.ext ?_, ?_⟩
    · exact inner_self_eq_zero.mp (w.property w hw)
    · intro z
      obtain ⟨u, rfl⟩ := hs z
      exact ⟨_, hp u⟩
  let e := (LinearEquiv.ofBijective _ hb).symm
  let Λ := Γ.comap (S.restrictScalars ℤ)
  have he (z : F) : S (e z) = z := e.symm_apply_apply z
  obtain ⟨w, hw, hd⟩ := euclidean Λ (e x) H hH (fun y hy hd => by
    apply hx ((innerₛₗ ℝ y).comp e.toLinearMap)
    · intro u
      change ⟪y, e (T u)⟫ ≤ _
      rw [show e (T u) = P u from hb.1 ((he _).trans (hp u).symm),
        inner_orthogonalProjectionOnto_eq_of_mem_left]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
    · intro z hz
      exact hd _ (show S (e z) ∈ Γ by rwa [he]))
  refine ⟨((e x - w : W) : E), ?_, ?_⟩
  · change x - S (e x - w) ∈ Γ
    rw [map_sub, he, sub_sub_cancel]
    exact hw
  · change ‖e x - w‖ ≤ _
    rwa [e.finrank_eq, norm_sub_rev]
variable {ι κ : Type} [Fintype ι] [Fintype κ]
private theorem dual_dot {K : Type} [Field K] (f : Module.Dual K (ι → K)) (z : ι → K) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ z = f z := by
  have h : ∑ i, z i • Pi.single i (1:K) = z := by ext; simp [Pi.single_apply]
  simpa only [map_sum, map_smul, dotProduct, smul_eq_mul, mul_comm] using congrArg f h
open WithLp
private theorem sup_norm (Γ : Submodule ℤ (ι → ℝ)) (x : ι → ℝ) (H : ℝ) (hH : 0 < H)
    (hx : ∀ y : ι → ℝ, (∀ i, |y i| ≤ H) →
      (∀ z ∈ Γ, ∃ n : ℤ, y ⬝ᵥ z = n) → Near (y ⬝ᵥ x)) :
    ∃ z ∈ Γ, ‖z - x‖ ≤ (Fintype.card ι : ℝ)^2 / H := by
  let Λ := Γ.comap ((WithLp.linearEquiv 2 ℝ _).toLinearMap.restrictScalars ℤ)
  have he (y : EuclideanSpace ℝ ι) (z : ι → ℝ) : ⟪y, toLp 2 z⟫ = y.ofLp ⬝ᵥ z := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  obtain ⟨w, hw, hd⟩ := euclidean Λ (toLp 2 x) H hH (fun y hy hd => by
    rw [he]
    apply hx _ (fun i => (PiLp.norm_apply_le _ _).trans hy)
    intro z hz
    rw [← he]
    exact hd _ hz)
  refine ⟨w.ofLp, hw, ?_⟩
  rw [← finrank_euclideanSpace (𝕜 := ℝ)]
  refine le_trans ?_ hd
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le (w - toLp 2 x))
open Matrix
private theorem complex_ellipsoid {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] (T : F →ₗ[ℂ] (ι → ℂ)) (hs : Function.Surjective T)
    (x : ι → ℂ) (H : ℝ) (hH : 0 < H)
    (hx : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ u, ‖p ⬝ᵥ T u‖ ≤ H * ‖u‖) → p ⬝ᵥ x = 0) :
    ∃ u, (∀ i, x i - T u i ∈ gaussian) ∧ ‖u‖ ≤ (2 * Fintype.card ι : ℝ)^2 / H := by
  let Γ := Submodule.pi Set.univ (fun _ : ι => gaussian.toAddSubgroup.toIntSubmodule)
  have hn : (finrank ℝ (ι → ℂ) : ℝ) = 2 * Fintype.card ι := by
    simp [Module.finrank_pi_fintype, mul_comm,
      Module.finrank_eq_card_basis Complex.basisOneI]
  rw [← hn]
  let := InnerProductSpace.rclikeToReal ℂ F
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  apply Exists.imp (fun u h => ⟨fun i => h.1 i trivial, h.2⟩)
    (ellipsoid (T.restrictScalars ℝ) hs Γ x H hH ?_)
  intro f hb hd
  let p := fun i => f.extendRCLike (Pi.single i 1) (𝕜 := ℂ)
  have hp := dual_dot (f.extendRCLike (𝕜 := ℂ))
  rw [← f.re_extendRCLike_apply (𝕜 := ℂ), ← hp, hx p, map_zero]
  · exact ⟨0, by norm_num⟩
  · intro i
    have he : Pi.single i 1 ∈ Γ := by
      intro j _
      change (Pi.single i (1:ℂ) : ι → ℂ) j ∈ gaussian
      rw [Pi.single_apply]
      split
      · exact gaussian.one_mem
      · exact gaussian.zero_mem
    obtain ⟨m, hm⟩ := hd _ he
    obtain ⟨n, hn⟩ := hd (Complex.I • Pi.single i 1) (fun j hj =>
      gaussian.mul_mem I_mem_gaussian (he j hj))
    dsimp [p]
    rw [f.extendRCLike_apply]
    change (↑(f _) : ℂ) - Complex.I * ↑(f (Complex.I • Pi.single i 1)) ∈ _
    rw [hm, hn, Complex.ofReal_intCast, Complex.ofReal_intCast]
    exact gaussian.sub_mem (intCast_mem gaussian _)
      (gaussian.mul_mem I_mem_gaussian (intCast_mem gaussian _))
  · intro u
    rw [hp]
    have ha : ‖f.extendRCLike (T u) (𝕜 := ℂ)‖ ^2 ≤
        H * (‖f.extendRCLike (T u) (𝕜 := ℂ)‖ * ‖u‖) := by
      rw [f.norm_extendRCLike_apply_sq, ← map_smul]
      apply (hb _).trans
      rw [norm_smul, Complex.norm_conj]
    nlinarith [show 0 ≤ H * ‖u‖ by positivity]
private theorem torus (X : Matrix ι κ ℂ) (y : ι → ℂ) (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε)
    (hy : ∀ p : ι → ℂ, (∀ i, p i ∈ gaussian) →
      (∀ i, ε * ‖p i‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
      (∀ j, B * ‖(p ᵥ* X) j‖ ≤ 100 * ((Fintype.card ι : ℝ)+1)^3) →
      p ⬝ᵥ y = 0) :
    ∃ z : κ → ℂ, (∀ j, ‖z j‖ ≤ B) ∧
      ∀ i, ∃ g ∈ gaussian, ‖y i - (X *ᵥ z) i - g‖ ≤ ε := by
  let F := EuclideanSpace ℂ (ι ⊕ κ)
  let L : F →ₗ[ℂ] (ι → ℂ) := ⟨⟨fun u i => u (.inl i), by intros; rfl⟩, by intros; rfl⟩
  let R : F →ₗ[ℂ] (κ → ℂ) := ⟨⟨fun u i => u (.inr i), by intros; rfl⟩, by intros; rfl⟩
  let T := (ε : ℂ) • L + X.mulVecLin.comp ((B : ℂ) • R)
  have ht (u : F) : T u = (ε : ℂ) • L u + X *ᵥ ((B : ℂ) • R u) := rfl
  have hs : Function.Surjective T := by
    intro v
    refine ⟨toLp 2 (Sum.elim ((ε : ℂ)⁻¹ • v) 0), ?_⟩
    change (ε : ℂ) • (ε : ℂ)⁻¹ • v + X *ᵥ ((B : ℂ) • 0) = v
    rw [smul_inv_smul₀ (by exact_mod_cast hε.ne'), smul_zero, mulVec_zero, add_zero]
  let H := 100 * ((Fintype.card ι : ℝ)+1)^3
  have hH : 0 < H := by positivity
  obtain ⟨u, hu, hd⟩ := complex_ellipsoid T hs y H hH (by
    intro p hp hb
    apply hy p hp
    · intro i
      let v : F := PiLp.single 2 (.inl i) 1
      have hl : L v = Pi.single i 1 := by
        funext j
        change v (.inl j) = _
        simp [v, PiLp.single_apply, Pi.single_apply]
      have hr : R v = 0 := by
        funext j
        change v (.inr j) = 0
        simp [v]
      specialize hb v
      rw [show ‖v‖ = 1 by rw [PiLp.norm_single, norm_one], mul_one] at hb
      simpa only [ht, hl, hr, smul_zero, mulVec_zero, add_zero, dotProduct_smul,
        dotProduct_single, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le] using hb
    · intro j
      let v : F := PiLp.single 2 (.inr j) 1
      have hl : L v = 0 := by
        funext i
        change v (.inl i) = 0
        simp [v]
      have hr : R v = Pi.single j 1 := by
        funext i
        change v (.inr i) = _
        simp [v, PiLp.single_apply, Pi.single_apply]
      specialize hb v
      rw [show ‖v‖ = 1 by rw [PiLp.norm_single, norm_one], mul_one] at hb
      simpa only [ht, hl, hr, smul_zero, zero_add, dotProduct_mulVec, dotProduct_smul,
        dotProduct_single, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le] using hb)
  have hd' : ‖u‖ ≤ 1 := by
    refine hd.trans ((div_le_one hH).mpr ?_)
    dsimp [H]
    nlinarith [show (0:ℝ) ≤ (Fintype.card ι : ℝ)^3 by positivity]
  refine ⟨(B : ℂ) • R u, fun j => ?_, fun i => ⟨_, hu i, ?_⟩⟩
  · rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hB.le]
    exact mul_le_of_le_one_right hB.le ((PiLp.norm_apply_le u (.inr j)).trans hd')
  · rw [ht, Pi.add_apply, sub_sub_sub_cancel_left, add_sub_cancel_right, Pi.smul_apply,
      norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_le_of_le_one_right hε.le ((PiLp.norm_apply_le u (.inl i)).trans hd')
end TransferProof
theorem TransferLaws.assemblyStep : TransferLaws where
  euclidean := TransferProof.euclidean
  real := TransferProof.sup_norm
  torus := TransferProof.torus
end OAI.NumberTheory.Transcendence.Arith
end
end
end

-- Tensor.Dual.Probe
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
public structure Probe (I : Type) [Fintype I]
    (target : I → ℤ) (cheap : ∀ n : ℕ, ((Fin n → I) → ℂ) → Prop) (B H : ℝ) where
  n : ℕ
  pos : 0 < n
  f : (Fin n → I) → ℤ
  small (w : Fin n → I) : |(f w : ℝ)| ≤ (2 : ℝ) ^ (H * n)
  nonzero : f ⬝ᵥ (fun w => ∏ k, target (w k)) ≠ 0
  annihilate (x : (Fin n → I) → qbar)
      (sym : ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → I), x (w ∘ σ) = x w)
      (integral : ∀ w, IsIntegral ℤ (x w))
      (house : ∀ (σ : qbar →+* ℂ) w, ‖σ (x w)‖ ≤ (2 : ℝ) ^ (B * n))
      (cheaply : ∀ (σ : qbar →+* ℂ), cheap n (σ ∘ x)) :
    (fun w => (f w : qbar)) ⬝ᵥ x = 0
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- Tensor.Dual.Separation
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {I : Type} [Fintype I]
section Arithmetic
open NumberField
variable {K : Type} [Field K] [NumberField K]
omit [Fintype I] in
lemma coeff_mem (S : Submodule ℂ (I → ℂ)) (x : I → 𝓞 K)
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (j : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) ∈ S := by
  classical
  let a := (integralBasis K).traceDual j
  have eq : (fun i => ((RingOfIntegers.basis K).repr (x i) j : ℂ)) =
      ∑ σ : K →ₐ[ℚ] ℂ, σ a • (fun i => σ (x i)) := by
    funext i
    have h := (integralBasis K).traceDual.traceDual_repr_apply (algebraMap _ _ (x i)) j
    rw [Module.Basis.traceDual_traceDual, integralBasis_repr_apply,
      Algebra.traceForm_apply, mul_comm] at h
    have h' := congrArg (algebraMap ℚ ℂ) h
    rw [trace_eq_sum_embeddings] at h'
    simpa [a] using h'
  rw [eq]
  exact S.sum_mem fun σ _ => S.smul_mem _ (hx σ.toRingHom)
lemma annihilate_integral (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → K) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : K →+* ℂ, (fun i => σ (x i)) ∈ S)
    (small : ∀ σ : K →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    ∑ i, (f i : K) * x i = 0 := by
  let y (i) : 𝓞 K := ⟨x i, int i⟩
  have : ∃ b : 𝓞 K, ∑ i, f i • y i = m • b := by
    let e := (RingOfIntegers.basis K).equivFun
    have hd (j) : m ∣ e (∑ i, f i • y i) j := by
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      exact div (fun i => e (y i) j)
        (by simpa only [e, Module.Basis.equivFun_apply] using coeff_mem S y hx j)
    choose c hc using hd
    refine ⟨e.symm c, e.injective ?_⟩
    rw [map_smul, e.apply_symm_apply]
    exact funext hc
  obtain ⟨b, hb⟩ := this
  have eq : ∑ i, (f i : K) * x i = (m : K) * b := by
    have h := congrArg (algebraMap (𝓞 K) K) hb
    simp only [zsmul_eq_mul, map_sum, map_mul, map_intCast] at h
    exact h
  suffices b = 0 by rw [eq, this]; simp
  by_contra hn
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm hn
  apply (small σ).not_ge
  have agree : (∑ i, (f i : ℂ) * σ (x i)) = ∑ i, (g i : ℂ) * σ (x i) := by
    let B := RingOfIntegers.basis K
    have expn (i) : σ (x i) = ∑ j, (B.repr (y i) j : ℂ) * σ (B j) := by
      have h := congrArg (σ.comp (algebraMap (𝓞 K) K)) (B.sum_repr (y i)).symm
      simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast] at h
      exact h
    simp only [expn, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 1
    have h := congrArg Complex.ofReal (dot (fun i => B.repr (y i) j) (coeff_mem S y hx j))
    simpa [dotProduct] using h
  rw [← agree]
  have e : (∑ i, (f i : ℂ) * σ (x i)) = (m : ℂ) * σ b := by
    simpa only [map_sum, map_mul, map_intCast] using congrArg σ eq
  rw [e, norm_mul, Complex.norm_intCast, abs_of_pos (by positivity)]
  exact le_mul_of_one_le_right (by positivity) hσ
set_option synthInstance.maxHeartbeats 80000 in
lemma annihilate_atom (S : Submodule ℂ (I → ℂ))
    (f : I → ℤ) (m : ℤ) (hm : 0 < m)
    (div : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S → m ∣ f ⬝ᵥ z)
    (g : I → ℝ)
    (dot : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ S →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ))
    (x : I → qbar) (int : ∀ i, IsIntegral ℤ (x i))
    (hx : ∀ σ : qbar →+* ℂ, (σ ∘ x) ∈ S)
    (small : ∀ σ : qbar →+* ℂ, ‖∑ i, (g i : ℂ) * σ (x i)‖ < m) :
    (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  let E := IntermediateField.adjoin ℚ (Set.range x)
  have fd : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have : NumberField E := @NumberField.mk _ _ _ fd
  let y : I → E := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have ext (σ : E →+* ℂ) : ∃ τ : qbar →+* ℂ, ∀ i, σ (y i) = τ (x i) := by
    let := σ.toAlgebra
    have : Algebra.IsAlgebraic E qbar := Algebra.IsAlgebraic.tower_top (K := ℚ) E
    let g : qbar →ₐ[E] ℂ := IsAlgClosed.lift
    exact ⟨g.toRingHom, fun i => (g.commutes (y i)).symm⟩
  have h : ∑ i, (f i : E) * y i = 0 := by
    apply annihilate_integral S f m hm div g dot
    · intro i
      exact (isIntegral_algHom_iff (E.val.restrictScalars ℤ) E.val.injective).mp (int i)
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact hx τ
    · intro σ
      obtain ⟨τ, ht⟩ := ext σ
      simp only [ht]
      exact small τ
  have h' := congrArg E.val h
  simp only [map_sum, map_mul, map_intCast, map_zero] at h'
  exact h'
end Arithmetic
omit [Fintype I] in
lemma points_zero (T : Submodule ℂ (I → ℂ)) :
    (fun i => ((0 : I → ℤ) i : ℂ)) ∈ T := by
  simp only [Pi.zero_apply, Int.cast_zero]
  exact T.zero_mem
lemma points_retract (T : Submodule ℂ (I → ℂ)) :
    ∃ p : (I → ℤ) →ₗ[ℤ] (I → ℤ), (∀ z, (fun i => (p z i : ℂ)) ∈ T) ∧
      ∀ z, (fun i => (z i : ℂ)) ∈ T → p z = z := by
  let c : (I → ℤ) →ₗ[ℤ] (I → ℂ) :=
    ⟨⟨fun z i => z i, by intros; ext; simp⟩, by intros; ext; simp⟩
  let q := T.mkQ.restrictScalars ℤ ∘ₗ c
  have : Module.IsTorsionFree ℤ ((I → ℂ) ⧸ T) := Module.IsTorsionFree.trans ℂ
  obtain ⟨g, hg⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  have ker (z) : q.rangeRestrict z = 0 ↔ (fun i => (z i : ℂ)) ∈ T := by
    rw [Subtype.ext_iff]; exact Submodule.Quotient.mk_eq_zero _
  refine ⟨LinearMap.id - g ∘ₗ q.rangeRestrict, fun z => (ker _).mp ?_, fun z hz => ?_⟩
  · rw [LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact (DFunLike.congr_fun hg (q.rangeRestrict z)).symm
  · simp [(ker z).mpr hz]
lemma extend_integer (T : Submodule ℂ (I → ℂ)) (g : I → ℝ)
    (int : ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ∃ a : ℤ, (g ⬝ᵥ fun i => (z i : ℝ)) = a) :
    ∃ f : I → ℤ, ∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
      ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ) := by
  classical
  obtain ⟨p, hp, hp'⟩ := points_retract T
  choose f hf using fun i => int _ (hp (Pi.single i 1))
  refine ⟨f, fun z hz => ?_⟩
  have e : ∑ i, z i • p (Pi.single i 1) = z := by
    simp only [← map_smul, ← map_sum]
    rw [show ∑ i, z i • Pi.single i (1:ℤ) = z from by ext; simp [Pi.single_apply]]
    exact hp' z hz
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, ← hf, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  nth_rw 2 [← e]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
public def mesh (S T : Submodule ℂ (I → ℂ)) (D Q : ℤ) : AddSubgroup (I → ℝ) where
  carrier := {x | ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
    ∀ i, x i = (z i : ℝ) / D + Q * d i}
  zero_mem' := ⟨0, 0, points_zero _, points_zero _, by simp⟩
  add_mem' := by
    rintro x y ⟨z, d, hz, hd, hx⟩ ⟨w, c, hw, hc, hy⟩
    refine ⟨z+w, d+c, ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Int.cast_add]
      exact S.add_mem hz hw
    · simp only [Pi.add_apply, Int.cast_add]
      exact T.add_mem hd hc
    · intro i
      simp only [Pi.add_apply, Int.cast_add, hx, hy, add_div]
      ring
  neg_mem' := by
    rintro x ⟨z, d, hz, hd, hx⟩
    refine ⟨-z, -d, ?_, ?_, ?_⟩
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact S.neg_mem hz
    · simp only [Pi.neg_apply, Int.cast_neg]
      exact T.neg_mem hd
    · intro i
      simp only [Pi.neg_apply, Int.cast_neg, hx]
      ring
theorem mesh_separate_restricted [Arith.TransferLaws]
    (S T : Submodule ℂ (I → ℂ)) (sub : S ≤ T) (Y : I → ℝ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧ (fun i => (d i : ℂ)) ∈ T ∧
      ∀ i, |Y i - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ (f : I → ℤ) (g : I → ℝ), (∀ i, |g i| ≤ Q * H) ∧ g ⬝ᵥ Y ≠ 0 ∧
      (∀ z : I → ℤ, (fun i => (z i : ℂ)) ∈ T →
        ((f ⬝ᵥ z : ℤ) : ℝ) = g ⬝ᵥ fun i => (z i : ℝ)) ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  have Dpos : 0 < (D:ℝ) := by exact_mod_cast hD
  have Qpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  obtain ⟨y, hy, hdual, hnon⟩ : ∃ y : I → ℝ, (∀ i, |y i| ≤ H) ∧
      (∀ x ∈ mesh S T D Q, ∃ a : ℤ, y ⬝ᵥ x = a) ∧
      y ⬝ᵥ Y ≠ 0 := by
    by_contra! bad
    obtain ⟨x, ⟨z, d, hz, hd, heq⟩, hx⟩ :=
      Arith.TransferLaws.real (mesh S T D Q).toIntSubmodule
        Y H hH (fun y hy hd => ⟨0, by rw [bad y hy hd]; norm_num⟩)
    refine hfar ⟨z, d, hz, hd, fun i => ?_⟩
    rw [sub_sub, ← heq, abs_sub_comm]
    exact (norm_le_pi_norm (x - Y) i).trans hx
  let g := (Q : ℝ) • y
  have hsmall (i) : |g i| ≤ Q * H := by
    simp only [g, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos Qpos]
    exact mul_le_mul_of_nonneg_left (hy i) Qpos.le
  obtain ⟨f, dot⟩ := extend_integer T g fun z hz => by
    simp only [g, smul_dotProduct, ← dotProduct_smul]
    exact hdual _ ⟨0, z, points_zero _, hz, by simp⟩
  refine ⟨f, g, hsmall, ?_, dot, ?_⟩
  · unfold g
    rw [smul_dotProduct, smul_eq_mul]
    exact mul_ne_zero Qpos.ne' hnon
  intro x xint xhouse hx
  refine annihilate_atom S f (Q * D) (mul_pos hQ hD) ?_ g (fun z hz => dot z (sub hz)) x xint hx ?_
  · intro z hz
    have hm : (D : ℝ)⁻¹ • (fun i => (z i : ℝ)) ∈ mesh S T D Q :=
      ⟨z, 0, hz, points_zero _, by simp [div_eq_inv_mul]⟩
    obtain ⟨a, ha⟩ := hdual _ hm
    rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ Dpos.ne'] at ha
    refine ⟨a, ?_⟩
    apply_fun (fun z : ℤ => (z : ℝ))
    · simp only [dot z (sub hz), g, smul_dotProduct, ha, smul_eq_mul, Int.cast_mul, mul_assoc]
    · exact Int.cast_injective
  · intro σ
    rw [Int.cast_mul]
    calc
      _ ≤ ∑ _i : I, Q * H * B := by
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hsmall i) (xhouse σ i) (norm_nonneg _) (by positivity)
      _ = Q * ((Fintype.card I : ℝ) * H * B) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ < _ := mul_lt_mul_of_pos_left hgap Qpos
theorem mesh_separate [Arith.TransferLaws]
    (S : Submodule ℂ (I → ℂ)) (Y : I → ℤ)
    (D Q : ℤ) (hD : 0 < D) (hQ : 0 < Q)
    (H B : ℝ) (hH : 0 < H)
    (hgap : (Fintype.card I : ℝ) * H * B < D)
    (hfar : ¬ ∃ z d : I → ℤ, (fun i => (z i : ℂ)) ∈ S ∧
      ∀ i, |(Y i : ℝ) - z i / D - Q * d i| ≤ (Fintype.card I : ℝ)^2/H) :
    ∃ f : I → ℤ, (∀ i, |(f i : ℝ)| ≤ Q * H) ∧ f ⬝ᵥ Y ≠ 0 ∧
      ∀ x : I → qbar, (∀ i, IsIntegral ℤ (x i)) →
        (∀ (σ : qbar →+* ℂ) i, ‖σ (x i)‖ ≤ B) →
        (∀ σ : qbar →+* ℂ, σ ∘ x ∈ S) →
        (fun i => (f i : qbar)) ⬝ᵥ x = 0 := by
  classical
  obtain ⟨f, g, hsmall, hnon, dot, ann⟩ := mesh_separate_restricted S ⊤ le_top
    (fun i => (Y i : ℝ)) D Q hD hQ H B hH hgap (by
      rintro ⟨z, d, hz, -, he⟩; exact hfar ⟨z, d, hz, he⟩)
  refine ⟨f, ?_, ?_, ann⟩
  · intro i
    have : (f i : ℝ) = g i := by
      simpa [dotProduct, Pi.single_apply] using dot (Pi.single i 1) trivial
    rw [this]; exact hsmall i
  · rw [← dot Y trivial] at hnon
    exact_mod_cast hnon
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

-- Tensor.Dual.SplitPowerEval
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
variable {I : Type*} {n : ℕ}
namespace PairVanishes
variable [Finite I] {f : (Fin n → I) → ℤ} {θ : ℝ} {σ K : Type*} [Field K]
open MvPolynomial
lemma of_zcl (a b : I → MvPolynomial σ K) {S : Set (σ → K)}
    (h : ∀ y ∈ S, PairVanishes f θ (eval y ∘ a) (eval y ∘ b))
    {x : σ → K} (hx : x ∈ zcl S) :
    PairVanishes f θ (eval x ∘ a) (eval x ∘ b) := by
  intro j hj
  rw [← map_splitDot]
  apply hx
  intro y hy
  rw [map_splitDot]
  exact h y hy j hj
lemma of_zcl_left {a b : I → K} {S : Set (I → K)}
    (ha : a ∈ zcl S) (h : ∀ x ∈ S, PairVanishes f θ x b) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) X (C ∘ b)
    (by simpa [Function.comp_def] using h) ha
lemma of_zcl_right {a b : I → K} {S : Set (I → K)}
    (hb : b ∈ zcl S) (h : ∀ y ∈ S, PairVanishes f θ a y) :
    PairVanishes f θ a b := by
  simpa [Function.comp_def] using of_zcl (f := f) (θ := θ) (C ∘ a) X
    (by simpa [Function.comp_def] using h) hb
lemma of_grid {a b : I → MvPolynomial σ K} (s : σ → Set K) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x : σ → K, (∀ i, x i ∈ s i) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b := by
  intro j hj
  apply funext_set s hs
  intro y hy
  rw [map_splitDot, map_zero]
  exact h y (fun i ↦ hy i (Set.mem_univ _)) j hj
lemma of_roots [CharZero K] [IsAlgClosed K] {a b : I → MvPolynomial σ K}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) → PairVanishes f θ (eval x ∘ a) (eval x ∘ b)) :
    PairVanishes f θ a b :=
  of_grid _ (fun _ ↦ infinite_roots K) h
lemma of_roots_map [CharZero K] [IsAlgClosed K] {R : Type*} [CommRing R]
    (φ : R →+* K) (hi : Function.Injective φ) {a b : I → MvPolynomial σ R}
    (h : ∀ x : σ → K, (∀ i, IsOfFinOrder (x i)) →
      PairVanishes f θ (eval₂Hom φ x ∘ a) (eval₂Hom φ x ∘ b)) :
    PairVanishes f θ a b := by
  apply (map_iff _ (map_injective φ hi)).mp
  apply of_roots
  intro x hx
  simpa [Function.comp_def, eval_map] using h x hx
end PairVanishes
open Finset
lemma isIntegral_splitPower {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {a b : I → A} (ha : ∀ x, IsIntegral R (a x)) (hb : ∀ x, IsIntegral R (b x))
    (j : ℕ) (i : Fin n → I) :
    IsIntegral R (splitPower n j a b i) := by
  rw [splitPower_sum]
  exact IsIntegral.sum _ fun _ _ ↦ (IsIntegral.prod _ fun _ _ ↦ hb _).mul
    (IsIntegral.prod _ fun _ _ ↦ ha _)
lemma norm_splitPower_le_bits {K : Type*} [NormedField K] {a b : I → K} {B : ℝ}
    (ha : ∀ x, ‖a x‖ ≤ (2 : ℝ)^B) (hb : ∀ x, ‖b x‖ ≤ (2 : ℝ)^B)
    (j : ℕ) (i : Fin n → I) :
    ‖splitPower n j a b i‖ ≤ (2 : ℝ)^((B+1)*n) := by
  rw [splitPower_sum_ite, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_add (by norm_num), Real.rpow_one, mul_pow, mul_comm]
  apply (norm_sum_le_of_le _ (n := fun _ ↦ ((2 : ℝ)^B)^n) ?_).trans
  · simpa using mul_le_mul_of_nonneg_right
      (show (n.choose j : ℝ) ≤ 2^n by exact_mod_cast Nat.choose_le_two_pow n j)
      (show 0 ≤ ((2 : ℝ)^B)^n by positivity)
  · intro s _
    rw [norm_prod]
    have h : (∏ _k : Fin n, (2 : ℝ)^B) = ((2 : ℝ)^B)^n := by simp
    rw [← h]
    apply prod_le_prod (fun _ _ ↦ norm_nonneg _)
    intro k _
    split
    · exact hb _
    · exact ha _
open Polynomial
variable [Finite I]
section
variable {R : Type*} [CommRing R]
lemma splitDot_eq_coeff (f : (Fin n → I) → ℤ) (j : ℕ) (a b : I → R) :
    splitDot f j a b =
      (splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0).coeff j := by
  let := Fintype.ofFinite I
  rw [splitDot_zero, finsetSum_coeff, splitDot_sum]
  simp [splitPower]
lemma splitDot_add (f : (Fin n → I) → ℤ) (a b : I → R) :
    splitDot f 0 (a + b) 0 = ∑ k ∈ range (n+1), splitDot f k a b := by
  let P := splitDot f 0 (C ∘ a + (X : R[X]) • (C ∘ b)) 0
  have hcoeff (j) : P.coeff j = splitDot f j a b := (splitDot_eq_coeff ..).symm
  have hd : P.natDegree < n + 1 := by
    rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hcoeff, splitDot_of_lt f hj]
  have heval : (evalRingHom 1) P = splitDot f 0 (a + b) 0 := by
    dsimp only [P]
    rw [map_splitDot]
    congr 1 <;> ext <;> simp
  rw [← heval, coe_evalRingHom, eval_eq_sum_range' hd]
  simp [hcoeff]
lemma splitDot_translate (f : (Fin n → I) → ℤ) (j : ℕ) (a e b : I → R) :
    splitDot f j (a + e) b = ∑ k ∈ range (n+1),
      (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j := by
  have h : C ∘ (a + e) = C ∘ a + C ∘ e := by funext; simp
  rw [splitDot_eq_coeff, h, add_assoc, splitDot_add, finsetSum_coeff]
lemma PairVanishes.add_base {f : (Fin n → I) → ℤ} {θ : ℝ} {a b : I → R}
    (h : PairVanishes f θ a b) (t : R) :
    PairVanishes f θ a (b + t • a) := by
  intro j hj
  have hf : C ∘ a + (X : R[X]) • (C ∘ (b + t • a)) =
      (1 + X * C t) • (C ∘ a) + (X : R[X]) • (C ∘ b) := by
    funext
    simp
    ring
  rw [splitDot_eq_coeff, hf, splitDot_add, finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [splitDot_smul_right, splitDot_smul_left, ← map_splitDot, coeff_X_pow_mul']
  split_ifs with hk
  · rw [h k ((Nat.cast_le.mpr hk).trans hj)]
    simp
  · rfl
lemma coeff_splitDot (f : (Fin n → I) → ℤ) (k j : ℕ) (a e b : I → R)
    [Fintype (Fin n → I)] :
    (splitDot f k (C ∘ a) (C ∘ e + (X : R[X]) • (C ∘ b))).coeff j =
      ∑ i, (f i : R) * ∑ s ∈ univ.powersetCard k,
        (∑ t ∈ s.powersetCard j, (∏ l ∈ t, b (i l)) * ∏ l ∈ s \ t, e (i l)) *
          ∏ l ∈ univ \ s, a (i l) := by
  simp only [splitDot_sum, splitPower_sum, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    smul_eq_mul, finsetSum_coeff, coeff_intCast_mul, ← _root_.map_prod C, coeff_mul_C]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((f i : R) * ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
  rw [coeff_prod_affine s (fun l ↦ e (i l)) (fun l ↦ b (i l))]
end
lemma PairVanishes.rev_dir {K : Type*} [Field K] [Infinite K] {f : (Fin n → I) → ℤ}
    {θ : ℝ} {a b e : I → K} (h : ∀ t : K, PairVanishes f θ a (b + t • e)) :
    PairVanishes f θ (C ∘ a) (C ∘ e + (X : K[X]) • (C ∘ b)) := by
  intro j hj
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.finite_singleton (0 : K)).infinite_compl.mono
  intro z hz
  change z ≠ 0 at hz
  have h' : PairVanishes f θ a (e + z • b) := by
    simpa [smul_add, smul_smul, hz, add_comm] using (h z⁻¹).smul_right z
  change (evalRingHom z) _ = 0
  rw [map_splitDot]
  convert h' j hj using 2 <;> funext <;> simp
  exact mul_comm _ _
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- Tensor.Dual.SplitPowerLocal
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open Finset
public def ArchCost (K : Type*) [NormedField K] (c : ℝ) : Prop :=
  c = 1 ∨ (c = 0 ∧ IsUltrametricDist K)
variable {K : Type*} [NormedField K] {c : ℝ}
namespace ArchCost
lemma nonneg (h : ArchCost K c) : 0 ≤ c := by rcases h with rfl | ⟨rfl, _⟩ <;> norm_num
lemma cast (h : ArchCost K c) {z : ℤ} {B : ℝ} (hz : |(z : ℝ)| ≤ exp B) :
    ‖(z : K)‖ ≤ exp (c * B) := by
  rcases h with rfl | ⟨rfl,hu⟩
  · rw [one_mul]
    apply le_trans _ hz
    simpa [Int.norm_eq_abs] using norm_zsmul_le z (1 : K)
  · simpa using IsUltrametricDist.norm_intCast_le_one K z
lemma sum (h : ArchCost K c) {ι : Type*} {s : Finset ι} {x : ι → K} {D B : ℝ}
    (hs : s.card ≤ exp D) (hx : ∀ i ∈ s, ‖x i‖ ≤ exp B) :
    ‖∑ i ∈ s, x i‖ ≤ exp (c * D + B) := by
  rcases h with rfl | ⟨rfl,hu⟩
  · apply (norm_sum_le_of_le s hx).trans
    simpa [Real.exp_add] using mul_le_mul_of_nonneg_right hs (Real.exp_pos B).le
  · simpa using
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos B).le hx
lemma add (h : ArchCost K c) {x y : K} {B : ℝ}
    (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp B) :
    ‖x+y‖ ≤ exp (c + B) := by
  let z : Fin 2 → K := ![x,y]
  have h' := h.sum (s := univ) (x := z) (D := 1) (B := B)
    (by simpa [one_add_one_eq_two] using Real.add_one_le_exp 1) (by intro i _; fin_cases i <;> simpa [z])
  simpa [z, Fin.sum_univ_two] using h'
lemma sub (h : ArchCost K c) {x y : K} {B : ℝ}
    (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp B) :
    ‖x-y‖ ≤ exp (c + B) := by
  rw [sub_eq_add_neg]
  exact h.add hx (by simpa using hy)
end ArchCost
lemma expbound_mul {x y : K} {B C : ℝ} (hx : ‖x‖ ≤ exp B) (hy : ‖y‖ ≤ exp C) :
    ‖x*y‖ ≤ exp (B+C) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le
lemma expbound_prod {ι : Type*} {s : Finset ι} {x : ι → K} {B : ℝ}
    (hx : ∀ i ∈ s, ‖x i‖ ≤ exp B) :
    ‖∏ i ∈ s, x i‖ ≤ exp (s.card * B) := by
  rw [norm_prod, Real.exp_nat_mul, ← prod_const]
  exact prod_le_prod (fun _ _ ↦ norm_nonneg _) hx
private lemma expbound_weaken {x : K} {A B : ℝ}
    (hx : ‖x‖ ≤ exp A) (h : A ≤ B) : ‖x‖ ≤ exp B :=
  hx.trans (Real.exp_le_exp.mpr h)
open Polynomial
private lemma powerset_bound {n : ℕ} (s : Finset (Fin n)) (j : ℕ) :
    ((s.powersetCard j).card : ℝ) ≤ exp n := by
  have hc : s.card ≤ n := by simpa using card_le_card (subset_univ s)
  have h : (s.powersetCard j).card ≤ 2^n := by
    rw [card_powersetCard]
    exact (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by decide) hc)
  apply (show ((s.powersetCard j).card : ℝ) ≤ 2^n by exact_mod_cast h).trans
  simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith [Real.add_one_le_exp 1] : (2:ℝ) ≤ exp 1) n
variable {I : Type*} [Fintype I] {n : ℕ}
lemma norm_splitDot_step [Infinite K] (hc : ArchCost K c)
    {f : (Fin n → I) → ℤ} {a b e : I → K} {D F θ θ' H P : ℝ}
    (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (ha : ∀ i, ‖a i‖ ≤ exp H)
    (hb : ∀ i, ‖b i‖ ≤ exp H)
    (hP : 0 ≤ P)
    (he : ∀ i, ‖e i‖ ≤ exp (H-P))
    (hvan : 0 < P → ∀ t : K, PairVanishes f θ' (a - e) (b + t • e))
    {j : ℕ} (hj : (j : ℝ) ≤ θ*n) :
    ‖splitDot f j a b‖ ≤ exp ((c * (D + F + 4) + H - (θ'-θ)*P)*n) := by
  let B := (c + H - (θ'-θ)*P) * n
  have hsub (x) : ‖(a-e) x‖ ≤ exp (c + H) :=
    hc.sub (ha x) (expbound_weaken (he x) (sub_le_self _ hP))
  rw [show a = a-e+e from (sub_add_cancel ..).symm, splitDot_translate]
  apply expbound_weaken (hc.sum (D := n) (B := c*(n*D) + (c*n + (c*n + (c*(F*n)+B))))
    (by simpa using Real.add_one_le_exp n) ?_)
  · unfold B; apply le_of_eq; ring
  intro k hk
  by_cases hk' : 0 < P ∧ (k : ℝ) ≤ θ'*n
  · rw [PairVanishes.rev_dir (hvan hk'.1) k hk'.2, coeff_zero, norm_zero]
    exact (Real.exp_pos _).le
  simp only [coeff_splitDot, Finset.mul_sum, Finset.sum_mul]
  have hd : ((univ : Finset (Fin n → I)).card : ℝ) ≤ exp (n*D) := by
    simpa [Fintype.card_fun, Real.exp_nat_mul] using pow_le_pow_left₀
      (Nat.cast_nonneg _) hD n
  refine hc.sum hd fun i _ ↦ hc.sum (powerset_bound ..) fun s hs ↦
    hc.sum (powerset_bound ..) fun t ht ↦ expbound_mul (hc.cast (hf i)) ?_
  apply expbound_weaken (expbound_mul (expbound_mul
    (expbound_prod fun _ _ ↦ hb _) (expbound_prod fun _ _ ↦ he _))
    (expbound_prod fun _ _ ↦ hsub _))
  obtain ⟨hs, hks⟩ := mem_powersetCard.mp hs
  obtain ⟨ht, hjt⟩ := mem_powersetCard.mp ht
  rw [card_sdiff_of_subset ht, card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card ht), Nat.cast_sub (card_le_card hs), hks, hjt,
    card_univ, Fintype.card_fin]
  have hgain : (θ'-θ)*n*P ≤ ((k:ℝ)-j)*P := by
    rcases hP.eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hk'' : θ'*n < (k:ℝ) := lt_of_not_ge fun h ↦ hk' ⟨hpos,h⟩
      exact mul_le_mul_of_nonneg_right (by linarith only [hj,hk'']) hP
  unfold B
  linarith only [hgain, mul_nonneg hc.nonneg (Nat.cast_nonneg (α:=ℝ) k)]
lemma PairVanishes.far {f : (Fin n → I) → ℤ} {θ : ℝ} {a : I → ℂ} {Y : I → ℤ}
    (h : PairVanishes f θ a ((fun i ↦ (Y i : ℂ)) - a))
    {D F H P : ℝ}
    (hn : 0 < n) (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hY : ∀ i, |(Y i : ℝ)| ≤ exp H)
    (hne : splitDot f 0 Y 0 ≠ 0)
    (hP : 0 ≤ P) (hgain : D + F + 4 + H < θ*P) :
    ¬ (∀ i, ‖(Y i : ℂ) - a i‖ ≤ exp (H-P)) := by
  intro he
  let y := (Int.castRingHom ℂ) ∘ Y
  have hy (i) : ‖y i‖ ≤ exp H := by simpa [y] using hY i
  have hv (_ : 0 < P) (t : ℂ) : PairVanishes f θ (y-(y-a)) (0 + t • (y-a)) := by
    rw [sub_sub_cancel, zero_add]
    exact h.smul_right _
  have hlo : 1 ≤ ‖splitDot f 0 y 0‖ := by
    rw [show (0 : I → ℂ) = (Int.castRingHom ℂ) ∘ (0 : I → ℤ) by ext; simp,
      ← map_splitDot, Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hne
  apply not_lt_of_ge hlo
  apply lt_of_le_of_lt <| norm_splitDot_step (θ := 0) (e := y-a)
    (Or.inl rfl) hD hf hy (fun _ ↦ by simpa using (Real.exp_pos H).le)
    hP he hv (by simp)
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by linarith only [hgain]) (by exact_mod_cast hn)
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- Arith.Adelic.Often
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith
open MeasureTheory
open scoped Often
namespace Emb
lemma exists_comp_galois {L : Type*} [Field L] [CharZero L] (κ σ : qbar →+* L) :
    ∃ g : GQ, κ.comp (g : qbar →+* qbar) = σ := by
  let := κ.toAlgebra
  let f : qbar →ₐ[ℚ] L := { σ with commutes' := by simp }
  exact ⟨f.restrictNormal' qbar,
    RingHom.ext (f.restrictNormal_commutes qbar)⟩
lemma _root_.OAI.NumberTheory.Transcendence.exists_galois_stabilizer {s : Set GQ} (hs : IsClopen s) :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ IsGalois ℚ K ∧
      ∀ x ∈ s, ∀ y, x⁻¹ * y ∈ GK K → y ∈ s := by
  obtain ⟨V, hV, hmul⟩ := compact_open_separated_mul_right hs.isClosed.isCompact hs.isOpen
    (Set.Subset.refl s)
  obtain ⟨K, hn, hg, -, hK⟩ := exists_galois_GK_subset ⊥ hV
  refine ⟨K, hn, hg, fun x hx y hy => ?_⟩
  simpa only [mul_inv_cancel_left] using hmul (Set.mul_mem_mul hx (hK hy))
lemma mass_finite_preimage {I : Type} [Fintype I] (f : GQ → I)
    (hf : Function.Surjective f) (H : Subgroup GQ) (hH : IsOpen (H : Set GQ))
    (fib : ∀ g g', g⁻¹ * g' ∈ H ↔ f g' = f g) (s : Set I) :
    haarGQ.real (f ⁻¹' s) = ∑ i, s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
  let F (i : I) := {g | f g = i ∧ i ∈ s}
  have union : f ⁻¹' s = ⋃ i, F i := by ext; simp [F]
  have eq (i : I) : MeasurableSet (F i) ∧
      haarGQ.real (F i) = s.indicator (fun _ => (H.index : ℝ)⁻¹) i := by
    by_cases hi : i ∈ s
    · obtain ⟨g, rfl⟩ := hf i
      have ei : F (f g) = (g⁻¹ * ·) ⁻¹' H := by
        ext g'
        exact (and_iff_left hi).trans (fib g g').symm
      rw [ei, Set.indicator_of_mem hi, Measure.real_def, measure_preimage_mul]
      exact ⟨(hH.preimage (by fun_prop)).measurableSet, Often.mass_subgroup _ hH⟩
    · simp [F, hi]
  rw [union, measureReal_iUnion_fintype _ (fun i => (eq i).1)]
  · exact Finset.sum_congr rfl fun i _ => (eq i).2
  · exact fun i j hij => Set.disjoint_left.mpr
      fun _ h h' => hij (h.1.symm.trans h'.1)
variable (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
private theorem exists_desc :
    ∃ σ : qbar →+* closureAt p, (algebraMap _ _).comp σ = κ := by
  let σ : qbar →ₐ[ℚ] closureAt p := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_comp_galois ((algebraMap _ _).comp σ.toRingHom) κ
  exact ⟨σ.toRingHom.comp (g : qbar →+* qbar), hg⟩
public def descend : qbar →+* closureAt p := (exists_desc p κ).choose
public def galois (g : GQ) : Emb qbar :=
  ⟨p, (descend p κ).comp (g : qbar →+* qbar)⟩
@[simp] public lemma base_galois (g : GQ) : (galois p κ g).base = p := rfl
lemma cHom_galois (g : GQ) : (galois p κ g).cHom = κ.comp (g : qbar →+* qbar) :=
  congrArg (fun f : qbar →+* completedAt p => f.comp (g : qbar →+* qbar)) (exists_desc p κ).choose_spec
lemma galois_injective : Function.Injective (galois p κ) := by
  intro g g' e
  have eq : (descend p κ).comp (g : qbar →+* qbar) = (descend p κ).comp (g' : qbar →+* qbar) :=
    eq_of_heq (mk.inj e).2
  exact AlgEquiv.ext fun x => (descend p κ).injective (RingHom.congr_fun eq x)
lemma galois_onto (σ : qbar →+* closureAt p) :
    ∃ g, galois p κ g = ⟨p, σ⟩ := by
  obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
  exact ⟨g, rfl⟩
lemma contribution_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    contribution p ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  obtain ⟨K, hn, -, hK⟩ := exists_galois_stabilizer hs
  let i := (inclQbar K).toRingHom
  let f (g : GQ) : K →+* closureAt p := (galois p κ g).hom.comp i
  have sur : Function.Surjective f := by
    intro τ
    obtain ⟨σ, rfl⟩ := exists_comp_eq i τ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    exact ⟨g, rfl⟩
  have fib (g g' : GQ) : g⁻¹ * g' ∈ GK K ↔ f g' = f g := by
    rw [mem_GK_iff_incl, RingHom.ext_iff]
    apply forall_congr'
    intro x
    change g.symm (g' (i x)) = i x ↔
      descend p κ (g' (i x)) = descend p κ (g (i x))
    rw [(descend p κ).injective.eq_iff, ← g.injective.eq_iff (a := g.symm _), g.apply_symm_apply]
  have sat : f ⁻¹' (f '' s) = s := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image ..)
    rintro g ⟨g', hg', e⟩
    exact hK g' hg' g ((fib ..).mpr e.symm)
  let T := (f '' s).indicator fun _ => c
  have eq : (fun σ => (galois p κ '' s).indicator (fun _ => c) ⟨p, σ⟩) =
      fun σ => T (σ.comp i) := by
    funext σ
    obtain ⟨g, rfl⟩ := exists_comp_galois (descend p κ) σ
    change (galois p κ '' s).indicator _ (galois p κ g) = (f '' s).indicator _ (f g)
    have hg : f g ∈ f '' s ↔ g ∈ s := Iff.of_eq (congrArg (g ∈ ·) sat)
    classical
    unfold Set.indicator
    exact if_congr ((galois_injective p κ).mem_set_image.trans hg.symm) rfl rfl
  have ms := mass_finite_preimage f sur _ (isOpen_GK K) fib (f '' s)
  rw [sat, index_GK] at ms
  rw [contribution_apply, eq, localMean_comp i T, Fintype.expect_eq_sum_div_card,
    Finset.sum_div, NumberField.Embeddings.card, ms, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [T, Set.indicator, div_eq_mul_inv]
  split
  · rfl
  · rw [zero_mul, mul_zero]
lemma mean_galois (s : Set GQ) (hs : IsClopen s) (c : ℝ) :
    mean qbar ((galois p κ '' s).indicator fun _ => c) = c * haarGQ.real s := by
  rw [← contribution_galois p κ s hs]
  apply mean_eq_of_hasSum
  apply hasSum_single p
  intro b hb
  rw [contribution_apply, ← map_zero (localMean qbar b)]
  congr 1
  funext σ
  apply Set.indicator_of_notMem
  rintro ⟨g, -, e⟩
  exact hb (congrArg Emb.base e.symm)
lemma light_galois (s : Set GQ) (c : ℝ) :
    light ((galois p κ '' s).indicator fun _ => c) := by
  refine ⟨fun b => if b = p then |c| else 0, (hasSum_single p ?_).summable, fun v => ?_⟩
  · exact fun _ h => if_neg h
  · by_cases h : v ∈ galois p κ '' s
    · rw [Set.indicator_of_mem h]
      obtain ⟨g, -, rfl⟩ := h
      simp
    · rw [Set.indicator_of_notMem h, abs_zero]
      exact ite_nonneg (abs_nonneg _) le_rfl
end Emb
lemma Often.alloc (p : Option Nat.Primes) (κ : qbar →+* completedAt p)
    {P : GQ → Prop} {δ K : ℝ} (h : Often δ P) (hK : 0 ≤ K) :
    ∃ k : Emb qbar → ℝ, Emb.light k ∧ K * δ ≤ Emb.mean qbar k ∧ (∀ v, 0 ≤ k v) ∧
      ∀ v, 0 < k v → k v = K ∧ ∃ g, P g ∧ v = Emb.galois p κ g := by
  obtain ⟨s, hs, hmass, h⟩ := h
  refine ⟨_, Emb.light_galois p κ s K, ?_, fun _ => Set.indicator_nonneg (fun _ _ => hK) _,
    fun v hv => ?_⟩
  · rw [Emb.mean_galois _ _ _ hs]
    exact mul_le_mul_of_nonneg_left hmass hK
  · by_cases hi : v ∈ Emb.galois p κ '' s
    · refine ⟨Set.indicator_of_mem hi _, ?_⟩
      obtain ⟨g, hg, e⟩ := hi
      exact ⟨g, h g hg, e.symm⟩
    · rw [Set.indicator_of_notMem hi] at hv
      exact False.elim (lt_irrefl _ hv)
end OAI.NumberTheory.Transcendence.Arith
end
end

-- Tensor.Dual.LaurentSpec
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
public structure LaurentLift (I X : Type) extends EntryLift I X where
  degree : X → ℤ
namespace LaurentLift
variable {I X : Type} (E : LaurentLift I X)
public def eval (t : ℂ) (T : I → ℂ) : X → ℂ :=
  fun x => t ^ E.degree x * E.sign x * T (E.row x)
public def leading (T : I → ℂ) : X → ℂ :=
  fun x => if E.degree x = 0 then E.sign x * T (E.row x) else 0
public def Price (L : Layout Plane X) (T : I → ℂ) (p : ℝ) : Prop :=
  ∀ t : ℂ, t ≠ 0 → TP L (E.eval t T) p
end LaurentLift
public class LaurentMultiplicity : Prop where
  lift {I X : Type} [Finite I] {L : Layout Plane X}
      {E : LaurentLift I X} {Y : I → ℤ} {w : ℝ}
      (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
      (hY : IsTarget L (E.leading fun i => Y i) w)
      (hwidth : Width L.supp 100)
      {B h g d θ : ℝ} (hB : 100 ≤ B)
      (hI : (Nat.card I : ℝ) ≤ (2 : ℝ) ^ B)
      (hX : (Nat.card X : ℝ) ≤ (2 : ℝ) ^ B)
      (hg : 0 < g) (hgd : g ≤ d) (hd : 1 ≤ d) (hdh : d ≤ h)
      (hexpensive : ∀ T : I → ℂ, E.Price L T (w + h))
      (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/2)
      (hrate : 2 * d * θ + 400 * √θ ≤ g / 2) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ f : (Fin n → I) → ℤ,
      (∀ i, |(f i : ℝ)| ≤ (2 : ℝ) ^ (10^6 * B * h/g * n)) ∧
      splitDot f 0 Y Y ≠ 0 ∧
      ∀ a b : I → qbar, Atom (E.Price L) B (w-g) a →
        Atom (E.Price L) B (w+d) b → PairVanishes f θ a b
theorem multiplicity_of_laurentMultiplicity [LaurentMultiplicity] : Multiplicity := by
  constructor
  intro I X _ L E Y w hY hw B h g d θ hB hI hX hg hgd hd hdh hexp hθ hθ' hrate
  let E' : LaurentLift I X := ⟨E, fun _ => 0⟩
  have lead (T) : E'.leading T = E.act T := by
    funext; simp [LaurentLift.leading, EntryLift.act, E']
  have price : E'.Price L = fun T => TP L (E.act T) := by
    have eq (t T) : E'.eval t T = E.act T := by
      funext; simp [LaurentLift.eval, EntryLift.act, E']
    funext T p
    unfold LaurentLift.Price
    simp only [eq]
    exact propext ⟨fun h => h _ one_ne_zero, fun h _ _ => h⟩
  rw [← price]
  exact LaurentMultiplicity.lift (by simp [E']) (by rwa [lead]) hw hB hI hX hg hgd hd hdh
    (by rwa [price]) hθ hθ' hrate
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end
end

-- Tensor.Dual.SplitPowerStep
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open Arith Arith.Emb
theorem ArchCost.emb {K : Type*} [Field K] (v : Emb K) :
    ArchCost (completedAt v.base) (v.arch 1) := by
  unfold arch
  split
  case isTrue => exact Or.inl rfl
  case isFalse h => exact Or.inr ⟨rfl, completedAt.isUltrametricDist h⟩
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
theorem vanish_adelic {x : K} {H : Emb K → ℝ} (hH : light H) (h : mean K H < 0)
    (hx : ∀ v : Emb K, ‖v.cHom x‖ ≤ exp (H v)) :
    x = 0 := by
  by_contra hx'
  apply not_le.mpr h
  rw [← Emb.product_formula x]
  apply Emb.mean_mono (light_log x) hH
  intro v
  exact (Real.log_le_iff_le_exp (v.abv.pos hx')).mpr (by simpa using hx v)
variable {I : Type*} [Fintype I] {n : ℕ}
theorem PairVanishes.step {f : (Fin n → I) → ℤ} {a b : I → K}
    {D F θ θ' : ℝ} {H P : Emb K → ℝ}
    (hn : 0 < n) (hD : (Fintype.card I : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hH : light H) (hP : light P) (hP₀ : ∀ v, 0 ≤ P v)
    (ha : ∀ (v : Emb K) i, ‖v.cHom (a i)‖ ≤ exp (H v))
    (hb : ∀ (v : Emb K) i, ‖v.cHom (b i)‖ ≤ exp (H v))
    (hcost : D + F + 4 + mean K H < (θ'-θ)*mean K P)
    (hstep : ∀ v : Emb K, 0 < P v →
      ∃ e, (∀ i, ‖e i‖ ≤ exp (H v - P v)) ∧
        (∀ t : completedAt v.base, PairVanishes f θ' (v.cHom ∘ a - e) (v.cHom ∘ b + t • e))) :
    PairVanishes f θ a b := by
  intro j hj
  have hd := light_arch (K := K) (D+F+4)
  apply vanish_adelic (((hd.add hH).sub (hP.const_mul (θ'-θ))).const_mul n)
  · rw [mean_const_mul, mean_sub, mean_add, mean_arch, mean_const_mul]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hn) (sub_neg.mpr hcost)
  intro v
  have heq : v.arch (D+F+4) = v.arch 1 * (D+F+4) := by
    unfold arch; split <;> simp
  rw [map_splitDot, mul_comm (n : ℝ), heq]
  by_cases h : 0 < P v
  · obtain ⟨e, he, hv⟩ := hstep v h
    exact norm_splitDot_step (ArchCost.emb v) hD hf (ha v) (hb v) (hP₀ v) he (fun _ => hv) hj
  · exact norm_splitDot_step (e := 0) (ArchCost.emb v) hD hf (ha v) (hb v) (hP₀ v)
      (fun _ => by simpa using (Real.exp_pos _).le) (fun h' => (h h').elim) hj
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

-- Tensor.Dual.Multiplicity
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Filter
variable {I X : Type} {L : Layout Plane X}
variable {E : LaurentLift I X} {n : ℕ}
lemma extract_zero {J : Type} [Finite J] (deg : J → ℤ)
    (S : Submodule ℂ (J → ℂ))
    (x : J → ℂ) (hx : ∀ t : ℂ, t ≠ 0 → (fun i => t ^ deg i * x i) ∈ S) :
    (fun i => if deg i = 0 then x i else 0) ∈ S := by
  let := Fintype.ofFinite J
  suffices h : ∀ s : Finset ℤ, (∀ i, deg i ≠ 0 → deg i ∉ s → x i = 0) →
      (fun i => if deg i = 0 then x i else 0) ∈ S from
    h (Finset.univ.image deg) (fun i _ hi => (hi (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim)
  intro s
  induction s using Finset.induction_on generalizing x with
  | empty =>
    intro hs
    convert hx 1 one_ne_zero using 1
    funext i
    simp
    exact fun h => (hs i h (by simp)).symm
  | @insert d s _ ih =>
    intro hs
    by_cases hd : d = 0
    · exact ih x hx fun i h hi => hs i h (by simpa [hd, h])
    let a := (1 - (2:ℂ)^d)⁻¹
    let y (i) := a * ((2:ℂ)^deg i - 2^d) * x i
    have ne : 1 - (2:ℂ)^d ≠ 0 := by
      have h := (zpow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective.ne (Ne.symm hd)
      simpa using (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h))
    have eq : (fun i => if deg i = 0 then x i else 0) =
        (fun i => if deg i = 0 then y i else 0) := by
      funext i
      split
      · next h =>
          unfold y a
          rw [h, zpow_zero, inv_mul_cancel₀ ne, one_mul]
      · rfl
    rw [eq]
    refine ih y ?_ ?_
    · intro t ht
      convert S.smul_mem a (S.sub_mem (hx (t*2) (mul_ne_zero ht (by norm_num)))
        (S.smul_mem ((2:ℂ)^d) (hx t ht))) using 1
      funext i
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_zpow, y]
      ring
    · intro i hi hi'
      by_cases he : deg i = d
      · simp [y, he]
      · simp [y, hs i hi (by simpa [he])]
namespace LaurentLift
variable (E) (n)
public def grade (x : Fin n → X) : ℤ := ∑ k, E.degree (x k)
public def power (t : ℂ) : ((Fin n → I) → ℂ) →ₗ[ℂ] ((Fin n → X) → ℂ) where
  toFun T x := t ^ E.grade n x * (((tpow E.sign n x : ℤ) : ℂ) * T (E.row ∘ x))
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp; ring
lemma power_apply (t T x) :
    E.power n t T x =
      t ^ E.grade n x * (((tpow E.sign n x : ℤ) : ℂ) * T (E.row ∘ x)) := rfl
lemma power_tpi {t : ℂ} (ht : t ≠ 0) (F : Fin n → I → ℂ) :
    E.power n t (tpi F) = tpi fun k => E.eval t (F k) := by
  funext
  have h (f : Fin n → ℤ) (s : Finset (Fin n)) : t^(∑ i ∈ s, f i) = ∏ i ∈ s, t^(f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ht, ih]
  simp [power_apply, eval, grade, Finset.prod_mul_distrib,
    h, mul_assoc]
lemma power_tpow {t : ℂ} (ht : t ≠ 0) (T) :
    E.power n t (tpow T n) = tpow (E.eval t T) n :=
  power_tpi _ _ ht _
lemma power_symmetric (t) {T} (hT : IsSymmetric T) :
    IsSymmetric (E.power n t T) := by
  intro σ x
  simp only [power_apply, grade]
  rw [isSymmetric_tpow E.sign n σ x, ← Function.comp_assoc, hT σ]
  rw [← Equiv.sum_comp σ (fun k => E.degree (x k))]
  rfl
public def leadingSign (x : Fin n → X) : ℤ :=
  if E.grade n x = 0 then tpow E.sign n x else 0
public def extract : ((Fin n → I) → ℂ) →ₗ[ℂ] ((Fin n → X) → ℂ) where
  toFun T x := E.leadingSign n x * T (E.row ∘ x)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..
lemma extract_apply (T x) :
    E.extract n T x = E.leadingSign n x * T (E.row ∘ x) := rfl
lemma extract_mem [Finite X] (S : Submodule ℂ ((Fin n → X) → ℂ))
    {T} (h : ∀ t : ℂ, t ≠ 0 → E.power n t T ∈ S) :
    E.extract n T ∈ S := by
  simpa only [show E.extract n T = _ from funext (E.extract_apply n T), leadingSign,
    apply_ite ((↑) : ℤ → ℂ), ite_mul, Int.cast_zero, zero_mul] using
    extract_zero (E.grade n) S
      (fun x => ((tpow E.sign n x : ℤ) : ℂ) * T (E.row ∘ x)) h
lemma norm_extract_le (T) (x) :
    ‖E.extract n T x‖ ≤ ‖T (E.row ∘ x)‖ := by
  rw [extract_apply, norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Complex.norm_intCast]
  suffices |E.leadingSign n x| ≤ 1 by exact_mod_cast this
  unfold leadingSign
  split
  · rw [tpow_apply, Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => E.bound _)
  · simp
lemma extract_tpow (Y : I → ℤ)
    (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0) :
    E.extract n (tpow (fun i => (Y i : ℂ)) n) = tpow (E.leading fun i => Y i) n := by
  funext x
  simp only [extract_apply, leadingSign, tpow_apply, Function.comp_apply,
    apply_ite ((↑) : ℤ → ℂ), ite_mul, Int.cast_zero, zero_mul, Int.cast_prod,
    ← Finset.prod_mul_distrib, leading]
  by_cases hz : ∀ i, E.degree (x i) = 0
  · simp [grade, hz]
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (f := fun k =>
    if E.degree (x k) = 0 then (E.sign (x k) : ℂ) * Y (E.row (x k)) else 0) (if_neg hi)]
  split
  · next hg =>
      obtain ⟨j, hj⟩ : ∃ j, E.degree (x j) < 0 := by
        by_contra! nn
        exact hi ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn k)).mp hg i (Finset.mem_univ i))
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      exact_mod_cast hdeg _ hj
  · rfl
end LaurentLift
lemma eventually_extract [Finite X] (E : LaurentLift I X)
    (hwidth : Width L.supp 100) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℝ) (A : Set ((Fin n → I) → ℂ)),
      (∀ T ∈ A, IsSymmetric T) →
      (∀ T ∈ A, ∀ t, t ≠ 0 → TP (L.pow n) (E.power n t T) p) →
      ∀ U ∈ Submodule.span ℂ A, TP (L.pow n) (E.extract n U) (p + ε*n) := by
  filter_upwards [eventually_tp_span (S := Plane) (I := X) hwidth.nonneg hε] with n hn
  intro p A hs ht U hu
  let B := {V | IsSymmetric V ∧ TP (L.pow n) V p}
  refine hn _ (L.pow n) (hwidth.subset (L.supp_pow _)) LinearMap.id p B
    (fun _ h => h.1) (fun _ h => h.2) (E.extract n U) ?_
  have h : Submodule.span ℂ A ≤ (Submodule.span ℂ B).comap (E.extract n) :=
    Submodule.span_le.mpr fun T hT => E.extract_mem n (Submodule.span ℂ B) (T := T) fun t hne =>
      Submodule.subset_span ⟨E.power_symmetric n t (hs T hT), ht T hT t hne⟩
  exact h hu
public def cheapTest (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) (T : (Fin n → I) → ℂ) : Prop :=
  ∀ t, t ≠ 0 → TP (L.pow n) (E.power n t T) ((w - g/2)*n)
public def cheapSpan (L : Layout Plane X) (E : LaurentLift I X) (w g : ℝ)
    (n : ℕ) : Submodule ℂ ((Fin n → I) → ℂ) :=
  Submodule.span ℂ {T | IsSymmetric T ∧ cheapTest L E w g n T}
lemma symmetric_of_close {a : (Fin n → I) → ℂ} {d : (Fin n → I) → ℤ}
    (hs : IsSymmetric a) (hc : ∀ i, ‖a i - d i‖ < 1/2) :
    IsSymmetric (fun i => (d i : ℂ)) := by
  intro σ i
  have h : ‖(d (i ∘ σ) : ℂ) - d i‖ < 1 := by
    calc
      _ ≤ ‖(d (i ∘ σ) : ℂ) - a (i ∘ σ)‖ + ‖a (i ∘ σ) - d i‖ :=
        norm_sub_le_norm_sub_add_norm_sub ..
      _ < 1/2 + 1/2 := add_lt_add (by rw [norm_sub_rev]; exact hc _)
        (by rw [hs]; exact hc _)
      _ = _ := by norm_num
  rw [← Int.cast_sub, Complex.norm_intCast] at h
  have : |d (i ∘ σ) - d i| < 1 := by exact_mod_cast h
  rw [abs_lt] at this
  exact congrArg _ (by omega : d (i ∘ σ) = d i)
variable {w g d h B : ℝ} {Y : I → ℤ}
lemma word_card [Fintype I] (hI : (Nat.card I : ℝ) ≤ (2 : ℝ)^B) (n : ℕ) :
    (Fintype.card (Fin n → I) : ℝ) ≤ (2 : ℝ)^(B*n) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Fintype.card_eq_nat_card,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  gcongr
lemma far [Finite I] [RobustPrice]
    (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
    (hY : IsTarget L (E.leading fun i => Y i) w)
    (hwidth : Width L.supp 100)
    (hB : 100 ≤ B)
    (hX : (Nat.card X : ℝ) ≤ (2 : ℝ)^B)
    (hg : 0 < g) (hh : 0 < h)
    (hexpensive : ∀ T : I → ℂ, E.Price L T (w+h))
    {u v : ℕ} (hslope : u*(h+g/4) < v*(g/4)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ Z ∈ cheapSpan L E w g n, (∀ i, ∃ c : ℤ, Z i = (c : ℂ)/2^(u*n)) →
      ∀ D : (Fin n → I) → ℤ, (∀ i, (2:ℤ)^(v*n) ∣ D i) →
      (∀ i, ‖tpow (fun j => (Y j : ℂ)) n i - Z i - D i‖ ≤ (2:ℝ)^(-2*B*n)) →
      False := by
  have : Finite X := hY.finite
  let := Fintype.ofFinite X
  have hg4 : 0 < g/4 := by positivity
  filter_upwards [
    RobustPrice.obstruction hY hg4 (by positivity) hslope,
    eventually_extract E hwidth hg4,
    eventually_ge_atTop 1] with n hr hp hn
  intro Z hZ hden D hdiv herr
  let Yc : I → ℂ := fun j => Y j
  let Dc : (Fin n → I) → ℂ := fun i => D i
  refine hr ⟨E.extract n Z, E.extract n Dc, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [show (w-g/4)*n = (w-g/2)*n + g/4*n by ring]
    exact hp _ _ (fun _ h => h.1) (fun _ h => h.2) Z hZ
  ·
    rw [show (w+(h+g/4))*n = n*(w+h) + g/4*n by ring]
    have hs : IsSymmetric (tpow Yc n - Z) := by
      change (tpow Yc n - Z) ∈ symmetricSpace I ℂ n
      refine (symmetricSpace I ℂ n).sub_mem (isSymmetric_tpow Yc n) ?_
      exact span_le_symmetricSpace (fun _ h => h.1) hZ
    have hd : IsSymmetric Dc := by
      refine symmetric_of_close hs fun i => (herr i).trans_lt ?_
      rw [one_div, ← Real.rpow_neg_one]
      apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      have hbn := mul_le_mul hB (show (1:ℝ) ≤ n by exact_mod_cast hn)
        (by norm_num) (by linarith)
      linarith
    refine hp _ _ ?_ ?_ Dc hd.mem_span_tpow
    · rintro _ ⟨T, rfl⟩
      exact isSymmetric_tpow T n
    · rintro _ ⟨T, rfl⟩
      intro t ht
      rw [E.power_tpow n ht]
      exact (hexpensive T t ht).tpow n
  · intro x
    obtain ⟨c, hc⟩ := hden (E.row ∘ x)
    refine ⟨E.leadingSign n x * c, ?_⟩
    rw [LaurentLift.extract_apply, hc, Int.cast_mul, mul_div_assoc]
  · intro x
    obtain ⟨c, hc⟩ := hdiv (E.row ∘ x)
    refine ⟨E.leadingSign n x * c, ?_⟩
    simp only [LaurentLift.extract_apply, Dc, hc, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    ring
  · rw [← E.extract_tpow n Y hdeg]
    calc
      _ ≤ ∑ _x : Fin n → X, (2:ℝ)^(-2*B*n) := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [← Pi.sub_apply, ← map_sub]
        exact (E.norm_extract_le ..).trans (herr _)
      _ ≤ (2:ℝ)^(B*n) * (2:ℝ)^(-2*B*n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (word_card hX n) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← Real.rpow_natCast,
          ← Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg (α := ℝ) n)]
lemma exists_parameters (hB : 100 ≤ B) (hg : 0 < g) (hgh : g ≤ h) :
    ∃ u v : ℕ, u * (h + g/4) < v * (g/4) ∧
      20 * B ≤ u ∧ (v : ℝ) + 10 * B ≤ 10^6 * B * h/g := by
  have hp := hg.trans_le hgh
  have b : 0 < B := by linarith
  let u := ⌈20*B⌉₊
  let v := ⌈1000*B*h/g⌉₊
  have hu : (u : ℝ) < 21*B :=
    (Nat.ceil_lt_add_one (by positivity)).trans (by linarith)
  refine ⟨u, v, ?_, Nat.le_ceil _, ?_⟩
  · have hv : 1000*B*h ≤ v*g := (div_le_iff₀ hg).mp (Nat.le_ceil _)
    calc
      _ < (21*B)*(h+g/4) := by gcongr
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hgh b.le, mul_pos b hp]
  · have hv : (v : ℝ) < 1000*B*h/g+1 := Nat.ceil_lt_add_one (by positivity)
    refine (add_le_add_left hv.le _).trans ?_
    field_simp
    linarith [mul_le_mul_of_nonneg_left hgh b.le, mul_le_mul_of_nonneg_right hB hp.le]
lemma mesh_numeric [Fintype I] (hB : 100 ≤ B) (hI : (Nat.card I : ℝ) ≤ (2 : ℝ)^B)
    {u : ℕ} (hu : 20*B ≤ u) (hn : 0 < n) :
    (Fintype.card (Fin n → I) : ℝ) * (2:ℝ)^(10*B*n) * (2:ℝ)^((B+1)*n) <
      ((2^(u*n) : ℤ) : ℝ) ∧
    (Fintype.card (Fin n → I) : ℝ)^2 / (2:ℝ)^(10*B*n) ≤ (2:ℝ)^(-2*B*n) := by
  have two : (0:ℝ) < 2 := by norm_num
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · calc
      _ ≤ (2:ℝ)^(B*n) * (2:ℝ)^(10*B*n) * (2:ℝ)^((B+1)*n) := by
        gcongr; exact word_card hI n
      _ < _ := by
        push_cast
        rw [← Real.rpow_add two, ← Real.rpow_add two, ← Real.rpow_natCast (2:ℝ) (u*n),
          Nat.cast_mul]
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        rw [← add_mul, ← add_mul]
        exact mul_lt_mul_of_pos_right (by linarith) hn'
  · calc
      _ ≤ ((2:ℝ)^(B*n))^2 / (2:ℝ)^(10*B*n) := by
        gcongr; exact word_card hI n
      _ ≤ _ := by
        rw [sq, ← Real.rpow_add two, ← Real.rpow_sub two]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        linarith [mul_le_mul_of_nonneg_right hB hn'.le]
lemma eventually_probe [Fintype I] [RobustPrice] [Arith.TransferLaws]
    (hdeg : ∀ x, E.degree x < 0 → E.sign x * Y (E.row x) = 0)
    (hY : IsTarget L (E.leading fun i => Y i) w)
    (hwidth : Width L.supp 100)
    (hB : 100 ≤ B)
    (hI : (Nat.card I : ℝ) ≤ (2 : ℝ)^B)
    (hX : (Nat.card X : ℝ) ≤ (2 : ℝ)^B)
    (hg : 0 < g) (hgh : g ≤ h)
    (hexpensive : ∀ T : I → ℂ, E.Price L T (w+h)) :
    ∀ᶠ n : ℕ in atTop,
      ∃ p : Probe I Y (cheapTest L E w g) (B+1) (10^6*B*h/g), p.n = n := by
  obtain ⟨u, v, hslope, hu, hv⟩ := exists_parameters hB hg hgh
  filter_upwards [
    far hdeg hY hwidth hB hX hg (hg.trans_le hgh) hexpensive hslope,
    eventually_gt_atTop 0] with n hfar hn
  obtain ⟨hgap, herror⟩ := mesh_numeric hB hI hu hn
  obtain ⟨f, hf, hnon, hann⟩ :=
    mesh_separate (cheapSpan L E w g n) (tpow Y n)
      _ (2^(v*n)) (by positivity) (by positivity)
      _ _ (by positivity) hgap (by
        rintro ⟨z, d, hz, herr⟩
        refine hfar
          (((2:ℂ)^(u*n))⁻¹ • (fun i => (z i : ℂ)))
          (Submodule.smul_mem _ _ hz)
          (fun i => ⟨z i, (div_eq_inv_mul ..).symm⟩)
          (fun i => 2^(v*n)*d i) (fun i => dvd_mul_right ..) ?_
        intro i
        let r : ℝ := (tpow Y n i : ℤ) - (z i : ℝ) / (2^(u*n) : ℤ) -
          ((2^(v*n) : ℤ) : ℝ) * (d i : ℝ)
        have hr : ‖(r:ℂ)‖ ≤ (2:ℝ)^(-2*B*n) := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (herr i).trans herror
        simpa [r, tpow, div_eq_inv_mul] using hr)
  refine ⟨⟨n, hn, f, ?_, hnon, ?_⟩, rfl⟩
  · intro i
    refine (hf i).trans ?_
    rw [Int.cast_pow, Int.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul,
        ← Real.rpow_add (by norm_num : (0:ℝ)<2), ← add_mul]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
  · intro x sym int house cheaply
    refine hann x int house fun σ =>
      Submodule.subset_span ⟨fun π i => congrArg σ (sym π i), cheaply σ⟩
variable {θ : ℝ} {j : ℕ}
lemma logb_choose_le (hθ : 0 ≤ θ) (hj : (j:ℝ) ≤ θ*n) (hjn : j ≤ n) :
    Real.logb 2 (n.choose j) ≤ 4 * √θ * n := by
  rcases hθ.eq_or_lt with h|h
  · subst θ
    simp only [zero_mul, Nat.cast_nonpos] at hj
    simp [hj]
  let x := √θ
  have hx : 0 < x := Real.sqrt_pos.mpr h
  have sq : x * x = θ := Real.mul_self_sqrt hθ
  change _ ≤ 4 * x * n
  have hpow : x^j * n.choose j ≤ (x+1)^n := by
    rw [add_pow]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum
      (f := fun i => x^i * (n.choose i : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))
  rw [Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast Nat.choose_pos hjn)]
  have hjx : j * x⁻¹ ≤ n * x := by
    rw [← div_eq_mul_inv, div_le_iff₀ hx, mul_assoc, sq, mul_comm (n : ℝ)]
    exact hj
  calc
    _ ≤ x⁻¹ ^ j * (x+1)^n := by
      rwa [inv_pow, le_inv_mul_iff₀ (pow_pos hx j)]
    _ ≤ (Real.exp x⁻¹)^j * (Real.exp x)^n := by
      gcongr
      · linarith [Real.add_one_le_exp x⁻¹]
      · exact Real.add_one_le_exp x
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
        Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.exp_le_exp]
      have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
      linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ n * x by positivity)]
lemma cheap_split [Finite X]
    (hwidth : Width L.supp 100)
    (hg : 0 < g) (hgd : g ≤ d)
    (hθ : 0 ≤ θ) (hrate : 2*d*θ + 400*√θ ≤ g/2)
    {a b : I → ℂ}
    (ha : E.Price L a (w-g)) (hb : E.Price L b (w+d))
    (hj : (j:ℝ) ≤ θ * n) (hjn : j ≤ n) :
    cheapTest L E w g n (splitPower n j a b) := by
  let word (s : Finset (Fin n)) (i : Fin n) : I → ℂ :=
    if i ∈ s then b else a
  have hword : splitPower n j a b = ∑ s ∈ Finset.univ.powersetCard j, tpi (word s) := by
    funext x
    simp only [splitPower_sum_ite, Finset.sum_apply, tpi_apply, word, ite_apply]
  intro t ht
  rw [hword, map_sum]
  refine ((TP.sum_finset (p := (w-g)*n + 2*d*j)
    (s := Finset.univ.powersetCard j) (T := fun s => E.power n t (tpi (word s)))
    (hwidth.subset (L.supp_pow _)) ?_).congr (fun x => by rw [Finset.sum_apply])).mono ?_
  · intro s hs
    rw [E.power_tpi n ht]
    have hi (i : Fin n) : TP L (E.eval t (word s i))
        ((w-g) + if i ∈ s then 2*d else 0) := by
      unfold word
      split
      · exact (hb t ht).mono (by linarith)
      · simpa using ha t ht
    apply (TP.tpi hi).mono
    rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
    simp only [Finset.sum_const, Finset.card_univ, Finset.univ_inter, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hs).2, nsmul_eq_mul]
    exact le_of_eq (by ring)
  · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    linarith only [logb_choose_le hθ hj hjn,
      mul_le_mul_of_nonneg_left hj (hg.le.trans hgd),
      mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg n)]
lemma tp_splitPower [Finite X]
    (hwidth : Width L.supp 100)
    (hg : 0 < g) (hgd : g ≤ d)
    (hθ : 0 ≤ θ) (hrate : 2*d*θ + 400*√θ ≤ g/2)
    {a b : X → ℂ}
    (ha : TP L a (w-g)) (hb : TP L b (w+d))
    (hj : (j:ℝ) ≤ θ * n) (hjn : j ≤ n) :
    TP (L.pow n) (splitPower n j a b) ((w-g/2)*n) := by
  let E : LaurentLift X X := ⟨⟨id, fun _ => 1, by simp⟩, fun _ => 0⟩
  have eval (t c) : E.eval t c = c := by funext; simp [LaurentLift.eval, E]
  have pow (T) : E.power n 1 T = T := by funext; simp [LaurentLift.power_apply, E]
  rw [← pow (splitPower n j a b)]
  exact cheap_split hwidth hg hgd hθ hrate (fun t _ => by rwa [eval])
    (fun t _ => by rwa [eval]) hj hjn 1 one_ne_zero
lemma pair_vanishes [Fintype I] [Finite X]
    (hwidth : Width L.supp 100)
    (hg : 0 < g) (hgd : g ≤ d)
    (hθ : 0 ≤ θ) (hrate : 2*d*θ + 400*√θ ≤ g/2)
    {H : ℝ} (p : Probe I Y (cheapTest L E w g) (B+1) H)
    (a b : I → qbar)
    (ha : Atom (E.Price L) B (w-g) a)
    (hb : Atom (E.Price L) B (w+d) b) :
    PairVanishes p.f θ a b := by
  apply PairVanishes.of_le_degree
  intro j hj hjn
  rw [splitDot_sum]
  refine p.annihilate (splitPower p.n j a b)
    (fun e i => splitPower_perm _ _ _ _ i e)
    (isIntegral_splitPower ha.integral hb.integral j) ?_ ?_
  · intro σ i
    rw [map_splitPower]
    exact norm_splitPower_le_bits (ha.house σ) (hb.house σ) j i
  · intro σ
    rw [show σ ∘ splitPower p.n j a b = splitPower p.n j (σ ∘ a) (σ ∘ b) from
      funext (map_splitPower σ _ _ _ _)]
    exact cheap_split hwidth hg hgd hθ hrate (ha.cheap σ) (hb.cheap σ) hj hjn
theorem LaurentMultiplicity.assemblyStep [Arith.TransferLaws] [RobustPrice] : LaurentMultiplicity := by
  constructor
  intro I X _ L E Y w hdeg hY hw B h g d θ hB hI hX hg hgd _ hdh hexp hθ _ hrate
  let := Fintype.ofFinite I
  have : Finite X := hY.finite
  filter_upwards [eventually_probe hdeg hY hw hB hI hX hg (hgd.trans hdh) hexp]
  rintro _ ⟨p, rfl⟩
  refine ⟨p.f, p.small, ?_, pair_vanishes hw hg hgd hθ hrate p⟩
  simpa [splitDot_zero, dotProduct] using p.nonzero
theorem Multiplicity.assemblyStep [Arith.TransferLaws] [RobustPrice] : Multiplicity :=
  @multiplicity_of_laurentMultiplicity LaurentMultiplicity.assemblyStep
end OAI.NumberTheory.Transcendence.Tensor.Dual
end
end

-- Tensor.Dual.Transfer
section
namespace OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)
open Arith Arith.Emb
variable {X : Type} {L : Layout Plane X} {B : ℝ} {n : ℕ}
    {f : (Fin n → X) → ℤ} {θ : ℝ}
lemma pow_le_exp {r : ℝ} (hr : 0 ≤ r) : (2 : ℝ)^r ≤ exp r := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
  have : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  simpa using mul_le_mul_of_nonneg_right this hr
lemma pow_neg_le_exp {r : ℝ} (hr : 0 ≤ r) : (2 : ℝ)^(-r) ≤ exp (-(r/2)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.exp_le_exp]
  have : 1/2 ≤ Real.log 2 := by linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith [mul_le_mul_of_nonneg_right this hr]
lemma saving_vanish [Fintype X] {Y : X → ℤ}
    (hy : ∀ x, |(Y x : ℝ)| ≤ 1)
    {p q H δ Q D F : ℝ}
    (hyp : TP L (fun x => Y x) p)
    (hwidth : Width L.supp 100)
    (hn : 0 < n) (hB : 0 ≤ B)
    (hD : (Fintype.card X : ℝ) ≤ exp D)
    (hf : ∀ i, |(f i : ℝ)| ≤ exp (F*n))
    (hsep : ∀ a b, Atom (TP L) (B+1) q a → Atom (TP L) (B+1) (p+100) b →
      PairVanishes f θ a b)
    (hθ : 0 ≤ θ) (hQ : 0 ≤ Q)
    (hcost : D + F + 4 + H < (θ/2)*(Q/2*δ))
    {T : X → qbar} (hT : Saving L B p q H δ Q T) :
    PairVanishes f (θ/2) (fun x => (T x : ℂ)) (fun x => Y x) := by
  have packetY : (fun x => (Y x : ℂ)) ∈ packet L B p := by
    have h : Atom (TP L) B p (fun x => (Y x : qbar)) :=
      ⟨fun _ => isIntegral_algebraMap,
       fun σ i => by
         rw [map_intCast, Complex.norm_intCast]
         exact (hy i).trans (Real.one_le_rpow (by norm_num) hB),
       fun σ => by simpa [Function.comp_def]⟩
    simpa using h.mem_packet
  obtain ⟨P, hP, hm, hP₀, hact⟩ :=
    hT.close.alloc none qbar.val.toRingHom (div_nonneg hQ (show (0:ℝ) ≤ 2 by norm_num))
  suffices PairVanishes f (θ/2) T (fun x => Y x) by
    simpa [Function.comp_def] using this.map qbar.val.toRingHom
  have ft := Set.finite_range T
  apply PairVanishes.step (θ' := θ) hn hD hf (light_logsAff ft) hP hP₀
  · intro v i
    rw [norm_cHom]
    exact v.abv_le_exp_logsAff ft i
  · intro v i
    rw [norm_cHom]
    refine (v.abv_intCast_le (a := 0) (by simpa using hy i)).trans (Real.exp_le_exp.mpr ?_)
    simpa [arch] using v.logsAff_nonneg ft
  · rw [mean_logsAff ft, show θ-θ/2 = θ/2 by ring]
    exact (add_le_add le_rfl hT.height).trans_lt
      (hcost.trans_le <| mul_le_mul_of_nonneg_left hm (div_nonneg hθ (show (0:ℝ) ≤ 2 by norm_num)))
  intro v hv
  have hnlogs := v.logsAff_nonneg ft
  obtain ⟨eq, σ, ⟨U, hU, herr⟩, rfl⟩ := hact v hv
  rw [eq, cHom_galois]
  let V (x) := (σ (T x) : ℂ)
  refine ⟨V - U, fun x => ?_, ?_⟩
  · exact (herr x).trans <| (pow_neg_le_exp hQ).trans <| Real.exp_le_exp.mpr
      (by simpa using sub_le_sub hnlogs (show Q/2 ≤ Q/2 from le_rfl))
  let φ : qbar →+* ℂ := qbar.val.toRingHom.comp (σ : qbar →+* qbar)
  change ∀ t : ℂ, PairVanishes f θ (V - (V - U)) ((φ ∘ fun x => ↑(Y x)) + t • (V - U))
  rw [sub_sub_cancel, show (φ ∘ fun x => ↑(Y x)) = _ from funext fun _ => map_intCast φ _]
  intro t
  rw [smul_sub, ← add_sub_assoc, sub_eq_add_neg, ← neg_smul]
  apply PairVanishes.add_base
  have hV : V ∈ packet L B p := galois_mem_packet hT.packet_mem σ
  have hd := add_mem_packet packetY (smul_mem_packet hV t) hwidth
  rw [max_self] at hd
  apply PairVanishes.of_zcl_left hU
  rintro _ ⟨a, ha, rfl⟩
  apply PairVanishes.of_zcl_right hd
  rintro _ ⟨b, hb, rfl⟩
  exact (hsep a b (ha.mono (by linarith only) le_rfl) hb).map qbar.val.toRingHom
lemma transfer_rate {d g : ℝ} (hd : 1000 ≤ d) (hθ : 0 < θ) (hθ' : θ ≤ 1/4)
    (hrate : 10^4 * √θ * d ≤ g) :
    2 * (d+100) * θ + 400 * √θ ≤ g/2 := by
  have h : θ ≤ √θ := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ d by linarith),
    mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg θ)]
lemma transfer_cost {h g : ℝ} (hB : 1000 ≤ B) (hh : 1000 ≤ h) (hg : 0 < g) (hg' : g ≤ 1) :
    B + 10^6 * (B+1) * (h+100)/g + 4 < 10^10 * B * h/g / 4 := by
  field_simp
  linarith [mul_le_mul_of_nonneg_right hB (show 0 ≤ h by linarith),
    mul_le_mul_of_nonneg_left hh (show 0 ≤ B by linarith),
    mul_le_mul_of_nonneg_left hg' (show 0 ≤ B by linarith)]
lemma target_int {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) :
    ∃ y : X → ℤ, (∀ x, |(y x : ℝ)| ≤ 1) ∧ (fun x => (y x : ℂ)) = Y := by
  classical
  refine ⟨fun x => if Y x = 0 then 0 else 1, fun x => ?_, funext fun x => ?_⟩
  all_goals rcases hY.zero_or_one x with h|h <;> simp [h]
theorem Transfer.assemblyStep [Multiplicity] : Transfer where
  obstruction {X L Y w} hY hwidth {B h g d θ} hB hX hg hg' hd hdh hexpensive hθ hθ' hrate
      {H δ Q P} hH _ hQ hP hsaving href {U} hU hclose := by
    obtain ⟨y, hy, rfl⟩ := target_int hY
    have := hY.finite
    let := Fintype.ofFinite X
    have hB₀ : 0 ≤ B := by linarith only [hB]
    have hh : 1000 ≤ h := hd.trans hdh
    have hh₀ : 0 ≤ h := by linarith only [hh]
    have hev := Multiplicity.exists_sep hY hwidth (B := B+1) (h := h+100)
      (by linarith only [hB])
      (hX.trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only))
      hg (d := d+100) (by linarith only [hd, hg']) (by linarith only [hd])
      (by linarith only [hdh]) (fun T => (hexpensive T).mono (by linarith only))
      hθ.le (by linarith only [hθ']) (transfer_rate hd hθ hθ' hrate)
    obtain ⟨n, hn, f, hf, hne, hsep⟩ :=
      ((Filter.eventually_gt_atTop (0 : ℕ)).and hev).exists
    rw [← add_assoc] at hsep
    have hdCard : (Fintype.card X : ℝ) ≤ exp B := by
      rw [← Nat.card_eq_fintype_card]
      exact hX.trans (pow_le_exp hB₀)
    have hf' (i) := (hf i).trans (pow_le_exp (by positivity))
    have hc := transfer_cost hB hh hg hg'
    have hv : PairVanishes f (θ/2) U (fun x => (y x : ℂ)) := by
      apply PairVanishes.of_zcl_left hU
      rintro _ ⟨T, hT, rfl⟩
      exact saving_vanish hy (hY.tp.mono (by linarith only [hd])) hwidth hn hB₀ hdCard hf'
        hsep hθ.le hQ (by linarith only [hc, hsaving, hH]) hT
    have hv' := hv.add_base (-1)
    rw [neg_one_smul, ← sub_eq_add_neg] at hv'
    exact hv'.far (H := 0) (P := P/2) hn hdCard hf'
      (by simpa using hy) (by simpa [splitDot_zero] using hne) (by positivity)
      (by linarith only [hc, href])
      (fun x => by rw [zero_sub]; exact (hclose x).trans <| pow_neg_le_exp hP)
end OAI.NumberTheory.Transcendence.Tensor.Dual
end

theorem OMA.solution : OMA.R_mo_281938_R2_H3_R1.H1 := by
  intro hRobustPrice
  have hTransferLaws : OAI.NumberTheory.Transcendence.Arith.TransferLaws :=
    @OAI.NumberTheory.Transcendence.Arith.TransferLaws.assemblyStep
  have hMultiplicity : OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity :=
    @OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity.assemblyStep
      hTransferLaws hRobustPrice
  have hTransfer : OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer :=
    @OAI.NumberTheory.Transcendence.Tensor.Dual.Transfer.assemblyStep
      hMultiplicity
  exact hTransfer
