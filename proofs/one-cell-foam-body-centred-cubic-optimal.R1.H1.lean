import OMAReductions.R_one_cell_foam_body_centred_cubic_optimal_R1
import Mathlib

-- Credit: @GusEllerm

-- Credit: @bigdegenenergy

namespace OMA.P_one_cell_foam_body_centred_cubic_optimal_R1_H1

open OMA.S_one_cell_foam_body_centred_cubic_optimal
open OMA.R_one_cell_foam_body_centred_cubic_optimal_R1
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

lemma scale_pos : 0 < scale := by
  unfold scale
  positivity

lemma scale_nonneg : 0 ≤ scale := scale_pos.le

lemma scale_cubed : scale ^ 3 = 1 / 4 := by
  unfold scale
  rw [← Real.rpow_natCast ((4 : ℝ) ^ (-(1 / 3 : ℝ))) 3,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have hexp : -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 := by norm_num
  rw [hexp, Real.rpow_neg_one]
  norm_num

lemma scale_sq_le : scale ^ 2 ≤ 80 / 201 := by
  by_contra! h
  have h0 : 0 ≤ (80 / 201 : ℝ) := by norm_num
  have h3 : (80 / 201 : ℝ) ^ 3 < (scale ^ 2) ^ 3 := pow_lt_pow_left₀ h h0 (by decide)
  have h6 : (scale ^ 2) ^ 3 = 1 / 16 := by
    calc (scale ^ 2) ^ 3 = (scale ^ 3) ^ 2 := by ring
      _ = 1 / 16 := by rw [scale_cubed]; norm_num
  rw [h6] at h3
  norm_num at h3

lemma sqrt3_le : Real.sqrt 3 ≤ 26 / 15 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩

lemma perim_bound_arith : (3 + 6 * Real.sqrt 3) * scale ^ 2 ≤ 16 / 3 := by
  have hs0 : 0 ≤ scale ^ 2 := sq_nonneg scale
  calc (3 + 6 * Real.sqrt 3) * scale ^ 2
      ≤ (3 + 6 * (26 / 15)) * (80 / 201) :=
        mul_le_mul (by linarith [sqrt3_le]) scale_sq_le hs0 (by norm_num)
    _ = 16 / 3 := by norm_num

lemma det_bcc : det bcc = -1 := by
  unfold det bcc
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.toLp_apply]
  have hc : scale * scale * scale = 1 / 4 := by
    calc scale * scale * scale = scale ^ 3 := by ring
      _ = 1 / 4 := scale_cubed
  simp [Fin.isValue, PiLp.toLp_apply]
  linarith [hc]

def W : Set E3 :=
  { x : E3 | |x 0| < scale ∧ |x 1| < scale ∧ |x 2| < scale ∧
    |x 0| + |x 1| + |x 2| < (3 / 2) * scale }

lemma isOpen_W : IsOpen W := by
  have hc (i : Fin 3) : Continuous (fun x : E3 => |x i|) :=
    continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i)
  exact (isOpen_lt (hc 0) continuous_const).inter
    ((isOpen_lt (hc 1) continuous_const).inter
      ((isOpen_lt (hc 2) continuous_const).inter
        (isOpen_lt (((hc 0).add (hc 1)).add (hc 2)) continuous_const)))

lemma measurableSet_W : MeasurableSet W := isOpen_W.measurableSet

lemma mem_lattice_bcc_coords {v : E3} (hv : v ∈ lattice bcc) :
    ∃ a b c : ℤ, Even (a - b) ∧ Even (a - c) ∧
      v 0 = scale * (a : ℝ) ∧ v 1 = scale * (b : ℝ) ∧ v 2 = scale * (c : ℝ) := by
  unfold lattice at hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨1, 1, 1, ⟨0, by omega⟩, ⟨0, by omega⟩,
        by simp [bcc], by simp [bcc], by simp [bcc]⟩
    · exact ⟨1, 1, -1, ⟨0, by omega⟩, ⟨1, by omega⟩,
        by simp [bcc], by simp [bcc], by simp [bcc]⟩
    · exact ⟨1, -1, 1, ⟨1, by omega⟩, ⟨0, by omega⟩,
        by simp [bcc], by simp [bcc], by simp [bcc]⟩
  · exact ⟨0, 0, 0, ⟨0, by omega⟩, ⟨0, by omega⟩, by simp, by simp, by simp⟩
  · rintro x y _ _ ⟨ax, bx, cx, hx1, hx2, hx0, hxb, hxc⟩ ⟨ay, by_, cy, hy1, hy2, hy0, hyb, hyc⟩
    refine ⟨ax + ay, bx + by_, cx + cy, ?_, ?_, ?_, ?_, ?_⟩
    · rcases hx1 with ⟨k1, hk1⟩; rcases hy1 with ⟨k2, hk2⟩
      exact ⟨k1 + k2, by omega⟩
    · rcases hx2 with ⟨k1, hk1⟩; rcases hy2 with ⟨k2, hk2⟩
      exact ⟨k1 + k2, by omega⟩
    · simp [hx0, hy0]; ring
    · simp [hxb, hyb]; ring
    · simp [hxc, hyc]; ring
  · rintro n x _ ⟨a, b, c, h1, h2, hx0, hxb, hxc⟩
    refine ⟨n * a, n * b, n * c, ?_, ?_, ?_, ?_, ?_⟩
    · rcases h1 with ⟨k, hk⟩; exact ⟨n * k, by linear_combination n * hk⟩
    · rcases h2 with ⟨k, hk⟩; exact ⟨n * k, by linear_combination n * hk⟩
    · simp [hx0]; ring
    · simp [hxb]; ring
    · simp [hxc]; ring

lemma int_zero_of_bcc_bounds {a b c : ℤ} (hab : Even (a - b)) (hac : Even (a - c))
    (ha : |(a : ℝ)| < 2) (hb : |(b : ℝ)| < 2) (hc : |(c : ℝ)| < 2)
    (hsum : |(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)| < 3) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have ha1 : (-2 : ℤ) < a ∧ a < 2 := by
    rw [abs_lt] at ha
    exact ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩
  have hb1 : (-2 : ℤ) < b ∧ b < 2 := by
    rw [abs_lt] at hb
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  have hc1 : (-2 : ℤ) < c ∧ c < 2 := by
    rw [abs_lt] at hc
    exact ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩
  have ha_cases : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  have hc_cases : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  rcases hab with ⟨k1, hk1⟩
  rcases hac with ⟨k2, hk2⟩
  rcases ha_cases with rfl | rfl | rfl <;>
    rcases hb_cases with rfl | rfl | rfl <;>
    rcases hc_cases with rfl | rfl | rfl
  all_goals first
    | exact ⟨rfl, rfl, rfl⟩
    | omega
    | (norm_num at hsum)

lemma disjoint_vadd_W {g : lattice bcc} (hg : g ≠ 0) :
    Disjoint ((g : E3) +ᵥ W) W := by
  rw [Set.disjoint_left]
  intro y hy1 hy2
  rcases hy1 with ⟨x, hx, rfl⟩
  change (g : E3) + x ∈ W at hy2
  obtain ⟨a, b, c, hab, hac, hg0, hg1, hg2⟩ := mem_lattice_bcc_coords g.2
  have hs := scale_pos
  have h0 : |(g : E3) 0| < 2 * scale := by
    have : |(g : E3) 0| ≤ |(g : E3) 0 + x 0| + |x 0| := by
      simpa using abs_sub ((g : E3) 0 + x 0) (x 0)
    have hy0 : |(g : E3) 0 + x 0| < scale := hy2.1
    linarith [hx.1]
  have h1 : |(g : E3) 1| < 2 * scale := by
    have : |(g : E3) 1| ≤ |(g : E3) 1 + x 1| + |x 1| := by
      simpa using abs_sub ((g : E3) 1 + x 1) (x 1)
    have hy1' : |(g : E3) 1 + x 1| < scale := hy2.2.1
    linarith [hx.2.1]
  have h2 : |(g : E3) 2| < 2 * scale := by
    have : |(g : E3) 2| ≤ |(g : E3) 2 + x 2| + |x 2| := by
      simpa using abs_sub ((g : E3) 2 + x 2) (x 2)
    have hy2' : |(g : E3) 2 + x 2| < scale := hy2.2.2.1
    linarith [hx.2.2.1]
  have hsum : |(g : E3) 0| + |(g : E3) 1| + |(g : E3) 2| < 3 * scale := by
    have t0 : |(g : E3) 0| ≤ |(g : E3) 0 + x 0| + |x 0| := by
      simpa using abs_sub ((g : E3) 0 + x 0) (x 0)
    have t1 : |(g : E3) 1| ≤ |(g : E3) 1 + x 1| + |x 1| := by
      simpa using abs_sub ((g : E3) 1 + x 1) (x 1)
    have t2 : |(g : E3) 2| ≤ |(g : E3) 2 + x 2| + |x 2| := by
      simpa using abs_sub ((g : E3) 2 + x 2) (x 2)
    have hys : |(g : E3) 0 + x 0| + |(g : E3) 1 + x 1| + |(g : E3) 2 + x 2| < (3 / 2) * scale :=
      hy2.2.2.2
    linarith [hx.2.2.2]
  rw [hg0, abs_mul, abs_of_pos hs] at h0 hsum
  rw [hg1, abs_mul, abs_of_pos hs] at h1 hsum
  rw [hg2, abs_mul, abs_of_pos hs] at h2 hsum
  have ha : |(a : ℝ)| < 2 := by nlinarith
  have hb : |(b : ℝ)| < 2 := by nlinarith
  have hc : |(c : ℝ)| < 2 := by nlinarith
  have hs3 : |(a : ℝ)| + |(b : ℝ)| + |(c : ℝ)| < 3 := by nlinarith
  obtain ⟨rfl, rfl, rfl⟩ := int_zero_of_bcc_bounds hab hac ha hb hc hs3
  apply hg
  ext i
  fin_cases i
  · simp [hg0]
  · simp [hg1]
  · simp [hg2]

lemma isAddFundamentalDomain_W_of_vol (hvol : volume W = 1) :
    IsAddFundamentalDomain (lattice bcc) W volume := by
  have hdet_ne : det bcc ≠ 0 := by rw [det_bcc]; norm_num
  obtain ⟨B, hB_eq⟩ := basis_of_det hdet_ne
  have : Countable (lattice bcc) := by unfold lattice; infer_instance
  have : VAddInvariantMeasure (lattice bcc) E3 volume :=
    inferInstanceAs (VAddInvariantMeasure (lattice bcc).toAddSubgroup E3 volume)
  have hF : IsAddFundamentalDomain (lattice bcc) (ZSpan.fundamentalDomain B) volume := by
    rw [← hB_eq]
    exact ZSpan.isAddFundamentalDomain B volume
  have hF_vol : volume (ZSpan.fundamentalDomain B) = 1 := by
    rw [domain_volume hdet_ne hF, det_bcc]
    norm_num
  let U : Set E3 := ⋃ g : lattice bcc, g +ᵥ W
  have hW_vadd_meas (g : lattice bcc) : MeasurableSet (g +ᵥ W) := by
    have heq : (g +ᵥ W : Set E3) = (fun x : E3 => -(g : E3) + x) ⁻¹' W := by
      ext x
      simp only [mem_vadd_set_iff_neg_vadd_mem, mem_preimage]
      rfl
    rw [heq]
    exact measurableSet_W.preimage (continuous_const.add continuous_id).measurable
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hW_vadd_meas
  have hpair : Pairwise (Function.onFun (AEDisjoint volume) fun g : lattice bcc =>
      (g +ᵥ W) ∩ ZSpan.fundamentalDomain B) := by
    intro g1 g2 hne
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    rintro y ⟨hy1, _⟩ ⟨hy2, _⟩
    have hsub : -g2 + g1 ≠ 0 := by
      intro h0
      apply hne
      calc g1 = g2 + (-g2 + g1) := by abel
        _ = g2 := by rw [h0, add_zero]
    have h1 : (-g2 : E3) +ᵥ y ∈ ((-g2 + g1 : lattice bcc) : E3) +ᵥ W := by
      rcases hy1 with ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      change ((↑(-g2 + g1) : E3) + x) = -(g2 : E3) + ((g1 : E3) + x)
      push_cast
      abel
    have h2 : (-g2 : E3) +ᵥ y ∈ W := by
      rcases hy2 with ⟨x, hx, rfl⟩
      change -(g2 : E3) + ((g2 : E3) + x) ∈ W
      simpa using hx
    exact Set.disjoint_left.mp (disjoint_vadd_W hsub) h1 h2
  have hUF : volume (U ∩ ZSpan.fundamentalDomain B) = 1 := by
    have heq : U ∩ ZSpan.fundamentalDomain B =
        ⋃ g : lattice bcc, (g +ᵥ W) ∩ ZSpan.fundamentalDomain B := by
      simp [U, iUnion_inter]
    rw [heq, measure_iUnion₀ hpair (fun g => (hW_vadd_meas g).nullMeasurableSet.inter hF.nullMeasurableSet),
      ← hF.measure_eq_tsum W, hvol]
  have hdiff : volume (Uᶜ ∩ ZSpan.fundamentalDomain B) = 0 := by
    have hadd := measure_inter_add_sdiff₀ (μ := volume) (ZSpan.fundamentalDomain B) hU_meas.nullMeasurableSet
    rw [inter_comm, hUF, hF_vol, sdiff_eq_compl_inter] at hadd
    have h1top : (1 : ℝ≥0∞) ≠ ∞ := by norm_num
    exact (ENNReal.add_right_inj h1top).mp (by simpa using hadd)
  have hUc_inv : ∀ g : lattice bcc, g +ᵥ Uᶜ = Uᶜ := by
    intro g
    ext y
    simp only [mem_vadd_set_iff_neg_vadd_mem, mem_compl_iff, U, mem_iUnion]
    constructor
    · intro h ⟨k, hk⟩
      refine h ⟨k - g, ?_⟩
      rw [vadd_vadd]
      convert hk using 2
      abel
    · intro h ⟨k, hk⟩
      refine h ⟨g + k, ?_⟩
      rw [vadd_vadd] at hk
      convert hk using 2
      abel
  have hUc_zero : volume Uᶜ = 0 := hF.measure_zero_of_invariant Uᶜ hUc_inv hdiff
  have hae : ∀ᵐ x ∂volume, ∃ g : lattice bcc, g +ᵥ x ∈ W := by
    rw [ae_iff]
    convert hUc_zero using 2
    ext x
    simp only [mem_compl_iff, U, mem_iUnion, mem_vadd_set_iff_neg_vadd_mem]
    exact not_congr ⟨fun ⟨g, hg⟩ => ⟨-g, by simpa using hg⟩, fun ⟨g, hg⟩ => ⟨-g, hg⟩⟩
  exact IsAddFundamentalDomain.mk'' measurableSet_W.nullMeasurableSet hae
    (fun g hg => (disjoint_vadd_W hg).aedisjoint)
    (fun g => (measurePreserving_vadd g volume).quasiMeasurePreserving)

noncomputable def embed (i : Fin 3) : (ℝ × (ℝ × ℝ)) ≃ᵐ E3 :=
  ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow.symm).trans
    (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

lemma measurePreserving_embed (i : Fin 3) : MeasurePreserving (embed i) volume volume := by
  unfold embed
  refine ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm).trans ?_
  exact ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm).trans
    (PiLp.volume_preserving_toLp (Fin 3))

lemma embed_zero_apply (t u v : ℝ) : embed 0 (t, (u, v)) = !₂[t, u, v] := by
  ext j
  fin_cases j <;> rfl

lemma embed_one_apply (t u v : ℝ) : embed 1 (t, (u, v)) = !₂[u, t, v] := by
  ext j
  fin_cases j <;> rfl

lemma embed_two_apply (t u v : ℝ) : embed 2 (t, (u, v)) = !₂[u, v, t] := by
  ext j
  fin_cases j <;> rfl

lemma continuous_embed (i : Fin 3) : Continuous (embed i) := by
  have heq : (embed i : ℝ × (ℝ × ℝ) → E3) =
      (@WithLp.toLp 2 (Fin 3 → ℝ)) ∘ fun p j => embed i p j := rfl
  rw [heq]
  refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)) (continuous_pi fun j => ?_)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd
  · exact continuous_fst.comp continuous_snd
  · exact continuous_fst
  · exact continuous_snd.comp continuous_snd
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd
  · exact continuous_fst

lemma embed_eq_add_smul (i : Fin 3) (t : ℝ) (q : ℝ × ℝ) :
    embed i (t, q) = embed i (0, q) + t • EuclideanSpace.single i 1 := by
  rcases q with ⟨u, v⟩
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [embed_zero_apply, embed_one_apply, embed_two_apply]

def S2 : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | |q.1| < scale ∧ |q.2| < scale ∧ |q.1| + |q.2| < (3 / 2) * scale }

noncomputable def bound (q : ℝ × ℝ) : ℝ :=
  min scale ((3 / 2) * scale - |q.1| - |q.2|)

def S3 : Set (ℝ × (ℝ × ℝ)) :=
  { p : ℝ × (ℝ × ℝ) | p.2 ∈ S2 ∧ p.1 ∈ Ioo (-bound p.2) (bound p.2) }

lemma isOpen_S2 : IsOpen S2 := by
  have h1 : Continuous (fun q : ℝ × ℝ => |q.1|) := continuous_abs.comp continuous_fst
  have h2 : Continuous (fun q : ℝ × ℝ => |q.2|) := continuous_abs.comp continuous_snd
  exact (isOpen_lt h1 continuous_const).inter
    ((isOpen_lt h2 continuous_const).inter (isOpen_lt (h1.add h2) continuous_const))

lemma measurableSet_S2 : MeasurableSet S2 := isOpen_S2.measurableSet

lemma continuous_bound : Continuous bound := by
  unfold bound
  exact continuous_const.min
    ((continuous_const.sub (continuous_abs.comp continuous_fst)).sub
      (continuous_abs.comp continuous_snd))

lemma isOpen_S3 : IsOpen S3 := by
  have h1 : IsOpen { p : ℝ × (ℝ × ℝ) | p.2 ∈ S2 } := isOpen_S2.preimage continuous_snd
  have h2 : IsOpen { p : ℝ × (ℝ × ℝ) | -bound p.2 < p.1 } :=
    isOpen_lt (continuous_bound.comp continuous_snd).neg continuous_fst
  have h3 : IsOpen { p : ℝ × (ℝ × ℝ) | p.1 < bound p.2 } :=
    isOpen_lt continuous_fst (continuous_bound.comp continuous_snd)
  exact h1.inter (h2.inter h3)

lemma measurableSet_S3 : MeasurableSet S3 := isOpen_S3.measurableSet

lemma bound_pos {q : ℝ × ℝ} (hq : q ∈ S2) : 0 < bound q := by
  unfold bound
  exact lt_min scale_pos (by linarith [hq.2.2])

lemma embed_preimage_W (i : Fin 3) : embed i ⁻¹' W = S3 := by
  ext ⟨t, u, v⟩
  have ht0 := abs_nonneg t
  have hu0 := abs_nonneg u
  have hv0 := abs_nonneg v
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
  · rw [mem_preimage, embed_zero_apply]
    change (|t| < scale ∧ |u| < scale ∧ |v| < scale ∧ |t| + |u| + |v| < (3 / 2) * scale) ↔
      (|u| < scale ∧ |v| < scale ∧ |u| + |v| < (3 / 2) * scale) ∧
      -bound (u, v) < t ∧ t < bound (u, v)
    rw [← abs_lt, bound, lt_min_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h2, h3, by linarith⟩, h1, by linarith⟩
    · rintro ⟨⟨h2, h3, _⟩, h1, h4⟩
      exact ⟨h1, h2, h3, by linarith⟩
  · rw [mem_preimage, embed_one_apply]
    change (|u| < scale ∧ |t| < scale ∧ |v| < scale ∧ |u| + |t| + |v| < (3 / 2) * scale) ↔
      (|u| < scale ∧ |v| < scale ∧ |u| + |v| < (3 / 2) * scale) ∧
      -bound (u, v) < t ∧ t < bound (u, v)
    rw [← abs_lt, bound, lt_min_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h3, by linarith⟩, h2, by linarith⟩
    · rintro ⟨⟨h1, h3, _⟩, h2, h4⟩
      exact ⟨h1, h2, h3, by linarith⟩
  · rw [mem_preimage, embed_two_apply]
    change (|u| < scale ∧ |v| < scale ∧ |t| < scale ∧ |u| + |v| + |t| < (3 / 2) * scale) ↔
      (|u| < scale ∧ |v| < scale ∧ |u| + |v| < (3 / 2) * scale) ∧
      -bound (u, v) < t ∧ t < bound (u, v)
    rw [← abs_lt, bound, lt_min_iff]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h2, by linarith⟩, h3, by linarith⟩
    · rintro ⟨⟨h1, h2, _⟩, h3, h4⟩
      exact ⟨h1, h2, h3, by linarith⟩

lemma setIntegral_S3 {F : ℝ × (ℝ × ℝ) → ℝ} (hF : Continuous F) :
    ∫ p in S3, F p = ∫ q in S2, (∫ t in (-bound q)..(bound q), F (t, q)) := by
  let box3 : Set (ℝ × (ℝ × ℝ)) :=
    Icc (-scale) scale ×ˢ (Icc (-scale) scale ×ˢ Icc (-scale) scale)
  have hcomp : IsCompact box3 := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hsub : S3 ⊆ box3 := by
    rintro ⟨t, u, v⟩ ⟨⟨hu, hv, _⟩, ht1, ht2⟩
    have hbu : bound (u, v) ≤ scale := min_le_left _ _
    rw [abs_lt] at hu hv
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hIntOn : IntegrableOn F S3 volume :=
    (hF.continuousOn.integrableOn_compact hcomp).mono_set hsub
  have hInt : Integrable (S3.indicator F) volume :=
    (integrable_indicator_iff measurableSet_S3).mpr hIntOn
  rw [← integral_indicator measurableSet_S3]
  erw [integral_prod_symm _ hInt]
  rw [← integral_indicator measurableSet_S2]
  refine congr_arg (integral volume) (funext fun q => ?_)
  by_cases hq : q ∈ S2
  · rw [indicator_of_mem hq]
    have hslice : (fun t => S3.indicator F (t, q)) =
        (Ioo (-bound q) (bound q)).indicator (fun t => F (t, q)) := by
      ext t
      by_cases ht : t ∈ Ioo (-bound q) (bound q)
      · rw [indicator_of_mem ht, indicator_of_mem (s := S3) ⟨hq, ht⟩]
      · have hnot : (t, q) ∉ S3 := fun h => ht h.2
        rw [indicator_of_notMem ht, indicator_of_notMem hnot]
    have hb : -bound q ≤ bound q := by linarith [bound_pos hq]
    rw [hslice, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hb]
  · rw [indicator_of_notMem hq]
    have hslice : (fun t => S3.indicator F (t, q)) = fun _ => (0 : ℝ) := by
      ext t
      have hn : (t, q) ∉ S3 := fun h => hq h.1
      rw [indicator_of_notMem hn]
    simp [hslice]

lemma volume_graph_zero {f : ℝ → ℝ} (hf : Continuous f) :
    volume { q : ℝ × ℝ | q.2 = f q.1 } = 0 := by
  have hm : MeasurableSet { q : ℝ × ℝ | q.2 = f q.1 } :=
    (isClosed_eq continuous_snd (hf.comp continuous_fst)).measurableSet
  change (volume.prod volume) { q : ℝ × ℝ | q.2 = f q.1 } = 0
  rw [Measure.prod_apply hm]
  have hsing : ∀ u : ℝ, volume (Prod.mk u ⁻¹' { q : ℝ × ℝ | q.2 = f q.1 }) = 0 := fun u => by
    have : Prod.mk u ⁻¹' { q : ℝ × ℝ | q.2 = f q.1 } = {f u} := rfl
    rw [this, Real.volume_singleton]
  simp_rw [hsing]
  simp

lemma volume_fst_eq_zero (c : ℝ) : volume { q : ℝ × ℝ | q.1 = c } = 0 := by
  have heq : { q : ℝ × ℝ | q.1 = c } = Prod.swap ⁻¹' { q : ℝ × ℝ | q.2 = c } := rfl
  have hm : MeasurableSet { q : ℝ × ℝ | q.2 = c } :=
    (isClosed_eq continuous_snd continuous_const).measurableSet
  rw [heq]
  change (volume.prod volume) (Prod.swap ⁻¹' { q : ℝ × ℝ | q.2 = c }) = 0
  rw [Measure.measurePreserving_swap.measure_preimage hm.nullMeasurableSet]
  exact volume_graph_zero continuous_const

def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma sgn_mul_self (b : Bool) (x : ℝ) : sgn b * (sgn b * x) = x := by
  cases b <;> simp [sgn]

lemma abs_sgn_mul (b : Bool) (x : ℝ) : |sgn b * x| = |x| := by
  cases b <;> simp [sgn]

lemma sgn_sq (b : Bool) : (sgn b) ^ 2 = 1 := by
  cases b <;> norm_num [sgn]

def quadEquiv (b1 b2 : Bool) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun q := (sgn b1 * q.1, sgn b2 * q.2)
  invFun q := (sgn b1 * q.1, sgn b2 * q.2)
  left_inv q := by ext <;> dsimp <;> exact sgn_mul_self _ _
  right_inv q := by ext <;> dsimp <;> exact sgn_mul_self _ _
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

lemma quadEquiv_apply (b1 b2 : Bool) (q : ℝ × ℝ) :
    quadEquiv b1 b2 q = (sgn b1 * q.1, sgn b2 * q.2) := rfl

lemma measurePreserving_sgn (b : Bool) :
    MeasurePreserving (fun x : ℝ => sgn b * x) volume volume := by
  cases b
  · have hfn : (fun x : ℝ => sgn false * x) = Neg.neg := by ext x; simp [sgn]
    rw [hfn]
    exact Measure.measurePreserving_neg (volume : Measure ℝ)
  · have hfn : (fun x : ℝ => sgn true * x) = id := by ext x; simp [sgn]
    rw [hfn]
    exact MeasurePreserving.id (volume : Measure ℝ)

lemma measurePreserving_quadEquiv (b1 b2 : Bool) :
    MeasurePreserving (quadEquiv b1 b2) volume volume :=
  (measurePreserving_sgn b1).prod (measurePreserving_sgn b2)

def Sq : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | |q.1| + |q.2| < (1 / 2) * scale }

def SqPlus : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < (1 / 2) * scale }

def Hplus : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | 0 < q.1 ∧ q.1 < scale ∧ 0 < q.2 ∧ q.2 < scale ∧
    (1 / 2) * scale < q.1 + q.2 ∧ q.1 + q.2 < (3 / 2) * scale }

def HexQuad (b1 b2 : Bool) : Set (ℝ × ℝ) :=
  quadEquiv b1 b2 ⁻¹' Hplus

lemma isOpen_Sq : IsOpen Sq :=
  isOpen_lt ((continuous_abs.comp continuous_fst).add (continuous_abs.comp continuous_snd))
    continuous_const

lemma measurableSet_Sq : MeasurableSet Sq := isOpen_Sq.measurableSet

lemma isOpen_SqPlus : IsOpen SqPlus :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))

lemma measurableSet_SqPlus : MeasurableSet SqPlus := isOpen_SqPlus.measurableSet

lemma isOpen_Hplus : IsOpen Hplus :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt continuous_snd continuous_const).inter
          ((isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
            (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)))))

lemma measurableSet_Hplus : MeasurableSet Hplus := isOpen_Hplus.measurableSet

lemma measurableSet_HexQuad (b1 b2 : Bool) : MeasurableSet (HexQuad b1 b2) :=
  measurableSet_Hplus.preimage (quadEquiv b1 b2).measurable

lemma disjoint_Sq_HexQuad (b1 b2 : Bool) : Disjoint Sq (HexQuad b1 b2) := by
  rw [Set.disjoint_left]
  rintro ⟨u, v⟩ hsq hhex
  have h1 : |u| + |v| < (1 / 2) * scale := hsq
  have h2 : (1 / 2) * scale < sgn b1 * u + sgn b2 * v := hhex.2.2.2.2.1
  have h3 : 0 < sgn b1 * u := hhex.1
  have h4 : 0 < sgn b2 * v := hhex.2.2.1
  have hu : |u| = sgn b1 * u := by rw [← abs_sgn_mul b1 u, abs_of_pos h3]
  have hv : |v| = sgn b2 * v := by rw [← abs_sgn_mul b2 v, abs_of_pos h4]
  linarith

lemma disjoint_HexQuad {b1 b2 c1 c2 : Bool} (hne : (b1, b2) ≠ (c1, c2)) :
    Disjoint (HexQuad b1 b2) (HexQuad c1 c2) := by
  rw [Set.disjoint_left]
  rintro ⟨u, v⟩ hb hc
  have hb1 : 0 < sgn b1 * u := hb.1
  have hb2 : 0 < sgn b2 * v := hb.2.2.1
  have hc1 : 0 < sgn c1 * u := hc.1
  have hc2 : 0 < sgn c2 * v := hc.2.2.1
  cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;>
    first
    | exact hne rfl
    | (norm_num [sgn] at hb1 hb2 hc1 hc2; linarith)

lemma mem_HexQuad (b1 b2 : Bool) (u v : ℝ) :
    (u, v) ∈ HexQuad b1 b2 ↔
      0 < sgn b1 * u ∧ sgn b1 * u < scale ∧
      0 < sgn b2 * v ∧ sgn b2 * v < scale ∧
      (1 / 2) * scale < sgn b1 * u + sgn b2 * v ∧
      sgn b1 * u + sgn b2 * v < (3 / 2) * scale := Iff.rfl

lemma U2_subset_S2 :
    (Sq ∪ ((HexQuad true true ∪ HexQuad true false) ∪
      (HexQuad false true ∪ HexQuad false false))) ⊆ S2 := by
  rintro ⟨u, v⟩ (hsq | ((htt | htf) | (hft | hff)))
  · dsimp [Sq, S2] at hsq ⊢
    have hu0 := abs_nonneg u; have hv0 := abs_nonneg v; have hs := scale_pos
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [mem_HexQuad] at htt; norm_num [sgn] at htt; dsimp [S2]
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
      by rw [abs_of_pos htt.1, abs_of_pos htt.2.2.1]; exact htt.2.2.2.2.2⟩
  · rw [mem_HexQuad] at htf; norm_num [sgn] at htf; dsimp [S2]
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
      by rw [abs_of_pos htf.1, abs_of_neg (by linarith [htf.2.2.1])]; linarith [htf.2.2.2.2.2]⟩
  · rw [mem_HexQuad] at hft; norm_num [sgn] at hft; dsimp [S2]
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
      by rw [abs_of_neg (by linarith [hft.1]), abs_of_pos hft.2.2.1]; linarith [hft.2.2.2.2.2]⟩
  · rw [mem_HexQuad] at hff; norm_num [sgn] at hff; dsimp [S2]
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩,
      by rw [abs_of_neg (by linarith [hff.1]), abs_of_neg (by linarith [hff.2.2.1])]
         linarith [hff.2.2.2.2.2]⟩

lemma S2_ae_eq_union :
    (Sq ∪ ((HexQuad true true ∪ HexQuad true false) ∪
      (HexQuad false true ∪ HexQuad false false)) : Set (ℝ × ℝ)) =ᵐ[volume] S2 := by
  let U2 : Set (ℝ × ℝ) :=
    Sq ∪ ((HexQuad true true ∪ HexQuad true false) ∪
      (HexQuad false true ∪ HexQuad false false))
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · rw [sdiff_eq_empty.mpr U2_subset_S2, measure_empty]
  · let L1 : Set (ℝ × ℝ) := { q | q.1 = 0 }
    let L2 : Set (ℝ × ℝ) := { q | q.2 = 0 }
    let L3 : Set (ℝ × ℝ) := { q | q.2 = (1 / 2) * scale - q.1 }
    let L4 : Set (ℝ × ℝ) := { q | q.2 = (1 / 2) * scale + q.1 }
    let L5 : Set (ℝ × ℝ) := { q | q.2 = -(1 / 2) * scale - q.1 }
    let L6 : Set (ℝ × ℝ) := { q | q.2 = -(1 / 2) * scale + q.1 }
    have hdiff_sub : S2 \ U2 ⊆ L1 ∪ (L2 ∪ (L3 ∪ (L4 ∪ (L5 ∪ L6)))) := by
      rintro ⟨u, v⟩ ⟨hS2, hnot⟩
      dsimp [S2] at hS2
      rcases hS2 with ⟨hu, hv, huv⟩
      by_cases hu0 : u = 0
      · exact Or.inl hu0
      by_cases hv0 : v = 0
      · exact Or.inr (Or.inl hv0)
      rcases lt_trichotomy (|u| + |v|) ((1 / 2) * scale) with hlt | heq | hgt
      · exact False.elim (hnot (Or.inl hlt))
      · rcases lt_or_gt_of_ne hu0 with hun | hup <;>
          rcases lt_or_gt_of_ne hv0 with hvn | hvp
        · rw [abs_of_neg hun, abs_of_neg hvn] at heq
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (show v = -(1 / 2) * scale - u by linarith)))))
        · rw [abs_of_neg hun, abs_of_pos hvp] at heq
          exact Or.inr (Or.inr (Or.inr (Or.inl (show v = (1 / 2) * scale + u by linarith))))
        · rw [abs_of_pos hup, abs_of_neg hvn] at heq
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (show v = -(1 / 2) * scale + u by linarith)))))
        · rw [abs_of_pos hup, abs_of_pos hvp] at heq
          exact Or.inr (Or.inr (Or.inl (show v = (1 / 2) * scale - u by linarith)))
      · exfalso
        apply hnot
        rcases lt_or_gt_of_ne hu0 with hun | hup <;>
          rcases lt_or_gt_of_ne hv0 with hvn | hvp
        · simp only [abs_of_neg hun, abs_of_neg hvn] at hu hv huv hgt
          refine Or.inr (Or.inr (Or.inr ?_))
          rw [mem_HexQuad]; norm_num [sgn]
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        · simp only [abs_of_neg hun, abs_of_pos hvp] at hu hv huv hgt
          refine Or.inr (Or.inr (Or.inl ?_))
          rw [mem_HexQuad]; norm_num [sgn]
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        · simp only [abs_of_pos hup, abs_of_neg hvn] at hu hv huv hgt
          refine Or.inr (Or.inl (Or.inr ?_))
          rw [mem_HexQuad]; norm_num [sgn]
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
        · simp only [abs_of_pos hup, abs_of_pos hvp] at hu hv huv hgt
          refine Or.inr (Or.inl (Or.inl ?_))
          rw [mem_HexQuad]; norm_num [sgn]
          exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    have hL1 : volume L1 = 0 := volume_fst_eq_zero 0
    have hL2 : volume L2 = 0 := volume_graph_zero continuous_const
    have hL3 : volume L3 = 0 := volume_graph_zero (continuous_const.sub continuous_id)
    have hL4 : volume L4 = 0 := volume_graph_zero (continuous_const.add continuous_id)
    have hL5 : volume L5 = 0 := volume_graph_zero (continuous_const.sub continuous_id)
    have hL6 : volume L6 = 0 := volume_graph_zero (continuous_const.add continuous_id)
    exact measure_mono_null hdiff_sub
      (measure_union_null hL1 (measure_union_null hL2
        (measure_union_null hL3 (measure_union_null hL4 (measure_union_null hL5 hL6)))))

lemma integrableOn_S2_of_continuous {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    IntegrableOn G S2 volume := by
  have hcomp : IsCompact (Icc (-scale) scale ×ˢ Icc (-scale) scale) :=
    isCompact_Icc.prod isCompact_Icc
  have hsub : S2 ⊆ Icc (-scale) scale ×ˢ Icc (-scale) scale := by
    rintro ⟨u, v⟩ ⟨hu, hv, _⟩
    rw [abs_lt] at hu hv
    exact ⟨⟨hu.1.le, hu.2.le⟩, ⟨hv.1.le, hv.2.le⟩⟩
  exact (hG.continuousOn.integrableOn_compact hcomp).mono_set hsub

lemma setIntegral_S2_decomp {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    ∫ q in S2, G q = (∫ q in Sq, G q) +
      ∑ b1 : Bool, ∑ b2 : Bool, ∫ q in Hplus, G (quadEquiv b1 b2 q) := by
  have hInt : IntegrableOn G S2 volume := integrableOn_S2_of_continuous hG
  have hI_Sq : IntegrableOn G Sq volume := hInt.mono_set (subset_union_left.trans U2_subset_S2)
  have hI_HQ (b1 b2 : Bool) : IntegrableOn G (HexQuad b1 b2) volume := by
    refine hInt.mono_set (fun q hq => U2_subset_S2 (Or.inr ?_))
    cases b1 <;> cases b2
    · exact Or.inr (Or.inr hq)
    · exact Or.inr (Or.inl hq)
    · exact Or.inl (Or.inr hq)
    · exact Or.inl (Or.inl hq)
  rw [← setIntegral_congr_set S2_ae_eq_union]
  have d1 : Disjoint Sq ((HexQuad true true ∪ HexQuad true false) ∪
      (HexQuad false true ∪ HexQuad false false)) :=
    ((disjoint_Sq_HexQuad true true).union_right (disjoint_Sq_HexQuad true false)).union_right
      ((disjoint_Sq_HexQuad false true).union_right (disjoint_Sq_HexQuad false false))
  have d2 : Disjoint (HexQuad true true ∪ HexQuad true false)
      (HexQuad false true ∪ HexQuad false false) :=
    ((disjoint_HexQuad (by decide)).union_left (disjoint_HexQuad (by decide))).union_right
      ((disjoint_HexQuad (by decide)).union_left (disjoint_HexQuad (by decide)))
  rw [setIntegral_union d1
    (((measurableSet_HexQuad _ _).union (measurableSet_HexQuad _ _)).union
      ((measurableSet_HexQuad _ _).union (measurableSet_HexQuad _ _)))
    hI_Sq (((hI_HQ _ _).union (hI_HQ _ _)).union ((hI_HQ _ _).union (hI_HQ _ _)))]
  rw [setIntegral_union d2
    ((measurableSet_HexQuad _ _).union (measurableSet_HexQuad _ _))
    ((hI_HQ _ _).union (hI_HQ _ _)) ((hI_HQ _ _).union (hI_HQ _ _))]
  rw [setIntegral_union (disjoint_HexQuad (by decide)) (measurableSet_HexQuad _ _)
    (hI_HQ _ _) (hI_HQ _ _)]
  rw [setIntegral_union (disjoint_HexQuad (by decide)) (measurableSet_HexQuad _ _)
    (hI_HQ _ _) (hI_HQ _ _)]
  have hquad (b1 b2 : Bool) :
      ∫ q in HexQuad b1 b2, G q = ∫ q in Hplus, G (quadEquiv b1 b2 q) := by
    conv_lhs => arg 2; ext q; rw [show G q = G (quadEquiv b1 b2 (quadEquiv b1 b2 q)) by
      have : quadEquiv b1 b2 (quadEquiv b1 b2 q) = q := (quadEquiv b1 b2).left_inv q
      rw [this]]
    exact (measurePreserving_quadEquiv b1 b2).setIntegral_preimage_emb
      (quadEquiv b1 b2).measurableEmbedding (fun p => G (quadEquiv b1 b2 p)) Hplus
  rw [hquad true true, hquad true false, hquad false true, hquad false false]
  simp only [Fintype.sum_bool]

lemma volume_real_SqPlus : volume.real SqPlus = (1 / 8) * scale ^ 2 := by
  let h : ℝ := (1 / 2) * scale
  have hh : 0 < h := by positivity [scale_pos]
  have hbox : SqPlus ⊆ Icc 0 h ×ˢ Icc 0 h := by
    rintro ⟨u, v⟩ hs
    dsimp [SqPlus, h] at hs ⊢
    exact ⟨⟨hs.1.le, by linarith [hs.2.1, hs.2.2]⟩, ⟨hs.2.1.le, by linarith [hs.1, hs.2.2]⟩⟩
  have hfin : volume SqPlus ≠ ∞ :=
    ne_top_of_le_ne_top ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne) (measure_mono hbox)
  have hInt : Integrable (SqPlus.indicator (fun _ : ℝ × ℝ => (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_SqPlus).mpr (integrableOn_const hfin)
  rw [← integral_indicator_one measurableSet_SqPlus]
  change ∫ q : ℝ × ℝ, SqPlus.indicator (fun _ => (1 : ℝ)) q = (1 / 8) * scale ^ 2
  erw [integral_prod _ hInt]
  have hinner : (fun u : ℝ => ∫ v : ℝ, SqPlus.indicator (fun _ => (1 : ℝ)) (u, v)) =
      (Ioo 0 h).indicator (fun u => h - u) := by
    ext u
    by_cases hu : u ∈ Ioo 0 h
    · rw [indicator_of_mem hu]
      have hsl : (fun v : ℝ => SqPlus.indicator (fun _ => (1 : ℝ)) (u, v)) =
          (Ioo 0 (h - u)).indicator (fun _ => (1 : ℝ)) := by
        ext v
        by_cases hv : v ∈ Ioo 0 (h - u)
        · have hs_mem : (u, v) ∈ SqPlus := by
            dsimp [SqPlus]; dsimp [h] at hv
            exact ⟨hu.1, hv.1, by linarith [hv.2]⟩
          rw [indicator_of_mem hv, indicator_of_mem hs_mem]
        · have hn : (u, v) ∉ SqPlus := fun hs => by
            dsimp [SqPlus] at hs
            exact hv ⟨hs.2.1, by dsimp [h]; linarith [hs.2.2]⟩
          rw [indicator_of_notMem hv, indicator_of_notMem hn]
      rw [hsl, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [hu.2])]
      ring
    · rw [indicator_of_notMem hu]
      have hsl : (fun v : ℝ => SqPlus.indicator (fun _ => (1 : ℝ)) (u, v)) = fun _ => (0 : ℝ) := by
        ext v
        have hn : (u, v) ∉ SqPlus := fun hs => by
          dsimp [SqPlus] at hs
          exact hu ⟨hs.1, by dsimp [h]; linarith [hs.2.1, hs.2.2]⟩
        rw [indicator_of_notMem hn]
      simp [hsl]
  rw [hinner, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hh.le]
  let F : ℝ → ℝ := fun u => h * u - (1 / 2) * u ^ 2
  have hderiv : ∀ u ∈ Set.uIcc 0 h, HasDerivAt F (h - u) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => h * x) (h * 1) u := (hasDerivAt_id' u).const_mul h
    have h2 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * x ^ 2)
        ((1 / 2 : ℝ) * ((2 : ℕ) * u ^ (2 - 1))) u :=
      (hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)
    have hd : h - u = h * 1 - (1 / 2 : ℝ) * ((2 : ℕ) * u ^ (2 - 1)) := by
      push_cast
      ring
    rw [hd]
    exact h1.sub h2
  have hint : IntervalIntegrable (fun u => h - u) volume 0 h :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F, h]
  ring

lemma volume_real_Sq : volume.real Sq = (1 / 2) * scale ^ 2 := by
  let Q (b1 b2 : Bool) : Set (ℝ × ℝ) := quadEquiv b1 b2 ⁻¹' SqPlus
  have hQ_meas (b1 b2 : Bool) : MeasurableSet (Q b1 b2) :=
    measurableSet_SqPlus.preimage (quadEquiv b1 b2).measurable
  have hQ_vol (b1 b2 : Bool) : volume (Q b1 b2) = volume SqPlus :=
    (measurePreserving_quadEquiv b1 b2).measure_preimage measurableSet_SqPlus.nullMeasurableSet
  have hQ_mem (b1 b2 : Bool) (u v : ℝ) :
      (u, v) ∈ Q b1 b2 ↔
        0 < sgn b1 * u ∧ 0 < sgn b2 * v ∧ sgn b1 * u + sgn b2 * v < (1 / 2) * scale := Iff.rfl
  have hdisj {b1 b2 c1 c2 : Bool} (hne : (b1, b2) ≠ (c1, c2)) :
      Disjoint (Q b1 b2) (Q c1 c2) := by
    rw [Set.disjoint_left]
    rintro ⟨u, v⟩ hb hc
    rw [hQ_mem] at hb hc
    have hb1 := hb.1; have hb2 := hb.2.1
    have hc1 := hc.1; have hc2 := hc.2.1
    cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;>
      first
      | exact hne rfl
      | (norm_num [sgn] at hb1 hb2 hc1 hc2; linarith)
  let UQ : Set (ℝ × ℝ) := (Q true true ∪ Q true false) ∪ (Q false true ∪ Q false false)
  have hae : UQ =ᵐ[volume] Sq := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : UQ ⊆ Sq := by
        rintro ⟨u, v⟩ ((htt | htf) | (hft | hff))
        · rw [hQ_mem] at htt; norm_num [sgn] at htt; show |u| + |v| < (1 / 2) * scale
          rw [abs_of_pos htt.1, abs_of_pos htt.2.1]; exact htt.2.2
        · rw [hQ_mem] at htf; norm_num [sgn] at htf; show |u| + |v| < (1 / 2) * scale
          rw [abs_of_pos htf.1, abs_of_neg (by linarith [htf.2.1])]; linarith [htf.2.2]
        · rw [hQ_mem] at hft; norm_num [sgn] at hft; show |u| + |v| < (1 / 2) * scale
          rw [abs_of_neg (by linarith [hft.1]), abs_of_pos hft.2.1]; linarith [hft.2.2]
        · rw [hQ_mem] at hff; norm_num [sgn] at hff; show |u| + |v| < (1 / 2) * scale
          rw [abs_of_neg (by linarith [hff.1]), abs_of_neg (by linarith [hff.2.1])]
          linarith [hff.2.2]
      rw [sdiff_eq_empty.mpr hsub, measure_empty]
    · have hdiff : Sq \ UQ ⊆ { q : ℝ × ℝ | q.1 = 0 } ∪ { q : ℝ × ℝ | q.2 = 0 } := by
        rintro ⟨u, v⟩ ⟨hsq, hnot⟩
        dsimp [Sq] at hsq
        by_cases hu0 : u = 0
        · exact Or.inl hu0
        by_cases hv0 : v = 0
        · exact Or.inr hv0
        exfalso
        apply hnot
        rcases lt_or_gt_of_ne hu0 with hun | hup <;> rcases lt_or_gt_of_ne hv0 with hvn | hvp
        · rw [abs_of_neg hun, abs_of_neg hvn] at hsq
          refine Or.inr (Or.inr ?_); rw [hQ_mem]; norm_num [sgn]
          exact ⟨by linarith, by linarith, by linarith⟩
        · rw [abs_of_neg hun, abs_of_pos hvp] at hsq
          refine Or.inr (Or.inl ?_); rw [hQ_mem]; norm_num [sgn]
          exact ⟨by linarith, by linarith, by linarith⟩
        · rw [abs_of_pos hup, abs_of_neg hvn] at hsq
          refine Or.inl (Or.inr ?_); rw [hQ_mem]; norm_num [sgn]
          exact ⟨by linarith, by linarith, by linarith⟩
        · rw [abs_of_pos hup, abs_of_pos hvp] at hsq
          refine Or.inl (Or.inl ?_); rw [hQ_mem]; norm_num [sgn]
          exact ⟨by linarith, by linarith, by linarith⟩
      exact measure_mono_null hdiff
        (measure_union_null (volume_fst_eq_zero 0) (volume_graph_zero continuous_const))
  have d2 : Disjoint (Q true true ∪ Q true false) (Q false true ∪ Q false false) :=
    ((hdisj (by decide)).union_left (hdisj (by decide))).union_right
      ((hdisj (by decide)).union_left (hdisj (by decide)))
  have hvol_eq : volume Sq = 4 * volume SqPlus := by
    rw [← measure_congr hae]
    dsimp [UQ]
    rw [measure_union d2 ((hQ_meas _ _).union (hQ_meas _ _)),
      measure_union (hdisj (by decide)) (hQ_meas _ _),
      measure_union (hdisj (by decide)) (hQ_meas _ _),
      hQ_vol, hQ_vol, hQ_vol, hQ_vol]
    ring
  have hbox : SqPlus ⊆ Icc 0 scale ×ˢ Icc 0 scale := by
    rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    exact ⟨⟨hu.le, by linarith [scale_pos]⟩, ⟨hv.le, by linarith [scale_pos]⟩⟩
  have hfin : volume SqPlus ≠ ∞ :=
    ne_top_of_le_ne_top ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne) (measure_mono hbox)
  rw [measureReal_def, hvol_eq, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  change 4 * volume.real SqPlus = (1 / 2) * scale ^ 2
  rw [volume_real_SqPlus]
  ring

lemma volume_real_Hplus : volume.real Hplus = (3 / 4) * scale ^ 2 := by
  let flipBox : ℝ × ℝ → ℝ × ℝ := fun q => (scale - q.1, scale - q.2)
  have hmp_flip : MeasurePreserving flipBox volume volume :=
    (Measure.measurePreserving_sub_left volume scale).prod
      (Measure.measurePreserving_sub_left volume scale)
  let Corner : Set (ℝ × ℝ) := flipBox ⁻¹' SqPlus
  have hC_meas : MeasurableSet Corner :=
    measurableSet_SqPlus.preimage (by fun_prop)
  have hC_vol : volume Corner = volume SqPlus :=
    hmp_flip.measure_preimage measurableSet_SqPlus.nullMeasurableSet
  let Box : Set (ℝ × ℝ) := Ioo 0 scale ×ˢ Ioo 0 scale
  have hBox_vol : volume Box = ENNReal.ofReal (scale ^ 2) := by
    change (volume.prod volume) (Ioo 0 scale ×ˢ Ioo 0 scale) = ENNReal.ofReal (scale ^ 2)
    rw [Measure.prod_prod, Real.volume_Ioo, sub_zero,
      ← ENNReal.ofReal_mul scale_nonneg, sq]
  have d1 : Disjoint SqPlus Hplus := by
    rw [Set.disjoint_left]
    rintro ⟨u, v⟩ hs hh
    linarith [hs.2.2, hh.2.2.2.2.1]
  have d2 : Disjoint (SqPlus ∪ Hplus) Corner := by
    rw [Set.disjoint_left]
    · rintro ⟨u, v⟩ (hs | hh) hc
      all_goals
        dsimp [Corner, flipBox, SqPlus] at hc
      · linarith [hs.2.2, hc.2.2, scale_pos]
      · linarith [hh.2.2.2.2.2, hc.2.2]
  have hae : ((SqPlus ∪ Hplus) ∪ Corner : Set (ℝ × ℝ)) =ᵐ[volume] Box := by
    rw [ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hsub : (SqPlus ∪ Hplus) ∪ Corner ⊆ Box := by
        rintro ⟨u, v⟩ ((hs | hh) | hc)
        · exact ⟨⟨hs.1, by linarith [hs.2.1, hs.2.2, scale_pos]⟩,
            ⟨hs.2.1, by linarith [hs.1, hs.2.2, scale_pos]⟩⟩
        · exact ⟨⟨hh.1, hh.2.1⟩, ⟨hh.2.2.1, hh.2.2.2.1⟩⟩
        · dsimp [Corner, flipBox, SqPlus] at hc
          exact ⟨⟨by linarith [hc.2.1, hc.2.2, scale_pos], by linarith [hc.1]⟩,
            ⟨by linarith [hc.1, hc.2.2, scale_pos], by linarith [hc.2.1]⟩⟩
      rw [sdiff_eq_empty.mpr hsub, measure_empty]
    · have hdiff : Box \ ((SqPlus ∪ Hplus) ∪ Corner) ⊆
          { q : ℝ × ℝ | q.2 = (1 / 2) * scale - q.1 } ∪
          { q : ℝ × ℝ | q.2 = (3 / 2) * scale - q.1 } := by
        rintro ⟨u, v⟩ ⟨⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩, hnot⟩
        rcases lt_trichotomy (u + v) ((1 / 2) * scale) with h1 | h1 | h1
        · exact False.elim (hnot (Or.inl (Or.inl ⟨hu0, hv0, h1⟩)))
        · exact Or.inl (show v = (1 / 2) * scale - u by linarith)
        · rcases lt_trichotomy (u + v) ((3 / 2) * scale) with h2 | h2 | h2
          · exact False.elim (hnot (Or.inl (Or.inr ⟨hu0, hu1, hv0, hv1, h1, h2⟩)))
          · exact Or.inr (show v = (3 / 2) * scale - u by linarith)
          · exfalso
            apply hnot (Or.inr _)
            show 0 < scale - u ∧ 0 < scale - v ∧ (scale - u) + (scale - v) < (1 / 2) * scale
            exact ⟨by linarith, by linarith, by linarith⟩
      exact measure_mono_null hdiff
        (measure_union_null (volume_graph_zero (continuous_const.sub continuous_id))
          (volume_graph_zero (continuous_const.sub continuous_id)))
  have hvol_sum : volume SqPlus + volume Hplus + volume SqPlus = ENNReal.ofReal (scale ^ 2) := by
    rw [← hBox_vol, ← measure_congr hae, measure_union d2 hC_meas,
      measure_union d1 measurableSet_Hplus, hC_vol]
  have hfin_box : volume Box ≠ ∞ := by rw [hBox_vol]; exact ENNReal.ofReal_ne_top
  have hfin_S : volume SqPlus ≠ ∞ :=
    ne_top_of_le_ne_top hfin_box (measure_mono fun ⟨u, v⟩ hs =>
      ⟨⟨hs.1, by linarith [hs.2.1, hs.2.2, scale_pos]⟩,
        ⟨hs.2.1, by linarith [hs.1, hs.2.2, scale_pos]⟩⟩)
  have hfin_H : volume Hplus ≠ ∞ :=
    ne_top_of_le_ne_top hfin_box (measure_mono fun ⟨u, v⟩ hh =>
      ⟨⟨hh.1, hh.2.1⟩, ⟨hh.2.2.1, hh.2.2.2.1⟩⟩)
  have hreal := congr_arg ENNReal.toReal hvol_sum
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin_S, hfin_H⟩) hfin_S,
    ENNReal.toReal_add hfin_S hfin_H,
    ENNReal.toReal_ofReal (sq_nonneg scale)] at hreal
  change volume.real SqPlus + volume.real Hplus + volume.real SqPlus = scale ^ 2 at hreal
  rw [volume_real_SqPlus] at hreal
  linarith

noncomputable def hexW (q : ℝ × ℝ) : ℝ := (3 / 2) * scale - q.1 - q.2

noncomputable def sigmaEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun q := (q.1, (3 / 2) * scale - q.1 - q.2)
  invFun q := (q.1, (3 / 2) * scale - q.1 - q.2)
  left_inv q := Prod.ext rfl (by dsimp; ring)
  right_inv q := Prod.ext rfl (by dsimp; ring)
  measurable_toFun := by
    change Measurable (fun q : ℝ × ℝ => (q.1, (3 / 2) * scale - q.1 - q.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun q : ℝ × ℝ => (q.1, (3 / 2) * scale - q.1 - q.2))
    fun_prop

lemma sigmaEquiv_apply (q : ℝ × ℝ) :
    sigmaEquiv q = (q.1, (3 / 2) * scale - q.1 - q.2) := rfl

lemma measurePreserving_sigmaEquiv : MeasurePreserving sigmaEquiv volume volume := by
  change MeasurePreserving (fun p : ℝ × ℝ => (id p.1, ((3 / 2) * scale - p.1) - p.2))
    (volume.prod volume) (volume.prod volume)
  refine MeasurePreserving.skew_product (MeasurePreserving.id volume)
    (g := fun u v : ℝ => ((3 / 2) * scale - u) - v) ?_ ?_
  · change Measurable (fun p : ℝ × ℝ => ((3 / 2) * scale - p.1) - p.2)
    fun_prop
  · exact Eventually.of_forall fun u =>
      (Measure.measurePreserving_sub_left volume ((3 / 2) * scale - u)).map_eq

lemma measurePreserving_prodComm :
    MeasurePreserving (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) volume volume :=
  Measure.measurePreserving_swap

lemma sigmaEquiv_preimage_Hplus : sigmaEquiv ⁻¹' Hplus = Hplus := by
  ext ⟨u, v⟩
  change (0 < u ∧ u < scale ∧ 0 < (3 / 2) * scale - u - v ∧
      (3 / 2) * scale - u - v < scale ∧
      (1 / 2) * scale < u + ((3 / 2) * scale - u - v) ∧
      u + ((3 / 2) * scale - u - v) < (3 / 2) * scale) ↔
    (0 < u ∧ u < scale ∧ 0 < v ∧ v < scale ∧
      (1 / 2) * scale < u + v ∧ u + v < (3 / 2) * scale)
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma swap_preimage_Hplus : (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) ⁻¹' Hplus = Hplus := by
  ext ⟨u, v⟩
  change (0 < v ∧ v < scale ∧ 0 < u ∧ u < scale ∧
      (1 / 2) * scale < v + u ∧ v + u < (3 / 2) * scale) ↔
    (0 < u ∧ u < scale ∧ 0 < v ∧ v < scale ∧
      (1 / 2) * scale < u + v ∧ u + v < (3 / 2) * scale)
  constructor <;> rintro ⟨h1, h2, h3, h4, h5, h6⟩ <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

noncomputable def tau1 : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  (MeasurableEquiv.prodComm.trans sigmaEquiv).trans MeasurableEquiv.prodComm

noncomputable def tau2 : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  sigmaEquiv.trans MeasurableEquiv.prodComm

lemma measurePreserving_tau1 : MeasurePreserving tau1 volume volume :=
  (measurePreserving_prodComm.trans measurePreserving_sigmaEquiv).trans
    measurePreserving_prodComm

lemma measurePreserving_tau2 : MeasurePreserving tau2 volume volume :=
  measurePreserving_sigmaEquiv.trans measurePreserving_prodComm

lemma tau1_preimage_Hplus : tau1 ⁻¹' Hplus = Hplus := by
  simp only [tau1, MeasurableEquiv.coe_trans, preimage_comp,
    swap_preimage_Hplus, sigmaEquiv_preimage_Hplus]

lemma tau2_preimage_Hplus : tau2 ⁻¹' Hplus = Hplus := by
  simp only [tau2, MeasurableEquiv.coe_trans, preimage_comp,
    swap_preimage_Hplus, sigmaEquiv_preimage_Hplus]

lemma prodComm_apply (a b : ℝ) :
    (MeasurableEquiv.prodComm : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) (a, b) = (b, a) := rfl

lemma tau1_apply (q : ℝ × ℝ) : tau1 q = (hexW q, q.2) := by
  rcases q with ⟨u, v⟩
  simp [tau1, sigmaEquiv_apply, hexW, prodComm_apply]
  ring

lemma tau2_apply (q : ℝ × ℝ) : tau2 q = (hexW q, q.1) := by
  rcases q with ⟨u, v⟩
  simp [tau2, sigmaEquiv_apply, hexW, prodComm_apply]

lemma setIntegral_Hplus_tau1 (f : ℝ × ℝ → ℝ) :
    ∫ q in Hplus, f (tau1 q) = ∫ q in Hplus, f q := by
  conv_lhs => arg 1; rw [← tau1_preimage_Hplus]
  exact measurePreserving_tau1.setIntegral_preimage_emb tau1.measurableEmbedding f Hplus

lemma setIntegral_Hplus_tau2 (f : ℝ × ℝ → ℝ) :
    ∫ q in Hplus, f (tau2 q) = ∫ q in Hplus, f q := by
  conv_lhs => arg 1; rw [← tau2_preimage_Hplus]
  exact measurePreserving_tau2.setIntegral_preimage_emb tau2.measurableEmbedding f Hplus

lemma integrableOn_Hplus_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f Hplus volume := by
  refine (integrableOn_S2_of_continuous hf).mono_set ?_
  rintro ⟨u, v⟩ ⟨h1, h2, h3, h4, _, h6⟩
  exact ⟨by rw [abs_of_pos h1]; exact h2, by rw [abs_of_pos h3]; exact h4,
    by rw [abs_of_pos h1, abs_of_pos h3]; exact h6⟩

lemma integral_Hplus_hexW : ∫ q in Hplus, hexW q = (3 / 8) * scale ^ 3 := by
  have hiW : IntegrableOn hexW Hplus volume :=
    integrableOn_Hplus_of_continuous
      ((continuous_const.sub continuous_fst).sub continuous_snd)
  have hi1 : IntegrableOn (fun q : ℝ × ℝ => q.1) Hplus volume :=
    integrableOn_Hplus_of_continuous continuous_fst
  have hi2 : IntegrableOn (fun q : ℝ × ℝ => q.2) Hplus volume :=
    integrableOn_Hplus_of_continuous continuous_snd
  have heq1 : ∫ q in Hplus, q.1 = ∫ q in Hplus, hexW q := by
    rw [← setIntegral_Hplus_tau1 (fun q => q.1)]
    simp [tau1_apply]
  have heq2 : ∫ q in Hplus, q.2 = ∫ q in Hplus, hexW q := by
    have hswap : ∫ q in Hplus, q.2 = ∫ q in Hplus, q.1 := by
      conv_lhs => arg 1; rw [← swap_preimage_Hplus]
      exact measurePreserving_prodComm.setIntegral_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding (fun q : ℝ × ℝ => q.1) Hplus
    rw [hswap, heq1]
  have hiW1 : IntegrableOn (fun q : ℝ × ℝ => hexW q + q.1) Hplus volume := hiW.add hi1
  have hsum : ∫ q in Hplus, ((hexW q + q.1) + q.2) = (3 / 2) * scale * volume.real Hplus := by
    have hcongr : (fun q : ℝ × ℝ => (hexW q + q.1) + q.2) = fun _ => (3 / 2) * scale := by
      ext q; unfold hexW; ring
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm]
  rw [integral_add hiW1 hi2, integral_add hiW hi1, heq1, heq2, volume_real_Hplus] at hsum
  linarith

lemma volume_W : volume W = 1 := by
  have hpre : volume W = volume S3 := by
    rw [← embed_preimage_W 0]
    exact ((measurePreserving_embed 0).measure_preimage measurableSet_W.nullMeasurableSet).symm
  let box3 : Set (ℝ × (ℝ × ℝ)) :=
    Icc (-scale) scale ×ˢ (Icc (-scale) scale ×ˢ Icc (-scale) scale)
  have hsub : S3 ⊆ box3 := by
    rintro ⟨t, u, v⟩ ⟨⟨hu, hv, _⟩, ht1, ht2⟩
    have hbu : bound (u, v) ≤ scale := min_le_left _ _
    rw [abs_lt] at hu hv
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hfin : volume S3 ≠ ∞ :=
    ne_top_of_le_ne_top
      ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).measure_lt_top.ne)
      (measure_mono hsub)
  suffices hreal : volume.real S3 = 1 by
    rw [hpre, ← ENNReal.ofReal_toReal hfin]
    change ENNReal.ofReal (volume.real S3) = 1
    rw [hreal, ENNReal.ofReal_one]
  have h1 : volume.real S3 = ∫ p in S3, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, setIntegral_S3 continuous_const]
  have h2 : ∫ q in S2, (∫ _t in (-bound q)..(bound q), (1 : ℝ)) =
      ∫ q in S2, 2 * bound q := by
    refine setIntegral_congr_fun measurableSet_S2 fun q _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  rw [h2, setIntegral_S2_decomp (G := fun q => 2 * bound q) (continuous_const.mul continuous_bound)]
  have hSq : ∫ q in Sq, 2 * bound q = 2 * scale * volume.real Sq := by
    have hc : EqOn (fun q => 2 * bound q) (fun _ => 2 * scale) Sq := by
      intro q hq
      dsimp [Sq] at hq
      have hmin : bound q = scale := min_eq_left (by linarith [hq])
      simp [hmin]
    rw [setIntegral_congr_fun measurableSet_Sq hc, setIntegral_const, smul_eq_mul, mul_comm]
  have hHex (b1 b2 : Bool) :
      ∫ q in Hplus, 2 * bound (quadEquiv b1 b2 q) = 2 * ∫ q in Hplus, hexW q := by
    have hc : EqOn (fun q => 2 * bound (quadEquiv b1 b2 q)) (fun q => 2 * hexW q) Hplus := by
      intro q hq
      have hbu : bound (quadEquiv b1 b2 q) = hexW q := by
        unfold bound hexW
        rw [quadEquiv_apply, abs_sgn_mul, abs_sgn_mul, abs_of_pos hq.1, abs_of_pos hq.2.2.1]
        exact min_eq_right (by linarith [hq.2.2.2.2.1])
      simp [hbu]
    rw [setIntegral_congr_fun measurableSet_Hplus hc, integral_const_mul]
  rw [hSq, volume_real_Sq]
  simp only [Fintype.sum_bool, hHex, integral_Hplus_hexW]
  linarith [scale_cubed]

lemma isAddFundamentalDomain_W : IsAddFundamentalDomain (lattice bcc) W volume :=
  isAddFundamentalDomain_W_of_vol volume_W

lemma partial_integral_W (φ : E3 → E3) (hφ : ContDiff ℝ 1 φ) (i : Fin 3) :
    ∫ x in W, (fderiv ℝ φ x (EuclideanSpace.single i 1)) i =
      ∫ q in S2, (φ (embed i (bound q, q)) i - φ (embed i (-bound q, q)) i) := by
  let Dφ : E3 → ℝ := fun x => (fderiv ℝ φ x (EuclideanSpace.single i 1)) i
  have hD_cont : Continuous Dφ :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hpre : ∫ x in W, Dφ x = ∫ p in S3, Dφ (embed i p) := by
    rw [← embed_preimage_W i]
    exact ((measurePreserving_embed i).setIntegral_preimage_emb
      (embed i).measurableEmbedding Dφ W).symm
  change ∫ x in W, Dφ x = _
  rw [hpre, setIntegral_S3 (F := fun p => Dφ (embed i p)) (hD_cont.comp (continuous_embed i))]
  refine setIntegral_congr_fun measurableSet_S2 fun q _ => ?_
  let g : ℝ → ℝ := fun t => φ (embed i (t, q)) i
  have hderiv : ∀ t ∈ Set.uIcc (-bound q) (bound q), HasDerivAt g (Dφ (embed i (t, q))) t := by
    intro t _
    have ha : HasDerivAt (fun u : ℝ => embed i (0, q) + u • EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) t := by
      simpa using (((hasDerivAt_id' t).smul_const (EuclideanSpace.single i 1)).const_add
        (embed i (0, q)))
    have ha' : HasDerivAt (fun u : ℝ => embed i (u, q)) (EuclideanSpace.single i 1) t := by
      convert ha using 1
      funext u
      exact embed_eq_add_smul i u q
    have h1 : HasDerivAt (fun u : ℝ => φ (embed i (u, q)))
        (fderiv ℝ φ (embed i (t, q)) (EuclideanSpace.single i 1)) t :=
      (hφ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t ha'
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t h1
  have hint : IntervalIntegrable (fun t => Dφ (embed i (t, q))) volume (-bound q) (bound q) := by
    have hc : Continuous (fun t : ℝ => Dφ (embed i (t, q))) :=
      (hD_cont.comp (continuous_embed i)).comp (continuous_id.prodMk continuous_const)
    exact hc.intervalIntegrable (-bound q) (bound q)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

lemma abs_apply_le_norm (v : E3) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl <;>
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  exact le_of_sq_le_sq hsq (norm_nonneg v)

lemma octant_dot_le_sqrt3 (v : E3) (hv : ‖v‖ ≤ 1) (s0 s1 s2 : Bool) :
    sgn s0 * v 0 + sgn s1 * v 1 + sgn s2 * v 2 ≤ Real.sqrt 3 := by
  let N : E3 := !₂[sgn s0, sgn s1, sgn s2]
  have hinner : sgn s0 * v 0 + sgn s1 * v 1 + sgn s2 * v 2 = inner ℝ N v := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [N, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    have hN2 : !₂[sgn s0, sgn s1, sgn s2] (2 : Fin 3) = sgn s2 := rfl
    simp only [Fin.isValue] at hN2
    rw [hN2]
    ring
  have hN_norm : ‖N‖ = Real.sqrt 3 := by
    rw [norm_eq_sqrt_real_inner, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [N, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    have hN2 : !₂[sgn s0, sgn s1, sgn s2] (2 : Fin 3) = sgn s2 := rfl
    simp only [Fin.isValue] at hN2
    rw [hN2]
    have h3 : sgn s0 * sgn s0 + sgn s1 * sgn s1 + sgn s2 * sgn s2 = 3 := by
      have q0 := sgn_sq s0; have q1 := sgn_sq s1; have q2 := sgn_sq s2
      linarith
    rw [h3]
  calc sgn s0 * v 0 + sgn s1 * v 1 + sgn s2 * v 2
      = inner ℝ N v := hinner
    _ ≤ ‖N‖ * ‖v‖ := real_inner_le_norm N v
    _ = Real.sqrt 3 * ‖v‖ := by rw [hN_norm]
    _ ≤ Real.sqrt 3 * 1 := mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg 3)
    _ = Real.sqrt 3 := mul_one _

noncomputable def octPt (s0 s1 s2 : Bool) (q : ℝ × ℝ) : E3 :=
  !₂[sgn s0 * hexW q, sgn s1 * q.1, sgn s2 * q.2]

lemma continuous_octPt (s0 s1 s2 : Bool) : Continuous (octPt s0 s1 s2) := by
  have heq : (octPt s0 s1 s2 : ℝ × ℝ → E3) =
      (@WithLp.toLp 2 (Fin 3 → ℝ)) ∘ fun q j => octPt s0 s1 s2 q j := rfl
  rw [heq]
  have hw : Continuous hexW := (continuous_const.sub continuous_fst).sub continuous_snd
  refine Continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)) (continuous_pi fun j => ?_)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by fin_cases j <;> simp) with rfl | rfl | rfl
  · exact continuous_const.mul hw
  · exact continuous_const.mul continuous_fst
  · exact continuous_const.mul continuous_snd

lemma embed0_hex (s0 s1 s2 : Bool) (q : ℝ × ℝ) :
    embed 0 (sgn s0 * hexW q, quadEquiv s1 s2 q) = octPt s0 s1 s2 q := by
  ext j; fin_cases j <;> rfl

lemma embed1_hex_tau1 (s0 s1 s2 : Bool) (q : ℝ × ℝ) :
    embed 1 (sgn s1 * hexW (tau1 q), quadEquiv s0 s2 (tau1 q)) = octPt s0 s1 s2 q := by
  have hw : hexW (tau1 q) = q.1 := by
    rw [tau1_apply]; unfold hexW; dsimp; ring
  rw [hw, tau1_apply]
  ext j; fin_cases j <;> rfl

lemma embed2_hex_tau2 (s0 s1 s2 : Bool) (q : ℝ × ℝ) :
    embed 2 (sgn s2 * hexW (tau2 q), quadEquiv s0 s1 (tau2 q)) = octPt s0 s1 s2 q := by
  have hw : hexW (tau2 q) = q.2 := by
    rw [tau2_apply]; unfold hexW; dsimp; ring
  rw [hw, tau2_apply]
  ext j; fin_cases j <;> rfl

lemma integrableOn_W_of_continuous {f : E3 → ℝ} (hf : Continuous f) :
    IntegrableOn f W volume := by
  have hcomp : IsCompact (Metric.closedBall (0 : E3) (3 * scale)) :=
    isCompact_closedBall (0 : E3) (3 * scale)
  have hsub : W ⊆ Metric.closedBall (0 : E3) (3 * scale) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
      have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1| + |x 2|) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have a0 := abs_nonneg (x 0)
        have a1 := abs_nonneg (x 1)
        have a2 := abs_nonneg (x 2)
        have s0 : x 0 ^ 2 = |x 0| ^ 2 := (sq_abs (x 0)).symm
        have s1 : x 1 ^ 2 = |x 1| ^ 2 := (sq_abs (x 1)).symm
        have s2 : x 2 ^ 2 = |x 2| ^ 2 := (sq_abs (x 2)).symm
        nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    linarith [hx.2.2.2, scale_pos]
  exact (hf.continuousOn.integrableOn_compact hcomp).mono_set hsub

lemma integrableOn_Sq_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f Sq volume := by
  refine (integrableOn_S2_of_continuous hf).mono_set ?_
  rintro ⟨u, v⟩ hsq
  dsimp [Sq, S2] at hsq ⊢
  have hu0 := abs_nonneg u; have hv0 := abs_nonneg v; have hs := scale_pos
  exact ⟨by linarith, by linarith, by linarith⟩

lemma divergence_integral_W_le (φ : E3 → E3) (hφ : ContDiff ℝ 1 φ)
    (hnorm : ∀ x, ‖φ x‖ ≤ 1) :
    ∫ x in W, divergence φ x ≤ (3 + 6 * Real.sqrt 3) * scale ^ 2 := by
  let D : Fin 3 → E3 → ℝ := fun i x => (fderiv ℝ φ x (EuclideanSpace.single i 1)) i
  have hD_cont (i : Fin 3) : Continuous (D i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hdiv_eq : ∫ x in W, divergence φ x = ∑ i : Fin 3, ∫ x in W, D i x :=
    integral_finsetSum Finset.univ (fun i _ => integrableOn_W_of_continuous (hD_cont i))
  rw [hdiv_eq]
  let G : Fin 3 → ℝ × ℝ → ℝ := fun i q =>
    φ (embed i (bound q, q)) i - φ (embed i (-bound q, q)) i
  have hG_cont (i : Fin 3) : Continuous (G i) := by
    have hφi : Continuous (fun x : E3 => φ x i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hφ.continuous
    exact (hφi.comp ((continuous_embed i).comp (continuous_bound.prodMk continuous_id))).sub
      (hφi.comp ((continuous_embed i).comp (continuous_bound.neg.prodMk continuous_id)))
  have hpart (i : Fin 3) : ∫ x in W, D i x = ∫ q in S2, G i q :=
    partial_integral_W φ hφ i
  simp_rw [hpart, setIntegral_S2_decomp (hG_cont _)]
  rw [Finset.sum_add_distrib]
  have hSq_le : (∑ i : Fin 3, ∫ q in Sq, G i q) ≤ 3 * scale ^ 2 := by
    have hi_le (i : Fin 3) : ∫ q in Sq, G i q ≤ scale ^ 2 := by
      have hbound : ∀ q ∈ Sq, G i q ≤ 2 := fun q _ => by
        have h1 : |φ (embed i (bound q, q)) i| ≤ 1 :=
          (abs_apply_le_norm _ i).trans (hnorm _)
        have h2 : |φ (embed i (-bound q, q)) i| ≤ 1 :=
          (abs_apply_le_norm _ i).trans (hnorm _)
        rw [abs_le] at h1 h2
        dsimp [G]
        linarith
      have hle : ∫ q in Sq, G i q ≤ ∫ _q in Sq, (2 : ℝ) :=
        setIntegral_mono_on (integrableOn_Sq_of_continuous (hG_cont i))
          (integrableOn_Sq_of_continuous continuous_const) measurableSet_Sq hbound
      rw [setIntegral_const, smul_eq_mul, volume_real_Sq] at hle
      linarith
    rw [Fin.sum_univ_three]
    linarith [hi_le 0, hi_le 1, hi_le 2]
  let Fterm : Fin 3 → Bool → Bool → Bool → ℝ × ℝ → ℝ := fun i s0 s1 s2 q =>
    sgn (![s0, s1, s2] i) * φ (octPt s0 s1 s2 q) i
  have hFt_cont (i : Fin 3) (s0 s1 s2 : Bool) : Continuous (Fterm i s0 s1 s2) :=
    continuous_const.mul
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
        (hφ.continuous.comp (continuous_octPt s0 s1 s2)))
  have hFt_int (i : Fin 3) (s0 s1 s2 : Bool) : IntegrableOn (Fterm i s0 s1 s2) Hplus volume :=
    integrableOn_Hplus_of_continuous (hFt_cont i s0 s1 s2)
  have hHex_split (i : Fin 3) (b1 b2 : Bool) :
      ∫ q in Hplus, G i (quadEquiv b1 b2 q) =
        (∫ q in Hplus, φ (embed i (hexW q, quadEquiv b1 b2 q)) i) -
          (∫ q in Hplus, φ (embed i (-hexW q, quadEquiv b1 b2 q)) i) := by
    have hc : EqOn (fun q => G i (quadEquiv b1 b2 q))
        (fun q => φ (embed i (hexW q, quadEquiv b1 b2 q)) i -
          φ (embed i (-hexW q, quadEquiv b1 b2 q)) i) Hplus := by
      intro q hq
      have hbu : bound (quadEquiv b1 b2 q) = hexW q := by
        unfold bound hexW
        rw [quadEquiv_apply, abs_sgn_mul, abs_sgn_mul, abs_of_pos hq.1, abs_of_pos hq.2.2.1]
        exact min_eq_right (by linarith [hq.2.2.2.2.1])
      dsimp [G]
      rw [hbu]
    have hw_cont : Continuous hexW := (continuous_const.sub continuous_fst).sub continuous_snd
    have hφi : Continuous (fun x : E3 => φ x i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hφ.continuous
    have hq_cont : Continuous (quadEquiv b1 b2) := by
      change Continuous (fun q : ℝ × ℝ => (sgn b1 * q.1, sgn b2 * q.2))
      fun_prop
    have hi1 : IntegrableOn (fun q => φ (embed i (hexW q, quadEquiv b1 b2 q)) i) Hplus volume :=
      integrableOn_Hplus_of_continuous
        (hφi.comp ((continuous_embed i).comp (hw_cont.prodMk hq_cont)))
    have hi2 : IntegrableOn (fun q => φ (embed i (-hexW q, quadEquiv b1 b2 q)) i) Hplus volume :=
      integrableOn_Hplus_of_continuous
        (hφi.comp ((continuous_embed i).comp (hw_cont.neg.prodMk hq_cont)))
    rw [setIntegral_congr_fun measurableSet_Hplus hc, integral_sub hi1 hi2]
  have h0_pos (b1 b2 : Bool) :
      ∫ q in Hplus, φ (embed 0 (hexW q, quadEquiv b1 b2 q)) 0 =
        ∫ q in Hplus, Fterm 0 true b1 b2 q := by
    refine setIntegral_congr_fun measurableSet_Hplus fun q _ => ?_
    have := embed0_hex true b1 b2 q
    simp [sgn, Fterm] at this ⊢
    rw [this]
  have h0_neg (b1 b2 : Bool) :
      -(∫ q in Hplus, φ (embed 0 (-hexW q, quadEquiv b1 b2 q)) 0) =
        ∫ q in Hplus, Fterm 0 false b1 b2 q := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Hplus fun q _ => ?_
    have := embed0_hex false b1 b2 q
    simp [sgn, Fterm] at this ⊢
    rw [this]
  have h1_pos (b1 b2 : Bool) :
      ∫ q in Hplus, φ (embed 1 (hexW q, quadEquiv b1 b2 q)) 1 =
        ∫ q in Hplus, Fterm 1 b1 true b2 q := by
    rw [← setIntegral_Hplus_tau1 (fun q => φ (embed 1 (hexW q, quadEquiv b1 b2 q)) 1)]
    refine setIntegral_congr_fun measurableSet_Hplus fun q _ => ?_
    have := embed1_hex_tau1 b1 true b2 q
    simp [sgn, Fterm] at this ⊢
    rw [this]
  have h1_neg (b1 b2 : Bool) :
      -(∫ q in Hplus, φ (embed 1 (-hexW q, quadEquiv b1 b2 q)) 1) =
        ∫ q in Hplus, Fterm 1 b1 false b2 q := by
    rw [← setIntegral_Hplus_tau1 (fun q => φ (embed 1 (-hexW q, quadEquiv b1 b2 q)) 1),
      ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Hplus fun q _ => ?_
    have := embed1_hex_tau1 b1 false b2 q
    simp [sgn, Fterm] at this ⊢
    rw [this]
  have h2_pos (b1 b2 : Bool) :
      ∫ q in Hplus, φ (embed 2 (hexW q, quadEquiv b1 b2 q)) 2 =
        ∫ q in Hplus, Fterm 2 b1 b2 true q := by
    rw [← setIntegral_Hplus_tau2 (fun q => φ (embed 2 (hexW q, quadEquiv b1 b2 q)) 2)]
    refine setIntegral_congr_fun measurableSet_Hplus fun q _ => ?_
    have := embed2_hex_tau2 b1 b2 true q
    simp [sgn, Fterm] at this ⊢
    rw [this]
  have h2_neg (b1 b2 : Bool) :
      -(∫ q in Hplus, φ (embed 2 (-hexW q, quadEquiv b1 b2 q)) 2) =
        ∫ q in Hplus, Fterm 2 b1 b2 false q := by
    rw [← setIntegral_Hplus_tau2 (fun q => φ (embed 2 (-hexW q, quadEquiv b1 b2 q)) 2),
      ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Hplus fun q _ => ?_
    have := embed2_hex_tau2 b1 b2 false q
    simp [sgn, Fterm] at this ⊢
    rw [this]
  have hoct_le (s0 s1 s2 : Bool) :
      (∫ q in Hplus, Fterm 0 s0 s1 s2 q) + (∫ q in Hplus, Fterm 1 s0 s1 s2 q) +
        (∫ q in Hplus, Fterm 2 s0 s1 s2 q) ≤ (3 / 4) * Real.sqrt 3 * scale ^ 2 := by
    have h01 : IntegrableOn (fun q => Fterm 0 s0 s1 s2 q + Fterm 1 s0 s1 s2 q) Hplus volume :=
      (hFt_int 0 s0 s1 s2).add (hFt_int 1 s0 s1 s2)
    have h012 : IntegrableOn
        (fun q => (Fterm 0 s0 s1 s2 q + Fterm 1 s0 s1 s2 q) + Fterm 2 s0 s1 s2 q) Hplus volume :=
      h01.add (hFt_int 2 s0 s1 s2)
    rw [← integral_add (hFt_int 0 s0 s1 s2) (hFt_int 1 s0 s1 s2),
      ← integral_add h01 (hFt_int 2 s0 s1 s2)]
    have hpt : ∀ q ∈ Hplus,
        (Fterm 0 s0 s1 s2 q + Fterm 1 s0 s1 s2 q) + Fterm 2 s0 s1 s2 q ≤ Real.sqrt 3 := by
      intro q _
      dsimp [Fterm]
      exact octant_dot_le_sqrt3 (φ (octPt s0 s1 s2 q)) (hnorm _) s0 s1 s2
    have hle := setIntegral_mono_on h012
      (integrableOn_Hplus_of_continuous continuous_const) measurableSet_Hplus hpt
    rw [setIntegral_const, smul_eq_mul, volume_real_Hplus] at hle
    linarith
  have hHex_le :
      (∑ i : Fin 3, ∑ b1 : Bool, ∑ b2 : Bool, ∫ q in Hplus, G i (quadEquiv b1 b2 q)) ≤
        6 * Real.sqrt 3 * scale ^ 2 := by
    simp_rw [hHex_split, sub_eq_add_neg]
    rw [Fin.sum_univ_three]
    simp only [Fintype.sum_bool, h0_pos, h0_neg, h1_pos, h1_neg, h2_pos, h2_neg]
    linarith [hoct_le true true true, hoct_le true true false,
      hoct_le true false true, hoct_le true false false,
      hoct_le false true true, hoct_le false true false,
      hoct_le false false true, hoct_le false false false]
  linarith [hSq_le, hHex_le]

end OMA.P_one_cell_foam_body_centred_cubic_optimal_R1_H1

theorem OMA.solution : OMA.R_one_cell_foam_body_centred_cubic_optimal_R1.H1 := by
  open OMA.S_one_cell_foam_body_centred_cubic_optimal in
  open OMA.P_one_cell_foam_body_centred_cubic_optimal_R1_H1 in
  unfold OMA.R_one_cell_foam_body_centred_cubic_optimal_R1.H1 leastArea
  refine iInf_le_of_le W (iInf_le_of_le isAddFundamentalDomain_W ?_)
  unfold perimeter
  refine iSup_le fun φ => iSup_le fun ⟨hφ, _, hnorm⟩ => ?_
  exact ENNReal.ofReal_le_ofReal
    ((divergence_integral_W_le φ hφ hnorm).trans perim_bound_arith)

