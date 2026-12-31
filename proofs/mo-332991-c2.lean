import OMAStatements.S_mo_332991_c2
import Mathlib

-- Source: https://mathoverflow.net/questions/332991 (Joseph O'Rourke, comment by Gerhard Paseman)
-- Source: https://github.com/lefttosolve2/open-math-agents/issues/233778#issuecomment-7542340876
-- Adaptive slicing argument by ckpxgfnksd-max. The earlier fixed-plan issue was identified
-- by CydeWeys and confirmed by Cameron-Lyons and doncan-orozco.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c81d8db8236bfc430f95db5568e1e261ed98cd97/proofs/mo-332991-c2.lean

namespace MK332
open MeasureTheory Set Filter Topology

section pieces
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- piece HYP. A hyperplane section of the unit sphere is a null set of the surface measure
when the dimension is at least 2. Route: `Measure.toSphere_apply'` turns it into the volume of
`Ioo 0 1 • (cone)`; split `E` along `q / ‖q‖` (orthogonal decomposition, the image of `volume`
under the linear equivalence `E ≃ ℝ × (ℝ ∙ q)ᗮ` is a multiple of `volume.prod volume`, so
`Measure.measure_prod_null`); for `c ≠ 0` every slice lies in a sphere of `(ℝ ∙ q)ᗮ`
(`Measure.addHaar_sphere`), for `c = 0` every slice off `t = 0` is empty. -/
theorem toSphere_hyperplane (hE : 2 ≤ Module.finrank ℝ E) (q : E) (hq : q ≠ 0) (c : ℝ) :
    (volume : Measure E).toSphere {u : Metric.sphere (0 : E) 1 | inner ℝ q (u : E) = c} = 0 := by
  have hs : MeasurableSet {u : Metric.sphere (0 : E) 1 | inner ℝ q (u : E) = c} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  rw [Measure.toSphere_apply' _ hs]
  suffices hC : (volume : Measure E) {x | inner ℝ q x = c * ‖x‖} = 0 by
    refine mul_eq_zero_of_right _ (measure_mono_null ?_ hC)
    rintro x hx
    obtain ⟨t, ht, y, ⟨u, hu, rfl⟩, rfl⟩ := Set.mem_smul.1 hx
    simp only [mem_ofPred_eq] at hu ⊢
    rw [inner_smul_right, hu, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    have : ‖(u : E)‖ = 1 := by simp
    rw [this]; ring
  by_cases hc : c = 0
  · subst hc
    have hset : {x : E | inner ℝ q x = 0 * ‖x‖} = ((ℝ ∙ q)ᗮ : Submodule ℝ E) := by
      ext x
      simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
    rw [hset]
    refine Measure.addHaar_submodule _ _ fun htop => hq ?_
    have hmem : q ∈ (ℝ ∙ q)ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq] at hmem
    simpa using hmem
  -- a nonzero vector orthogonal to `q`
  obtain ⟨v, hv0, hvq⟩ : ∃ v : E, v ≠ 0 ∧ inner ℝ q v = 0 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ q)
    rw [finrank_span_singleton hq] at h1
    have hpos : 0 < Module.finrank ℝ (ℝ ∙ q)ᗮ := by omega
    obtain ⟨w, hw⟩ := (Module.finrank_pos_iff_exists_ne_zero).1 hpos
    refine ⟨w, fun h => hw (Subtype.ext h), ?_⟩
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).1 w.2
  have hCm : MeasurableSet {x : E | inner ℝ q x = c * ‖x‖} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  let L : ℝ →ₗ[ℝ] E := LinearMap.toSpanSingleton ℝ E v
  rw [measure_eq_zero_iff_ae_notMem]
  refine ae_mem_of_ae_add_linearMap_mem L (volume : Measure ℝ) (volume : Measure E) hCm.compl
    fun y => ?_
  -- along the line through `y` in direction `v` the condition is a quadratic equation
  set K : ℝ := (inner ℝ q y / c) ^ 2
  let p : Polynomial ℝ := Polynomial.C (‖v‖ ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (2 * inner ℝ y v) * Polynomial.X + Polynomial.C (‖y‖ ^ 2 - K)
  have hp : p ≠ 0 := by
    intro h0
    have h2 := congrArg (fun r => Polynomial.coeff r 2) h0
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, Polynomial.coeff_zero] at h2
    norm_num at h2
    exact hv0 h2
  have hfin := Polynomial.finite_setOfPred_isRoot hp
  rw [ae_iff]
  refine measure_mono_null ?_ (hfin.measure_zero _)
  intro t ht
  change ¬ (y + L t ∈ _ᶜ) at ht
  rw [mem_compl_iff, not_not] at ht
  change inner ℝ q (y + L t) = c * ‖y + L t‖ at ht
  simp only [mem_ofPred_eq, Polynomial.IsRoot, p, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hL : L t = t • v := by simp [L, LinearMap.toSpanSingleton_apply]
  rw [hL, inner_add_right, inner_smul_right, hvq, mul_zero, add_zero] at ht
  have hn : ‖y + t • v‖ = inner ℝ q y / c := by
    field_simp
    linarith
  have hsq : ‖y + t • v‖ ^ 2 = K := by rw [hn]
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
  linear_combination hsq

/-- piece SL. Slicing the sphere along a unit vector `e`: if every slice
`{y | s • e + √(1 - s²) • y ∈ T}` (`-1 < s < 1`) of a measurable set is a null set of the
surface measure of the unit sphere of `(ℝ ∙ e)ᗮ`, then `T` meets the unit sphere of `E` in a
null set. Route: `Measure.toSphere_apply'`; split `E = ℝ e ⊕ (ℝ ∙ e)ᗮ` as in piece HYP (all
slices `t`); in `(ℝ ∙ e)ᗮ` use polar coordinates
(`measurePreserving_homeomorphUnitSphereProd`, `Measure.measure_prod_null` after a swap): the
point `t • e + r • y` with `r > 0` and `‖y‖ = 1` lies in `Ioo 0 1 • cone` exactly when
`t² + r² < 1` and `s • e + √(1 - s²) • y ∈ T` for `s = t / √(t² + r²)`; the origin of
`(ℝ ∙ e)ᗮ` is null because that space is nontrivial. -/
theorem toSphere_null_of_slices (hE : 2 ≤ Module.finrank ℝ E) (e : E) (he : ‖e‖ = 1)
    (T : Set E) (hT : MeasurableSet T)
    (h : ∀ s ∈ Ioo (-1 : ℝ) 1, (volume : Measure (ℝ ∙ e)ᗮ).toSphere
      {y : Metric.sphere (0 : (ℝ ∙ e)ᗮ) 1 |
        s • e + Real.sqrt (1 - s ^ 2) • (((y : (ℝ ∙ e)ᗮ)) : E) ∈ T} = 0) :
    (volume : Measure E).toSphere {u : Metric.sphere (0 : E) 1 | (u : E) ∈ T} = 0 := by
  set W : Submodule ℝ E := (ℝ ∙ e)ᗮ with hW
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hWnt : Nontrivial W := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton he0] at h1
    have hp : 0 < Module.finrank ℝ (ℝ ∙ e)ᗮ := by omega
    exact Module.finrank_pos_iff.1 hp
  have horth : ∀ w : W, inner ℝ e (w : E) = 0 := fun w =>
    (Submodule.mem_orthogonal_singleton_iff_inner_right).1 w.2
  have hnorm : ∀ (t : ℝ) (w : W), ‖t • e + (w : E)‖ = Real.sqrt (t ^ 2 + ‖w‖ ^ 2) := by
    intro t w
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, inner_smul_left, horth, norm_smul,
      he, Real.norm_eq_abs]
    simp [sq_abs]
  -- the cone over the set, in a form with a measurable description
  set A : Set E := {x | 0 < ‖x‖ ∧ ‖x‖ < 1 ∧ ‖x‖⁻¹ • x ∈ T} with hA
  have hAm : MeasurableSet A := by
    refine (measurableSet_lt measurable_const measurable_norm).inter
      ((measurableSet_lt measurable_norm measurable_const).inter ?_)
    exact hT.preimage (measurable_norm.inv.smul measurable_id)
  have hS : MeasurableSet {u : Metric.sphere (0 : E) 1 | (u : E) ∈ T} :=
    hT.preimage measurable_subtype_coe
  rw [Measure.toSphere_apply' _ hS]
  refine mul_eq_zero_of_right _ (measure_mono_null ?_ (?_ : (volume : Measure E) A = 0))
  · rintro x hx
    obtain ⟨a, ha, y, ⟨u, hu, rfl⟩, rfl⟩ := Set.mem_smul.1 hx
    have hu1 : ‖(u : E)‖ = 1 := by simp
    have hna : ‖a • (u : E)‖ = a := by rw [norm_smul, hu1, Real.norm_eq_abs, abs_of_pos ha.1, mul_one]
    refine ⟨by rw [hna]; exact ha.1, by rw [hna]; exact ha.2, ?_⟩
    rw [hna, smul_smul, inv_mul_cancel₀ ha.1.ne', one_smul]
    exact hu
  -- each slice `t • e + W` meets `A` in a null set
  have hslice : ∀ t : ℝ, (volume : Measure W) {w : W | t • e + (w : E) ∈ A} = 0 := by
    intro t
    let P : Set (Metric.sphere (0 : W) 1 × Ioi (0 : ℝ)) :=
      {p | t ^ 2 + (p.2 : ℝ) ^ 2 < 1 ∧
        (Real.sqrt (t ^ 2 + (p.2 : ℝ) ^ 2))⁻¹ • (t • e + (p.2 : ℝ) • ((p.1 : W) : E)) ∈ T}
    have hm2 : Measurable fun p : Metric.sphere (0 : W) 1 × Ioi (0 : ℝ) => (p.2 : ℝ) :=
      measurable_subtype_coe.comp measurable_snd
    have hm1 : Measurable fun p : Metric.sphere (0 : W) 1 × Ioi (0 : ℝ) => ((p.1 : W) : E) :=
      (measurable_subtype_coe.comp measurable_subtype_coe).comp measurable_fst
    have hPm : MeasurableSet P := by
      refine (measurableSet_lt (measurable_const.add (hm2.pow_const 2)) measurable_const).inter
        (hT.preimage ?_)
      exact ((measurable_const.add (hm2.pow_const 2)).sqrt.inv).smul
        (measurable_const.add (hm2.smul hm1))
    have hP0 : ((volume : Measure W).toSphere.prod (Measure.volumeIoiPow
        (Module.finrank ℝ W - 1))) P = 0 := by
      rw [Measure.prod_apply_symm hPm]
      have hsec : ∀ r : Ioi (0 : ℝ), (volume : Measure W).toSphere
          ((fun y => (y, r)) ⁻¹' P) = 0 := by
        rintro ⟨r, hr⟩
        rw [mem_Ioi] at hr
        by_cases h1 : t ^ 2 + r ^ 2 < 1
        · set ρ := Real.sqrt (t ^ 2 + r ^ 2) with hρ
          have hρpos : 0 < ρ := Real.sqrt_pos.2 (by positivity)
          have hρsq : ρ ^ 2 = t ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
          have htρ : |t| < ρ := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
          set s := t / ρ with hs
          have hs1 : s ∈ Ioo (-1 : ℝ) 1 := by
            rw [hs, mem_Ioo, lt_div_iff₀ hρpos, div_lt_iff₀ hρpos]
            constructor <;> [linarith [neg_abs_le t]; linarith [le_abs_self t]]
          have hsq : Real.sqrt (1 - s ^ 2) = r / ρ := by
            rw [show 1 - s ^ 2 = (r / ρ) ^ 2 by
              rw [hs, div_pow, div_pow, eq_div_iff (by positivity), sub_mul, one_mul,
                div_mul_cancel₀ _ (by positivity)]
              linarith]
            exact Real.sqrt_sq (by positivity)
          refine measure_mono_null ?_ (h s hs1)
          intro y hy
          simp only [mem_preimage, P, mem_ofPred_eq] at hy
          simp only [mem_ofPred_eq]
          convert hy.2 using 1
          rw [hsq, hs, smul_add, smul_smul, smul_smul, ← hρ]
          congr 1 <;> [rw [div_eq_inv_mul]; rw [div_eq_inv_mul]]
        · convert measure_empty (μ := (volume : Measure W).toSphere)
          ext y
          simp only [mem_preimage, P, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
          intro h2; exact absurd h2 h1
      simp [hsec]
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure W)
    have hpre : (Measure.comap Subtype.val (volume : Measure W))
        ((homeomorphUnitSphereProd W) ⁻¹' P) = 0 := by
      rw [hmp.measure_preimage hPm.nullMeasurableSet]; exact hP0
    rw [comap_subtype_coe_apply (measurableSet_singleton 0).compl] at hpre
    refine measure_mono_null ?_ (measure_union_null (measure_singleton (0 : W)) hpre)
    intro w hw
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    right
    refine ⟨⟨w, hw0⟩, ?_, rfl⟩
    obtain ⟨_, hw1, hw2⟩ := hw
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    rw [hnorm] at hw1 hw2
    simp only [mem_preimage, P, mem_ofPred_eq, homeomorphUnitSphereProd_apply_snd_coe,
      homeomorphUnitSphereProd_apply_fst_coe]
    refine ⟨?_, ?_⟩
    · have := (Real.sqrt_lt' one_pos).1 hw1
      simpa using this
    · convert hw2 using 2
      have hwn : ‖(w : E)‖ ≠ 0 := by simpa using hwpos.ne'
      simp only [Submodule.coe_smul, smul_smul, Submodule.coe_norm]
      rw [mul_inv_cancel₀ hwn, one_smul]
  -- disintegration along the translates of `W`
  rw [measure_eq_zero_iff_ae_notMem]
  refine ae_mem_of_ae_add_linearMap_mem W.subtype (volume : Measure W) (volume : Measure E)
    hAm.compl fun y => ?_
  set t : ℝ := inner ℝ e y
  have hw0 : y - t • e ∈ W := by
    rw [hW, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, he]
    ring
  let w0 : W := ⟨y - t • e, hw0⟩
  have hpre : (volume : Measure W) ((fun w => w0 + w) ⁻¹' {w : W | t • e + (w : E) ∈ A}) = 0 := by
    rw [measure_preimage_add]; exact hslice t
  rw [ae_iff]
  refine measure_mono_null (fun w hw => ?_) hpre
  have hw' : y + (w : E) ∈ A := by
    by_contra hc
    exact hw hc
  simp only [mem_preimage, mem_ofPred_eq, Submodule.coe_add, w0]
  rw [show t • e + (y - t • e + (w : E)) = y + (w : E) by abel]
  exact hw'

/-- piece MEAS. Membership in the span of finitely many measurably varying vectors is a
measurable condition. Hint: a finite-dimensional span is closed, so `h ∈ span` iff for every
`k` some rational coefficients `r` give `‖h - ∑ l, r l • g l‖ < 1 / (k + 1)`; countable
unions and intersections of measurable sets. -/
theorem measurableSet_mem_span {Ω : Type} [MeasurableSpace Ω] {m : ℕ}
    {g : Ω → Fin m → E} (hg : Measurable g) {h : Ω → E} (hh : Measurable h) :
    MeasurableSet {ω | h ω ∈ Submodule.span ℝ (Set.range (g ω))} := by
  have key : {ω | h ω ∈ Submodule.span ℝ (Set.range (g ω))} = ⋂ k : ℕ, ⋃ r : Fin m → ℚ,
      {ω | ‖h ω - ∑ l, ((r l : ℚ) : ℝ) • g ω l‖ < 1 / ((k : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro hmem k
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
      have hU : IsOpen {x : Fin m → ℝ | ‖h ω - ∑ l, x l • g ω l‖ < 1 / ((k : ℝ) + 1)} :=
        isOpen_lt (by fun_prop) continuous_const
      have hcU : c ∈ {x : Fin m → ℝ | ‖h ω - ∑ l, x l • g ω l‖ < 1 / ((k : ℝ) + 1)} := by
        simp only [mem_ofPred_eq, hc, sub_self, norm_zero]
        positivity
      have hd : DenseRange (Pi.map fun (_ : Fin m) => ((↑) : ℚ → ℝ)) :=
        DenseRange.piMap fun _ => Rat.denseRange_cast
      obtain ⟨r, hr⟩ := hd.exists_mem_open hU ⟨c, hcU⟩
      exact ⟨r, hr⟩
    · intro hk
      have hcl : IsClosed (Submodule.span ℝ (Set.range (g ω)) : Set E) :=
        Submodule.closed_of_finiteDimensional _
      rw [← SetLike.mem_coe, ← hcl.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨k, hk'⟩ := exists_nat_one_div_lt hε
      obtain ⟨r, hr⟩ := hk k
      refine ⟨∑ l, ((r l : ℚ) : ℝ) • g ω l, ?_, ?_⟩
      · exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · rw [dist_eq_norm]; exact hr.trans hk'
  rw [key]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun r => ?_
  have hgl : ∀ l, Measurable fun ω => g ω l := fun l => (measurable_pi_apply l).comp hg
  exact measurableSet_lt (hh.sub (Finset.measurable_sum _ fun l _ => (hgl l).const_smul _)).norm
    measurable_const

end pieces

end MK332

namespace MK332
open MeasureTheory Set

/-- A choice made from the entire transcript available at the current time. -/
abbrev QueryRule (X : Type) := (t : ℕ) → (Fin t → ℝ) → X

section runs
open Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Answers of an affine adaptive run on one vector. -/
noncomputable def aans (Q : QueryRule E) (C : QueryRule ℝ)
    (u : E) : (t : ℕ) → Fin t → ℝ
  | 0 => Fin.elim0
  | t + 1 => Fin.snoc (aans Q C u t) (inner ℝ (Q t (aans Q C u t)) u + C t (aans Q C u t))

noncomputable def qseq (Q : QueryRule E) (C : QueryRule ℝ)
    (u : E) (t : ℕ) : E := Q t (aans Q C u t)

noncomputable def cnt (Q : QueryRule E) (C : QueryRule ℝ)
    (u : E) (m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range m, if qseq Q C u t = 0 then 0 else 1

noncomputable def W (Q : QueryRule E) (C : QueryRule ℝ)
    (u : E) (m : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun t : Fin m => qseq Q C u t)

theorem aans_succ (Q : QueryRule E) (C : QueryRule ℝ) (u : E)
    (t : ℕ) : aans Q C u (t + 1) = Fin.snoc (aans Q C u t)
      (inner ℝ (Q t (aans Q C u t)) u + C t (aans Q C u t)) := rfl

-- A matching first answer and matching affine responses transfer the whole tail.
theorem qseq_transfer {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Q : QueryRule E) (C : QueryRule ℝ) (u : E)
    (Q' : QueryRule F) (C' : QueryRule ℝ) (y : F) (a0 : ℝ)
    (h0 : inner ℝ (Q 0 Fin.elim0) u + C 0 Fin.elim0 = a0)
    (h : ∀ t b, inner ℝ (Q (t+1) (Fin.cons a0 b)) u + C (t+1) (Fin.cons a0 b) =
      inner ℝ (Q' t b) y + C' t b) (t : ℕ) :
    qseq Q C u (t + 1) = Q (t + 1) (Fin.cons a0 (aans Q' C' y t)) := by
  rw [qseq]
  apply congrArg (Q (t+1))
  induction t with
  | zero =>
    funext i
    fin_cases i
    have e0 : aans Q C u 0 = Fin.elim0 := Subsingleton.elim _ _
    simp [aans_succ, e0, h0]
    rfl
  | succ t ih =>
    rw [aans_succ, ih, aans_succ Q' C' y t, h, ← Fin.cons_snoc_eq_snoc_cons]

theorem qseq_zero (Q : QueryRule E) (C : QueryRule ℝ) (u : E) :
    qseq Q C u 0 = Q 0 Fin.elim0 := by
  rw [qseq]; congr 1

theorem cnt_succ (Q : QueryRule E) (C : QueryRule ℝ) (u : E)
    (m : ℕ) : cnt Q C u (m + 1) = (∑ t ∈ Finset.range m,
      if qseq Q C u (t + 1) = 0 then 0 else 1) + (if Q 0 Fin.elim0 = 0 then 0 else 1) := by
  rw [cnt, Finset.sum_range_succ', qseq_zero]

theorem W_succ (Q : QueryRule E) (C : QueryRule ℝ) (u : E)
    (m : ℕ) : W Q C u (m + 1) = Submodule.span ℝ
      (insert (Q 0 Fin.elim0) (Set.range fun t : Fin m => qseq Q C u (t + 1))) := by
  rw [W]
  congr 1
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Fin.exists_fin_succ, Fin.val_zero,
    Fin.val_succ, qseq_zero]
  exact or_congr eq_comm Iff.rfl

theorem measurable_cons (a : ℝ) (t : ℕ) :
    Measurable (fun b : Fin t → ℝ => (Fin.cons a b : Fin (t + 1) → ℝ)) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact measurable_const
  · simp only [Fin.cons_succ]; exact measurable_pi_apply j

theorem measurable_snoc {X : Type} [MeasurableSpace X] {t : ℕ}
    {f : X → Fin t → ℝ} {g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => (Fin.snoc (f x) (g x) : Fin (t+1) → ℝ)) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact hg
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp hf

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem aans_meas (Q : QueryRule E) (C : QueryRule ℝ)
    (hQ : ∀ t, Measurable (Q t)) (hC : ∀ t, Measurable (C t)) :
    ∀ t, Measurable fun u => aans Q C u t := by
  intro t
  induction t with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ t ih =>
    have hx : Measurable fun u => inner ℝ (Q t (aans Q C u t)) u + C t (aans Q C u t) :=
      (((hQ t).comp ih).inner measurable_id).add ((hC t).comp ih)
    exact measurable_snoc ih hx

theorem qseq_meas (Q : QueryRule E) (C : QueryRule ℝ)
    (hQ : ∀ t, Measurable (Q t)) (hC : ∀ t, Measurable (C t)) (t : ℕ) :
    Measurable fun u => qseq Q C u t := (hQ t).comp (aans_meas Q C hQ hC t)

theorem cnt_meas (Q : QueryRule E) (C : QueryRule ℝ)
    (hQ : ∀ t, Measurable (Q t)) (hC : ∀ t, Measurable (C t)) (m : ℕ) :
    Measurable fun u => cnt Q C u m := by
  unfold cnt
  refine Finset.measurable_sum _ fun t _ => ?_
  exact Measurable.ite ((qseq_meas Q C hQ hC t) (measurableSet_singleton 0))
    measurable_const measurable_const

end runs

section nulls
open Classical

theorem Lb {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hE : 2 ≤ Module.finrank ℝ E) (z : E) (m : ℕ) :
    ∀ (Q : QueryRule E) (C : QueryRule ℝ),
    (volume : Measure E).toSphere {u : Metric.sphere (0 : E) 1 |
      (∀ t : Fin m, inner ℝ (qseq Q C (u : E) t) ((u : E) - z) = 0) ∧
      (u : E) + z ∈ W Q C (u : E) m} = 0 := by
  induction m with
  | zero =>
    intro Q C
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    refine measure_mono_null (fun u hu => ?_) (toSphere_hyperplane hE w hw (inner ℝ w (-z)))
    simp only [Set.mem_ofPred_eq] at hu ⊢
    have h2 := hu.2
    rw [W] at h2
    simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h2
    rw [eq_neg_of_add_eq_zero_left h2]
  | succ m ih =>
    intro Q C
    by_cases hq : Q 0 Fin.elim0 = 0
    · set c0 := C 0 Fin.elim0
      let Q' : QueryRule E := fun t b => Q (t+1) (Fin.cons c0 b)
      let C' : QueryRule ℝ := fun t b => C (t+1) (Fin.cons c0 b)
      refine measure_mono_null (fun u hu => ?_) (ih Q' C')
      have h0 : inner ℝ (Q 0 Fin.elim0) (u : E) + C 0 Fin.elim0 = c0 := by rw [hq]; simp [c0]
      have htr := qseq_transfer Q C (u : E) Q' C' (u : E) c0 h0 (fun t b => rfl)
      simp only [Set.mem_ofPred_eq] at hu ⊢
      obtain ⟨h1, h2⟩ := hu
      refine ⟨fun t => ?_, ?_⟩
      · have := h1 t.succ
        rw [Fin.val_succ, htr] at this
        exact this
      · rw [W_succ, hq, Submodule.span_insert_zero] at h2
        rw [W]
        convert h2 using 3
        funext t
        rw [htr t]
        rfl
    · refine measure_mono_null (fun u hu => ?_)
        (toSphere_hyperplane hE _ hq (inner ℝ (Q 0 Fin.elim0) z))
      simp only [Set.mem_ofPred_eq] at hu ⊢
      have := hu.1 0
      rw [Fin.val_zero, qseq_zero, inner_sub_right] at this
      linarith

theorem La (m : ℕ) : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Q : QueryRule E) (C : QueryRule ℝ),
    (∀ t, Measurable (Q t)) → (∀ t, Measurable (C t)) →
    (volume : Measure E).toSphere {u : Metric.sphere (0 : E) 1 |
      cnt Q C (u : E) m + 1 ≤ Module.finrank ℝ E ∧ (u : E) ∈ W Q C (u : E) m} = 0 := by
  induction m with
  | zero =>
    intro E _ _ _ _ _ Q C _ _
    have : {u : Metric.sphere (0 : E) 1 | cnt Q C (u : E) 0 + 1 ≤ Module.finrank ℝ E ∧
        (u : E) ∈ W Q C (u : E) 0} = ∅ := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h
      rw [W] at h
      simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h
      have := u.2
      rw [mem_sphere_zero_iff_norm, h, norm_zero] at this
      norm_num at this
    rw [this, measure_empty]
  | succ m ih =>
    intro E _ _ _ _ _ Q C hQ hC
    by_cases hq : Q 0 Fin.elim0 = 0
    · set c0 := C 0 Fin.elim0
      let Q' : QueryRule E := fun t b => Q (t+1) (Fin.cons c0 b)
      let C' : QueryRule ℝ := fun t b => C (t+1) (Fin.cons c0 b)
      have hQ' : ∀ t, Measurable (Q' t) := fun t => (hQ (t+1)).comp (measurable_cons c0 t)
      have hC' : ∀ t, Measurable (C' t) := fun t => (hC (t+1)).comp (measurable_cons c0 t)
      refine measure_mono_null (fun u hu => ?_) (ih E Q' C' hQ' hC')
      have h0 : inner ℝ (Q 0 Fin.elim0) (u : E) + C 0 Fin.elim0 = c0 := by rw [hq]; simp [c0]
      have htr := qseq_transfer Q C (u : E) Q' C' (u : E) c0 h0 (fun t b => rfl)
      simp only [Set.mem_ofPred_eq] at hu ⊢
      obtain ⟨h1, h2⟩ := hu
      have hcnt : cnt Q C (u : E) (m+1) = cnt Q' C' (u : E) m := by
        rw [cnt_succ, if_pos hq, add_zero, cnt]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [htr t]
        rfl
      have hW : W Q C (u : E) (m+1) = W Q' C' (u : E) m := by
        rw [W_succ, hq, Submodule.span_insert_zero, W]
        congr 2
        funext t
        rw [htr t]
        rfl
      rw [← hcnt, ← hW]
      exact ⟨h1, h2⟩
    · set q0 := Q 0 Fin.elim0 with hq0_def
      set c0 := C 0 Fin.elim0
      have hq0 : 0 < ‖q0‖ := norm_pos_iff.mpr hq
      set e : E := ‖q0‖⁻¹ • q0 with he_def
      have he : ‖e‖ = 1 := by
        rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hq0.ne']
      have hq0e : q0 = ‖q0‖ • e := by
        rw [he_def, smul_smul, mul_inv_cancel₀ hq0.ne', one_smul]
      have hq0mem : q0 ∈ (ℝ ∙ e) := Submodule.mem_span_singleton.mpr ⟨‖q0‖, hq0e.symm⟩
      have hq0e' : inner ℝ q0 e = ‖q0‖ := by
        rw [he_def, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      clear_value e
      by_cases hd : 2 ≤ Module.finrank ℝ E
      swap
      · have : {u : Metric.sphere (0 : E) 1 | cnt Q C (u : E) (m+1) + 1 ≤ Module.finrank ℝ E ∧
            (u : E) ∈ W Q C (u : E) (m+1)} = ∅ := by
          ext u
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro h _
          rw [cnt_succ, if_neg hq] at h
          omega
        rw [this, measure_empty]
      let T : Set E := {x | cnt Q C x (m+1) + 1 ≤ Module.finrank ℝ E ∧ x ∈ W Q C x (m+1)}
      have hT : MeasurableSet T := by
        refine MeasurableSet.inter ?_ ?_
        · exact (cnt_meas Q C hQ hC (m+1)) (MeasurableSet.of_discrete
            (s := {k : ℕ | k + 1 ≤ Module.finrank ℝ E}))
        · exact measurableSet_mem_span (g := fun x (t : Fin (m+1)) => qseq Q C x t)
            (measurable_pi_lambda _ fun t => qseq_meas Q C hQ hC t) measurable_id
      refine toSphere_null_of_slices hd e he T hT ?_
      intro s hs
      set K : Submodule ℝ E := (ℝ ∙ e)ᗮ with hK
      set r := Real.sqrt (1 - s ^ 2) with hr_def
      have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith [hs.1, hs.2])
      set a0 := s * ‖q0‖ + c0
      let Q' : QueryRule K := fun t b =>
        r • K.orthogonalProjectionOnto (Q (t+1) (Fin.cons a0 b))
      let C' : QueryRule ℝ := fun t b =>
        s * inner ℝ (Q (t+1) (Fin.cons a0 b)) e + C (t+1) (Fin.cons a0 b)
      have hQ' : ∀ t, Measurable (Q' t) := fun t =>
        ((K.orthogonalProjectionOnto.continuous.measurable.comp
          ((hQ (t+1)).comp (measurable_cons a0 t))).const_smul r)
      have hC' : ∀ t, Measurable (C' t) := fun t =>
        ((((hQ (t+1)).comp (measurable_cons a0 t)).inner measurable_const).const_mul s).add
          ((hC (t+1)).comp (measurable_cons a0 t))
      refine measure_mono_null (fun y hy => ?_) (ih K Q' C' hQ' hC')
      set u : E := s • e + r • ((y : K) : E) with hu_def
      have hyK : ((y : K) : E) ∈ K := (y : K).2
      have hq0y : inner ℝ q0 ((y : K) : E) = 0 :=
        Submodule.inner_right_of_mem_orthogonal hq0mem hyK
      have h0 : inner ℝ (Q 0 Fin.elim0) u + C 0 Fin.elim0 = a0 := by
        rw [← hq0_def, hu_def, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          hq0e', hq0y]
        ring
      have hh : ∀ t b, inner ℝ (Q (t+1) (Fin.cons a0 b)) u + C (t+1) (Fin.cons a0 b) =
          inner ℝ (Q' t b) (y : K) + C' t b := by
        intro t b
        simp only [hu_def, Q', C', inner_add_right, real_inner_smul_right, real_inner_smul_left,
          Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
        ring
      have htr := qseq_transfer Q C u Q' C' (y : K) a0 h0 hh
      simp only [T, Set.mem_ofPred_eq] at hy ⊢
      obtain ⟨h1, h2⟩ := hy
      rw [← hu_def] at h1 h2
      have hdK : Module.finrank ℝ K + 1 = Module.finrank ℝ E := by
        have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
        rw [← hK] at this
        rw [finrank_span_singleton (by rw [← norm_ne_zero_iff, he]; norm_num)] at this
        omega
      refine ⟨?_, ?_⟩
      · rw [cnt_succ, if_neg hq] at h1
        have : cnt Q' C' (y : K) m ≤ ∑ t ∈ Finset.range m,
            if qseq Q C u (t+1) = 0 then 0 else 1 := by
          unfold cnt
          refine Finset.sum_le_sum fun t _ => ?_
          rw [htr t]
          by_cases h : Q (t+1) (Fin.cons a0 (aans Q' C' (y : K) t)) = 0
          · have h' : qseq Q' C' (y : K) t = 0 := by
              simp only [qseq, Q', h, map_zero, smul_zero]
            rw [if_pos h', if_pos h]
          · rw [if_neg h]
            split_ifs <;> omega
        omega
      · rw [W_succ] at h2
        have hPe : K.orthogonalProjectionOnto e = 0 :=
          Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
            (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self e))
        have hPu : K.orthogonalProjectionOnto u = r • (y : K) := by
          rw [hu_def, map_add, map_smul, map_smul, hPe,
            Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, smul_zero, zero_add]
        have hmap := Submodule.mem_map_of_mem (f := (K.orthogonalProjectionOnto : E →ₗ[ℝ] K)) h2
        rw [Submodule.map_span] at hmap
        have hsub : (K.orthogonalProjectionOnto : E →ₗ[ℝ] K) '' (insert q0
            (Set.range fun t : Fin m => qseq Q C u (t+1))) ⊆ W Q' C' (y : K) m := by
          rintro _ ⟨x, hx, rfl⟩
          rcases hx with rfl | ⟨t, rfl⟩
          · have : K.orthogonalProjectionOnto q0 = 0 :=
              Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
                (Submodule.le_orthogonal_orthogonal _ hq0mem)
            show K.orthogonalProjectionOnto q0 ∈ _
            rw [this]
            exact zero_mem _
          · show K.orthogonalProjectionOnto (qseq Q C u (t+1)) ∈ W Q' C' (y : K) m
            rw [htr t]
            have : K.orthogonalProjectionOnto (Q (t+1) (Fin.cons a0 (aans Q' C' (y : K) t))) =
                r⁻¹ • qseq Q' C' (y : K) t := by
              simp only [qseq, Q', smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
            rw [this]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
        have h3 := Submodule.span_le.mpr hsub hmap
        change K.orthogonalProjectionOnto u ∈ _ at h3
        rw [hPu] at h3
        have h4 := Submodule.smul_mem _ r⁻¹ h3
        rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at h4

end nulls

end MK332

namespace MK332
open MeasureTheory Set OMA.S_mo_332991_c2
open Classical

section asm
variable {n d : ℕ}

theorem answers_succ (s : Strategy n d) (v : Fin n → Vec d) (t : ℕ) :
    answers s v (t+1) = Fin.snoc (answers s v t)
      (inner ℝ (s t (answers s v t)).2 (v (s t (answers s v t)).1)) := rfl

theorem answers_apply (s : Strategy n d) (v : Fin n → Vec d) :
    ∀ (m t : ℕ) (h : t < m), answers s v m ⟨t, h⟩ =
      inner ℝ (s t (answers s v t)).2 (v (s t (answers s v t)).1)
  | 0, t, h => absurd h (Nat.not_lt_zero _)
  | m+1, t, h => by
    rw [answers_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
    · have : (⟨t, h⟩ : Fin (m+1)) = Fin.castSucc ⟨t, h'⟩ := rfl
      rw [this, Fin.snoc_castSucc, answers_apply s v m t h']
    · have : (⟨t, h⟩ : Fin (t+1)) = Fin.last t := rfl
      rw [this, Fin.snoc_last]

noncomputable def idx (s : Strategy n d) (v : Fin n → Vec d) (t : ℕ) : Fin n :=
  (s t (answers s v t)).1
noncomputable def qv (s : Strategy n d) (v : Fin n → Vec d) (t : ℕ) : Vec d :=
  (s t (answers s v t)).2
noncomputable def qi (s : Strategy n d) (v : Fin n → Vec d) (i : Fin n) (t : ℕ) : Vec d :=
  if idx s v t = i then qv s v t else 0
noncomputable def kc (s : Strategy n d) (v : Fin n → Vec d) (i : Fin n) (m : ℕ) : ℕ :=
  ∑ t ∈ Finset.range m, if idx s v t = i then 1 else 0
noncomputable def Wi (s : Strategy n d) (v : Fin n → Vec d) (i : Fin n) (m : ℕ) :
    Submodule ℝ (Vec d) :=
  Submodule.span ℝ (Set.range fun t : Fin m => qi s v i t)

noncomputable def RQ (s : Strategy n d) (i : Fin n) : QueryRule (Vec d) :=
  fun t b => if (s t b).1 = i then (s t b).2 else 0
noncomputable def RC (s : Strategy n d) (v : Fin n → Vec d) (i : Fin n) :
    QueryRule ℝ :=
  fun t b => if (s t b).1 = i then 0 else inner ℝ (s t b).2 (v (s t b).1)

theorem answers_update (s : Strategy n d) (v : Fin n → Vec d) (i : Fin n) (x : Vec d) :
    ∀ t, answers s (Function.update v i x) t = aans (RQ s i) (RC s v i) x t
  | 0 => Subsingleton.elim _ _
  | t+1 => by
    rw [answers_succ, aans_succ, answers_update s v i x t]
    congr 1
    simp only [RQ, RC]
    split_ifs with h
    · rw [h, Function.update_self]; simp
    · rw [Function.update_of_ne h]; simp

theorem qseq_update (s : Strategy n d) (v : Fin n → Vec d) (i : Fin n) (x : Vec d) (t : ℕ) :
    qseq (RQ s i) (RC s v i) x t = qi s (Function.update v i x) i t := by
  rw [qi, idx, qv, answers_update]
  rfl

theorem cnt_le_kc (s : Strategy n d) (v : Fin n → Vec d) (i : Fin n) (x : Vec d) (m : ℕ) :
    cnt (RQ s i) (RC s v i) x m ≤ kc s (Function.update v i x) i m := by
  unfold cnt kc
  refine Finset.sum_le_sum fun t _ => ?_
  rw [qseq_update, qi]
  split_ifs <;> simp_all

theorem W_update (s : Strategy n d) (v : Fin n → Vec d) (i : Fin n) (x : Vec d) (m : ℕ) :
    W (RQ s i) (RC s v i) x m = Wi s (Function.update v i x) i m := by
  rw [W, Wi]
  congr 2
  funext t
  rw [qseq_update]

theorem kc_sum (s : Strategy n d) (v : Fin n → Vec d) (m : ℕ) :
    ∑ i, kc s v i m = m := by
  unfold kc
  rw [Finset.sum_comm]
  simp

theorem exists_few (s : Strategy n d) (v : Fin n → Vec d) (m : ℕ) (hm : m < n * d) :
    ∃ i, kc s v i m + 1 ≤ d := by
  by_contra h
  push Not at h
  have : ∑ _i : Fin n, d ≤ ∑ i, kc s v i m := Finset.sum_le_sum fun i _ => by
    have := h i; omega
  rw [kc_sum] at this
  simp at this
  omega

theorem inner_reflection_of_mem (K : Submodule ℝ (Vec d)) {q : Vec d} (hq : q ∈ K)
    (x : Vec d) : inner ℝ q (K.reflection x) = inner ℝ q x := by
  conv_lhs => rw [← K.reflection_mem_subspace_eq_self hq]
  exact LinearIsometryEquiv.inner_map_map _ _ _

theorem not_detSet (s : Strategy n d) (m : ℕ) (v : Fin n → Vec d) (hv : IsConfig v)
    (i : Fin n) (ha : v i ∉ Wi s v i m)
    (hb : ∀ j, i ≠ j → ¬ ((∀ t : Fin m, inner ℝ (qi s v i t) (v i - v j) = 0) ∧
      v i + v j ∈ Wi s v i m)) :
    ¬ DeterminesSet s m v := by
  set K := Wi s v i m with hK
  set x' := K.reflection (v i) with hx'
  set v' := Function.update v i x' with hv'
  have hqK : ∀ t : Fin m, qi s v i t ∈ K := fun t => Submodule.subset_span ⟨t, rfl⟩
  have hans : ∀ t, t ≤ m → answers s v' t = answers s v t := by
    intro t
    induction t with
    | zero => intro _; exact Subsingleton.elim _ _
    | succ t ih =>
      intro ht
      rw [answers_succ, answers_succ, ih (by omega)]
      congr 1
      by_cases h : (s t (answers s v t)).1 = i
      · rw [h, hv', Function.update_self, hx']
        have := hqK ⟨t, by omega⟩
        simp only [qi, idx, qv, h, if_true] at this
        rw [inner_reflection_of_mem K this]
      · rw [hv', Function.update_of_ne h]
  have hx'ne : ∀ j, x' ≠ v j := by
    intro j hj
    by_cases hij : i = j
    · subst hij
      exact ha ((K.reflection_eq_self_iff (v i)).mp hj)
    · apply hb j hij
      -- Every earlier query is fixed, and the sum of the two vectors is fixed as well.
      rw [← hj, hx']
      refine ⟨fun t => ?_, (K.reflection_eq_self_iff _).mp ?_⟩
      · rw [inner_sub_right, inner_reflection_of_mem K (hqK t), sub_self]
      · rw [map_add, K.reflection_reflection, add_comm]
  have hcfg : IsConfig v' := by
    refine ⟨fun j => ?_, fun a b hab => ?_⟩
    · by_cases hj : j = i
      · subst hj; rw [hv', Function.update_self, hx', LinearIsometryEquiv.norm_map]; exact hv.1 _
      · rw [hv', Function.update_of_ne hj]; exact hv.1 j
    · by_cases ha' : a = i <;> by_cases hb' : b = i
      · rw [ha', hb']
      · subst ha'
        rw [hv', Function.update_self, Function.update_of_ne hb'] at hab
        exact absurd hab (hx'ne b)
      · subst hb'
        rw [hv', Function.update_self, Function.update_of_ne ha'] at hab
        exact absurd hab.symm (hx'ne a)
      · rw [hv', Function.update_of_ne ha', Function.update_of_ne hb'] at hab
        exact hv.2 hab
  intro hdet
  have hr := hdet v' hcfg (hans m le_rfl)
  have : x' ∈ Set.range v' := ⟨i, by rw [hv', Function.update_self]⟩
  rw [hr] at this
  obtain ⟨j, hj⟩ := this
  exact hx'ne j hj.symm

end asm

end MK332

namespace MK332
open MeasureTheory Set OMA.S_mo_332991_c2
open Classical

theorem pi_null_of_sections {X : Type} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]
    {n : ℕ} (i : Fin n) (S : Set (Fin n → X)) (hS : MeasurableSet S)
    (h : ∀ v : Fin n → X, ν {x | Function.update v i x ∈ S} = 0) :
    Measure.pi (fun _ : Fin n => ν) S = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rcases isEmpty_or_nonempty X with hX | ⟨⟨x0⟩⟩
    · have : S ⊆ ∅ := fun v _ => (IsEmpty.false (v i)).elim
      exact measure_mono_null this measure_empty
    set f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) i
    have hT : MeasurableSet (f.symm ⁻¹' S) := f.symm.measurable hS
    have e1 := hmp.measure_preimage_equiv (f.symm ⁻¹' S)
    have e2 : f ⁻¹' (f.symm ⁻¹' S) = S := by ext v; simp
    rw [e2] at e1
    rw [e1, ← Measure.prod_swap, Measure.map_apply measurable_swap hT,
      Measure.measure_prod_null (measurable_swap hT)]
    refine Filter.Eventually.of_forall fun w => ?_
    have := h (Fin.insertNth i x0 w)
    simp only [Fin.update_insertNth] at this
    exact this

variable {n d : ℕ}

theorem eval_meas {α : Type} [MeasurableSpace α] {f : α → Fin n} (hf : Measurable f)
    {g : α → Fin n → Vec d} (hg : Measurable g) : Measurable fun a => g a (f a) := by
  have h1 : Measurable fun p : (Fin n → Vec d) × Fin n => p.1 p.2 :=
    measurable_from_prod_countable_left fun y => measurable_pi_apply y
  exact h1.comp (hg.prodMk hf)

theorem answers_meas (s : Strategy n d) (hs : ∀ t, Measurable (s t)) :
    ∀ t, Measurable fun v : Fin n → Vec d => answers s v t := by
  intro t
  induction t with
  | zero => exact measurable_of_subsingleton_codomain _
  | succ t ih =>
    have h1 : Measurable fun v : Fin n → Vec d => s t (answers s v t) := (hs t).comp ih
    have hx : Measurable fun v : Fin n → Vec d =>
        inner ℝ (s t (answers s v t)).2 (v (s t (answers s v t)).1) :=
      (measurable_snd.comp h1).inner (eval_meas (measurable_fst.comp h1) measurable_id)
    exact measurable_snoc ih hx

theorem qi_meas (s : Strategy n d) (hs : ∀ t, Measurable (s t)) (i : Fin n) (t : ℕ) :
    Measurable fun v : Fin n → Vec d => qi s v i t := by
  have h1 : Measurable fun v : Fin n → Vec d => s t (answers s v t) :=
    (hs t).comp (answers_meas s hs t)
  unfold qi idx qv
  exact Measurable.ite ((measurable_fst.comp h1) (measurableSet_singleton i))
    (measurable_snd.comp h1) measurable_const

theorem kc_meas (s : Strategy n d) (hs : ∀ t, Measurable (s t)) (i : Fin n) (m : ℕ) :
    Measurable fun v : Fin n → Vec d => kc s v i m := by
  have h1 : ∀ t, Measurable fun v : Fin n → Vec d => s t (answers s v t) :=
    fun t => (hs t).comp (answers_meas s hs t)
  unfold kc idx
  exact Finset.measurable_sum _ fun t _ => Measurable.ite
    ((measurable_fst.comp (h1 t)) (measurableSet_singleton i)) measurable_const measurable_const

theorem RQ_meas (s : Strategy n d) (hs : ∀ t, Measurable (s t)) (i : Fin n) (t : ℕ) :
    Measurable (RQ s i t) :=
  Measurable.ite ((measurable_fst.comp (hs t)) (measurableSet_singleton i))
    (measurable_snd.comp (hs t)) measurable_const

theorem RC_meas (s : Strategy n d) (hs : ∀ t, Measurable (s t)) (v : Fin n → Vec d)
    (i : Fin n) (t : ℕ) : Measurable (RC s v i t) :=
  Measurable.ite ((measurable_fst.comp (hs t)) (measurableSet_singleton i)) measurable_const
    ((measurable_snd.comp (hs t)).inner
      ((measurable_from_top (f := v)).comp (measurable_fst.comp (hs t))))

theorem sphere_apply (S : Set (Vec d)) (hS : MeasurableSet S) :
    sphereMeasure d S = (volume : Measure (Vec d)).toSphere (Subtype.val ⁻¹' S) := by
  rw [sphereMeasure, Measure.map_apply measurable_subtype_coe hS]

theorem sphere_point (hd : 2 ≤ d) (z : Vec d) : sphereMeasure d {z} = 0 := by
  rw [sphere_apply _ (measurableSet_singleton z)]
  have hE : 2 ≤ Module.finrank ℝ (Vec d) := by rw [finrank_euclideanSpace_fin]; exact hd
  have : Nontrivial (Vec d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨w, hw⟩ := exists_ne (0 : Vec d)
  refine measure_mono_null (fun u hu => ?_) (toSphere_hyperplane hE w hw (inner ℝ w z))
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hu
  show inner ℝ w (u : Vec d) = inner ℝ w z
  rw [hu]

theorem part2 (hd : 2 ≤ d) (m : ℕ) (hm : m < n * d) (s : Strategy n d)
    (hs : ∀ t, Measurable (s t)) :
    ∀ᵐ v ∂configMeasure n d, ¬ DeterminesSet s m v := by
  have hE : 2 ≤ Module.finrank ℝ (Vec d) := by rw [finrank_euclideanSpace_fin]; exact hd
  have : IsFiniteMeasure (sphereMeasure d) := by rw [sphereMeasure]; infer_instance
  let B0 : Set (Fin n → Vec d) := ⋃ i, (fun v => v i) ⁻¹' {x | ‖x‖ ≠ 1}
  let A : Fin n → Set (Fin n → Vec d) := fun i =>
    {v | kc s v i m + 1 ≤ d ∧ v i ∈ Wi s v i m}
  let B : Fin n → Fin n → Set (Fin n → Vec d) := fun i j =>
    {v | i ≠ j ∧ (∀ t : Fin m, inner ℝ (qi s v i t) (v i - v j) = 0) ∧ v i + v j ∈ Wi s v i m}
  let I : Fin n → Fin n → Set (Fin n → Vec d) := fun i j => {v | i ≠ j ∧ v i = v j}
  have hspan : ∀ (i : Fin n) (h : (Fin n → Vec d) → Vec d), Measurable h →
      MeasurableSet {v | h v ∈ Wi s v i m} := fun i h hh =>
    measurableSet_mem_span (g := fun v (t : Fin m) => qi s v i t)
      (measurable_pi_lambda _ fun t => qi_meas s hs i t) hh
  have hB0 : configMeasure n d B0 = 0 := by
    refine measure_iUnion_null fun i => ?_
    refine Measure.pi_eval_preimage_null _ ?_
    rw [sphere_apply {x : Vec d | ‖x‖ ≠ 1} (measurableSet_eq_fun measurable_norm measurable_const).compl]
    have : (Subtype.val ⁻¹' {x : Vec d | ‖x‖ ≠ 1} : Set (Metric.sphere (0 : Vec d) 1)) = ∅ := by
      ext u; simp
    rw [this, measure_empty]
  have hA : ∀ i, configMeasure n d (A i) = 0 := by
    intro i
    have hAm : MeasurableSet (A i) :=
      ((kc_meas s hs i m) (MeasurableSet.of_discrete
        (s := {k : ℕ | k + 1 ≤ d}))).inter (hspan i _ (measurable_pi_apply i))
    refine pi_null_of_sections _ i _ hAm (fun v => ?_)
    rw [sphere_apply {x | Function.update v i x ∈ A i} ((measurable_update v) hAm)]
    refine measure_mono_null (fun u hu => ?_)
      (La m (Vec d) (RQ s i) (RC s v i) (RQ_meas s hs i) (RC_meas s hs v i))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A, Function.update_self] at hu ⊢
    rw [W_update, finrank_euclideanSpace_fin]
    exact ⟨le_trans (Nat.add_le_add_right (cnt_le_kc s v i u m) 1) hu.1, hu.2⟩
  have hBm : ∀ i j, MeasurableSet (B i j) := by
    intro i j
    have : B i j = {v | i ≠ j} ∩ ((⋂ t : Fin m, {v | inner ℝ (qi s v i t) (v i - v j) = 0}) ∩
        {v | v i + v j ∈ Wi s v i m}) := by
      ext v; simp [B]
    rw [this]
    refine (MeasurableSet.const _).inter (MeasurableSet.inter ?_ ?_)
    · exact MeasurableSet.iInter fun t => measurableSet_eq_fun
        ((qi_meas s hs i t).inner ((measurable_pi_apply i).sub (measurable_pi_apply j)))
        measurable_const
    · exact hspan i _ ((measurable_pi_apply i).add (measurable_pi_apply j))
  have hB : ∀ i j, configMeasure n d (B i j) = 0 := by
    intro i j
    refine pi_null_of_sections _ i _ (hBm i j) (fun v => ?_)
    rw [sphere_apply {x | Function.update v i x ∈ B i j} ((measurable_update v) (hBm i j))]
    refine measure_mono_null (fun u hu => ?_) (Lb hE (v j) m (RQ s i) (RC s v i))
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, Function.update_self] at hu ⊢
    obtain ⟨hij, h1, h2⟩ := hu
    rw [Function.update_of_ne (Ne.symm hij)] at h1 h2
    refine ⟨fun t => ?_, ?_⟩
    · rw [qseq_update]; exact h1 t
    · rw [W_update]; exact h2
  have hI : ∀ i j, configMeasure n d (I i j) = 0 := by
    intro i j
    by_cases hij : i = j
    · have : I i j = ∅ := by ext v; simp [I, hij]
      rw [this, measure_empty]
    have hIm : MeasurableSet (I i j) := (MeasurableSet.const _).inter
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j))
    refine pi_null_of_sections _ i _ hIm (fun v => ?_)
    refine measure_mono_null (fun x hx => ?_) (sphere_point hd (v j))
    simp only [Set.mem_ofPred_eq, I, Function.update_self,
      Function.update_of_ne (Ne.symm hij)] at hx
    exact hx.2
  have hbad : configMeasure n d (B0 ∪ (⋃ i, A i) ∪ (⋃ i, ⋃ j, B i j) ∪ (⋃ i, ⋃ j, I i j)) = 0 :=
    measure_union_null (measure_union_null (measure_union_null hB0
      (measure_iUnion_null hA)) (measure_iUnion_null fun i => measure_iUnion_null (hB i)))
      (measure_iUnion_null fun i => measure_iUnion_null (hI i))
  rw [ae_iff]
  refine measure_mono_null (fun v hv => ?_) hbad
  simp only [Set.mem_ofPred_eq, not_not] at hv
  by_contra hvb
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hvb
  obtain ⟨⟨⟨h0, hAv⟩, hBv⟩, hIv⟩ := hvb
  have hcfg : IsConfig v := by
    refine ⟨fun i => ?_, fun a b hab => ?_⟩
    · by_contra hne
      exact h0 (Set.mem_iUnion.mpr ⟨i, hne⟩)
    · by_contra hne
      exact hIv a b ⟨hne, hab⟩
  obtain ⟨i, hi⟩ := exists_few s v m hm
  refine not_detSet s m v hcfg i (fun hmem => hAv i ⟨hi, hmem⟩)
    (fun j hij hh => hBv i j ⟨hij, hh⟩) hv

end MK332

namespace MK332
open MeasureTheory Set OMA.S_mo_332991_c2
open Classical

noncomputable def cstrat (n d : ℕ) (hn : 1 ≤ n) : Strategy n d := fun t _ =>
  (⟨min (t / d) (n - 1), by omega⟩,
    if h : 0 < d then EuclideanSpace.single (⟨t % d, Nat.mod_lt _ h⟩ : Fin d) (1 : ℝ) else 0)

theorem part1 (n d : ℕ) (hn : 1 ≤ n) :
    ∃ s : Strategy n d, ∀ v, IsConfig v → Determines s (n * d) v := by
  refine ⟨cstrat n d hn, fun v _ v' _ hans => ?_⟩
  funext i
  ext k
  have hd : 0 < d := Fin.pos k
  have ht : i.val * d + k.val < n * d := by nlinarith [i.2, k.2]
  have hdiv : (i.val * d + k.val) / d = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt k.2, zero_add]
  have hmod : (i.val * d + k.val) % d = k.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
  have hq : ∀ b, cstrat n d hn (i.val * d + k.val) b = (i, EuclideanSpace.single k (1 : ℝ)) := by
    intro b
    simp only [cstrat, dif_pos hd]
    congr 1
    · exact Fin.ext (by simp only; rw [hdiv]; omega)
    · congr 1
      exact Fin.ext hmod
  have h1 := congrFun hans ⟨i.val * d + k.val, ht⟩
  rw [answers_apply, answers_apply, hq, hq] at h1
  simpa [EuclideanSpace.inner_single_left] using h1

theorem unit1 (x : Vec 1) (hx : ‖x‖ = 1) : x 0 = 1 ∨ x 0 = -1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs] at hx
  exact (abs_eq zero_le_one).mp hx

theorem ext1 {x y : Vec 1} (h : x 0 = y 0) : x = y := by
  ext i
  fin_cases i
  exact h

theorem opp1 {x y : Vec 1} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) : x 0 = - y 0 := by
  rcases unit1 x hx with h1 | h1 <;> rcases unit1 y hy with h2 | h2
  · exact absurd (ext1 (h1.trans h2.symm)) hxy
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (ext1 (h1.trans h2.symm)) hxy

theorem part3a (n : ℕ) (hn : 1 ≤ n) (hn2 : n ≤ 2) :
    ∃ s : Strategy n 1, ∀ v, IsConfig v → Determines s 1 v := by
  let z : Fin n := ⟨0, by omega⟩
  refine ⟨fun _ _ => (z, EuclideanSpace.single 0 (1 : ℝ)), fun v hv v' hv' hans => ?_⟩
  have h1 := congrFun hans ⟨0, by omega⟩
  rw [answers_apply, answers_apply] at h1
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul] at h1
  funext i
  by_cases hi : i = z
  · subst i; exact ext1 h1
  · apply ext1
    rw [opp1 (hv'.1 i) (hv'.1 z) (hv'.2.ne hi),
        opp1 (hv.1 i) (hv.1 z) (hv.2.ne hi), h1]

theorem part3b (n : ℕ) (hn : 1 ≤ n) (s : Strategy n 1) (v : Fin n → Vec 1)
    (hv : IsConfig v) : ¬ Determines s 0 v := by
  intro h
  have hc : IsConfig fun i => -v i :=
    ⟨fun i => by rw [norm_neg]; exact hv.1 i, fun a b hab => hv.2 (neg_inj.mp hab)⟩
  have := congrFun (h (fun i => -v i) hc (Subsingleton.elim _ _)) ⟨0, by omega⟩
  have h2 : (-v ⟨0, by omega⟩) 0 = v ⟨0, by omega⟩ 0 := by rw [this]
  rw [PiLp.neg_apply] at h2
  rcases unit1 _ (hv.1 ⟨0, by omega⟩) with h3 | h3 <;> rw [h3] at h2 <;> norm_num at h2

theorem part3c (n : ℕ) (hn : 3 ≤ n) (v : Fin n → Vec 1) : ¬ IsConfig v := by
  intro hv
  -- All entries apart from the first must be its opposite.
  let z : Fin n := ⟨0, by omega⟩
  have opp (i : Fin n) (hi : i ≠ z) : v i 0 = -v z 0 :=
    opp1 (hv.1 i) (hv.1 z) (hv.2.ne hi)
  have eq := (opp ⟨1, by omega⟩ (by simp [z, Fin.ext_iff])).trans
    (opp ⟨2, by omega⟩ (by simp [z, Fin.ext_iff])).symm
  exact absurd (congrArg Fin.val (hv.2 (ext1 eq))) (by simp)

end MK332

open MK332 in
theorem OMA.solution : type_of% @OMA.S_mo_332991_c2.main :=
  ⟨part1, fun _ _ hd m hm s hs => part2 hd m hm s hs, part3a, part3b, part3c⟩
