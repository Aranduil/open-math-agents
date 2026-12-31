import OMAStatements.S_mo_264351

open scoped ENNReal Topology
open MeasureTheory ProbabilityTheory

open OMA.S_mo_264351

-- Source: James, https://mathoverflow.net/questions/264351
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0073bb7f4af8d06a9e847b12d984049b02627e65/proofs/mo-264351.lean
private theorem flipSpin (x y z : ℝ) (s : Fin 3 → Bool) :
    (fun i ↦ !(s i)) ≠ s ∧ energy x y z (fun i ↦ !(s i)) = energy x y z s := by
  constructor
  · intro H
    have H0 := congrFun H (0 : Fin 3)
    cases s 0 <;> simp_all
  · have H (b : Bool) : spinValue (!b) = -spinValue b := by cases b <;> norm_num [spinValue]
    simp only [energy, H]
    ring

private theorem energy_catalogue (x y z : ℝ) :
    Finset.univ.image (energy x y z) = energyLevels x y z := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp he
    have H (s : Fin 3 → Bool) (hs : s 0 = true) : energy x y z s ∈ energyLevels x y z := by
      cases h1 : s 1 <;> cases h2 : s 2 <;>
        simp [energyLevels, energy, hs, h1, h2, spinValue]
    cases hs : s 0
    · rw [← (flipSpin x y z s).2]
      exact H _ (by simp [hs])
    · exact H _ hs
  · intro he
    simp only [energyLevels, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl|rfl
    · exact Finset.mem_image.mpr ⟨![true,true,true],Finset.mem_univ _,by simp [energy,spinValue]⟩
    · exact Finset.mem_image.mpr ⟨![true,true,false],Finset.mem_univ _,by simp [energy,spinValue]⟩
    · exact Finset.mem_image.mpr ⟨![true,false,true],Finset.mem_univ _,by simp [energy,spinValue]⟩
    · exact Finset.mem_image.mpr ⟨![true,false,false],Finset.mem_univ _,by simp [energy,spinValue]⟩

private theorem top_two4 (a b c d : ℝ) (hab : b ≤ a) (hc : c ≤ b) (hd : d ≤ b) :
    gap4 a b c d = a-b := by
  unfold gap4 max4
  have hb : second4 a b c d = b := by
    apply le_antisymm
    · simp [second4, min_le_iff, hab, hc, hd]
    · unfold second4
      exact (le_min hab le_rfl).trans (le_max_left _ _)
  rw [max_eq_left (max_le hab (max_le (hc.trans hab) (hd.trans hab))), hb]

private theorem sorted_formula (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    gap a b c = 2*(a+b) ∧ gap a b (-c) = 2*(b-a) := by
  constructor
  · unfold gap
    have hswap (u v w r : ℝ) : gap4 u v w r = gap4 u r v w := by
      simp [gap4, max4, second4, max_assoc, max_comm, max_left_comm, min_comm]
    rw [hswap, top_two4]
    all_goals linarith
  · unfold gap
    have hswap (u v w r : ℝ) : gap4 u v w r = gap4 w v u r := by
      simp [gap4, max4, second4, max_assoc, max_comm, max_left_comm, min_comm]
    rw [hswap, top_two4]
    all_goals linarith

-- At most one score exceeds the runner-up n. Thus 0 = a+b+c+d ≤ m+3n,
-- even when several scores attain the maximum m.
private theorem gap4_bound (a b c d : ℝ) (hs : a+b+c+d = 0) :
    0 ≤ gap4 a b c d ∧ 3 * gap4 a b c d ≤ 4 * max4 a b c d := by
  unfold gap4
  generalize hm : max4 a b c d = m
  generalize hn : second4 a b c d = n
  have htop := hm.le
  simp only [max4, max_le_iff] at htop
  obtain ⟨ha, hb, hc, hd⟩ := htop
  have hnm : n ≤ m := by
    rw [← hn]
    simp [second4, min_le_iff, ha, hb, hc, hd]
  have hpairs := hn.le
  simp only [second4, max_le_iff, min_le_iff] at hpairs
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ := hpairs
  refine ⟨sub_nonneg.mpr hnm, ?_⟩
  by_cases h : a ≤ n
  · by_cases h' : b ≤ n
    · rcases hcd with hcd | hcd <;> linarith
    · linarith [hbc.resolve_left h', hbd.resolve_left h']
  · linarith [hab.resolve_left h, hac.resolve_left h, had.resolve_left h]

private theorem bound_any (x y z : ℝ) :
    gap x y z ^ 2 ≤ (16/3)*(x^2+y^2+z^2) := by
  unfold gap
  obtain ⟨hn, hg⟩ := gap4_bound (x+y+z) (x+(-y)+(-z)) ((-x)+y+(-z)) ((-x)+(-y)+z) (by ring)
  have hm : max4 (x+y+z) (x+(-y)+(-z)) ((-x)+y+(-z)) ((-x)+(-y)+z) ≤ |x|+|y|+|z| := by
    simp only [max4, max_le_iff]
    exact ⟨add_le_add (add_le_add (le_abs_self x) (le_abs_self y)) (le_abs_self z),
      add_le_add (add_le_add (le_abs_self x) (neg_le_abs y)) (neg_le_abs z),
      add_le_add (add_le_add (neg_le_abs x) (le_abs_self y)) (neg_le_abs z),
      add_le_add (add_le_add (neg_le_abs x) (neg_le_abs y)) (le_abs_self z)⟩
  have hs : (|x|+|y|+|z|)^2 ≤ 3*(x^2+y^2+z^2) := by
    linarith only [sq_nonneg (|x|-|y|), sq_nonneg (|y|-|z|), sq_nonneg (|z|-|x|),
      sq_abs x, sq_abs y, sq_abs z]
  have h := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hn)
    (hg.trans (mul_le_mul_of_nonneg_left hm (by norm_num))) 2
  linarith only [h, hs]

private theorem continuous_gap : Continuous (fun q : Coupling ↦ gap q.1 q.2.1 q.2.2) := by
  unfold gap gap4 max4 second4
  fun_prop

private theorem measurable_exponent : Measurable exponent := (continuous_gap.pow 2).measurable

private theorem measurable_squareSum : Measurable squareSum := by
  unfold squareSum
  fun_prop

private theorem measurable_tilt : Measurable squareTilt := by
  unfold squareTilt
  fun_prop

private theorem measurable_accept : Measurable tiltAccept :=
  ((measurable_exponent.sub (measurable_squareSum.const_mul (16/3))).exp).ennreal_ofReal

private theorem exponent_bound (q : Coupling) : exponent q ≤ (16/3)*squareSum q :=
  bound_any q.1 q.2.1 q.2.2

private theorem bounded_proposal (μ : Measure ℝ) [IsProbabilityMeasure μ] (M : ℝ)
    (hM : 0 ≤ M) (hs : ∀ᵐ x ∂μ, |x| ≤ M) :
    (∀ᵐ q ∂(μ.prod (μ.prod μ)), ENNReal.ofReal (Real.exp (-16*M^2)) ≤ boundedAccept M q ∧
      boundedAccept M q ≤ 1) ∧
    (μ.prod (μ.prod μ)).withDensity (boundedAccept M) =
      ENNReal.ofReal (Real.exp (-16*M^2)) • target μ := by
  constructor
  · have hm : MeasurableSet {q : Coupling | |q.1| ≤ M ∧ |q.2.1| ≤ M ∧ |q.2.2| ≤ M} := by
      exact (measurableSet_le measurable_fst.abs measurable_const).inter
        ((measurableSet_le (measurable_fst.comp measurable_snd).abs measurable_const).inter
          (measurableSet_le (measurable_snd.comp measurable_snd).abs measurable_const))
    have hh : ∀ᵐ q ∂(μ.prod (μ.prod μ)), |q.1| ≤ M ∧ |q.2.1| ≤ M ∧ |q.2.2| ≤ M := by
      apply (Measure.ae_prod_iff_ae_ae hm).2
      filter_upwards [hs] with a ha
      exact (Measure.ae_prod_iff_ae_ae ((measurableSet_le measurable_fst.abs measurable_const).inter
        (measurableSet_le measurable_snd.abs measurable_const))).2 (by
        filter_upwards [hs] with b hb
        filter_upwards [hs] with c hc
        exact ⟨hb,hc⟩) |>.mono (fun q h ↦ ⟨ha,h⟩)
    filter_upwards [hh] with q H
    constructor
    · unfold boundedAccept
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by unfold exponent; linarith [sq_nonneg (gap q.1 q.2.1 q.2.2)]))
    · rw [boundedAccept, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one,
        ← Real.exp_zero, Real.exp_le_exp]
      have h := exponent_bound q
      have h1 := pow_le_pow_left₀ (abs_nonneg _) H.1 2
      have h2 := pow_le_pow_left₀ (abs_nonneg _) H.2.1 2
      have h3 := pow_le_pow_left₀ (abs_nonneg _) H.2.2 2
      rw [sq_abs] at h1 h2 h3
      unfold squareSum at h
      linarith
  · unfold target
    rw [← withDensity_smul _ measurable_exponent.exp.ennreal_ofReal]
    congr 1
    funext q
    change ENNReal.ofReal (Real.exp (exponent q - 16*M^2)) =
      ENNReal.ofReal (Real.exp (-16*M^2)) * ENNReal.ofReal (Real.exp (exponent q))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring

private theorem prod_three_density (μ : Measure ℝ) [SFinite μ]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).prod ((μ.withDensity f).prod (μ.withDensity f)) =
      (μ.prod (μ.prod μ)).withDensity (fun q : Coupling ↦ f q.1 * (f q.2.1 * f q.2.2)) := by
  have hh : Measurable (fun z : ℝ×ℝ ↦ f z.1*f z.2) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  rw [prod_withDensity hf hf, prod_withDensity hf hh]

private theorem tilted_product (μ : Measure ℝ) [IsProbabilityMeasure μ] [IsFiniteMeasure (tilted μ)] :
    (∀ q, tiltAccept q ≤ 1) ∧
    ((tilted μ).prod ((tilted μ).prod (tilted μ))).withDensity tiltAccept = target μ := by
  constructor
  · intro q
    rw [tiltAccept, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one,
      ← Real.exp_zero, Real.exp_le_exp, sub_nonpos]
    exact exponent_bound q
  · have hm : Measurable (fun z : Coupling ↦ squareTilt z.1 * (squareTilt z.2.1 * squareTilt z.2.2)) := by
      exact (measurable_tilt.comp measurable_fst).mul
        ((measurable_tilt.comp (measurable_fst.comp measurable_snd)).mul
          (measurable_tilt.comp (measurable_snd.comp measurable_snd)))
    unfold tilted
    rw [prod_three_density μ squareTilt measurable_tilt,
      ← withDensity_mul _ hm measurable_accept]
    unfold target
    congr 1
    funext q
    simp only [Pi.mul_apply, squareTilt, tiltAccept]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2
    unfold squareSum
    ring

private theorem positive_lower (x y z t : ℝ) (ht : 0 ≤ t) (hx : t ≤ x) (hy : t ≤ y) (hz : t ≤ z) :
    4*t ≤ gap x y z := by
  let a := x+y+z
  let b := x+(-y)+(-z)
  let c := (-x)+y+(-z)
  let d := (-x)+(-y)+z
  have h1 : b ≤ a-4*t := by dsimp [a,b]; linarith
  have h2 : c ≤ a-4*t := by dsimp [a,c]; linarith
  have h3 : d ≤ a-4*t := by dsimp [a,d]; linarith
  have hm : max4 a b c d = a := by
    unfold max4
    exact max_eq_left (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have he : second4 a b c d ≤ a-4*t := by
    simp only [second4, max_le_iff, min_le_iff]
    exact ⟨Or.inr h1,Or.inr h2,Or.inr h3,Or.inl h1,Or.inl h1,Or.inl h2⟩
  change 4*t ≤ gap4 a b c d
  rw [gap4, hm]
  linarith

private theorem gaussian_divergence : target (gaussianReal 0 1) Set.univ = ⊤ := by
  let c : ℝ := (Real.sqrt (2*Real.pi))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let G : Coupling → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (c^3 * Real.exp (exponent q - squareSum q/2))
  have hG : Measurable G := by
    apply Measurable.ennreal_ofReal
    exact (measurable_exponent.sub (measurable_squareSum.div_const 2)).exp.const_mul _
  have hEq : target (gaussianReal 0 1) =
      ((volume : Measure ℝ).prod (volume.prod volume)).withDensity G := by
    let d := gaussianPDF 0 1
    have hd : Measurable d := (measurable_gaussianPDFReal _ _).ennreal_ofReal
    rw [target, gaussianReal_of_var_ne_zero _ (by norm_num : (1:NNReal) ≠ 0),
      prod_three_density volume (gaussianPDF 0 1) hd]
    have H : Measurable (fun z : Coupling ↦ d z.1 * (d z.2.1*d z.2.2)) :=
      (hd.comp measurable_fst).mul ((hd.comp (measurable_fst.comp measurable_snd)).mul
        (hd.comp (measurable_snd.comp measurable_snd)))
    rw [← withDensity_mul _ H measurable_exponent.exp.ennreal_ofReal]
    congr 1
    funext q
    change gaussianPDF 0 1 q.1 * (gaussianPDF 0 1 q.2.1 * gaussianPDF 0 1 q.2.2) *
      ENNReal.ofReal (Real.exp (exponent q)) = G q
    simp only [G, gaussianPDF, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change (c * Real.exp (-q.1^2 / 2)) * ((c * Real.exp (-q.2.1^2 / 2)) *
      (c * Real.exp (-q.2.2^2 / 2))) * Real.exp (exponent q) = _
    calc
      _ = c^3 * (Real.exp (-q.1^2 / 2) * (Real.exp (-q.2.1^2 / 2) *
          (Real.exp (-q.2.2^2 / 2) * Real.exp (exponent q)))) := by ring
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        unfold squareSum
        ring
  rw [hEq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_prod _ hG.aemeasurable]
  have H (x : ℝ) (hx : 1 < x) :
      ENNReal.ofReal (c^3) ≤ ∫⁻ y : ℝ×ℝ, G (x,y) ∂(volume.prod volume) := by
    let S := Set.Ioc x (x+1) ×ˢ Set.Ioc x (x+1)
    have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
    calc
      _ = ∫⁻ _ in S, ENNReal.ofReal (c^3) ∂(volume.prod volume) := by
        simp [S, Measure.prod_prod, Real.volume_Ioc]
      _ ≤ ∫⁻ y in S, G (x,y) ∂(volume.prod volume) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS] with yz hyz
        rcases hyz with ⟨hy,hz⟩
        have hGap := positive_lower x yz.1 yz.2 x (by linarith) le_rfl hy.1.le hz.1.le
        have hE := pow_le_pow_left₀ (show 0 ≤ 4*x by positivity) hGap 2
        have hY := pow_le_pow_left₀ (show 0 ≤ yz.1 by linarith [hy.1]) hy.2 2
        have hZ := pow_le_pow_left₀ (show 0 ≤ yz.2 by linarith [hz.1]) hz.2 2
        have hn : 0 ≤ exponent (x,yz) - squareSum (x,yz)/2 := by
          unfold exponent squareSum
          dsimp
          nlinarith [sq_nonneg (x-1)]
        exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hn))
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hInf : (∫⁻ _ in Set.Ioi (1:ℝ), ENNReal.ofReal (c^3)) = ⊤ := by
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioi]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity : 0 < c^3)).ne' 
  apply top_unique
  rw [← hInf]
  exact (lintegral_mono_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using H x hx)).trans
    (setLIntegral_le_lintegral _ _)

theorem OMA.solution : type_of% @OMA.S_mo_264351.main := by
  exact ⟨flipSpin, energy_catalogue, sorted_formula, exponent_bound, bounded_proposal, tilted_product, gaussian_divergence⟩
