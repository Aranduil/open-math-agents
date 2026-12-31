import OMAStatements.S_mo_475124_c2

namespace OMA.P_mo_475124_c2
open MeasureTheory ProbabilityTheory ComplexConjugate

noncomputable abbrev V (v : ℂ) : ℂ := v / conj v

noncomputable def J : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

lemma V_int {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℂ)
    (hf : Measurable f) (k : ℕ) : Integrable (fun x => V (f x) ^ k) μ := by
  refine .of_bound (C := 1) (Measurable.aestronglyMeasurable (by unfold V; fun_prop))
    (.of_forall fun x => ?_)
  rw [norm_pow, V, norm_div, Complex.norm_conj]
  exact pow_le_one₀ (by positivity) (div_self_le_one _)

lemma V_rot (α : ℝ) (β z : ℂ) (hz : z ≠ 0) (θ : ℝ) :
    V (α * (Circle.exp (θ / 2) * z) + β * conj (Circle.exp (θ / 2) * z))
      = (α * (z / conj z) * circleMap 0 1 θ + β) / (α + conj β * (z / conj z) * circleMap 0 1 θ) := by
  have hz' : conj z ≠ 0 := by simpa using hz
  have ht := div_mul_cancel₀ z hz'
  have hs : (Circle.exp (θ / 2) : ℂ) * conj (Circle.exp (θ / 2) : ℂ) = 1 := by
    rw [Complex.mul_conj', Circle.norm_coe]; simp
  have hw : circleMap 0 1 θ = (Circle.exp (θ / 2) : ℂ) ^ 2 := by
    simp [circleMap_zero, sq, ← Complex.exp_add]; ring_nf
  rw [hw, V, ← mul_div_mul_right (_ + β) _ (mul_ne_zero (right_ne_zero_of_mul_eq_one hs) hz')]
  generalize z / conj z = t at *
  generalize (Circle.exp (θ / 2) : ℂ) = s at *
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  congr 1 <;> grind

lemma avg (α : ℝ) (β ζ : ℂ) (hζ : ‖ζ‖ = 1) (h : ‖β‖ ≤ α) (hα : 0 < α) (k : ℕ) :
    Real.circleAverage (fun w => ((α * ζ * w + β) / (α + conj β * ζ * w)) ^ k) 0 1 = (β / α) ^ k := by
  rcases h.lt_or_eq with h | h
  · have hd : DiffContOnCl ℂ (fun w => ((α * ζ * w + β) / (α + conj β * ζ * w)) ^ k)
        (Metric.ball 0 |1|) := by
      refine DifferentiableOn.diffContOnCl fun w hw => DifferentiableAt.differentiableWithinAt ?_
      have hw1 : ‖w‖ ≤ 1 := by simpa using Metric.closure_ball_subset_closedBall hw
      have hne : (α + conj β * ζ * w : ℂ) ≠ 0 := fun h0 => by
        have := congrArg norm (eq_neg_of_add_eq_zero_left h0)
        rw [norm_neg, norm_mul, norm_mul, hζ, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg hα.le] at this
        nlinarith [norm_nonneg β]
      fun_prop (disch := assumption)
    rw [hd.circleAverage]
    simp
  · have hc : conj β * ζ ≠ 0 := mul_ne_zero ((map_ne_zero _).2 (norm_pos_iff.1 (h ▸ hα)))
      (ne_zero_of_norm_ne_zero (by simp [hζ]))
    have hb : β * conj β = α ^ 2 := by rw [Complex.mul_conj', h]
    rw [Real.circleAverage, intervalIntegral.integral_congr_ae (g := fun _ => (β / α) ^ k)]
    · exact Real.circleAverage_const _ 0 1
    filter_upwards [((Set.countable_singleton (-α / (conj β * ζ))).preimage_circleMap 0
      one_ne_zero).ae_notMem _] with θ hθ _
    have hw : (α + conj β * ζ * circleMap 0 1 θ : ℂ) ≠ 0 := fun h0 =>
      hθ ((eq_div_iff hc).2 (by linear_combination h0))
    congr 1
    rw [div_eq_div_iff hw (by exact_mod_cast hα.ne')]
    linear_combination (-(ζ * circleMap 0 1 θ)) * hb

lemma ae_ne (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef) (h0 : S ≠ 0) :
    ∀ᵐ x ∂(multivariateGaussian 0 S), x ≠ 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (mt hS.trace_eq_zero_iff.1 h0)
  have := nullSingletonClass_gaussianReal (μ := (0 : EuclideanSpace ℝ (Fin 2)) i)
    (Real.toNNReal_pos.2 (hS.diag_nonneg.lt_of_ne' hi)).ne'
  filter_upwards [(measurePreserving_eval_multivariateGaussian (μ := 0) hS
    (i := i)).quasiMeasurePreserving.ae (Measure.ae_ne _ 0)] with x hx h
  exact hx (by simp [h])

lemma ae_ne' : ∀ᵐ z ∂(stdGaussian ℂ), z ≠ 0 := by
  rw [← stdGaussian_map J, ← multivariateGaussian_zero_one]
  refine J.toHomeomorph.measurableEmbedding.ae_map_iff.2 ?_
  filter_upwards [ae_ne 1 .one one_ne_zero] with x hx
  simpa using hx

lemma key (α : ℝ) (β : ℂ) (h : ‖β‖ ≤ α) (hα : 0 < α) (k : ℕ) :
    ∫ z, V (α * z + β * conj z) ^ k ∂(stdGaussian ℂ) = (β / α) ^ k := by
  set g : ℂ → ℂ := fun z => V (α * z + β * conj z) ^ k with hg
  have hrot (θ : ℝ) :
      ∫ z, g (Circle.exp (θ / 2) * z) ∂(stdGaussian ℂ) = ∫ z, g z ∂(stdGaussian ℂ) := by
    conv_rhs => rw [← stdGaussian_map (rotation (Circle.exp (θ / 2)))]
    rw [integral_map (by fun_prop) (V_int _ _ (by fun_prop) k).1]
    rfl
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := ⟨by simp [Set.uIoc]⟩
  have hint : Integrable (Function.uncurry fun (θ : ℝ) (z : ℂ) => g (Circle.exp (θ / 2) * z))
      ((volume.restrict (Set.uIoc 0 (2 * Real.pi))).prod (stdGaussian ℂ)) :=
    V_int _ _ (by fun_prop) k
  have h2 : ∀ᵐ z ∂(stdGaussian ℂ), (2 * Real.pi)⁻¹ • ∫ θ in (0:ℝ)..(2 * Real.pi),
      g (Circle.exp (θ / 2) * z) = (β / α) ^ k := by
    filter_upwards [ae_ne'] with z hz
    rw [← avg α β (z / conj z) (by simp [hz]) h hα k, Real.circleAverage]
    simp only [hg, V_rot α β z hz]
  calc ∫ z, g z ∂(stdGaussian ℂ) = (2 * Real.pi)⁻¹ • ∫ θ in (0:ℝ)..(2 * Real.pi),
        ∫ z, g (Circle.exp (θ / 2) * z) ∂(stdGaussian ℂ) := by
          simp only [hrot]; exact (Real.circleAverage_const _ 0 1).symm
    _ = _ := by rw [intervalIntegral_integral_swap hint, ← integral_smul, integral_congr_ae h2]; simp

open scoped MatrixOrder in
lemma moment (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef) (h0 : S ≠ 0) :
    ∃ p q r : ℝ, 0 < p + r ∧ 0 ≤ p * r - q ^ 2 ∧ S = !![p, q; q, r] * !![p, q; q, r] ∧
      ∀ k : ℕ, ∫ x, V (J x) ^ k ∂(multivariateGaussian 0 S) =
        (⟨(p - r) / (p + r), 2 * q / (p + r)⟩ : ℂ) ^ k := by
  have hR : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)
  have hRS : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self _ hS.nonneg
  unfold multivariateGaussian
  generalize CFC.sqrt S = R at hR hRS ⊢
  have hsym : R 1 0 = R 0 1 := by simpa using hR.isHermitian.apply 0 1
  obtain ⟨p, q, r, rfl⟩ : ∃ p q r, R = !![p, q; q, r] :=
    ⟨R 0 0, R 0 1, R 1 1, R.eta_fin_two.trans (by rw [hsym])⟩
  have hdet := hR.det_nonneg
  rw [Matrix.det_fin_two_of, ← sq] at hdet
  have hpos := hR.trace_nonneg.lt_of_ne' fun h => h0 (by
    rw [← hRS, hR.trace_eq_zero_iff.1 h, mul_zero])
  rw [Matrix.trace_fin_two_of] at hpos
  refine ⟨p, q, r, hpos, hdet, hRS.symm, fun k => ?_⟩
  have hb : ‖(⟨(p - r) / 2, q⟩ : ℂ)‖ ≤ (p + r) / 2 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by rw [Complex.normSq_mk]; nlinarith⟩
  have e : (⟨(p - r) / (p + r), 2 * q / (p + r)⟩ : ℂ)
      = ⟨(p - r) / 2, q⟩ / ((p + r) / 2 : ℝ) := by
    apply Complex.ext <;> simp only [Complex.div_ofReal_re, Complex.div_ofReal_im] <;> field_simp
  have hlin (z) : J (0 + Matrix.toEuclideanCLM (𝕜 := ℝ) !![p, q; q, r] z)
      = ((p + r) / 2 : ℝ) * J z + ⟨(p - r) / 2, q⟩ * conj (J z) := by
    apply Complex.ext <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  rw [e, ← key _ _ hb (by linarith) k, ← stdGaussian_map J, integral_map, integral_map]
  · simp_rw [hlin]
  all_goals first | fun_prop | exact (V_int _ _ (by fun_prop) k).1

open OMA.S_mo_475124_c2

lemma lin (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef) (h0 : S ≠ 0) (w : ℂ)
    (h : ∀ k : ℕ, ∫ x, V (J x) ^ k ∂(multivariateGaussian 0 S) = w ^ k)
    (f : ℝ → ℝ → ℝ) (c : ℝ) (C D : ℂ)
    (hf : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 →
      f u v = c + (C * (u + v * Complex.I) ^ 2 + D * (u + v * Complex.I) ^ 4).re := by
        intros; simp [pow_succ]; grind) :
    E S (fun x => f (y 0 x) (y 1 x)) = c + (C * w + D * w ^ 2).re := by
  have hi (k : ℕ) : Integrable (fun x => V (J x) ^ k) (multivariateGaussian 0 S) :=
    V_int _ _ (by fun_prop) k
  have hg : Integrable (fun x => (c : ℂ) + (C * V (J x) ^ 1 + D * V (J x) ^ 2))
      (multivariateGaussian 0 S) := by fun_prop
  have hfa : (fun x => f (y 0 x) (y 1 x)) =ᵐ[multivariateGaussian 0 S]
      fun x => ((c : ℂ) + (C * V (J x) ^ 1 + D * V (J x) ^ 2)).re := by
    filter_upwards [ae_ne S hS h0] with x hx
    have hz : J x ≠ 0 := by simpa using hx
    have e : J x / ‖J x‖ = y 0 x + y 1 x * Complex.I := by
      rw [show J x = x 0 + x 1 * Complex.I from rfl, Complex.norm_add_mul_I]
      simp [y]; ring
    have hr : y 0 x ^ 2 + y 1 x ^ 2 = 1 := by
      rw [← Complex.normSq_add_mul_I, ← e, Complex.normSq_eq_norm_sq]; simp [hx]
    rw [hf _ _ hr, V, ← mul_div_mul_left _ _ hz, Complex.mul_conj', ← sq, ← div_pow, e]
    simp [← pow_mul]
  rw [E, integral_congr_ae hfa]
  refine (integral_re hg).trans ?_
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul, h, h]
  · simp
  all_goals fun_prop

end OMA.P_mo_475124_c2

open OMA.S_mo_475124_c2 OMA.P_mo_475124_c2 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_475124_c2.main := by
  intro S hS h0
  obtain ⟨p, q, r, hpos, hdet, rfl, hm⟩ := moment S hS h0
  have L := @lin _ hS h0 _ hm
  have l := hS.eigenvalues_nonneg
  have hd := hS.isHermitian.det_eq_prod_eigenvalues
  have ht := hS.isHermitian.trace_eq_sum_eigenvalues
  generalize hS.isHermitian.eigenvalues = a at l hd ht ⊢
  simp [Matrix.det_fin_two, Matrix.trace_fin_two] at hd ht
  have hsd : √(a 0 * a 1) = p * r - q ^ 2 := by
    rw [← Real.sqrt_sq hdet]; congr 1; linear_combination -hd
  have hsq : (√(a 0) + √(a 1)) ^ 2 = (p + r) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (l 0), Real.sq_sqrt (l 1), mul_assoc, ← Real.sqrt_mul (l 0), hsd]
    linear_combination -ht
  have e1 x : y 0 x * y 1 x = x 0 * x 1 / (x 0 ^ 2 + x 1 ^ 2) := by
    rw [y, y, div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
  have e2 i x : y i x ^ 2 = x i ^ 2 / (x 0 ^ 2 + x 1 ^ 2) := by
    rw [y, div_pow, Real.sq_sqrt (by positivity)]
  simp only [hsq, hsd, ← e1, ← e2]
  rw [L (fun u v => u * v) 0 (-I / 2) 0, L (fun u _ => u ^ 2) (1 / 2) (1 / 2) 0,
    L (fun _ v => v ^ 2) (1 / 2) (-1 / 2) 0, L (fun u v => u ^ 2 * v ^ 2) (1 / 8) 0 (-1 / 8),
    L (fun u v => u ^ 3 * v) 0 (-I / 4) (-I / 8), L (fun u v => u * v ^ 3) 0 (-I / 4) (I / 8),
    L (fun u _ => u ^ 4) (3 / 8) (1 / 2) (1 / 8), L (fun _ v => v ^ 4) (3 / 8) (-1 / 2) (1 / 8)]
  simp [pow_two, Matrix.mul_apply]
  and_intros <;> field_simp <;> ring
