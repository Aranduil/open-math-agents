import OMAStatements.S_arxiv_2201_05204_c2

-- Credit: @pankajarm
-- Sjoerd Dirksen, Shahar Mendelson and Alexander Stollenwerk, Sharp estimates on
-- random hyperplane tessellations, arXiv:2201.05204 (2022), Theorem 4.6, lower half.
-- The result, the example and the small-shift strategy are theirs. Here we use
-- a weighted sum of Gaussian rows in the thin block and bound the number of
-- missed sign changes by its mean squared error. Small m is handled directly.
-- The former edition by @ceejcake (PRs 126259 and 126616, Nov 30 2026)
-- covered Lemma 2.2. @crapimge identified the gap in issue 180512, Dec 2 2026.
-- Only this Lean proof is claimed here.

namespace OMA.S_arxiv_2201_05204_c2

open MeasureTheory ProbabilityTheory
noncomputable section


variable {m q r : ℕ}

instance normalProb (n : ℕ) : IsProbabilityMeasure (normal n) := by
  unfold normal
  infer_instance

instance columnsProb (m n : ℕ) : IsProbabilityMeasure (columns m n) := by
  unfold columns
  infer_instance

theorem lengthNonneg (v : Fin m → ℝ) : 0 ≤ lengthSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem fourth : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  let F := fun t : ℝ => Real.exp (t ^ 2 / 2)
  have hF (t : ℝ) : HasDerivAt F (t * F t) t := by
    have h := (((hasDerivAt_id' t).pow 2).div_const 2).exp
    convert h using 1 <;> norm_num [F, Pi.pow_apply] <;> ring
  have h1 : deriv F = fun t => t * F t := funext fun t => (hF t).deriv
  have h2 : deriv (fun t => t * F t) = fun t => (1 + t ^ 2) * F t := by
    ext t
    convert ((hasDerivAt_id' t).mul (hF t)).deriv using 1 <;> first | rfl | (norm_num [Pi.pow_apply] <;> ring)
  have h3 : deriv (fun t => (1 + t ^ 2) * F t) = fun t => (3 * t + t ^ 3) * F t := by
    ext t
    convert ((((hasDerivAt_id' t).pow 2).const_add 1).mul (hF t)).deriv using 1 <;> first | rfl | (norm_num [Pi.pow_apply] <;> ring)
  have h4 : deriv (fun t => (3 * t + t ^ 3) * F t) =
      fun t => (3 + 6 * t ^ 2 + t ^ 4) * F t := by
    ext t
    convert ((((hasDerivAt_id' t).const_mul 3).add ((hasDerivAt_id' t).pow 3)).mul (hF t)).deriv using 1 <;> first | rfl | (norm_num [Pi.pow_apply] <;> ring)
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 1)
    (by simp) 4
  have hf : mgf id (gaussianReal 0 1) = F := by
    rw [mgf_id_gaussianReal]
    simp [F]
  rw [hf, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_zero, h1, h2, h3, h4] at h
  simpa [F, Pi.pow_apply] using h.symm

theorem gaussianFourth (v : NNReal) : ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  let a := Real.sqrt v
  have ha : a ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
  have h : (gaussianReal 0 1).map (fun x => a * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
    exact NNReal.eq ha
  rw [← h, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [mul_pow]
  rw [integral_const_mul, fourth, show a ^ 4 = (a ^ 2) ^ 2 by ring, ha]
  ring

theorem normalEval (i : Fin m) :
    HasGaussianLaw (fun g => g i) (normal m) := by
  have h : HasLaw (fun g => g i) (gaussianReal 0 1) (normal m) :=
    ⟨(measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i).measurable.aemeasurable, (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i).map_eq⟩
  exact h.hasGaussianLaw

theorem dotLaw (b : Fin m → ℝ) : HasGaussianLaw (dot b) (normal m) := by
  have h : iIndepFun (fun i (g : Fin m → ℝ) => b i * g i) (normal m) :=
    iIndepFun_pi (X := fun i x => b i * x) (fun _ => by fun_prop)
  exact (h.hasGaussianLaw fun i => (normalEval i).fun_smul (b i)).fun_sum

theorem evalIntegral (i : Fin m) (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ g, f (g i) ∂normal m = ∫ x, f x ∂gaussianReal 0 1 := by
  have hp := measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i
  unfold normal
  rw [← integral_map (f := f) hp.aemeasurable (hp.map_eq.symm ▸ hf.aestronglyMeasurable), hp.map_eq]

theorem dotMean (b : Fin m → ℝ) : ∫ g, dot b g ∂normal m = 0 := by
  unfold dot
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul]
    exact (congrArg (fun x => b i * x) ((evalIntegral i id measurable_id).trans integral_id_gaussianReal)).trans (mul_zero _)
  · exact fun i _ => ((normalEval i).integrable).const_mul _

theorem dotVariance (b : Fin m → ℝ) : variance (dot b) (normal m) = lengthSq b := by
  let X := fun i (x : ℝ) => b i * x
  have h := variance_sum_pi (μ := fun _ : Fin m => gaussianReal 0 1)
    (X := X) (fun i => (memLp_id_gaussianReal 2).const_mul (b i))
  have he : dot b = ∑ i, fun g : Fin m → ℝ => X i (g i) := by
    ext g
    simp [dot, X]
  rw [he, normal, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  change variance (fun x => b i * id x) (gaussianReal 0 1) = b i ^ 2
  rw [variance_const_mul, variance_id_gaussianReal]
  simp

theorem dotSecond (b : Fin m → ℝ) : ∫ g, (dot b g) ^ 2 ∂normal m = lengthSq b := by
  rw [← dotVariance, variance_eq_integral (dotLaw b).aemeasurable, dotMean]
  simp

theorem dotFourth (b : Fin m → ℝ) : ∫ g, (dot b g) ^ 4 ∂normal m = 3 * lengthSq b ^ 2 := by
  have h := (dotLaw b).map_eq_gaussianReal
  rw [dotMean, dotVariance] at h
  have h' := gaussianFourth (lengthSq b).toNNReal
  rw [← h, integral_map (dotLaw b).aemeasurable (by fun_prop),
    Real.coe_toNNReal _ (lengthNonneg b)] at h'
  exact h'

theorem crossMean (b : Fin m → ℝ) (i : Fin m) :
    ∫ g, g i * dot b g ∂normal m = b i := by
  have h := (normalEval i).memLp_two
  have h' := (dotLaw b).memLp_two
  have hc := covariance_eq_sub h h'
  rw [dotMean, mul_zero, sub_zero] at hc
  change (∫ g, ((fun g : Fin m → ℝ => g i) * dot b) g ∂normal m) = b i
  rw [← hc]
  change covariance (fun g => g i) (dot b) (normal m) = b i
  unfold dot
  rw [covariance_fun_sum_right (fun j => (normalEval j).memLp_two.const_mul (b j)) h]
  have hind : iIndepFun (fun i (g : Fin m → ℝ) => g i) (normal m) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  rw [Finset.sum_eq_single i]
  · rw [covariance_const_mul_right, covariance_self h.aemeasurable]
    have hv := (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) i).variance_fun_comp
      (f := id) aemeasurable_id
    rw [variance_id_gaussianReal] at hv
    change b i * variance (fun g => g i) (normal m) = b i
    unfold normal
    exact (congrArg (fun x => b i * x) hv).trans (by simp)
  · intro j _ hj
    rw [covariance_const_mul_right, (hind.indepFun hj.symm).covariance_eq_zero h
      (normalEval j).memLp_two, mul_zero]
  · simp

theorem crossLp (b : Fin m → ℝ) (i : Fin m) :
    MemLp (fun g => g i * dot b g) 2 (normal m) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]
    rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]⟩
  exact ((dotLaw b).memLp (p := 4) (by norm_num)).mul'
    ((normalEval i).memLp (p := 4) (by norm_num))

theorem column (b : Fin m → ℝ) (i : Fin m) :
    (∫ g, (dot b g) ^ 2 ∂normal m) = lengthSq b ∧
    (∫ g, g i * dot b g ∂normal m) = b i ∧
    (∫ g, (g i * dot b g) ^ 2 ∂normal m) ≤ 3 * lengthSq b := by
  refine ⟨dotSecond b, crossMean b i, ?_⟩
  have hg : ∫ g, (g i) ^ 4 ∂normal m = 3 :=
    (evalIntegral i (fun x => x ^ 4) (by fun_prop)).trans fourth
  have hi : Integrable (fun g => (g i) ^ 4) (normal m) := by
    simpa [Even.pow_abs (show Even 4 by decide)] using ((normalEval i).memLp (p := 4) (by norm_num)).integrable_norm_pow (by decide)
  have hd : Integrable (fun g => (dot b g) ^ 4) (normal m) := by
    simpa [Even.pow_abs (show Even 4 by decide)] using ((dotLaw b).memLp (p := 4) (by norm_num)).integrable_norm_pow (by decide)
  have hc : Integrable (fun g => (g i * dot b g) ^ 2) (normal m) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (crossLp b i).integrable_norm_pow (by decide)
  have h := integral_mono (hc.const_mul (2 * lengthSq b))
    ((hi.const_mul (lengthSq b ^ 2)).add hd) (fun g => by
      dsimp
      nlinarith [sq_nonneg (lengthSq b * (g i) ^ 2 - (dot b g) ^ 2)])
  rw [integral_const_mul, integral_add' (hi.const_mul _) hd, integral_const_mul, hg, dotFourth] at h
  rcases (lengthNonneg b).eq_or_lt with hb | hb
  · have hz : dot b = fun _ => 0 := by
      ext g
      unfold dot
      apply Finset.sum_eq_zero
      intro j _
      have hj : b j ^ 2 ≤ lengthSq b := Finset.single_le_sum
        (f := fun l => b l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have : b j = 0 := by nlinarith
      rw [this, zero_mul]
    simp [hz, ← hb]
  · apply le_of_mul_le_mul_left _ hb
    nlinarith

theorem sumMoments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) (n : ℕ) :
    let P := Measure.pi fun _ : Fin n => μ
    let S := fun w : Fin n → Ω => ∑ j, X (w j)
    MemLp S 2 P ∧ (∫ w, S w ∂P) = n * (∫ x, X x ∂μ) ∧
      variance S P = n * variance X μ := by
  dsimp
  have h : (fun w : Fin n → Ω => ∑ j, X (w j)) = ∑ j, fun w : Fin n → Ω => X (w j) := by
    ext w
    simp
  refine ⟨?_, ?_, ?_⟩
  · exact memLp_finsetSum _ fun j _ => hX.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) j)
  · rw [integral_finsetSum]
    · calc
        _ = ∑ _j : Fin n, ∫ x, X x ∂μ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hp := measurePreserving_eval (fun _ : Fin n => μ) j
          rw [← integral_map hp.aemeasurable (hp.map_eq.symm ▸ hX.aestronglyMeasurable),
            hp.map_eq]
        _ = _ := by simp
    · exact fun j _ => (hX.comp_measurePreserving (measurePreserving_eval _ j)).integrable
        (by norm_num)
  · rw [h, variance_sum_pi (X := fun _ => X) (fun _ => hX)]
    simp

theorem columnSum (b : Fin m → ℝ) (i : Fin m) :
    (∫ A, (∑ j : Fin q, A j i * dot b (A j) - q * b i) ^ 2 ∂columns m q) ≤
      3 * q * lengthSq b := by
  obtain ⟨hLp, hmean, hvar⟩ := sumMoments (crossLp b i) q
  rw [crossMean] at hmean
  unfold columns
  rw [← hmean, ← variance_eq_integral hLp.aemeasurable, hvar]
  have h := variance_le_expectation_sq (crossLp b i).aestronglyMeasurable
  calc
    _ ≤ (q : ℝ) * (3 * lengthSq b) :=
      mul_le_mul_of_nonneg_left (h.trans (column b i).2.2) (Nat.cast_nonneg _)
    _ = _ := by ring

-- Earlier lemmas copied from L01_columns.
theorem markovBound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) {a p : ℝ} (ha : 0 < a)
    (hint : (∫ x, f x ∂μ) ≤ a * p) :
    μ.real {x | a < f x} ≤ p := by
  apply le_of_mul_le_mul_left _ ha
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono (s₁ := {x | a < f x}) (s₂ := {x | a ≤ f x}) ?_) ha.le) ?_
  · exact fun _ hx => (show a < f _ from hx).le
  · exact (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hn) hf a).trans hint

def good (b : Fin m → ℝ) (s : Finset (Fin m)) (q : ℕ) : Set (Fin q → Fin m → ℝ) :=
  {A | lengthSq (fun j => dot b (A j)) ≤ 100 * q * (s.card : ℝ) ∧
    ∑ i ∈ s, (∑ j, A j i * dot b (A j) - q * b i) ^ 2 ≤
      100 * q * (s.card : ℝ) ^ 2}

theorem goodProbability (b : Fin m → ℝ) (s : Finset (Fin m))
    (hb : lengthSq b = s.card) (hs : 0 < s.card) (hq : 0 < q) :
    (96 / 100 : ℝ) ≤ (columns m q).real (good b s q) := by
  let U := fun A : Fin q → Fin m → ℝ => lengthSq (fun j => dot b (A j))
  let V := fun A : Fin q → Fin m → ℝ =>
    ∑ i ∈ s, (∑ j, A j i * dot b (A j) - q * b i) ^ 2
  have hU : Integrable U (columns m q) ∧ (∫ A, U A ∂columns m q) = q * (s.card : ℝ) := by
    have hd : MemLp (fun g => (dot b g) ^ 2) 2 (normal m) := by
      have : ENNReal.HolderTriple 4 4 2 := ⟨by
        rw [show (4 : ENNReal) = 2 * 2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num))]
        rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]⟩
      have h := (dotLaw b).memLp (p := 4) (by norm_num)
      simpa [sq] using h.mul' h
    obtain ⟨h, h', _⟩ := sumMoments hd q
    exact ⟨h.integrable (by norm_num), by rw [dotSecond, hb] at h'; exact h'⟩
  have hV (i : Fin m) : Integrable (fun A : Fin q → Fin m → ℝ =>
      (∑ j, A j i * dot b (A j) - q * b i) ^ 2) (columns m q) := by
    obtain ⟨h, _, _⟩ := sumMoments (crossLp b i) q
    have hi := h.sub (memLp_const (q * b i : ℝ))
    simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply, columns] using hi.integrable_norm_pow (by decide)
  have hV' : (∫ A, V A ∂columns m q) ≤ 3 * q * (s.card : ℝ) ^ 2 := by
    unfold V
    rw [integral_finsetSum _ fun i _ => hV i]
    calc
      _ ≤ ∑ _i ∈ s, 3 * (q : ℝ) * lengthSq b :=
        Finset.sum_le_sum fun i _ => columnSum b i
      _ = _ := by rw [hb]; simp; ring
  have hu := markovBound hU.1 (fun A => lengthNonneg (fun j => dot b (A j))) (a := 100 * q * (s.card : ℝ))
    (p := 1 / 100) (by positivity) (by rw [hU.2]; exact le_of_eq (by ring))
  have hv := markovBound (f := V) (integrable_finsetSum s fun i _ => hV i)
    (fun A => Finset.sum_nonneg fun i _ => sq_nonneg (∑ j, A j i * dot b (A j) - q * b i)) (a := 100 * q * (s.card : ℝ) ^ 2)
    (p := 3 / 100) (by positivity) (hV'.trans (le_of_eq (by ring)))
  have hg : MeasurableSet (good b s q) := by
    have h1 : Measurable U := by unfold U lengthSq dot; fun_prop
    have h2 : Measurable V := by unfold V dot; fun_prop
    exact (measurableSet_le h1 measurable_const).inter (measurableSet_le h2 measurable_const)
  have hbad : (columns m q).real (good b s q)ᶜ ≤ 1 / 100 + 3 / 100 := by
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans (add_le_add hu hv))
    intro A hA
    simp only [Set.mem_compl_iff, good, Set.mem_ofPred_eq, not_and_or, not_le] at hA
    exact hA
  rw [measureReal_compl hg, probReal_univ] at hbad
  linarith

variable {δ L e : ℝ}

def selected (δ : ℝ) (t : Fin m → ℝ) := Finset.univ.filter fun i => |t i| ≤ 1024 * δ

def weights (δ : ℝ) (t : Fin m → ℝ) (i : Fin m) : ℝ :=
  if |t i| ≤ 1024 * δ then if 0 ≤ t i then -1 else 1 else 0

theorem weightLength (δ : ℝ) (t : Fin m → ℝ) :
    lengthSq (weights δ t) = (selected δ t).card := by
  unfold lengthSq selected
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  unfold weights
  split_ifs <;> norm_num

theorem shiftProb (hL : 0 < L) :
    IsProbabilityMeasure (ProbabilityTheory.cond volume (Set.Icc (-L) L)) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

theorem smallShift (hδ : 0 < δ) (hL : 1024 * δ ≤ L) :
    (ProbabilityTheory.cond volume (Set.Icc (-L) L)).real {x | |x| ≤ 1024 * δ} =
      1024 * δ / L := by
  have hL' : 0 < L := by linarith
  have hs : {x | |x| ≤ 1024 * δ} = Set.Icc (-(1024 * δ)) (1024 * δ) := by
    ext x
    simp [abs_le]
  rw [measureReal_def, hs, cond_apply measurableSet_Icc,
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc (neg_le_neg hL) hL),
    Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  field_simp

theorem shiftCount (hδ : 0 < δ) (hL : 1024 * δ ≤ L)
    (hd : 1 / 4 < m * δ / L) :
    (98 / 100 : ℝ) ≤ (shifts m L).real
      {t | 512 * (m * δ / L) ≤ ((selected δ t).card : ℝ) ∧
        ((selected δ t).card : ℝ) ≤ 2048 * (m * δ / L)} := by
  have hL' : 0 < L := by linarith
  let μ := ProbabilityTheory.cond volume (Set.Icc (-L) L)
  have : IsProbabilityMeasure μ := shiftProb (by linarith)
  let U := {x : ℝ | |x| ≤ 1024 * δ}
  have hU : MeasurableSet U := measurableSet_le (by fun_prop) measurable_const
  let X := U.indicator (fun _ => (1 : ℝ))
  have hX : MemLp X 2 μ := (memLp_const _).indicator hU
  have hx : ∫ x, X x ∂μ = 1024 * δ / L := by
    rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one]
    exact smallShift hδ hL
  have hv : variance X μ ≤ 1024 * δ / L := by
    refine (variance_le_expectation_sq hX.aestronglyMeasurable).trans ?_
    rw [← hx]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ U <;> simp [X, h]
  obtain ⟨hLp, hmean, hvar⟩ := sumMoments hX m
  let S := fun t : Fin m → ℝ => ∑ i, X (t i)
  let d := m * δ / L
  have he (t : Fin m → ℝ) : S t = (selected δ t).card := by
    unfold selected
    rw [Finset.card_filter]
    push_cast
    simp [S, X, U, Set.indicator]
  have hmean' : (∫ t, S t ∂shifts m L) = 1024 * d := by
    unfold shifts S
    rw [hmean, hx]
    unfold d
    ring
  have hvar' : variance S (shifts m L) ≤ 1024 * d := by
    unfold shifts S
    rw [hvar]
    exact (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m)).trans (le_of_eq (by unfold d; ring))
  have : IsProbabilityMeasure (shifts m L) := by unfold shifts; infer_instance
  have hLp' : MemLp S 2 (shifts m L) := hLp
  have hi : Integrable (fun t => (S t - 1024 * d) ^ 2) (shifts m L) := by
    simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
      (hLp'.sub (memLp_const (1024 * d))).integrable_norm_pow (by decide)
  have hbad := markovBound hi (fun t => sq_nonneg (S t - 1024 * d)) (a := (512 * d) ^ 2)
    (p := 2 / 100) (by unfold d; positivity) (by
      rw [← hmean', ← variance_eq_integral hLp'.aemeasurable]
      exact hvar'.trans (by unfold d; nlinarith))
  let G := {t : Fin m → ℝ | 512 * d ≤ (selected δ t).card ∧ ((selected δ t).card : ℝ) ≤ 2048 * d}
  have hG : MeasurableSet G := by
    have hm : Measurable S := by unfold S X; fun_prop
    unfold G
    simp_rw [← he]
    exact (measurableSet_le measurable_const hm).inter (measurableSet_le hm measurable_const)
  have hbad' : (shifts m L).real Gᶜ ≤ 2 / 100 := by
    refine (measureReal_mono ?_).trans hbad
    intro t ht
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, ← he] at ht
    rcases ht with h | h <;> dsimp <;> nlinarith [show 0 < d by unfold d; linarith]
  rw [measureReal_compl hG, probReal_univ] at hbad'
  change (98 / 100 : ℝ) ≤ (shifts m L).real G
  linarith

theorem parameters (hr : 0 < r) (hδ : 0 < δ) (hd : δ ≤ 1 / 10000)
    {C : ℝ} (hC : 1 ≤ C) :
    let L := C * factor δ
    let e := radius δ L
    1 ≤ L ∧ 0 < e ∧ e ≤ δ / 2 ∧ (r : ℝ) ≤ 200 * (thin r e : ℝ) * e ^ 2 := by
  intro L e
  have hlog (a : ℝ) (ha : 1 ≤ a) : 1 ≤ Real.log (Real.exp 1 * a / δ) := by
    conv_lhs => rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    rw [le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hf : 1 ≤ factor δ := by
    have h := hlog 1 le_rfl
    rw [mul_one] at h
    unfold factor
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using h)
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hC hf
  have hp : 0 < e := div_pos hδ (mul_pos (by norm_num) (by linarith [hlog L hL]))
  have he : e ≤ δ / 2 := by
    unfold e radius
    apply div_le_div_of_nonneg_left hδ.le (by norm_num)
    linarith [hlog L hL]
  refine ⟨hL, hp, he, ?_⟩
  let a := (r : ℝ) / (100 * e ^ 2)
  have hfloor : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hsmall : 100 * e ^ 2 ≤ 1 / 4 := by nlinarith
  have hf' : (⌊a⌋₊ : ℝ) ≤ (thin r e : ℝ) + r := by
    have hle : r ≤ ⌊a⌋₊ := Nat.le_floor (by unfold a; rw [le_div_iff₀ (by positivity)]; nlinarith)
    exact_mod_cast (Nat.sub_add_cancel hle).symm.le
  have h := (div_lt_iff₀ (show 0 < 100 * e ^ 2 by positivity)).mp
    (show (r : ℝ) / (100 * e ^ 2) < (thin r e : ℝ) + r + 1 by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ (r : ℝ) + 1 by positivity)]

theorem normalAbs : 1 / 10 ≤ ∫ x, |x| ∂gaussianReal 0 1 := by
  have hi : Integrable (fun x => x ^ 2) (gaussianReal 0 1) := by
    simpa only [Real.norm_eq_abs, sq_abs, id_eq] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow (by decide)
  have hj : Integrable (fun x => x ^ 4) (gaussianReal 0 1) := by
    simpa [Even.pow_abs (show Even 4 by decide)] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_pow (by decide)
  have hk : Integrable (fun x => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable (by norm_num)).abs
  have h2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at h
    simp only [id_eq, integral_id_gaussianReal] at h
    simpa using h
  have h := integral_mono hi ((hk.const_mul 2).add (hj.const_mul (1 / 8))) (fun x => by
    dsimp
    by_cases hx : |x| ≤ 2
    · nlinarith [sq_abs x, sq_nonneg (x ^ 2), abs_nonneg x]
    · nlinarith [sq_nonneg (x ^ 2 - 4)])
  rw [integral_add' (hk.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul,
    h2, fourth] at h
  linarith

theorem lengthMean (n : ℕ) :
    Integrable lengthSq (normal n) ∧ (∫ g, lengthSq g ∂normal n) = n := by
  have hi (i : Fin n) : Integrable (fun g => g i ^ 2) (normal n) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (normalEval i).memLp_two.integrable_norm_pow
      (by decide)
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  unfold lengthSq
  rw [integral_finsetSum _ fun i _ => hi i]
  have he (i : Fin n) : ∫ g, g i ^ 2 ∂normal n = 1 := by
    rw [evalIntegral i (fun x => x ^ 2) (by fun_prop)]
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at h
    simp only [id_eq, integral_id_gaussianReal] at h
    simpa using h
  simp_rw [he]
  simp

theorem dotBound (g x : Fin m → ℝ) {a : ℝ} (hx : lengthSq x ≤ a ^ 2) :
    2 * Real.sqrt r * |dot g x| ≤ r + a ^ 2 * lengthSq g := by
  have h : dot g x ^ 2 ≤ lengthSq g * lengthSq x :=
    Finset.sum_mul_sq_le_sq_mul_sq _ g x
  have h' := h.trans (mul_le_mul_of_nonneg_left hx (lengthNonneg g))
  nlinarith [sq_nonneg (Real.sqrt r - |dot g x|), sq_abs (dot g x),
    Real.sq_sqrt (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

set_option maxHeartbeats 1000000 in
theorem widthBounds (he : 0 < e) (hr : 0 < r) (hq : e ^ 2 * (q : ℝ) ≤ r) :
    1 / 10 ≤ width r q e ∧ width r q e ^ 2 ≤ 4 * r := by
  let μ := (normal r).prod (normal q)
  let U := fun g : (Fin r → ℝ) × (Fin q → ℝ) =>
    sSup {v : ℝ | ∃ x ∈ body r q e, v = |dot g.1 x.1 + dot g.2 x.2|}
  let V := fun g : (Fin r → ℝ) × (Fin q → ℝ) => (r : ℝ) + lengthSq g.1 +
    ((r : ℝ) + e ^ 2 * lengthSq g.2)
  have hp : 0 < Real.sqrt r := Real.sqrt_pos.2 (by positivity)
  have hU (g : (Fin r → ℝ) × (Fin q → ℝ)) : 0 ≤ U g ∧ 2 * Real.sqrt r * U g ≤ V g ∧
      ∀ x ∈ body r q e, |dot g.1 x.1 + dot g.2 x.2| ≤ U g := by
    let T := {v : ℝ | ∃ x ∈ body r q e, v = |dot g.1 x.1 + dot g.2 x.2|}
    have h0 : 0 ∈ T := by
      refine ⟨(0, 0), ?_, ?_⟩
      · simp [body, lengthSq, sq_nonneg]
      · simp [dot]
    have hT : ∀ v ∈ T, v ≤ V g / (2 * Real.sqrt r) := by
      rintro v ⟨x, hx, rfl⟩
      rw [le_div_iff₀ (by positivity), mul_comm]
      refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
      rw [mul_add]
      have h1 := dotBound (r := r) g.1 x.1 (a := 1) (by simpa using hx.1)
      have h2 := dotBound (r := r) g.2 x.2 hx.2
      simp only [one_pow, one_mul] at h1
      exact add_le_add h1 h2
    refine ⟨le_csSup ⟨_, hT⟩ h0, ?_, fun x hx => le_csSup ⟨_, hT⟩ ⟨x, hx, rfl⟩⟩
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact csSup_le ⟨_, h0⟩ hT
  have h1 : Integrable (fun g => lengthSq g.1) μ := (lengthMean r).1.comp_fst (normal q)
  have h2 : Integrable (fun g => lengthSq g.2) μ := (lengthMean q).1.comp_snd (normal r)
  have hV : Integrable V μ :=
    ((integrable_const _).add h1).add ((integrable_const _).add (h2.const_mul _))
  have hv : (∫ g, V g ∂μ) ≤ 4 * r := by
    have hc : Integrable (fun _ => (r : ℝ)) μ := integrable_const _
    have hd : Integrable (fun g => e ^ 2 * lengthSq g.2) μ := h2.const_mul _
    unfold V
    have hleft : Integrable (fun g => (r : ℝ) + lengthSq g.1) μ := hc.add h1
    have hright : Integrable (fun g => (r : ℝ) + e ^ 2 * lengthSq g.2) μ := hc.add hd
    rw [integral_add hleft hright, integral_add hc h1, integral_add hc hd, integral_const_mul]
    unfold μ
    rw [integral_fun_fst lengthSq, integral_fun_snd lengthSq, (lengthMean r).2, (lengthMean q).2]
    simp
    linarith
  have hM : Measurable U := by
    apply measurable_of_Ioi
    intro a
    apply IsOpen.measurableSet
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    change a < U g at hg
    have h : ∃ x ∈ body r q e, a < |dot g.1 x.1 + dot g.2 x.2| := by
      by_contra! hn
      refine hg.not_ge (csSup_le ⟨0, (0, 0), ?_, ?_⟩ ?_)
      · simp [body, lengthSq, sq_nonneg]
      · simp [dot]
      · rintro v ⟨x, hx, rfl⟩
        exact hn x hx
    obtain ⟨x, hx, h⟩ := h
    refine ⟨{w | a < |dot w.1 x.1 + dot w.2 x.2|}, fun w hw =>
      lt_of_lt_of_le hw ((hU w).2.2 x hx), isOpen_lt continuous_const ?_, h⟩
    unfold dot
    fun_prop
  have hu : Integrable U μ := by
    refine (hV.const_mul (2 * Real.sqrt r)⁻¹).mono' hM.aestronglyMeasurable ?_
    filter_upwards with g
    rw [Real.norm_eq_abs, abs_of_nonneg (hU g).1, ← div_eq_inv_mul,
      le_div_iff₀ (by positivity), mul_comm]
    exact (hU g).2.1
  change 1 / 10 ≤ (∫ g, U g ∂μ) ∧ (∫ g, U g ∂μ) ^ 2 ≤ 4 * (r : ℝ)
  constructor
  · let i : Fin r := ⟨0, hr⟩
    let x : Fin r → ℝ := fun j => if j = i then 1 else 0
    have hx : (x, 0) ∈ body r q e := by simp [x, body, lengthSq, sq_nonneg]
    have ha : Integrable (fun g => |g i|) (normal r) := (normalEval i).integrable.abs
    have h := integral_mono (ha.comp_fst (normal q)) hu (fun g => by
      simpa [x, dot] using (hU g).2.2 (x, 0) hx)
    rw [integral_fun_fst (fun g : Fin r → ℝ => |g i|), probReal_univ, one_smul, evalIntegral i (fun x => |x|) (by fun_prop)] at h
    exact normalAbs.trans h
  · have h := (integral_mono (hu.const_mul (2 * Real.sqrt r)) hV (fun g => (hU g).2.1)).trans hv
    rw [integral_const_mul] at h
    have h0 := integral_nonneg (μ := μ) (f := U) (fun g => (hU g).1)
    have h' : (∫ g, U g ∂μ) ≤ 2 * Real.sqrt r := by
      apply le_of_mul_le_mul_left _ (show 0 < 2 * Real.sqrt r by positivity)
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

theorem thinBound (r : ℕ) (he : 0 < e) : e ^ 2 * (thin r e : ℝ) ≤ r := by
  have h : (thin r e : ℝ) ≤ (r : ℝ) / (100 * e ^ 2) := by
    refine le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity)] at h
  nlinarith [mul_nonneg (Nat.cast_nonneg (thin r e) : (0 : ℝ) ≤ thin r e) (sq_nonneg e)]

theorem small (hr : 0 < r) (hm : 0 < m) (hδ : 0 < δ) (hd : δ ≤ 1 / 10000)
    (hL : 1 ≤ L) (h : m * δ / L ≤ 1 / 4) :
    failure m r q L e δ = Set.univ := by
  have hL' : 0 < L := by linarith
  have hm' : 0 < (m : ℝ) := by positivity
  have hs : 1 ≤ Real.sqrt (2 * Real.pi) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    linarith [Real.pi_gt_three]
  have hscale : 4 * δ ≤ Real.sqrt (2 * Real.pi) * L / m := by
    rw [le_div_iff₀ hm']
    rw [div_le_iff₀ hL'] at h
    nlinarith [mul_le_mul_of_nonneg_right hs hL'.le]
  let i : Fin r := ⟨0, hr⟩
  let x : Fin r → ℝ := fun j => if j = i then 2 * δ else 0
  have hx : lengthSq x = (2 * δ) ^ 2 := by simp [lengthSq, x]
  apply Set.eq_univ_of_forall
  intro w
  refine ⟨(x, 0), ?_, (0, 0), ?_, ?_⟩
  · exact ⟨hx.trans_le (by nlinarith), by simp [lengthSq, sq_nonneg]⟩
  · simp [body, lengthSq, sq_nonneg]
  · have hg : gap (x, (0 : Fin q → ℝ)) (0, 0) = 2 * δ := by
      rw [gap, sub_zero, sub_zero, hx]
      simp [lengthSq, Real.sqrt_sq (by positivity : 0 ≤ 2 * δ)]
    rw [hg]
    cases hcount : count w.1 w.2 (x, 0) (0, 0) with
    | zero => simp [abs_of_pos hδ]
    | succ k =>
      have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      apply le_trans _ (le_abs_self _)
      nlinarith [mul_le_mul_of_nonneg_left hk (show 0 ≤ Real.sqrt (2 * Real.pi) * L / m by positivity)]

theorem flips (t : Fin m → ℝ) (A : Fin q → Fin m → ℝ) (B : Fin r → Fin m → ℝ)
    (hδ : 0 < δ) (he : 0 < e) (he' : e ≤ δ / 2) (hL : 1 ≤ L) (hm : 0 < m)
    (hcount : 512 * (m * δ / L) ≤ (selected δ t).card)
    (hq : 10 ^ 10 * (selected δ t).card * δ ^ 2 ≤ (q : ℝ) * e ^ 2)
    (hgood : A ∈ good (weights δ t) (selected δ t) q) :
    (t, B, A) ∈ failure m r q L e δ := by
  classical
  let s := selected δ t
  let k : ℝ := s.card
  let b := weights δ t
  let z := fun j => dot b (A j)
  let y := fun j => (4096 * δ / q) * z j
  let err := fun i => (∑ j, A j i * z j) - q * b i
  have hm' : 0 < (m : ℝ) := by positivity
  have hL' : 0 < L := by linarith
  have hk : 0 < k := lt_of_lt_of_le (by positivity) hcount
  have hq' : 0 < (q : ℝ) := by
    by_contra! h
    exact (not_lt_of_ge (hq.trans (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg e))))
      (show 0 < 10 ^ 10 * k * δ ^ 2 by positivity)
  have hnorm : lengthSq y ≤ e ^ 2 := by
    have hv : lengthSq y = (4096 * δ / q) ^ 2 * lengthSq z := by
      unfold lengthSq y
      simp_rw [mul_pow, Finset.mul_sum]
    rw [hv]
    refine (mul_le_mul_of_nonneg_left hgood.1 (sq_nonneg _)).trans ?_
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right hq hq'.le
    nlinarith [show 0 ≤ k * δ ^ 2 * q by positivity]
  let u := s.filter fun i => (q : ℝ) / 2 ≤ |err i|
  have hu : (u.card : ℝ) ≤ k / 2 := by
    have hu' : (u.card : ℝ) * ((q : ℝ) / 2) ^ 2 ≤ 100 * q * k ^ 2 := by
      calc
        _ = ∑ _i ∈ u, ((q : ℝ) / 2) ^ 2 := by simp
        _ ≤ ∑ i ∈ u, err i ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          have h := (Finset.mem_filter.mp hi).2
          nlinarith [sq_abs (err i)]
        _ ≤ ∑ i ∈ s, err i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
        _ ≤ _ := hgood.2
    have hqk : 800 * k ≤ (q : ℝ) := by
      apply le_of_mul_le_mul_right _ (show 0 < δ ^ 2 by positivity)
      have h := mul_le_mul_of_nonneg_left (show e ^ 2 ≤ δ ^ 2 by nlinarith) hq'.le
      nlinarith [show 0 ≤ k * δ ^ 2 by positivity]
    apply le_of_mul_le_mul_right _ (show 0 < ((q : ℝ) / 2) ^ 2 by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hqk (show 0 ≤ k * q by positivity)]
  have hflip (i : Fin m) (hi : i ∈ s \ u) :
      side t (B, A) (0, y) i ≠ side t (B, A) (0, 0) i := by
    obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp hi
    have ht := (Finset.mem_filter.mp hi).2
    have hE : |err i| < (q : ℝ) / 2 :=
      lt_of_not_ge fun h => hn (Finset.mem_filter.mpr ⟨hi, h⟩)
    have hy : dot (fun j => A j i) y = (4096 * δ / q) * (err i + q * b i) := by
      unfold err
      rw [sub_add_cancel]
      unfold dot y
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hB : b i = if 0 ≤ t i then -1 else 1 := if_pos ht
    rw [hB] at hy
    simp only [side, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    change (0 ≤ dot (fun j => A j i) y + t i) ≠ (0 ≤ t i)
    rw [hy]
    have ha := abs_lt.mp hE
    have hta := abs_le.mp ht
    split_ifs with h
    · have h' : (4096 * δ / q) * (err i + q * (-1)) + t i < 0 := by
        apply neg_of_mul_neg_left _ hq'.le
        field_simp
        nlinarith [mul_lt_mul_of_pos_left ha.2 hδ, mul_le_mul_of_nonneg_right hta.2 hq'.le]
      exact fun heq => h'.not_ge (heq.mpr h)
    · have h' : 0 ≤ (4096 * δ / q) * (err i + q * 1) + t i := by
        apply nonneg_of_mul_nonneg_left _ hq'
        field_simp
        nlinarith [mul_lt_mul_of_pos_left ha.1 hδ, mul_le_mul_of_nonneg_right hta.1 hq'.le]
      exact fun heq => h (heq.mp h')
  have hc : k / 2 ≤ (count t (B, A) (0, y) (0, 0) : ℝ) := by
    have hcard : (s \ u).card ≤ count t (B, A) (0, y) (0, 0) := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip i hi⟩
    have h := Finset.card_sdiff_add_card_eq_card (show u ⊆ s from Finset.filter_subset _ s)
    have hh : ((s \ u).card : ℝ) + u.card = k := by unfold k; exact_mod_cast h
    have hc' : ((s \ u).card : ℝ) ≤ (count t (B, A) (0, y) (0, 0) : ℝ) := by exact_mod_cast hcard
    linarith [hc']
  refine ⟨(0, y), ?_, (0, 0), ?_, ?_⟩
  · exact ⟨by simp [lengthSq], hnorm⟩
  · simp [body, lengthSq, sq_nonneg]
  · have hg : gap (r := r) (0, y) (0, 0) ≤ e := by
      rw [gap, sub_zero, sub_zero, Real.sqrt_le_iff]
      exact ⟨he.le, by simpa [lengthSq] using hnorm⟩
    have hs : 1 ≤ Real.sqrt (2 * Real.pi) := by
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      linarith [Real.pi_gt_three]
    apply le_trans _ (le_abs_self _)
    change 2 * δ ≤ Real.sqrt (2 * Real.pi) * L / m * count t (B, A) (0, y) (0, 0) - gap (r := r) (0, y) (0, 0)
    have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ Real.sqrt (2 * Real.pi) * L / m by positivity)
    have h' : 3 * δ ≤ Real.sqrt (2 * Real.pi) * L / m * (k / 2) := by
      have hcount' : 512 * (m * δ / L) ≤ k := hcount
      rw [div_mul_eq_mul_div, le_div_iff₀ hm']
      rw [← mul_div_assoc, div_le_iff₀ hL'] at hcount'
      nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ L * k by positivity)]
    linarith

theorem sectionBound {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U : Set Ω} {V : Set (Ω × Ξ)} (hU : MeasurableSet U) (hV : MeasurableSet V)
    {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ U, c ≤ ν.real (Prod.mk x ⁻¹' V)) :
    c * μ.real U ≤ (μ.prod ν).real V := by
  have hle : ENNReal.ofReal c * μ U ≤ (μ.prod ν) V := by
    rw [Measure.prod_apply hV]
    refine le_trans (b := ∫⁻ _ in U, ENNReal.ofReal c ∂μ) ?_ ?_
    · rw [lintegral_const, Measure.restrict_apply_univ]
    · refine le_trans ?_ (setLIntegral_le_lintegral U _)
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hU] with x hx
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (h x hx)
  have h' := ENNReal.toReal_mono (measure_ne_top _ _) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h'
  exact h'

theorem selectedMeasurable (δ : ℝ) :
    Measurable (fun t : Fin m → ℝ => ((selected δ t).card : ℝ)) := by
  simp_rw [selected, Finset.card_filter, Nat.cast_sum, apply_ite (Nat.cast : ℕ → ℝ)]
  apply Finset.measurable_fun_sum
  intro i _
  exact Measurable.ite (measurableSet_le (f := fun t : Fin m → ℝ => |t i|) (by fun_prop) measurable_const)
    measurable_const measurable_const

theorem goodMeasurable (δ : ℝ) :
    MeasurableSet {w : (Fin m → ℝ) × ((Fin r → Fin m → ℝ) × (Fin q → Fin m → ℝ)) |
      w.2.2 ∈ good (weights δ w.1) (selected δ w.1) q} := by
  have hb (i : Fin m) : Measurable (fun t : Fin m → ℝ => weights δ t i) := by
    unfold weights
    apply Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    · exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
        measurable_const measurable_const
    · exact measurable_const
  have hcard := selectedMeasurable (m := m) δ
  unfold good
  simp only [Set.mem_ofPred_eq]
  have hweights (i : Fin m) : Measurable (fun w : (Fin m → ℝ) × ((Fin r → Fin m → ℝ) × (Fin q → Fin m → ℝ)) => weights δ w.1 i) := (hb i).comp measurable_fst
  have hsize : Measurable (fun w : (Fin m → ℝ) × ((Fin r → Fin m → ℝ) × (Fin q → Fin m → ℝ)) => ((selected δ w.1).card : ℝ)) := hcard.comp measurable_fst

  have h1 : Measurable (fun w : (Fin m → ℝ) × ((Fin r → Fin m → ℝ) × (Fin q → Fin m → ℝ)) => lengthSq (fun j => dot (weights δ w.1) (w.2.2 j))) := by
    unfold lengthSq dot
    fun_prop
  have h2 : Measurable (fun w : (Fin m → ℝ) × ((Fin r → Fin m → ℝ) × (Fin q → Fin m → ℝ)) => 100 * (q : ℝ) * ((selected δ w.1).card : ℝ)) := by
    fun_prop
  have h3 : Measurable (fun w : (Fin m → ℝ) × ((Fin r → Fin m → ℝ) × (Fin q → Fin m → ℝ)) => ∑ i ∈ selected δ w.1,
      (∑ j, w.2.2 j i * dot (weights δ w.1) (w.2.2 j) - q * weights δ w.1 i) ^ 2) := by
    simp only [selected, Finset.sum_filter]
    apply Finset.measurable_fun_sum
    intro i _
    exact Measurable.ite (measurableSet_le (f := fun w : (Fin m → ℝ) × ((Fin r → Fin m → ℝ) × (Fin q → Fin m → ℝ)) => |w.1 i|) (by fun_prop) measurable_const)
      (by unfold dot; fun_prop) measurable_const
  have h4 : Measurable (fun w : (Fin m → ℝ) × ((Fin r → Fin m → ℝ) × (Fin q → Fin m → ℝ)) => 100 * (q : ℝ) * ((selected δ w.1).card : ℝ) ^ 2) := by
    fun_prop
  exact (measurableSet_le h1 h2).inter (measurableSet_le h3 h4)

theorem lowerBound (r m : ℕ) (δ C : ℝ) (hr : 0 < r) (hm : 0 < m)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 10000) (hC : 1 ≤ C) :
    let L := C * factor δ
    let e := radius δ L
    let q := thin r e
    (m : ℝ) ≤ factor δ * width r q e ^ 2 / (10 ^ 17 * δ ^ 3) →
      (9 / 10 : ℝ) ≤ (law m r q L).real (failure m r q L e δ) := by
  intro L e q h
  obtain ⟨hL, he, he', hq⟩ := parameters hr hδ hd hC
  have hL' : 0 < L := by linarith
  have hq' : 0 < q := by
    by_contra hn
    have hz : q = 0 := by omega
    change (r : ℝ) ≤ 200 * (q : ℝ) * e ^ 2 at hq
    rw [hz] at hq
    simp at hq
    exact hr.ne' hq
  have : IsProbabilityMeasure (ProbabilityTheory.cond volume (Set.Icc (-L) L)) := shiftProb hL'
  have : IsProbabilityMeasure (shifts m L) := by unfold shifts; infer_instance
  have : IsProbabilityMeasure (law m r q L) := by unfold law; infer_instance
  by_cases hs : m * δ / L ≤ 1 / 4
  · rw [small hr hm hδ hd hL hs, probReal_univ]
    norm_num
  have hd' : 1 / 4 < m * δ / L := lt_of_not_ge hs
  let U := {t : Fin m → ℝ | 512 * (m * δ / L) ≤ ((selected δ t).card : ℝ) ∧
    ((selected δ t).card : ℝ) ≤ 2048 * (m * δ / L)}
  let V := {w : (Fin m → ℝ) × ((Fin r → Fin m → ℝ) × (Fin q → Fin m → ℝ)) |
    w.1 ∈ U ∧ w.2.2 ∈ good (weights δ w.1) (selected δ w.1) q}
  have hU : MeasurableSet U :=
    (measurableSet_le measurable_const (selectedMeasurable δ)).inter
      (measurableSet_le (selectedMeasurable δ) measurable_const)
  have hV : MeasurableSet V := (measurable_fst hU).inter (goodMeasurable δ)
  have hUv : (98 / 100 : ℝ) ≤ (shifts m L).real U := shiftCount hδ (by linarith) hd'
  have hVv : (96 / 100 : ℝ) * (shifts m L).real U ≤ (law m r q L).real V := by
    unfold law
    apply sectionBound hU hV (by norm_num)
    intro t ht
    have hk : 0 < (selected δ t).card := by
      have : 0 < ((selected δ t).card : ℝ) := lt_of_lt_of_le (by linarith) ht.1
      exact_mod_cast this
    refine (goodProbability (weights δ t) (selected δ t) (weightLength δ t) hk hq').trans ?_
    have hsection : Prod.mk t ⁻¹' V =
        Set.univ ×ˢ good (weights δ t) (selected δ t) q := by
      ext w
      simp [V, ht]
    rw [hsection, measureReal_prod_prod, probReal_univ, one_mul]
  have hsub : V ⊆ failure m r q L e δ := by
    rintro ⟨t, B, A⟩ ⟨ht, hg⟩
    refine flips t A B hδ he he' hL hm ht.1 ?_ hg
    have hf : factor δ ≤ L :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) hC
    have hw := (widthBounds he hr (thinBound r he)).2
    rw [le_div_iff₀ (by positivity)] at h
    have hb : (m : ℝ) * (10 ^ 17 * δ ^ 3) ≤ L * (4 * r) :=
      h.trans (mul_le_mul hf hw (sq_nonneg _) hL'.le)
    have hk := ht.2
    rw [← mul_div_assoc, le_div_iff₀ hL'] at hk
    apply le_of_mul_le_mul_right _ hL'
    have hp := mul_le_mul_of_nonneg_right hk (sq_nonneg δ)
    have hp' := mul_le_mul_of_nonneg_right hq hL'.le
    nlinarith [show 0 ≤ L * r by positivity]
  exact le_trans (by linarith) (hVv.trans (measureReal_mono hsub))

theorem refutation (K C : ℝ) (hK : 1 ≤ K) (hC : 1 ≤ C) : ∃ d₀ : ℝ, 0 < d₀ ∧
    ∀ (δ : ℝ) (r : ℕ), 0 < δ → δ ≤ d₀ → 0 < r →
      let L := C * factor δ
      let e := radius δ L
      let q := thin r e
      let M := K * width r q e ^ 2 / δ ^ 2
      1 ≤ M ∧ ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ 2 * M →
        (9 / 10 : ℝ) ≤ (law m r q L).real (failure m r q L e δ) := by
  have hK' : 0 < K := by linarith
  refine ⟨min (1 / 10000) (1 / (2 * 10 ^ 17 * K)), by positivity, ?_⟩
  intro δ r hδ hd hr L e q M
  obtain ⟨hd₁, hd₂⟩ := le_min_iff.mp hd
  obtain ⟨hL, he, _, _⟩ := parameters hr hδ hd₁ hC
  have hw : 1 / 10 ≤ width r q e := (widthBounds he hr (thinBound r he)).1
  constructor
  · unfold M
    rw [le_div_iff₀ (by positivity), one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hK (sq_nonneg (width r q e))]
  · intro m hm h
    apply lowerBound r m δ C hr hm hδ hd₁ hC
    refine h.trans ?_
    unfold M
    have hf : 1 ≤ factor δ := by
      have hlog : 1 ≤ Real.log (Real.exp 1 / δ) := by
        conv_lhs => rw [← Real.log_exp 1]
        apply Real.log_le_log (Real.exp_pos _)
        rw [le_div_iff₀ hδ]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (by linarith)
      exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hlog)
    rw [le_div_iff₀ (by positivity)] at hd₂
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h' : 2 * K * 10 ^ 17 * δ ≤ factor δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ width r q e ^ 2 * δ ^ 2 by positivity)]
end
end OMA.S_arxiv_2201_05204_c2

open OMA.S_arxiv_2201_05204_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_05204_c2.main := by
  exact ⟨lowerBound, refutation⟩
