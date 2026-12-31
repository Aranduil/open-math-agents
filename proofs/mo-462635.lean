import OMAStatements.S_mo_462635

-- Credit: @seionwon
open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_462635
open scoped ENNReal Topology
noncomputable section
open OMA.S_mo_462635 renaming Stroke → StK, normal → nK, nextRadius → nrK, compactStep → csK, horizon → hK, radialValue → rvK, strokeCost → scK, fullStep → fsK, explicitBound → ebK
open MeasureTheory renaming lintegral_mono → lmK
open Real renaming sqrt → rtK
open ENNReal renaming ofReal → ofK

namespace OMA.P_mo_462635


lemma minimum {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (f : K → ℝ≥0∞) (hf : LowerSemicontinuous f) : ∃ t, f t = ⨅ u, f u := by
  obtain ⟨t,_,ht⟩ := LowerSemicontinuousOn.exists_isMinOn (s:=Set.univ)
    Set.univ_nonempty isCompact_univ (hf.lowerSemicontinuousOn _)
  exact ⟨t,le_antisymm (le_iInf λ u ↦ ht (mem_univ u)) (iInf_le _ t)⟩

lemma lmT {A K : Type*} [TopologicalSpace A] [TopologicalSpace K]
    [CompactSpace K] [Nonempty K] (f : A × K → ℝ≥0∞) (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (λ a ↦ ⨅ t : K, f (a,t)) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.2
  intro v
  have he : (λ a ↦ ⨅ t : K, f (a,t)) ⁻¹' Iic v = Prod.fst '' (f ⁻¹' Iic v) := by
    ext a
    change (⨅ t : K, f (a,t)) ≤ v ↔ _
    obtain ⟨t,ht⟩ := minimum (λ t : K => f (a,t)) (hf.comp (by fun_prop))
    constructor
    · intro h
      exact ⟨(a,t),ht.le.trans h,rfl⟩
    · rintro ⟨⟨a',t'⟩,ht',rfl⟩
      exact (iInf_le (λ t : K => f (a',t)) t').trans ht'
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hf.isClosed_preimage _)

abbrev FnK := ℝ → ℝ≥0∞
section
variable {c : ℝ} {f : FnK} (hf : LowerSemicontinuous f)
include hf
lemma clK :
    LowerSemicontinuous (λ p : ℝ × StK => cost c f p.1 p.2) := by
  apply lowerSemicontinuous_iff_le_liminf.2
  intro p
  apply (lmK (λ z ↦ ?_)).trans (lintegral_liminf_le (u:=𝓝 p)
    (μ:=nK) (f:=λ p z ↦ f (nrK c p.1 p.2 z)) (λ p ↦ ?_))
  · exact (hf.comp (g:=λ p : ℝ × StK => nrK c p.1 p.2 z)
      (by unfold nrK; fun_prop)).le_liminf p
  · apply hf.measurable.comp
    unfold nrK
    fun_prop

lemma slK :
    LowerSemicontinuous (csK c f) := by
  have h := lmT _ (clK (c:=c) hf)
  have hh : LowerSemicontinuous (λ r ↦ 1 + ⨅ t : StK, cost c f r t) :=
    lowerSemicontinuous_const.add h
  apply lowerSemicontinuous_iff_isOpen_preimage.2
  intro v
  have he : (csK c f) ⁻¹' Ioi v = Ioi (1:ℝ) ∩ (λ r ↦ 1+⨅ t, cost c f r t) ⁻¹' Ioi v := by
    ext r
    by_cases hr : 1 < r <;> simp [csK,hr]
  rw [he]
  exact isOpen_Ioi.inter (hh.isOpen_preimage v)

end

lemma hlK (c : ℝ) (n : ℕ) : LowerSemicontinuous (hK c n) := by
  induction n with
  | zero => exact lowerSemicontinuous_const
  | succ n ih => exact slK ih

lemma incK (c : ℝ) : Monotone (hK c) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact λ _ ↦ bot_le
  | succ n ih =>
    intro r
    simp only [hK, csK]
    split
    · exact add_le_add_right (iInf_mono λ _ ↦ lmK λ _ ↦ ih _) _
    · exact le_rfl

lemma hrK (c : ℝ) (n : ℕ) : Monotone (hK c n) := by
  induction n with
  | zero => exact monotone_const
  | succ n ih =>
    intro r s hrs
    rw [hK]
    by_cases hr : 1 < r
    · simp only [csK,hr,hr.trans_le hrs,if_true]
      exact add_le_add_right (iInf_mono λ _ ↦ lmK λ _ ↦
        ih (mul_le_mul_of_nonneg_right hrs (abs_nonneg _))) _
    · simp [csK,hr]

lemma ciK {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    (f : ℕ → K → ℝ≥0∞) (hm : Monotone f) (hl : ∀ n, LowerSemicontinuous (f n)) :
    (⨅ t, ⨆ n, f n t) = ⨆ n, ⨅ t, f n t := by
  let b := ⨆ n, ⨅ t, f n t
  let C (n : ℕ) := f n ⁻¹' Iic b
  have hc (n : ℕ) : IsClosed (C n) := (hl n).isClosed_preimage b
  have hn (n : ℕ) : (C n).Nonempty := by
    obtain ⟨t,ht⟩ := minimum _ (hl n)
    exact ⟨t,ht.le.trans (le_iSup (λ n ↦ ⨅ t, f n t) n)⟩
  obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (λ n t h ↦ (hm (Nat.le_succ n) t).trans h) hn (hc 0).isCompact hc
  apply le_antisymm
  · exact iInf_le_of_le t (iSup_le λ n ↦ Set.mem_iInter.1 ht n)
  · exact iSup_iInf_le_iInf_iSup f

lemma frK (c r : ℝ) : rvK c r = csK c (rvK c) r := by
  have hm : Monotone λ n ↦ hK c n r := λ _ _ h ↦ incK c h r
  change (⨆ n, hK c n r) = _
  rw [← hm.iSup_nat_add 1]
  by_cases hr : 1 < r
  · simp only [hK,csK,hr,if_true]
    have hcost (t : StK) : cost c (rvK c) r t = ⨆ n, cost c (hK c n) r t := by
      unfold cost rvK
      apply lintegral_iSup
      · exact λ n ↦ (hlK c n).measurable.comp (by unfold nrK; fun_prop)
      · exact λ n m h z ↦ incK c h _
    simp_rw [hcost]
    rw [ciK (λ n t ↦ cost c (hK c n) r t)
      (λ i j hij t ↦ lmK λ _ ↦ incK c hij _)
      (λ n ↦ (clK (hlK c n)).comp (g:=λ t : StK => (r,t)) (by fun_prop))]
    rw [ENNReal.add_iSup]
  · simp [hK,csK,hr]

lemma rnK (h : FnK) (hh : Measurable h) :
    (∫⁻ z, h (-z) ∂nK) = ∫⁻ z, h z ∂nK := by
  have he : nK.map (λ z : ℝ => -z) = nK := by simp [nK,gaussianReal_map_neg]
  rw [← lintegral_map hh (by fun_prop : Measurable (λ z : ℝ => -z)),he]

lemma fiK (f : FnK) (hf : Measurable f) (a b : ℝ) :
    (∫⁻ z, f |a+b*z| ∂nK) = ∫⁻ z, f (abs (abs a + abs b*z)) ∂nK := by
  have negb (u v : ℝ) : (∫⁻ z, f |u+(-v)*z| ∂nK) = ∫⁻ z, f |u+v*z| ∂nK := by
    simpa only [mul_neg,neg_mul] using rnK (λ z ↦ f |u+v*z|) (hf.comp (by fun_prop))
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · simp [abs_of_nonneg ha,abs_of_nonneg hb]
  · simpa only [abs_of_nonneg ha,abs_of_neg (lt_of_not_ge hb),neg_neg] using (negb a b).symm
  · simp only [abs_of_neg (lt_of_not_ge ha),abs_of_nonneg hb]
    rw [← negb (-a) b]
    simp only [neg_mul,← neg_add,abs_neg]
  · simp only [abs_of_neg (lt_of_not_ge ha),abs_of_neg (lt_of_not_ge hb),neg_mul,← neg_add,abs_neg]

lemma rK (c x : ℝ) (t : StK) (f : FnK) (hf : Measurable f) :
    scK c (λ y ↦ f |y|) x (-(t:ℝ)*x) = cost c f |x| t := by
  unfold scK cost nrK
  have h (z : ℝ) : x + -(t:ℝ)*x + -(t:ℝ)*x*rtK c*z =
      x*(1-(t:ℝ)+(t:ℝ)*rtK c*(-z)) := by ring
  simp_rw [h,abs_mul]
  exact rnK (λ z ↦ f (|x| * abs (1-(t:ℝ)+(t:ℝ)*rtK c*z))) (hf.comp (by fun_prop))

lemma domK (c x μ : ℝ) (hr : 1 < |x|) (f : FnK) (hm : Monotone f)
    (hf : Measurable f) : ∃ t : StK, cost c f |x| t ≤ scK c (λ y ↦ f |y|) x μ := by
  let A := |x+μ|+|μ|
  have hrA : |x| ≤ A := by simpa [A] using abs_add_le (x+μ) (-μ)
  have hA : 0 < A := lt_trans zero_lt_one (lt_of_lt_of_le hr hrA)
  have ht : (abs μ)/A ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (abs_nonneg _) hA.le,
    (div_le_one hA).mpr (by unfold A; linarith [abs_nonneg (x+μ)])⟩
  let t : StK := ⟨_,ht⟩
  refine ⟨t,?_⟩
  unfold scK
  rw [fiK f hf (x+μ) (μ*rtK c),abs_mul,abs_of_nonneg (Real.sqrt_nonneg c)]
  apply lmK
  intro z
  apply hm
  have he : 1 - (abs μ)/A + (abs μ)/A*rtK c*z = (abs (x+μ) + abs μ * rtK c * z)/A := by
    field_simp [hA.ne']
    unfold A
    ring
  change abs x * abs (1-(abs μ)/A+(abs μ)/A*rtK c*z) ≤ _
  rw [he,abs_div,abs_of_pos hA]
  exact (mul_le_mul_of_nonneg_right hrA (div_nonneg (abs_nonneg _) hA.le)).trans_eq
    (by field_simp)

lemma bsK (c x : ℝ) (f : FnK) (hm : Monotone f) (hf : Measurable f) :
    csK c f |x| = fsK c (λ y ↦ f |y|) x := by
  by_cases h : 1 < |x|
  · simp only [csK,fsK,h,if_true]
    congr 1
    apply le_antisymm
    · refine le_iInf λ μ ↦ ?_
      obtain ⟨t,ht⟩ := domK c x μ h f hm hf
      exact iInf_le_of_le t ht
    · exact le_iInf λ t ↦ (iInf_le _ (-(t:ℝ)*x)).trans_eq (rK c x t f hf)
  · simp [csK,fsK,h]

lemma minimal (c : ℝ) (w : FnK) (hw : ∀ x, w x = fsK c w x) :
    ∀ x, value c x ≤ w x := by
  have h (n : ℕ) : ∀ x, hK c n |x| ≤ w x := by
    induction n with
    | zero => exact λ _ ↦ bot_le
    | succ n ih =>
      intro x
      rw [hK,bsK c x _ (hrK c n) (hlK c n).measurable,hw x]
      by_cases hh : 1 < |x|
      · simp only [fsK,hh,if_true]
        exact add_le_add_right (iInf_mono λ μ ↦ lmK λ z ↦ ih _) _
      · simp [fsK,hh]
  exact λ x ↦ iSup_le λ n ↦ h n x

lemma ssK : (∫ z : ℝ, z^2 ∂nK) = 1 := by
  have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [nK] using h

lemma asK (a b : ℝ) :
    (∫⁻ z, ofK ((a+b*z)^2) ∂nK) = ofK (a^2+b^2) := by
  have h0 : IsProbabilityMeasure nK := by unfold nK; infer_instance
  have hid : MemLp (λ z : ℝ => z) 2 nK := by
    exact memLp_id_gaussianReal' (μ:=0) (v:=1) 2 (by norm_num)
  have he (z : ℝ) : (a+b*z)^2 = (a^2 + (2*a*b)*z) + b^2*z^2 := by ring
  have hl := (hid.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).const_mul (2*a*b)
  have hq := hid.integrable_sq.const_mul (b^2)
  have hlin : Integrable (λ z : ℝ => a^2+2*a*b*z) nK := (integrable_const (a^2)).add hl
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [he]
    rw [integral_add hlin hq,integral_add (integrable_const (a^2)) hl,
      integral_const_mul,integral_const_mul,ssK]
    simp [nK]
  · simp_rw [he]
    exact ((integrable_const _).add hl).add hq
  · exact ae_of_all _ λ _ ↦ sq_nonneg _

def rho (c : ℝ) := c/(1+c)
def sqK (r : ℝ) := ofK (r^2)
def gmK (c : ℝ) := ofK (rho c)
def envK (c : ℝ) (k : ℕ) (r : ℝ) := min 1 (sqK r * (gmK c)^k)

lemma safe_stroke {c : ℝ} (hc : 0 < c) : ∃ t : StK, ∀ r : ℝ,
    cost c sqK r t = sqK r * gmK c := by
  have hd : 0 < 1+c := by positivity
  let t : StK := ⟨1/(1+c),⟨by positivity,(div_le_one hd).mpr (by linarith)⟩⟩
  refine ⟨t,λ r ↦ ?_⟩
  have h (z : ℝ) : (nrK c r t z)^2 =
      (r*(1-(t:ℝ))+(r*(t:ℝ)*rtK c)*z)^2 := by
    unfold nrK
    rw [mul_pow,sq_abs]; ring
  unfold cost sqK
  simp_rw [h]
  rw [asK,gmK,← ENNReal.ofReal_mul (sq_nonneg r)]
  congr 1
  simp only [t,rho,mul_pow,Real.sq_sqrt hc.le]
  field_simp [hd.ne']
  ring

lemma env_advance {c : ℝ} (t : StK)
    (ht : ∀ r, cost c sqK r t = sqK r * gmK c) (r : ℝ) (k : ℕ) :
    cost c (envK c k) r t ≤ envK c (k+1) r := by
  have : IsProbabilityMeasure nK := by unfold nK; infer_instance
  apply le_min
  · exact (lmK (λ _ ↦ min_le_left _ _)).trans_eq (by simp)
  · have hm : Measurable (λ z ↦ sqK (nrK c r t z)) := by
      unfold sqK nrK
      exact ENNReal.continuous_ofReal.measurable.comp (by fun_prop)
    calc
      cost c (envK c k) r t ≤ ∫⁻ z, sqK (nrK c r t z) * (gmK c)^k ∂nK :=
        lmK λ _ ↦ min_le_right _ _
      _ = cost c sqK r t * (gmK c)^k := lintegral_mul_const _ hm
      _ = _ := by rw [ht,pow_succ']; ac_rfl

lemma upK {c : ℝ} (hc : 0<c) (n : ℕ) (r : ℝ) :
    hK c n r ≤ ∑ k ∈ Finset.range n, envK c k r := by
  obtain ⟨t,ht⟩ := safe_stroke hc
  induction n generalizing r with
  | zero => simp [hK]
  | succ n ih =>
    by_cases h : 1<r
    · have hz : envK c 0 r = 1 := by
        simp only [envK,pow_zero,mul_one,min_eq_left_iff,sqK]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      simp only [hK, csK,h,if_true]
      rw [Finset.sum_range_succ',hz,add_comm (∑ k ∈ Finset.range n, envK c (k+1) r) 1]
      apply add_le_add_right
      apply iInf_le_of_le t
      calc
        cost c (hK c n) r t ≤ ∫⁻ z, ∑ k ∈ Finset.range n,
            envK c k (nrK c r t z) ∂nK := lmK λ z ↦ ih _
        _ = ∑ k ∈ Finset.range n, cost c (envK c k) r t := by
          apply lintegral_finsetSum
          intro k _
          unfold envK sqK nrK
          apply Measurable.min measurable_const
          exact (ENNReal.continuous_ofReal.measurable.comp (by fun_prop)).mul_const _
        _ ≤ _ := Finset.sum_le_sum λ k _ ↦ env_advance t ht r k
    · simp [hK,csK,h]

lemma bound_sum {c : ℝ} (hc : 0<c) (x : ℝ) :
    value c x ≤ ebK c x ∧ ebK c x < ∞ := by
  have hρ : gmK c < 1 := by
    unfold gmK rho
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 <| (div_lt_one (by linarith)).mpr (by linarith)
  constructor
  · apply iSup_le
    intro n
    have h := (upK hc n |x|).trans (ENNReal.sum_le_tsum (Finset.range n))
    simpa only [ebK,envK,sqK,gmK,rho,sq_abs] using h
  · calc
      ebK c x ≤ ∑' k : ℕ, sqK x * (gmK c)^k := ENNReal.tsum_le_tsum λ k ↦ min_le_right _ _
      _ = sqK x * ∑' k : ℕ, (gmK c)^k := ENNReal.tsum_mul_left
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((tsum_geometric_lt_top).mpr hρ)

end OMA.P_mo_462635

open OMA.P_mo_462635

theorem OMA.solution : type_of% @OMA.S_mo_462635.main := by
  intro c hc
  have hl : LowerSemicontinuous (rvK c) := lowerSemicontinuous_iSup (hlK c)
  have hm : Monotone (rvK c) := λ _ _ h ↦ iSup_mono λ n ↦ hrK c n h
  refine ⟨λ x ↦ ⟨(frK c |x|).trans (bsK c x _ hm hl.measurable),bound_sum hc x⟩,?_,minimal c⟩
  intro x hx
  obtain ⟨t,ht⟩ := minimum _ ((clK (c:=c) hl).comp (g:=λ t : StK => (|x|,t)) (by fun_prop))
  simp only [Function.comp_apply] at ht
  refine ⟨-(t:ℝ)*x,?_⟩
  change rvK c |x| = 1 + scK c (λ y ↦ rvK c |y|) x (-(t:ℝ)*x)
  rw [frK c |x|,csK,if_pos hx,← ht,rK c x t _ hl.measurable]
