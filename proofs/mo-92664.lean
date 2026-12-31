import OMAStatements.S_mo_92664

/-!
# Isotropic matrix Fisher entropy extremal
A pointwise relative entropy inequality gives the entropy optimum and, by
translating the center, strict Fréchet optimality. A continuous density
supported in a small neighborhood supplies the concentration bound without
special functions. Four half-turn translates give the exact feasible cutoff.
-/

section
open Set MeasureTheory Matrix InformationTheory Real OMA.S_mo_92664
namespace RotationEntropy

instance : IsTopologicalGroup G where
  continuous_inv := continuous_induced_rng.2 continuous_subtype_val.matrix_transpose
instance : CompactSpace G := isCompact_iff_compactSpace.1 <|
  (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (-1:ℝ)) (b := 1)).of_isClosed_subset
    (show IsClosed (G : Set M) from isClosed_unitary.inter
      (show IsClosed {A : M | A.det = 1} from isClosed_eq continuous_id.matrix_det continuous_const))
    fun _ hA i _ j _ => abs_le.1 (entry_norm_bound_of_unitary hA.1 i j)

variable {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

lemma norm_sq (y : G) : ∑ i, ∑ j, (y.1 i j)^2 = 3 := by
  have h i : ∑ j, (y.1 i j)^2 = 1 := by
    simpa [mul_apply,sq] using congr($((mem_orthogonalGroup_iff I ℝ).1 y.2.1) i i)
  simp [h]

lemma cost_cont (x : G) : Continuous (cost x) := continuous_finsetSum _ fun i _ =>
  continuous_finsetSum _ fun j _ => (continuous_const.sub (continuous_subtype_val.matrix_elem i j)).pow 2
@[simp] lemma cost_self (x : G) : cost x x = 0 := by simp [cost]

lemma cost_pos {x g : G} (hne : x ≠ g) : 0 < cost x g :=
  (show 0 ≤ cost x g by unfold cost; positivity).lt_of_ne' fun h => hne <| Subtype.ext <| Matrix.ext fun i j => by
    simp (disch := intros; positivity) [cost,Finset.sum_eq_zero_iff_of_nonneg,sub_eq_zero] at h
    exact h i j

lemma cost_left (h x g : G) : cost (h*x) (h*g) = cost x g := by
  have t (x g : G) : cost x g = 6-2*(x⁻¹*g).1.trace := by
    have a := norm_sq x
    have b := norm_sq g
    change _ = 6-2*(x.1.transpose*g.1).trace
    simp [cost,trace,mul_apply,Fin.sum_univ_three] at *
    linarith
  rw [t,t]; group

lemma center_free (f : ℝ → ℝ) (x y : G) : ∫ g, f (cost x g) ∂μ = ∫ g, f (cost y g) ∂μ := by
  rw [← integral_mul_left_eq_self _ (x*y⁻¹)]
  congr 1; funext g
  rw [← cost_left (x*y⁻¹) y g,inv_mul_cancel_right]

def turn (i : I) : G := ⟨diagonal fun j => if i=j then 1 else -1, by
  rw [mem_specialOrthogonalGroup_iff,mem_orthogonalGroup_iff,diagonal_transpose,diagonal_mul_diagonal,
    det_diagonal,Fin.prod_univ_three,← diagonal_one]
  exact ⟨congrArg _ (funext fun j => by split_ifs <;> norm_num),by fin_cases i <;> simp⟩⟩

lemma turn_ne (x : G) (i : I) : x*turn i ≠ x := fun h => by
  have := congrArg (fun a : G => a.1 (i+1) (i+1)) (mul_eq_left.1 h)
  norm_num [turn] at this

lemma four_center (x g : G) : cost x g+∑ i, cost (x*turn i) g=24 := by
  have a := norm_sq x
  have b := norm_sq g
  simp [cost,turn,mul_diagonal,Fin.sum_univ_three] at *
  linarith

lemma cost_int {ν : Measure G} [IsFiniteMeasure ν] {p : G → ℝ} (hp : Integrable p ν) (x : G) :
    Integrable (fun g => cost x g * p g) ν :=
  integrableOn_univ.1 (hp.integrableOn.continuousOn_mul (cost_cont x).continuousOn isCompact_univ)

lemma four_sum {ν : Measure G} [IsFiniteMeasure ν] {p : G → ℝ} (hp : Integrable p ν) (x : G) :
    risk ν p x+∑ i, risk ν p (x*turn i) = 24*∫ g, p g ∂ν := by
  unfold risk
  rw [← integral_finsetSum _ (fun i _ => cost_int hp _),← integral_add (cost_int hp _)
    (integrable_finsetSum _ fun i _ => cost_int hp _),← integral_const_mul]
  simp_rw [← Finset.sum_mul,← add_mul,four_center]

lemma feasible_lt {ν : Measure G} [IsFiniteMeasure ν] {p : G → ℝ} (hp : Integrable p ν)
    (h1 : ∫ g, p g ∂ν = 1) {x : G} (hc : ∀ y, y≠x → risk ν p x < risk ν p y) : risk ν p x < 6 := by
  have h i := hc _ (turn_ne x i)
  have a := four_sum hp x
  rw [Fin.sum_univ_three,h1] at a
  linarith [h 0,h 1,h 2]

lemma uniform_risk (x : G) : ∫ g, cost x g ∂μ = 6 := by
  have h i : ∫ g, cost (x*turn i) g ∂μ = ∫ g, cost x g ∂μ := center_free id _ _
  have a := four_sum (integrable_const (μ:=μ) (1:ℝ)) x
  simp [risk,h] at a
  linarith

lemma cont_int {f : G → ℝ} (h : Continuous f) : Integrable f μ :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)
lemma weight_cont (b : ℝ) (x : G) : Continuous (weight b x) := (continuous_const.mul (cost_cont x)).rexp
lemma partition_pos (b : ℝ) (x : G) : 0 < partition μ b x := integral_exp_pos (cont_int (weight_cont b x))
lemma fisher_cont (b : ℝ) (x : G) : Continuous (fisher μ b x) := (weight_cont b x).div_const _
lemma fisher_pos (b : ℝ) (x g : G) : 0 < fisher μ b x g := div_pos (exp_pos _) (partition_pos b x)
lemma fisher_density (b : ℝ) (x : G) : Density μ (fisher μ b x) :=
  ⟨.of_forall fun g => (fisher_pos b x g).le,cont_int (fisher_cont b x),by
    simp only [fisher,integral_div]; exact div_self (partition_pos b x).ne'⟩
lemma log_fisher (b : ℝ) (x g : G) : log (fisher μ b x g) = -b*cost x g-log (partition μ b x) := by
  rw [fisher,weight,log_div (exp_pos _).ne' (partition_pos _ _).ne',log_exp]

lemma cross_terms (b : ℝ) (x : G) {p : G → ℝ} (hp : Density μ p) :
    Integrable (fun g => p g*log (fisher μ b x g)) μ ∧
    ∫ g, p g*log (fisher μ b x g) ∂μ = -b*risk μ p x-log (partition μ b x) := by
  have eq (g : G) : p g*log (fisher μ b x g) = -b*(cost x g*p g)-log (partition μ b x)*p g := by
    rw [log_fisher]; ring
  simp_rw [eq]
  have a := (cost_int hp.2.1 x).const_mul (-b)
  have c := hp.2.1.const_mul (log (partition μ b x))
  exact ⟨a.sub c,by rw [integral_sub a c,integral_const_mul,integral_const_mul,hp.2.2,mul_one,risk]⟩

/-- The entropy gap includes the linear cost difference for unequal moments. -/
lemma gibbs_gap (b : ℝ) (x : G) {p : G → ℝ} (hp : Density μ p)
    (hi : Integrable (fun g => p g*log (p g)) μ) :
    ∫ g, p g*log (fisher μ b x g) ∂μ ≤ ∫ g, p g*log (p g) ∂μ ∧
    (∫ g, p g*log (p g) ∂μ = ∫ g, p g*log (fisher μ b x g) ∂μ ↔ p =ᵐ[μ] fisher μ b x) := by
  have hq := fisher_density (μ:=μ) b x
  have hc := (cross_terms b x hp).1
  let f := (fun g => p g*log (p g))-(fun g => p g*log (fisher μ b x g))-p+fisher μ b x
  have h := (hi.sub hc).sub hp.2.1
  have hfi : Integrable f μ := h.add hq.2.1
  have eq : ∫ g, f g ∂μ = (∫ g, p g*log (p g) ∂μ)-∫ g, p g*log (fisher μ b x g) ∂μ := by
    rw [integral_add' h hq.2.1,integral_sub' (hi.sub hc) hp.2.1,integral_sub' hi hc,hp.2.2,hq.2.2,sub_add_cancel]
  have point : ∀ᵐ g ∂μ, 0 ≤ f g ∧ (f g=0 ↔ p g=fisher μ b x g) := by
    filter_upwards [hp.1] with g hg
    have hpos := fisher_pos (μ:=μ) b x g
    have hpq := div_nonneg hg hpos.le
    have e : f g = fisher μ b x g*klFun (p g/fisher μ b x g) := by
      rcases eq_or_ne (p g) 0 with h|h
      · simp [f,h,klFun_apply]
      · simp [f,klFun_apply,log_div h hpos.ne']; field_simp; ring
    simp [e,mul_nonneg hpos.le (klFun_nonneg hpq),hpos.ne',klFun_eq_zero_iff hpq,div_eq_one_iff_eq hpos.ne']
  have hn : 0 ≤ᵐ[μ] f := point.mono fun _ h => h.1
  rw [← sub_nonneg,← sub_eq_zero,← eq]
  exact ⟨integral_nonneg_of_ae hn,(integral_eq_zero_iff_of_nonneg_ae hn hfi).trans
    (Filter.eventually_congr (point.mono fun _ h => h.2))⟩

lemma entropy_optimal (b : ℝ) (x : G) {p : G → ℝ} (hp : Density μ p)
    (hv : risk μ p x = risk μ (fisher μ b x) x) :
    entropy μ p ≤ entropy μ (fisher μ b x) ∧
      (entropy μ p = entropy μ (fisher μ b x) ↔ p =ᵐ[μ] fisher μ b x) := by
  obtain ⟨hi',e⟩ := cross_terms b x (fisher_density (μ:=μ) b x)
  rw [← hv,← (cross_terms b x hp).2] at e
  by_cases hi : Integrable (fun g => p g*log (p g)) μ
  · simp only [entropy,if_pos hi,if_pos hi',EReal.coe_le_coe_iff,EReal.coe_eq_coe_iff,neg_le_neg_iff,neg_inj,e]
    exact gibbs_gap b x hp hi
  · simp only [entropy,if_neg hi,if_pos hi',bot_le,true_and]
    exact iff_of_false (EReal.bot_ne_coe _) fun h => hi (hi'.congr (h.mono fun g h => by simp only [h]))

lemma unique_center {b : ℝ} (hb : 0 < b) (x y : G) (hxy : y ≠ x) :
    risk μ (fisher μ b x) x < risk μ (fisher μ b x) y := by
  have hq := fisher_density (μ:=μ) b x
  obtain ⟨hn,he⟩ := gibbs_gap b y hq (cross_terms b x hq).1
  have e : partition μ b y = partition μ b x := center_free (fun c => exp (-b*c)) y x
  have ne : ¬ fisher μ b x =ᵐ[μ] fisher μ b y := fun h => by
    have := congrArg log (congrFun (Measure.eq_of_ae_eq h (fisher_cont b x) (fisher_cont b y)) x)
    rw [log_fisher,log_fisher,cost_self,e] at this
    nlinarith [mul_pos hb (cost_pos hxy)]
  have := hn.lt_of_ne fun h => ne (he.1 h.symm)
  rw [(cross_terms b y hq).2,(cross_terms b x hq).2,e] at this
  nlinarith

lemma moment_inj (x : G) {a b : ℝ} (h : risk μ (fisher μ a x) x = risk μ (fisher μ b x) x) : a = b := by
  have h1 := entropy_optimal b x (fisher_density a x) h
  have e := Measure.eq_of_ae_eq (h1.2.1 (h1.1.antisymm (entropy_optimal a x (fisher_density b x) h.symm).1))
    (fisher_cont a x) (fisher_cont b x)
  have h0 := congrArg log (congrFun e x)
  have h2 := congrArg log (congrFun e (x*turn 0))
  simp only [log_fisher,cost_self] at h0 h2
  exact mul_right_cancel₀ (cost_pos (turn_ne x 0).symm).ne' (by linarith)

lemma moment_cont (x : G) : Continuous fun b => risk μ (fisher μ b x) x := by
  have h {f : G → ℝ} (hf : Continuous f) : Continuous fun b => ∫ g, f g*weight b x g ∂μ := by
    have := cost_cont x
    simpa using continuous_parametric_integral_of_continuous (μ:=μ)
      (f:=fun b g => f g*weight b x g) (by unfold weight; fun_prop) isCompact_univ
  simp only [risk,fisher,← mul_div_assoc,integral_div]
  exact (h (cost_cont x)).div (by simpa [partition] using h (f:=fun _ => 1) continuous_const)
    fun b => (partition_pos b x).ne'

lemma prescribed (x : G) {v : ℝ} (hv : 0<v) (h6 : v<6) :
    ∃ b : ℝ, 0<b ∧ risk μ (fisher μ b x) x=v := by
  let w := fun g => max 0 (v/2-cost x g)
  have hw : Continuous w := continuous_const.max (continuous_const.sub (cost_cont x))
  have hz : 0<∫ g, w g ∂μ := integral_pos_of_integrable_nonneg_nonzero hw (cont_int hw)
    (fun _ => le_max_left ..) (x:=x) (by simp [w,hv])
  let p := fun g => w g/∫ g, w g ∂μ
  have hc : Continuous p := hw.div_const _
  have hn g : 0≤p g := div_nonneg (le_max_left ..) hz.le
  have hm : ∫ g, p g ∂μ=1 := by simp only [p,integral_div]; exact div_self hz.ne'
  have hp : Density μ p := ⟨.of_forall hn,cont_int hc,hm⟩
  have hr : risk μ p x ≤ v/2 := by
    refine (integral_mono (g:=fun g => v/2*p g) (cost_int (cont_int hc) x) ((cont_int hc).const_mul _)
      fun g => ?_).trans_eq (by rw [integral_const_mul,hm,mul_one])
    rcases le_total (cost x g) (v/2) with h|h
    · exact mul_le_mul_of_nonneg_right h (hn g)
    · simp [p,w,max_eq_left (sub_nonpos.2 h)]
  let k := ∫ g, p g*log (p g) ∂μ
  let b := (|k|+1)/(v/2)
  have hb : 0<b := by positivity
  have big : b*(v/2) = |k|+1 := div_mul_cancel₀ _ (by positivity)
  have hq := fisher_density (μ:=μ) b x
  have h1 := (gibbs_gap b x hp (cont_int (continuous_mul_log.comp hc))).1
  have h2 := (gibbs_gap 0 x hq (cross_terms b x hq).1).1
  have h0 : partition μ 0 x=1 := by simp [partition,weight]
  rw [(cross_terms b x hp).2] at h1
  rw [(cross_terms 0 x hq).2,(cross_terms b x hq).2,h0,log_one] at h2
  have hsmall : risk μ (fisher μ b x) x < v := lt_of_mul_lt_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_left hr hb.le,le_abs_self k]) hb.le
  have hz6 : risk μ (fisher μ 0 x) x=6 := by simp [risk,fisher,weight,partition,uniform_risk]
  obtain ⟨c,hc,eq⟩ := intermediate_value_Ioo' hb.le (moment_cont x).continuousOn ⟨hsmall,hz6 ▸ h6⟩
  exact ⟨c,hc.1,eq⟩

end RotationEntropy

open RotationEntropy

theorem OMA.solution : type_of% @OMA.S_mo_92664.main := by
  refine ⟨⟨.haarMeasure ⊤,⟨Measure.haarMeasure_self⟩,inferInstance⟩,
    fun μ _ _ x v hv => ⟨⟨fun h6 => ?_,fun ⟨b,hb,_⟩ => ?_⟩,fun ν _ h => ?_⟩⟩
  · obtain ⟨b,hb,hm⟩ := prescribed (μ:=μ) x hv h6
    exact ⟨b,⟨hb,hm,fisher_density b x,unique_center hb x,fun p hp h => entropy_optimal b x hp (h.trans hm.symm)⟩,
      fun a ha => moment_inj x (ha.2.1.trans hm.symm)⟩
  · rw [← hb.2.1]
    exact feasible_lt hb.2.2.1.2.1 hb.2.2.1.2.2 hb.2.2.2.1
  · simpa [lawRisk,risk] using feasible_lt (ν:=ν) (x:=x) (integrable_const (1:ℝ)) (by simp)
      (by simpa [lawRisk,risk] using h)
end
