import OMAStatements.S_mo_112010

/-! The radial bridge area is strictly convex in one independent Gaussian midpoint. Invert its interval sublevels and differentiate the resulting normal masses. Credit: @seionwon. -/
open Set MeasureTheory ProbabilityTheory Filter OMA.S_mo_112010
open scoped ENNReal NNReal Topology Interval unitInterval
noncomputable section
open OMA.S_mo_112010 renaming normal → nW, environment → envW, brownBridge → brW, tent → tW, residual → resW, nonzeroMid → nzW, horizontal → hoW, transverse → trW, point → pW, area → ar, areaLaw → lawA, sectionCDF → cdfW
open intervalIntegral renaming integral_lt_integral_of_continuousOn_of_le_of_exists_lt → ltW, integral_const_mul → cW
open MeasureTheory renaming IsProbabilityMeasure → prW, measure_mono_null → mmW
open MeasureTheory.MeasureSpace renaming volume → vW

namespace OMA.P_mo_112010

alias conT := continuous_const

lemma ctB : Continuous (λ p : Paths × ℝ => brW p.1 p.2) := by
  unfold brW
  fun_prop

lemma pairC (a b : ℝ) : (⟨a,b⟩ : ℂ) = (a:ℂ)+(b:ℂ)*Complex.I := by
  apply Complex.ext <;> simp

section
variable (x y : ℝ) (D : Data)
lemma ctP (z : ℝ) :
    Continuous (λ t ↦ pW x y D z t) := by
  have hw (i : Fin 3) : Continuous (brW (D.2.1 i)) := ctB.comp (conT.prodMk continuous_id)
  unfold pW hoW trW resW tW
  simp only [pairC]
  fun_prop

lemma maA : Measurable (λ p : Data×ℝ => ar x y p.1 p.2) := by
  have hpr (i : Fin 3) : Measurable (λ p : (Data×ℝ)×ℝ => p.1.1.2.1 i) := by fun_prop
  have hm (i : Fin 3) : Measurable (λ p : (Data×ℝ)×ℝ => brW (p.1.1.2.1 i) p.2) :=
    ctB.measurable.comp ((hpr i).prodMk measurable_snd)
  have hmid : Measurable nzW := Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id
  have ang : Measurable (cosine x y) := by unfold cosine; split <;> fun_prop
  have allm : Measurable (λ p : (Data×ℝ)×ℝ => ‖pW x y p.1.1 p.1.2 p.2‖) := by
    have hfixed (i : Fin 3) : Measurable (λ p : (Data×ℝ)×ℝ => brW (p.1.1.2.1 i) (1/2)) :=
      ctB.measurable.comp ((hpr i).prodMk measurable_const)
    unfold pW hoW trW resW tW
    simp only [pairC]
    fun_prop
  simp only [ar,intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  exact allm.stronglyMeasurable.integral_prod_right'.measurable

lemma mixP (u v a b t : ℝ) (hab : a+b=1) :
    pW x y D (a*u+b*v) t = a • pW x y D u t + b • pW x y D v t := by
  apply Complex.ext <;> simp only [pW,Complex.add_re,Complex.add_im,Complex.real_smul,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  · linear_combination -(hoW x y D t)*hab
  · linear_combination -(trW x y D t)*hab

lemma midT : 0 < trW x y D (1/2) := by
  have h : nzW D.2.2 ≠ 0 := by unfold nzW; split <;> simp_all
  have ht : tW (1/2)=1 := by norm_num [tW]
  unfold trW resW
  simp only [ht,one_mul,sub_self,zero_add]
  apply Real.sqrt_pos.mpr
  positivity

lemma mixS {u v : ℂ} {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (him : u.im=v.im) (hn : 0<u.im) (hne : u.re ≠ v.re) :
    ‖a • u+b • v‖ < a*‖u‖+b*‖v‖ := by
  have hnot : ¬ SameRay ℝ (a • u) (b • v) := by
    rintro (h | h | ⟨c,d,hc,hd,he⟩)
    · exact (smul_ne_zero ha.ne' (show u ≠ 0 by rintro rfl; simp at hn)) h
    · exact (smul_ne_zero hb.ne' (show v ≠ 0 by rintro rfl; simp at him; linarith)) h
    · have hi := congrArg Complex.im he
      have hr := congrArg Complex.re he
      simp [Complex.real_smul, ← him, ← mul_assoc] at hi hr
      have eq := hi.resolve_right hn.ne'
      rw [← eq] at hr
      exact hne (mul_left_cancel₀ (mul_pos hc ha).ne' hr)
  simpa [norm_smul,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb] using norm_add_lt_of_not_sameRay hnot

lemma stA : StrictConvexOn ℝ univ (ar x y D) := by
  refine ⟨convex_univ,?_⟩
  intro u _ v _ hne a b ha hb hab
  let P := pW x y D
  have hc (z : ℝ) : Continuous (λ t ↦ ‖P z t‖) := (ctP _ _ _ _).norm
  change (∫ t in (0:ℝ)..1, ‖P (a*u+b*v) t‖) < a * (∫ t in (0:ℝ)..1, ‖P u t‖) + b*(∫ t in (0:ℝ)..1, ‖P v t‖)
  rw [← cW,← cW,← intervalIntegral.integral_add (f:=λ t ↦ a*‖P u t‖) (g:=λ t ↦ b*‖P v t‖)
    ((conT.mul (hc u)).intervalIntegrable _ _) ((conT.mul (hc v)).intervalIntegrable _ _)]
  apply ltW zero_lt_one (hc _).continuousOn
    (((conT.mul (hc u)).add (conT.mul (hc v))).continuousOn)
  · intro t _
    rw [show P (a*u+b*v) t = _ from mixP x y D u v a b t hab]
    simpa [norm_smul,Real.norm_eq_abs,abs_of_pos ha,abs_of_pos hb] using norm_add_le (a • P u t) (b • P v t)
  · refine ⟨1/2,by norm_num,?_⟩
    rw [show P (a*u+b*v) (1/2) = _ from mixP x y D u v a b _ hab]
    apply mixS (u:=pW x y D u (1/2)) (v:=pW x y D v (1/2)) ha hb rfl (midT _ _ _)
    simpa [P,pW,tW] using hne

end

lemma cmpA (x y a : ℝ) (D : Data) : IsCompact {z | ar x y D z ≤ a} := by
  let P := pW x y D
  have hc (z : ℝ) : Continuous (λ t ↦ ‖P z t‖) := (ctP _ _ _ _).norm
  have htent : Continuous tW := by unfold tW; fun_prop
  let K := ∫ t in (0:ℝ)..1, tW t
  have hnon (t : ℝ) (ht : t∈Icc 0 1) : 0≤tW t := by
    unfold tW; rw [sub_nonneg, abs_le]; constructor <;> linarith [ht.1,ht.2]
  have hk : 0 < K := by
    have h := ltW (f:=λ _ ↦ (0:ℝ))
      (g:=tW) zero_lt_one conT.continuousOn htent.continuousOn
      (λ t ht ↦ hnon t ⟨ht.1.le,ht.2⟩) ⟨1/2,by norm_num,by norm_num [tW]⟩
    simpa [K] using h
  have bound (z : ℝ) : K*|z| ≤ ar x y D z+ar x y D 0 := by
    change (∫ t in (0:ℝ)..1, tW t)*|z| ≤ (∫ t in (0:ℝ)..1, ‖P z t‖)+(∫ t in (0:ℝ)..1, ‖P 0 t‖)
    rw [← intervalIntegral.integral_mul_const,← intervalIntegral.integral_add ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
    apply intervalIntegral.integral_mono_on zero_le_one ((htent.mul conT).intervalIntegrable _ _)
      (((hc _).add (hc _)).intervalIntegrable _ _)
    intro t ht
    have id : P z t - P 0 t = ((tW t*z : ℝ):ℂ) := by apply Complex.ext <;> simp [P,pW]
    have ineq := norm_sub_le (P z t) (P 0 t)
    simpa [id,abs_mul,abs_of_nonneg (hnon t ht)] using ineq
  let M := (a+ar x y D 0)/K
  have hsub : {z | ar x y D z ≤ a} ⊆ Icc (-M) M := by
    intro z hz
    apply abs_le.mp
    apply (le_div_iff₀ hk).mpr
    rw [mul_comm]
    exact (bound z).trans (by change ar x y D z ≤ a at hz; linarith)
  have hac : Continuous (ar x y D) := continuousOn_univ.mp ((stA x y D).convexOn.continuousOn isOpen_univ)
  exact isCompact_Icc.of_isClosed_subset (isClosed_le hac conT) hsub

lemma invN {f : ℝ→ℝ} {S B : Set ℝ} {k : ℝ} (hk : 0<k)
    (h : ∀ x∈S, ∀ y∈S, k*|x-y| ≤ |f x-f y|) (hB : vW B=0) :
    vW (S ∩ f ⁻¹' B)=0 := by
  let T := S ∩ f ⁻¹' B
  have hi : InjOn f S := by
    intro x hx y hy he
    have hh := h x hx y hy
    rw [he,sub_self,abs_zero] at hh
    simpa [sub_eq_zero] using nonpos_of_mul_nonpos_right hh hk
  let inv := Function.invFunOn f S
  have hl : LipschitzOnWith (⟨1/k,(one_div_pos.mpr hk).le⟩ : ℝ≥0) inv (f '' T) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    unfold inv
    rw [hi.leftInvOn_invFunOn hx.1,hi.leftInvOn_invFunOn hy.1]
    simp only [Real.dist_eq,one_div]
    exact (le_inv_mul_iff₀ hk).mpr (h x hx.1 y hy.1)
  have him : vW (f '' T)=0 := mmW (by rintro _ ⟨x,hx,rfl⟩; exact hx.2) hB
  have hh := hl.hausdorffMeasure_image_le (d:=1) (by norm_num)
  simp only [hausdorffMeasure_real,him,mul_zero,nonpos_iff_eq_zero] at hh
  exact mmW (s:=T) (t:=inv '' (f '' T)) (λ x hx ↦ ⟨f x,⟨x,hx,rfl⟩,hi.leftInvOn_invFunOn hx.1⟩) hh

lemma nullR {f : ℝ→ℝ} (hc : ConvexOn ℝ univ f) {m : ℝ}
    (hm : ∀ x, m<x → f m<f x) {B : Set ℝ} (hB : vW B=0) :
    vW (Ioi m ∩ f ⁻¹' B)=0 := by
  let b (n : ℕ) := m+1/(n+1:ℝ)
  have hb (n : ℕ) : m<b n := lt_add_of_pos_right _ (by positivity)
  have part (n : ℕ) : vW (Ici (b n) ∩ f ⁻¹' B)=0 := by
    let k := (f (b n)-f m)/(b n-m)
    have hk : 0<k := div_pos (sub_pos.mpr (hm _ (hb n))) (sub_pos.mpr (hb n))
    apply invN hk _ hB
    have step (x y : ℝ) (hx : b n≤x) (hy : x<y) : k*(y-x) ≤ f y-f x := by
      have h0 := hc.slope_mono_adjacent (mem_univ m) (mem_univ y) ((hb n).trans_le hx) hy
      have h1 : k ≤ (f x-f m)/(x-m) := by
        rcases hx.eq_or_lt with rfl|hlt
        · rfl
        · exact hc.secant_mono_aux2 (mem_univ _) (mem_univ _) (hb n) hlt
      exact (le_div_iff₀ (sub_pos.mpr hy)).mp (h1.trans h0)
    intro x hx y hy
    rcases lt_trichotomy x y with h | rfl | h
    · rw [abs_sub_comm x,abs_sub_comm (f x),abs_of_pos (sub_pos.mpr h)]
      exact (step x y hx h).trans (le_abs_self _)
    · simp
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le)]
      exact (step y x hy h).trans (le_abs_self _)
  refine mmW ?_ (measure_iUnion_null part)
  rintro x ⟨hx,hB⟩
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (show m<x from hx))
  exact mem_iUnion.mpr ⟨n,⟨by change m+1/(n+1:ℝ) ≤ x; linarith,hB⟩⟩

lemma secN {f : ℝ→ℝ} (hs : StrictConvexOn ℝ univ f)
    (hc : ∀ a, IsCompact {z | f z≤a}) {B : Set ℝ} (hB : vW B=0) : vW (f ⁻¹' B)=0 := by
  have hf : Continuous f := continuousOn_univ.mp (hs.convexOn.continuousOn isOpen_univ)
  obtain ⟨m,hm,hmin⟩ := (hc (f 0)).exists_isMinOn ⟨0,show f 0≤f 0 from le_rfl⟩ hf.continuousOn
  have hall : IsMinOn f univ m := by
    intro z _
    by_cases hz : f z≤f 0
    · exact hmin hz
    · exact (show f m≤f 0 from hm).trans (le_of_not_ge hz)
  have strict (z : ℝ) (hz : z≠m) : f m<f z := by
    refine (hall (mem_univ z)).lt_of_ne ?_
    intro he
    have hmz : IsMinOn f univ z := by intro w hw; rw [←he]; exact hall hw
    exact hz (hs.eq_of_isMinOn hmz hall (mem_univ _) (mem_univ _))
  have hr := nullR hs.convexOn (λ z hz ↦ strict z hz.ne') hB
  have hneg : ConvexOn ℝ univ (λ z : ℝ => f (-z)) := by
    simpa [Function.comp_def] using hs.convexOn.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  have hleft := nullR hneg (m:=-m) (λ z hz ↦ by rw [neg_neg]; exact strict _ (by linarith)) hB
  have hL := (Measure.measurePreserving_neg (vW : Measure ℝ)).quasiMeasurePreserving.preimage_null hleft
  refine mmW ?_ (measure_union_null (measure_union_null (measure_singleton m) hr) hL)
  intro z hz
  rcases lt_trichotomy m z with h | rfl | h
  · exact Or.inl (Or.inr ⟨h,hz⟩)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr ⟨neg_lt_neg h,by simpa using hz⟩

instance : prW nW := by unfold nW; infer_instance
instance {W : Measure Paths} [prW W] : prW (envW W) := by
  unfold envW
  infer_instance

lemma sectA (x y a : ℝ) (D : Data) :
    cdfW (ar x y D) a = nW {z | ar x y D z ≤ a} := by
  classical
  let f := ar x y D
  let S := {z | f z≤a}
  have hc : IsCompact S := cmpA x y a D
  have hv : Convex ℝ S := by simpa [S,f] using (stA x y D).convexOn.convex_le a
  unfold cdfW
  change (if S.Nonempty then nW (Icc (sInf S) (sSup S)) else 0) = nW S
  split_ifs with h
  · apply congrArg nW
    apply Set.Subset.antisymm
    · exact hv.ordConnected.out (hc.sInf_mem h) (hc.sSup_mem h)
    · intro z hz
      exact ⟨(hc.isGLB_sInf h).1 hz,(hc.isLUB_sSup h).1 hz⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty]

lemma acA (x y : ℝ) (W : Measure Paths) [prW W] :
    lawA x y W ≪ vW := by
  refine Measure.AbsolutelyContinuous.mk λ B hm hB ↦ ?_
  unfold lawA
  rw [Measure.map_apply (maA _ _) hm,Measure.prod_apply ((maA x y) hm)]
  have hn : nW ≪ vW := gaussianReal_absolutelyContinuous 0 (by norm_num : (1/4:ℝ≥0) ≠ 0)
  have hz (D : Data) : nW ((ar x y D) ⁻¹' B)=0 :=
    hn (secN (stA x y D) (λ a ↦ cmpA x y a D) hB)
  change (∫⁻ D, nW ((ar x y D) ⁻¹' B) ∂envW W)=0
  simp [hz]

lemma winM (x y l u : ℝ) (W : Measure Paths) [prW W] (h : l≤u) :
    (∫⁻ D, cdfW (ar x y D) u - cdfW (ar x y D) l ∂envW W) =
      lawA x y W (Ioc l u) := by
  unfold lawA
  rw [Measure.map_apply (maA x y) measurableSet_Ioc,Measure.prod_apply ((maA x y) measurableSet_Ioc)]
  apply lintegral_congr
  intro D
  rw [sectA,sectA]
  let f := ar x y D
  have hc : Continuous f := continuousOn_univ.mp ((stA x y D).convexOn.continuousOn isOpen_univ)
  have incl : {z | f z≤l} ⊆ {z | f z≤u} := λ _ hz ↦ hz.trans h
  have hset : f ⁻¹' Ioc l u = {z | f z≤u} \ {z | f z≤l} := by ext z; simp [and_comm]
  change nW {z | f z≤u} - nW {z | f z≤l} = nW (f ⁻¹' Ioc l u)
  rw [hset,measure_sdiff incl (hc.measurable measurableSet_Iic).nullMeasurableSet (measure_ne_top _ _)]

end OMA.P_mo_112010

open OMA.P_mo_112010

theorem OMA.solution : type_of% @OMA.S_mo_112010.main := by
  intro x y W _ _ hW
  have := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let μ := lawA x y W
  have : prW μ := Measure.isProbabilityMeasure_map (maA x y).aemeasurable
  have hac : μ ≪ vW := acA x y W
  have : NullSingletonClass μ := ⟨λ z ↦ hac (measure_singleton z)⟩
  have hh : density x y W =ᵐ[vW] μ.rnDeriv vW := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv μ vW] with a ha
    have hr (n : ℕ) : 0<radius n := by dsimp [radius]; positivity
    have ht : Tendsto radius atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall hr⟩
    refine Tendsto.limsup_eq ((ha.comp ht).congr λ n ↦ ?_)
    change μ (Metric.closedBall a (radius n)) / vW (Metric.closedBall a (radius n)) = _
    rw [Real.volume_closedBall,Real.closedBall_eq_Icc,winM _ _ _ _ _ (by linarith [hr n])]
    rw [measure_congr (Ioc_ae_eq_Icc (μ:=μ)).symm]
  exact ⟨(withDensity_congr_ae hh).trans (Measure.withDensity_rnDeriv_eq μ vW hac),inferInstance⟩
