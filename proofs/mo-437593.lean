import OMAStatements.S_mo_437593
noncomputable section
open OMA.S_mo_437593 Filter Topology Polynomial
open scoped TensorProduct
namespace MO437593

abbrev A := holomorphicGerms 1

lemma coord_analytic {n : ℕ} (i : Fin n) (x : Fin n → ℂ) :
    AnalyticAt ℂ (fun z : Fin n → ℂ => z i) x :=
  (ContinuousLinearMap.proj i : (Fin n → ℂ) →L[ℂ] ℂ).analyticAt x

def coord : A := ⟨_, _, coord_analytic 0 0, rfl⟩

def expg : A := ⟨_, _, (coord_analytic 0 0).cexp, rfl⟩

def originAlg (n : ℕ) : holomorphicGerms n →ₐ[ℂ] ℂ :=
  { Germ.valueRingHom.comp (SubsemiringClass.subtype (holomorphicGerms n)) with commutes' := fun _ => rfl }

def delta (a : A) : A ⊗[ℂ] A := a ⊗ₜ[ℂ] 1 - 1 ⊗ₜ[ℂ] a

lemma analytic_divided_exp : AnalyticAt ℂ (dslope Complex.exp 0) 0 :=
  ((Complex.differentiableOn_dslope univ_mem).2
    Complex.differentiable_exp.differentiableOn).analyticAt univ_mem

def expQuot : holomorphicGerms (1 + 1) :=
  ⟨_, _, (analytic_divided_exp.comp_of_eq ((coord_analytic 0 0).sub (coord_analytic 1 0)) (by simp)).mul
    (coord_analytic 1 0).cexp, rfl⟩

lemma exp_div : tensorToGerms 1 1 (delta expg) = tensorToGerms 1 1 (delta coord) * expQuot := by
  simp [delta, tensorToGerms]
  refine Subtype.ext (congrArg Germ.ofFun (funext fun z => ?_))
  change Complex.exp (z 0) - Complex.exp (z 1) =
    (z 0 - z 1) * (dslope Complex.exp 0 (z 0 - z 1) * Complex.exp (z 1))
  have h := sub_smul_dslope Complex.exp 0 (z 0 - z 1)
  rw [sub_zero, smul_eq_mul, Complex.exp_zero] at h
  rw [← mul_assoc, h, sub_mul, ← Complex.exp_add, sub_add_cancel, one_mul]

instance : IsDomain A := by
  have := (originAlg 1).toRingHom.domain_nontrivial
  refine @NoZeroDivisors.to_isDomain A _ _ ⟨?_⟩
  rintro ⟨_, f, hf, rfl⟩ ⟨_, g, hg, rfl⟩ h
  have an (k : (Fin 1 → ℂ) → ℂ) (hk : AnalyticAt ℂ k 0) : AnalyticAt ℂ (fun z : ℂ => k fun _ => z) 0 :=
    hk.comp_of_eq (analyticAt_pi_iff.2 fun _ => analyticAt_id) rfl
  have key (k : (Fin 1 → ℂ) → ℂ) (hk : analyticOrderAt (fun z : ℂ => k fun _ => z) 0 = ⊤) :
      (k : Germ (𝓝 (0 : Fin 1 → ℂ)) ℂ) = 0 := by
    refine Germ.coe_eq.mpr ?_
    filter_upwards [((continuous_apply 0).tendsto' (0 : Fin 1 → ℂ) 0 rfl).eventually
      (analyticOrderAt_eq_top.1 hk)] with w hw
    rwa [show (fun _ => w 0) = w from funext fun i => congrArg w (Subsingleton.elim 0 i)] at hw
  have h0 : analyticOrderAt ((fun z : ℂ => f fun _ => z) * fun z => g fun _ => z) 0 = ⊤ :=
    analyticOrderAt_eq_top.2 (((continuous_pi fun _ : Fin 1 => continuous_id).tendsto' (0 : ℂ) 0 rfl).eventually
      (Germ.coe_eq.mp (congrArg Subtype.val h)))
  rw [analyticOrderAt_mul (an f hf) (an g hg), ENat.add_eq_top] at h0
  exact h0.imp (fun h => Subtype.ext (key f h)) fun h => Subtype.ext (key g h)

def polyExp : ℂ[X][X] →+* A := eval₂RingHom (aeval coord).toRingHom expg

lemma polyExp_injective : Function.Injective polyExp := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have e : (SubsemiringClass.subtype (holomorphicGerms 1)).comp polyExp =
      (Germ.coeRingHom _).comp (RingHom.pi fun w : Fin 1 → ℂ => eval₂RingHom (evalRingHom (w 0)) (Complex.exp (w 0))) := by
    refine ringHom_ext' (ringHom_ext (fun c => ?_) ?_) ?_ <;> simp [polyExp] <;>
      exact congrArg Germ.ofFun (funext fun w => by simp)
  have hd : Differentiable ℂ fun z => p.eval₂ (evalRingHom z) (Complex.exp z) := by
    simp only [eval₂_eq_sum_range, coe_evalRingHom]
    fun_prop
  have h := congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hd.analyticAt z) analyticOnNhd_const
    (z₀ := 0) (((continuous_pi fun _ : Fin 1 => continuous_id).tendsto' (0 : ℂ) 0 rfl).eventually
      (Germ.coe_eq.mp ((RingHom.congr_fun e p).symm.trans (congrArg Subtype.val hp)))))
  refine eq_zero_of_infinite_isRoot p
    (((Set.finite_singleton (0 : ℂ)).infinite_compl.image C_injective.injOn).mono ?_)
  rintro _ ⟨w, hw, rfl⟩
  refine eq_zero_of_infinite_isRoot (p.eval (C w)) ((Set.infinite_range_of_injective
    (f := fun n : ℤ => Complex.log w + n * (2 * Real.pi * Complex.I)) fun i j hij => ?_).mono ?_)
  · simpa [Real.pi_ne_zero, Complex.I_ne_zero] using hij
  · rintro _ ⟨n, rfl⟩
    have := h (Complex.log w + n * (2 * Real.pi * Complex.I))
    rwa [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_log hw,
      eval₂_evalRingHom] at this

lemma regular_delta {F K : Type} [Field F] [Field K] [Algebra F K] (e : K)
    (he : Transcendental F e) (z : K ⊗[F] K)
    (hz : z * (e ⊗ₜ[F] 1 - 1 ⊗ₜ[F] e) = 0) : z = 0 := by
  by_contra hn
  let b := (Module.Basis.ofVectorSpace F K).baseChange K
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (b.repr.map_ne_zero_iff.mpr hn)
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset z
  let V := Submodule.span F (Prod.fst '' (s : Set (K × K)))
  have hm (n : ℕ) : e ^ n * b.coord i z ∈ V := by
    have : e ^ n • z = (1 ⊗ₜ[F] e) ^ n * z := by
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (e ⊗ₜ[F] (1 : K)) (1 ⊗ₜ[F] e) n
      rw [← sub_eq_zero, Algebra.smul_def, show algebraMap K (K ⊗[F] K) (e ^ n) = (e ⊗ₜ 1) ^ n by simp,
        ← sub_mul, hc]
      linear_combination c * hz
    rw [← smul_eq_mul, ← map_smul, this, hs, Finset.mul_sum, map_sum]
    refine V.sum_mem fun j hj => ?_
    simp [b]
    exact V.smul_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  refine he (isIntegral_of_smul_mem_submodule (⨅ n, V.comap (LinearMap.mulLeft F (e ^ n))) ?_ ?_ e ?_).isAlgebraic
  · exact (Submodule.ne_bot_iff _).2 ⟨b.coord i z, (Submodule.mem_iInf _).2 hm, hi⟩
  · exact (Submodule.fg_span (s.finite_toSet.image Prod.fst)).of_le (iInf_le_of_le 0 (by simp [V]))
  · refine fun t ht => (Submodule.mem_iInf _).2 fun n => ?_
    simpa [pow_succ, mul_assoc] using (Submodule.mem_iInf _).1 ht (n + 1)

lemma flat_relation {B C : Type} [CommRing B] [CommRing C]
    (f : B →+* C) (hf : f.Flat) (g : C →+* ℂ) (u v : B) (q : C)
    (hq : f v = f u * q)
    (hr : ∀ a b : B, a * u + b * v = 0 → g (f b) = 0) : False := by
  algebraize [f]
  obtain ⟨k, a, y, hx, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := B) (M := C)
    (f := ![u, v]) (x := ![-q, 1])
    (by rw [Fin.sum_univ_two]; show f u * -q + f v * 1 = 0; rw [hq]; ring)
  apply one_ne_zero (α := ℂ)
  rw [← map_one g, show (1 : C) = _ from hx 1, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Algebra.smul_def, map_mul]
  exact mul_eq_zero_of_left (hr (a 0 j) _ (by simpa [mul_comm] using ha j)) _

abbrev K := FractionRing A

def incl : A →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ A K

abbrev F := IntermediateField.adjoin ℂ {incl coord}

lemma transcendental_exp : Transcendental F (incl expg) := by
  rw [IntermediateField.transcendental_adjoin_iff, transcendental_iff]
  intro p hp
  obtain ⟨q, rfl⟩ := map_surjective ((incl.comp (aeval coord)).codRestrict (Algebra.adjoin ℂ {incl coord})
      fun r => aeval_algHom_apply incl coord r ▸ aeval_mem_adjoin_singleton ℂ _).toRingHom
    (fun ⟨y, hy⟩ => by
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
      exact hy.imp fun r hr => Subtype.ext ((aeval_algHom_apply ..).symm.trans hr)) p
  rw [aeval_def, eval₂_map] at hp
  have : polyExp q = 0 := IsFractionRing.injective A K <| by
    rw [map_zero]
    exact (hom_eval₂ ..).trans hp
  rw [(map_eq_zero_iff polyExp polyExp_injective).1 this, Polynomial.map_zero]

lemma map_rel {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S] (f : R →ₐ[ℂ] S)
    {a b u v : R} (h : a * u + b * v = 0) (hu : f u = 0) : f b * f v = 0 := by
  simpa [hu] using congrArg f h

def toTensor : A ⊗[ℂ] A →ₐ[ℂ] K ⊗[F] K :=
  (Algebra.TensorProduct.mapOfCompatibleSMul F ℂ ℂ K K).comp (Algebra.TensorProduct.map incl incl)

lemma toTensor_delta (a : A) : toTensor (delta a) = incl a ⊗ₜ[F] 1 - 1 ⊗ₜ[F] incl a := by
  rw [delta, map_sub toTensor]
  simp [toTensor]

lemma diag_zero (b : A ⊗[ℂ] A) (h : toTensor b = 0) : originAlg _ (tensorToGerms 1 1 b) = 0 := by
  have h1 : (originAlg _).comp (tensorToGerms 1 1) =
      (originAlg 1).comp (Algebra.TensorProduct.lmul' ℂ) := by
    apply Algebra.TensorProduct.ext'
    rintro ⟨_, a, ha, rfl⟩ ⟨_, c, hc, rfl⟩
    simp [tensorToGerms]
    rfl
  have h2 : ((Algebra.TensorProduct.lmul' F).restrictScalars ℂ).comp toTensor =
      incl.comp (Algebra.TensorProduct.lmul' ℂ) :=
    Algebra.TensorProduct.ext' fun a c => by simp [toTensor]
  have h3 : Algebra.TensorProduct.lmul' ℂ b = 0 := IsFractionRing.injective A K <| by
    rw [map_zero]
    exact (AlgHom.congr_fun h2 b).symm.trans (by simp [h])
  exact (AlgHom.congr_fun h1 b).trans (by simp [h3])

end MO437593

open MO437593

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437593.main) := by
  intro h
  refine flat_relation _ (h 1 1) (originAlg (1 + 1)).toRingHom
    (delta coord) (delta expg) expQuot exp_div fun a b hab => ?_
  have hh := map_rel toTensor hab <| (toTensor_delta _).trans <| sub_eq_zero.mpr <|
    Algebra.TensorProduct.tmul_one_eq_one_tmul (A := K) (B := K)
      (⟨_, IntermediateField.mem_adjoin_simple_self ℂ (incl coord)⟩ : F)
  rw [toTensor_delta] at hh
  exact diag_zero b (regular_delta (incl expg) transcendental_exp (toTensor b) hh)

end
