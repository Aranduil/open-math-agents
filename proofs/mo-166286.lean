import OMAStatements.S_mo_166286

open Polynomial NumberField

namespace OMA.Helper

variable {K : Type*} [Field K] [NumberField K]

lemma discr_fin_cast {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (x : B) {m m' : ℕ}
    (h : m = m') :
    Algebra.discr A (fun i : Fin m => x ^ (i : ℕ)) = Algebra.discr A (fun i : Fin m' => x ^ (i : ℕ)) := by
  subst h; rfl

lemma discr_cast {n : ℕ} (p : Fin n → 𝓞 K) :
    ((Algebra.discr ℤ p : ℤ) : ℚ) = Algebra.discr ℚ (fun i => (p i : K)) := by
  rw [Algebra.discr_def, Algebra.discr_def,
    show ((Algebra.traceMatrix ℤ p).det : ℚ) = (Int.castRingHom ℚ) (Algebra.traceMatrix ℤ p).det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply, eq_intCast]
  rw [Algebra.coe_trace_int]
  norm_cast

lemma span_top_of_discr {n : ℕ} (hn : Module.finrank ℚ K = n) (p : Fin n → 𝓞 K)
    (hp : Algebra.discr ℤ p = NumberField.discr K) :
    Submodule.span ℤ (Set.range p) = ⊤ := by
  have hr : Module.finrank ℤ (𝓞 K) = n := by rw [RingOfIntegers.rank, hn]
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 K) hr
  have hpv : p = Matrix.vecMul b ((b.toMatrix p).map (algebraMap ℤ (𝓞 K))) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Module.Basis.toMatrix_apply]
    conv_lhs => rw [← b.sum_repr (p j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_comm]
  have hd := Algebra.discr_of_matrix_vecMul b (b.toMatrix p)
  rw [← hpv, hp, NumberField.discr_eq_discr K b] at hd
  have h1 : (b.toMatrix p).det ^ 2 = 1 :=
    mul_right_cancel₀ (NumberField.discr_ne_zero K) (by rw [one_mul]; exact hd.symm)
  have hu : IsUnit (b.det p) := by
    rw [Module.Basis.det_apply]
    exact isUnit_iff_exists_inv.2 ⟨(b.toMatrix p).det, by rw [← sq]; exact h1⟩
  exact ((b.is_basis_iff_det).2 hu).2

omit [NumberField K] in
lemma adjoin_top_of_span {n : ℕ} (a : 𝓞 K)
    (h : Submodule.span ℤ (Set.range (fun i : Fin n => a ^ (i : ℕ))) = ⊤) :
    Algebra.adjoin ℤ ({a} : Set (𝓞 K)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span ℤ (Set.range (fun i : Fin n => a ^ (i : ℕ))) :=
    h ▸ Submodule.mem_top
  have hle : Submodule.span ℤ (Set.range (fun i : Fin n => a ^ (i : ℕ))) ≤
      Subalgebra.toSubmodule (Algebra.adjoin ℤ ({a} : Set (𝓞 K))) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Subalgebra.pow_mem (Algebra.adjoin ℤ ({a} : Set (𝓞 K)))
      (Algebra.subset_adjoin (Set.mem_singleton a)) _
  exact hle hx

lemma discr_powers (a : 𝓞 K) (hdeg : (minpoly ℤ a).natDegree = Module.finrank ℚ K) :
    Algebra.discr ℤ (fun i : Fin (minpoly ℤ a).natDegree => a ^ (i : ℕ)) =
      Polynomial.discr (minpoly ℤ a) := by
  set g := minpoly ℤ a with hg
  set n := g.natDegree with hn
  set α : K := (a : K) with hα
  have hαint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  have hgmon : g.Monic := minpoly.monic (RingOfIntegers.isIntegral a)
  have hmin : minpoly ℚ α = g.map (algebraMap ℤ ℚ) := by
    rw [hg, ← minpoly.algebraMap_eq RingOfIntegers.coe_injective a]
    exact minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe a)
  have hdegQ : (minpoly ℚ α).natDegree = Module.finrank ℚ K := by
    rw [hmin, hgmon.natDegree_map]; exact hdeg
  have htop : Algebra.adjoin ℚ {α} = ⊤ := by
    have := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ α).2 hdegQ
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hαint.isAlgebraic, this,
      IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop hαint htop
  have hgen : pb.gen = α := PowerBasis.ofAdjoinEqTop_gen hαint htop
  have hdim : pb.dim = n := pb.finrank.symm.trans hdeg.symm
  have hnpos : 0 < n := minpoly.natDegree_pos (RingOfIntegers.isIntegral a)
  have e1 : ((Algebra.discr ℤ (fun i : Fin n => a ^ (i : ℕ)) : ℤ) : ℚ) =
      Algebra.discr ℚ pb.basis := by
    rw [discr_cast, PowerBasis.coe_basis, hgen, discr_fin_cast α hdim]
    congr 1
  set G : ℂ[X] := g.map (algebraMap ℤ ℂ) with hG
  have hGdeg : G.natDegree = n := hgmon.natDegree_map _
  set F : ℂ → ℂ := fun y => (derivative G).eval y with hF
  have hGroots_nodup : G.roots.Nodup := by
    have hsep : (minpoly ℚ α).Separable := Algebra.IsSeparable.isSeparable ℚ α
    have := hsep.map (f := algebraMap ℚ ℂ)
    rw [hmin, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this
    exact nodup_roots this
  have hm : (minpoly ℚ pb.gen).aroots ℂ = G.roots := by
    rw [hgen, hmin, aroots_def, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have e2 : algebraMap ℚ ℂ (Algebra.discr ℚ pb.basis) =
      (-1) ^ (n * (n - 1) / 2) * (G.roots.map F).prod := by
    rw [Algebra.discr_powerBasis_eq_norm, map_mul, Algebra.norm_eq_prod_embeddings ℚ ℂ, ← hdeg]
    simp only [map_pow, map_neg, map_one]
    congr 1
    rw [Fintype.prod_equiv pb.liftEquiv' _ (fun y => F y)]
    · rw [Finset.prod_mem_multiset _ _ F (fun _ => rfl), hm, Finset.prod_eq_multiset_prod,
        Multiset.toFinset_val, hGroots_nodup.dedup]
    · intro σ
      rw [PowerBasis.liftEquiv'_apply_coe, ← Polynomial.aeval_algHom_apply, hgen, hmin,
        derivative_map, aeval_map_algebraMap, hF, hG, derivative_map]
      exact (eval_map_algebraMap _ _).symm
  have e3 : (-1 : ℂ) ^ (n * (n - 1) / 2) * ((Polynomial.discr g : ℤ) : ℂ) =
      (G.roots.map F).prod := by
    have hdp : 0 < g.degree := by
      rw [degree_eq_natDegree hgmon.ne_zero]; exact_mod_cast hnpos
    have h := congrArg (algebraMap ℤ ℂ) (resultant_deriv hdp)
    rw [← resultant_map_map, ← derivative_map] at h
    have h2 := resultant_eq_prod_eval G (derivative G) (n - 1)
      (by have := natDegree_derivative_le G; omega) (IsAlgClosed.splits G)
    rw [hGdeg, (hgmon.map (algebraMap ℤ ℂ)).leadingCoeff] at h2
    rw [h2] at h
    simp [hgmon.leadingCoeff] at h
    rw [hF, ← h]
  have key : ((Algebra.discr ℤ (fun i : Fin n => a ^ (i : ℕ)) : ℤ) : ℂ) =
      ((Polynomial.discr g : ℤ) : ℂ) := by
    have : ((Algebra.discr ℤ (fun i : Fin n => a ^ (i : ℕ)) : ℤ) : ℂ) =
        algebraMap ℚ ℂ (((Algebra.discr ℤ (fun i : Fin n => a ^ (i : ℕ)) : ℤ) : ℚ)) := by simp
    rw [this, e1, e2, ← e3, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  exact_mod_cast key

end OMA.Helper

open OMA.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_166286.main := by
  intro K _ _ f hf hirr ⟨e⟩
  have hfQ : f.map (algebraMap ℤ ℚ) ≠ 0 := (hf.map _).ne_zero
  have hn : Module.finrank ℚ K = f.natDegree := by
    rw [← e.toLinearEquiv.finrank_eq, (AdjoinRoot.powerBasis hfQ).finrank,
      AdjoinRoot.powerBasis_dim, hf.natDegree_map]
  have part1 : ∀ a : 𝓞 K, OMA.S_mo_166286.gpCheck f.natDegree (NumberField.discr K)
      (minpoly ℤ a) = true ↔ Algebra.adjoin ℤ ({a} : Set (𝓞 K)) = ⊤ := by
    intro a
    unfold OMA.S_mo_166286.gpCheck
    rw [decide_eq_true_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have hd := discr_powers a (h1.trans hn.symm)
      rw [h2] at hd
      exact adjoin_top_of_span a (span_top_of_discr (h1.trans hn.symm).symm _ hd)
    · intro htop
      let pb := PowerBasis.ofAdjoinEqTop' (RingOfIntegers.isIntegral a) htop
      have hdim : pb.dim = (minpoly ℤ a).natDegree := rfl
      have hgen : pb.gen = a := PowerBasis.ofAdjoinEqTop'_gen _ _
      have hdeg : (minpoly ℤ a).natDegree = Module.finrank ℚ K := by
        rw [← hdim, ← pb.finrank, RingOfIntegers.rank]
      refine ⟨hdeg.trans hn, ?_⟩
      rw [← discr_powers a hdeg, ← NumberField.discr_eq_discr K pb.basis, PowerBasis.coe_basis,
        hgen]
      exact discr_fin_cast a hdim.symm
  refine ⟨part1, fun b => ⟨?_, ?_⟩⟩
  · rintro ⟨B, c, hc⟩
    simp only [OMA.S_mo_166286.gpStage, Finset.mem_filter] at hc
    exact ⟨_, (part1 _).1 hc.2⟩
  · rintro ⟨a, ha⟩
    set v := b.equivFun a with hv
    set S : ℕ := ∑ j, (v j).natAbs with hS
    have hle : ∀ i, (v i).natAbs ≤ S := fun i =>
      Finset.single_le_sum (f := fun j => (v j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    refine ⟨S, fun i => ⟨(v i + S).toNat, ?_⟩, ?_⟩
    · have := hle i; omega
    · simp only [OMA.S_mo_166286.gpStage, Finset.mem_filter, Finset.mem_univ, true_and]
      have hfun : (fun i => (((v i + (S : ℤ)).toNat : ℕ) : ℤ) - (S : ℤ)) = v := by
        funext i; have := hle i; omega
      have hfa : b.equivFun.symm (fun i => (((v i + (S : ℤ)).toNat : ℕ) : ℤ) - (S : ℤ)) = a := by
        rw [hfun, hv, LinearEquiv.symm_apply_apply]
      rw [hfa]
      exact (part1 a).2 ha
