import OMAStatements.S_mo_405292_c2
import Mathlib

open Polynomial Submodule in
theorem OMA.solution : type_of% @OMA.S_mo_405292_c2.main := by
  intro K A _ _ _ _ _ _ hdim ⟨ρ, halg, hne⟩ n
  classical
  choose p hp using halg
  have ext : ∀ {P Q : A[X]}, (∀ t : K, P.eval (algebraMap K A t) = Q.eval (algebraMap K A t)) → P = Q :=
    fun h => eq_of_infinite_eval_eq _ _ <| .mono (Set.range_subset_iff.2 h) <|
      Set.infinite_range_of_injective (algebraMap K A).injective
  let r t := ρ (.ofAdd fun _ => t)
  have hr : ∀ a t, (MvPolynomial.aeval (fun _ => X) (p a) : A[X]).eval (algebraMap K A t) = r t a := fun a t => by
    rw [hp]
    induction p a using MvPolynomial.induction_on <;> simp [*]
  let δ : A →ₐ[K] A[X] :=
    { toFun := fun a => MvPolynomial.aeval (fun _ => X) (p a)
      map_one' := ext fun t => by simp [hr]
      map_mul' := fun a b => ext fun t => by simp [hr]
      map_zero' := ext fun t => by simp [hr]
      map_add' := fun a b => ext fun t => by simp [hr]
      commutes' := fun c => ext fun t => by simp [hr] }
  have hδ : ∀ a t, (δ a).eval (algebraMap K A t) = r t a := hr
  have h0 : ∀ a, (δ a).eval 0 = a := fun a => by
    rw [← map_zero (algebraMap K A), hδ]
    exact DFunLike.congr_fun (map_one ρ) a
  have hmap : ∀ a s, (δ a).map (r s : A →+* A) = taylor (algebraMap K A s) (δ a) := fun a s => ext fun t => by
    rw [taylor_eval, ← map_add, hδ, add_comm,
      show r (s + t) a = r s (r t a) from DFunLike.congr_fun (map_mul ρ _ _) a, ← hδ a t]
    simpa using eval_map_apply (p := δ a) (r s : A →+* A) (algebraMap K A t)
  obtain ⟨a₀, ha₀⟩ : ∃ a, (δ a).natDegree ≠ 0 := by
    by_contra! h
    refine hne (MonoidHom.ext fun t => AlgEquiv.ext fun a => ?_)
    have e : t = .ofAdd fun _ => t.toAdd 0 := funext fun i => congrArg t.toAdd (Subsingleton.elim i 0)
    rw [e]
    show r (t.toAdd 0) a = a
    rw [← hδ, eq_C_of_natDegree_eq_zero (h a), eval_C, coeff_zero_eq_eval_zero, h0]
  obtain ⟨h, hh, hK⟩ : ∃ h, (∀ s, r s h = h) ∧ ∀ c : K, algebraMap K A c ≠ h := by
    by_contra! hB
    have hlead : ∀ a, ∃ c : K, algebraMap K A c = (δ a).leadingCoeff := fun a => hB _ fun s => by
      simpa [leadingCoeff_map_of_injective (f := (r s : A →+* A)) (r s).injective] using congrArg leadingCoeff (hmap a s)
    have hδ0 : ∀ a ≠ 0, δ a ≠ 0 := fun a ha e => ha (by rw [← h0 a, e, eval_zero])
    refine absurd (hdim.trans (Ring.krullDimLE_iff.1 (.mk₁' fun P hP0 hP => ?_))) (by decide)
    obtain ⟨f, hfP, hf0⟩ := exists_mem_ne_zero_of_ne_bot hP0
    have ha0 : a₀ ≠ 0 := fun e => ha₀ (by simp [e])
    have hk : 0 < (δ (f * a₀)).natDegree := by
      rw [map_mul, natDegree_mul (hδ0 f hf0) (hδ0 a₀ ha0)]
      omega
    replace hfP := P.mul_mem_right a₀ hfP
    replace hf0 := mul_ne_zero hf0 ha0
    generalize f * a₀ = f at hk hfP hf0
    let D := {n | ∃ a : A, a ≠ 0 ∧ (δ a).natDegree = n}
    choose! g hg0 hg using fun n (h : n ∈ D) => h
    let k := (δ f).natDegree
    let m r := sInf {j ∈ D | j % k = r}
    let π := (Ideal.Quotient.mkₐ K P).toLinearMap
    let S := (Finset.range k).image fun r => π (g (m r))
    have key : ∀ a, π a ∈ span K ↑S := fun a => by
      induction a using (InvImage.wf (fun a => (δ a).degree) wellFounded_lt).induction with
      | _ a ih =>
        rcases eq_or_ne a 0 with rfl | ha
        · simp
        let n := (δ a).natDegree
        have hm := Nat.sInf_mem (s := {j ∈ D | j % k = n % k}) ⟨n, ⟨a, ha, rfl⟩, rfl⟩
        have hle : m (n % k) ≤ n := Nat.sInf_le ⟨⟨a, ha, rfl⟩, rfl⟩
        obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).1 hm.2
        have hx0 := mul_ne_zero (pow_ne_zero q hf0) (hg0 _ hm.1)
        have hxn : (δ (f ^ q * g (m (n % k)))).natDegree = n := by
          rw [map_mul, map_pow, natDegree_mul (pow_ne_zero _ (hδ0 f hf0)) (hδ0 _ (hg0 _ hm.1)), natDegree_pow, hg _ hm.1,
            mul_comm, ← hq, Nat.sub_add_cancel hle]
        have hxS : π (f ^ q * g (m (n % k))) ∈ span K ↑S := by
          cases q with
          | zero =>
            rw [pow_zero, one_mul]
            exact subset_span (Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.mod_lt _ hk)))
          | succ q =>
            rw [show π _ = 0 from Ideal.Quotient.eq_zero_iff_mem.2
              (P.mul_mem_right _ (P.pow_mem_of_mem hfP _ q.succ_pos))]
            exact zero_mem _
        generalize f ^ q * g (m (n % k)) = x at hx0 hxn hxS
        obtain ⟨c, hc⟩ := hlead a
        obtain ⟨d, hd⟩ := hlead x
        have hc0 := leadingCoeff_ne_zero.2 (hδ0 a ha)
        have hd0 := leadingCoeff_ne_zero.2 (hδ0 x hx0)
        rw [← hc, _root_.map_ne_zero] at hc0
        rw [← hd, _root_.map_ne_zero] at hd0
        have hu : algebraMap K A (c / d) ≠ 0 := by simp [*]
        have := ih (a - (c / d) • x) (by
          change (δ _).degree < _
          rw [map_sub, map_smul, ← algebraMap_smul A (c / d), smul_eq_C_mul]
          refine degree_sub_lt_left ?_ (hδ0 a ha) ?_
          · rw [degree_C_mul hu, degree_eq_natDegree (hδ0 a ha), degree_eq_natDegree (hδ0 x hx0), hxn]
          · rw [leadingCoeff_mul, leadingCoeff_C, ← hc, ← hd, ← map_mul, div_mul_cancel₀ c hd0])
        simpa using add_mem this (smul_mem _ (c / d) hxS)
    have : Module.Finite K (A ⧸ P) := ⟨⟨S, eq_top_iff.2 fun y _ => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact key a⟩⟩
    exact Ideal.Quotient.maximal_of_isField _ (isField_of_isIntegral_of_isField' (Field.toIsField K))
  have hσ : ∀ g a, (∀ s, r s g = g) → δ ((δ a).eval g) = taylor g (δ a) := fun g a hg => ext fun s => by
    rw [hδ, taylor_eval, add_comm, ← taylor_eval, ← hmap]
    simpa [hg] using (eval_map_apply (p := δ a) (r s : A →+* A) g).symm
  obtain ⟨M, hM⟩ := (((finite_setOfPred_isRoot (sub_ne_zero.2 fun e : δ a₀ = C a₀ => ha₀ (by rw [e, natDegree_C]))).preimage
    (transcendental_iff_injective.1 fun hal : IsAlgebraic K h =>
      (minpoly.mem_range_of_degree_eq_one K h <| IsAlgClosed.degree_eq_one_of_irreducible K <|
        minpoly.irreducible hal.isIntegral).elim hK).injOn).image natDegree).bddAbove
  let L (t : Fin n → K) : A := aeval h (X ^ (M + 1) * ofFn n t)
  have hL : ∀ t s, r s (L t) = L t := fun t s => by rw [← aeval_algHom_apply, hh]
  let E : Multiplicative (Fin n → K) →* (A →ₐ[K] A) :=
    { toFun := fun t => ((aeval (L t.toAdd)).restrictScalars K).comp δ
      map_one' := AlgHom.ext fun a => by simp [L, h0]
      map_mul' := fun t u => AlgHom.ext fun a => by
        show _ = (δ ((δ a).eval (L u.toAdd))).eval (L t.toAdd)
        rw [hσ _ _ (hL _), taylor_eval]
        simp [L, mul_add] }
  refine ⟨(AlgEquiv.algHomUnitsEquiv K A).toMonoidHom.comp E.toHomUnits, fun a => ?_, ?_⟩
  · refine ⟨aeval (MvPolynomial.C h ^ (M + 1) * ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C h ^ (i : ℕ)) (δ a),
      fun t => ?_⟩
    change (δ a).eval (L t) = MvPolynomial.aeval (fun i => algebraMap K A (t i)) _
    rw [← aeval_algHom_apply]
    simp [L, ofFn_eq_sum_monomial, aeval_monomial]
  · rw [injective_iff_map_eq_one]
    intro t ht
    have h2 : (X ^ (M + 1) * ofFn n t.toAdd).natDegree ≤ M := hM ⟨_, by
      simpa [sub_eq_zero, L] using (show (δ a₀).eval (L t.toAdd) = a₀ from DFunLike.congr_fun ht a₀), rfl⟩
    refine toAdd_eq_zero.1 (funext fun i => ?_)
    have := coeff_eq_zero_of_natDegree_lt (h2.trans_lt (show M < i + (M + 1) by omega))
    rwa [coeff_X_pow_mul, ofFn_coeff_eq_val_of_lt _ i.2] at this
