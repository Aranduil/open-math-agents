import OMAStatements.S_mo_250386

-- Problem: Two ways a manifold can have little symmetry
-- Upstream: formal-conjectures statements/mo-250386.lean:0 (declaration OMA.S_mo_250386.main)
-- Credit: @magician-blue
-- Source: proofs/mo-454133.lean (Piola identity and determinant derivative lemmas)


section -- P1
namespace M250386
open MeasureTheory Filter Topology Set
open scoped ContDiff

/-! ### Part 0: Small utility lemmas -/

lemma contDiff_finsetProd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} (s : Finset ι) {n : WithTop ℕ∞} (f : ι → E → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | insert a s ha ih =>
    have heq : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x := by
      ext x; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma differentiableAt_finsetProd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma matrix_det_eq_sum_row {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) :
    M.det = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin N, M i (σ i) := by
  rw [← Matrix.det_transpose , Matrix.det_apply ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rfl

lemma matrix_adjugate_eq_sum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (j i : Fin N) :
    M.adjugate j i =
      ∑ σ : Equiv.Perm (Fin N),
        if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r ∈ Finset.univ.erase           i, M r (σ r) else 0 := by
  rw [Matrix.adjugate_apply , matrix_det_eq_sum_row]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi_val : M.updateRow i (Pi.single j 1) i (σ i) = if σ i = j then 1 else 0 := by
    simp [Matrix.updateRow_self , Pi.single_apply]
  have hrest : ∏ r ∈ Finset.univ.erase           i, M.updateRow i (Pi.single j 1) r (σ r) =
      ∏ r ∈ Finset.univ.erase           i, M r (σ r) :=
    Finset.prod_congr rfl fun r hr => by rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hr)]
  rw [hi_val, hrest]
  split_ifs <;> ring

lemma hasFDerivAt_prodMk_const {N : ℕ} (t : ℝ) (x : Fin N → ℝ) :
    HasFDerivAt (fun y : Fin N → ℝ => (t, y)) (ContinuousLinearMap.inr ℝ ℝ (Fin N → ℝ)) x := by
  have h1 : HasFDerivAt (fun _ : Fin N → ℝ => t) (0 : (Fin N → ℝ) →L[ℝ] ℝ) x :=
    hasFDerivAt_const t x
  have h2 : HasFDerivAt (fun y : Fin N → ℝ => y) (ContinuousLinearMap.id ℝ (Fin N → ℝ)) x :=
    hasFDerivAt_id x
  have hprod := h1.prodMk h2
  have heq : (0 : (Fin N → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin N → ℝ)) =
      ContinuousLinearMap.inr ℝ ℝ (Fin N → ℝ) := by
    ext v <;> simp
  rwa [heq] at hprod


/-! ### Part 3: Piola identity, Jacobi derivative formula, and homotopy invariance -/

/-- Partial derivative of `f : (Fin N → ℝ) → ℝ` along coordinate `j`. -/
noncomputable def partialDeriv {N : ℕ} (f : (Fin N → ℝ) → ℝ) (j : Fin N) (x : Fin N → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single j 1)

lemma hasDerivAt_update_coord {N : ℕ} (f : (Fin N → ℝ) → ℝ) (j : Fin N) (x : Fin N → ℝ)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun u => f (Function.update x j u)) (partialDeriv f j x) (x j) := by
  have hupd : HasDerivAt (fun u : ℝ => Function.update x j u) (Pi.single j (1 : ℝ)) (x j) := by
    have heq : (fun u : ℝ => Function.update x j u) =
        fun u => x + (u - x j) • Pi.single j (1 : ℝ) := by
      ext u i
      by_cases hij : i = j
      · subst hij; simp
      · simp [Function.update_of_ne hij, Pi.single_eq_of_ne hij]
    rw [heq]
    have h1 : HasDerivAt (fun u : ℝ => (u - x j) • Pi.single (M := fun _ => ℝ) j (1 : ℝ))
        ((1 : ℝ) • Pi.single (M := fun _ => ℝ) j (1 : ℝ)) (x j) :=
      ((hasDerivAt_id' (x j)).sub_const (x j)).smul_const (Pi.single (M := fun _ => ℝ) j (1 : ℝ))
    have h2 : HasDerivAt (fun u : ℝ => x + (u - x j) • Pi.single (M := fun _ => ℝ) j (1 : ℝ))
        (0 + (1 : ℝ) • Pi.single (M := fun _ => ℝ) j (1 : ℝ)) (x j) :=
      (hasDerivAt_const (x j) x).fun_add h1
    simpa only [zero_add, one_smul] using h2
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    simpa [Function.update_eq_self ] using hf.hasFDerivAt
  exact hf'.comp_hasDerivAt (x j) hupd

/-- Schwarz symmetry of mixed partial derivatives for `C^∞` functions on `E`. -/
lemma fderiv_partial_comm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (p v w : E) :
    fderiv ℝ (fun q => fderiv ℝ g q v) p w = fderiv ℝ (fun q => fderiv ℝ g q w) p v := by
  have hsymm : IsSymmSndFDerivAt ℝ g p :=
    (hg.contDiffAt).isSymmSndFDerivAt (by
      have h2 : minSmoothness ℝ 2 ≤ ((2 : ℕ) : WithTop ℕ∞) := by simp
      exact h2.trans (WithTop.coe_le_coe.mpr le_top))
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) p :=
    ((hg.contDiffAt).fderiv_right (m := (1 : ℕ)) (by
      have : ((1 : ℕ) : WithTop ℕ∞) + 1 = ((2 : ℕ) : WithTop ℕ∞) := by norm_cast
      rw [this]; exact WithTop.coe_le_coe.mpr le_top)).differentiableAt (by simp)
  have hv : fderiv ℝ (fun q => fderiv ℝ g q v) p =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) p) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hdiff.hasFDerivAt).fderiv
  have hw : fderiv ℝ (fun q => fderiv ℝ g q w) p =
      (ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ g) p) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp p hdiff.hasFDerivAt).fderiv
  rw [hv, hw]
  exact hsymm.eq w v

/-- **Piola identity**: for any `C^∞` map `h : (Fin N → ℝ) → (Fin N → ℝ)` with Jacobian matrix
`J x i j = ∂_j h_i (x)`, for every row `i : Fin N`, `∑ j, ∂_j (adjugate (J x) j i) = 0`. -/
lemma piola_identity {N : ℕ} (h : (Fin N → ℝ) → (Fin N → ℝ))
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (x : Fin N → ℝ) (i : Fin N) :
    ∑ j : Fin N, partialDeriv (fun y => (LinearMap.toMatrix' (fderiv ℝ h y).toLinearMap).adjugate j i) j x = 0 := by
  let J : (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
    fun y => LinearMap.toMatrix' (fderiv ℝ h y).toLinearMap
  have hJ_entry : ∀ y r c, J y r c = partialDeriv (fun z => h z r) c y := by
    intro y r c
    dsimp only [J]
    rw [LinearMap.toMatrix'_apply]
    change fderiv ℝ h y (Pi.single c 1) r = fderiv ℝ (fun z => h z r) y (Pi.single c 1)
    have hdiff : DifferentiableAt ℝ h y := (hh.differentiable (by simp)) y
    have hproj : HasFDerivAt (fun z => h z r)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) r).comp (fderiv ℝ h y)) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) r).hasFDerivAt.comp y hdiff.hasFDerivAt
    rw [hproj.fderiv]; rfl
  have hJ_smooth : ∀ r c, ContDiff ℝ (⊤ : ℕ∞) (fun y => J y r c) := by
    intro r c
    let eval_rc : ((Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) r).comp
        (ContinuousLinearMap.apply ℝ (Fin N → ℝ) (Pi.single c 1))
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y => eval_rc (fderiv ℝ h y)) :=
      eval_rc.contDiff.comp (hh.fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast))
    have heq : (fun y => J y r c) = fun y => eval_rc (fderiv ℝ h y) := by
      ext y; simp [J, eval_rc, LinearMap.toMatrix'_apply]
    rwa [heq]
  have hJ_diff : ∀ y r c, DifferentiableAt ℝ (fun z => J z r c) y :=
    fun y r c => (hJ_smooth r c).differentiable (by simp) y
  have hderiv_adj : ∀ j : Fin N,
      partialDeriv (fun y => (J y).adjugate j i) j x =
      ∑ σ : Equiv.Perm (Fin N),
        if σ i = j then
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ s ∈ Finset.univ.erase           i,
              partialDeriv (fun y => J y s (σ s)) j x *
                ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r)
        else 0 := by
    intro j
    have hfun : (fun y => (J y).adjugate j i) =
        fun y => ∑ σ : Equiv.Perm (Fin N),
          if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ r ∈ Finset.univ.erase           i, J y r (σ r) else 0 :=
      funext fun y => matrix_adjugate_eq_sum (J y) j i
    have hterm_deriv : ∀ σ : Equiv.Perm (Fin N),
        HasDerivAt (fun u =>
          if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ r ∈ Finset.univ.erase           i, J (Function.update x j u) r (σ r) else 0)
          (if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ s ∈ Finset.univ.erase           i,
              partialDeriv (fun y => J y s (σ s)) j x *
                ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r) else 0) (x j) := by
      intro σ
      by_cases hσ : σ i = j
      · simp only [hσ, ↓reduceIte]
        have hprod := HasDerivAt.finsetProd (u := Finset.univ.erase           i)
          (f := fun r u => J (Function.update x j u) r (σ r))
          (f' := fun r => partialDeriv (fun y => J y r (σ r)) j x)
          (fun r _ => hasDerivAt_update_coord (fun y => J y r (σ r)) j x (hJ_diff x r (σ r)))
        simpa [Function.update_eq_self , mul_comm] using
          (hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ))
      · simp only [hσ, ↓reduceIte]
        exact hasDerivAt_const (x j) 0
    have hsum_deriv : HasDerivAt (fun u => (J (Function.update x j u)).adjugate j i)
        (∑ σ : Equiv.Perm (Fin N),
          if σ i = j then
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∑ s ∈ Finset.univ.erase           i,
                partialDeriv (fun y => J y s (σ s)) j x *
                  ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r)
          else 0) (x j) := by
      have h1 := HasDerivAt.fun_sum (u := Finset.univ ) fun σ _ => hterm_deriv σ
      simpa [← matrix_adjugate_eq_sum] using h1
    have hdiff_adj : DifferentiableAt ℝ (fun y => (J y).adjugate j i) x := by
      rw [hfun]
      refine DifferentiableAt.fun_sum fun σ _ => ?_
      split_ifs
      · exact (differentiableAt_finsetProd (Finset.univ.erase           i) (fun r y => J y r (σ r)) x
          fun r _ => hJ_diff x r (σ r)).const_mul _
      · exact differentiableAt_const 0
    exact (hasDerivAt_update_coord _ j x hdiff_adj).unique hsum_deriv
  change ∑ j : Fin N, partialDeriv (fun y => (J y).adjugate j i) j x = 0
  simp_rw [hderiv_adj]
  rw [Finset.sum_comm ]
  have hcollapse : ∀ σ : Equiv.Perm (Fin N),
      (∑ j : Fin N, if σ i = j then
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ s ∈ Finset.univ.erase           i,
              partialDeriv (fun y => J y s (σ s)) j x *
                ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r)
        else 0) =
      ∑ s ∈ Finset.univ.erase           i,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          partialDeriv (fun y => J y s (σ s)) (σ i) x *
            ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r) := by
    intro σ
    rw [Finset.sum_ite_eq Finset.univ (σ i), if_pos (Finset.mem_univ _), Finset.mul_sum ]
    refine Finset.sum_congr rfl fun s _ => by ring
  simp_rw [hcollapse]
  rw [Finset.sum_comm ]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hsi : s ≠ i := Finset.ne_of_mem_erase hs
  let F : Equiv.Perm (Fin N) → ℝ := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      partialDeriv (fun y => J y s (σ s)) (σ i) x *
        ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r)
  have hF_swap : ∀ σ : Equiv.Perm (Fin N), F (σ * Equiv.swap i s) = -F σ := by
    intro σ
    have hsign : ((Equiv.Perm.sign (σ * Equiv.swap i s) : ℤ) : ℝ) = -((Equiv.Perm.sign σ : ℤ) : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hsi.symm]
      push_cast
      ring
    have hsw_i : (σ * Equiv.swap i s) i = σ s := by simp
    have hsw_s : (σ * Equiv.swap i s) s = σ i := by simp
    have hsw_r : ∀ r ∈ (Finset.univ.erase           i).erase s, (σ * Equiv.swap i s) r = σ r := by
      intro r hr
      have hrs : r ≠ s := Finset.ne_of_mem_erase hr
      have hri : r ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
      simp [Equiv.swap_apply_of_ne_of_ne hri hrs]
    have hprod_eq : ∏ r ∈ (Finset.univ.erase           i).erase s, J x r ((σ * Equiv.swap i s) r) =
        ∏ r ∈ (Finset.univ.erase           i).erase s, J x r (σ r) :=
      Finset.prod_congr rfl fun r hr => by rw [hsw_r r hr]
    have hcomm : partialDeriv (fun y => J y s (σ i)) (σ s) x =
        partialDeriv (fun y => J y s (σ s)) (σ i) x := by
      have hs_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y => h y s) :=
        (contDiff_apply ℝ ℝ s).comp hh
      have heq1 : (fun y => J y s (σ i)) = fun y => fderiv ℝ (fun z => h z s) y (Pi.single (σ i) 1) :=
        funext fun y => hJ_entry y s (σ i)
      have heq2 : (fun y => J y s (σ s)) = fun y => fderiv ℝ (fun z => h z s) y (Pi.single (σ s) 1) :=
        funext fun y => hJ_entry y s (σ s)
      dsimp only [partialDeriv]
      rw [heq1, heq2]
      exact fderiv_partial_comm hs_smooth x (Pi.single (σ i) 1) (Pi.single (σ s) 1)
    dsimp only [F]
    rw [hsign, hsw_i, hsw_s, hprod_eq, hcomm]
    ring
  have hsum_eq : ∑ σ : Equiv.Perm (Fin N), F σ = ∑ σ : Equiv.Perm (Fin N), F (σ * Equiv.swap i s) := by
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i s)) _ _ fun σ => ?_
    simp
  have hneg : ∑ σ : Equiv.Perm (Fin N), F σ = -(∑ σ : Equiv.Perm (Fin N), F σ) := by
    calc ∑ σ : Equiv.Perm (Fin N), F σ
        = ∑ σ : Equiv.Perm (Fin N), F (σ * Equiv.swap i s) := hsum_eq
      _ = ∑ σ : Equiv.Perm (Fin N), -F σ := Finset.sum_congr rfl fun σ _ => hF_swap σ
      _ = -(∑ σ : Equiv.Perm (Fin N), F σ) := Finset.sum_neg_distrib F
  linarith

/-- **Jacobi's derivative formula** for a smooth matrix family `M : ℝ → Matrix (Fin N) (Fin N) ℝ`:
`HasDerivAt (fun s => (M s).det) (∑ i, ∑ j, (M t).adjugate j i * M' i j) t`. -/
lemma hasDerivAt_det_matrix {N : ℕ} {M : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {M' : Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M' i j) t) :
    HasDerivAt (fun s => (M s).det) (∑ i : Fin N, ∑ j : Fin N, (M t).adjugate j i * M' i j) t := by
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      HasDerivAt (fun s => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin N, M s i (σ i))
        (((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin N, M' i (σ i) * ∏ r ∈ Finset.univ.erase           i, M t r (σ r)) t := by
    intro σ
    have hprod := HasDerivAt.finsetProd (u := Finset.univ )
      (f := fun i s => M s i (σ i)) (f' := fun i => M' i (σ i)) (fun i _ => hM i (σ i))
    simpa [mul_comm] using hprod.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ ) fun σ _ => hterm σ
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s => matrix_det_eq_sum_row (M s))).congr_deriv ?_
  symm
  calc ∑ i : Fin N, ∑ j : Fin N, (M t).adjugate j i * M' i j
      = ∑ i : Fin N, ∑ j : Fin N,
          (∑ σ : Equiv.Perm (Fin N),
            if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (M' i j * ∏ r ∈ Finset.univ.erase           i, M t r (σ r)) else 0) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [matrix_adjugate_eq_sum (M t) j i, Finset.sum_mul ]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> ring
    _ = ∑ i : Fin N, ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (M' i (σ i) * ∏ r ∈ Finset.univ.erase           i, M t r (σ r)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm ]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_ite_eq Finset.univ (σ i), if_pos (Finset.mem_univ _)]
    _ = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : Fin N, M' i (σ i) * ∏ r ∈ Finset.univ.erase           i, M t r (σ r) := by
        rw [Finset.sum_comm ]
        refine Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum ]


/-! ### Time derivative of the Jacobian determinant is a divergence -/

/-- Jacobian matrix of `H (t, ·)`. -/
noncomputable def Jm {N : ℕ} (H : ℝ × (Fin N → ℝ) → (Fin N → ℝ)) (t : ℝ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := LinearMap.toMatrix' (fderiv ℝ (fun y => H (t, y)) x).toLinearMap

/-- The vector field `adj(DH_t) ∂_t H`. -/
noncomputable def Wf {N : ℕ} (H : ℝ × (Fin N → ℝ) → (Fin N → ℝ)) (t : ℝ) (x : Fin N → ℝ) :
    Fin N → ℝ := fun j => ∑ i, (Jm H t x).adjugate j i * fderiv ℝ (fun p => H p i) (t, x) (1, 0)

lemma Jm_det {N : ℕ} (H : ℝ × (Fin N → ℝ) → (Fin N → ℝ)) (t : ℝ) (x : Fin N → ℝ) :
    (Jm H t x).det = (fderiv ℝ (fun y => H (t, y)) x).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']; rfl

lemma Jm_eq {N : ℕ} {H : ℝ × (Fin N → ℝ) → (Fin N → ℝ)} (hH : ContDiff ℝ (⊤ : ℕ∞) H) (t x i j) :
    Jm H t x i j = fderiv ℝ (fun p : ℝ × (Fin N → ℝ) => H p i) (t, x) (0, Pi.single j 1) := by
  dsimp only [Jm]
  rw [LinearMap.toMatrix'_apply]
  change fderiv ℝ (fun y => H (t, y)) x (Pi.single j 1) i = _
  have hHdiff : DifferentiableAt ℝ H (t, x) := hH.differentiable (by simp) (t, x)
  have hcomp : HasFDerivAt (fun y => H (t, y))
      ((fderiv ℝ H (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin N → ℝ))) x :=
    hHdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_const t x)
  have hcomp_i : HasFDerivAt (fun p : ℝ × (Fin N → ℝ) => H p i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).comp (fderiv ℝ H (t, x))) (t, x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasFDerivAt.comp (t, x) hHdiff.hasFDerivAt
  rw [hcomp.fderiv, hcomp_i.fderiv]
  rfl

lemma contDiff_comp_i {N : ℕ} {H : ℝ × (Fin N → ℝ) → (Fin N → ℝ)} (hH : ContDiff ℝ (⊤ : ℕ∞) H) (i) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × (Fin N → ℝ) => H q i) := (contDiff_apply ℝ ℝ i).comp hH

lemma contDiff_fderiv_app {N : ℕ} {H : ℝ × (Fin N → ℝ) → (Fin N → ℝ)} (hH : ContDiff ℝ (⊤ : ℕ∞) H) (i v) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ (fun q : ℝ × (Fin N → ℝ) => H q i) p v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
    ((contDiff_comp_i hH i).fderiv_right (m := (⊤ : ℕ∞)) (by norm_cast))

lemma contDiff_Jm {N : ℕ} {H : ℝ × (Fin N → ℝ) → (Fin N → ℝ)} (hH : ContDiff ℝ (⊤ : ℕ∞) H) (i j) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin N → ℝ) => Jm H p.1 p.2 i j) := by
  rw [show (fun p : ℝ × (Fin N → ℝ) => Jm H p.1 p.2 i j) =
    fun p => fderiv ℝ (fun q : ℝ × (Fin N → ℝ) => H q i) p (0, Pi.single j 1) from
      funext fun p => Jm_eq hH p.1 p.2 i j]
  exact contDiff_fderiv_app hH i _

lemma contDiff_adj {N : ℕ} {H : ℝ × (Fin N → ℝ) → (Fin N → ℝ)} (hH : ContDiff ℝ (⊤ : ℕ∞) H) (j i) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin N → ℝ) => (Jm H p.1 p.2).adjugate j i) := by
  rw [show (fun p : ℝ × (Fin N → ℝ) => (Jm H p.1 p.2).adjugate j i) =
      fun p => ∑ σ : Equiv.Perm (Fin N), if σ i = j then ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ r ∈ Finset.univ.erase i, Jm H p.1 p.2 r (σ r) else 0 from
    funext fun p => matrix_adjugate_eq_sum (Jm H p.1 p.2) j i]
  refine ContDiff.sum fun σ _ => ?_
  split_ifs
  · exact contDiff_const.mul (contDiff_finsetProd (Finset.univ.erase i)
      (fun r (p : ℝ × (Fin N → ℝ)) => Jm H p.1 p.2 r (σ r)) fun r _ => contDiff_Jm hH r (σ r))
  · exact contDiff_const

lemma contDiff_Wf {N : ℕ} {H : ℝ × (Fin N → ℝ) → (Fin N → ℝ)} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin N → ℝ) => Wf H p.1 p.2) :=
  contDiff_pi.2 fun j => ContDiff.sum fun i _ => (contDiff_adj hH j i).mul (contDiff_fderiv_app hH i _)

lemma contDiff_slice {N : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × (Fin N → ℝ) → F} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => f (t, y)) := hf.comp (contDiff_const.prodMk contDiff_id)

/-- `∂_t det(DH_t) = div(adj(DH_t) ∂_t H)`. -/
theorem hasDerivAt_det_Jm {N : ℕ} {H : ℝ × (Fin N → ℝ) → (Fin N → ℝ)} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    (t : ℝ) (x : Fin N → ℝ) :
    HasDerivAt (fun s => (Jm H s x).det) (∑ j, partialDeriv (fun y => Wf H t y j) j x) t := by
  have hdtJ : ∀ i j, HasDerivAt (fun s => Jm H s x i j)
      (partialDeriv (fun y => fderiv ℝ (fun p => H p i) (t, y) (1, 0)) j x) t := by
    intro i j
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × (Fin N → ℝ) => Jm H p.1 p.2 i j) (t, x) :=
      (contDiff_Jm hH i j).differentiable (by simp) (t, x)
    have hins : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Fin N → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    refine (hdiff.hasFDerivAt.comp_hasDerivAt t hins).congr_deriv ?_
    rw [show (fun p : ℝ × (Fin N → ℝ) => Jm H p.1 p.2 i j) =
      fun p => fderiv ℝ (fun q : ℝ × (Fin N → ℝ) => H q i) p (0, Pi.single j 1) from
        funext fun p => Jm_eq hH p.1 p.2 i j, fderiv_partial_comm (contDiff_comp_i hH i)]
    have hd : DifferentiableAt ℝ (fun p => fderiv ℝ (fun q => H q i) p (1, 0)) (t, x) :=
      (contDiff_fderiv_app hH i _).differentiable (by simp) (t, x)
    have hcomp := hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_const t x)
    change _ = fderiv ℝ ((fun p => fderiv ℝ (fun q => H q i) p (1, 0)) ∘ fun y => (t, y)) x
      (Pi.single j 1)
    rw [hcomp.fderiv]
    simp
  refine (hasDerivAt_det_matrix hdtJ).congr_deriv ?_
  have hW : ∀ j, partialDeriv (fun y => Wf H t y j) j x =
      ∑ i, (partialDeriv (fun y => (Jm H t y).adjugate j i) j x * fderiv ℝ (fun p => H p i) (t, x) (1, 0) +
        (Jm H t x).adjugate j i * partialDeriv (fun y => fderiv ℝ (fun p => H p i) (t, y) (1, 0)) j x) := by
    intro j
    have h1 : ∀ i, HasFDerivAt (fun y => (Jm H t y).adjugate j i) _ x := fun i =>
      ((contDiff_slice (contDiff_adj hH j i) t).differentiable (by simp) x).hasFDerivAt
    have h2 : ∀ i, HasFDerivAt (fun y => fderiv ℝ (fun p => H p i) (t, y) (1, 0)) _ x := fun i =>
      ((contDiff_slice (contDiff_fderiv_app hH i _) t).differentiable (by simp) x).hasFDerivAt
    have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (h1 i).fun_mul (h2 i)
    unfold partialDeriv Wf
    rw [h3.fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hW, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i => partialDeriv (fun y => (Jm H t y).adjugate j i) j x * _)]
  have h0 : ∑ i, ∑ j, partialDeriv (fun y => (Jm H t y).adjugate j i) j x *
      fderiv ℝ (fun p => H p i) (t, x) (1, 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_mul]
    have := piola_identity (fun y => H (t, y)) (contDiff_slice hH t) x i
    unfold Jm
    rw [this, zero_mul]
  rw [h0, zero_add, Finset.sum_comm]

end M250386
end -- P1

section -- P2
namespace M250386
open MeasureTheory Filter Topology Set MulAction
open scoped ContDiff Manifold

/-! ### Quotients of `ℝⁿ` by a free, properly discontinuous, smooth, volume preserving action -/

/-- The orbit space. -/
abbrev Mq (n : ℕ) (Γ : Type) [Group Γ] [MulAction Γ (Fin n → ℝ)] : Type :=
  Quotient (orbitRel Γ (Fin n → ℝ))

/-- The projection. -/
abbrev pr (n : ℕ) (Γ : Type) [Group Γ] [MulAction Γ (Fin n → ℝ)] : (Fin n → ℝ) → Mq n Γ :=
  Quotient.mk _

/-- Smooth covering action with Jacobian one. -/
class Deck (n : ℕ) (Γ : Type) [Group Γ] [MulAction Γ (Fin n → ℝ)] : Prop where
  cov : IsQuotientCoveringMap (pr n Γ) Γ
  smooth : ∀ γ : Γ, ContDiff ℝ ∞ (fun x : Fin n → ℝ => γ • x)
  det : ∀ (γ : Γ) (x : Fin n → ℝ), (fderiv ℝ (fun x : Fin n → ℝ => γ • x) x).det = 1

section
variable {n : ℕ} {Γ : Type} [Group Γ] [MulAction Γ (Fin n → ℝ)]

lemma pr_smul (γ : Γ) (x : Fin n → ℝ) : pr n Γ (γ • x) = pr n Γ x :=
  Quotient.sound ⟨γ, rfl⟩

lemma pr_eq {x y : Fin n → ℝ} (h : pr n Γ x = pr n Γ y) : ∃ γ : Γ, x = γ • y := by
  obtain ⟨γ, h⟩ := Quotient.exact h
  exact ⟨γ, h.symm⟩

lemma pr_surj : Function.Surjective (pr n Γ) := Quotient.mk_surjective

variable [Deck n Γ]

lemma pr_cont : Continuous (pr n Γ) := continuous_quotient_mk'

lemma smul_cont (γ : Γ) : Continuous (fun x : Fin n → ℝ => γ • x) := (Deck.smooth γ).continuous

lemma pr_cover : IsCoveringMap (pr n Γ) := (Deck.cov (n := n) (Γ := Γ)).isCoveringMap

/-- Two local lifts differ by one deck transformation. -/
lemma local_deck {X : Type*} [TopologicalSpace X] {u v : X → Fin n → ℝ} {p : X}
    (hu : ContinuousAt u p) (hv : ContinuousAt v p)
    (h : ∀ᶠ q in 𝓝 p, pr n Γ (u q) = pr n Γ (v q)) :
    ∃ γ : Γ, ∀ᶠ q in 𝓝 p, u q = γ • v q := by
  obtain ⟨γ, hγ⟩ := pr_eq h.self_of_nhds
  obtain ⟨U, hU, hd⟩ := (Deck.cov (n := n) (Γ := Γ)).disjoint (u p)
  refine ⟨γ, ?_⟩
  have h1 : ∀ᶠ q in 𝓝 p, u q ∈ U := hu hU
  have h2 : ∀ᶠ q in 𝓝 p, γ • v q ∈ U :=
    ((smul_cont γ).continuousAt.comp hv) (by simpa [← hγ] using hU)
  filter_upwards [h, h1, h2] with q hq h1 h2
  obtain ⟨g, hg⟩ := pr_eq (hq.trans (pr_smul γ (v q)).symm)
  have := hd g ⟨u q, ⟨γ • v q, h2, hg.symm⟩, h1⟩
  rw [hg, this, one_smul]

/-- Local sections. -/
def IsSec (s : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ)) : Prop := ∀ x, s x = pr n Γ x

lemma exists_sec (x : Fin n → ℝ) :
    ∃ s : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ), IsSec s ∧ x ∈ s.source := by
  obtain ⟨e, he, h⟩ := (pr_cover (n := n) (Γ := Γ)).isLocalHomeomorph x
  exact ⟨e, fun y => by rw [← h], he⟩

lemma sec_symm {s : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ)} (hs : IsSec s) {m : Mq n Γ}
    (hm : m ∈ s.target) : pr n Γ (s.symm m) = m := by rw [← hs, s.right_inv hm]

/-- The linear identification. -/
noncomputable def tE (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm

/-- The chart of a section. -/
noncomputable def ch (s : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ)) :
    OpenPartialHomeomorph (Mq n Γ) (EuclideanSpace ℝ (Fin n)) :=
  s.symm.trans (tE n).toHomeomorph.toOpenPartialHomeomorph

omit [Deck n Γ] in
lemma ch_apply (s : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ)) (m) : ch s m = tE n (s.symm m) := rfl
omit [Deck n Γ] in
lemma ch_symm_apply (s : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ)) (e) :
    (ch s).symm e = s ((tE n).symm e) := rfl
omit [Deck n Γ] in
lemma ch_source (s : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ)) : (ch s).source = s.target := by
  simp [ch]
omit [Deck n Γ] in
lemma ch_target (s : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ)) :
    (ch s).target = (tE n).symm ⁻¹' s.source := by
  ext; simp [ch]

noncomputable instance instCS : ChartedSpace (EuclideanSpace ℝ (Fin n)) (Mq n Γ) where
  atlas := {c | ∃ s, IsSec s ∧ c = ch s}
  chartAt m := ch (exists_sec (Γ := Γ) (pr_surj m).choose).choose
  mem_chart_source m := by
    have h := (exists_sec (Γ := Γ) (pr_surj m).choose).choose_spec
    rw [ch_source]
    have := OpenPartialHomeomorph.map_source _ h.2
    rwa [h.1, (pr_surj m).choose_spec] at this
  chart_mem_atlas m := ⟨_, (exists_sec (Γ := Γ) (pr_surj m).choose).choose_spec.1, rfl⟩

/-- Transition maps are deck transformations locally. -/
lemma trans_local {s₁ s₂ : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ)} (h₁ : IsSec s₁) (h₂ : IsSec s₂)
    {x : Fin n → ℝ} (hx : x ∈ s₁.source) (hx2 : s₁ x ∈ s₂.target) :
    ∃ γ : Γ, ∀ᶠ y in 𝓝 x, s₂.symm (s₁ y) = γ • y := by
  have hc : ContinuousAt s₁ x := s₁.continuousAt hx
  refine local_deck (u := fun y => s₂.symm (s₁ y)) (v := fun y => y)
    ((s₂.symm.continuousAt hx2).comp hc) continuousAt_id ?_
  filter_upwards [hc (s₂.open_target.mem_nhds hx2)] with y hy
  rw [sec_symm h₂ hy, h₁]

lemma smooth_deckE (γ : Γ) : ContDiff ℝ ∞ (fun e => tE n (γ • (tE n).symm e)) :=
  (tE n).contDiff.comp ((Deck.smooth γ).comp (tE n).symm.contDiff)

lemma transE_local {s₁ s₂ : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ)} (h₁ : IsSec s₁) (h₂ : IsSec s₂)
    {e : EuclideanSpace ℝ (Fin n)} (hx : (tE n).symm e ∈ s₁.source)
    (hx2 : s₁ ((tE n).symm e) ∈ s₂.target) :
    ∃ γ : Γ, (fun e => ch s₂ ((ch s₁).symm e)) =ᶠ[𝓝 e] fun e => tE n (γ • (tE n).symm e) := by
  obtain ⟨γ, h⟩ := trans_local h₁ h₂ hx hx2
  refine ⟨γ, ?_⟩
  filter_upwards [(tE n).symm.continuous.continuousAt.eventually h] with e he
  rw [ch_apply, ch_symm_apply, he]

instance instMan : IsManifold (𝓡 n) ∞ (Mq n Γ) := by
  refine isManifold_of_contDiffOn (𝓡 n) ∞ _ ?_
  rintro _ _ ⟨s₁, h₁, rfl⟩ ⟨s₂, h₂, rfl⟩
  intro e he
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, mfld_simps] at he ⊢
  have he1 : (tE n).symm e ∈ s₁.source := by
    have := he.1; rwa [ch_target] at this
  have he2 : s₁ ((tE n).symm e) ∈ s₂.target := by
    have := he.2; rwa [ch_source, ch_symm_apply] at this
  obtain ⟨γ, h⟩ := transE_local h₁ h₂ he1 he2
  exact ((smooth_deckE γ).contDiffAt.congr_of_eventuallyEq h).contDiffWithinAt

lemma ch_max {s : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ)} (hs : IsSec s) :
    ch s ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (Mq n Γ) :=
  IsManifold.subset_maximalAtlas ⟨s, hs, rfl⟩

lemma det_conjE (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    (((tE n : (Fin n → ℝ) →L[ℝ] _).comp (A.comp ((tE n).symm : _ →L[ℝ] (Fin n → ℝ))))
      : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).toLinearMap.det = A.det :=
  LinearMap.det_conj A.toLinearMap (tE n).toLinearEquiv

lemma fderiv_conjE {F : (Fin n → ℝ) → (Fin n → ℝ)} {e : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F ((tE n).symm e)) :
    (fderiv ℝ (fun e => tE n (F ((tE n).symm e))) e).toLinearMap.det
      = (fderiv ℝ F ((tE n).symm e)).det := by
  have h := (tE n).hasFDerivAt.comp e (hF.hasFDerivAt.comp e (tE n).symm.hasFDerivAt)
  rw [← det_conjE]
  congr 2
  exact h.fderiv

/-- The oriented atlas. -/
noncomputable def orA (n : ℕ) (Γ : Type) [Group Γ] [MulAction Γ (Fin n → ℝ)] [Deck n Γ] :
    OMA.S_mo_250386.OrientedAtlas n (Mq n Γ) where
  charts := {c | ∃ s, IsSec s ∧ c = ch s}
  subset_maximalAtlas := by rintro _ ⟨s, hs, rfl⟩; exact ch_max hs
  covers m := ⟨_, ⟨_, (exists_sec (Γ := Γ) (pr_surj m).choose).choose_spec.1, rfl⟩,
    ChartedSpace.mem_chart_source m⟩
  pos_det := by
    rintro _ ⟨s₁, h₁, rfl⟩ _ ⟨s₂, h₂, rfl⟩ m ⟨hm1, hm2⟩
    rw [ch_source] at hm1 hm2
    have he : (tE n).symm (ch s₁ m) = s₁.symm m := by rw [ch_apply]; simp
    obtain ⟨γ, h⟩ := transE_local h₁ h₂ (e := ch s₁ m) (by rw [he]; exact s₁.map_target hm1)
      (by rw [he, s₁.right_inv hm1]; exact hm2)
    change 0 < (fderiv ℝ (fun e => ch s₂ ((ch s₁).symm e)) (ch s₁ m)).toLinearMap.det
    rw [h.fderiv_eq, fderiv_conjE ((Deck.smooth γ).differentiable (by simp) _), Deck.det]
    exact one_pos

/-- The Jacobian in charts is the Jacobian of a lift. -/
lemma jac_lift {f : Mq n Γ → Mq n Γ} {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : ContDiff ℝ ∞ F)
    (hf : ∀ x, f (pr n Γ x) = pr n Γ (F x)) {s₁ s₂ : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ)}
    (h₁ : IsSec s₁) (h₂ : IsSec s₂) (x : Fin n → ℝ) (hm1 : pr n Γ x ∈ s₁.target)
    (hm2 : f (pr n Γ x) ∈ s₂.target) :
    (fderiv ℝ (ch s₂ ∘ f ∘ (ch s₁).symm) (ch s₁ (pr n Γ x))).toLinearMap.det
      = (fderiv ℝ F x).det := by
  set x₁ := s₁.symm (pr n Γ x) with hx₁
  have hs : x₁ ∈ s₁.source := s₁.map_target hm1
  have hpx : pr n Γ x₁ = pr n Γ x := sec_symm h₁ hm1
  obtain ⟨g, hg⟩ := pr_eq hpx.symm
  have hf1 : f (s₁ x₁) = f (pr n Γ x) := by rw [h₁, hpx]
  have hcf : ContinuousAt (fun y => f (s₁ y)) x₁ := by
    have : (fun y => f (s₁ y)) = fun y => pr n Γ (F y) := funext fun y => by rw [h₁, hf]
    rw [this]; exact (pr_cont.comp hF.continuous).continuousAt
  have hev : ∀ᶠ y in 𝓝 x₁, f (s₁ y) ∈ s₂.target :=
    hcf (s₂.open_target.mem_nhds (by change f (s₁ x₁) ∈ _; rw [hf1]; exact hm2))
  obtain ⟨δ, hδ⟩ := local_deck (n := n) (Γ := Γ) (p := x₁) (u := fun y => s₂.symm (f (s₁ y)))
    (v := fun y => F (g • y))
    ((s₂.symm.continuousAt (by change f (s₁ x₁) ∈ _; rw [hf1]; exact hm2)).comp hcf)
    (hF.continuous.comp (smul_cont g)).continuousAt
    (by filter_upwards [hev] with y hy
        rw [sec_symm h₂ hy, h₁, ← hf, pr_smul])
  have hd1 := ((Deck.smooth (n := n) δ).differentiable (by simp) (F (g • x₁))).hasFDerivAt
  have hd2 := (hF.differentiable (by simp) (g • x₁)).hasFDerivAt
  have hd3 := ((Deck.smooth (n := n) g).differentiable (by simp) x₁).hasFDerivAt
  have hd := hd1.comp x₁ (hd2.comp x₁ hd3)
  have hdK : HasFDerivAt (fun y => s₂.symm (f (s₁ y))) _ x₁ := hd.congr_of_eventuallyEq hδ
  have he : (tE n).symm (ch s₁ (pr n Γ x)) = x₁ := by rw [ch_apply]; simp [hx₁]
  refine (fderiv_conjE (F := fun y => s₂.symm (f (s₁ y))) (e := ch s₁ (pr n Γ x))
    (by rw [he]; exact hdK.differentiableAt)).trans ?_
  rw [he, hdK.fderiv]
  have e1 := Deck.det (n := n) δ (F (g • x₁))
  have e2 := Deck.det (n := n) g x₁
  rw [ContinuousLinearMap.det] at e1 e2 ⊢
  rw [ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    LinearMap.det_comp, e1, e2, ← hg, one_mul, mul_one]

lemma exists_secs (f : Mq n Γ → Mq n Γ) (x : Fin n → ℝ) :
    ∃ s₁ s₂ : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ), IsSec s₁ ∧ IsSec s₂ ∧
      pr n Γ x ∈ s₁.target ∧ f (pr n Γ x) ∈ s₂.target := by
  obtain ⟨s₁, h₁, hx⟩ := exists_sec (Γ := Γ) x
  obtain ⟨y, hy⟩ := pr_surj (f (pr n Γ x))
  obtain ⟨s₂, h₂, hx2⟩ := exists_sec (Γ := Γ) y
  exact ⟨s₁, s₂, h₁, h₂, by rw [← h₁]; exact s₁.map_source hx,
    by rw [← hy, ← h₂]; exact s₂.map_source hx2⟩

lemma posJ_iff {f : Mq n Γ → Mq n Γ} {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : ContDiff ℝ ∞ F)
    (hf : ∀ x, f (pr n Γ x) = pr n Γ (F x)) (x : Fin n → ℝ) :
    OMA.S_mo_250386.HasPositiveJacobian n (Mq n Γ) (orA n Γ) f (pr n Γ x) ↔ 0 < (fderiv ℝ F x).det := by
  constructor
  · rintro ⟨_, ⟨s₁, h₁, rfl⟩, _, ⟨s₂, h₂, rfl⟩, hm1, hm2, h⟩
    rw [ch_source] at hm1 hm2
    rwa [jac_lift hF hf h₁ h₂ x hm1 hm2] at h
  · intro h
    obtain ⟨s₁, s₂, h₁, h₂, hm1, hm2⟩ := exists_secs f x
    refine ⟨_, ⟨s₁, h₁, rfl⟩, _, ⟨s₂, h₂, rfl⟩, by rwa [ch_source], by rwa [ch_source], ?_⟩
    rwa [jac_lift hF hf h₁ h₂ x hm1 hm2]

lemma negJ_iff {f : Mq n Γ → Mq n Γ} {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : ContDiff ℝ ∞ F)
    (hf : ∀ x, f (pr n Γ x) = pr n Γ (F x)) (x : Fin n → ℝ) :
    OMA.S_mo_250386.HasNegativeJacobian n (Mq n Γ) (orA n Γ) f (pr n Γ x) ↔ (fderiv ℝ F x).det < 0 := by
  constructor
  · rintro ⟨_, ⟨s₁, h₁, rfl⟩, _, ⟨s₂, h₂, rfl⟩, hm1, hm2, h⟩
    rw [ch_source] at hm1 hm2
    rwa [jac_lift hF hf h₁ h₂ x hm1 hm2] at h
  · intro h
    obtain ⟨s₁, s₂, h₁, h₂, hm1, hm2⟩ := exists_secs f x
    refine ⟨_, ⟨s₁, h₁, rfl⟩, _, ⟨s₂, h₂, rfl⟩, by rwa [ch_source], by rwa [ch_source], ?_⟩
    rwa [jac_lift hF hf h₁ h₂ x hm1 hm2]

/-! smoothness through the projection -/

lemma sec_symm_smooth {s : OpenPartialHomeomorph (Fin n → ℝ) (Mq n Γ)} (hs : IsSec s) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ s.symm s.target := by
  have h := contMDiffOn_of_mem_maximalAtlas (ch_max hs)
  rw [ch_source] at h
  have h2 : ContMDiff (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ (tE n).symm := (tE n).symm.contDiff.contMDiff
  exact (h2.comp_contMDiffOn h).congr fun m _ => by simp [ch_apply]

lemma pr_smooth : ContMDiff 𝓘(ℝ, Fin n → ℝ) (𝓡 n) ∞ (pr n Γ) := by
  intro x
  obtain ⟨s, hs, hx⟩ := exists_sec (Γ := Γ) x
  have h := contMDiffOn_symm_of_mem_maximalAtlas (ch_max hs)
  have h2 : ContMDiff 𝓘(ℝ, Fin n → ℝ) (𝓡 n) ∞ (tE n) := (tE n).contDiff.contMDiff
  have hm : tE n x ∈ (ch s).target := by rw [ch_target]; simpa using hx
  have h3 := (h.contMDiffAt ((ch s).open_target.mem_nhds hm)).comp x h2.contMDiffAt
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp [ch_symm_apply, hs y]

/-- A continuous lift of a smooth map is smooth. -/
lemma lift_smooth {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {I : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    {G : N → Fin n → ℝ} (hG : Continuous G) (h : ContMDiff I (𝓡 n) ∞ (fun p => pr n Γ (G p))) :
    ContMDiff I 𝓘(ℝ, Fin n → ℝ) ∞ G := by
  intro p
  obtain ⟨s, hs, hx⟩ := exists_sec (Γ := Γ) (G p)
  have hm : pr n Γ (G p) ∈ s.target := by rw [← hs]; exact s.map_source hx
  have h1 := ((sec_symm_smooth hs).contMDiffAt (s.open_target.mem_nhds hm)).comp p (h p)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hG.continuousAt (s.open_source.mem_nhds hx)] with q hq
  change G q = s.symm (pr n Γ (G q))
  rw [← hs, s.left_inv hq]

/-- A map out of `P × M` is smooth if it is after pulling back to `P × ℝⁿ`. -/
lemma smooth_of_pull {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {I : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {I' : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    {f : P × Mq n Γ → N}
    (h : ContMDiff (I.prod 𝓘(ℝ, Fin n → ℝ)) I' ∞ (fun p : P × (Fin n → ℝ) => f (p.1, pr n Γ p.2))) :
    ContMDiff (I.prod (𝓡 n)) I' ∞ f := by
  rintro ⟨p, m⟩
  obtain ⟨x, rfl⟩ := pr_surj m
  obtain ⟨s, hs, hx⟩ := exists_sec (Γ := Γ) x
  have hm : pr n Γ x ∈ s.target := by rw [← hs]; exact s.map_source hx
  have h1 : ContMDiffAt (I.prod (𝓡 n)) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun q : P × Mq n Γ => (q.1, s.symm q.2)) (p, pr n Γ x) :=
    contMDiffAt_fst.prodMk
      (((sec_symm_smooth hs).contMDiffAt (s.open_target.mem_nhds hm)).comp (p, pr n Γ x) contMDiffAt_snd)
  refine ((h _).comp (p, pr n Γ x) h1).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd (s.open_target.mem_nhds hm)] with q hq
  change f q = f (q.1, pr n Γ (s.symm q.2))
  rw [sec_symm hs hq]

/-- A self-map with a smooth lift is smooth. -/
lemma smooth_of_lift {f : Mq n Γ → Mq n Γ} {F : (Fin n → ℝ) → (Fin n → ℝ)} (hF : ContDiff ℝ ∞ F)
    (hf : ∀ x, f (pr n Γ x) = pr n Γ (F x)) : ContMDiff (𝓡 n) (𝓡 n) ∞ f := by
  intro m
  obtain ⟨x, rfl⟩ := pr_surj m
  obtain ⟨s, hs, hx⟩ := exists_sec (Γ := Γ) x
  have hm : pr n Γ x ∈ s.target := by rw [← hs]; exact s.map_source hx
  have h1 := ((pr_smooth (Γ := Γ)).comp hF.contMDiff).contMDiffAt.comp (pr n Γ x)
    ((sec_symm_smooth hs).contMDiffAt (s.open_target.mem_nhds hm))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [s.open_target.mem_nhds hm] with q hq
  change f q = pr n Γ (F (s.symm q))
  rw [← hf, sec_symm hs hq]

/-- Every continuous self-map lifts, equivariantly for some endomorphism of the deck group. -/
lemma exists_lift {f : Mq n Γ → Mq n Γ} (hf : Continuous f) :
    ∃ F : (Fin n → ℝ) → (Fin n → ℝ), Continuous F ∧ ∀ x, f (pr n Γ x) = pr n Γ (F x) := by
  obtain ⟨y, hy⟩ := pr_surj (f (pr n Γ 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (pr_cover (n := n) (Γ := Γ)).existsUnique_continuousMap_lifts
    ⟨fun x => f (pr n Γ x), hf.comp pr_cont⟩ 0 y hy
  exact ⟨F, F.continuous, fun x => (congrFun hF x).symm⟩

/-- Two lifts of the same map from a connected space differ by one deck transformation. -/
lemma lifts_deck {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {u v : X → Fin n → ℝ}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ q, pr n Γ (u q) = pr n Γ (v q)) (p : X) :
    ∃ γ : Γ, ∀ q, u q = γ • v q := by
  obtain ⟨γ, hγ⟩ := pr_eq (h p)
  refine ⟨γ, fun q => ?_⟩
  exact congrFun ((pr_cover (n := n) (Γ := Γ)).eq_of_comp_eq hu ((smul_cont γ).comp hv)
    (funext fun q => by simp [h q, pr_smul]) p hγ) q

end

end M250386
end -- P2

section -- P3
namespace M250386
open MeasureTheory Filter Topology Set MulAction
open scoped ContDiff Manifold

/-! ### Homotopy invariance of the Jacobian integral over a fundamental domain -/

section
variable {n : ℕ} {Γ : Type} [Group Γ] [MulAction Γ (Fin n → ℝ)] [Deck n Γ]

instance : ContinuousConstSMul Γ (Fin n → ℝ) := ⟨smul_cont⟩

lemma fderiv_smul_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : (Fin n → ℝ) → F}
    (hh : ContDiff ℝ ∞ h) (γ : Γ) (x v : Fin n → ℝ) :
    fderiv ℝ (fun x => h (γ • x)) x v = fderiv ℝ h (γ • x) (fderiv ℝ (fun x : Fin n → ℝ => γ • x) x v) := by
  have h1 := (hh.differentiable (by simp) (γ • x)).hasFDerivAt.comp x
    ((Deck.smooth (n := n) γ).differentiable (by simp) x).hasFDerivAt
  exact congrArg (· v) h1.fderiv

instance : SMulInvariantMeasure Γ (Fin n → ℝ) volume where
  measure_preimage_smul γ s hs := by
    have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (Fin n → ℝ))
      (s := (fun x => γ • x) ⁻¹' s) (f := fun x => γ • x)
      (f' := fderiv ℝ (fun x : Fin n → ℝ => γ • x)) ((smul_cont γ).measurable hs)
      (fun x _ => ((Deck.smooth γ).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
      (MulAction.injective γ).injOn (fun _ => 1)
    rw [image_preimage_eq _ (MulAction.surjective γ)] at h
    simpa [Deck.det] using h.symm

variable [ProperlyDiscontinuousSMul Γ (Fin n → ℝ)]

/-- Only finitely many translates of a compact set meet a compact set. -/
lemma fin_meet {K L : Set (Fin n → ℝ)} (hK : IsCompact K) (hL : IsCompact L) :
    {γ : Γ | ∃ x ∈ K, γ • x ∈ L}.Finite :=
  (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) hK hL).subset
    fun γ ⟨x, hx, h⟩ => ⟨γ • x, ⟨x, hx, rfl⟩, h⟩

/-- A smooth compactly supported function whose translates sum to one. -/
lemma exists_chi {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hcov : ∀ x, ∃ γ : Γ, γ • x ∈ K) :
    ∃ χ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ x, ∑ᶠ γ : Γ, χ (γ • x) = 1 := by
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1⟩ : ∃ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      (∀ x, 0 ≤ ψ x) ∧ ∀ x ∈ K, 0 < ψ x := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : Fin n → ℝ)
    obtain ⟨f, hf, hr, hs, -⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, Fin n → ℝ) (n := ⊤)
      (Metric.isOpen_ball (x := (0 : Fin n → ℝ)) (ε := R)) isClosed_empty (empty_subset _)
    refine ⟨f, hf.contDiff, ?_, fun x => (hr ⟨x, rfl⟩).1, fun x hx => ?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin n → ℝ) R) ?_
      rw [hs]; exact Metric.ball_subset_closedBall
    · have : x ∈ Function.support f := by rw [hs]; exact hR hx
      exact lt_of_le_of_ne (hr ⟨x, rfl⟩).1 (Ne.symm this)
  have hlf : LocallyFinite fun γ : Γ => Function.support fun x => ψ (γ • x) := by
    intro x
    refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos, ?_⟩
    refine (fin_meet (Γ := Γ) (isCompact_closedBall x 1) hψc).subset ?_
    rintro γ ⟨y, hy, hy2⟩
    exact ⟨y, hy2, subset_tsupport _ hy⟩
  set S : (Fin n → ℝ) → ℝ := fun x => ∑ᶠ γ : Γ, ψ (γ • x) with hS
  have hSs : ContDiff ℝ ∞ S :=
    (contMDiff_finsum (I' := 𝓘(ℝ, Fin n → ℝ)) (I := 𝓘(ℝ, ℝ))
      (fun γ : Γ => (hψ.comp (Deck.smooth γ)).contMDiff) hlf).contDiff
  have hSpos : ∀ x, 0 < S x := by
    intro x
    obtain ⟨γ, hγ⟩ := hcov x
    exact finsum_pos' (fun γ => hψ0 _) ⟨γ, hψ1 _ hγ⟩ (hlf.point_finite x)
  have hSinv : ∀ (γ : Γ) x, S (γ • x) = S x := by
    intro γ x
    rw [hS]
    simp only [← mul_smul]
    exact finsum_comp_equiv (Equiv.mulRight γ) (f := fun g : Γ => ψ (g • x))
  refine ⟨fun x => ψ x * (S x)⁻¹, hψ.mul (hSs.inv fun x => (hSpos x).ne'), hψc.mul_right, fun x => ?_⟩
  simp only [hSinv]
  rw [← finsum_mul' _ _ (hlf.point_finite x)]
  exact mul_inv_cancel₀ (hSpos x).ne'

variable [Countable Γ]

/-- Unfolding of an integral. -/
lemma unfold {D L : Set (Fin n → ℝ)} (hD : IsFundamentalDomain Γ D volume) (hL : IsCompact L)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) (hgL : ∀ x ∉ L, g x = 0) {T : Finset Γ}
    (hT : ∀ γ : Γ, ∀ x ∈ D, γ • x ∈ L → γ ∈ T) :
    ∫ x, g x = ∫ x in D, ∑ γ ∈ T, g (γ • x) := by
  have hint : Integrable g := hg.integrable_of_hasCompactSupport
    (HasCompactSupport.intro hL hgL)
  rw [hD.integral_eq_tsum'' g hint, tsum_eq_sum (s := T), integral_finset_sum]
  · intro γ _
    have := (measurePreserving_smul γ (volume : Measure (Fin n → ℝ))).integrable_comp_of_integrable hint
    exact this.integrableOn
  · intro γ hγ
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => hgL _ fun h => hγ (hT γ x hx h)

/-- The divergence of an invariant vector field has integral zero over a fundamental domain. -/
lemma int_div_zero {D K : Set (Fin n → ℝ)} (hD : IsFundamentalDomain Γ D volume) (hDm : MeasurableSet D)
    (hK : IsCompact K) (hDK : D ⊆ interior K) (hcov : ∀ x, ∃ γ : Γ, γ • x ∈ K)
    {Y : (Fin n → ℝ) → Fin n → ℝ} (hY : ContDiff ℝ ∞ Y)
    (hinv : ∀ (γ : Γ) x, Y (γ • x) = fderiv ℝ (fun x : Fin n → ℝ => γ • x) x (Y x))
    (hdiv : ∀ (γ : Γ) x, ∑ j, partialDeriv (fun y => Y y j) j (γ • x) = ∑ j, partialDeriv (fun y => Y y j) j x) :
    ∫ x in D, ∑ j, partialDeriv (fun y => Y y j) j x = 0 := by
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_chi (Γ := Γ) hK hcov
  set T : Finset Γ := (fin_meet (Γ := Γ) hK hχc).toFinset with hTdef
  have hT : ∀ γ : Γ, ∀ x ∈ K, γ • x ∈ tsupport χ → γ ∈ T := fun γ x hx h => by
    rw [hTdef, Finite.mem_toFinset]; exact ⟨x, hx, h⟩
  have hsum : ∀ x ∈ K, ∑ γ ∈ T, χ (γ • x) = 1 := by
    intro x hx
    rw [← hχ1 x]
    symm
    refine finsum_eq_sum_of_support_subset _ fun γ hγ => ?_
    exact hT γ x hx (subset_tsupport _ hγ)
  have hYj : ∀ j, ContDiff ℝ ∞ (fun y => Y y j) := fun j => (contDiff_apply ℝ ℝ j).comp hY
  have hpd : ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ f → ∀ j, Continuous (partialDeriv f j) := fun f hf j =>
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχ0 : ∀ x ∉ tsupport χ, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hdχ0 : ∀ x ∉ tsupport χ, fderiv ℝ χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
  have hTD : ∀ γ : Γ, ∀ x ∈ D, γ • x ∈ tsupport χ → γ ∈ T := fun γ x hx => hT γ x (interior_subset (hDK hx))
  -- first unfolding
  have e1 : ∫ x in D, ∑ j, partialDeriv (fun y => Y y j) j x
      = ∫ x, χ x * ∑ j, partialDeriv (fun y => Y y j) j x := by
    rw [unfold (g := fun x => χ x * ∑ j, partialDeriv (fun y => Y y j) j x) hD hχc (hχ.continuous.mul (continuous_finsetSum _ fun j _ => hpd _ (hYj j) j))
      (fun x hx => by simp [hχ0 x hx]) hTD]
    refine setIntegral_congr_fun hDm fun x hx => ?_
    simp only [hdiv]
    rw [← Finset.sum_mul, hsum x (interior_subset (hDK hx)), one_mul]
  -- second unfolding
  have e2 : ∫ x, fderiv ℝ χ x (Y x) = 0 := by
    have hc : Continuous fun x => fderiv ℝ χ x (Y x) :=
      (hχ.continuous_fderiv (by simp)).clm_apply hY.continuous
    rw [unfold hD hχc hc (fun x hx => by rw [hdχ0 x hx]; rfl) hTD]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    simp only [hinv, ← fderiv_smul_comp hχ]
    have hd : ∀ γ ∈ T, DifferentiableAt ℝ (fun x : Fin n → ℝ => χ (γ • x)) x := fun γ _ =>
      (hχ.comp (Deck.smooth γ)).differentiable (by simp) x
    have h1 : fderiv ℝ (fun x => ∑ γ ∈ T, χ (γ • x)) x = 0 := by
      have : (fun x => ∑ γ ∈ T, χ (γ • x)) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [mem_interior_iff_mem_nhds.1 (hDK hx)] with y hy using hsum y hy
      rw [this.fderiv_eq]; simp
    rw [fderiv_fun_sum hd] at h1
    simpa using congrArg (· (Y x)) h1
  -- integration by parts
  have e3 : ∀ j, ∫ x, χ x * partialDeriv (fun y => Y y j) j x = -∫ x, partialDeriv χ j x * Y x j := by
    intro j
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ => hχ.differentiable (by simp) x) (fun x _ => (hYj j).differentiable (by simp) x)
    · exact ((hpd χ hχ j).mul (hYj j).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hχc fun x hx => by simp [partialDeriv, hdχ0 x hx])
    · exact (hχ.continuous.mul (hpd _ (hYj j) j)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hχc fun x hx => by simp [hχ0 x hx])
    · exact (hχ.continuous.mul (hYj j).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hχc fun x hx => by simp [hχ0 x hx])
  rw [e1]
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum]
  · simp_rw [e3]
    rw [Finset.sum_neg_distrib, ← integral_finset_sum, neg_eq_zero, ← e2]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hv : Y x = ∑ j, Y x j • Pi.single j (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      change ∑ j, partialDeriv χ j x * Y x j = fderiv ℝ χ x (Y x)
      conv_rhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
    · intro j _
      exact ((hpd χ hχ j).mul (hYj j).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hχc fun x hx => by simp [partialDeriv, hdχ0 x hx])
  · intro j _
    exact (hχ.continuous.mul (hpd _ (hYj j) j)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hχc fun x hx => by simp [hχ0 x hx])

/-- **Homotopy invariance**: for a smooth homotopy through maps equivariant for one endomorphism
of the deck group, `∫_D det DH_t` does not depend on `t`. -/
theorem jac_homotopy {D K : Set (Fin n → ℝ)} (hD : IsFundamentalDomain Γ D volume) (hDm : MeasurableSet D)
    (hK : IsCompact K) (hDK : D ⊆ interior K) (hcov : ∀ x, ∃ γ : Γ, γ • x ∈ K)
    {H : ℝ × (Fin n → ℝ) → Fin n → ℝ} (hH : ContDiff ℝ ∞ H) (φ : Γ → Γ)
    (hφ : ∀ t (γ : Γ) x, H (t, γ • x) = φ γ • H (t, x)) (a b : ℝ) :
    ∫ x in D, (fderiv ℝ (fun y => H (a, y)) x).det = ∫ x in D, (fderiv ℝ (fun y => H (b, y)) x).det := by
  classical
  simp_rw [← Jm_det]
  let G : Γ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun γ x =>
    LinearMap.toMatrix' (fderiv ℝ (fun x : Fin n → ℝ => γ • x) x).toLinearMap
  have hGdet : ∀ γ x, (G γ x).det = 1 := fun γ x => by
    have := Deck.det (n := n) γ x
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix'] at this; exact this
  have hHt : ∀ t, ContDiff ℝ ∞ (fun y => H (t, y)) := fun t => contDiff_slice hH t
  -- chain rule in matrix form
  have hchain : ∀ t (γ : Γ) x, Jm H t (γ • x) * G γ x = G (φ γ) (H (t, x)) * Jm H t x := by
    intro t γ x
    simp only [Jm, G, ← LinearMap.toMatrix'_comp, ← ContinuousLinearMap.toLinearMap_comp]
    congr 2
    have h1 := ((hHt t).differentiable (by simp) (γ • x)).hasFDerivAt.comp x
      ((Deck.smooth (n := n) γ).differentiable (by simp) x).hasFDerivAt
    have h2 := ((Deck.smooth (n := n) (φ γ)).differentiable (by simp) (H (t, x))).hasFDerivAt.comp x
      ((hHt t).differentiable (by simp) x).hasFDerivAt
    rw [← h1.fderiv, ← h2.fderiv]
    congr 1
    exact funext fun y => hφ t γ y
  have hdetinv : ∀ t (γ : Γ) x, (Jm H t (γ • x)).det = (Jm H t x).det := by
    intro t γ x
    have := congrArg Matrix.det (hchain t γ x)
    rwa [Matrix.det_mul, Matrix.det_mul, hGdet, hGdet, one_mul, mul_one] at this
  let V : ℝ → (Fin n → ℝ) → Fin n → ℝ := fun t x => fderiv ℝ H (t, x) (1, 0)
  have hVi : ∀ t x i, fderiv ℝ (fun p => H p i) (t, x) (1, 0) = V t x i := by
    intro t x i
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp (t, x)
      (hH.differentiable (by simp) (t, x)).hasFDerivAt
    exact congrArg (· ((1 : ℝ), (0 : Fin n → ℝ))) this.fderiv
  have hWV : ∀ t x, Wf H t x = (Jm H t x).adjugate.mulVec (V t x) := by
    intro t x; ext j
    simp only [Wf, hVi, Matrix.mulVec, dotProduct]
  have hVt : ∀ t x, HasDerivAt (fun s => H (s, x)) (V t x) t := fun t x =>
    (hH.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have hVinv : ∀ t (γ : Γ) x, V t (γ • x) = (G (φ γ) (H (t, x))).mulVec (V t x) := by
    intro t γ x
    have h1 := ((Deck.smooth (n := n) (φ γ)).differentiable (by simp) (H (t, x))).hasFDerivAt.comp_hasDerivAt t
      (hVt t x)
    have h2 := (hVt t (γ • x)).unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => hφ s γ x))
    rw [h2]
    simp only [G, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  have hWinv : ∀ t (γ : Γ) x, Wf H t (γ • x) = fderiv ℝ (fun x : Fin n → ℝ => γ • x) x (Wf H t x) := by
    intro t γ x
    have hr : fderiv ℝ (fun x : Fin n → ℝ => γ • x) x (Wf H t x) = (G γ x).mulVec (Wf H t x) := by
      simp only [G, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
    rw [hr, hWV, hWV, hVinv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    have h := congrArg Matrix.adjugate (hchain t γ x)
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib] at h
    have hA : G γ x * (G γ x).adjugate = 1 := by rw [Matrix.mul_adjugate, hGdet, one_smul]
    have hB : (G (φ γ) (H (t, x))).adjugate * G (φ γ) (H (t, x)) = 1 := by
      rw [Matrix.adjugate_mul, hGdet, one_smul]
    calc (Jm H t (γ • x)).adjugate * G (φ γ) (H (t, x))
        = (G γ x * (G γ x).adjugate) * (Jm H t (γ • x)).adjugate * G (φ γ) (H (t, x)) := by rw [hA, one_mul]
      _ = G γ x * ((G γ x).adjugate * (Jm H t (γ • x)).adjugate) * G (φ γ) (H (t, x)) := by
          simp only [Matrix.mul_assoc]
      _ = G γ x * (Jm H t x).adjugate * ((G (φ γ) (H (t, x))).adjugate * G (φ γ) (H (t, x))) := by
          rw [h]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hB, mul_one]
  have hder := hasDerivAt_det_Jm hH
  have hdivinv : ∀ t (γ : Γ) x, ∑ j, partialDeriv (fun y => Wf H t y j) j (γ • x)
      = ∑ j, partialDeriv (fun y => Wf H t y j) j x := fun t γ x =>
    (hder t (γ • x)).unique ((hder t x).congr_of_eventuallyEq (Eventually.of_forall fun s => hdetinv s γ x))
  have hzero : ∀ t, ∫ x in D, ∑ j, partialDeriv (fun y => Wf H t y j) j x = 0 := fun t =>
    int_div_zero hD hDm hK hDK hcov (contDiff_slice (contDiff_Wf hH) t) (hWinv t) (hdivinv t)
  have hc : Continuous fun p : ℝ × (Fin n → ℝ) => ∑ j, partialDeriv (fun y => Wf H p.1 y j) j p.2 := by
    refine continuous_finsetSum _ fun j _ => ?_
    have hWj : ContDiff ℝ ∞ fun p : ℝ × (Fin n → ℝ) => Wf H p.1 p.2 j := (contDiff_apply ℝ ℝ j).comp (contDiff_Wf hH)
    have : (fun p : ℝ × (Fin n → ℝ) => partialDeriv (fun y => Wf H p.1 y j) j p.2) =
        fun p => fderiv ℝ (fun q : ℝ × (Fin n → ℝ) => Wf H q.1 q.2 j) p (0, Pi.single j 1) := by
      ext p
      have := (hWj.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_const p.1 p.2)
      exact congrArg (· (Pi.single j 1)) this.fderiv |>.trans rfl
    rw [this]
    exact (ContinuousLinearMap.apply ℝ ℝ _).continuous.comp (hWj.continuous_fderiv (by simp))
  have hcJ : Continuous fun p : ℝ × (Fin n → ℝ) => (Jm H p.1 p.2).det :=
    Continuous.matrix_det (continuous_matrix fun i j => (contDiff_Jm hH i j).continuous)
  have hDf : volume D < ⊤ := (measure_mono (hDK.trans interior_subset)).trans_lt hK.measure_lt_top
  have hI : ∀ t, HasDerivAt (fun s => ∫ x in D, (Jm H s x).det) 0 t := by
    intro t
    obtain ⟨B, hB⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod hK).exists_bound_of_continuousOn
      hc.continuousOn
    have h1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict D) (F := fun s x => (Jm H s x).det)
      (F' := fun s x => ∑ j, partialDeriv (fun y => Wf H s y j) j x) (bound := fun _ => B)
      (s := Ioo (t - 1) (t + 1)) (x₀ := t) (Ioo_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun s => (hcJ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (((hcJ.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK).mono_set
        (hDK.trans interior_subset))
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      ((ae_restrict_iff' hDm).2 (Eventually.of_forall fun x hx s hs =>
        hB (s, x) ⟨Ioo_subset_Icc_self hs, interior_subset (hDK hx)⟩))
      (integrableOn_const hDf.ne)
      (Eventually.of_forall fun x s _ => hder s x)
    simpa [hzero t] using h1.2
  exact is_const_of_deriv_eq_zero (fun t => (hI t).differentiableAt) (fun t => (hI t).deriv) a b

end

end M250386
end -- P3

section -- P4
namespace M250386
open MeasureTheory Filter Topology Set MulAction
open scoped ContDiff Manifold

/-! ### Flat quotients with centreless deck group have no circle action -/

/-- Integration over a parameter in `[0,1]` preserves smoothness. -/
lemma contDiff_int01 {n : ℕ} (m : ℕ) : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {h : ℝ × (Fin n → ℝ) → G}, ContDiff ℝ ∞ h →
    ContDiff ℝ m (fun x => ∫ t in (0 : ℝ)..1, h (t, x)) := by
  induction m with
  | zero =>
    intro G _ _ _ h hh
    exact contDiff_zero.2 (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => h (t, x)) (hh.continuous.comp continuous_swap) 0 1)
  | succ m ih =>
    intro G _ _ _ h hh
    let h' : ℝ × (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] G := fun p =>
      (fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))
    have hh' : ContDiff ℝ ∞ h' := (hh.fderiv_right (m := ∞) (by norm_cast)).clm_comp contDiff_const
    have hd : ∀ x, HasFDerivAt (fun x => ∫ t in (0 : ℝ)..1, h (t, x)) (∫ t in (0 : ℝ)..1, h' (t, x)) x := by
      intro x
      obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_closedBall x 1)).exists_bound_of_continuousOn hh'.continuous.continuousOn
      have hsl : ∀ y, Continuous fun t : ℝ => h (t, y) := fun y =>
        hh.continuous.comp (continuous_id.prodMk continuous_const)
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => B)
        (Metric.closedBall_mem_nhds x one_pos) (Eventually.of_forall fun y => (hsl y).aestronglyMeasurable)
        ((hsl x).intervalIntegrable _ _)
        (hh'.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun t ht y hy => hB (t, y) ⟨?_, hy⟩)
        intervalIntegrable_const (Eventually.of_forall fun t _ y _ => ?_)
      · rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
      · exact (hh.differentiable (by simp) (t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_const t y)
    push_cast
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun x => ∫ t in (0 : ℝ)..1, h (t, x)) = fun x => ∫ t in (0 : ℝ)..1, h' (t, x) from
      funext fun x => (hd x).fderiv]
    exact ih hh'

lemma loc_inj {n : ℕ} {F : (Fin n → ℝ) → Fin n → ℝ} (hF : ContDiff ℝ ∞ F) {x : Fin n → ℝ}
    (h : (fderiv ℝ F x).det ≠ 0) : ∃ U ∈ 𝓝 x, InjOn F U := by
  have hs : HasStrictFDerivAt F ((fderiv ℝ F x).toContinuousLinearEquivOfDetNeZero h :
      (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x := by
    simpa using hF.contDiffAt.hasStrictFDerivAt (by simp)
  exact ⟨_, (hs.toOpenPartialHomeomorph F).open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source,
    (hs.toOpenPartialHomeomorph F).injOn⟩

section
variable {n : ℕ} {Γ : Type} [Group Γ] [MulAction Γ (Fin n → ℝ)] [Deck n Γ]

lemma deck_free {γ : Γ} {x : Fin n → ℝ} (h : γ • x = x) : γ = 1 := by
  obtain ⟨U, hU, hd⟩ := (Deck.cov (n := n) (Γ := Γ)).disjoint x
  exact hd γ ⟨x, ⟨x, mem_of_mem_nhds hU, h⟩, mem_of_mem_nhds hU⟩

lemma lifts_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {u v : X → Fin n → ℝ}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ q, pr n Γ (u q) = pr n Γ (v q)) (p : X) (hp : u p = v p) :
    u = v := (pr_cover (n := n) (Γ := Γ)).eq_of_comp_eq hu hv (funext h) p hp

variable [ProperlyDiscontinuousSMul Γ (Fin n → ℝ)] [Countable Γ]

/-- A periodic smooth flow on `ℝⁿ` commuting with an affine cocompact deck group is trivial. -/
theorem flow_trivial {D K : Set (Fin n → ℝ)} (hD : IsFundamentalDomain Γ D volume) (hDm : MeasurableSet D)
    (hK : IsCompact K) (hDK : D ⊆ interior K) (hcov : ∀ x, ∃ γ : Γ, γ • x ∈ K) (hD0 : volume D ≠ 0)
    (haff : ∀ γ : Γ, ∃ (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ), ∀ x, γ • x = A x + b)
    {H : ℝ × (Fin n → ℝ) → Fin n → ℝ} (hH : ContDiff ℝ ∞ H) (h0 : ∀ x, H (0, x) = x)
    (hadd : ∀ s t x, H (s + t, x) = H (s, H (t, x))) (h1 : ∀ x, H (1, x) = x)
    (hcomm : ∀ t (γ : Γ) x, H (t, γ • x) = γ • H (t, x)) (t : ℝ) (x : Fin n → ℝ) : H (t, x) = x := by
  set F : (Fin n → ℝ) → Fin n → ℝ := fun x => ∫ t in (0 : ℝ)..1, H (t, x) with hFdef
  have hF : ContDiff ℝ ∞ F := contDiff_infty.2 fun m => contDiff_int01 m hH
  have hsl : ∀ y, Continuous fun t : ℝ => H (t, y) := fun y =>
    hH.continuous.comp (continuous_id.prodMk continuous_const)
  have hFinv : ∀ s x, F (H (s, x)) = F x := by
    intro s x
    have hp : Function.Periodic (fun t => H (t, x)) 1 := fun t => by
      change H (t + 1, x) = _; rw [hadd, h1]
    calc F (H (s, x)) = ∫ t in (0 : ℝ)..1, H (t + s, x) := by simp only [hFdef, hadd]
      _ = ∫ t in (0 + s)..(1 + s), H (t, x) := intervalIntegral.integral_comp_add_right (fun t => H (t, x)) s
      _ = ∫ t in s..(s + 1), H (t, x) := by rw [zero_add, add_comm 1 s]
      _ = ∫ t in (0 : ℝ)..(0 + 1), H (t, x) := hp.intervalIntegral_add_eq s 0
      _ = F x := by rw [zero_add]
  have hFeq : ∀ (γ : Γ) x, F (γ • x) = γ • F x := by
    intro γ x
    obtain ⟨A, b, hA⟩ := haff γ
    simp only [hFdef, hcomm]
    simp only [hA]
    rw [intervalIntegral.integral_add (f := fun t => A (H (t, x))) (g := fun _ => b) ((A.continuous.comp (hsl x)).intervalIntegrable _ _)
      intervalIntegrable_const, A.intervalIntegral_comp_comm ((hsl x).intervalIntegrable _ _)]
    simp
  -- the average is locally injective somewhere
  obtain ⟨x₀, hx₀⟩ : ∃ x, (fderiv ℝ F x).det ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hG : ContDiff ℝ ∞ (fun p : ℝ × (Fin n → ℝ) => p.2 + p.1 • (F p.2 - p.2)) :=
      contDiff_snd.add (contDiff_fst.smul ((hF.comp contDiff_snd).sub contDiff_snd))
    have := jac_homotopy hD hDm hK hDK hcov hG (fun γ => γ) (fun s γ x => by
      obtain ⟨A, b, hA⟩ := haff γ
      simp only [hFeq]
      simp only [hA, map_add, map_smul, map_sub]
      module) 0 1
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at this
    simp only [hcon, integral_zero] at this
    have h2 : ∀ x : Fin n → ℝ, (fderiv ℝ (fun y : Fin n → ℝ => y) x).det = 1 := fun x => by
      rw [fderiv_id']; exact LinearMap.det_id
    simp only [h2, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at this
    have hDf : volume D < ⊤ := (measure_mono (hDK.trans interior_subset)).trans_lt hK.measure_lt_top
    exact hD0 ((measureReal_eq_zero_iff hDf.ne).1 this)
  let Z : Set (Fin n → ℝ) := {x | ∀ᶠ y in 𝓝 x, ∀ t, H (t, y) = y}
  have hkey : ∀ x, (fderiv ℝ F x).det ≠ 0 → x ∈ Z := by
    intro x hx
    obtain ⟨U, hU, hinj⟩ := loc_inj hF hx
    have hc : Tendsto H (𝓝 ((0 : ℝ), x)) (𝓝 x) := by
      have := hH.continuous.tendsto ((0 : ℝ), x); rwa [h0] at this
    have h2 : ∀ᶠ p in 𝓝 ((0 : ℝ), x), H p = p.2 := by
      filter_upwards [hc hU, continuousAt_snd.preimage_mem_nhds hU] with p hp hp2
      exact hinj hp hp2 (hFinv p.1 p.2)
    rw [nhds_prod_eq] at h2
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h2
    filter_upwards [hpb] with y hy t
    have hiter : ∀ s, H (s, y) = y → ∀ k : ℕ, H (k * s, y) = y := by
      intro s hs k
      induction k with
      | zero => simp [h0]
      | succ k ih => rw [show ((k + 1 : ℕ) : ℝ) * s = k * s + s by push_cast; ring, hadd, hs, ih]
    have hlim : Tendsto (fun k : ℕ => t / (k : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat t
    obtain ⟨k, hk, hk0⟩ := ((hlim.eventually hpa).and (eventually_gt_atTop 0)).exists
    have := hiter _ (hab hk hy) k
    rwa [mul_div_cancel₀ t (by positivity)] at this
  have hZF : ∀ x ∈ Z, fderiv ℝ F x = ContinuousLinearMap.id ℝ _ := by
    intro x hx
    have : F =ᶠ[𝓝 x] fun y => y := by
      filter_upwards [hx] with y hy
      simp [hFdef, hy]
    rw [this.fderiv_eq, fderiv_id']
  have hZo : IsOpen Z := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
  have hZc : IsClosed Z := by
    refine isClosed_of_closure_subset fun x hx => hkey x ?_
    have : fderiv ℝ F x = ContinuousLinearMap.id ℝ _ :=
      (isClosed_eq (hF.continuous_fderiv (by simp)) continuous_const).closure_subset_iff.2
        (fun y hy => hZF y hy) hx
    rw [this]
    have : (ContinuousLinearMap.id ℝ (Fin n → ℝ)).det = 1 := LinearMap.det_id
    rw [this]; exact one_ne_zero
  have hZu : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨x₀, hkey x₀ hx₀⟩
  have hx : x ∈ Z := by rw [hZu]; trivial
  exact hx.self_of_nhds t

theorem no_action {D K : Set (Fin n → ℝ)} (hD : IsFundamentalDomain Γ D volume) (hDm : MeasurableSet D)
    (hK : IsCompact K) (hDK : D ⊆ interior K) (hcov : ∀ x, ∃ γ : Γ, γ • x ∈ K) (hD0 : volume D ≠ 0)
    (haff : ∀ γ : Γ, ∃ (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (b : Fin n → ℝ), ∀ x, γ • x = A x + b)
    (hcen : ∀ γ : Γ, (∀ g : Γ, γ * g = g * γ) → γ = 1) :
    OMA.S_mo_250386.HasOnlyTrivialCircleAction n (Mq n Γ) := by
  intro act hact hone hmul
  let e : ℝ → Circle := fun t => Circle.exp (2 * Real.pi * t)
  have he : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ e :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have he0 : e 0 = 1 := by simp [e]
  have he1 : e 1 = 1 := by simp [e]
  have headd : ∀ s t, e (s + t) = e s * e t := fun s t => by simp only [e, mul_add, Circle.exp_add]
  have hh : ContMDiff 𝓘(ℝ, ℝ × (Fin n → ℝ)) (𝓡 n) ∞ (fun p : ℝ × (Fin n → ℝ) => act (e p.1, pr n Γ p.2)) :=
    hact.comp ((he.comp contDiff_fst.contMDiff).prodMk (pr_smooth.comp contDiff_snd.contMDiff))
  obtain ⟨H, ⟨hH00, hHl⟩, -⟩ := (pr_cover (n := n) (Γ := Γ)).existsUnique_continuousMap_lifts
    ⟨_, hh.continuous⟩ ((0 : ℝ), (0 : Fin n → ℝ)) 0 (by simp [he0, hone])
  replace hHl : ∀ t x, pr n Γ (H (t, x)) = act (e t, pr n Γ x) := fun t x => congrFun hHl (t, x)
  have hHs : ContDiff ℝ ∞ H := by
    refine (lift_smooth (Γ := Γ) (I := 𝓘(ℝ, ℝ × (Fin n → ℝ))) H.continuous ?_).contDiff
    exact hh.congr fun p => hHl p.1 p.2
  have hHc := H.continuous
  have h0 : ∀ x, H (0, x) = x := congrFun (lifts_eq (Γ := Γ) (u := fun x => H (0, x)) (v := fun x => x)
    (by fun_prop) continuous_id (fun x => by rw [hHl, he0, hone]) 0 hH00)
  have hadd : ∀ s t x, H (s + t, x) = H (s, H (t, x)) := by
    intro s t x
    exact congrFun (lifts_eq (Γ := Γ) (u := fun s : ℝ => H (s + t, x)) (v := fun s => H (s, H (t, x)))
      (by fun_prop) (by fun_prop) (fun s => by rw [hHl, hHl, hHl, headd, hmul]) 0 (by simp [h0])) s
  have hcomm : ∀ t (γ : Γ) x, H (t, γ • x) = γ • H (t, x) := by
    intro t γ x
    exact congrFun (lifts_eq (Γ := Γ) (u := fun t : ℝ => H (t, γ • x)) (v := fun t => γ • H (t, x))
      (by fun_prop) ((smul_cont γ).comp (by fun_prop))
      (fun s => by rw [hHl, pr_smul, pr_smul, hHl]) 0 (by simp [h0])) t
  obtain ⟨γ, hγ⟩ := lifts_deck (Γ := Γ) (u := fun x => H (1, x)) (v := fun x => x) (by fun_prop)
    continuous_id (fun x => by rw [hHl, he1, hone]) 0
  have hγ1 : γ = 1 := by
    refine hcen γ fun g => ?_
    have h2 : (γ * g) • (0 : Fin n → ℝ) = (g * γ) • (0 : Fin n → ℝ) := by
      rw [mul_smul, mul_smul, ← hγ, ← hγ, hcomm]
    have h3 : ((g * γ)⁻¹ * (γ * g)) • (0 : Fin n → ℝ) = 0 := by rw [mul_smul, h2, inv_smul_smul]
    exact (inv_mul_eq_one.1 (deck_free h3)).symm
  have h1 : ∀ x, H (1, x) = x := fun x => by rw [hγ, hγ1, one_smul]
  have hfin := flow_trivial hD hDm hK hDK hcov hD0 haff hHs h0 hadd h1 hcomm
  intro z m
  obtain ⟨x, rfl⟩ := pr_surj m
  have hz : z = e (Complex.arg z / (2 * Real.pi)) := by
    simp only [e]
    rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
  rw [hz, ← hHl, hfin]

end

end M250386
end -- P4

section -- P5
namespace M250386
open MeasureTheory Filter Topology Set MulAction
open scoped ContDiff Manifold

/-! ### The degree is the normalized Jacobian integral -/

section
variable {n : ℕ} {Γ : Type} [Group Γ] [MulAction Γ (Fin n → ℝ)] [Deck n Γ]
variable [ProperlyDiscontinuousSMul Γ (Fin n → ℝ)] [Countable Γ]

/-- A countable measurable partition of the regular set into pieces on which `F` is injective. -/
lemma exists_partition {F : (Fin n → ℝ) → Fin n → ℝ} (hF : ContDiff ℝ ∞ F) :
    ∃ P : ℕ → Set (Fin n → ℝ), (∀ i, MeasurableSet (P i)) ∧ Pairwise (Function.onFun Disjoint P) ∧
      (∀ i, InjOn F (P i)) ∧ ⋃ i, P i = {x | (fderiv ℝ F x).det ≠ 0} := by
  set R : Set (Fin n → ℝ) := {x | (fderiv ℝ F x).det ≠ 0} with hR
  have hcd : Continuous fun x => (fderiv ℝ F x).det :=
    ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv (by simp))
  have hRo : IsOpen R := isOpen_ne_fun hcd continuous_const
  have hloc : ∀ x : Fin n → ℝ, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ (x ∈ R → x ∈ U) ∧ InjOn F U := by
    intro x
    by_cases hx : x ∈ R
    · obtain ⟨U, hU, hi⟩ := loc_inj hF hx
      obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 hU
      exact ⟨V, hVo, fun _ => hxV, hi.mono hV⟩
    · exact ⟨∅, isOpen_empty, fun h => absurd h hx, injOn_empty _⟩
  choose U hUo hxU hUi using hloc
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Fin n → ℝ, T ⊆ range g := by
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, empty_subset _⟩
    · obtain ⟨g, hg⟩ := hT.exists_eq_range hne; exact ⟨g, hg.le⟩
  have hdm : ∀ i, MeasurableSet (disjointed (fun i => U (g i) ∩ R) i) := fun i =>
    MeasurableSet.disjointed (fun i => ((hUo _).inter hRo).measurableSet) i
  refine ⟨disjointed fun i => U (g i) ∩ R, hdm, disjoint_disjointed _,
    fun i => (hUi (g i)).mono ((disjointed_subset _ i).trans inter_subset_left), ?_⟩
  rw [iUnion_disjointed]
  refine subset_antisymm (iUnion_subset fun i => inter_subset_right) fun x hx => ?_
  have : x ∈ ⋃ i ∈ T, U i := by rw [hTU]; exact mem_iUnion.2 ⟨x, hxU x hx⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 this
  obtain ⟨i, rfl⟩ := hg hy
  exact mem_iUnion.2 ⟨i, hxy, hx⟩

/-- Exactly one point of each orbit lies in a strict fundamental domain. -/
def Strict (Γ : Type) [Group Γ] [MulAction Γ (Fin n → ℝ)] (D : Set (Fin n → ℝ)) : Prop :=
  ∀ x : Fin n → ℝ, ∃! γ : Γ, γ • x ∈ D

omit [Deck n Γ] [ProperlyDiscontinuousSMul Γ (Fin n → ℝ)] in
lemma Strict.fund {D : Set (Fin n → ℝ)} (h : Strict Γ D) (hDm : MeasurableSet D) :
    IsFundamentalDomain Γ D volume := IsFundamentalDomain.mk' hDm.nullMeasurableSet h

theorem degree_integral {D K : Set (Fin n → ℝ)} (hS : Strict Γ D) (hDm : MeasurableSet D)
    (hK : IsCompact K) (hDK : D ⊆ interior K)
    {f : Mq n Γ → Mq n Γ} {F : (Fin n → ℝ) → Fin n → ℝ} (hF : ContDiff ℝ ∞ F)
    (hf : ∀ x, f (pr n Γ x) = pr n Γ (F x)) {d : ℤ}
    (hd : OMA.S_mo_250386.HasSmoothDegree n (Mq n Γ) (orA n Γ) f d) :
    ∫ x in D, (fderiv ℝ F x).det = d * volume.real D := by
  classical
  obtain ⟨P, hPm, hPd, hPi, hPU⟩ := exists_partition hF
  set J : (Fin n → ℝ) → ℝ := fun x => (fderiv ℝ F x).det with hJ
  have hJc : Continuous J := ContinuousLinearMap.continuous_det.comp (hF.continuous_fderiv (by simp))
  have hDf : volume D < ⊤ := (measure_mono (hDK.trans interior_subset)).trans_lt hK.measure_lt_top
  -- the pieces: index `(i, γ)`, points of `D ∩ P i` sent into `γ⁻¹ D`
  let Q : ℕ × Γ → Set (Fin n → ℝ) := fun p => D ∩ P p.1 ∩ F ⁻¹' ((fun y => p.2 • y) ⁻¹' D)
  have hQm : ∀ p, MeasurableSet (Q p) := fun p =>
    (hDm.inter (hPm _)).inter (hF.continuous.measurable ((smul_cont p.2).measurable hDm))
  have hQd : Pairwise (Function.onFun Disjoint Q) := by
    rintro ⟨i, γ⟩ ⟨j, δ⟩ hne
    refine Set.disjoint_left.2 fun x ⟨⟨_, h1⟩, h2⟩ ⟨⟨_, h3⟩, h4⟩ => hne ?_
    have hij : i = j := by
      by_contra h; exact Set.disjoint_left.1 (hPd h) h1 h3
    have hgd : γ = δ := (hS (F x)).unique h2 h4
    rw [hij, hgd]
  have hQU : ⋃ p, Q p = D ∩ {x | J x ≠ 0} := by
    ext x
    simp only [mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨i, γ, ⟨hxD, hx⟩, -⟩
      exact ⟨hxD, by have := mem_iUnion.2 ⟨i, hx⟩; rwa [hPU] at this⟩
    · rintro ⟨hxD, hx⟩
      have : x ∈ ⋃ i, P i := by rw [hPU]; exact hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 this
      obtain ⟨γ, hγ, -⟩ := hS (F x)
      exact ⟨i, γ, ⟨hxD, hi⟩, hγ⟩
  have hJint : IntegrableOn J D := (hJc.continuousOn.integrableOn_compact hK).mono_set (hDK.trans interior_subset)
  -- signs
  let σ : (Fin n → ℝ) → ℝ := fun x => SignType.sign (J x)
  have hσJ : ∀ x, σ x * |J x| = J x := fun x => sign_mul_abs _
  -- step 1: split the left side
  have e1 : ∫ x in D, J x = ∑' p, ∫ x in Q p, J x := by
    rw [← integral_iUnion hQm hQd (hJint.mono_set (by rw [hQU]; exact inter_subset_left)), hQU]
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hDm inter_subset_left fun x hx => ?_
    by_contra h; exact hx.2 ⟨hx.1, h⟩
  -- the inverse on each piece
  let G : ℕ × Γ → (Fin n → ℝ) → Fin n → ℝ := fun p => fun x => p.2 • F x
  have hGi : ∀ p, InjOn (G p) (Q p) := fun p x hx y hy h =>
    hPi p.1 hx.1.2 hy.1.2 (MulAction.injective p.2 h)
  have hGd : ∀ p x, HasFDerivAt (G p) ((fderiv ℝ (fun y : Fin n → ℝ => p.2 • y) (F x)).comp (fderiv ℝ F x)) x :=
    fun p x => ((Deck.smooth (n := n) p.2).differentiable (by simp) (F x)).hasFDerivAt.comp x
      (hF.differentiable (by simp) x).hasFDerivAt
  have hGdet : ∀ (p : ℕ × Γ) (x : Fin n → ℝ), ((fderiv ℝ (fun y : Fin n → ℝ => p.2 • y) (F x)).comp (fderiv ℝ F x)).det = J x := by
    intro p x
    have := Deck.det (n := n) p.2 (F x)
    rw [ContinuousLinearMap.det] at this ⊢
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, this, one_mul]
  -- signed count on the target
  let s : ℕ × Γ → (Fin n → ℝ) → ℝ := fun p => (G p '' Q p).indicator
    fun y => σ (Function.invFunOn (G p) (Q p) y)
  have hinv : ∀ p, ∀ x ∈ Q p, Function.invFunOn (G p) (Q p) (G p x) = x := fun p x hx =>
    (hGi p).leftInvOn_invFunOn hx
  have hGm : ∀ p, MeasurableSet (G p '' Q p) := fun p =>
    measurable_image_of_fderivWithin (hQm p) (fun x _ => (hGd p x).hasFDerivWithinAt) (hGi p)
  have hGD : ∀ p, G p '' Q p ⊆ D := by rintro p _ ⟨x, hx, rfl⟩; exact hx.2
  have e2' : ∀ (p) (τ : (Fin n → ℝ) → ℝ), ∫ y in D, (G p '' Q p).indicator
      (fun y => τ (Function.invFunOn (G p) (Q p) y)) y = ∫ x in Q p, |J x| * τ x := by
    intro p τ
    rw [setIntegral_indicator (hGm p), inter_eq_self_of_subset_right (hGD p),
      integral_image_eq_integral_abs_det_fderiv_smul volume (hQm p)
        (fun x _ => (hGd p x).hasFDerivWithinAt) (hGi p)]
    refine setIntegral_congr_fun (hQm p) fun x hx => ?_
    simp only [hinv p x hx, hGdet, smul_eq_mul]
  have e2 : ∀ p, ∫ y in D, s p y = ∫ x in Q p, J x := fun p => by
    refine (e2' p σ).trans (setIntegral_congr_fun (hQm p) fun x _ => ?_)
    exact (mul_comm _ _).trans (hσJ x)
  have hQD : ∀ p, Q p ⊆ D := fun p x hx => hx.1.1
  have hsint : ∀ p, IntegrableOn (s p) D := by
    intro p
    have h1 : IntegrableOn (fun y => σ (Function.invFunOn (G p) (Q p) y)) (G p '' Q p) := by
      rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (hQm p)
        (fun x _ => (hGd p x).hasFDerivWithinAt) (hGi p)]
      refine (hJint.mono_set (hQD p)).congr_fun (fun x hx => ?_) (hQm p)
      simp only [hinv p x hx, hGdet, smul_eq_mul]
      rw [mul_comm, hσJ]
    exact ((integrable_indicator_iff (hGm p)).2 h1).integrableOn
  have hssum : Summable fun p => ∫ y in D, ‖s p y‖ := by
    have h1 : ∀ p, ∫ y in D, ‖s p y‖ = ∫ x in Q p, |J x| := by
      intro p
      simp only [s, norm_indicator_eq_indicator_norm]
      rw [e2' p fun x => ‖σ x‖]
      refine setIntegral_congr_fun (hQm p) fun x _ => ?_
      have := congrArg abs (hσJ x)
      rw [abs_mul, abs_abs] at this
      simp only [Real.norm_eq_abs]
      rw [mul_comm]; exact this
    simp only [h1]
    exact (hasSum_integral_iUnion hQm hQd
      ((hJint.mono_set (by rw [hQU]; exact inter_subset_left)).abs)).summable
  -- the count is `d` almost everywhere
  have hcrit : volume (F '' {x | J x = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x _ => (hF.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt) fun x hx => hx
  have hbad : volume (⋃ γ : Γ, (fun y => γ • y) ⁻¹' (F '' {x | J x = 0})) = 0 :=
    measure_iUnion_null fun γ => by rw [measure_preimage_smul]; exact hcrit
  have hcount : ∀ y ∈ D, y ∉ (⋃ γ : Γ, (fun y => γ • y) ⁻¹' (F '' {x | J x = 0})) →
      ∑' p, s p y = d := by
    intro y hyD hy
    have hy' : ∀ x (γ : Γ), F x = γ • y → J x ≠ 0 := fun x γ h h0 =>
      hy (mem_iUnion.2 ⟨γ, ⟨x, h0, h⟩⟩)
    have hreg : OMA.S_mo_250386.IsRegularValue n (Mq n Γ) (orA n Γ) f (pr n Γ y) := by
      intro m hm
      obtain ⟨x, rfl⟩ := pr_surj m
      rw [hf] at hm
      obtain ⟨γ, hγ⟩ := pr_eq hm
      rcases lt_or_gt_of_ne (hy' x γ hγ) with h | h
      · exact Or.inr ((negJ_iff hF hf x).2 h)
      · exact Or.inl ((posJ_iff hF hf x).2 h)
    obtain ⟨S, hSm, hSd⟩ := hd.2.2 _ hreg
    have hex : ∀ m ∈ S, ∃ (x : Fin n → ℝ) (p : ℕ × Γ), x ∈ Q p ∧ G p x = y ∧ pr n Γ x = m := by
      intro m hm
      obtain ⟨x', rfl⟩ := pr_surj m
      obtain ⟨g, hg, -⟩ := hS x'
      have h1 : pr n Γ (F (g • x')) = pr n Γ y := by rw [← hf, pr_smul]; exact (hSm _).1 hm
      obtain ⟨γ, hγ⟩ := pr_eq h1
      have hx : g • x' ∈ ⋃ i, P i := by rw [hPU]; exact hy' _ γ hγ
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      have h2 : γ⁻¹ • F (g • x') = y := by rw [hγ, inv_smul_smul]
      exact ⟨g • x', (i, γ⁻¹), ⟨⟨hg, hi⟩, by change γ⁻¹ • F (g • x') ∈ D; rwa [h2]⟩, h2, pr_smul g x'⟩
    choose! X Pm hXQ hXy hXm using hex
    have hval : ∀ p, ∀ x ∈ Q p, G p x = y → s p y = σ x := by
      intro p x hx hxy
      have : y ∈ G p '' Q p := ⟨x, hx, hxy⟩
      simp only [s, indicator_of_mem this]
      rw [← hxy, hinv p x hx]
    have hinjS : InjOn Pm S := by
      intro m hm m' hm' h
      have h1 := hXQ m hm
      rw [h] at h1
      have h2 := hXy m hm
      rw [h] at h2
      have := hGi _ h1 (hXQ m' hm') (h2.trans (hXy m' hm').symm)
      rw [← hXm m hm, ← hXm m' hm', this]
    rw [tsum_eq_sum (s := S.image Pm), Finset.sum_image hinjS, ← hSd]
    · push_cast
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hval _ _ (hXQ m hm) (hXy m hm)]
      have hp := posJ_iff hF hf (X m)
      have hn := negJ_iff hF hf (X m)
      rw [hXm m hm] at hp hn
      have hne : J (X m) ≠ 0 := by
        have h1 : X m ∈ D ∩ {x | J x ≠ 0} := by rw [← hQU]; exact mem_iUnion.2 ⟨_, hXQ m hm⟩
        exact h1.2
      unfold OMA.S_mo_250386.localSign
      rcases lt_or_gt_of_ne hne with h | h
      · rw [if_neg (fun h' => (lt_asymm h) (hp.1 h')), if_pos (hn.2 h)]
        simp [σ, sign_neg h]
      · rw [if_pos (hp.2 h)]
        simp [σ, sign_pos h]
    · intro p hp
      refine indicator_of_notMem ?_ _
      rintro ⟨x, hx, hxy⟩
      have hm : pr n Γ x ∈ S := (hSm _).2 (by rw [hf, ← hxy]; exact (pr_smul p.2 (F x)).symm)
      have hXx : X (pr n Γ x) = x := by
        obtain ⟨g, hg⟩ := pr_eq (hXm _ hm)
        have h1 : (1 : Γ) • x ∈ D := by rw [one_smul]; exact hx.1.1
        have h2 : g • x ∈ D := by rw [← hg]; exact (hXQ _ hm).1.1
        rw [hg, (hS x).unique h2 h1, one_smul]
      have h3 := hXQ _ hm
      rw [hXx] at h3
      refine hp (Finset.mem_image.2 ⟨_, hm, ?_⟩)
      by_contra hne
      exact Set.disjoint_left.1 (hQd hne) h3 hx
  rw [e1]
  simp only [← e2]
  rw [integral_tsum_of_summable_integral_norm hsint hssum]
  have hae : ∀ᵐ y ∂(volume.restrict D), ∑' p, s p y = (d : ℝ) := by
    rw [ae_restrict_iff' hDm]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbad] with y hy hyD using hcount y hyD hy
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_restrict_apply_univ, mul_comm]

end

end M250386
end -- P5

section -- P6
namespace M250386
open MeasureTheory Filter Topology Set MulAction
open scoped ContDiff Manifold

/-! ### Generic facts for cocompact deck groups -/

section
variable {n : ℕ} {Γ : Type} [Group Γ] [MulAction Γ (Fin n → ℝ)]

/-- Integer coordinates that are bounded on returns to compact sets give proper discontinuity. -/
lemma pd_of_bound (ι : Γ → Fin n → ℤ) (hι : Function.Injective ι)
    (hb : ∀ R : ℝ, ∃ B : ℤ, ∀ (γ : Γ) (x : Fin n → ℝ), (∀ i, |x i| ≤ R) → (∀ i, |(γ • x) i| ≤ R) →
      ∀ i, |ι γ i| ≤ B) : ProperlyDiscontinuousSMul Γ (Fin n → ℝ) where
  finite_disjoint_inter_image := by
    intro K L hK hL
    obtain ⟨R, hR⟩ := (hK.union hL).isBounded.subset_closedBall (0 : Fin n → ℝ)
    obtain ⟨B, hB⟩ := hb R
    have hc : ∀ x ∈ K ∪ L, ∀ i, |x i| ≤ R := fun x hx i => by
      have := hR hx
      rw [mem_closedBall_zero_iff] at this
      exact (norm_le_pi_norm x i).trans this
    refine ((finite_Icc (fun _ : Fin n => -B) (fun _ => B)).preimage hι.injOn).subset ?_
    rintro γ ⟨_, ⟨x, hx, rfl⟩, hx2⟩
    have := hB γ x (hc x (Or.inl hx)) (hc _ (Or.inr hx2))
    exact ⟨fun i => (abs_le.1 (this i)).1, fun i => (abs_le.1 (this i)).2⟩

lemma deck_mk [ProperlyDiscontinuousSMul Γ (Fin n → ℝ)]
    (hfree : ∀ (γ : Γ) (x : Fin n → ℝ), γ • x = x → γ = 1)
    (hs : ∀ γ : Γ, ContDiff ℝ ∞ (fun x : Fin n → ℝ => γ • x))
    (hdet : ∀ (γ : Γ) (x : Fin n → ℝ), (fderiv ℝ (fun x : Fin n → ℝ => γ • x) x).det = 1) : Deck n Γ := by
  haveI : ContinuousConstSMul Γ (Fin n → ℝ) := ⟨fun γ => (hs γ).continuous⟩
  haveI : IsCancelSMul Γ (Fin n → ℝ) := ⟨fun g h x hx => by
    have : (h⁻¹ * g) • x = x := by rw [mul_smul, hx, inv_smul_smul]
    exact (inv_mul_eq_one.1 (hfree _ _ this)).symm⟩
  exact ⟨isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul, hs, hdet⟩

variable [Deck n Γ] [ProperlyDiscontinuousSMul Γ (Fin n → ℝ)] [Countable Γ]

instance : T2Space (Mq n Γ) := t2Space_of_properlyDiscontinuousSMul_of_t2Space
instance : SecondCountableTopology (Mq n Γ) := ContinuousConstSMul.secondCountableTopology

omit [ProperlyDiscontinuousSMul Γ (Fin n → ℝ)] [Countable Γ] in
lemma compact_quot {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hcov : ∀ x, ∃ γ : Γ, γ • x ∈ K) :
    CompactSpace (Mq n Γ) := by
  refine ⟨?_⟩
  have : (univ : Set (Mq n Γ)) = pr n Γ '' K := by
    refine (eq_univ_of_forall fun m => ?_).symm
    obtain ⟨x, rfl⟩ := pr_surj m
    obtain ⟨γ, hγ⟩ := hcov x
    exact ⟨_, hγ, pr_smul γ x⟩
  rw [this]; exact hK.image pr_cont

lemma exists_fund {K : Set (Fin n → ℝ)} (hK : IsCompact K) (hcov : ∀ x, ∃ γ : Γ, γ • x ∈ K) :
    ∃ D K' : Set (Fin n → ℝ), Strict Γ D ∧ MeasurableSet D ∧ IsCompact K' ∧ D ⊆ interior K' ∧
      ∀ x, ∃ γ : Γ, γ • x ∈ K' := by
  have hU : ∀ x : Fin n → ℝ, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ Metric.ball x 1 ∧
      ∀ g : Γ, ∀ y ∈ U, g • y ∈ U → g = 1 := by
    intro x
    obtain ⟨U, hU, hd⟩ := (Deck.cov (n := n) (Γ := Γ)).disjoint x
    obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem hU (Metric.ball_mem_nhds x one_pos))
    exact ⟨V, hVo, hxV, fun y hy => (hV hy).2, fun g y hy hgy =>
      hd g ⟨g • y, ⟨y, (hV hy).1, rfl⟩, (hV hgy).1⟩⟩
  choose U hUo hxU hUb hUd using hU
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover U fun x _ => (hUo x).mem_nhds (hxU x)
  let c : ℕ → Set (Fin n → ℝ) := fun i => if h : i < t.toList.length then U t.toList[i] else ∅
  have hco : ∀ i, IsOpen (c i) := fun i => by
    by_cases h : i < t.toList.length
    · simp only [c, dif_pos h]; exact hUo _
    · simp only [c, dif_neg h]; exact isOpen_empty
  have hcd : ∀ i, ∀ g : Γ, ∀ y ∈ c i, g • y ∈ c i → g = 1 := fun i => by
    by_cases h : i < t.toList.length
    · simp only [c, dif_pos h]; exact hUd _
    · simp only [c, dif_neg h]; exact fun _ _ h => h.elim
  have hcc : ∀ x, ∃ i, ∃ γ : Γ, γ • x ∈ c i := by
    intro x
    obtain ⟨γ, hγ⟩ := hcov x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hγ)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 hy)
    exact ⟨i, γ, by simp only [c, dif_pos hi]; exact hxy⟩
  let W : ℕ → Set (Fin n → ℝ) := fun i => ⋃ γ : Γ, (fun x => γ • x) ⁻¹' c i
  have hWm : ∀ i, MeasurableSet (W i) := fun i =>
    (isOpen_iUnion fun γ => (hco i).preimage (smul_cont γ)).measurableSet
  have hWs : ∀ i (g : Γ) x, g • x ∈ W i ↔ x ∈ W i := by
    intro i g x
    simp only [W, mem_iUnion, mem_preimage, ← mul_smul]
    exact ⟨fun ⟨γ, h⟩ => ⟨_, h⟩, fun ⟨γ, h⟩ => ⟨γ * g⁻¹, by simpa using h⟩⟩
  let D : Set (Fin n → ℝ) := ⋃ i, c i ∩ ⋂ j ∈ Iio i, (W j)ᶜ
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin n → ℝ)
  refine ⟨D, Metric.closedBall 0 (R + 1), ?_, ?_, isCompact_closedBall _ _, ?_, fun x => ?_⟩
  · intro x
    classical
    have hex : ∃ i, x ∈ W i := by
      obtain ⟨i, γ, h⟩ := hcc x; exact ⟨i, mem_iUnion.2 ⟨γ, h⟩⟩
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 (Nat.find_spec hex)
    refine ⟨γ, mem_iUnion.2 ⟨Nat.find hex, hγ, ?_⟩, ?_⟩
    · exact mem_iInter₂.2 fun j hj h => Nat.find_min hex hj ((hWs j γ x).1 h)
    · intro g hg
      obtain ⟨i, hi, hi2⟩ := mem_iUnion.1 hg
      have h1 : x ∈ W i := mem_iUnion.2 ⟨g, hi⟩
      have h2 : i = Nat.find hex := by
        refine le_antisymm (not_lt.1 fun h => ?_) (Nat.find_min' hex h1)
        exact mem_iInter₂.1 hi2 _ h ((hWs _ g x).2 (Nat.find_spec hex))
      rw [h2] at hi
      have := hcd _ (g * γ⁻¹) _ hγ (by rw [← mul_smul]; simpa using hi)
      exact mul_inv_eq_one.1 this
  · exact MeasurableSet.iUnion fun i => (hco i).measurableSet.inter
      (MeasurableSet.biInter (to_countable _) fun j _ => (hWm j).compl)
  · refine Subset.trans (fun x hx => ?_) (Metric.ball_subset_interior_closedBall)
    obtain ⟨i, hi, -⟩ := mem_iUnion.1 hx
    by_cases h : i < t.toList.length
    · simp only [c, dif_pos h] at hi
      have h1 := hUb _ hi
      have h2 := hR (htK _ (Finset.mem_toList.1 (List.getElem_mem h)))
      rw [Metric.mem_ball] at h1 ⊢
      rw [Metric.mem_closedBall] at h2
      linarith [dist_triangle x t.toList[i] 0]
    · simp only [c, dif_neg h] at hi; exact hi.elim
  · obtain ⟨γ, hγ⟩ := hcov x
    exact ⟨γ, Metric.closedBall_subset_closedBall (by linarith) (hR hγ)⟩

omit [ProperlyDiscontinuousSMul Γ (Fin n → ℝ)] [Countable Γ] in
/-- A diffeomorphism of `ℝⁿ` normalizing the deck group into itself has the index as degree. -/
lemma covering_degree {Φ Ψ : (Fin n → ℝ) → Fin n → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (h1 : ∀ x, Φ (Ψ x) = x)
    (h2 : ∀ x, Ψ (Φ x) = x) (φ : Γ → Γ) (hφ : ∀ γ x, Φ (γ • x) = φ γ • Φ x)
    (hdet : ∀ x, 0 < (fderiv ℝ Φ x).det) [Finite (Quot fun γ γ' : Γ => ∃ δ, γ' = φ δ * γ)]
    {f : Mq n Γ → Mq n Γ} (hf : ∀ x, f (pr n Γ x) = pr n Γ (Φ x)) :
    OMA.S_mo_250386.HasSmoothDegree n (Mq n Γ) (orA n Γ) f (Nat.card (Quot fun γ γ' : Γ => ∃ δ, γ' = φ δ * γ)) := by
  classical
  have hpos : ∀ m, OMA.S_mo_250386.HasPositiveJacobian n (Mq n Γ) (orA n Γ) f m := by
    intro m
    obtain ⟨x, rfl⟩ := pr_surj m
    exact (posJ_iff hΦ hf x).2 (hdet x)
  refine ⟨smooth_of_lift hΦ hf, ⟨pr n Γ 0, fun m _ => Or.inl (hpos m)⟩, fun m _ => ?_⟩
  obtain ⟨y, rfl⟩ := pr_surj m
  have hΨ : ∀ δ x, Ψ (φ δ • x) = δ • Ψ x := fun δ x => by
    rw [← h2 (δ • Ψ x), hφ, h1]
  let e : Quot (fun γ γ' : Γ => ∃ δ, γ' = φ δ * γ) → Mq n Γ :=
    Quot.lift (fun γ => pr n Γ (Ψ (γ • y))) (by
      rintro γ _ ⟨δ, rfl⟩
      change _ = pr n Γ (Ψ ((φ δ * γ) • y))
      rw [mul_smul, hΨ, pr_smul])
  have he : Function.Injective e := by
    rintro ⟨γ⟩ ⟨γ'⟩ h
    obtain ⟨δ, hδ⟩ := pr_eq (h.symm : pr n Γ (Ψ (γ' • y)) = pr n Γ (Ψ (γ • y)))
    refine Quot.sound ⟨δ, ?_⟩
    have h3 := congrArg Φ hδ
    rw [hφ, h1, h1, ← mul_smul] at h3
    have h4 : ((φ δ * γ)⁻¹ * γ') • y = y := by rw [mul_smul, h3, inv_smul_smul]
    exact (inv_mul_eq_one.1 (deck_free h4)).symm
  haveI := Fintype.ofFinite (Quot fun γ γ' : Γ => ∃ δ, γ' = φ δ * γ)
  refine ⟨Finset.univ.image e, fun m => ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨γ⟩, rfl⟩
      change f (pr n Γ (Ψ (γ • y))) = _
      rw [hf, h1, pr_smul]
    · obtain ⟨x, rfl⟩ := pr_surj m
      intro h
      rw [hf] at h
      obtain ⟨γ, hγ⟩ := pr_eq h
      exact ⟨Quot.mk _ γ, by change pr n Γ (Ψ (γ • y)) = _; rw [← hγ, h2]⟩
  · rw [Finset.sum_congr rfl fun m _ => by
      show OMA.S_mo_250386.localSign n (Mq n Γ) (orA n Γ) f m = 1
      unfold OMA.S_mo_250386.localSign
      rw [if_pos (hpos m)]]
    simp [Finset.card_image_of_injective _ he, Nat.card_eq_fintype_card]

end

/-! ### The Hantzsche–Wendt manifold -/

/-- The sign `(-1)^k`. -/
def sg (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1

lemma sg_cases (k : ℤ) : (sg k = 1 ∧ k % 2 = 0) ∨ (sg k = -1 ∧ k % 2 = 1) := by
  unfold sg; split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, by omega⟩

lemma sg_mul (a b c : ℤ) : sg (sg a * b + c) = sg b * sg c := by
  rcases sg_cases a with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rcases sg_cases b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rcases sg_cases c with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;> rw [ha, hb, hc] <;> unfold sg <;> split_ifs <;> omega

lemma sg_sq (a : ℤ) : sg a * sg a = 1 := by
  rcases sg_cases a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl

/-- The Hantzsche–Wendt group, by translation parts. -/
structure HW where
  a : ℤ
  b : ℤ
  c : ℤ
  even : (a + b + c) % 2 = 0

namespace HW

lemma ext {g h : HW} (ha : g.a = h.a) (hb : g.b = h.b) (hc : g.c = h.c) : g = h := by
  cases g; cases h; simp_all
lemma ext_iff {g h : HW} : g = h ↔ g.a = h.a ∧ g.b = h.b ∧ g.c = h.c :=
  ⟨fun e => by rw [e]; exact ⟨rfl, rfl, rfl⟩, fun ⟨ha, hb, hc⟩ => HW.ext ha hb hc⟩

instance : One HW := ⟨⟨0, 0, 0, rfl⟩⟩
instance : Mul HW := ⟨fun g h => ⟨sg g.c * h.a + g.a, sg g.a * h.b + g.b, sg g.b * h.c + g.c, by
  have h1 := g.even; have h2 := h.even
  rcases sg_cases g.a with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rcases sg_cases g.b with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
    rcases sg_cases g.c with ⟨hc, -⟩ | ⟨hc, -⟩ <;> rw [ha, hb, hc] <;> omega⟩⟩
instance : Inv HW := ⟨fun g => ⟨-(sg g.c * g.a), -(sg g.a * g.b), -(sg g.b * g.c), by
  have h1 := g.even
  rcases sg_cases g.a with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rcases sg_cases g.b with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
    rcases sg_cases g.c with ⟨hc, -⟩ | ⟨hc, -⟩ <;> rw [ha, hb, hc] <;> omega⟩⟩

lemma one_a : (1 : HW).a = 0 := rfl
lemma one_b : (1 : HW).b = 0 := rfl
lemma one_c : (1 : HW).c = 0 := rfl
lemma mul_a (g h : HW) : (g * h).a = sg g.c * h.a + g.a := rfl
lemma mul_b (g h : HW) : (g * h).b = sg g.a * h.b + g.b := rfl
lemma mul_c (g h : HW) : (g * h).c = sg g.b * h.c + g.c := rfl
lemma inv_a (g : HW) : (g⁻¹).a = -(sg g.c * g.a) := rfl
lemma inv_b (g : HW) : (g⁻¹).b = -(sg g.a * g.b) := rfl
lemma inv_c (g : HW) : (g⁻¹).c = -(sg g.b * g.c) := rfl
lemma sg_zero : sg 0 = 1 := rfl
lemma sg_inv (a b : ℤ) : sg (-(sg a * b)) = sg b := by
  have := sg_mul a (-b) 0
  rw [sg_zero, mul_one, add_zero, mul_neg] at this
  rw [this]
  rcases sg_cases b with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> unfold sg <;> split_ifs <;> omega

instance : Group HW := Group.ofLeftAxioms
  (fun g h k => by
    refine HW.ext ?_ ?_ ?_ <;> simp only [mul_a, mul_b, mul_c, sg_mul] <;> ring)
  (fun g => by refine HW.ext ?_ ?_ ?_ <;> simp [mul_a, mul_b, mul_c, one_a, one_b, one_c, sg_zero])
  (fun g => by refine HW.ext ?_ ?_ ?_ <;> simp [mul_a, mul_b, mul_c, one_a, one_b, one_c, inv_a, inv_b, inv_c, sg_inv])

noncomputable instance : MulAction HW (Fin 3 → ℝ) where
  smul g x := ![sg g.c * x 0 + g.a, sg g.a * x 1 + g.b, sg g.b * x 2 + g.c]
  one_smul x := by
    change ![((sg 0 : ℤ) : ℝ) * x 0 + ((0 : ℤ) : ℝ), ((sg 0 : ℤ) : ℝ) * x 1 + ((0 : ℤ) : ℝ),
      ((sg 0 : ℤ) : ℝ) * x 2 + ((0 : ℤ) : ℝ)] = x
    ext i; fin_cases i <;> simp [sg_zero]
  mul_smul g h x := by
    change ![((sg (g * h).c : ℤ) : ℝ) * x 0 + (g * h).a, ((sg (g * h).a : ℤ) : ℝ) * x 1 + (g * h).b,
      ((sg (g * h).b : ℤ) : ℝ) * x 2 + (g * h).c] =
      ![(sg g.c : ℝ) * (sg h.c * x 0 + h.a) + g.a, (sg g.a : ℝ) * (sg h.a * x 1 + h.b) + g.b,
        (sg g.b : ℝ) * (sg h.b * x 2 + h.c) + g.c]
    simp only [mul_a, mul_b, mul_c, sg_mul]
    push_cast
    congr 1
    · ring
    · congr 1
      · ring
      · congr 1; ring

lemma smul_def (g : HW) (x : Fin 3 → ℝ) :
    g • x = ![sg g.c * x 0 + g.a, sg g.a * x 1 + g.b, sg g.b * x 2 + g.c] := rfl

lemma eq_one_of_fix {g : HW} {x : Fin 3 → ℝ} (h : g • x = x) : g = 1 := by
  rw [smul_def] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have he := g.even
  have k0 : sg g.c = 1 → g.a = 0 := fun h => by rw [h] at h0; push_cast at h0; exact_mod_cast (by linarith : (g.a : ℝ) = 0)
  have k1 : sg g.a = 1 → g.b = 0 := fun h => by rw [h] at h1; push_cast at h1; exact_mod_cast (by linarith : (g.b : ℝ) = 0)
  have k2 : sg g.b = 1 → g.c = 0 := fun h => by rw [h] at h2; push_cast at h2; exact_mod_cast (by linarith : (g.c : ℝ) = 0)
  have key : g.a = 0 ∧ g.b = 0 ∧ g.c = 0 := by
    rcases sg_cases g.a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases sg_cases g.b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
      rcases sg_cases g.c with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;> simp only [ha, hb, hc, forall_const] at k0 k1 k2 <;> omega
  exact HW.ext key.1 key.2.1 key.2.2

lemma abs_sg (k : ℤ) : |(sg k : ℝ)| = 1 := by
  rcases sg_cases k with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp

instance : Countable HW :=
  Function.Injective.countable (f := fun g : HW => (g.a, g.b, g.c)) fun g h e => by
    simp only [Prod.mk.injEq] at e; exact HW.ext e.1 e.2.1 e.2.2

instance : ProperlyDiscontinuousSMul HW (Fin 3 → ℝ) := by
  refine pd_of_bound (fun g => ![g.a, g.b, g.c]) (fun g h e => ?_) fun R => ⟨⌈2 * R⌉, fun g x hx hgx i => ?_⟩
  · exact HW.ext (congrFun e 0) (congrFun e 1) (congrFun e 2)
  · have key : ∀ (k m : ℤ) (u : ℝ), |u| ≤ R → |(sg k : ℝ) * u + m| ≤ R → |m| ≤ ⌈2 * R⌉ := by
      intro k m u h1 h2
      have h3 : |(m : ℝ)| ≤ 2 * R := by
        have : (m : ℝ) = (sg k * u + m) - sg k * u := by ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_sg]; linarith
      exact_mod_cast h3.trans (Int.le_ceil _)
    rw [smul_def] at hgx
    fin_cases i
    · exact key _ _ _ (hx 0) (hgx 0)
    · exact key _ _ _ (hx 1) (hgx 1)
    · exact key _ _ _ (hx 2) (hgx 2)

/-- Linear part. -/
noncomputable def lin (g : HW) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.diagonal ![(sg g.c : ℝ), sg g.a, sg g.b]))

lemma smul_lin (g : HW) (x : Fin 3 → ℝ) : g • x = lin g x + ![(g.a : ℝ), g.b, g.c] := by
  rw [smul_def]
  ext i; fin_cases i <;> simp [lin, Matrix.mulVec_diagonal]

lemma det_lin (g : HW) : (lin g).det = 1 := by
  change LinearMap.det (Matrix.toLin' (Matrix.diagonal ![(sg g.c : ℝ), sg g.a, sg g.b])) = 1
  rw [LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_three]
  have he := g.even
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_cast
  rcases sg_cases g.a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases sg_cases g.b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rcases sg_cases g.c with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;> rw [ha, hb, hc] <;> first | rfl | (exfalso; omega)

lemma smul_fun (g : HW) : (fun x : Fin 3 → ℝ => g • x) = fun x => lin g x + ![(g.a : ℝ), g.b, g.c] :=
  funext (smul_lin g)

instance : Deck 3 HW := by
  refine deck_mk (fun γ x h => eq_one_of_fix h) (fun g => ?_) fun g x => ?_
  · rw [smul_fun]; exact (lin g).contDiff.add contDiff_const
  · rw [smul_fun, fderiv_add_const, ContinuousLinearMap.fderiv, det_lin]

lemma cover (x : Fin 3 → ℝ) : ∃ g : HW, g • x ∈ Icc (fun _ => 0 : Fin 3 → ℝ) (fun _ => 2) := by
  refine ⟨⟨-(2 * ⌊x 0 / 2⌋), -(2 * ⌊x 1 / 2⌋), -(2 * ⌊x 2 / 2⌋), by omega⟩, ?_⟩
  have h : ∀ k : ℤ, sg (-(2 * k)) = 1 := fun k => by unfold sg; rw [if_pos (by omega)]
  have key : ∀ u : ℝ, 0 ≤ u + -(2 * (⌊u / 2⌋ : ℝ)) ∧ u + -(2 * (⌊u / 2⌋ : ℝ)) ≤ 2 := fun u => by
    constructor <;> linarith [Int.floor_le (u / 2), Int.lt_floor_add_one (u / 2)]
  rw [smul_def]
  simp only [h]
  constructor <;> intro i <;> fin_cases i <;> simp <;> linarith [key (x 0), key (x 1), key (x 2)]

lemma centreless (γ : HW) (h : ∀ g : HW, γ * g = g * γ) : γ = 1 := by
  have h1 := h ⟨1, 1, 0, rfl⟩
  have h2 := h ⟨0, 1, 1, rfl⟩
  have h3 := h ⟨2, 0, 0, rfl⟩
  have h4 := h ⟨0, 2, 0, rfl⟩
  rw [HW.ext_iff] at h1 h2 h3 h4
  simp only [mul_a, mul_b, mul_c] at h1 h2 h3 h4
  have s1 : sg 1 = -1 := rfl
  have s2 : sg 2 = 1 := rfl
  rw [sg_zero, s1] at h1 h2
  rw [sg_zero, s2] at h3 h4
  have key : γ.a = 0 ∧ γ.b = 0 ∧ γ.c = 0 := by
    rcases sg_cases γ.a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases sg_cases γ.b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
      rcases sg_cases γ.c with ⟨hc, hc'⟩ | ⟨hc, hc'⟩ <;> rw [ha, hb, hc] at h1 h2 h3 h4 <;> omega
  exact HW.ext key.1 key.2.1 key.2.2

/-- Multiplication by three on the group. -/
def tr (g : HW) : HW := ⟨3 * g.a, 3 * g.b, 3 * g.c, by have := g.even; omega⟩

lemma sg_three (k : ℤ) : sg (3 * k) = sg k := by unfold sg; split_ifs <;> omega

instance : Finite (Quot fun γ γ' : HW => ∃ δ, γ' = tr δ * γ) := by
  let q : HW → ZMod 6 × ZMod 6 × ZMod 6 := fun g => (g.a, g.b, g.c)
  have hq : ∀ g h : HW, q g = q h →
      (Quot.mk (fun γ γ' : HW => ∃ δ, γ' = tr δ * γ) g) = Quot.mk _ h := by
    intro g h e
    simp only [q, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub] at e
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩⟩ := e
    refine Quot.sound ⟨⟨2 * u, 2 * v, 2 * w, by omega⟩, ?_⟩
    have h6 : ∀ k : ℤ, sg (3 * (2 * k)) = 1 := fun k => by unfold sg; rw [if_pos (by omega)]
    push_cast at hu hv hw
    refine HW.ext ?_ ?_ ?_ <;> simp only [mul_a, mul_b, mul_c, tr, h6] <;> omega
  refine Finite.of_surjective (fun z : range q => Quot.mk _ z.2.choose) ?_
  rintro ⟨g⟩
  exact ⟨⟨q g, g, rfl⟩, hq _ _ (Exists.choose_spec (⟨g, rfl⟩ : ∃ y, q y = q g))⟩

end HW

theorem hw_trivial : OMA.S_mo_250386.HasOnlyTrivialCircleAction 3 (Mq 3 HW) := by
  obtain ⟨D, K, hS, hDm, hK, hDK, hcov⟩ := exists_fund (Γ := HW) isCompact_Icc HW.cover
  have hf := hS.fund hDm
  exact no_action hf hDm hK hDK hcov (hf.measure_ne_zero (NeZero.ne _))
    (fun g => ⟨HW.lin g, _, HW.smul_lin g⟩) HW.centreless

theorem hw_flexible : ¬ OMA.S_mo_250386.IsInflexible 3 (Mq 3 HW) (orA 3 HW) := by
  intro h
  have hsm : ContDiff ℝ ∞ (fun x : Fin 3 → ℝ => (3 : ℝ) • x) := by fun_prop
  have hφ : ∀ (g : HW) (x : Fin 3 → ℝ), (3 : ℝ) • (g • x) = HW.tr g • ((3 : ℝ) • x) := by
    intro g x
    rw [HW.smul_def, HW.smul_def]
    ext i; fin_cases i <;> simp [HW.tr, HW.sg_three] <;> ring
  let f : Mq 3 HW → Mq 3 HW := Quotient.lift (fun x => pr 3 HW ((3 : ℝ) • x)) (by
    rintro x y ⟨g, rfl⟩
    change pr 3 HW ((3 : ℝ) • (g • y)) = _
    rw [hφ, pr_smul])
  have hdet : ∀ x, 0 < (fderiv ℝ (fun x : Fin 3 → ℝ => (3 : ℝ) • x) x).det := by
    intro x
    have h1 : HasFDerivAt (fun x : Fin 3 → ℝ => (3 : ℝ) • x) ((3 : ℝ) • ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).const_smul (3 : ℝ)
    rw [h1.fderiv]
    change 0 < LinearMap.det ((3 : ℝ) • (LinearMap.id : (Fin 3 → ℝ) →ₗ[ℝ] _))
    rw [LinearMap.det_smul, LinearMap.det_id]; simp
  have hdeg := covering_degree (Γ := HW) (Ψ := fun x => (3 : ℝ)⁻¹ • x) hsm (fun x => by simp [smul_smul])
    (fun x => by simp [smul_smul]) HW.tr hφ hdet (f := f) (fun x => rfl)
  haveI : Nontrivial (Quot fun γ γ' : HW => ∃ δ, γ' = HW.tr δ * γ) := by
    refine ⟨Quot.mk _ 1, Quot.mk _ ⟨1, 1, 0, rfl⟩, fun e => ?_⟩
    have hinv : ∀ γ γ' : HW, (∃ δ, γ' = HW.tr δ * γ) → (γ.a % 3 = 0 ↔ γ'.a % 3 = 0) := by
      rintro γ _ ⟨δ, rfl⟩
      simp only [HW.mul_a, HW.tr]
      rcases sg_cases (3 * δ.c) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
    have := congrArg (Quot.lift (fun γ : HW => γ.a % 3 = 0) fun a b h => propext (hinv a b h)) e
    have h2 : ((1 : HW).a % 3 = 0) = ((1 : ℤ) % 3 = 0) := this
    simp [HW.one_a] at h2
  have hcard := Finite.one_lt_card (α := Quot fun γ γ' : HW => ∃ δ, γ' = HW.tr δ * γ)
  rcases h f (smooth_of_lift hsm fun x => rfl) _ hdeg with h | h | h <;> omega

end M250386
end -- P6

section -- P7
namespace M250386
open MeasureTheory Filter Topology Set MulAction
open scoped ContDiff Manifold

/-! ### The seven dimensional nilmanifold -/

section law
variable {R : Type} [CommRing R]

/-- The group law. -/
def law (g x : Fin 7 → R) : Fin 7 → R :=
  ![g 0 + x 0, g 1 + x 1, g 2 + (x 2 + g 0 * x 1), g 3 + (x 3 + 2 * g 0 * x 2 + g 0 ^ 2 * x 1),
    g 4 + (x 4 + 3 * g 0 * x 3 + 3 * g 0 ^ 2 * x 2 + g 0 ^ 3 * x 1),
    g 5 + (x 5 + 4 * g 0 * x 4 + 6 * g 0 ^ 2 * x 3 + 4 * g 0 ^ 3 * x 2 + g 0 ^ 4 * x 1)
      + 2 * (g 1 * (x 2 + g 0 * x 1) - g 2 * x 1),
    g 6 + (x 6 + 5 * g 0 * x 5 + 10 * g 0 ^ 2 * x 4 + 10 * g 0 ^ 3 * x 3 + 5 * g 0 ^ 4 * x 2 + g 0 ^ 5 * x 1)
      + 5 * (g 1 * (x 3 + 2 * g 0 * x 2 + g 0 ^ 2 * x 1) - g 3 * x 1)
      + (g 1 * (x 4 + 3 * g 0 * x 3 + 3 * g 0 ^ 2 * x 2 + g 0 ^ 3 * x 1) - g 4 * x 1)
      - 3 * (g 2 * (x 3 + 2 * g 0 * x 2 + g 0 ^ 2 * x 1) - g 3 * (x 2 + g 0 * x 1))]

/-- The inverse. -/
def linv (x : Fin 7 → R) : Fin 7 → R :=
  ![-x 0, -x 1, -x 2 + x 0 * x 1, -x 3 + 2 * x 0 * x 2 - x 0 ^ 2 * x 1,
    -x 4 + 3 * x 0 * x 3 - 3 * x 0 ^ 2 * x 2 + x 0 ^ 3 * x 1,
    -x 5 + 4 * x 0 * x 4 - 6 * x 0 ^ 2 * x 3 + 4 * x 0 ^ 3 * x 2 - x 0 ^ 4 * x 1,
    -x 6 + 5 * x 0 * x 5 - 10 * x 0 ^ 2 * x 4 + 10 * x 0 ^ 3 * x 3 - 5 * x 0 ^ 4 * x 2 + x 0 ^ 5 * x 1]

lemma law_assoc (g h x : Fin 7 → R) : law (law g h) x = law g (law h x) := by
  ext i; fin_cases i <;> simp [law] <;> ring

lemma zero_law (x : Fin 7 → R) : law 0 x = x := by
  ext i; fin_cases i <;> simp [law]

lemma linv_law (x : Fin 7 → R) : law (linv x) x = 0 := by
  ext i; fin_cases i <;> simp [law, linv] <;> ring

end law

/-- The nilpotent group over a ring. -/
def NN (R : Type) : Type := Fin 7 → R

instance {R : Type} [CommRing R] : Group (NN R) :=
  letI : Mul (NN R) := ⟨fun g h => law (R := R) g h⟩
  letI : One (NN R) := ⟨(0 : Fin 7 → R)⟩
  letI : Inv (NN R) := ⟨fun g => linv (R := R) g⟩
  Group.ofLeftAxioms (fun g h k => law_assoc (R := R) g h k) (fun g => zero_law (R := R) g)
    (fun g => linv_law (R := R) g)

lemma law_linv (x : Fin 7 → ℝ) : law x (linv x) = 0 := mul_inv_cancel (G := NN ℝ) x

namespace NN

/-- The inclusion of the lattice. -/
def c (g : NN ℤ) : Fin 7 → ℝ := fun i => ((g : Fin 7 → ℤ) i : ℝ)

lemma c_mul (g h : NN ℤ) : c (g * h) = law (c g) (c h) := by
  change c (law (R := ℤ) g h) = _
  ext i; fin_cases i <;> simp [c, law]

lemma c_inj : Function.Injective c := fun g h e => funext fun i =>
  Int.cast_injective (α := ℝ) (congrFun e i)

noncomputable instance : MulAction (NN ℤ) (Fin 7 → ℝ) where
  smul g x := law (c g) x
  one_smul x := by
    change law (c (0 : Fin 7 → ℤ)) x = x
    rw [show c (0 : Fin 7 → ℤ) = 0 from funext fun i => by simp [c], zero_law]
  mul_smul g h x := by
    change law (c (g * h)) x = law (c g) (law (c h) x)
    rw [c_mul, law_assoc]

lemma smul_def (g : NN ℤ) (x : Fin 7 → ℝ) : g • x = law (c g) x := rfl

/-- The linear part of a left translation. -/
def lm (g : Fin 7 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  !![1, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0;
     0, g 0, 1, 0, 0, 0, 0;
     0, g 0 ^ 2, 2 * g 0, 1, 0, 0, 0;
     0, g 0 ^ 3, 3 * g 0 ^ 2, 3 * g 0, 1, 0, 0;
     0, g 0 ^ 4 + 2 * (g 1 * g 0 - g 2), 4 * g 0 ^ 3 + 2 * g 1, 6 * g 0 ^ 2, 4 * g 0, 1, 0;
     0, g 0 ^ 5 + 5 * (g 1 * g 0 ^ 2 - g 3) + (g 1 * g 0 ^ 3 - g 4) - 3 * (g 2 * g 0 ^ 2 - g 3 * g 0),
       5 * g 0 ^ 4 + 10 * g 1 * g 0 + 3 * g 1 * g 0 ^ 2 - 3 * (2 * g 2 * g 0 - g 3),
       10 * g 0 ^ 3 + 5 * g 1 + 3 * g 1 * g 0 - 3 * g 2, 10 * g 0 ^ 2 + g 1, 5 * g 0, 1]

/-- The same as a continuous linear map. -/
noncomputable def lin (g : Fin 7 → ℝ) : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (lm g))

lemma law_lin (g x : Fin 7 → ℝ) : law g x = lin g x + g := by
  ext i
  change _ = (lm g).mulVec x i + g i
  fin_cases i <;> simp [law, lm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

lemma det_lin (g : Fin 7 → ℝ) : (lin g).det = 1 := by
  change LinearMap.det (Matrix.toLin' (lm g)) = 1
  rw [LinearMap.det_toLin', Matrix.det_of_lowerTriangular]
  · simp [lm, Fin.prod_univ_succ]
  · intro i j hij
    change i < j at hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd hij (by decide))

lemma law_smooth (g : Fin 7 → ℝ) : ContDiff ℝ ∞ (law g) := by
  rw [show law g = fun x => lin g x + g from funext (law_lin g)]
  exact (lin g).contDiff.add contDiff_const

lemma fderiv_law (g x : Fin 7 → ℝ) : fderiv ℝ (law g) x = lin g := by
  rw [show law g = fun x => lin g x + g from funext (law_lin g), fderiv_add_const,
    ContinuousLinearMap.fderiv]

lemma law_smooth₂ : ContDiff ℝ ∞ (fun p : (Fin 7 → ℝ) × (Fin 7 → ℝ) => law p.1 p.2) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [law] <;> simp <;> fun_prop

lemma linv_smooth : ContDiff ℝ ∞ (linv : (Fin 7 → ℝ) → Fin 7 → ℝ) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [linv] <;> simp <;> fun_prop

instance : Countable (NN ℤ) := inferInstanceAs (Countable (Fin 7 → ℤ))

instance : ProperlyDiscontinuousSMul (NN ℤ) (Fin 7 → ℝ) := by
  refine pd_of_bound (fun g => g) (fun g h e => e) fun R => ?_
  have hc : Continuous fun p : (Fin 7 → ℝ) × (Fin 7 → ℝ) => law p.1 (linv p.2) :=
    law_smooth₂.continuous.comp (continuous_fst.prodMk (linv_smooth.continuous.comp continuous_snd))
  let Q : Set (Fin 7 → ℝ) := Icc (fun _ => -R) (fun _ => R)
  obtain ⟨B, hB⟩ := ((isCompact_Icc : IsCompact Q).prod (isCompact_Icc : IsCompact Q)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨⌈B⌉, fun g x hx hgx i => ?_⟩
  have hm : ∀ y : Fin 7 → ℝ, (∀ i, |y i| ≤ R) → y ∈ Q := fun y hy =>
    ⟨fun i => (abs_le.1 (hy i)).1, fun i => (abs_le.1 (hy i)).2⟩
  have h1 := hB (g • x, x) ⟨hm _ hgx, hm _ hx⟩
  have h2 : law (g • x) (linv x) = c g := by
    rw [smul_def, law_assoc, law_linv]
    exact mul_one (M := NN ℝ) (c g)
  rw [h2] at h1
  have h3 : |((g : Fin 7 → ℤ) i : ℝ)| ≤ B := (norm_le_pi_norm (c g) i).trans h1
  exact_mod_cast h3.trans (Int.le_ceil _)

lemma eq_one_of_fix (g : NN ℤ) (x : Fin 7 → ℝ) (h : g • x = x) : g = 1 := by
  have h' : law (c g) x = x := h
  have h2 : c g = 0 := by
    have h3 := congrArg (fun y => law y (linv x)) h'
    simp only [law_assoc, law_linv] at h3
    rw [← h3]; exact (mul_one (M := NN ℝ) (c g)).symm
  exact c_inj (h2.trans (funext fun i => (Int.cast_zero (R := ℝ)).symm))

instance : Deck 7 (NN ℤ) := by
  refine deck_mk eq_one_of_fix (fun g => law_smooth (c g)) fun g x => ?_
  change (fderiv ℝ (law (c g)) x).det = 1
  rw [fderiv_law, det_lin]

lemma fl (r : ℝ) : ∃ k : ℤ, 0 ≤ (k : ℝ) + r ∧ (k : ℝ) + r ≤ 1 :=
  ⟨-⌊r⌋, by push_cast; linarith [Int.floor_le r], by push_cast; linarith [Int.lt_floor_add_one r]⟩

lemma cover (x : Fin 7 → ℝ) : ∃ g : NN ℤ, g • x ∈ Icc (fun _ => 0 : Fin 7 → ℝ) (fun _ => 1) := by
  obtain ⟨g0, h0⟩ := fl (x 0)
  obtain ⟨g1, h1⟩ := fl (x 1)
  obtain ⟨g2, h2⟩ := fl (x 2 + g0 * x 1)
  obtain ⟨g3, h3⟩ := fl (x 3 + 2 * g0 * x 2 + (g0 : ℝ) ^ 2 * x 1)
  obtain ⟨g4, h4⟩ := fl (x 4 + 3 * g0 * x 3 + 3 * (g0 : ℝ) ^ 2 * x 2 + (g0 : ℝ) ^ 3 * x 1)
  obtain ⟨g5, h5⟩ := fl ((x 5 + 4 * g0 * x 4 + 6 * (g0 : ℝ) ^ 2 * x 3 + 4 * (g0 : ℝ) ^ 3 * x 2 + (g0 : ℝ) ^ 4 * x 1)
    + 2 * (g1 * (x 2 + g0 * x 1) - g2 * x 1))
  obtain ⟨g6, h6⟩ := fl ((x 6 + 5 * g0 * x 5 + 10 * (g0 : ℝ) ^ 2 * x 4 + 10 * (g0 : ℝ) ^ 3 * x 3
      + 5 * (g0 : ℝ) ^ 4 * x 2 + (g0 : ℝ) ^ 5 * x 1)
    + 5 * (g1 * (x 3 + 2 * g0 * x 2 + (g0 : ℝ) ^ 2 * x 1) - g3 * x 1)
    + (g1 * (x 4 + 3 * g0 * x 3 + 3 * (g0 : ℝ) ^ 2 * x 2 + (g0 : ℝ) ^ 3 * x 1) - g4 * x 1)
    - 3 * (g2 * (x 3 + 2 * g0 * x 2 + (g0 : ℝ) ^ 2 * x 1) - g3 * (x 2 + g0 * x 1)))
  refine ⟨(![g0, g1, g2, g3, g4, g5, g6] : Fin 7 → ℤ), ?_⟩
  change law (c (![g0, g1, g2, g3, g4, g5, g6] : Fin 7 → ℤ)) x ∈ _
  constructor <;> intro i <;> fin_cases i <;> simp [law, c] <;> linarith

/-- The central direction. -/
def ez (t : ℝ) : Fin 7 → ℝ := ![0, 0, 0, 0, 0, 0, t]

lemma law_ez (g x : Fin 7 → ℝ) (t : ℝ) : law g (x + ez t) = law g x + ez t := by
  ext i; fin_cases i <;> simp [law, ez] <;> ring

/-- Translation along the centre. -/
noncomputable def shift (t : ℝ) : Mq 7 (NN ℤ) → Mq 7 (NN ℤ) :=
  Quotient.lift (fun x => pr 7 (NN ℤ) (x + ez t)) (by
    rintro x y ⟨g, rfl⟩
    change pr 7 (NN ℤ) (law (c g) y + ez t) = _
    rw [← law_ez]; exact pr_smul g _)

lemma shift_pr (t : ℝ) (x : Fin 7 → ℝ) : shift t (pr 7 (NN ℤ) x) = pr 7 (NN ℤ) (x + ez t) := rfl

lemma ez_add (s t : ℝ) : ez (s + t) = ez s + ez t := by
  ext i; fin_cases i <;> simp [ez]

lemma shift_shift (s t : ℝ) (m) : shift s (shift t m) = shift (s + t) m := by
  obtain ⟨x, rfl⟩ := pr_surj m
  rw [shift_pr, shift_pr, shift_pr, ez_add, add_assoc, add_comm (ez t)]

lemma shift_int (k : ℤ) (m) : shift k m = m := by
  obtain ⟨x, rfl⟩ := pr_surj m
  let g : NN ℤ := (![0, 0, 0, 0, 0, 0, k] : Fin 7 → ℤ)
  have hx : g • x = x + ez k := by
    change law (c g) x = _
    ext i; fin_cases i <;> simp [law, c, ez, g, add_comm]
  rw [shift_pr, ← hx, pr_smul]

lemma shift_exp {a b : ℝ} (h : Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b)) (m) :
    shift a m = shift b m := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have : a = b + k := by
    have := Real.pi_pos
    field_simp at hk
    nlinarith
  rw [this, ← shift_shift, shift_int]

/-- Angle in turns. -/
noncomputable def tau (z : Circle) : ℝ := Complex.arg z / (2 * Real.pi)

lemma exp_tau (z : Circle) : Circle.exp (2 * Real.pi * tau z) = z := by
  rw [tau, mul_div_cancel₀ _ (by positivity), Circle.exp_arg]

lemma tau_smooth : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ tau 1 := by
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.log w).im / (2 * Real.pi)) ((1 : Circle) : ℂ) := by
    have h3 : ContDiffAt ℂ ∞ Complex.log ((1 : Circle) : ℂ) := Complex.contDiffAt_log (by simp)
    exact (Complex.imCLM.contDiff.contDiffAt.comp _ (h3.restrict_scalars ℝ)).div_const _
  exact (h2.contMDiffAt.comp (1 : Circle) h1.contMDiffAt).congr_of_eventuallyEq
    (Eventually.of_forall fun z => by simp [tau, Complex.log_im]; rfl)

end NN

theorem nil_action : ¬ OMA.S_mo_250386.HasOnlyTrivialCircleAction 7 (Mq 7 (NN ℤ)) := by
  intro h
  let act : Circle × Mq 7 (NN ℤ) → Mq 7 (NN ℤ) := fun p => NN.shift (NN.tau p.1) p.2
  have hloc : ∀ z₀ z m, act (z, m) = NN.shift (NN.tau z₀ + NN.tau (z * z₀⁻¹)) m := by
    intro z₀ z m
    refine NN.shift_exp ?_ m
    rw [NN.exp_tau, mul_add, Circle.exp_add, NN.exp_tau, NN.exp_tau]
    simp
  have hsm : ContMDiff ((𝓡 1).prod (𝓡 7)) (𝓡 7) ∞ act := by
    refine smooth_of_pull (Γ := NN ℤ) (I := 𝓡 1) ?_
    rintro ⟨z₀, x₀⟩
    have h1 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, Fin 7 → ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Circle × (Fin 7 → ℝ) => NN.tau (p.1 * z₀⁻¹)) (z₀, x₀) := by
      have h2 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, Fin 7 → ℝ)) (𝓡 1) ∞
          (fun p : Circle × (Fin 7 → ℝ) => p.1 * z₀⁻¹) (z₀, x₀) := contMDiffAt_fst.mul contMDiffAt_const
      refine ContMDiffAt.comp (z₀, x₀) (g := NN.tau) ?_ h2
      simpa using NN.tau_smooth
    have h3 : ContDiff ℝ ∞ (fun q : ℝ × (Fin 7 → ℝ) => q.2 + NN.ez (NN.tau z₀ + q.1)) := by
      refine contDiff_snd.add (contDiff_pi.2 fun i => ?_)
      fin_cases i <;> simp [NN.ez] <;> fun_prop
    have h4 : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, Fin 7 → ℝ)) 𝓘(ℝ, ℝ × (Fin 7 → ℝ)) ∞
        (fun p : Circle × (Fin 7 → ℝ) => (NN.tau (p.1 * z₀⁻¹), p.2)) (z₀, x₀) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact h1.prodMk contMDiffAt_snd
    have h5 := (pr_smooth (Γ := NN ℤ) _).comp (z₀, x₀) (h3.contMDiff.contMDiffAt.comp (z₀, x₀) h4)
    refine h5.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    exact (hloc z₀ p.1 _).trans (NN.shift_pr _ _)
  have h1 := h act hsm (fun m => by
      change NN.shift (NN.tau 1) m = m
      have : NN.tau 1 = ((0 : ℤ) : ℝ) := by simp [NN.tau]
      rw [this, NN.shift_int])
    (fun z₁ z₂ m => by
      change NN.shift _ m = NN.shift _ (NN.shift _ m)
      rw [NN.shift_shift]
      refine NN.shift_exp ?_ m
      rw [NN.exp_tau, mul_add, Circle.exp_add, NN.exp_tau, NN.exp_tau])
    (Circle.exp (2 * Real.pi * (1 / 2))) (pr 7 (NN ℤ) 0)
  have h2 : NN.shift (1 / 2) (pr 7 (NN ℤ) 0) = pr 7 (NN ℤ) 0 :=
    (NN.shift_exp (NN.exp_tau _).symm _).trans h1
  rw [NN.shift_pr, zero_add] at h2
  obtain ⟨g, hg⟩ := pr_eq h2
  have h3 := congrFun hg 6
  rw [NN.smul_def, NN.law_lin, map_zero, zero_add] at h3
  simp only [NN.ez, NN.c] at h3
  have h4 : (1 : ℝ) = 2 * ((g : Fin 7 → ℤ) 6 : ℝ) := by
    have : (1 / 2 : ℝ) = ((g : Fin 7 → ℤ) 6 : ℝ) := h3
    linarith
  have h5 : (1 : ℤ) = 2 * (g : Fin 7 → ℤ) 6 := by exact_mod_cast h4
  omega

end M250386
end -- P7

section -- P8
namespace M250386

/-! ### Endomorphisms of the Lie algebra have determinant zero or one -/

/-- The Lie bracket of the nilpotent group. -/
def br (x y : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![0, 0, x 0 * y 1 - x 1 * y 0, 2 * (x 0 * y 2 - x 2 * y 0), 3 * (x 0 * y 3 - x 3 * y 0),
    4 * (x 0 * y 4 - x 4 * y 0) + 4 * (x 1 * y 2 - x 2 * y 1),
    5 * (x 0 * y 5 - x 5 * y 0) + 10 * (x 1 * y 3 - x 3 * y 1) + 2 * (x 1 * y 4 - x 4 * y 1)
      - 6 * (x 2 * y 3 - x 3 * y 2)]

/-- `A` is given by its columns `A.col j`; the hypotheses are the structure relations. -/
lemma det_of_rel (A : Matrix (Fin 7) (Fin 7) ℝ)
    (h2 : ∀ i, A i 2 = br (fun i => A i 0) (fun i => A i 1) i)
    (h3 : ∀ i, 2 * A i 3 = br (fun i => A i 0) (fun i => A i 2) i)
    (h4 : ∀ i, 3 * A i 4 = br (fun i => A i 0) (fun i => A i 3) i)
    (h5 : ∀ i, 4 * A i 5 = br (fun i => A i 0) (fun i => A i 4) i)
    (h6 : ∀ i, 5 * A i 6 = br (fun i => A i 0) (fun i => A i 5) i)
    (k5 : ∀ i, 4 * A i 5 = br (fun i => A i 1) (fun i => A i 2) i)
    (k6 : ∀ i, 2 * A i 6 = br (fun i => A i 1) (fun i => A i 4) i) : A.det = 0 ∨ A.det = 1 := by
  have a02 : A 0 2 = 0 := by simpa [br] using h2 0
  have a12 : A 1 2 = 0 := by simpa [br] using h2 1
  have a22 : A 2 2 = A 0 0 * A 1 1 - A 1 0 * A 0 1 := by simpa [br] using h2 2
  have a03 : A 0 3 = 0 := by simpa [br] using h3 0
  have a13 : A 1 3 = 0 := by simpa [br] using h3 1
  have a23 : A 2 3 = 0 := by simpa [br, a02, a12] using h3 2
  have a33 : A 3 3 = A 0 0 * A 2 2 := by have := h3 3; simp [br, a02] at this; linarith
  have a04 : A 0 4 = 0 := by simpa [br] using h4 0
  have a14 : A 1 4 = 0 := by simpa [br] using h4 1
  have a24 : A 2 4 = 0 := by simpa [br, a03, a13] using h4 2
  have a34 : A 3 4 = 0 := by simpa [br, a03, a23] using h4 3
  have a44 : A 4 4 = A 0 0 * A 3 3 := by have := h4 4; simp [br, a03] at this; linarith
  have a05 : A 0 5 = 0 := by simpa [br] using h5 0
  have a15 : A 1 5 = 0 := by simpa [br] using h5 1
  have a25 : A 2 5 = 0 := by simpa [br, a04, a14] using h5 2
  have a35 : A 3 5 = 0 := by simpa [br, a04, a24] using h5 3
  have a45 : A 4 5 = 0 := by simpa [br, a04, a34] using h5 4
  have a55 : A 5 5 = A 0 0 * A 4 4 := by have := h5 5; simp [br, a04, a24, a14] at this; linarith
  have a06 : A 0 6 = 0 := by simpa [br] using h6 0
  have a16 : A 1 6 = 0 := by simpa [br] using h6 1
  have a26 : A 2 6 = 0 := by simpa [br, a05, a15] using h6 2
  have a36 : A 3 6 = 0 := by simpa [br, a05, a25] using h6 3
  have a46 : A 4 6 = 0 := by simpa [br, a05, a35] using h6 4
  have a56 : A 5 6 = 0 := by simpa [br, a05, a45, a15, a25] using h6 5
  have a66 : A 6 6 = A 0 0 * A 5 5 := by
    have := h6 6; simp [br, a05, a15, a25, a35, a45] at this; linarith
  have r3 : A 0 1 * A 2 2 = 0 := by have := k5 3; simp [br, a02, a35] at this; exact mul_eq_zero.2 this
  have r5 : A 5 5 = A 0 1 * A 4 2 + A 1 1 * A 2 2 := by
    have := k5 5; simp [br, a02, a12] at this; linarith
  have r6 : A 6 6 = A 1 1 * A 4 4 + 5 / 2 * (A 0 1 * A 5 4) := by
    have := k6 6; simp [br, a04, a14, a24, a34] at this; linarith
  by_cases hD : A 2 2 = 0
  · left
    refine Matrix.det_eq_zero_of_column_eq_zero 6 fun i => ?_
    have h66 : A 6 6 = 0 := by rw [a66, a55, a44, a33, hD]; ring
    fin_cases i <;> assumption
  · right
    have a01 : A 0 1 = 0 := (mul_eq_zero.1 r3).resolve_right hD
    rw [a01] at a22 r5 r6
    have h0 : A 0 0 ≠ 0 := fun h => hD (by rw [a22, h]; ring)
    have e1 : A 1 1 = A 0 0 ^ 3 := by
      apply mul_right_cancel₀ hD
      rw [a55, a44, a33] at r5; linarith
    have e2 : A 1 1 = A 0 0 ^ 2 := by
      have h4 : A 0 0 ^ 2 * A 2 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ h0) hD
      apply mul_right_cancel₀ h4
      rw [a66, a55, a44, a33] at r6; linarith
    have e3 : A 0 0 = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 h0)
      calc A 0 0 ^ 2 * A 0 0 = A 0 0 ^ 3 := by ring
        _ = A 0 0 ^ 2 * 1 := by rw [← e1, e2, mul_one]
    have e4 : A 1 1 = 1 := by rw [e2, e3]; norm_num
    have e5 : A 2 2 = 1 := by rw [a22, e3, e4]; norm_num
    have hT : A.BlockTriangular OrderDual.toDual := by
      intro i j hij
      change i < j at hij
      fin_cases i <;> fin_cases j <;> first | assumption | (exact absurd hij (by decide))
    rw [Matrix.det_of_lowerTriangular A hT]
    simp [Fin.prod_univ_succ]
    have f3 : A 3 3 = 1 := by rw [a33, e3, e5]; norm_num
    have f4 : A 4 4 = 1 := by rw [a44, e3, f3]; norm_num
    have f5 : A 5 5 = 1 := by rw [a55, e3, f4]; norm_num
    have f6 : A 6 6 = 1 := by rw [a66, e3, f5]; norm_num
    simp [Fin.succ, e3, e4, e5, f3, f4, f5, f6]

end M250386
end -- P8

section -- P9
namespace M250386
open MeasureTheory Filter Topology Set MulAction
open scoped ContDiff Manifold

/-! ### Inflexibility of the nilmanifold, from two facts about endomorphisms -/

/-- Fact 1: every endomorphism of the lattice extends to a smooth endomorphism of the group. -/
def ExtFact : Prop := ∀ φ : NN ℤ →* NN ℤ, ∃ Φ : (Fin 7 → ℝ) → Fin 7 → ℝ, ContDiff ℝ ∞ Φ ∧
  (∀ x y, Φ (law x y) = law (Φ x) (Φ y)) ∧ ∀ g, Φ (NN.c g) = NN.c (φ g)

/-- Fact 2: a smooth endomorphism has constant Jacobian zero or one. -/
def DetFact : Prop := ∀ Φ : (Fin 7 → ℝ) → Fin 7 → ℝ, ContDiff ℝ ∞ Φ →
  (∀ x y, Φ (law x y) = law (Φ x) (Φ y)) →
  (∀ x, (fderiv ℝ Φ x).det = 0) ∨ ∀ x, (fderiv ℝ Φ x).det = 1

lemma NN.inv_mul_mul (g x y : NN ℝ) : (g * x)⁻¹ * (g * y) = x⁻¹ * y := by group

theorem nil_inflexible (hext : ExtFact) (hdet : DetFact) :
    OMA.S_mo_250386.IsInflexible 7 (Mq 7 (NN ℤ)) (orA 7 (NN ℤ)) := by
  intro f hf d hd
  obtain ⟨F, hFc, hFl⟩ := exists_lift (Γ := NN ℤ) hf.continuous
  have hF : ContDiff ℝ ∞ F := by
    refine (lift_smooth (Γ := NN ℤ) (I := 𝓘(ℝ, Fin 7 → ℝ)) hFc ?_).contDiff
    exact (hf.comp pr_smooth).congr fun x => (hFl x).symm
  have hφ : ∀ g : NN ℤ, ∃ γ : NN ℤ, ∀ x, F (g • x) = γ • F x := fun g =>
    lifts_deck (Γ := NN ℤ) (u := fun x => F (g • x)) (v := F) (hFc.comp (smul_cont g)) hFc
      (fun x => by rw [← hFl, ← hFl, pr_smul]) 0
  choose φ hφ using hφ
  have hmul : ∀ g h, φ (g * h) = φ g * φ h := by
    intro g h
    have h1 : φ (g * h) • F 0 = (φ g * φ h) • F 0 := by
      rw [← hφ, mul_smul, hφ, hφ, mul_smul]
    have h2 : ((φ g * φ h)⁻¹ * φ (g * h)) • F 0 = F 0 := by rw [mul_smul, h1, inv_smul_smul]
    exact (inv_mul_eq_one.1 (deck_free h2)).symm
  obtain ⟨Φ, hΦ, hΦm, hΦc⟩ := hext (MonoidHom.mk' φ hmul)
  have hΦe : ∀ (g : NN ℤ) x, Φ (g • x) = φ g • Φ x := fun g x => by
    rw [NN.smul_def, NN.smul_def, hΦm, hΦc]; rfl
  -- the homotopy from `Φ` to `F`
  let H : ℝ × (Fin 7 → ℝ) → Fin 7 → ℝ := fun p => law (Φ p.2) (p.1 • law (linv (Φ p.2)) (F p.2))
  have hH : ContDiff ℝ ∞ H :=
    NN.law_smooth₂.comp ((hΦ.comp contDiff_snd).prodMk (contDiff_fst.smul
      (NN.law_smooth₂.comp ((NN.linv_smooth.comp (hΦ.comp contDiff_snd)).prodMk (hF.comp contDiff_snd)))))
  have hinv : ∀ g x y : Fin 7 → ℝ, law (linv (law g x)) (law g y) = law (linv x) y := fun g x y =>
    NN.inv_mul_mul g x y
  have hHe : ∀ t (g : NN ℤ) x, H (t, g • x) = φ g • H (t, x) := by
    intro t g x
    simp only [H, hΦe, hφ]
    simp only [NN.smul_def, hinv, law_assoc]
  have hH0 : (fun y => H (0, y)) = Φ := funext fun y => by
    simp only [H, zero_smul]; exact mul_one (M := NN ℝ) (Φ y)
  have hH1 : (fun y => H (1, y)) = F := funext fun y => by
    simp only [H, one_smul]; exact mul_inv_cancel_left (G := NN ℝ) (Φ y) (F y)
  obtain ⟨D, K, hS, hDm, hK, hDK, hcov⟩ := exists_fund (Γ := NN ℤ) isCompact_Icc NN.cover
  have hfd := hS.fund hDm
  have hj := jac_homotopy hfd hDm hK hDK hcov hH φ hHe 0 1
  rw [hH0, hH1, degree_integral hS hDm hK hDK hF hFl hd] at hj
  have hDf : volume D < ⊤ := (measure_mono (hDK.trans interior_subset)).trans_lt hK.measure_lt_top
  have hv : volume.real D ≠ 0 := fun h =>
    hfd.measure_ne_zero (NeZero.ne _) ((measureReal_eq_zero_iff hDf.ne).1 h)
  rcases hdet Φ hΦ hΦm with h | h
  · left
    simp only [h, integral_zero] at hj
    exact_mod_cast (mul_eq_zero.1 hj.symm).resolve_right hv
  · right; left
    simp only [h, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at hj
    have : (d : ℝ) = 1 := mul_right_cancel₀ hv (by rw [one_mul]; exact hj.symm)
    exact_mod_cast this

theorem disproof_of_facts (hext : ExtFact) (hdet : DetFact) : ¬ (type_of% @OMA.S_mo_250386.main) := by
  rintro (h | h)
  · haveI := compact_quot (Γ := NN ℤ) isCompact_Icc NN.cover
    exact nil_action (h 7 (Mq 7 (NN ℤ)) (orA 7 (NN ℤ)) (nil_inflexible hext hdet))
  · haveI := compact_quot (Γ := HW) isCompact_Icc HW.cover
    exact hw_flexible (h 3 (Mq 3 HW) (orA 3 HW) hw_trivial)

end M250386
end -- P9

section -- P10
namespace M250386
open MeasureTheory Filter Topology Set MulAction
open scoped ContDiff Manifold

/-! ### Smooth endomorphisms have constant Jacobian zero or one -/

/-- Derivative of `y ↦ law y x` at zero. -/
def rgt (x w : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![w 0, w 1, w 2 + w 0 * x 1, w 3 + 2 * w 0 * x 2, w 4 + 3 * w 0 * x 3,
    w 5 + 4 * w 0 * x 4 + 2 * (w 1 * x 2 - w 2 * x 1),
    w 6 + 5 * w 0 * x 5 + 5 * (w 1 * x 3 - w 3 * x 1) + (w 1 * x 4 - w 4 * x 1) - 3 * (w 2 * x 3 - w 3 * x 2)]

/-- Higher order terms of `lin x w - rgt x w`, all divisible by `x 0`. -/
def hot (x w : Fin 7 → ℝ) : Fin 7 → ℝ :=
  ![0, 0, 0, x 0 * w 1, x 0 ^ 2 * w 1 + 3 * x 0 * w 2,
    x 0 ^ 3 * w 1 + 2 * x 1 * w 1 + 4 * x 0 ^ 2 * w 2 + 6 * x 0 * w 3,
    x 0 ^ 4 * w 1 + 5 * x 1 * x 0 * w 1 + x 1 * x 0 ^ 2 * w 1 - 3 * (x 2 * x 0 - x 3) * w 1
      + 5 * x 0 ^ 3 * w 2 + 10 * x 1 * w 2 + 3 * x 1 * x 0 * w 2 - 6 * x 2 * w 2
      + 10 * x 0 ^ 2 * w 3 + 3 * x 1 * w 3 + 10 * x 0 * w 4]

lemma lin_sub_rgt (x w : Fin 7 → ℝ) : NN.lin x w - rgt x w = br x w + x 0 • hot x w := by
  have h : ∀ i, NN.lin x w i = law x w i - x i := fun i => by rw [NN.law_lin]; simp
  ext i
  change NN.lin x w i - rgt x w i = br x w i + x 0 * hot x w i
  rw [h]
  fin_cases i <;> simp [law, rgt, br, hot] <;> ring

lemma quad_deriv (a b : ℝ) {e : ℝ → ℝ} (he : DifferentiableAt ℝ e 0) :
    HasDerivAt (fun t : ℝ => a + b * t + t ^ 2 * e t) b 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul b).const_add a
  have h2 := ((hasDerivAt_id (0 : ℝ)).fun_pow 2).fun_mul he.hasDerivAt
  exact (h1.fun_add h2).congr_deriv (by simp)

lemma rgt_deriv (x w : Fin 7 → ℝ) : HasDerivAt (fun t : ℝ => law (t • w) x) (rgt x w) 0 := by
  refine hasDerivAt_pi.2 fun i => ?_
  let e : Fin 7 → ℝ → ℝ := ![fun _ => 0, fun _ => 0, fun _ => 0, fun _ => w 0 ^ 2 * x 1,
    fun t => 3 * w 0 ^ 2 * x 2 + t * w 0 ^ 3 * x 1,
    fun t => 6 * w 0 ^ 2 * x 3 + 4 * t * w 0 ^ 3 * x 2 + t ^ 2 * w 0 ^ 4 * x 1 + 2 * w 1 * w 0 * x 1,
    fun t => 10 * w 0 ^ 2 * x 4 + 10 * t * w 0 ^ 3 * x 3 + 5 * t ^ 2 * w 0 ^ 4 * x 2 + t ^ 3 * w 0 ^ 5 * x 1
      + 5 * w 1 * (2 * w 0 * x 2 + t * w 0 ^ 2 * x 1)
      + w 1 * (3 * w 0 * x 3 + 3 * t * w 0 ^ 2 * x 2 + t ^ 2 * w 0 ^ 3 * x 1)
      - 3 * (w 2 * (2 * w 0 * x 2 + t * w 0 ^ 2 * x 1) - w 3 * w 0 * x 1)]
  have he : DifferentiableAt ℝ (e i) 0 := by
    fin_cases i <;> simp only [e] <;> simp <;> fun_prop
  refine (quad_deriv (x i) (rgt x w i) he).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  fin_cases i <;> simp [law, rgt, e] <;> ring

lemma comp_curve {G : (Fin 7 → ℝ) → Fin 7 → ℝ} {L : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ)} {γ : ℝ → Fin 7 → ℝ}
    {w : Fin 7 → ℝ} (hG : HasFDerivAt G L (γ 0)) (h : HasDerivAt γ w 0) :
    HasDerivAt (fun t => G (γ t)) (L w) 0 := hG.comp_hasDerivAt 0 h

lemma rgt_curve (x : Fin 7 → ℝ) {γ : ℝ → Fin 7 → ℝ} {w : Fin 7 → ℝ} (h : HasDerivAt γ w 0) (h0 : γ 0 = 0) :
    HasDerivAt (fun t : ℝ => law (γ t) x) (rgt x w) 0 := by
  have hd : DifferentiableAt ℝ (fun y : Fin 7 → ℝ => law y x) 0 :=
    (NN.law_smooth₂.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) 0
  have hl : HasDerivAt (fun t : ℝ => t • w) w 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have q1 : HasFDerivAt (fun y : Fin 7 → ℝ => law y x) (fderiv ℝ (fun y : Fin 7 → ℝ => law y x) 0)
      ((0 : ℝ) • w) := by rw [zero_smul]; exact hd.hasFDerivAt
  have q2 : HasFDerivAt (fun y : Fin 7 → ℝ => law y x) (fderiv ℝ (fun y : Fin 7 → ℝ => law y x) 0)
      (γ 0) := by rw [h0]; exact hd.hasFDerivAt
  have e0 : HasDerivAt (fun t : ℝ => law (t • w) x) (fderiv ℝ (fun y : Fin 7 → ℝ => law y x) 0 w) 0 :=
    comp_curve (G := fun y => law y x) (γ := fun t : ℝ => t • w) q1 hl
  have e1 := e0.unique (rgt_deriv x w)
  have e2 : HasDerivAt (fun t : ℝ => law (γ t) x) (fderiv ℝ (fun y : Fin 7 → ℝ => law y x) 0 w) 0 :=
    q2.comp_hasDerivAt (0 : ℝ) h
  rwa [e1] at e2

lemma br_sum (x u : Fin 7 → ℝ) (i : Fin 7) : br x u i = ∑ j, x j * br (Pi.single j 1) u i := by
  fin_cases i <;> simp [br, Fin.sum_univ_succ, Pi.single_apply, Fin.succ_ne_zero] <;> ring

lemma M_deriv {γ : ℝ → Fin 7 → ℝ} {v : Fin 7 → ℝ} (h : HasDerivAt γ v 0) (h0 : γ 0 = 0) (u : Fin 7 → ℝ) :
    HasDerivAt (fun t => NN.lin (γ t) u - rgt (γ t) u) (br v u) 0 := by
  simp only [lin_sub_rgt]
  have hc : ∀ i, HasDerivAt (fun t => γ t i) (v i) 0 := hasDerivAt_pi.1 h
  have h1 : HasDerivAt (fun t => br (γ t) u) (br v u) 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    rw [br_sum v u i]
    simp only [br_sum (γ _) u i]
    exact HasDerivAt.fun_sum fun j _ => (hc j).mul_const _
  have h2 : DifferentiableAt ℝ (fun t => hot (γ t) u) 0 := by
    have hd := fun j => (hc j).differentiableAt
    refine differentiableAt_pi.2 fun i => ?_
    fin_cases i <;> simp only [hot] <;> simp <;> fun_prop
  have h3 : hot 0 u = 0 := by ext i; fin_cases i <;> simp [hot]
  exact (h1.fun_add ((hc 0).fun_smul h2.hasDerivAt)).congr_deriv (by simp [h0, h3])

theorem detFact : DetFact := by
  intro Φ hΦ hm
  have hz : ∀ x : Fin 7 → ℝ, law x 0 = x := fun x => mul_one (M := NN ℝ) x
  have hΦ0 : Φ 0 = 0 := by
    have h := congrArg (law (linv (Φ 0))) (hm 0 0)
    rw [zero_law, ← law_assoc, linv_law, zero_law] at h
    exact h.symm
  set A := fderiv ℝ Φ 0 with hA
  have hd : ∀ x, HasFDerivAt Φ (fderiv ℝ Φ x) x := fun x => (hΦ.differentiable (by simp) x).hasFDerivAt
  have hlaw : ∀ x y, HasFDerivAt (law x) (NN.lin x) y := fun x y => by
    rw [← NN.fderiv_law x y]; exact ((NN.law_smooth x).differentiable (by simp) y).hasFDerivAt
  have hline : ∀ w : Fin 7 → ℝ, HasDerivAt (fun t : ℝ => t • w) w 0 := fun w => by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have s1 : ∀ x, (fderiv ℝ Φ x).comp (NN.lin x) = (NN.lin (Φ x)).comp A := by
    intro x
    have h1 := (hd (law x 0)).comp 0 (hlaw x 0)
    have h2 := (hlaw (Φ x) (Φ 0)).comp 0 (hd 0)
    rw [hz] at h1
    exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun y => hm x y))
  have hcurve : ∀ w, HasDerivAt (fun t : ℝ => Φ (t • w)) (A w) 0 := fun w =>
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ => t • w) (by simpa using hd 0) (hline w)
  have s2 : ∀ x w, fderiv ℝ Φ x (rgt x w) = rgt (Φ x) (A w) := by
    intro x w
    have q : HasFDerivAt Φ (fderiv ℝ Φ x) (law ((0 : ℝ) • w) x) := by
      rw [zero_smul, zero_law]; exact hd x
    have h1 := q.comp_hasDerivAt (0 : ℝ) (rgt_deriv x w)
    have h2 := rgt_curve (Φ x) (hcurve w) (by simpa using hΦ0)
    exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => hm (t • w) x))
  have s4 : ∀ v w, A (br v w) = br (A v) (A w) := by
    intro v w
    have hM := M_deriv (hline v) (by simp) w
    have hM2 := M_deriv (hcurve v) (by simpa using hΦ0) (A w)
    have hD : DifferentiableAt ℝ (fun t : ℝ => fderiv ℝ Φ (t • v)) 0 :=
      (((hΦ.fderiv_right (m := ∞) (by norm_cast)).comp (contDiff_id.smul contDiff_const)).differentiable
        (by simp) 0)
    have h1 := hD.hasDerivAt.clm_apply hM
    have hM0 : NN.lin (0 : Fin 7 → ℝ) w - rgt 0 w = 0 := by
      rw [lin_sub_rgt]; ext i; fin_cases i <;> simp [br]
    have h2 : (fun t : ℝ => fderiv ℝ Φ (t • v) (NN.lin (t • v) w - rgt (t • v) w)) =
        fun t => NN.lin (Φ (t • v)) (A w) - rgt (Φ (t • v)) (A w) := funext fun t => by
      rw [map_sub, s2]; exact congrArg (· - _) (congrArg (· w) (s1 (t • v)))
    rw [h2] at h1
    have h3 := h1.unique hM2
    simpa [hM0] using h3
  have hdet : ∀ x, (fderiv ℝ Φ x).det = A.det := by
    intro x
    have h := congrArg (fun L : (Fin 7 → ℝ) →L[ℝ] (Fin 7 → ℝ) => LinearMap.det L.toLinearMap) (s1 x)
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h
    have e1 := NN.det_lin x
    have e2 := NN.det_lin (Φ x)
    rw [ContinuousLinearMap.det] at e1 e2 ⊢
    rw [e1, e2, mul_one, one_mul] at h
    exact h
  let B : Matrix (Fin 7) (Fin 7) ℝ := LinearMap.toMatrix' A.toLinearMap
  have hB : ∀ i j, B i j = A (Pi.single j 1) i := fun i j => LinearMap.toMatrix'_apply _ _ _
  have hBd : B.det = A.det := LinearMap.det_toMatrix' _
  have key : ∀ (j k l : Fin 7) (r : ℝ), br (Pi.single j 1) (Pi.single k 1) = r • Pi.single l 1 →
      ∀ i, r * B i l = br (fun i => B i j) (fun i => B i k) i := by
    intro j k l r h i
    have h1 := congrFun (s4 (Pi.single j 1) (Pi.single k 1)) i
    rw [h, map_smul] at h1
    simp only [hB]
    exact h1
  have hB01 : B.det = 0 ∨ B.det = 1 := by
    refine det_of_rel B (fun i => ?_) (key 0 2 3 2 ?_) (key 0 3 4 3 ?_) (key 0 4 5 4 ?_) (key 0 5 6 5 ?_)
      (key 1 2 5 4 ?_) (key 1 4 6 2 ?_)
    · rw [← key 0 1 2 1 (by ext i; fin_cases i <;> simp [br, Pi.single_apply]) i, one_mul]
    all_goals ext i; fin_cases i <;> simp [br, Pi.single_apply]
  rw [hBd] at hB01
  exact hB01.imp (fun h x => (hdet x).trans h) (fun h x => (hdet x).trans h)

end M250386
end -- P10

section -- P11
namespace M250386
open MeasureTheory Filter Topology Set MulAction
open scoped ContDiff Manifold

/-! ### Endomorphisms of the lattice are polynomial, so they extend -/

lemma map_law {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y : Fin 7 → R) (i : Fin 7) :
    f (law x y i) = law (fun j => f (x j)) (fun j => f (y j)) i := by
  have h2 : f 2 = 2 := map_ofNat f 2
  have h3 : f 3 = 3 := map_ofNat f 3
  have h4 : f 4 = 4 := map_ofNat f 4
  have h5 : f 5 = 5 := map_ofNat f 5
  have h6 : f 6 = 6 := map_ofNat f 6
  have h10 : f 10 = 10 := map_ofNat f 10
  fin_cases i <;> simp [law, h2, h3, h4, h5, h6, h10]

lemma law_trunc {R : Type} [CommRing R] (g a : Fin 7 → R) (i : Fin 7) :
    law g a i = g i + law (fun j => if j < i then g j else 0) a i := by
  fin_cases i <;> simp [law] <;> ring

/-- Discrete antiderivatives of polynomials are polynomials. -/
lemma antidiff (q : Polynomial ℝ) :
    ∃ p : Polynomial ℝ, ∀ k : ℤ, p.eval ((k + 1 : ℤ) : ℝ) = p.eval (k : ℝ) + q.eval (k : ℝ) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, fun k => by simp only [Polynomial.eval_add, hP, hQ]; ring⟩
  | monomial n a =>
    refine ⟨Polynomial.C (a / (n + 1)) * (Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℝ), fun k => ?_⟩
    have h := Polynomial.bernoulli_eval_one_add (n + 1) (k : ℚ)
    have e : ∀ m : ℤ, ((Polynomial.bernoulli (n + 1)).map (algebraMap ℚ ℝ)).eval (m : ℝ)
        = (((Polynomial.bernoulli (n + 1)).eval (m : ℚ) : ℚ) : ℝ) := fun m => by
      have := Polynomial.eval_map_apply (algebraMap ℚ ℝ) (p := Polynomial.bernoulli (n + 1)) (m : ℚ)
      simpa using this
    have h' : (Polynomial.bernoulli (n + 1)).eval ((k + 1 : ℤ) : ℚ)
        = (Polynomial.bernoulli (n + 1)).eval (k : ℚ) + (n + 1) * (k : ℚ) ^ n := by
      rw [show ((k + 1 : ℤ) : ℚ) = 1 + k by push_cast; ring, h]; simp
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    simp only [Polynomial.eval_mul, Polynomial.eval_C, e, h', Polynomial.eval_monomial]
    push_cast
    field_simp

/-- One parameter subgroups of the lattice are polynomial. -/
lemma pow_poly (ψ : ℤ → NN ℤ) (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) (i : Fin 7) :
    ∃ p : Polynomial ℝ, ∀ k : ℤ, NN.c (ψ k) i = p.eval (k : ℝ) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have : ∀ j, ∃ p : Polynomial ℝ, j < i → ∀ k : ℤ, NN.c (ψ k) j = p.eval (k : ℝ) := fun j => by
      by_cases h : j < i
      · obtain ⟨p, hp⟩ := ih j h
        exact ⟨p, fun _ => hp⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose p hp using this
    obtain ⟨P, hP⟩ := antidiff (law (fun j => if j < i then p j else 0)
      (fun j => Polynomial.C (NN.c (ψ 1) j)) i)
    have hs : ∀ k : ℤ, NN.c (ψ (k + 1)) i - P.eval ((k + 1 : ℤ) : ℝ) = NN.c (ψ k) i - P.eval (k : ℝ) := by
      intro k
      rw [hP, hψ, NN.c_mul, law_trunc, ← Polynomial.coe_evalRingHom, map_law]
      have : (fun j => if j < i then NN.c (ψ k) j else 0) =
          fun j => Polynomial.evalRingHom (k : ℝ) (if j < i then p j else 0) := funext fun j => by
        split_ifs with h
        · simp [hp j h k]
        · simp
      rw [this]
      simp
    refine ⟨P + Polynomial.C (NN.c (ψ 0) i - P.eval ((0 : ℤ) : ℝ)), fun k => ?_⟩
    have : NN.c (ψ k) i - P.eval (k : ℝ) = NN.c (ψ 0) i - P.eval ((0 : ℤ) : ℝ) := by
      induction k using Int.induction_on with
      | zero => rfl
      | succ m hm => rw [hs, hm]
      | pred m hm => rw [← hm, ← hs (-m - 1), sub_add_cancel]
    simp only [Polynomial.eval_add, Polynomial.eval_C, ← this]
    ring

/-- Polynomial maps from the lattice to itself. -/
def Rep (u : NN ℤ → NN ℤ) : Prop :=
  ∃ P : Fin 7 → MvPolynomial (Fin 7) ℝ, ∀ g i, NN.c (u g) i = MvPolynomial.eval (NN.c g) (P i)

lemma Rep.mul {u v : NN ℤ → NN ℤ} (hu : Rep u) (hv : Rep v) : Rep fun g => u g * v g := by
  obtain ⟨P, hP⟩ := hu
  obtain ⟨Q, hQ⟩ := hv
  refine ⟨law P Q, fun g i => ?_⟩
  rw [NN.c_mul, map_law, ← funext (hP g), ← funext (hQ g)]

lemma Rep.pow {ψ : ℤ → NN ℤ} (hψ : ∀ a b, ψ (a + b) = ψ a * ψ b) {q : NN ℤ → ℤ}
    (Q : MvPolynomial (Fin 7) ℝ) (hq : ∀ g, (q g : ℝ) = MvPolynomial.eval (NN.c g) Q) :
    Rep fun g => ψ (q g) := by
  choose p hp using pow_poly ψ hψ
  refine ⟨fun i => Polynomial.aeval Q (p i), fun g i => ?_⟩
  change _ = MvPolynomial.eval (NN.c g) (Polynomial.aeval Q (p i))
  rw [hp, hq, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval, Polynomial.eval₂_eq_sum,
    Polynomial.eval₂_eq_sum]
  simp

/-- The coordinate subgroups. -/
def e1 (i : Fin 7) (k : ℤ) : NN ℤ := (Pi.single i k : Fin 7 → ℤ)

lemma e1_add (i : Fin 7) (a b : ℤ) : e1 i (a + b) = e1 i a * e1 i b := by
  change (Pi.single i (a + b) : Fin 7 → ℤ) = law (Pi.single i a) (Pi.single i b)
  ext j
  fin_cases i <;> fin_cases j <;> simp [law]

lemma normal_form (g : Fin 7 → ℤ) : (g : NN ℤ) = e1 1 (g 1) * e1 2 (g 2) * e1 3 (g 3) * e1 4 (g 4) *
    e1 5 (g 5 - 2 * g 1 * g 2) * e1 6 (g 6 - 5 * g 1 * g 3 + 3 * g 2 * g 3 - g 1 * g 4) * e1 0 (g 0) := by
  change g = law (law (law (law (law (law (Pi.single 1 (g 1)) (Pi.single 2 (g 2))) (Pi.single 3 (g 3)))
    (Pi.single 4 (g 4))) (Pi.single 5 (g 5 - 2 * g 1 * g 2)))
    (Pi.single 6 (g 6 - 5 * g 1 * g 3 + 3 * g 2 * g 3 - g 1 * g 4))) (Pi.single 0 (g 0))
  ext j
  fin_cases j <;> simp [law] <;> ring

lemma rep_hom (φ : NN ℤ →* NN ℤ) : Rep φ := by
  have hr : ∀ i (q : (Fin 7 → ℤ) → ℤ) (Q : MvPolynomial (Fin 7) ℝ),
      (∀ g : NN ℤ, (q g : ℝ) = MvPolynomial.eval (NN.c g) Q) → Rep fun g => φ (e1 i (q g)) := fun i q Q h =>
    Rep.pow (ψ := fun k => φ (e1 i k)) (fun a b => by rw [e1_add, map_mul]) Q h
  have hX : ∀ i, Rep fun g => φ (e1 i ((g : Fin 7 → ℤ) i)) := fun i =>
    hr i (fun g => g i) (MvPolynomial.X i) fun g => by simp [NN.c]
  have h := (((((((hX 1).mul (hX 2)).mul (hX 3)).mul (hX 4)).mul
    (hr 5 (fun g => g 5 - 2 * g 1 * g 2)
      (MvPolynomial.X 5 - 2 * MvPolynomial.X 1 * MvPolynomial.X 2) fun g => by simp [NN.c])).mul
    (hr 6 (fun g => g 6 - 5 * g 1 * g 3 + 3 * g 2 * g 3 - g 1 * g 4)
      (MvPolynomial.X 6 - 5 * MvPolynomial.X 1 * MvPolynomial.X 3 + 3 * MvPolynomial.X 2 * MvPolynomial.X 3
        - MvPolynomial.X 1 * MvPolynomial.X 4) fun g => by simp [NN.c])).mul (hX 0))
  convert h using 1
  ext1 g
  conv_lhs => rw [normal_form g]
  simp only [map_mul]

theorem extFact : ExtFact := by
  intro φ
  obtain ⟨P, hP⟩ := rep_hom φ
  refine ⟨fun x i => MvPolynomial.eval x (P i), ?_, fun x y => funext fun i => ?_,
    fun g => funext fun i => (hP g i).symm⟩
  · exact contDiff_pi.2 fun i => (AnalyticOnNhd.eval_mvPolynomial (P i)).contDiff
  · let l : Fin 7 → MvPolynomial (Fin 7 ⊕ Fin 7) ℝ := fun j => MvPolynomial.X (Sum.inl j)
    let r : Fin 7 → MvPolynomial (Fin 7 ⊕ Fin 7) ℝ := fun j => MvPolynomial.X (Sum.inr j)
    have hA : ∀ u v : Fin 7 → ℝ, MvPolynomial.eval (Sum.elim u v) (MvPolynomial.aeval (law l r) (P i))
        = MvPolynomial.eval (law u v) (P i) := fun u v => by
      have h1 : (MvPolynomial.eval (Sum.elim u v)).comp (algebraMap ℝ (MvPolynomial (Fin 7 ⊕ Fin 7) ℝ))
          = RingHom.id ℝ := by ext; simp
      have h2 : (fun j => MvPolynomial.eval (Sum.elim u v) (law l r j)) = law u v := funext fun j => by
        rw [map_law]; simp [l, r]
      rw [MvPolynomial.map_aeval, h1, h2]; rfl
    have hB : ∀ u v : Fin 7 → ℝ, MvPolynomial.eval (Sum.elim u v)
        (law (fun j => MvPolynomial.rename Sum.inl (P j)) (fun j => MvPolynomial.rename Sum.inr (P j)) i)
        = law (fun j => MvPolynomial.eval u (P j)) (fun j => MvPolynomial.eval v (P j)) i := fun u v => by
      rw [map_law]
      simp [MvPolynomial.eval_rename]
    change MvPolynomial.eval (law x y) (P i)
      = law (fun j => MvPolynomial.eval x (P j)) (fun j => MvPolynomial.eval y (P j)) i
    rw [← hA, ← hB]
    congr 1
    refine MvPolynomial.funext_set (fun _ => range ((↑) : ℤ → ℝ))
      (fun _ => infinite_range_of_injective Int.cast_injective) fun z hz => ?_
    choose w hw using fun j => hz j (mem_univ j)
    obtain rfl : z = Sum.elim (NN.c fun j => w (Sum.inl j)) (NN.c fun j => w (Sum.inr j)) :=
      funext fun j => by rcases j with j | j <;> simp [NN.c, hw]
    have key : ∀ a b : NN ℤ, MvPolynomial.eval (law (NN.c a) (NN.c b)) (P i)
        = law (fun j => MvPolynomial.eval (NN.c a) (P j)) (fun j => MvPolynomial.eval (NN.c b) (P j)) i :=
      fun a b => by rw [← NN.c_mul, ← hP, map_mul, NN.c_mul, ← funext (hP a), ← funext (hP b)]
    rw [hA, hB]
    exact key _ _

end M250386
end -- P11

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250386.main) :=
  M250386.disproof_of_facts M250386.extFact M250386.detFact
