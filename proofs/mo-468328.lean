import OMAStatements.S_mo_468328

open Module OMA.S_mo_468328

private lemma create_subtype_val {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {W : Submodule 𝕜 V} :
    ∀ {n : ℕ} (B : Fin n → End 𝕜 V) (hW : ∀ i (w : V), w ∈ W → B i w ∈ W)
      (s : Fin n → Bool) (w : W),
      (create (fun i => (B i).restrict (hW i)) s w).1 = create B s w.1
  | 0, _, _, _, _ => rfl
  | _ + 1, B, hW, s, w => by
    dsimp [create]
    cases hs : s 0 <;>
      simp [create_subtype_val (fun i => B i.succ) (fun i => hW i.succ) (fun i => s i.succ) w]

private lemma car_basis_aux (𝕜 : Type*) [RCLike 𝕜] :
    ∀ (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
      (A : Fin n → End 𝕜 V),
      (∀ i j, A i * A j + A j * A i = 0) →
      (∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0) →
      (∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0) →
      ∃ (m : ℕ) (vacuum : Fin m → V) (b : Basis (Fin m × (Fin n → Bool)) 𝕜 V),
        (∀ i j, A i (vacuum j) = 0) ∧
        ∀ j s, b (j, s) = create (fun i => (A i).adjoint) s (vacuum j)
  | 0, V, _, _, _, A, _, _, _ =>
    ⟨_, Module.finBasis 𝕜 V, (Module.finBasis 𝕜 V).reindex (Equiv.prodUnique _ _).symm,
      fun i => i.elim0, fun j s => by simp [create]⟩
  | n + 1, V, _, _, _, A, hAA, hAdj, hAA' => by
    let A0 : End 𝕜 V := A 0
    let B0 : End 𝕜 V := A0.adjoint
    have sq0 : ∀ T : End 𝕜 V, T * T + T * T = 0 → T * T = 0 := fun T h => by
      rwa [← two_smul 𝕜, smul_eq_zero, or_iff_right two_ne_zero] at h
    have hA0_sq := sq0 A0 (hAA 0 0)
    have hB0_sq := sq0 B0 (hAdj 0 0)
    have h00 : A0 * B0 + B0 * A0 = 1 := by
      simpa [A0, B0] using hAA' 0 0
    let W : Submodule 𝕜 V := LinearMap.ker A0
    have hW : ∀ X : End 𝕜 V, A0 * X + X * A0 = 0 → ∀ w : V, w ∈ W → X w ∈ W := fun X h w hw => by
      have hsum : A0 (X w) + X (A0 w) = 0 := LinearMap.congr_fun h w
      rw [LinearMap.mem_ker.1 hw, map_zero, add_zero] at hsum
      exact LinearMap.mem_ker.2 hsum
    have hW_A := fun i : Fin n => hW (A i.succ) (hAA 0 i.succ)
    have hW_Adj := fun i : Fin n => hW (A i.succ).adjoint
      ((hAA' 0 i.succ).trans (if_neg (Fin.succ_ne_zero i).symm))
    let A' : Fin n → End 𝕜 W := fun i => (A i.succ).restrict (hW_A i)
    have hAdj'_eq : ∀ i : Fin n, (A' i).adjoint = (A i.succ).adjoint.restrict (hW_Adj i) := fun i =>
      Eq.symm <| (LinearMap.eq_adjoint_iff _ _).2 fun x y =>
        LinearMap.adjoint_inner_left (A i.succ) y.1 x.1
    have hA'A' : ∀ i j, A' i * A' j + A' j * A' i = 0 := fun i j => by
      ext ⟨w, hw⟩
      exact LinearMap.congr_fun (hAA i.succ j.succ) w
    have hA'Adj : ∀ i j, (A' i).adjoint * (A' j).adjoint + (A' j).adjoint * (A' i).adjoint = 0 :=
      fun i j => by
      ext ⟨w, hw⟩
      simp only [hAdj'_eq]
      exact LinearMap.congr_fun (hAdj i.succ j.succ) w
    have hA'A'Adj : ∀ i j, A' i * (A' j).adjoint + (A' j).adjoint * A' i = if i = j then 1 else 0 :=
      fun i j => by
      ext ⟨w, hw⟩
      simp only [hAdj'_eq]
      have h := LinearMap.congr_fun (hAA' i.succ j.succ) w
      by_cases hij : i = j <;> simpa [A', hij] using h
    obtain ⟨m, vacW, bW, hvacW, hbW⟩ := car_basis_aux 𝕜 n W A' hA'A' hA'Adj hA'A'Adj
    have hAB : ∀ w : V, A0 w = 0 → (A0 * B0) w = w := fun w hw => by
      simpa [hw] using LinearMap.congr_fun h00 w
    let eV : (W × W) ≃ₗ[𝕜] V :=
      { toFun := fun p => p.1.1 + B0 p.2.1
        map_add' := fun p q => by
          simp
          abel
        map_smul' := fun r p => by
          simp [smul_add]
        invFun := fun v =>
          (⟨(A0 * B0) v, LinearMap.mem_ker.2 (LinearMap.congr_fun hA0_sq (B0 v))⟩,
           ⟨A0 v, LinearMap.mem_ker.2 (LinearMap.congr_fun hA0_sq v)⟩)
        left_inv := fun ⟨w₀, w₁⟩ => by
          have hw₀ : A0 w₀.1 = 0 := LinearMap.mem_ker.mp w₀.2
          have hw₁ : A0 w₁.1 = 0 := LinearMap.mem_ker.mp w₁.2
          have hABBw₁ : (A0 * B0) (B0 w₁.1) = 0 :=
            (congrArg A0 (LinearMap.congr_fun hB0_sq w₁.1)).trans (map_zero A0)
          ext
          · simp [map_add, hAB _ hw₀, hABBw₁]
          · simp [map_add, hw₀]
            exact hAB _ hw₁
        right_inv := fun v => by
          simpa using LinearMap.congr_fun h00 v }
    let idxEquiv : (Fin m × (Fin (n + 1) → Bool)) ≃
        (Fin m × (Fin n → Bool)) ⊕ (Fin m × (Fin n → Bool)) :=
      { toFun := fun ⟨j, s⟩ =>
          if s 0 then Sum.inr (j, fun i => s i.succ) else Sum.inl (j, fun i => s i.succ)
        invFun := Sum.elim (fun ⟨j, s'⟩ => (j, Fin.cons false s'))
          (fun ⟨j, s'⟩ => (j, Fin.cons true s'))
        left_inv := fun ⟨j, s⟩ => by
          by_cases hs : s 0
          · simp only [hs, ↓reduceIte, Sum.elim_inr]
            refine Prod.ext rfl (funext fun i => ?_)
            cases i using Fin.cases <;> simp [hs]
          · simp only [hs, Bool.false_eq_true, ↓reduceIte, Sum.elim_inl]
            refine Prod.ext rfl (funext fun i => ?_)
            cases i using Fin.cases with
            | zero => simp [hs]
            | succ k => simp
        right_inv := fun p => by
          rcases p with ⟨j, s'⟩ | ⟨j, s'⟩ <;> simp }
    let vacuum : Fin m → V := fun j => (vacW j).1
    let b : Basis (Fin m × (Fin (n + 1) → Bool)) 𝕜 V := ((bW.prod bW).map eV).reindex idxEquiv.symm
    refine ⟨m, vacuum, b, fun i j => ?_, fun j s => ?_⟩
    · cases i using Fin.cases with
      | zero => exact LinearMap.mem_ker.mp (vacW j).2
      | succ k => exact congrArg Subtype.val (hvacW k j)
    · have hbW_eq : (bW (j, fun i => s i.succ)).1 =
          create (fun i => (A i.succ).adjoint) (fun i => s i.succ) (vacuum j) := by
        rw [hbW j _]
        simp only [hAdj'_eq]
        exact create_subtype_val (fun i => (A i.succ).adjoint) hW_Adj _ _
      dsimp only [b]
      rw [Basis.reindex_apply, Equiv.symm_symm, Basis.map_apply]
      by_cases hs : s 0
      · have hidx : idxEquiv (j, s) = Sum.inr (j, fun i => s i.succ) := by
          simp [idxEquiv, hs]
        rw [hidx]
        dsimp [eV]
        rw [Basis.prod_apply_inr_fst, Basis.prod_apply_inr_snd]
        simp only [ZeroMemClass.coe_zero, zero_add]
        rw [hbW_eq]
        dsimp [create, B0, A0]
        rw [if_pos hs]
      · have hidx : idxEquiv (j, s) = Sum.inl (j, fun i => s i.succ) := by
          simp [idxEquiv, hs]
        rw [hidx]
        dsimp [eV]
        rw [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd]
        simp only [ZeroMemClass.coe_zero, map_zero, add_zero]
        rw [hbW_eq]
        dsimp [create]
        rw [if_neg hs]

theorem OMA.solution : type_of% @OMA.S_mo_468328.main := by
  intro 𝕜 V _ _ _ _ n A hAA hAdj hAA'
  exact car_basis_aux 𝕜 n V A hAA hAdj hAA'
