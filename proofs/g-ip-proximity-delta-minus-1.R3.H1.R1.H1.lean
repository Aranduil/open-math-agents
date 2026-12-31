import OMAReductions.R_g_ip_proximity_delta_minus_1_R3_H1_R1

-- Credit: @GusEllerm
/-!
# Image cardinality bound for integer matrices with divisible maximal minors (`H1`)

We prove that if every `m × m` minor of
`A = [-d I_m | X]` is divisible by `d ^ (m - 1)`, then there is a map `L : (Fin k → ℤ) → Fin d`
whose fibers agree modulo `d` under `X.mulVec`.

Proof:
1. Let `Λ = span_ℤ(cols A) ≤ ℤ^m` and `L₀ = d ℤ^m ≤ Λ`. Both are free `ℤ`-submodules of rank `m`.
2. Expressing a `ℤ`-basis `bΛ` of `Λ` in terms of the columns of `A` and expanding the determinant
   by multilinearity (`MultilinearMap.map_sum_finset`) yields `d^(m - 1) ∣ det(bΛ)`.
3. By `AddSubgroup.index_eq_natAbs_det` and `AddSubgroup.relIndex_mul_index`,
   `L₀.relIndex Λ * |det(bΛ)| = [ℤ^m : L₀] = d^m`, whence `L₀.relIndex Λ ≤ d`.
4. Composing `a ↦ X.mulVec a ∈ Λ` with the quotient projection `Λ → Λ / L₀` and an embedding
   `Λ / L₀ ↪ Fin d` gives the required map `L`.
-/

theorem OMA.solution : OMA.R_g_ip_proximity_delta_minus_1_R3_H1_R1.H1 := by
  classical
  intro m k d X hm hd hdet
  let A : Matrix (Fin m) (Fin m ⊕ Fin k) ℤ :=
    Matrix.fromCols ((-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) X
  let col : (Fin m ⊕ Fin k) → (Fin m → ℤ) := fun j i => A i j
  let e : Module.Basis (Fin m) ℤ (Fin m → ℤ) := Pi.basisFun ℤ (Fin m)
  let Λ : Submodule ℤ (Fin m → ℤ) := Submodule.span ℤ (Set.range col)
  let L₀ : Submodule ℤ (Fin m → ℤ) :=
    LinearMap.range ((d : ℤ) • (LinearMap.id : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ)))
  have hcol_mem : ∀ j, col j ∈ Λ := fun j => Submodule.subset_span ⟨j, rfl⟩
  have he_mem : ∀ i : Fin m, (d : ℤ) • e i ∈ Λ := by
    intro i
    have hneg : col (Sum.inl i) = (-(d : ℤ)) • e i := by
      ext j
      change ((-(d : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ)) j i = (-(d : ℤ)) * e i j
      simp [e, Pi.basisFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
    have hmem : (-(d : ℤ)) • e i ∈ Λ := hneg ▸ hcol_mem (Sum.inl i)
    have : (d : ℤ) • e i = -((-(d : ℤ)) • e i) := by rw [neg_smul, neg_neg]
    rw [this]
    exact Λ.neg_mem hmem
  have hL₀_le : L₀ ≤ Λ := by
    rintro _ ⟨x, rfl⟩
    have hx : (d : ℤ) • x = ∑ i : Fin m, x i • ((d : ℤ) • e i) := by
      ext j
      simp [e, Pi.basisFun_apply, Pi.single_apply, mul_comm]
    change (d : ℤ) • x ∈ Λ
    rw [hx]
    exact Λ.sum_mem fun i _ => Λ.smul_mem _ (he_mem i)
  have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
  have hinj_d : Function.Injective ((d : ℤ) • (LinearMap.id : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ))) := by
    intro x y hxy
    ext i
    have hi := congrFun hxy i
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hdZ hi
  let eL₀ : (Fin m → ℤ) ≃ₗ[ℤ] L₀ :=
    LinearEquiv.ofInjective ((d : ℤ) • (LinearMap.id : (Fin m → ℤ) →ₗ[ℤ] (Fin m → ℤ))) hinj_d
  let bL₀ : Module.Basis (Fin m) ℤ L₀ := e.map eL₀
  have hrank_le : Module.finrank ℤ Λ ≤ m := by
    calc Module.finrank ℤ Λ ≤ Module.finrank ℤ (Fin m → ℤ) := Submodule.finrank_le Λ
      _ = m := by simp
  have hrank_ge : m ≤ Module.finrank ℤ Λ := by
    have h1 : Module.finrank ℤ L₀ ≤ Module.finrank ℤ Λ := Submodule.finrank_mono hL₀_le
    have h2 : Module.finrank ℤ L₀ = m := by
      rw [Module.finrank_eq_card_basis bL₀, Fintype.card_fin]
    omega
  have hrank : Module.finrank ℤ Λ = m := le_antisymm hrank_le hrank_ge
  let bΛ0 := Module.Free.chooseBasis ℤ Λ
  have hcardΛ : Fintype.card (Module.Free.ChooseBasisIndex ℤ Λ) = m := by
    rw [← Module.finrank_eq_card_basis bΛ0, hrank]
  let bΛ : Module.Basis (Fin m) ℤ Λ := bΛ0.reindex (Fintype.equivFinOfCardEq hcardΛ)
  have hrep : ∀ j : Fin m, ∃ u : (Fin m ⊕ Fin k) → ℤ,
      (bΛ j : Fin m → ℤ) = ∑ r : Fin m ⊕ Fin k, u r • col r := by
    intro j
    have hmem : (bΛ j : Fin m → ℤ) ∈ Submodule.span ℤ (Set.range col) := (bΛ j).2
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨c, ?_⟩
    rw [← hc]
    exact Finsupp.sum_fintype c (fun i a => a • col i) (fun _ => zero_smul _ _)
  choose U hU using hrep
  have hdvd_det : (d : ℤ) ^ (m - 1) ∣ e.det ((↑) ∘ bΛ) := by
    have hfun : ((↑) ∘ bΛ : Fin m → (Fin m → ℤ)) =
        fun j => ∑ r ∈ (Finset.univ : Finset (Fin m ⊕ Fin k)), U j r • col r := by
      ext j i
      exact congrFun (hU j) i
    rw [hfun]
    have hml : e.det (fun j => ∑ r ∈ (Finset.univ : Finset (Fin m ⊕ Fin k)), U j r • col r) =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset (Fin m ⊕ Fin k))),
          e.det (fun j => U j (g j) • col (g j)) :=
      e.det.toMultilinearMap.map_sum_finset _ _
    rw [hml]
    refine Finset.dvd_sum fun g _ => ?_
    have hsmul : e.det (fun j => U j (g j) • col (g j)) =
        (∏ j : Fin m, U j (g j)) * e.det (fun j => col (g j)) := by
      simpa using e.det.toMultilinearMap.map_smul_univ (fun j => U j (g j)) (fun j => col (g j))
    rw [hsmul]
    apply dvd_mul_of_dvd_right
    have hdet_eq : e.det (fun j => col (g j)) = (A.submatrix id g).det := by
      rw [Module.Basis.det_apply]
      rfl
    rw [hdet_eq]
    exact hdet g
  let H₀ : AddSubgroup (Fin m → ℤ) := L₀.toAddSubgroup
  let H : AddSubgroup (Fin m → ℤ) := Λ.toAddSubgroup
  have hH₀_le : H₀ ≤ H := hL₀_le
  have hH₀_idx : H₀.index = d ^ m := by
    rw [AddSubgroup.index_eq_natAbs_det e H₀ bL₀]
    have hmat : e.toMatrix (fun x => (bL₀ x : Fin m → ℤ)) =
        (d : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
      ext i j
      change ((d : ℤ) • (e j)) i = ((d : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)) i j
      simp [e, Matrix.one_apply, Pi.single_apply]
    rw [Module.Basis.det_apply, hmat, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, Int.natAbs_pow, Int.natAbs_natCast]
  have hH_idx : H.index = (e.det ((↑) ∘ bΛ)).natAbs :=
    AddSubgroup.index_eq_natAbs_det e H bΛ
  have hmul : H₀.relIndex H * H.index = d ^ m := by
    rw [← hH₀_idx]
    exact AddSubgroup.relIndex_mul_index hH₀_le
  have hH_pos : 0 < H.index := by
    have hd_pow_pos : 0 < d ^ m := pow_pos hd m
    by_contra h0
    have : H.index = 0 := by omega
    rw [this, mul_zero] at hmul
    omega
  have hH_dvd : d ^ (m - 1) ∣ H.index := by
    rw [hH_idx]
    have := Int.natAbs_dvd_natAbs.mpr hdvd_det
    simpa [Int.natAbs_pow, Int.natAbs_natCast] using this
  have hH_ge : d ^ (m - 1) ≤ H.index := Nat.le_of_dvd hH_pos hH_dvd
  have hrel_le : H₀.relIndex H ≤ d := by
    have hpow : d ^ m = d * d ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have h1 : H₀.relIndex H * d ^ (m - 1) ≤ d * d ^ (m - 1) := by
      calc H₀.relIndex H * d ^ (m - 1) ≤ H₀.relIndex H * H.index := Nat.mul_le_mul_left _ hH_ge
        _ = d ^ m := hmul
        _ = d * d ^ (m - 1) := hpow
    exact Nat.le_of_mul_le_mul_right h1 (pow_pos hd (m - 1))
  have hrel_pos : 0 < H₀.relIndex H := by
    have hd_pow_pos : 0 < d ^ m := pow_pos hd m
    by_contra h0
    have : H₀.relIndex H = 0 := by omega
    rw [this, zero_mul] at hmul
    omega
  have hcard_q : Nat.card (H ⧸ H₀.addSubgroupOf H) = H₀.relIndex H := rfl
  have : Finite (H ⧸ H₀.addSubgroupOf H) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_q]; omega)
  let eqv : (H ⧸ H₀.addSubgroupOf H) ≃ Fin (H₀.relIndex H) :=
    (Finite.equivFin (H ⧸ H₀.addSubgroupOf H)).trans (finCongr hcard_q)
  have hX_mem : ∀ a : Fin k → ℤ, X.mulVec a ∈ Λ := by
    intro a
    have hsum : X.mulVec a = ∑ j : Fin k, a j • col (Sum.inr j) := by
      ext i
      simp [Matrix.mulVec, dotProduct, col, A, Matrix.fromCols_apply_inr, mul_comm]
    rw [hsum]
    exact Λ.sum_mem fun j _ => Λ.smul_mem _ (hcol_mem (Sum.inr j))
  let L : (Fin k → ℤ) → Fin d :=
    fun a => Fin.castLE hrel_le (eqv (QuotientAddGroup.mk ⟨X.mulVec a, hX_mem a⟩))
  refine ⟨L, fun a b hab i => ?_⟩
  have hq : (QuotientAddGroup.mk ⟨X.mulVec a, hX_mem a⟩ : H ⧸ H₀.addSubgroupOf H) =
      QuotientAddGroup.mk ⟨X.mulVec b, hX_mem b⟩ :=
    eqv.injective (Fin.castLE_injective hrel_le hab)
  rw [QuotientAddGroup.eq] at hq
  have hmem0 : X.mulVec b - X.mulVec a ∈ L₀ := by
    change -X.mulVec a + X.mulVec b ∈ H₀ at hq
    rwa [neg_add_eq_sub] at hq
  obtain ⟨y, hy⟩ := hmem0
  have hi := congrFun hy i
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply] at hi
  refine ⟨-y i, ?_⟩
  rw [Matrix.mulVec_sub, Pi.sub_apply]
  linarith
