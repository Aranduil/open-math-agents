import OMAStatements.S_mo_217937_c2

namespace OMA.P_mo_217937_c2

open OMA.S_mo_217937_c2 Representation Topology TensorProduct
open scoped Pointwise

universe u v w x

variable {F : Type u} [Field F] {G : Type w} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type v} [AddCommGroup V] [Module F V] {W : Type v} [AddCommGroup W] [Module F W]
  {E : Type x} [Field E] [Algebra F E]

/-- contraction by a functional on `E` -/
noncomputable def ctr (l : E →ₗ[F] F) {M : Type*} [AddCommGroup M] [Module F M] :
    E ⊗[F] M →ₗ[F] M :=
  (TensorProduct.lid F M).toLinearMap ∘ₗ l.rTensor M

theorem eq_zero_of_ctr {ι : Type*} (b : Module.Basis ι F E) (M : Type*) [AddCommGroup M]
    [Module F M] (z : E ⊗[F] M) (h : ∀ i, ctr (b.coord i) z = 0) : z = 0 := by
  classical
  refine (equivFinsuppOfBasisLeft b).map_eq_zero_iff.1 (Finsupp.ext fun i => ?_)
  rw [equivFinsuppOfBasisLeft_apply]
  exact h i

theorem ctr_nat (l : E →ₗ[F] F) (ρ : Representation F G V) (σ : Representation F G W)
    (z : E ⊗[F] IntertwiningMap ρ σ) (v : V) :
    ctr l (naturalMap E ρ σ z (1 ⊗ₜ v)) = ctr l z v := by
  induction z with
  | tmul e f =>
    change ctr l (e • (1 : E) ⊗ₜ[F] f v) = ctr l (e ⊗ₜ f) v
    rw [smul_tmul', smul_eq_mul, mul_one]; rfl
  | _ => simp_all

theorem nat_inj (ρ : Representation F G V) (σ : Representation F G W) :
    Function.Injective (naturalMap E ρ σ) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz =>
    eq_zero_of_ctr (.ofVectorSpace F E) _ z fun i => ?_
  ext v
  exact (ctr_nat _ ρ σ z v).symm.trans (by rw [hz]; exact map_zero _)

/-- components of an equivariant map -/
noncomputable def comp (l : E →ₗ[F] F) (ρ : Representation F G V) (σ : Representation F G W)
    (h : IntertwiningMap (extend E ρ) (extend E σ)) : IntertwiningMap ρ σ where
  toLinearMap := ctr l ∘ₗ h.toLinearMap.restrictScalars F ∘ₗ TensorProduct.mk F E V 1
  isIntertwining' g := by
    ext v
    change ctr l (h (extend E ρ g (1 ⊗ₜ v))) = σ g (ctr l (h (1 ⊗ₜ v)))
    rw [h.isIntertwining]
    generalize h (1 ⊗ₜ[F] v) = y
    induction y with
    | tmul e f => exact (map_smul (σ g) (l e) f).symm
    | _ => simp_all

theorem nat_surj {ι : Type*} (b : Module.Basis ι F E) (ρ : Representation F G V)
    (σ : Representation F G W) (h : IntertwiningMap (extend E ρ) (extend E σ)) (S : Finset ι)
    (hS : ∀ i ∉ S, comp (b.coord i) ρ σ h = 0) : ∃ z, naturalMap E ρ σ z = h := by
  classical
  refine ⟨∑ i ∈ S, b i ⊗ₜ comp (b.coord i) ρ σ h, ?_⟩
  apply IntertwiningMap.ext
  ext v
  refine sub_eq_zero.1 (eq_zero_of_ctr b _ _ fun j => ?_)
  rw [map_sub, sub_eq_zero]
  refine (ctr_nat _ ρ σ _ v).trans (DFunLike.congr_fun (?_ : _ = comp (b.coord j) ρ σ h) v)
  simpa [ctr, Finsupp.single_apply] using fun hj => (hS j hj).symm

theorem exists_cos [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ U := by
  obtain ⟨C, hC, hCU, hCc⟩ := local_compact_nhds hU
  obtain ⟨O, hO, h1, hOC⟩ := loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.mp hC
  have hOc := hCc.of_isClosed_subset hO.1 hOC
  obtain ⟨T, hT, hOT⟩ := compact_open_separated_mul_left hOc hO.2 subset_rfl
  have hKo : IsOpen (MulAction.stabilizer G O : Set G) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1) <| Filter.mem_of_superset
      (Filter.inter_mem hT (inv_mem_nhds_one G hT)) fun g hg =>
      (Set.smul_set_subset_iff.2 fun x hx => hOT (Set.mul_mem_mul hg.1 hx)).antisymm
        (Set.subset_smul_set_iff.2 <| Set.smul_set_subset_iff.2 fun x hx =>
          hOT (Set.mul_mem_mul hg.2 hx))
  have hKO : (MulAction.stabilizer G O : Set G) ⊆ O := fun g (hg : g • O = O) =>
    hg ▸ ⟨1, h1, mul_one g⟩
  exact ⟨_, hKo, hOc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hKo) hKO,
    hKO.trans (hOC.trans hCU)⟩

theorem average [CharZero F] (ρ : Representation F G V) (hρ : IsSmooth ρ) (K : Subgroup G)
    (hK : IsCompact (K : Set G)) (S : Submodule F V) (v : V) (hv : ∀ k ∈ K, ρ k v - v ∈ S) :
    ∃ v' ∈ fixed ρ K, v' - v ∈ S := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hf : IsLocallyConstant fun k : K => ρ k v := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun k => ?_
    obtain ⟨H, hH, hvH⟩ := hρ v
    refine ⟨{x : K | (k : G)⁻¹ * x ∈ H}, hH.preimage (by fun_prop), by simp, fun x hx => ?_⟩
    conv_rhs => rw [← hvH _ hx]
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  obtain ⟨O, hO⟩ : ∃ O : Finset V, ∀ y, y ∈ O ↔ ∃ k : K, ρ k v = y :=
    ⟨hf.range_finite.toFinset, by simp⟩
  have hne : (O.card : F) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem ((hO v).2 ⟨1, by simp⟩))
  have hsub : (O.card : F)⁻¹ • ∑ y ∈ O, y - v = (O.card : F)⁻¹ • ∑ y ∈ O, (y - v) := by
    simp [smul_sub, ← Nat.cast_smul_eq_nsmul F, hne]
  refine ⟨_, fun k hk => ?_, hsub ▸ S.smul_mem _ (S.sum_mem fun y hy => ?_)⟩
  · rw [map_smul, map_sum]
    congr 1
    have h : ∀ g ∈ K, ∀ y ∈ O, ρ g y ∈ O := fun g hg y hy => by
      obtain ⟨x, rfl⟩ := (hO y).1 hy
      exact (hO _).2 ⟨⟨g, hg⟩ * x, by simp⟩
    exact Finset.sum_bijective _ (ρ.apply_bijective k)
      (fun y => ⟨h k hk y, fun hy => by simpa using h _ (inv_mem hk) _ hy⟩) fun _ _ => rfl
  · obtain ⟨x, rfl⟩ := (hO y).1 hy
    exact hv x x.2

/-- the subrepresentation generated by the `K`-fixed vectors -/
def gen (ρ : Representation F G V) (K : Subgroup G) : Submodule F V :=
  Submodule.span F {x : V | ∃ g : G, ∃ v ∈ fixed ρ K, x = ρ g v}

/-- the quotient of `V` by `gen` -/
def quo (ρ : Representation F G V) (K : Subgroup G) :=
  ρ.quotient (gen ρ K) fun h => by
    rw [gen, Submodule.span_le]
    rintro _ ⟨g, v, hv, rfl⟩
    exact Submodule.subset_span ⟨h * g, v, hv, by simp⟩

/-- the direct sum of the quotients -/
noncomputable def qrep (ρ : Representation F G V) (K : ℕ → Subgroup G) :
    Representation F G (Π₀ n, V ⧸ gen ρ (K n)) :=
  directSum fun n => quo ρ (K n)

theorem qrep_single (ρ : Representation F G V) (K : ℕ → Subgroup G) (g : G) (n : ℕ) (v : V) :
    qrep ρ K g (DFinsupp.single n (Submodule.Quotient.mk v)) =
      DFinsupp.single n (Submodule.Quotient.mk (ρ g v)) :=
  DFinsupp.mapRange_single (hf := fun _ => map_zero _)

/-- the map from `V` to the direct sum of the quotients -/
noncomputable def phi (ρ : Representation F G V) (K : ℕ → Subgroup G)
    (N : V → ℕ) (hN : ∀ v, ∀ n, N v ≤ n → v ∈ gen ρ (K n)) : IntertwiningMap ρ (qrep ρ K) where
  toFun v := ⟨fun n => Submodule.Quotient.mk v, Trunc.mk ⟨Multiset.range (N v), fun n =>
    (lt_or_ge n (N v)).imp Multiset.mem_range.2 fun h =>
      (Submodule.Quotient.mk_eq_zero _).2 (hN v n h)⟩⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  isIntertwining' _ := by ext; rfl

theorem qrep_adm [CharZero F] (ρ : Representation F G V) (hρ : IsSmoothAdmissible ρ)
    (K : ℕ → Subgroup G) (N : V → ℕ) (hN : ∀ v, ∀ n, N v ≤ n → v ∈ gen ρ (K n)) :
    IsSmoothAdmissible (qrep ρ K) := by
  classical
  refine ⟨fun y => ?_, fun L hLo hLc => ?_⟩
  · induction y using DFinsupp.induction with
    | h0 => exact ⟨⊤, isOpen_univ, zero_mem _⟩
    | ha n b f _ _ ih =>
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ b
      obtain ⟨H, hH, hv⟩ := hρ.1 v
      obtain ⟨L, hL, hf⟩ := ih
      refine ⟨H ⊓ L, hH.inter hL, add_mem (fun k hk => ?_) fun k hk => hf k hk.2⟩
      rw [qrep_single, hv k hk.1]
  · have := hρ.2 L hLo hLc
    obtain ⟨T, hT⟩ := Module.Finite.iff_fg.mp this
    refine Submodule.finiteDimensional_of_le (S₂ := ⨆ n : Fin (T.sup N), (fixed ρ L).map
      (DFinsupp.lsingle (M := fun n => V ⧸ gen ρ (K n)) n ∘ₗ (gen ρ (K n)).mkQ)) fun y hy => ?_
    rw [← DFinsupp.sum_single (f := y)]
    refine Submodule.dfinsuppSum_mem _ _ _ fun n hn => ?_
    obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (y n)
    obtain ⟨v', h1, h2⟩ := average ρ hρ.1 L hLc (gen ρ (K n)) v fun k hk => by
      have := DFunLike.congr_fun (hy k hk) n
      change quo ρ (K n) k (y n) = y n at this
      rw [← hv] at this
      exact (Submodule.Quotient.eq _).1 this
    have e := ((Submodule.Quotient.eq _).2 h2).trans hv
    have : n < T.sup N := not_le.1 fun h => hn <| e ▸ (Submodule.Quotient.mk_eq_zero _).2
      ((show fixed ρ L ≤ gen ρ (K n) from
        hT ▸ Submodule.span_le.2 fun t ht => hN t n ((Finset.le_sup ht).trans h)) h1)
    exact Submodule.mem_iSup_of_mem ⟨n, this⟩ ⟨v', h1, congrArg (DFinsupp.single n) e⟩

end OMA.P_mo_217937_c2

open OMA.S_mo_217937_c2 OMA.P_mo_217937_c2 Representation Topology TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_217937_c2.main := by
  intro G _ _ _ _ _ _ F _ E _ _ V _ _ ρ hρ
  classical
  have A : (GeneratedByFixed ρ ∨ FiniteDimensional F E) →
      ∀ (W : Type _) [AddCommGroup W] [Module F W] (σ : Representation F G W),
        Function.Bijective (naturalMap E ρ σ) := by
    rintro (⟨K, h1, h2, h3⟩ | h) W _ _ σ <;> refine ⟨nat_inj ρ σ, fun f => ?_⟩
    swap
    · exact nat_surj (Module.finBasis F E) ρ σ f .univ (by simp)
    obtain ⟨T, hT⟩ := Module.Finite.iff_fg.mp (hρ.2 K h1 h2)
    let b := Module.Basis.ofVectorSpace F E
    refine nat_surj b ρ σ f (T.biUnion fun t =>
      (equivFinsuppOfBasisLeft b (f (1 ⊗ₜ t))).support) fun i hi => ?_
    have h0 : fixed ρ K ≤ LinearMap.ker (comp (b.coord i) ρ σ f).toLinearMap := by
      rw [← hT, Submodule.span_le]
      intro t ht
      by_contra hne
      refine hi (Finset.mem_biUnion.2 ⟨t, ht, Finsupp.mem_support_iff.2 ?_⟩)
      rw [equivFinsuppOfBasisLeft_apply]
      exact hne
    apply IntertwiningMap.ext
    refine LinearMap.ext_on h3 ?_
    rintro _ ⟨g, v, hv, rfl⟩
    change comp (b.coord i) ρ σ f (ρ g v) = 0
    rw [IntertwiningMap.isIntertwining, show comp (b.coord i) ρ σ f v = 0 from h0 hv, map_zero]
  refine ⟨A, fun _ _ => ⟨fun h => or_iff_not_imp_right.2 fun hE => ?_,
    fun h W _ _ σ _ => A h W σ⟩⟩
  obtain ⟨B, hB⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose K Ko Kc KB using fun n => exists_cos (B n) (hB.1.mem_of_mem trivial)
  have hN : ∀ v : V, ∃ N, ∀ n, N ≤ n → v ∈ gen ρ (K n) := by
    intro v
    obtain ⟨H, hH, hv⟩ := hρ.1 v
    obtain ⟨N, -, hN⟩ := hB.1.mem_iff.mp (hH.mem_nhds H.one_mem)
    exact ⟨N, fun n hn => Submodule.subset_span
      ⟨1, v, fun k hk => hv k (hN (hB.2 hn (KB n hk))), by simp⟩⟩
  choose N hN using hN
  let b := Module.Basis.ofVectorSpace F E
  have : Infinite (Module.Basis.ofVectorSpaceIndex F E) :=
    not_finite_iff_infinite.1 fun _ => hE (Module.Finite.of_basis b)
  let em := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex F E)
  let θ : (Π₀ n, V ⧸ gen ρ (K n)) →ₗ[F] E ⊗[F] Π₀ n, V ⧸ gen ρ (K n) :=
    DFinsupp.lsum ℕ fun n => TensorProduct.mk F E _ (b (em n)) ∘ₗ
      DFinsupp.lsingle (M := fun n => V ⧸ gen ρ (K n)) n
  have θs : ∀ n a, θ (DFinsupp.single n a) = b (em n) ⊗ₜ DFinsupp.single n a := by
    intro n a; simp [θ]
  have θe : ∀ g y, θ (qrep ρ K g y) = extend E (qrep ρ K) g (θ y) := by
    intro g y
    induction y using DFinsupp.induction with
    | h0 => simp
    | ha n a f _ _ ih =>
      rw [map_add, map_add, ih, map_add, map_add]
      congr 1
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
      rw [qrep_single, θs, θs, ← qrep_single]
      rfl
  have θc : ∀ n y, ctr (b.coord (em n)) (θ y) = DFinsupp.single n (y n) := by
    intro n y
    induction y using DFinsupp.induction with
    | h0 => simp
    | ha m a f _ _ ih =>
      rw [map_add, map_add, ih, θs, DFinsupp.add_apply, DFinsupp.single_add]
      congr 1
      obtain rfl | h := eq_or_ne m n
      · simp [ctr]
      · simp [ctr, DFinsupp.single_eq_of_ne h.symm, h]
  let ψ : IntertwiningMap (extend E ρ) (extend E (qrep ρ K)) :=
    { toLinearMap := LinearMap.liftBaseChange E (θ ∘ₗ (phi ρ K N hN).toLinearMap)
      isIntertwining' := fun g => by
        ext v
        change (1 : E) • θ (phi ρ K N hN (ρ g v)) =
          extend E (qrep ρ K) g ((1 : E) • θ (phi ρ K N hN v))
        rw [one_smul, one_smul, IntertwiningMap.isIntertwining, θe] }
  obtain ⟨z, hz⟩ := (h _ _ (qrep_adm ρ hρ K N hN)).2 ψ
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    ((equivFinsuppOfBasisLeft b z).support.preimage em em.injective.injOn)
  rw [Finset.mem_preimage, Finsupp.notMem_support_iff, equivFinsuppOfBasisLeft_apply] at hn
  refine ⟨K n, Ko n, Kc n, eq_top_iff.2 fun v _ => (Submodule.Quotient.mk_eq_zero _).1 ?_⟩
  have h1 := ctr_nat (b.coord (em n)) ρ (qrep ρ K) z v
  rw [hz, show ψ (1 ⊗ₜ v) = θ (phi ρ K N hN v) from
    (LinearMap.liftBaseChange_tmul _ _ _ _).trans (one_smul _ _), θc] at h1
  exact (DFinsupp.single_eq_same (i := n)).symm.trans
    (DFunLike.congr_fun (h1.trans (DFunLike.congr_fun hn v)) n)
