import OMAStatements.S_mo_453978_c2

namespace Mo453978C2Proof

open OMA.S_mo_453978_c2

/-! ### Section 0: Internal Topology and Group Structure on `Lim G` -/

/-- Discrete wrapper around the finite quotient `Q N = G ⧸ N.toSubgroup` to avoid
typeclass diamonds with the quotient topology when `G` is already a topological group. -/
def DiscQ {G : Type*} [Group G] (N : Idx G) := Q N

instance instGroupDiscQ {G : Type*} [Group G] (N : Idx G) : Group (DiscQ N) :=
  inferInstanceAs (Group (Q N))

instance instFiniteDiscQ {G : Type*} [Group G] (N : Idx G) : Finite (DiscQ N) :=
  inferInstanceAs (Finite (Q N))

instance instTopologicalSpaceDiscQ {G : Type*} [Group G] (N : Idx G) :
    TopologicalSpace (DiscQ N) := ⊥

instance instDiscreteTopologyDiscQ {G : Type*} [Group G] (N : Idx G) :
    DiscreteTopology (DiscQ N) := ⟨rfl⟩

instance instCompactSpaceDiscQ {G : Type*} [Group G] (N : Idx G) :
    CompactSpace (DiscQ N) := Finite.compactSpace

instance instT2SpaceDiscQ {G : Type*} [Group G] (N : Idx G) :
    T2Space (DiscQ N) := inferInstance

instance instIsTopologicalGroupDiscQ {G : Type*} [Group G] (N : Idx G) :
    IsTopologicalGroup (DiscQ N) := inferInstance

/-- Projection of `Lim G` into the compact Hausdorff product of discrete finite quotients. -/
def limToPi {G : Type*} [Group G] (x : Lim G) : (N : Idx G) → DiscQ N := x.1

lemma limToPi_injective {G : Type*} [Group G] : Function.Injective (limToPi (G := G)) :=
  fun _ _ h => Subtype.ext h

instance instTopologicalSpaceLim {G : Type*} [Group G] : TopologicalSpace (Lim G) :=
  TopologicalSpace.induced limToPi inferInstance

lemma isInducing_limToPi {G : Type*} [Group G] :
    Topology.IsInducing (limToPi (G := G)) := ⟨rfl⟩

lemma isEmbedding_limToPi {G : Type*} [Group G] :
    Topology.IsEmbedding (limToPi (G := G)) :=
  ⟨isInducing_limToPi, limToPi_injective⟩

lemma continuous_limToPi {G : Type*} [Group G] : Continuous (limToPi (G := G)) :=
  isInducing_limToPi.continuous

/-- Evaluation of `x : Lim G` at coordinate `N : Idx G` into discrete `DiscQ N`. -/
def evalLim {G : Type*} [Group G] (N : Idx G) (x : Lim G) : DiscQ N := limToPi x N

lemma continuous_evalLim {G : Type*} [Group G] (N : Idx G) :
    Continuous (evalLim (G := G) N) :=
  (continuous_apply (A := fun K => DiscQ K) N).comp continuous_limToPi

/-- Group structure on `Lim G` defined coordinatewise. -/
instance instGroupLim {G : Type*} [Group G] : Group (Lim G) where
  one := ⟨fun _ => 1, by
    intro N M hNM g hg
    exact (QuotientGroup.eq_one_iff _).mpr (hNM ((QuotientGroup.eq_one_iff _).mp hg))⟩
  mul x y := ⟨fun N => x.1 N * y.1 N, by
    intro N M hNM g hg
    rcases QuotientGroup.mk'_surjective N.toSubgroup (x.1 N) with ⟨a, ha⟩
    rcases QuotientGroup.mk'_surjective N.toSubgroup (y.1 N) with ⟨b, hb⟩
    have hxM : residue M a = x.1 M := x.2 N M hNM a ha
    have hyM : residue M b = y.1 M := y.2 N M hNM b hb
    have habN : residue N (a * b) = residue N g := by
      rw [map_mul, ha, hb, hg]
    have habM : residue M (a * b) = residue M g :=
      QuotientGroup.eq.mpr (hNM (QuotientGroup.eq.mp habN))
    rw [← habM, map_mul, hxM, hyM]⟩
  inv x := ⟨fun N => (x.1 N)⁻¹, by
    intro N M hNM g hg
    have hinvN : residue N g⁻¹ = x.1 N := by
      rw [map_inv, hg, inv_inv]
    have hinvM : residue M g⁻¹ = x.1 M := x.2 N M hNM g⁻¹ hinvN
    rw [map_inv] at hinvM
    exact inv_eq_iff_eq_inv.mp hinvM⟩
  mul_assoc a b c := Subtype.ext (funext fun N => mul_assoc (a.1 N) (b.1 N) (c.1 N))
  one_mul a := Subtype.ext (funext fun N => one_mul (a.1 N))
  mul_one a := Subtype.ext (funext fun N => mul_one (a.1 N))
  inv_mul_cancel a := Subtype.ext (funext fun N => inv_mul_cancel (a.1 N))

/-- Transition map `DiscQ N → DiscQ M` for `N ≤ M`. -/
def discMap {G : Type*} [Group G] {N M : Idx G} (hNM : N ≤ M) : DiscQ N → DiscQ M :=
  QuotientGroup.map N.toSubgroup M.toSubgroup (MonoidHom.id G) hNM

lemma isClosed_range_limToPi {G : Type*} [Group G] :
    IsClosed (Set.range (limToPi (G := G))) := by
  have hrange :
      Set.range (limToPi (G := G)) =
        ⋂ (N : Idx G) (M : Idx G) (hNM : N ≤ M),
          { f : (K : Idx G) → DiscQ K | discMap hNM (f N) = f M } := by
    ext f
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩ N M hNM
      rcases QuotientGroup.mk'_surjective N.toSubgroup (x.1 N) with ⟨g, hg⟩
      change QuotientGroup.map N.toSubgroup M.toSubgroup (MonoidHom.id G) hNM (x.1 N) = x.1 M
      rw [← hg]
      exact x.2 N M hNM g hg
    · intro hf
      refine ⟨⟨f, ?_⟩, rfl⟩
      intro N M hNM g hg
      have hmap : QuotientGroup.map N.toSubgroup M.toSubgroup (MonoidHom.id G) hNM (f N) = f M :=
        hf N M hNM
      rw [← hmap, ← hg]
      rfl
  rw [hrange]
  refine isClosed_iInter fun N => isClosed_iInter fun M => isClosed_iInter fun hNM => ?_
  have hcont1 : Continuous (fun f : (K : Idx G) → DiscQ K => discMap hNM (f N)) :=
    continuous_of_discreteTopology.comp (continuous_apply (A := fun K => DiscQ K) N)
  have hcont2 : Continuous (fun f : (K : Idx G) → DiscQ K => f M) :=
    continuous_apply (A := fun K => DiscQ K) M
  exact isClosed_eq hcont1 hcont2

lemma isClosedEmbedding_limToPi {G : Type*} [Group G] :
    Topology.IsClosedEmbedding (limToPi (G := G)) :=
  ⟨isEmbedding_limToPi, isClosed_range_limToPi⟩

instance instCompactSpaceLim {G : Type*} [Group G] : CompactSpace (Lim G) :=
  isClosedEmbedding_limToPi.compactSpace

instance instT2SpaceLim {G : Type*} [Group G] : T2Space (Lim G) :=
  isEmbedding_limToPi.t2Space

instance instIsTopologicalGroupLim {G : Type*} [Group G] : IsTopologicalGroup (Lim G) where
  continuous_mul := by
    rw [isInducing_limToPi.continuous_iff]
    exact continuous_mul.comp (continuous_limToPi.prodMap continuous_limToPi)
  continuous_inv := by
    rw [isInducing_limToPi.continuous_iff]
    exact continuous_inv.comp continuous_limToPi

/-- The top element of `Idx G`. -/
def topIdx (G : Type*) [Group G] : Idx G :=
  FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G)

lemma exists_le_finset_idx {G : Type*} [Group G] (I : Finset (Idx G)) :
    ∃ M : Idx G, ∀ N ∈ I, M ≤ N := by
  classical
  induction I using Finset.induction with
  | empty =>
    exact ⟨topIdx G, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a s _ ih =>
    rcases ih with ⟨M, hM⟩
    refine ⟨a ⊓ M, fun N hN => ?_⟩
    rcases Finset.mem_insert.mp hN with rfl | hs
    · exact inf_le_left
    · exact le_trans inf_le_right (hM N hs)

lemma denseRange_canon {G : Type*} [Group G] : DenseRange (canon G) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU ⟨x, hx⟩
  rcases isInducing_limToPi.isOpen_iff.mp hU with ⟨V, hV, rfl⟩
  rw [isOpen_pi_iff] at hV
  rcases hV (limToPi x) hx with ⟨I, u, hu, hpi⟩
  rcases exists_le_finset_idx I with ⟨M, hM⟩
  rcases QuotientGroup.mk'_surjective M.toSubgroup (x.1 M) with ⟨g, hg⟩
  refine ⟨canon G g, ?_, g, rfl⟩
  show limToPi (canon G g) ∈ V
  refine hpi ?_
  intro N hN
  have hMN : M ≤ N := hM N hN
  have hres : residue N g = x.1 N := x.2 M N hMN g hg
  have hmem : x.1 N ∈ u N := (hu N hN).2
  change (residue N g : DiscQ N) ∈ u N
  rw [hres]
  exact hmem

/-! ### Section 1: Part 1 — Profinite Strong-Completeness Equivalences -/

lemma eq_one_of_mem_all_open_idx {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {g : G} (hg : ∀ N : Idx G, IsOpen (N.toSubgroup : Set G) → g ∈ N.toSubgroup) :
    g = 1 := by
  by_contra hne
  have h1 : (1 : G) ∈ ({g}ᶜ : Set G) := by
    simp [Ne.symm hne]
  rcases ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_compl_singleton h1 with
    ⟨U, hU⟩
  let N : Idx G := U.toFiniteIndexNormalSubgroup
  have hNopen : IsOpen (N.toSubgroup : Set G) := U.isOpen
  have hgN : g ∈ N.toSubgroup := hg N hNopen
  have hgU : g ∈ (U : Set G) := hgN
  exact hU hgU rfl

lemma canon_injective_of_profinite {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    Function.Injective (canon G) := by
  intro a b hab
  have h1 : a⁻¹ * b = 1 := by
    refine eq_one_of_mem_all_open_idx fun N _ => ?_
    have hN : residue N a = residue N b := congrArg (fun x => x.1 N) hab
    exact QuotientGroup.eq.mp hN
  exact eq_of_inv_mul_eq_one h1

lemma isOpen_subgroup_of_mem_nhds_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (h1 : (H : Set G) ∈ nhds (1 : G)) :
    IsOpen (H : Set G) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hcont : ContinuousAt (fun y : G => x⁻¹ * y) x :=
    (continuous_const_mul x⁻¹).continuousAt
  have hmap : x⁻¹ * x = 1 := inv_mul_cancel x
  have hpre : (fun y : G => x⁻¹ * y) ⁻¹' (H : Set G) ∈ nhds x :=
    hcont.preimage_mem_nhds (by simpa [hmap] using h1)
  have heq : (fun y : G => x⁻¹ * y) ⁻¹' (H : Set G) = (H : Set G) := by
    ext y
    simp only [Set.mem_preimage, SetLike.mem_coe]
    constructor
    · intro hy
      have := H.mul_mem hx hy
      simpa [mul_assoc] using this
    · intro hy
      exact H.mul_mem (H.inv_mem hx) hy
  rwa [heq] at hpre

lemma bijective_canon_of_all_idx_open {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hopen : ∀ N : Idx G, IsOpen (N.toSubgroup : Set G)) :
    Function.Bijective (canon G) := by
  refine ⟨canon_injective_of_profinite, ?_⟩
  have hcont : Continuous (canon G) := by
    rw [isInducing_limToPi.continuous_iff]
    refine continuous_pi fun N => ?_
    rw [continuous_discrete_rng]
    intro y
    rcases QuotientGroup.mk'_surjective N.toSubgroup y with ⟨g₀, hg₀⟩
    have hpre :
        (fun a : G => (limToPi ∘ canon G) a N) ⁻¹' {y} =
          (fun g : G => g₀⁻¹ * g) ⁻¹' (N.toSubgroup : Set G) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
      change residue N g = y ↔ g₀⁻¹ * g ∈ N.toSubgroup
      rw [← hg₀, eq_comm]
      exact QuotientGroup.eq
    rw [hpre]
    exact (hopen N).preimage (continuous_const_mul g₀⁻¹)
  have hclosed : IsClosed (Set.range (canon G)) := (isCompact_range hcont).isClosed
  have hclosure : closure (Set.range (canon G)) = Set.univ := denseRange_canon.closure_eq
  rw [hclosed.closure_eq] at hclosure
  exact Set.range_eq_univ.mp hclosure

lemma all_idx_open_of_bijective_canon {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hbij : Function.Bijective (canon G)) :
    ∀ N : Idx G, IsOpen (N.toSubgroup : Set G) := by
  intro N
  by_contra hnotopen
  have hnotnhds : (N.toSubgroup : Set G) ∉ nhds (1 : G) :=
    fun h => hnotopen (isOpen_subgroup_of_mem_nhds_one N.toSubgroup h)
  have hcl : (1 : G) ∈ closure ((N.toSubgroup : Set G)ᶜ) := by
    rw [mem_closure_iff_nhds]
    intro t ht
    by_contra hempty
    have hsub : t ⊆ (N.toSubgroup : Set G) := by
      intro y hy
      by_contra hyN
      exact hempty ⟨y, hy, hyN⟩
    exact hnotnhds (Filter.mem_of_superset ht hsub)
  have hnebot : Filter.NeBot (nhds (1 : G) ⊓ Filter.principal (N.toSubgroup : Set G)ᶜ) :=
    mem_closure_iff_clusterPt.mp hcl
  let U : Ultrafilter G := Ultrafilter.of (nhds (1 : G) ⊓ Filter.principal (N.toSubgroup : Set G)ᶜ)
  have hUle : (U : Filter G) ≤ nhds (1 : G) ⊓ Filter.principal (N.toSubgroup : Set G)ᶜ :=
    Ultrafilter.of_le _
  have hU1 : (U : Filter G) ≤ nhds (1 : G) := le_trans hUle inf_le_left
  have hUN : (N.toSubgroup : Set G)ᶜ ∈ U :=
    le_trans hUle inf_le_right (Filter.mem_principal_self _)
  let V : Ultrafilter (Lim G) := U.map (canon G)
  rcases isCompact_univ.ultrafilter_le_nhds V (by simp) with ⟨x, _, hx⟩
  rcases hbij.2 x with ⟨g, hgx⟩
  have hg1 : g = 1 := by
    refine eq_one_of_mem_all_open_idx fun K hKopen => ?_
    have hKmem : (K.toSubgroup : Set G) ∈ U :=
      hU1 (hKopen.mem_nhds K.toSubgroup.one_mem)
    let T : Set (Lim G) := (evalLim K) ⁻¹' {evalLim K x}
    have hTopen : IsOpen T := (isOpen_discrete _).preimage (continuous_evalLim K)
    have hTmem : T ∈ V := hx (hTopen.mem_nhds rfl)
    have hTpre : canon G ⁻¹' T ∈ U := hTmem
    have hinter : ((K.toSubgroup : Set G) ∩ (canon G ⁻¹' T)) ∈ U :=
      Filter.inter_mem hKmem hTpre
    rcases U.nonempty_of_mem hinter with ⟨h, hhK, hhT⟩
    have hres_h : residue K h = 1 := (QuotientGroup.eq_one_iff h).mpr hhK
    have hres_eq : residue K h = x.1 K := hhT
    have hres_g : residue K g = 1 := by
      have hgK : residue K g = x.1 K := congrArg (fun z => z.1 K) hgx
      rw [hgK, ← hres_eq, hres_h]
    exact (QuotientGroup.eq_one_iff g).mp hres_g
  let TN : Set (Lim G) := (evalLim N) ⁻¹' {evalLim N x}
  have hTNopen : IsOpen TN := (isOpen_discrete _).preimage (continuous_evalLim N)
  have hTNmem : TN ∈ V := hx (hTNopen.mem_nhds rfl)
  have hTNpre : canon G ⁻¹' TN ∈ U := hTNmem
  have hinterN : ((N.toSubgroup : Set G)ᶜ ∩ (canon G ⁻¹' TN)) ∈ U :=
    Filter.inter_mem hUN hTNpre
  rcases U.nonempty_of_mem hinterN with ⟨h, hhN, hhTN⟩
  have hres_h : residue N h = x.1 N := hhTN
  have hres_g : residue N g = x.1 N := congrArg (fun z => z.1 N) hgx
  rw [hg1, map_one] at hres_g
  have hres_h1 : residue N h = 1 := hres_h.trans hres_g.symm
  exact hhN ((QuotientGroup.eq_one_iff h).mp hres_h1)

lemma part1_profinite_equiv (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    (Function.Bijective (canon G) ↔
      ∀ H : Subgroup G, H.FiniteIndex → IsOpen (H : Set G)) ∧
    (Function.Bijective (canon G) ↔
      ∀ N : Idx G, IsOpen (N.toSubgroup : Set G)) ∧
    (Function.Bijective (canon G) ↔
      ∀ (F : Type) [Group F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
        (φ : G →* F), Continuous φ) := by
  have hAC : Function.Bijective (canon G) ↔ ∀ N : Idx G, IsOpen (N.toSubgroup : Set G) :=
    ⟨all_idx_open_of_bijective_canon, bijective_canon_of_all_idx_open⟩
  have hCB : (∀ N : Idx G, IsOpen (N.toSubgroup : Set G)) ↔
      (∀ H : Subgroup G, H.FiniteIndex → IsOpen (H : Set G)) := by
    constructor
    · intro hN H hfin
      have : H.FiniteIndex := hfin
      let K : Idx G := FiniteIndexNormalSubgroup.ofSubgroup H.normalCore
      exact Subgroup.isOpen_mono H.normalCore_le (hN K)
    · intro hH N
      exact hH N.toSubgroup inferInstance
  have hBD : (∀ H : Subgroup G, H.FiniteIndex → IsOpen (H : Set G)) ↔
      (∀ (F : Type) [Group F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
        (φ : G →* F), Continuous φ) := by
    constructor
    · intro hH F _ _ _ _ φ
      have hfinQ : Finite (G ⧸ φ.ker) :=
        Finite.of_equiv φ.range (QuotientGroup.quotientKerEquivRange φ).toEquiv.symm
      have hkerFin : φ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have hkerOpen : IsOpen (φ.ker : Set G) := hH φ.ker hkerFin
      rw [continuous_discrete_rng]
      intro y
      by_cases hne : (φ ⁻¹' {y}).Nonempty
      · rcases hne with ⟨g₀, hg₀⟩
        have hfg₀ : φ g₀ = y := hg₀
        have hpre : φ ⁻¹' {y} = (fun g : G => g₀⁻¹ * g) ⁻¹' (φ.ker : Set G) := by
          ext g
          simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
            map_mul, map_inv, hfg₀, inv_mul_eq_one]
          exact eq_comm
        rw [hpre]
        exact hkerOpen.preimage (continuous_const_mul g₀⁻¹)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        exact isOpen_empty
    · intro hD
      refine hCB.mp fun N => ?_
      let _ : Fintype (DiscQ N) := Fintype.ofFinite (DiscQ N)
      let φ : G →* DiscQ N := residue N
      have hcont : Continuous φ := hD (DiscQ N) φ
      have hpre : (N.toSubgroup : Set G) = φ ⁻¹' {(1 : DiscQ N)} := by
        ext g
        simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_singleton_iff]
        exact (QuotientGroup.eq_one_iff g).symm
      rw [hpre]
      exact (isOpen_discrete _).preimage hcont
  exact ⟨hAC.trans hCB, hAC, hAC.trans (hCB.trans hBD)⟩

/-! ### Section 2: Part 2 — Algebraic Characterization for Abelian Profinite Groups -/

/-- Discrete multiplicative wrapper around `ZMod p` to avoid any topological instance diamond. -/
def DiscZMod (p : ℕ) := Multiplicative (ZMod p)

instance instGroupDiscZMod (p : ℕ) : Group (DiscZMod p) :=
  inferInstanceAs (Group (Multiplicative (ZMod p)))

instance instFintypeDiscZMod (p : ℕ) [NeZero p] : Fintype (DiscZMod p) :=
  inferInstanceAs (Fintype (ZMod p))

instance instTopologicalSpaceDiscZMod (p : ℕ) : TopologicalSpace (DiscZMod p) := ⊥

instance instDiscreteTopologyDiscZMod (p : ℕ) : DiscreteTopology (DiscZMod p) := ⟨rfl⟩

/-- Any infinite compact Hausdorff abelian topological group of prime exponent `p`
admits a discontinuous homomorphism into finite discrete `ZMod p`. -/
lemma false_of_infinite_prime_exp_all_homs_continuous
    (p : ℕ) [Fact p.Prime] (E : Type) [CommGroup E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [Infinite E] (hexp : ∀ e : E, e ^ p = 1)
    (hcontE : ∀ (F : Type) [Group F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
      (ψ : E →* F), Continuous ψ) :
    False := by
  classical
  have haddExp : ∀ v : Additive E, p • v = 0 := by
    intro v
    change Additive.ofMul ((Additive.toMul v) ^ p) = Additive.ofMul 1
    rw [hexp]
  have hmod_nsmul : ∀ (k : ℕ) (v : Additive E), (k % p) • v = k • v := by
    intro k v
    have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
    conv_rhs => rw [hdiv]
    rw [add_nsmul, mul_comm p, mul_nsmul, haddExp, zero_add]
  let _ : Module (ZMod p) (Additive E) :=
    { smul := fun c v => c.val • v
      one_smul := fun v => by
        change (1 : ZMod p).val • v = v
        rw [ZMod.val_one, one_nsmul]
      mul_smul := fun a b v => by
        change (a * b).val • v = a.val • (b.val • v)
        rw [ZMod.val_mul, hmod_nsmul, mul_comm a.val b.val, mul_nsmul]
      smul_zero := fun a => smul_zero a.val
      smul_add := fun a v w => smul_add a.val v w
      add_smul := fun a b v => by
        change (a + b).val • v = a.val • v + b.val • v
        rw [ZMod.val_add, hmod_nsmul, add_nsmul]
      zero_smul := fun v => by
        change (0 : ZMod p).val • v = 0
        rw [ZMod.val_zero, zero_nsmul] }
  let b := Module.Basis.ofVectorSpace (ZMod p) (Additive E)
  let ι : Type := Module.Basis.ofVectorSpaceIndex (ZMod p) (Additive E)
  have hinfI : Infinite ι := by
    by_contra hnotinf
    have : Finite ι := not_infinite_iff_finite.mp hnotinf
    have : Finite (ι →₀ ZMod p) :=
      Finite.of_equiv (ι → ZMod p) Finsupp.equivFunOnFinite.symm
    have : Finite (Additive E) := Finite.of_equiv (ι →₀ ZMod p) b.repr.toEquiv.symm
    have : Finite E := Finite.of_equiv (Additive E) Additive.toMul
    exact not_finite E
  let emb : ℕ ↪ ι := Infinite.natEmbedding ι
  let seq : ℕ → E := fun k => Additive.toMul (b (emb k))
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have hUle : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  rcases isCompact_univ.ultrafilter_le_nhds (U.map seq) (by simp) with ⟨aStar, _, haStar⟩
  let vStar : Additive E := Additive.ofMul aStar
  let supp : Finset ι := (b.repr vStar).support
  let f : ι → ZMod p := fun i => if i ∈ supp then 0 else 1
  let lin : Additive E →ₗ[ZMod p] ZMod p := b.constr (ZMod p) f
  have hlin_b : ∀ i : ι, lin (b i) = f i := fun i => b.constr_basis (ZMod p) f i
  have hlin_star : lin vStar = 0 := by
    have hsum : vStar = (b.repr vStar).sum (fun i c => c • b i) := by
      rw [← Finsupp.linearCombination_apply, b.linearCombination_repr]
    rw [hsum, map_finsuppSum]
    refine Finset.sum_eq_zero fun i hi => ?_
    dsimp only
    rw [map_smul, hlin_b i]
    have hfi : f i = 0 := if_pos hi
    rw [hfi, smul_zero]
  let ψ : E →* DiscZMod p :=
    { toFun := fun e => Multiplicative.ofAdd (lin (Additive.ofMul e))
      map_one' := by
        change Multiplicative.ofAdd (lin 0) = Multiplicative.ofAdd 0
        rw [map_zero]
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (lin (Additive.ofMul x + Additive.ofMul y)) =
          Multiplicative.ofAdd (lin (Additive.ofMul x) + lin (Additive.ofMul y))
        rw [map_add] }
  have hψcont : Continuous ψ := hcontE (DiscZMod p) ψ
  have hψstar : ψ aStar = 1 := by
    change Multiplicative.ofAdd (lin vStar) = Multiplicative.ofAdd 0
    rw [hlin_star]
  have hopen1 : IsOpen (ψ ⁻¹' {(1 : DiscZMod p)}) :=
    (isOpen_discrete _).preimage hψcont
  have hmemU1 : seq ⁻¹' (ψ ⁻¹' {(1 : DiscZMod p)}) ∈ U :=
    haStar (hopen1.mem_nhds hψstar)
  let preSupp : Finset ℕ := supp.preimage emb emb.injective.injOn
  let K : ℕ := preSupp.sup id + 1
  have htail : { k : ℕ | K ≤ k } ∈ U :=
    hUle (Filter.mem_atTop K)
  have hinter : (seq ⁻¹' (ψ ⁻¹' {(1 : DiscZMod p)}) ∩ { k : ℕ | K ≤ k }) ∈ U :=
    Filter.inter_mem hmemU1 htail
  rcases U.nonempty_of_mem hinter with ⟨k, hk1, hkK⟩
  have hk_not_supp : emb k ∉ supp := by
    intro hmem
    have hk_pre : k ∈ preSupp := Finset.mem_preimage.mpr hmem
    have hle : k ≤ preSupp.sup id := Finset.le_sup (f := id) hk_pre
    have hkK' : preSupp.sup id + 1 ≤ k := hkK
    omega
  have hψk : ψ (seq k) = Multiplicative.ofAdd (1 : ZMod p) := by
    change Multiplicative.ofAdd (lin (b (emb k))) = Multiplicative.ofAdd 1
    rw [hlin_b (emb k)]
    have hfk : f (emb k) = 1 := if_neg hk_not_supp
    rw [hfk]
  have hψk0 : ψ (seq k) = Multiplicative.ofAdd (0 : ZMod p) := hk1
  have h10 : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective (hψk.symm.trans hψk0)
  exact one_ne_zero h10

/-- Strong induction on `n ≥ 1`: any infinite compact Hausdorff abelian group of exponent dividing
`n` cannot have all homomorphisms to finite discrete groups continuous. -/
lemma false_of_infinite_exp_all_homs_continuous :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (A : Type) [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
      [CompactSpace A] [T2Space A] [Infinite A],
      (∀ a : A, a ^ n = 1) →
      (∀ (F : Type) [Group F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
        (ψ : A →* F), Continuous ψ) →
      False := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn A _ _ _ _ _ _ hexp hcontA
    by_cases hn1 : n = 1
    · subst hn1
      have : Subsingleton A := ⟨fun a b => by
        have ha : a = 1 := by simpa using hexp a
        have hb : b = 1 := by simpa using hexp b
        rw [ha, hb]⟩
      exact not_finite A
    · have hp : n.minFac.Prime := Nat.minFac_prime hn1
      let _ : Fact n.minFac.Prime := ⟨hp⟩
      let p : ℕ := n.minFac
      have hdvd : p ∣ n := Nat.minFac_dvd n
      let m : ℕ := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' hdvd
      have hm_pos : 1 ≤ m := by
        have : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp.pos
        omega
      have hm_lt : m < n := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      let B : Subgroup A := powSubgroup A p
      have hBclosed : IsClosed (B : Set A) := by
        have hrange : (B : Set A) = Set.range (fun a : A => a ^ p) := rfl
        rw [hrange]
        exact (isCompact_range (continuous_pow p)).isClosed
      by_cases hfinQ : Finite (A ⧸ B)
      · have hinfB : Infinite B := by
          by_contra hnotinf
          have : Finite B := not_infinite_iff_finite.mp hnotinf
          let toProd : A → B × (A ⧸ B) := fun a =>
            (⟨(Quotient.out (QuotientGroup.mk' B a))⁻¹ * a, by
              have hq : QuotientGroup.mk' B (Quotient.out (QuotientGroup.mk' B a)) =
                  QuotientGroup.mk' B a := Quotient.out_eq _
              exact QuotientGroup.eq.mp hq⟩,
             QuotientGroup.mk' B a)
          have hinj : Function.Injective toProd := by
            intro x y hxy
            have hq : QuotientGroup.mk' B x = QuotientGroup.mk' B y := congrArg Prod.snd hxy
            have hb : (Quotient.out (QuotientGroup.mk' B x))⁻¹ * x =
                (Quotient.out (QuotientGroup.mk' B y))⁻¹ * y :=
              congrArg (fun z => z.1.1) hxy
            rw [hq] at hb
            exact mul_left_cancel hb
          have : Finite A := Finite.of_injective toProd hinj
          exact not_finite A
        have : CompactSpace B := isCompact_iff_compactSpace.mp hBclosed.isCompact
        have hexpB : ∀ b : B, b ^ m = 1 := by
          intro b
          rcases b.2 with ⟨a, ha⟩
          apply Subtype.ext
          change b.1 ^ m = 1
          have ha' : a ^ p = b.1 := ha
          rw [← ha', ← pow_mul, hpm]
          exact hexp a
        let powMap : A →* B :=
          { toFun := fun a => ⟨a ^ p, ⟨a, rfl⟩⟩
            map_one' := Subtype.ext (one_pow p)
            map_mul' := fun x y => Subtype.ext (mul_pow x y p) }
        have hpowCont : Continuous powMap := (continuous_pow p).subtype_mk _
        have hpowSurj : Function.Surjective powMap := by
          rintro ⟨_, ⟨a, rfl⟩⟩
          exact ⟨a, rfl⟩
        have hcontB : ∀ (F : Type) [Group F] [Fintype F] [TopologicalSpace F]
            [DiscreteTopology F] (ψ : B →* F), Continuous ψ := by
          intro F _ _ _ _ ψ
          have hcomp : Continuous (ψ.comp powMap) := hcontA F (ψ.comp powMap)
          rw [continuous_iff_isClosed]
          intro C hC
          have hpre : IsClosed ((ψ.comp powMap) ⁻¹' C) := hC.preimage hcomp
          have himg : ψ ⁻¹' C = Set.image powMap ((ψ.comp powMap) ⁻¹' C) := by
            ext b
            constructor
            · intro hb
              rcases hpowSurj b with ⟨a, rfl⟩
              exact ⟨a, hb, rfl⟩
            · rintro ⟨a, ha, rfl⟩
              exact ha
          rw [himg]
          exact hpowCont.isClosedMap _ hpre
        exact ih m hm_lt hm_pos B hexpB hcontB
      · have : Infinite (A ⧸ B) := not_finite_iff_infinite.mp hfinQ
        have : T1Space (A ⧸ B) := QuotientGroup.t1Space_iff.mpr hBclosed
        have : T2Space (A ⧸ B) := inferInstance
        have : CompactSpace (A ⧸ B) := Quotient.compactSpace
        have hexpQ : ∀ e : A ⧸ B, e ^ p = 1 := by
          intro e
          rcases QuotientGroup.mk'_surjective B e with ⟨a, rfl⟩
          rw [← map_pow]
          exact (QuotientGroup.eq_one_iff _).mpr ⟨a, rfl⟩
        have hcontQ : ∀ (F : Type) [Group F] [Fintype F] [TopologicalSpace F]
            [DiscreteTopology F] (ψ : A ⧸ B →* F), Continuous ψ := by
          intro F _ _ _ _ ψ
          have hcomp : Continuous (ψ.comp (QuotientGroup.mk' B)) :=
            hcontA F (ψ.comp (QuotientGroup.mk' B))
          exact continuous_coinduced_dom.mpr hcomp
        exact false_of_infinite_prime_exp_all_homs_continuous p (A ⧸ B) hexpQ hcontQ

lemma part2_abelian_criterion (G : Type) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] :
    Function.Bijective (canon G) ↔ ∀ n : ℕ, 1 ≤ n → (powSubgroup G n).FiniteIndex := by
  have hpart1 := part1_profinite_equiv G
  constructor
  · intro hbij n hn
    have hcontG := hpart1.2.2.mp hbij
    by_contra hnotfin
    let B : Subgroup G := powSubgroup G n
    have hinfQ : Infinite (G ⧸ B) := by
      rw [← not_finite_iff_infinite]
      intro hfin
      exact hnotfin Subgroup.finiteIndex_of_finite_quotient
    have hBclosed : IsClosed (B : Set G) := by
      have hrange : (B : Set G) = Set.range (fun g : G => g ^ n) := rfl
      rw [hrange]
      exact (isCompact_range (continuous_pow n)).isClosed
    have : T1Space (G ⧸ B) := QuotientGroup.t1Space_iff.mpr hBclosed
    have : T2Space (G ⧸ B) := inferInstance
    have : CompactSpace (G ⧸ B) := Quotient.compactSpace
    have hexpQ : ∀ e : G ⧸ B, e ^ n = 1 := by
      intro e
      rcases QuotientGroup.mk'_surjective B e with ⟨g, rfl⟩
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨g, rfl⟩
    have hcontQ : ∀ (F : Type) [Group F] [Fintype F] [TopologicalSpace F]
        [DiscreteTopology F] (ψ : G ⧸ B →* F), Continuous ψ := by
      intro F _ _ _ _ ψ
      have hcomp : Continuous (ψ.comp (QuotientGroup.mk' B)) :=
        hcontG F (ψ.comp (QuotientGroup.mk' B))
      exact continuous_coinduced_dom.mpr hcomp
    exact false_of_infinite_exp_all_homs_continuous n hn (G ⧸ B) hexpQ hcontQ
  · intro hpow
    refine hpart1.1.mpr fun H hfin => ?_
    have : H.FiniteIndex := hfin
    let n : ℕ := H.index
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hfin.index_ne_zero
    have : (powSubgroup G n).FiniteIndex := hpow n hn
    have hclosed : IsClosed (powSubgroup G n : Set G) := by
      have hrange : (powSubgroup G n : Set G) = Set.range (fun g : G => g ^ n) := rfl
      rw [hrange]
      exact (isCompact_range (continuous_pow n)).isClosed
    have hopenPow : IsOpen (powSubgroup G n : Set G) :=
      Subgroup.isOpen_of_isClosed_of_finiteIndex (powSubgroup G n) hclosed
    have hle : powSubgroup G n ≤ H := by
      rintro _ ⟨g, rfl⟩
      let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
      have hcard : Fintype.card (G ⧸ H) = n := by
        rw [← Nat.card_eq_fintype_card]
        rfl
      have h1 : (QuotientGroup.mk' H g) ^ n = 1 := by
        rw [← hcard]
        exact pow_card_eq_one
      rw [← map_pow] at h1
      exact (QuotientGroup.eq_one_iff _).mp h1
    exact Subgroup.isOpen_mono hle hopenPow

/-! ### Section 3: Part 3 — Countable Group Dichotomy via Baire Category -/

lemma part3_countable_dichotomy (G : Type) [Group G] [Countable G] :
    Function.Bijective (canon G) ↔ Finite G := by
  constructor
  · intro hbij
    have : Countable (Lim G) := hbij.2.countable
    have : LocallyCompactSpace (Lim G) := inferInstance
    have : BaireSpace (Lim G) := BaireSpace.of_t2Space_locallyCompactSpace
    have hopen1 : IsOpen ({(1 : Lim G)} : Set (Lim G)) := by
      by_contra hnot1
      have hnot_open : ∀ x : Lim G, ¬ IsOpen ({x} : Set (Lim G)) := by
        intro x hx
        have h1 : (Homeomorph.mulLeft x) ⁻¹' ({x} : Set (Lim G)) = {(1 : Lim G)} := by
          ext y
          simp
        rw [← h1] at hnot1
        exact hnot1 (hx.preimage (Homeomorph.mulLeft x).continuous)
      have hdense : ∀ x : Lim G, Dense (({x} : Set (Lim G))ᶜ) := by
        intro x
        rw [dense_iff_inter_open]
        intro U hU ⟨y, hy⟩
        by_cases hyx : y = x
        · by_contra hdisj
          have hUsub : U ⊆ {x} := by
            intro z hz
            by_contra hzx
            exact hdisj ⟨z, hz, hzx⟩
          have hUeq : U = {x} := Set.Subset.antisymm hUsub (Set.singleton_subset_iff.mpr (hyx ▸ hy))
          rw [hUeq] at hU
          exact hnot_open x hU
        · exact ⟨y, hy, hyx⟩
      have hopen_compl : ∀ x : Lim G, IsOpen (({x} : Set (Lim G))ᶜ) :=
        fun x => isOpen_compl_singleton
      have hd : Dense (⋂ x : Lim G, ({x} : Set (Lim G))ᶜ) :=
        dense_iInter_of_isOpen hopen_compl hdense
      have hempty : (⋂ x : Lim G, ({x} : Set (Lim G))ᶜ) = ∅ := by
        ext y
        simp
      rw [hempty] at hd
      have h1mem : (1 : Lim G) ∈ closure (∅ : Set (Lim G)) := hd 1
      rw [closure_empty] at h1mem
      exact h1mem
    have : DiscreteTopology (Lim G) := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro x
      have hpre : (Homeomorph.mulLeft x⁻¹) ⁻¹' ({(1 : Lim G)} : Set (Lim G)) = {x} := by
        ext y
        simp [eq_comm]
      rw [← hpre]
      exact hopen1.preimage (Homeomorph.mulLeft x⁻¹).continuous
    have : Finite (Lim G) := finite_of_compact_of_discrete
    exact Finite.of_injective (canon G) hbij.1
  · intro hfin
    have : Finite G := hfin
    have : (⊥ : Subgroup G).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    let N0 : Idx G := FiniteIndexNormalSubgroup.ofSubgroup (⊥ : Subgroup G)
    constructor
    · intro a b hab
      have h0 : residue N0 a = residue N0 b := congrArg (fun x => x.1 N0) hab
      have hmem : a⁻¹ * b ∈ (⊥ : Subgroup G) := QuotientGroup.eq.mp h0
      exact eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp hmem)
    · intro x
      rcases QuotientGroup.mk'_surjective N0.toSubgroup (x.1 N0) with ⟨g, hg⟩
      refine ⟨g, Subtype.ext (funext fun M => ?_)⟩
      have hle : N0 ≤ M := fun k hk => by
        have hk1 : k = 1 := Subgroup.mem_bot.mp hk
        rw [hk1]
        exact M.toSubgroup.one_mem
      exact x.2 N0 M hle g hg

/-! ### Section 4: Part 4 — `Multiplicative (PadicInt p)` is Infinite and Strongly Complete -/

lemma part4_padicInt (p : ℕ) [Fact p.Prime] :
    Infinite (Multiplicative (PadicInt p)) ∧
    Function.Bijective (canon (Multiplicative (PadicInt p))) := by
  have hp : p.Prime := Fact.out
  have hinf : Infinite (Multiplicative (PadicInt p)) :=
    Infinite.of_injective (fun n : ℕ => Multiplicative.ofAdd (n : PadicInt p))
      (fun _ _ h => Nat.cast_injective (Multiplicative.ofAdd.injective h))
  refine ⟨hinf, ?_⟩
  let _ : TopologicalSpace (Multiplicative (PadicInt p)) :=
    inferInstanceAs (TopologicalSpace (PadicInt p))
  let _ : CompactSpace (Multiplicative (PadicInt p)) :=
    inferInstanceAs (CompactSpace (PadicInt p))
  let _ : T2Space (Multiplicative (PadicInt p)) :=
    inferInstanceAs (T2Space (PadicInt p))
  let _ : TotallyDisconnectedSpace (Multiplicative (PadicInt p)) :=
    inferInstanceAs (TotallyDisconnectedSpace (PadicInt p))
  let _ : IsTopologicalGroup (Multiplicative (PadicInt p)) :=
    { continuous_mul := continuous_add (M := PadicInt p)
      continuous_inv := continuous_neg (G := PadicInt p) }
  refine (part2_abelian_criterion (Multiplicative (PadicInt p))).mpr fun n hn => ?_
  have hn0 : n ≠ 0 := by omega
  let a : ℕ := n.factorization p
  let m : ℕ := n / p ^ a
  have hdvd : p ^ a ∣ n := Nat.ordProj_dvd n p
  have hmul : p ^ a * m = n := Nat.mul_div_cancel' hdvd
  have hnotdvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
  have hcop : p.Coprime m := hp.coprime_iff_not_dvd.mpr hnotdvd
  have hunit : IsUnit (m : PadicInt p) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hcop)
  rcases hunit with ⟨u, hu⟩
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let ψ : Multiplicative (PadicInt p) →* Multiplicative (ZMod (p ^ a)) :=
    { toFun := fun x => Multiplicative.ofAdd (PadicInt.toZModPow a (Multiplicative.toAdd x))
      map_one' := by
        change Multiplicative.ofAdd (PadicInt.toZModPow a 0) = Multiplicative.ofAdd 0
        rw [map_zero]
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (PadicInt.toZModPow a (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
          Multiplicative.ofAdd (PadicInt.toZModPow a (Multiplicative.toAdd x) +
            PadicInt.toZModPow a (Multiplicative.toAdd y))
        rw [map_add] }
  have hfinQ : Finite (Multiplicative (PadicInt p) ⧸ ψ.ker) :=
    Finite.of_equiv ψ.range (QuotientGroup.quotientKerEquivRange ψ).toEquiv.symm
  have : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hle : ψ.ker ≤ powSubgroup (Multiplicative (PadicInt p)) n := by
    intro x hx
    have hker0 : PadicInt.toZModPow a (Multiplicative.toAdd x) = 0 :=
      Multiplicative.ofAdd.injective hx
    have hmemIdeal : Multiplicative.toAdd x ∈ Ideal.span {(p : PadicInt p) ^ a} := by
      rw [← PadicInt.ker_toZModPow a]
      exact hker0
    rcases Ideal.mem_span_singleton.mp hmemIdeal with ⟨r, hr⟩
    refine ⟨Multiplicative.ofAdd (r * (u⁻¹ : (PadicInt p)ˣ)), ?_⟩
    apply Multiplicative.toAdd.injective
    change n • (r * (u⁻¹ : (PadicInt p)ˣ) : PadicInt p) = Multiplicative.toAdd x
    rw [nsmul_eq_mul, ← hmul, Nat.cast_mul, Nat.cast_pow, ← hu, hr]
    calc
      (p : PadicInt p) ^ a * (u : PadicInt p) * (r * (u⁻¹ : (PadicInt p)ˣ))
          = (p : PadicInt p) ^ a * r * ((u : PadicInt p) * (u⁻¹ : (PadicInt p)ˣ)) := by ring
      _ = (p : PadicInt p) ^ a * r * 1 := by rw [Units.mul_inv]
      _ = (p : PadicInt p) ^ a * r := mul_one _
  exact Subgroup.finiteIndex_of_le hle

/-! ### Section 5: Part 5 — `ℕ → Multiplicative (ZMod 2)` is Not Strongly Complete -/

lemma part5_prod_zmod2 :
    ¬ Function.Bijective (canon (ℕ → Multiplicative (ZMod 2))) ∧
    ∃ x : Lim (ℕ → Multiplicative (ZMod 2)),
      x ∉ Set.range (canon (ℕ → Multiplicative (ZMod 2))) := by
  let G := ℕ → Multiplicative (ZMod 2)
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  let _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  let _ : CompactSpace (Multiplicative (ZMod 2)) := Finite.compactSpace
  let _ : T2Space (Multiplicative (ZMod 2)) := inferInstance
  let _ : TotallyDisconnectedSpace (Multiplicative (ZMod 2)) := inferInstance
  let _ : IsTopologicalGroup (Multiplicative (ZMod 2)) := inferInstance
  have hpow2 : powSubgroup G 2 = ⊥ := by
    ext g
    simp only [Subgroup.mem_bot]
    constructor
    · rintro ⟨h, rfl⟩
      funext i
      change (h i) ^ 2 = 1
      apply Multiplicative.toAdd.injective
      change 2 • Multiplicative.toAdd (h i) = (0 : ZMod 2)
      have hz : ∀ z : ZMod 2, 2 • z = 0 := by decide
      exact hz (Multiplicative.toAdd (h i))
    · rintro rfl
      exact (powSubgroup G 2).one_mem
  have hinfG : Infinite G := by
    refine Infinite.of_injective
      (fun (n : ℕ) (k : ℕ) => if k = n then Multiplicative.ofAdd (1 : ZMod 2) else 1) ?_
    intro m n hmn
    by_contra hne
    have hval := congrFun hmn m
    simp only [↓reduceIte, if_neg hne] at hval
    have h10 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective hval
    exact one_ne_zero h10
  have hnotfin : ¬ (powSubgroup G 2).FiniteIndex := by
    intro hfin
    have : (powSubgroup G 2).FiniteIndex := hfin
    have hfq : Finite (G ⧸ powSubgroup G 2) := inferInstance
    rw [hpow2] at hfq
    have : Finite G := Finite.of_equiv (G ⧸ (⊥ : Subgroup G)) (QuotientGroup.quotientBot.toEquiv)
    exact not_finite G
  have hnotbij : ¬ Function.Bijective (canon G) := by
    intro hbij
    exact hnotfin ((part2_abelian_criterion G).mp hbij 2 (by omega))
  have hinj : Function.Injective (canon G) := by
    intro g h hgh
    funext i
    let ev : G →* Multiplicative (ZMod 2) := Pi.evalMonoidHom (fun _ => Multiplicative (ZMod 2)) i
    have : Finite (G ⧸ ev.ker) :=
      Finite.of_equiv ev.range (QuotientGroup.quotientKerEquivRange ev).toEquiv.symm
    have : ev.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    let N : Idx G := FiniteIndexNormalSubgroup.ofSubgroup ev.ker
    have hN : residue N g = residue N h := congrArg (fun x => x.1 N) hgh
    have hmem : g⁻¹ * h ∈ ev.ker := QuotientGroup.eq.mp hN
    have hev : (g i)⁻¹ * h i = 1 := hmem
    exact eq_of_inv_mul_eq_one hev
  have hnotsurj : ¬ Function.Surjective (canon G) := fun hsurj => hnotbij ⟨hinj, hsurj⟩
  refine ⟨hnotbij, ?_⟩
  by_contra hno
  exact hnotsurj fun x => by
    by_contra hnx
    exact hno ⟨x, fun ⟨g, hg⟩ => hnx ⟨g, hg⟩⟩

/-! ### Section 6: Part 6 — `factorialLim ∉ Set.range (canon (Multiplicative ℤ))` -/

lemma sum_factorial_le_two_mul {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range n, k.factorial ≤ 2 * (n - 1).factorial := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      decide
    · have hm2 : 2 ≤ m := by omega
      have hih := ih hm2
      rw [Finset.sum_range_succ, Nat.add_sub_cancel]
      have hmfac : m * (m - 1).factorial = m.factorial := Nat.mul_factorial_pred (by omega)
      have h2le : 2 * (m - 1).factorial ≤ m * (m - 1).factorial :=
        Nat.mul_le_mul_right _ hm2
      omega

lemma part6_factorialLim_not_in_range :
    factorialLim ∉ Set.range (canon (Multiplicative ℤ)) := by
  rintro ⟨g, hg⟩
  let a : ℤ := Multiplicative.toAdd g
  let r : ℕ := a.natAbs + 4
  have hr4 : 4 ≤ r := by omega
  let m : ℕ := r.factorial
  have hmpos : 0 < m := Nat.factorial_pos r
  have : NeZero m := ⟨Nat.ne_of_gt hmpos⟩
  let modm : Multiplicative ℤ →* Multiplicative (ZMod m) :=
    { toFun := fun z => Multiplicative.ofAdd ((Multiplicative.toAdd z : ℤ) : ZMod m)
      map_one' := by
        change Multiplicative.ofAdd ((0 : ℤ) : ZMod m) = Multiplicative.ofAdd 0
        simp
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (((Multiplicative.toAdd x + Multiplicative.toAdd y : ℤ) : ZMod m)) =
          Multiplicative.ofAdd (((Multiplicative.toAdd x : ℤ) : ZMod m) +
            ((Multiplicative.toAdd y : ℤ) : ZMod m))
        push_cast
        rfl }
  have hsurj : Function.Surjective modm := by
    intro y
    refine ⟨Multiplicative.ofAdd ((Multiplicative.toAdd y).val : ℤ), ?_⟩
    change Multiplicative.ofAdd ((((Multiplicative.toAdd y).val : ℤ) : ZMod m)) = y
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rfl
  let equivQ := QuotientGroup.quotientKerEquivOfSurjective modm hsurj
  have : Finite (Multiplicative ℤ ⧸ modm.ker) :=
    Finite.of_equiv (Multiplicative (ZMod m)) equivQ.toEquiv.symm
  have : modm.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let M : Idx (Multiplicative ℤ) := FiniteIndexNormalSubgroup.ofSubgroup modm.ker
  have hidxM : M.toSubgroup.index = m := by
    change Subgroup.index modm.ker = m
    rw [Subgroup.index_eq_card, Nat.card_congr equivQ.toEquiv]
    change Nat.card (ZMod m) = m
    exact Nat.card_zmod m
  have hresM : residue M g = factorialLim.1 M := congrArg (fun x => x.1 M) hg
  dsimp only [factorialLim] at hresM
  rw [hidxM] at hresM
  have hker :
      g⁻¹ * Multiplicative.ofAdd (∑ k ∈ Finset.range m, (k.factorial : ℤ)) ∈ modm.ker :=
    QuotientGroup.eq.mp hresM
  have hzmod :
      (((∑ k ∈ Finset.range m, (k.factorial : ℤ)) - a : ℤ) : ZMod m) = 0 := by
    have hmod :
        ((-a + ∑ k ∈ Finset.range m, (k.factorial : ℤ) : ℤ) : ZMod m) = 0 :=
      Multiplicative.ofAdd.injective hker
    have hsub : (∑ k ∈ Finset.range m, (k.factorial : ℤ)) - a =
        -a + ∑ k ∈ Finset.range m, (k.factorial : ℤ) := by ring
    rw [hsub]
    exact hmod
  have hdvd_full : (m : ℤ) ∣ ((∑ k ∈ Finset.range m, (k.factorial : ℤ)) - a) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hzmod
  have hr_le_m : r ≤ m := Nat.self_le_factorial r
  have hsplit :
      (∑ k ∈ Finset.range m, (k.factorial : ℤ)) =
        (∑ k ∈ Finset.range r, (k.factorial : ℤ)) +
        (∑ k ∈ Finset.Ico r m, (k.factorial : ℤ)) :=
    (Finset.sum_range_add_sum_Ico _ hr_le_m).symm
  have hdvd_tail : (m : ℤ) ∣ ∑ k ∈ Finset.Ico r m, (k.factorial : ℤ) := by
    refine Finset.dvd_sum fun k hk => ?_
    exact Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial (Finset.mem_Ico.mp hk).1)
  have hdvd_head : (m : ℤ) ∣ ((∑ k ∈ Finset.range r, (k.factorial : ℤ)) - a) := by
    rw [hsplit] at hdvd_full
    have hrew :
        (∑ k ∈ Finset.range r, (k.factorial : ℤ)) - a =
          ((∑ k ∈ Finset.range r, (k.factorial : ℤ)) +
            (∑ k ∈ Finset.Ico r m, (k.factorial : ℤ)) - a) -
          (∑ k ∈ Finset.Ico r m, (k.factorial : ℤ)) := by ring
    rw [hrew]
    exact dvd_sub hdvd_full hdvd_tail
  let S : ℕ := ∑ k ∈ Finset.range r, k.factorial
  have hScast : (∑ k ∈ Finset.range r, (k.factorial : ℤ)) = (S : ℤ) := by
    simp [S]
  rw [hScast] at hdvd_head
  have hS_le : S ≤ 2 * (r - 1).factorial := sum_factorial_le_two_mul (by omega)
  have hS_ge : 1 + (r - 1).factorial ≤ S := by
    have hsub : ({0, r - 1} : Finset ℕ) ⊆ Finset.range r := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_singleton.mp hk2]
        exact Finset.mem_range.mpr (by omega)
    have hne : (0 : ℕ) ≠ r - 1 := by omega
    have hsum2 : ∑ k ∈ ({0, r - 1} : Finset ℕ), k.factorial = 1 + (r - 1).factorial := by
      rw [Finset.sum_pair hne, Nat.factorial_zero]
    rw [← hsum2]
    exact Finset.sum_le_sum_of_subset hsub
  have habs_lt : a.natAbs < (r - 1).factorial := by
    have hle : r - 1 ≤ (r - 1).factorial := Nat.self_le_factorial (r - 1)
    omega
  have ha_le : a ≤ (a.natAbs : ℤ) := by omega
  have hneg_a_le : -a ≤ (a.natAbs : ℤ) := by omega
  have hpos_diff : 0 < (S : ℤ) - a := by omega
  have hrfac : r * (r - 1).factorial = m := Nat.mul_factorial_pred (by omega)
  have hlt_diff : (S : ℤ) - a < (m : ℤ) := by
    have hfac_pos : 0 < (r - 1).factorial := Nat.factorial_pos (r - 1)
    have h4mul : 4 * (r - 1).factorial ≤ m := by
      rw [← hrfac]
      exact Nat.mul_le_mul_right _ hr4
    omega
  have hm_le : (m : ℤ) ≤ (S : ℤ) - a := Int.le_of_dvd hpos_diff hdvd_head
  omega

/-! ### Section 7: strong completeness for an arbitrary group, and nested cosets -/

lemma canon_mul' (G : Type) [Group G] (a b : G) : canon G (a * b) = canon G a * canon G b :=
  Subtype.ext (funext fun N => map_mul (residue N) a b)

/-- `canon` as a monoid homomorphism into `Lim G`. -/
def canonHom (G : Type) [Group G] : G →* Lim G where
  toFun := canon G
  map_one' := Subtype.ext (funext fun N => map_one (residue N))
  map_mul' := canon_mul' G

instance instTotallyDisconnectedLim {G : Type*} [Group G] : TotallyDisconnectedSpace (Lim G) :=
  isEmbedding_limToPi.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

lemma part7_any_group (G : Type) [Group G] :
    Function.Bijective (canon G) ↔
      ∃ τ : TopologicalSpace G, @IsTopologicalGroup G τ _ ∧ @CompactSpace G τ ∧
        @T2Space G τ ∧ @TotallyDisconnectedSpace G τ ∧
        ∀ H : Subgroup G, H.FiniteIndex → @IsOpen G τ (H : Set G) := by
  constructor
  · intro hb
    let τ : TopologicalSpace G := TopologicalSpace.induced (canon G) inferInstance
    have hind : Topology.IsInducing (canon G) := ⟨rfl⟩
    have hemb : Topology.IsEmbedding (canon G) := ⟨hind, hb.1⟩
    have hTG : IsTopologicalGroup G := topologicalGroup_induced (canonHom G)
    have hcl : Topology.IsClosedEmbedding (canon G) :=
      ⟨hemb, by rw [hb.2.range_eq]; exact isClosed_univ⟩
    have hC : CompactSpace G := hcl.compactSpace
    have hT2 : T2Space G := hemb.t2Space
    have hTD : TotallyDisconnectedSpace G :=
      hemb.isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)
    exact ⟨τ, hTG, hC, hT2, hTD, (part1_profinite_equiv G).1.mp hb⟩
  · rintro ⟨τ, h1, h2, h3, h4, h5⟩
    exact @(part1_profinite_equiv G).1.mpr h5

lemma canon_eq_of_core (G : Type) [Group G] {N : Idx G}
    (hN : ∀ a ∈ N.toSubgroup, ∀ M : Idx G, a ∈ M.toSubgroup) {g h : G}
    (hgh : g⁻¹ * h ∈ N.toSubgroup) : canon G g = canon G h :=
  Subtype.ext (funext fun M => QuotientGroup.eq.mpr (hN _ hgh M))

lemma exists_sep (G : Type) [Group G] (hinf : (Set.range (canon G)).Infinite) (N : Idx G) :
    ∃ a ∈ N.toSubgroup, ∃ M : Idx G, a ∉ M.toSubgroup := by
  by_contra hcon
  push Not at hcon
  apply hinf
  have hsub : Set.range (canon G) ⊆ Set.range (fun q : Q N => canon G (Quotient.out q)) := by
    rintro _ ⟨g, rfl⟩
    refine ⟨(QuotientGroup.mk g : Q N), ?_⟩
    apply canon_eq_of_core G hcon
    exact QuotientGroup.eq.mp (QuotientGroup.out_eq' (QuotientGroup.mk g : Q N))
  exact (Set.finite_range _).subset hsub

lemma exists_cut (G : Type) [Group G] (hinf : (Set.range (canon G)).Infinite) (N : Idx G)
    (y g : G) :
    ∃ N' : Idx G, ∃ y' : G, N' ≤ N ∧ y⁻¹ * y' ∈ N.toSubgroup ∧ g⁻¹ * y' ∉ N'.toSubgroup := by
  obtain ⟨a, haN, M, haM⟩ := exists_sep G hinf N
  refine ⟨N ⊓ M, ?_⟩
  by_cases h : g⁻¹ * y ∈ (N ⊓ M).toSubgroup
  · refine ⟨y * a, inf_le_left, by simpa using haN, ?_⟩
    intro h2
    apply haM
    have ha : a = (g⁻¹ * y)⁻¹ * (g⁻¹ * (y * a)) := by group
    rw [ha]
    exact (inf_le_right : N ⊓ M ≤ M) ((N ⊓ M).toSubgroup.mul_mem ((N ⊓ M).toSubgroup.inv_mem h) h2)
  · exact ⟨y, inf_le_left, by simpa using N.toSubgroup.one_mem, h⟩

/-- One refinement: a smaller finite-index normal subgroup and a coset inside the old one
that avoids the element `g`. -/
noncomputable def cutF (G : Type) [Group G] (hinf : (Set.range (canon G)).Infinite)
    (p : Idx G × G) (g : G) : Idx G × G :=
  (Classical.choose (exists_cut G hinf p.1 p.2 g),
    Classical.choose (Classical.choose_spec (exists_cut G hinf p.1 p.2 g)))

lemma cutF_spec (G : Type) [Group G] (hinf : (Set.range (canon G)).Infinite)
    (p : Idx G × G) (g : G) :
    (cutF G hinf p g).1 ≤ p.1 ∧ p.2⁻¹ * (cutF G hinf p g).2 ∈ p.1.toSubgroup ∧
      g⁻¹ * (cutF G hinf p g).2 ∉ (cutF G hinf p g).1.toSubgroup :=
  Classical.choose_spec (Classical.choose_spec (exists_cut G hinf p.1 p.2 g))

/-- The nested cosets, one refinement for each element of the enumeration. -/
noncomputable def cosetSeq (G : Type) [Group G] (hinf : (Set.range (canon G)).Infinite)
    (e : ℕ → G) : ℕ → Idx G × G
  | 0 => cutF G hinf (topIdx G, 1) (e 0)
  | k + 1 => cutF G hinf (cosetSeq G hinf e k) (e (k + 1))

lemma cosetSeq_avoid (G : Type) [Group G] (hinf : (Set.range (canon G)).Infinite)
    (e : ℕ → G) (k : ℕ) :
    (e k)⁻¹ * (cosetSeq G hinf e k).2 ∉ (cosetSeq G hinf e k).1.toSubgroup := by
  cases k with
  | zero => exact (cutF_spec G hinf _ _).2.2
  | succ k => exact (cutF_spec G hinf _ _).2.2

lemma part8_nested_cosets (G : Type) [Group G] (e : ℕ → G) (he : Function.Surjective e)
    (hinf : (Set.range (canon G)).Infinite) :
    ∃ (N : ℕ → Idx G) (y : ℕ → G),
      (∀ k, N (k + 1) ≤ N k) ∧
      (∀ k, (y k)⁻¹ * y (k + 1) ∈ (N k).toSubgroup) ∧
      (∀ k, (e k)⁻¹ * y k ∉ (N k).toSubgroup) ∧
      (∃ x : Lim G, ∀ k, x.1 (N k) = residue (N k) (y k)) ∧
      ∀ x : Lim G, (∀ k, x.1 (N k) = residue (N k) (y k)) → x ∉ Set.range (canon G) := by
  set N : ℕ → Idx G := fun k => (cosetSeq G hinf e k).1 with hNdef
  set y : ℕ → G := fun k => (cosetSeq G hinf e k).2 with hydef
  have hle : ∀ k, N (k + 1) ≤ N k := fun k => (cutF_spec G hinf _ _).1
  have hmem : ∀ k, (y k)⁻¹ * y (k + 1) ∈ (N k).toSubgroup := fun k => (cutF_spec G hinf _ _).2.1
  have havoid : ∀ k, (e k)⁻¹ * y k ∉ (N k).toSubgroup := cosetSeq_avoid G hinf e
  refine ⟨N, y, hle, hmem, havoid, ?_, ?_⟩
  · let t : ℕ → Set (Lim G) := fun k => {x | x.1 (N k) = residue (N k) (y k)}
    have htd : ∀ k, t (k + 1) ⊆ t k := by
      intro k x hx
      have h1 : residue (N k) (y (k + 1)) = x.1 (N k) := x.2 (N (k + 1)) (N k) (hle k) (y (k + 1)) hx.symm
      have h2 : residue (N k) (y k) = residue (N k) (y (k + 1)) := QuotientGroup.eq.mpr (hmem k)
      show x.1 (N k) = residue (N k) (y k)
      rw [h2, h1]
    have htn : ∀ k, (t k).Nonempty := fun k => ⟨canon G (y k), rfl⟩
    have htcl : ∀ k, IsClosed (t k) := by
      intro k
      have hc : IsClosed ((evalLim (N k)) ⁻¹' {(residue (N k) (y k) : DiscQ (N k))}) :=
        (isClosed_discrete _).preimage (continuous_evalLim _)
      exact hc
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
      (htcl 0).isCompact htcl
    exact ⟨x, fun k => Set.mem_iInter.mp hx k⟩
  · rintro x hx ⟨g, rfl⟩
    obtain ⟨k, rfl⟩ := he g
    exact havoid k (QuotientGroup.eq.mp (hx k))


/-! ### Section 9: Ultrafilters, covers by cosets and the profinite topology -/

lemma residue_eq_iff' {G : Type*} [Group G] (N : Idx G) (a b : G) :
    residue N a = residue N b ↔ a⁻¹ * b ∈ N.toSubgroup := QuotientGroup.eq

lemma lim_ext' {G : Type*} [Group G] {x y : Lim G} (h : ∀ N, x.1 N = y.1 N) : x = y :=
  Subtype.ext (funext h)

lemma val_eq_of_mem {G : Type*} [Group G] (U : Ultrafilter G) (N : Idx G) {a b : Q N}
    (ha : {g : G | residue N g = a} ∈ U) (hb : {g : G | residue N g = b} ∈ U) : a = b := by
  obtain ⟨g, hga, hgb⟩ := Filter.nonempty_of_mem (Filter.inter_mem ha hb)
  have h1 : residue N g = a := hga
  have h2 : residue N g = b := hgb
  exact h1.symm.trans h2

lemma exists_coset_mem {G : Type*} [Group G] (U : Ultrafilter G) (N : Idx G) :
    ∃ q : Q N, {g : G | residue N g = q} ∈ U := by
  by_contra h
  simp only [not_exists] at h
  have h2 : (⋂ q : Q N, {g : G | residue N g = q}ᶜ) ∈ U :=
    Filter.iInter_mem.mpr (fun q => Ultrafilter.compl_mem_iff_notMem.mpr (h q))
  have h3 : (⋂ q : Q N, {g : G | residue N g = q}ᶜ) = ∅ := by
    ext g
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_forall, not_not]
    exact ⟨residue N g, rfl⟩
  rw [h3] at h2
  exact U.empty_notMem h2

lemma rep_exists_unique {G : Type*} [Group G] (U : Ultrafilter G) :
    ∃! x : Lim G, Represents U x := by
  choose q hq using exists_coset_mem U
  refine ⟨⟨q, ?_⟩, hq, ?_⟩
  · intro N M hNM g hg
    obtain ⟨h, hh1, hh2⟩ := Filter.nonempty_of_mem (Filter.inter_mem (hq N) (hq M))
    have e1 : residue N h = q N := hh1
    have e2 : residue M h = q M := hh2
    rw [← e2]
    rw [← e1] at hg
    exact (residue_eq_iff' M g h).mpr (hNM ((residue_eq_iff' N g h).mp hg))
  · intro x hx
    exact lim_ext' (fun N => val_eq_of_mem U N (hx N) (hq N))

lemma rep_of_lim {G : Type*} [Group G] (x : Lim G) : ∃ U : Ultrafilter G, Represents U x := by
  let A : Idx G → Set G := fun N => {g | residue N g = x.1 N}
  have hA : ∀ N M : Idx G, N ≤ M → A N ⊆ A M := fun N M h g hg => x.2 N M h g hg
  haveI : Nonempty (Idx G) := ⟨topIdx G⟩
  have hne : (⨅ N, Filter.principal (A N)).NeBot := by
    apply Filter.iInf_neBot_of_directed'
    · intro N M
      exact ⟨N ⊓ M, Filter.principal_mono.mpr (hA _ _ inf_le_left),
        Filter.principal_mono.mpr (hA _ _ inf_le_right)⟩
    · intro N
      rw [Filter.principal_neBot_iff]
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x.1 N)
      exact ⟨g, hg⟩
  refine ⟨Ultrafilter.of (⨅ N, Filter.principal (A N)), fun N => ?_⟩
  exact Ultrafilter.of_le _ (Filter.mem_iInf_of_mem N (Filter.mem_principal_self _))

lemma range_iff_converges {G : Type*} [Group G] (U : Ultrafilter G) (x : Lim G)
    (hx : Represents U x) : x ∈ Set.range (canon G) ↔ ∃ g : G, ConvergesTo U g := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g, fun H hH => ?_⟩
    have := hH
    let N : Idx G := { toSubgroup := H.normalCore }
    refine Filter.mem_of_superset (hx N) ?_
    intro y hy
    have hy' : residue N y = residue N g := hy
    exact H.normalCore_le ((residue_eq_iff' N g y).mp hy'.symm)
  · rintro ⟨g, hg⟩
    refine ⟨g, lim_ext' fun N => ?_⟩
    have h1 : {y : G | residue N y = residue N g} ∈ U := by
      refine Filter.mem_of_superset (hg N.toSubgroup inferInstance) ?_
      intro y hy
      exact ((residue_eq_iff' N g y).mpr hy).symm
    exact val_eq_of_mem U N h1 (hx N)

lemma cover_gives {G : Type*} [Group G] (ι : Type) (c : ι → G) (H : ι → Subgroup G)
    (hfin : ∀ i, (H i).FiniteIndex) (hcov : ∀ g : G, ∃ i, (c i)⁻¹ * g ∈ H i)
    (hnf : ∀ s : Finset ι, ∃ g : G, ∀ i ∈ s, (c i)⁻¹ * g ∉ H i) :
    (∃ U : Ultrafilter G, ∀ i, {g : G | (c i)⁻¹ * g ∉ H i} ∈ U) ∧
    ∀ (U : Ultrafilter G) (x : Lim G), (∀ i, {g : G | (c i)⁻¹ * g ∉ H i} ∈ U) →
      Represents U x → x ∉ Set.range (canon G) := by
  classical
  let B : ι → Set G := fun i => {g : G | (c i)⁻¹ * g ∉ H i}
  constructor
  · have hne : (⨅ s : Finset ι, Filter.principal (⋂ i ∈ s, B i)).NeBot := by
      apply Filter.iInf_neBot_of_directed'
      · intro s t
        refine ⟨s ∪ t, Filter.principal_mono.mpr ?_, Filter.principal_mono.mpr ?_⟩
        · exact Set.biInter_subset_biInter_left (fun i hi => Finset.mem_union_left t hi)
        · exact Set.biInter_subset_biInter_left (fun i hi => Finset.mem_union_right s hi)
      · intro s
        rw [Filter.principal_neBot_iff]
        obtain ⟨g, hg⟩ := hnf s
        exact ⟨g, Set.mem_iInter₂.mpr hg⟩
    refine ⟨Ultrafilter.of (⨅ s : Finset ι, Filter.principal (⋂ i ∈ s, B i)), fun i => ?_⟩
    refine Ultrafilter.of_le _ (Filter.mem_iInf_of_mem {i} (Filter.mem_principal.mpr ?_))
    intro g hg
    exact Set.mem_iInter₂.mp hg i (Finset.mem_singleton_self i)
  · intro U x hB hx hxr
    obtain ⟨g', hg'⟩ := (range_iff_converges U x hx).mp hxr
    obtain ⟨i, hi⟩ := hcov g'
    obtain ⟨y, hy1, hy2⟩ :=
      Filter.nonempty_of_mem (Filter.inter_mem (hg' (H i) (hfin i)) (hB i))
    have hy1' : g'⁻¹ * y ∈ H i := hy1
    apply hy2
    have := (H i).mul_mem hi hy1'
    simpa [mul_assoc] using this

lemma not_surj_iff (G : Type) [Group G] :
    ¬ Function.Surjective (canon G) ↔
      ∃ (ι : Type) (c : ι → G) (H : ι → Subgroup G), (∀ i, (H i).FiniteIndex) ∧
        (∀ g : G, ∃ i, (c i)⁻¹ * g ∈ H i) ∧
        ∀ s : Finset ι, ∃ g : G, ∀ i ∈ s, (c i)⁻¹ * g ∉ H i := by
  classical
  constructor
  · intro hns
    have hx : ∃ x : Lim G, ∀ g, canon G g ≠ x := by
      simpa [Function.Surjective] using hns
    obtain ⟨x, hx⟩ := hx
    have hsep : ∀ g : G, ∃ N : Idx G, residue N g ≠ x.1 N := by
      intro g
      by_contra h
      simp only [not_exists, not_not] at h
      exact hx g (lim_ext' h)
    choose Ng hNg using hsep
    refine ⟨G, id, fun g => (Ng g).toSubgroup, fun g => inferInstance, fun g => ⟨g, by simp⟩, ?_⟩
    intro s
    obtain ⟨M, hM⟩ := exists_le_finset_idx (s.image Ng)
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (x.1 M)
    refine ⟨y, fun i hi hyi => hNg i ?_⟩
    have h1 : residue (Ng i) i = residue (Ng i) y := (residue_eq_iff' (Ng i) i y).mpr hyi
    rw [h1]
    exact x.2 M (Ng i) (hM _ (Finset.mem_image_of_mem _ hi)) y hy
  · rintro ⟨ι, c, H, hfin, hcov, hnf⟩ hsurj
    obtain ⟨⟨U, hU⟩, hout⟩ := cover_gives ι c H hfin hcov hnf
    obtain ⟨x, hx, -⟩ := rep_exists_unique U
    exact hout U x hU hx (hsurj x)

lemma isOpen_coset (G : Type*) [Group G] (c : G) (H : Subgroup G) [hH : H.FiniteIndex] :
    @IsOpen G (profiniteTop G) {g | c⁻¹ * g ∈ H} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨c, H, hH, rfl⟩

lemma surj_iff_compact (G : Type) [Group G] :
    Function.Surjective (canon G) ↔ @CompactSpace G (profiniteTop G) := by
  letI := profiniteTop G
  constructor
  · intro hs
    refine ⟨isCompact_generateFrom rfl ?_⟩
    intro P hP hcov
    by_contra hno
    have hrep : ∀ S : P, ∃ (c : G) (H : Subgroup G), H.FiniteIndex ∧
        (S : Set G) = {g | c⁻¹ * g ∈ H} := fun S => hP S.2
    choose c H hH hS using hrep
    refine (not_surj_iff G).mpr ⟨P, c, H, hH, ?_, ?_⟩ hs
    · intro g
      obtain ⟨S, hSP, hgS⟩ := Set.mem_sUnion.mp (hcov (Set.mem_univ g))
      refine ⟨⟨S, hSP⟩, ?_⟩
      have e : S = {g | (c ⟨S, hSP⟩)⁻¹ * g ∈ H ⟨S, hSP⟩} := hS ⟨S, hSP⟩
      rw [e] at hgS
      exact hgS
    · intro s
      by_contra hall
      simp only [not_exists, not_forall, not_not] at hall
      refine hno ⟨(fun i : P => (i : Set G)) '' (s : Set P), ?_, s.finite_toSet.image _, ?_⟩
      · rintro _ ⟨i, -, rfl⟩
        exact i.2
      · intro g _
        obtain ⟨i, hi, hgi⟩ := hall g
        refine Set.mem_sUnion.mpr ⟨i, ⟨i, hi, rfl⟩, ?_⟩
        rw [hS i]
        exact hgi
  · intro hc
    by_contra hns
    obtain ⟨ι, c, H, hfin, hcov, hnf⟩ := (not_surj_iff G).mp hns
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun i => {g : G | (c i)⁻¹ * g ∈ H i})
      (fun i => by haveI := hfin i; exact isOpen_coset G (c i) (H i))
      (fun g _ => Set.mem_iUnion.mpr (hcov g))
    obtain ⟨g, hg⟩ := hnf t
    obtain ⟨i, hit, hgi⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ g))
    exact hg i hit hgi

lemma inj_iff_rf (G : Type) [Group G] :
    Function.Injective (canon G) ↔ ∀ g : G, g ≠ 1 → ∃ N : Idx G, g ∉ N.toSubgroup := by
  constructor
  · intro hi g hg
    by_contra h
    simp only [not_exists, not_not] at h
    apply hg
    apply hi
    refine lim_ext' fun N => (residue_eq_iff' N g 1).mpr ?_
    simpa using N.toSubgroup.inv_mem (h N)
  · intro hrf a b hab
    by_contra hne
    obtain ⟨N, hN⟩ := hrf (a⁻¹ * b) (fun h => hne (inv_mul_eq_one.mp h))
    have := congrArg (fun x : Lim G => x.1 N) hab
    exact hN ((residue_eq_iff' N a b).mp this)

lemma inj_iff_t2 (G : Type) [Group G] :
    Function.Injective (canon G) ↔ @T2Space G (profiniteTop G) := by
  letI := profiniteTop G
  rw [inj_iff_rf]
  constructor
  · intro hrf
    refine ⟨fun a b hab => ?_⟩
    obtain ⟨N, hN⟩ := hrf (a⁻¹ * b) (fun h => hab (inv_mul_eq_one.mp h))
    refine ⟨{g | a⁻¹ * g ∈ N.toSubgroup}, {g | b⁻¹ * g ∈ N.toSubgroup},
      isOpen_coset G _ _, isOpen_coset G _ _, by simp, by simp, ?_⟩
    rw [Set.disjoint_left]
    intro g hga hgb
    apply hN
    have := N.toSubgroup.mul_mem hga (N.toSubgroup.inv_mem hgb)
    simpa [mul_assoc] using this
  · intro ht g hg
    by_contra h
    simp only [not_exists, not_not] at h
    have hle : nhds g ≤ nhds (1 : G) := by
      rw [TopologicalSpace.nhds_generateFrom, TopologicalSpace.nhds_generateFrom]
      refine le_iInf₂ ?_
      rintro s ⟨h1s, c, H, hH, rfl⟩
      refine iInf₂_le _ ⟨?_, c, H, hH, rfl⟩
      have := hH
      have hc : c⁻¹ ∈ H := by simpa using h1s
      have hgH : g ∈ H := H.normalCore_le (h ⟨H.normalCore, inferInstance, inferInstance⟩)
      exact H.mul_mem hc hgH
    have hd : Disjoint (nhds (1 : G)) (nhds g) := disjoint_nhds_nhds.mpr (Ne.symm hg)
    have hgg : Disjoint (nhds g) (nhds g) := hd.mono_left hle
    exact (nhds_neBot (x := g)).ne (disjoint_self.mp hgg)

lemma bij_iff_compact_t2 (G : Type) [Group G] :
    Function.Bijective (canon G) ↔
      @CompactSpace G (profiniteTop G) ∧ @T2Space G (profiniteTop G) :=
  ⟨fun h => ⟨(surj_iff_compact G).mp h.2, (inj_iff_t2 G).mp h.1⟩,
    fun h => ⟨(inj_iff_t2 G).mpr h.2, (surj_iff_compact G).mpr h.1⟩⟩

lemma partA (G : Type) [Group G] :
    (∀ U : Ultrafilter G, ∃! x : Lim G, Represents U x) ∧
    (∀ x : Lim G, ∃ U : Ultrafilter G, Represents U x) ∧
    (∀ (U : Ultrafilter G) (x : Lim G), Represents U x →
      (x ∈ Set.range (canon G) ↔ ∃ g : G, ConvergesTo U g)) ∧
    (¬ Function.Surjective (canon G) ↔
      ∃ (ι : Type) (c : ι → G) (H : ι → Subgroup G), (∀ i, (H i).FiniteIndex) ∧
        (∀ g : G, ∃ i, (c i)⁻¹ * g ∈ H i) ∧
        ∀ s : Finset ι, ∃ g : G, ∀ i ∈ s, (c i)⁻¹ * g ∉ H i) ∧
    (∀ (ι : Type) (c : ι → G) (H : ι → Subgroup G), (∀ i, (H i).FiniteIndex) →
      (∀ g : G, ∃ i, (c i)⁻¹ * g ∈ H i) →
      (∀ s : Finset ι, ∃ g : G, ∀ i ∈ s, (c i)⁻¹ * g ∉ H i) →
      (∃ U : Ultrafilter G, ∀ i, {g : G | (c i)⁻¹ * g ∉ H i} ∈ U) ∧
      ∀ (U : Ultrafilter G) (x : Lim G), (∀ i, {g : G | (c i)⁻¹ * g ∉ H i} ∈ U) →
        Represents U x → x ∉ Set.range (canon G)) :=
  ⟨rep_exists_unique, rep_of_lim, range_iff_converges, not_surj_iff G,
    fun ι c H hfin hcov hnf => cover_gives ι c H hfin hcov hnf⟩

lemma partB (G : Type) [Group G] :
    (Function.Surjective (canon G) ↔ @CompactSpace G (profiniteTop G)) ∧
    (Function.Injective (canon G) ↔ ∀ g : G, g ≠ 1 → ∃ N : Idx G, g ∉ N.toSubgroup) ∧
    (Function.Injective (canon G) ↔ @T2Space G (profiniteTop G)) ∧
    (Function.Bijective (canon G) ↔
      @CompactSpace G (profiniteTop G) ∧ @T2Space G (profiniteTop G)) :=
  ⟨surj_iff_compact G, inj_iff_rf G, inj_iff_t2 G, bij_iff_compact_t2 G⟩

/-! ### Section 10: An explicit uncountable example and push-forward along a retraction -/

lemma zmod2_cases (z : Multiplicative (ZMod 2)) : z = 1 ∨ z = Multiplicative.ofAdd 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = z := ⟨Multiplicative.toAdd z, rfl⟩
  fin_cases a
  · left
    rfl
  · right
    rfl

lemma ofAdd_one_ne_one : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide

/-- Kernel of the evaluation at `k`. -/
def evalKer (k : ℕ) : Subgroup (ℕ → Multiplicative (ZMod 2)) :=
  (Pi.evalMonoidHom (fun _ : ℕ => Multiplicative (ZMod 2)) k).ker

lemma evalKer_finiteIndex (k : ℕ) : (evalKer k).FiniteIndex := by
  unfold evalKer
  infer_instance

lemma mem_evalKer (k : ℕ) (x : ℕ → Multiplicative (ZMod 2)) : x ∈ evalKer k ↔ x k = 1 := by
  simp [evalKer, MonoidHom.mem_ker]

/-- The subgroup of sequences that vanish on a set of the ultrafilter `W`. -/
def kerW (W : Ultrafilter ℕ) : Subgroup (ℕ → Multiplicative (ZMod 2)) where
  carrier := {x | {k | x k = 1} ∈ W}
  mul_mem' := by
    intro a b ha hb
    refine Filter.mem_of_superset (Filter.inter_mem ha hb) ?_
    intro k hk
    have h1 : a k = 1 := hk.1
    have h2 : b k = 1 := hk.2
    show (a * b) k = 1
    rw [Pi.mul_apply, h1, h2, one_mul]
  one_mem' := by
    show {k | (1 : ℕ → Multiplicative (ZMod 2)) k = 1} ∈ W
    simp only [Pi.one_apply, Set.ofPred_true]
    exact Filter.univ_mem
  inv_mem' := by
    intro a ha
    refine Filter.mem_of_superset ha ?_
    intro k hk
    have h1 : a k = 1 := hk
    show a⁻¹ k = 1
    rw [Pi.inv_apply, h1, inv_one]

lemma mem_kerW (W : Ultrafilter ℕ) (x : ℕ → Multiplicative (ZMod 2)) :
    x ∈ kerW W ↔ {k | x k = 1} ∈ W := Iff.rfl

lemma kerW_finiteIndex (W : Ultrafilter ℕ) : (kerW W).FiniteIndex := by
  let c : ℕ → Multiplicative (ZMod 2) := fun _ => Multiplicative.ofAdd 1
  let f : Bool → (ℕ → Multiplicative (ZMod 2)) ⧸ kerW W :=
    fun b => if b then QuotientGroup.mk c else QuotientGroup.mk 1
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    by_cases hx : {k | x k = 1} ∈ W
    · refine ⟨false, ?_⟩
      show QuotientGroup.mk 1 = QuotientGroup.mk x
      refine QuotientGroup.eq.mpr ?_
      simpa [mem_kerW] using hx
    · refine ⟨true, ?_⟩
      show QuotientGroup.mk c = QuotientGroup.mk x
      refine QuotientGroup.eq.mpr ?_
      rw [mem_kerW]
      refine Filter.mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr hx) ?_
      intro k hk
      have hk' : x k ≠ 1 := hk
      have hxk : x k = Multiplicative.ofAdd 1 := (zmod2_cases (x k)).resolve_left hk'
      show (c⁻¹ * x) k = 1
      rw [Pi.mul_apply, Pi.inv_apply, hxk]
      exact inv_mul_cancel _
  haveI : Finite ((ℕ → Multiplicative (ZMod 2)) ⧸ kerW W) := Finite.of_surjective f hf
  exact Subgroup.finiteIndex_of_finite_quotient

lemma not_converges_tStep (W : Ultrafilter ℕ) (hW : (W : Filter ℕ) ≤ Filter.cofinite)
    (g : ℕ → Multiplicative (ZMod 2)) : ¬ ConvergesTo (W.map tStep) g := by
  intro hg
  have finite_not : ∀ s : Set ℕ, s.Finite → s ∉ W := by
    intro s hs hsW
    have hc : sᶜ ∈ (W : Filter ℕ) := hW (Filter.mem_cofinite.mpr (by simpa using hs))
    exact (Ultrafilter.compl_mem_iff_notMem.mp hc) hsW
  have hg1 : ∀ k, g k = 1 := by
    intro k
    rcases zmod2_cases (g k) with h | h
    · exact h
    · exfalso
      have hm := hg (evalKer k) (evalKer_finiteIndex k)
      rw [Ultrafilter.mem_map] at hm
      apply finite_not {n | n ≤ k} (Set.finite_le_nat k)
      refine Filter.mem_of_superset hm ?_
      intro n hn
      have e : (g⁻¹ * tStep n) k = 1 := (mem_evalKer k _).mp hn
      by_contra hnk
      have hnk' : ¬ n ≤ k := hnk
      have ht : tStep n k = 1 := by
        simp only [tStep]
        rw [if_neg hnk']
      rw [Pi.mul_apply, Pi.inv_apply, h, ht, mul_one] at e
      exact ofAdd_one_ne_one (inv_eq_one.mp e)
  have hg1' : g = 1 := funext hg1
  subst hg1'
  have hm := hg (kerW W) (kerW_finiteIndex W)
  rw [Ultrafilter.mem_map] at hm
  obtain ⟨n, hn⟩ := Filter.nonempty_of_mem hm
  have hn' : tStep n ∈ kerW W := by simpa using hn
  apply finite_not {k | k < n} (Set.finite_lt_nat n)
  refine Filter.mem_of_superset ((mem_kerW W _).mp hn') ?_
  intro k hk
  have hk' : tStep n k = 1 := hk
  by_contra hkn
  have hnk : n ≤ k := not_lt.mp hkn
  simp only [tStep] at hk'
  rw [if_pos hnk] at hk'
  exact ofAdd_one_ne_one hk'

lemma partEx (W : Ultrafilter ℕ) (hW : (W : Filter ℕ) ≤ Filter.cofinite) :
    (∀ g : ℕ → Multiplicative (ZMod 2), ¬ ConvergesTo (W.map tStep) g) ∧
    ∀ x : Lim (ℕ → Multiplicative (ZMod 2)), Represents (W.map tStep) x →
      x ∉ Set.range (canon (ℕ → Multiplicative (ZMod 2))) := by
  refine ⟨not_converges_tStep W hW, fun x hx hr => ?_⟩
  obtain ⟨g, hg⟩ := (range_iff_converges _ x hx).mp hr
  exact not_converges_tStep W hW g hg

lemma mem_comapIdx {H G : Type*} [Group H] [Group G] (s : H →* G) (N : Idx G) (h : H) :
    h ∈ (comapIdx s N).toSubgroup ↔ s h ∈ N.toSubgroup := by
  simp only [comapIdx, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]

lemma partRetract (H G : Type) [Group H] [Group G] (s : H →* G) (r : G →* H)
    (hrs : ∀ h, r (s h) = h) (y : Lim H) (hy : y ∉ Set.range (canon H)) :
    limMap s y ∉ Set.range (canon G) := by
  rintro ⟨g, hg⟩
  apply hy
  refine ⟨r g, lim_ext' fun M => ?_⟩
  have hNM : comapIdx s (comapIdx r M) = M := by
    apply SetLike.ext
    intro h
    show h ∈ (comapIdx s (comapIdx r M)).toSubgroup ↔ h ∈ M.toSubgroup
    rw [mem_comapIdx, mem_comapIdx, hrs]
  have hval : (limMap s y).1 (comapIdx r M) = residue (comapIdx r M) g := by
    rw [← hg]
    rfl
  have e1 : residue (comapIdx r M) (s (Quotient.out (y.1 (comapIdx s (comapIdx r M))))) =
      residue (comapIdx r M) g := hval
  have e2 := (residue_eq_iff' _ _ _).mp e1
  have e3 : (Quotient.out (y.1 (comapIdx s (comapIdx r M))))⁻¹ * r g ∈ M.toSubgroup := by
    have := (mem_comapIdx r M _).mp e2
    simpa [map_mul, map_inv, hrs] using this
  have e4 : residue (comapIdx s (comapIdx r M)) (Quotient.out (y.1 (comapIdx s (comapIdx r M)))) =
      y.1 (comapIdx s (comapIdx r M)) := Quotient.out_eq _
  have key : ∀ M' : Idx H, comapIdx s (comapIdx r M) = M' →
      residue M' (Quotient.out (y.1 (comapIdx s (comapIdx r M)))) = y.1 M' := by
    rintro M' rfl
    exact e4
  rw [← key M hNM]
  exact ((residue_eq_iff' M _ _).mpr e3).symm

end Mo453978C2Proof

theorem OMA.solution : type_of% @OMA.S_mo_453978_c2.main :=
  ⟨Mo453978C2Proof.partA,
   Mo453978C2Proof.partB,
   Mo453978C2Proof.part1_profinite_equiv,
   Mo453978C2Proof.part2_abelian_criterion,
   Mo453978C2Proof.part3_countable_dichotomy,
   Mo453978C2Proof.part4_padicInt,
   Mo453978C2Proof.part5_prod_zmod2,
   Mo453978C2Proof.part6_factorialLim_not_in_range,
   Mo453978C2Proof.part7_any_group,
   Mo453978C2Proof.part8_nested_cosets,
   Mo453978C2Proof.partEx,
   Mo453978C2Proof.partRetract⟩
