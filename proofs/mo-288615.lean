/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @jeremyfo (upstream commit e3b05165f0fd2e33d6de40ba7f23a9683c33d93f).
Proof from @samuelkahessay (PR #184508, commit 4d3cbdc663e799f717685844267ceddc53e43962).
Source: https://github.com/samuelkahessay/open-math-agents/blob/4d3cbdc663e799f717685844267ceddc53e43962/proofs/mo-288615.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_288615

/-!
The compact evaluation argument follows the proof of Buzyakova's theorem in
Gary Gruenhage, *A note on D-spaces*, Proposition 2.6:
https://webhome.auburn.edu/~gruengf/papers/d3.pdf
-/

open Set Filter Topology TopologicalSpace

namespace OMA
namespace WeakLindelofD

private abbrev Code (X : Type*) := List (List (X × ℕ) × ℕ)

private def names {X : Type*} (c : Code X) : List X :=
  c.flatMap fun t => t.1.map Prod.fst

private def relabel {X Y : Type*} (f : X → Y) : Code X → Code Y :=
  List.map (Prod.map (List.map (Prod.map f id)) id)

private def codedSet {X K Y : Type*} (ev : X → K → Y) (B : ℕ → Set Y)
    (c : Code X) : Set X :=
  {x | ∀ t ∈ c, ∀ p, (∀ a ∈ t.1, ev a.1 p ∉ B a.2) → ev x p ∈ B t.2}

private theorem closure_code {X K Y : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace Y] [RegularSpace Y]
    (ev : X → K → Y) (B : ℕ → Set Y) (hB : IsTopologicalBasis (range B))
    (hInd : IsInducing ev) (hxev : ∀ p, Continuous fun x => ev x p)
    (hkev : ∀ x, Continuous (ev x)) {A V : Set X} {x : X}
    (hx : x ∈ closure A) (hxV : x ∈ V) (hV : IsOpen V) :
    ∃ c : Code X, (∀ a ∈ names c, a ∈ A) ∧ x ∈ codedSet ev B c ∧ codedSet ev B c ⊆ V := by
  classical
  rw [hInd.eq_induced, isOpen_induced_iff] at hV
  obtain ⟨W, hW, rfl⟩ := hV
  obtain ⟨S, ⟨U, F, hUF, rfl⟩, hxF, hFW⟩ :=
    (isTopologicalBasis_pi (fun _ : K => hB)).exists_subset_of_mem_open hxV hW
  choose n hn using fun p : F => hUF p p.2
  have hApprox (p : F) : ∃ L : List (X × ℕ), (∀ a ∈ L, a.1 ∈ A) ∧ (∀ a ∈ L, ev a.1 p ∉ B a.2) ∧
      ∀ q, (∀ a ∈ L, ev a.1 q ∉ B a.2) → ev x q ∈ B (n p) := by
    have hopen (n : ℕ) : IsOpen (B n) := hB.isOpen ⟨n, rfl⟩
    obtain ⟨C, hC, hCc, hCB⟩ := exists_mem_nhds_isClosed_subset
      ((hopen (n p)).mem_nhds (show ev x p ∈ B (n p) from hn p ▸ hxF p p.2))
    have probe (q : {q : K | ev x q ∉ B (n p)}) :
        ∃ (a : X) (m : ℕ), a ∈ A ∧ ev a q ∈ B m ∧ ev a p ∉ B m := by
      obtain ⟨_, ⟨m, rfl⟩, hm, hsub⟩ :=
        hB.exists_subset_of_mem_open (show ev x q ∈ Cᶜ from fun h => q.2 (hCB h)) hCc.isOpen_compl
      obtain ⟨a, ha, haA⟩ := mem_closure_iff.mp hx _
        (((hopen m).preimage (hxev q)).inter (isOpen_interior.preimage (hxev p)))
        ⟨hm, mem_interior_iff_mem_nhds.mpr hC⟩
      exact ⟨a, m, haA, ha.1, fun h => hsub h (interior_subset ha.2)⟩
    choose a m ha hm hp using probe
    obtain ⟨T, hT⟩ := ((hopen (n p)).preimage (hkev x)).isClosed_compl.isCompact.elim_finite_subcover
      (fun q => ev (a q) ⁻¹' B (m q)) (fun q => (hopen _).preimage (hkev _))
      (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hm ⟨q, hq⟩⟩)
    refine ⟨T.toList.map fun q => (a q, m q), ?_⟩
    simp only [List.forall_mem_map, Finset.mem_toList]
    refine ⟨fun q _ => ha q, fun q _ => hp q, fun q hq => by_contra fun h => ?_⟩
    obtain ⟨i, hi, hiq⟩ := mem_iUnion₂.mp (hT h)
    exact hq i hi hiq
  choose L hLA hLp hLx using hApprox
  refine ⟨F.attach.toList.map fun p => (L p, n p), ?_, fun t ht => ?_, fun y hy => ?_⟩
  · simp only [names, List.mem_flatMap, List.mem_map]
    rintro _ ⟨_, ⟨p, _, rfl⟩, v, hv, rfl⟩
    exact hLA p v hv
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
    exact hLx p
  · refine hFW fun p hp => ?_
    exact hn ⟨p, hp⟩ ▸
      hy _ (List.mem_map_of_mem (Finset.mem_toList.mpr (F.mem_attach ⟨p, hp⟩))) p (hLp ⟨p, hp⟩)

private def covered {X : Type*} (N : X → Set X) (D : Set X) : Set X :=
  ⋃ x ∈ D, N x

private def witnesses {X : Type*} (N : X → Set X) (G : Code X → Set X) (c : Code X) :
    Set X := {x | x ∈ G c ∧ G c ⊆ N x}

private def sticky {X : Type*} (N : X → Set X) (G : Code X → Set X) (D : Set X) : Prop :=
  D.Nonempty → ∀ c, (∀ a ∈ names c, a ∈ D) → witnesses N G c ⊆ covered N D

private theorem exists_kernel {X : Type*} [TopologicalSpace X] [T1Space X] [LindelofSpace X]
    (N : X → Set X) (G : Code X → Set X) (hN : ∀ x, IsOpen (N x) ∧ x ∈ N x)
    (hCodes : ∀ (A : Set X) (x : X), x ∈ closure A →
      ∃ c, (∀ a ∈ names c, a ∈ A) ∧ x ∈ witnesses N G c) :
    ∃ D : Set X, IsClosed D ∧ DiscreteTopology D ∧ covered N D = univ := by
  classical
  let r (D E : {D : Set X // (∀ x, Disjoint (𝓝[≠] x) (𝓟 D)) ∧ sticky N G D}) : Prop :=
    D.1 ⊆ E.1 ∧ covered N D.1 ∩ E.1 ⊆ D.1
  have : Std.Refl r := ⟨fun _ => ⟨Subset.rfl, inter_subset_right⟩⟩
  have hopen (D : Set X) : IsOpen (covered N D) := isOpen_biUnion fun y _ => (hN y).1
  refine (exists_maximal_of_chains_bounded (r := r) (fun C hC => ?_) fun h k =>
    ⟨h.1.trans k.1, fun x hx => h.2 ⟨hx.1, k.2 ⟨biUnion_subset_biUnion_left h.1 hx.1, hx.2⟩⟩⟩).elim
    fun ⟨K, hI, hS⟩ hK => ?_
  · let D := ⋃ K ∈ C, K.1
    have hOrder K (hK : K ∈ C) : K.1 ⊆ D ∧ covered N K.1 ∩ D ⊆ K.1 := by
      refine ⟨subset_biUnion_of_mem hK, fun x hx => ?_⟩
      obtain ⟨J, hJ, hxJ⟩ := mem_iUnion₂.mp hx.2
      rcases hC.total hK hJ with h | h
      exacts [h.2 ⟨hx.1, hxJ⟩, h.1 hxJ]
    have hStage (c : Code X) (hc : ∀ a ∈ names c, a ∈ D) (y) (hy : y ∈ D) :
        ∃ K ∈ C, witnesses N G c ⊆ covered N K.1 := by
      obtain ⟨J, hJ, -⟩ := mem_iUnion₂.mp hy
      obtain ⟨K, hK, hsub⟩ := DirectedOn.exists_mem_subset_of_finset_subset_biUnion ⟨J, hJ⟩
        (hC.directedOn.mono fun _ _ h => h.1) (s := insert y (names c).toFinset)
        ((Finset.forall_mem_insert _ _ _).mpr ⟨hy, fun a ha => hc a (List.mem_toFinset.mp ha)⟩)
      exact ⟨K, hK, K.2.2 ⟨y, hsub (Finset.mem_insert_self _ _)⟩ c fun a ha =>
        hsub (Finset.mem_insert_of_mem (List.mem_toFinset.mpr ha))⟩
    refine ⟨⟨D, fun x => by_contra fun hx => ?_, fun ⟨y, hy⟩ c hc x hx => ?_⟩, hOrder⟩
    · have hxD : x ∈ closure D :=
        mem_closure_iff_clusterPt.mpr (AccPt.clusterPt ⟨mt disjoint_iff.mpr hx⟩)
      obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x, hxD⟩
      obtain ⟨c, hc, hw⟩ := hCodes D x hxD
      obtain ⟨K, hK, hsub⟩ := hStage c hc y hy
      refine hx (disjoint_principal_right.mpr ?_)
      filter_upwards [disjoint_principal_right.mp (K.2.1 x),
        mem_nhdsWithin_of_mem_nhds ((hopen _).mem_nhds (hsub hw))] with z h1 h2 h3
        using h1 ((hOrder K hK).2 ⟨h2, h3⟩)
    · obtain ⟨K, hK, hsub⟩ := hStage c hc y hy
      exact biUnion_subset_biUnion_left (hOrder K hK).1 (hsub hx)
  · obtain ⟨h1, h2⟩ := isClosed_and_discrete_iff.mpr hI
    refine ⟨K, h1, h2.to_subtype, eq_univ_of_forall fun seed => by_contra fun hseed => ?_⟩
    obtain ⟨base, hbase⟩ := ((h1.isLindelof.countable_of_isDiscrete h2).insert seed).exists_eq_range
      (insert_nonempty seed K)
    choose pick hpick using fun S : Set X => show ∃ y, y ∈ S ∨ S = ∅ ∧ y = seed from
      S.eq_empty_or_nonempty.elim (fun h => ⟨seed, .inr ⟨h, rfl⟩⟩) fun ⟨y, hy⟩ => ⟨y, .inl hy⟩
    let S (n : ℕ) (past : ℕ → X) : Set X :=
      witnesses N G (relabel (Sum.elim base past) (Denumerable.ofNat (Code (ℕ ⊕ ℕ)) n.unpair.1)) \
        covered N (K ∪ insert seed (range past))
    let seq : ℕ → X := wellFounded_lt.fix fun n ih =>
      pick (S n fun j => if h : j < n then ih j h else seed)
    let past (n j : ℕ) := if j < n then seq j else seed
    have hspec (n : ℕ) : seq n ∈ S n (past n) ∨ S n (past n) = ∅ ∧ seq n = seed := by
      rw [show seq n = pick (S n (past n)) from wellFounded_lt.fix_eq _ _]
      exact hpick _
    let E := insert seed (range seq)
    have hE (x) (hx : x ∈ E) : x ∉ covered N K := by
      rcases hx with rfl | ⟨n, rfl⟩
      · exact hseed
      rcases hspec n with h | ⟨-, h⟩
      · exact fun h' => h.2 (biUnion_subset_biUnion_left subset_union_left h')
      · rwa [h]
    have hpast (n j) : past n j ∈ E := by
      simp only [past]
      split_ifs
      exacts [Or.inr ⟨j, rfl⟩, Or.inl rfl]
    have hSticky : sticky N G (K ∪ E) := by
      intro _ c hc x hx
      by_contra hxCov
      have hr : ∀ a ∈ names c, a ∈ range (Sum.elim base seq) := fun a ha => by
        rw [Sum.elim_range, ← hbase, insert_union, ← union_insert]
        exact hc a ha
      obtain ⟨d, rfl⟩ : c ∈ range (relabel (Sum.elim base seq)) := by
        unfold relabel
        simp only [range_list_map, range_prodMap]
        exact fun t ht => ⟨fun a ha =>
          ⟨hr _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem ha⟩), a.2, rfl⟩, t.2, rfl⟩
      let n := Nat.pair (Encodable.encode d) ((names d).toFinset.sup (Sum.elim 0 Nat.succ))
      have key : ∀ i ∈ names d, Sum.elim base (past n) i = Sum.elim base seq i := by
        rintro (j | j) hi
        · rfl
        · exact if_pos ((Finset.le_sup (f := Sum.elim 0 Nat.succ)
            (List.mem_toFinset.mpr hi)).trans (Nat.right_le_pair _ _))
      have h2 : relabel (Sum.elim base (past n)) (Denumerable.ofNat _ n.unpair.1) =
          relabel (Sum.elim base seq) d := by
        simp only [n, Nat.unpair_pair, Denumerable.ofNat_encode]
        exact List.map_congr_left fun t ht => Prod.ext (List.map_congr_left fun a ha => Prod.ext
          (key _ (List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem ha⟩)) rfl) rfl
      rw [← h2] at hx
      have h : x ∈ S n (past n) := ⟨hx, fun h => hxCov (biUnion_subset_biUnion_left
        (union_subset_union_right _ (insert_subset (mem_insert _ _) (range_subset_iff.mpr (hpast n)))) h)⟩
      have h' := (hspec n).resolve_right fun h' => h'.1.subset h
      exact hxCov (mem_biUnion (x := seq n) (Or.inr (Or.inr ⟨n, rfl⟩)) (h'.1.2 hx.1))
    have hLocal (y : X) (hy : y ∈ E) : (N y ∩ E).Finite := by
      obtain ⟨k, hk⟩ : ∃ k, ∀ m, k ≤ m → y ∈ insert seed (range (past m)) := by
        rcases hy with rfl | ⟨n, rfl⟩
        exacts [⟨0, fun _ _ => mem_insert _ _⟩, ⟨n + 1, fun m hm => Or.inr ⟨n, if_pos hm⟩⟩]
      refine (((finite_Iio k).image seq).insert seed).subset ?_
      rintro x ⟨hxN, rfl | ⟨m, rfl⟩⟩
      · exact mem_insert _ _
      rcases hspec m with h | ⟨-, h⟩
      · exact Or.inr ⟨m, not_le.mp fun hm => h.2 (mem_biUnion (Or.inr (hk m hm)) hxN), rfl⟩
      · exact Or.inl h
    have hIso : ∀ x, Disjoint (𝓝[≠] x) (𝓟 E) := fun x => by_contra fun hx => by
      have hxE : x ∈ closure E :=
        mem_closure_iff_clusterPt.mpr (AccPt.clusterPt ⟨mt disjoint_iff.mpr hx⟩)
      obtain ⟨c, hcs, hc⟩ := hCodes E x hxE
      obtain ⟨y, hy | hy, hxy⟩ := mem_iUnion₂.mp
        (hSticky ⟨seed, Or.inr (mem_insert _ _)⟩ c (fun a ha => Or.inr (hcs a ha)) hc)
      · exact closure_minimal hE (hopen K).isClosed_compl hxE (mem_biUnion hy hxy)
      · refine hx (disjoint_principal_right.mpr ?_)
        filter_upwards [disjoint_principal_right.mp (isClosed_and_discrete_iff.mp
            ⟨(hLocal y hy).isClosed, (hLocal y hy).isDiscrete⟩ x),
          mem_nhdsWithin_of_mem_nhds ((hN y).1.mem_nhds hxy)] with z h1 h2 h3 using h1 ⟨h2, h3⟩
    have hle : r ⟨K, hI, hS⟩ ⟨K ∪ E, fun y => sup_principal ▸ (hI y).sup_right (hIso y), hSticky⟩ :=
      ⟨subset_union_left, fun y ⟨hy, h⟩ => h.resolve_right fun h' => hE y h' hy⟩
    exact hseed (mem_biUnion ((hK _ hle).1 (Or.inr (mem_insert _ _))) (hN seed).2)

private abbrev DualBall (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] :=
  {p : WeakDual 𝕜 E // WeakDual.toStrongDual p ∈ Metric.closedBall (0 : StrongDual 𝕜 E) 1}

private noncomputable def eval {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x : WeakSpace 𝕜 E) (p : DualBall 𝕜 E) : 𝕜 :=
  p.val ((toWeakSpace 𝕜 E).symm x)

private theorem eval_continuous {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (p : DualBall 𝕜 E) : Continuous fun x => eval x p :=
  WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip (WeakDual.toStrongDual p.val)

private theorem eval_inducing {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : IsInducing (eval (𝕜 := 𝕜) (E := E)) := by
  have h (l : StrongDual 𝕜 E) : ∃ p : DualBall 𝕜 E,
      ∀ x, (‖l‖ : 𝕜) * eval x p = l ((toWeakSpace 𝕜 E).symm x) := by
    refine ⟨⟨WeakDual.toStrongDual.symm ((‖l‖ : 𝕜)⁻¹ • l),
      by simp [norm_smul, inv_mul_le_one]⟩, fun x => ?_⟩
    change (‖l‖ : 𝕜) * ((‖l‖ : 𝕜)⁻¹ * l _) = l _
    rcases eq_or_ne l 0 with rfl | h <;> simp [*]
  choose p hp using h
  refine .of_comp (g := fun f l => (‖l‖ : 𝕜) * f (p l)) (continuous_pi eval_continuous)
    (continuous_pi fun l => (continuous_apply _).const_mul _) ?_
  simp only [Function.comp_def, hp]
  exact ⟨rfl⟩

end WeakLindelofD
end OMA

open OMA.WeakLindelofD in
theorem OMA.solution : type_of% @OMA.S_mo_288615.main := by
  intro 𝕜 _ E _ _ _ hL N hN
  obtain ⟨B, hB⟩ := TopologicalSpace.exists_seq_basis 𝕜
  have : CompactSpace (DualBall 𝕜 E) :=
    isCompact_iff_compactSpace.mp (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) 1)
  have hkev (x : WeakSpace 𝕜 E) : Continuous (eval x) :=
    (WeakBilin.eval_continuous (topDualPairing 𝕜 E) ((toWeakSpace 𝕜 E).symm x)).comp
      continuous_subtype_val
  exact exists_kernel N (codedSet eval B) hN fun A x hx =>
    closure_code eval B hB eval_inducing eval_continuous hkev hx (hN x).2 (hN x).1
