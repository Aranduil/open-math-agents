import OMAStatements.S_mo_291809_c2

open Set Cardinal Topology OMA.S_mo_291809_c2

universe u

private theorem antibase {X : Type u} [TopologicalSpace X] {U : X → ℕ → Set X}
    (h : LocalBase U) (x : X) : Antitone (fun n => U x (n + 1)) :=
  antitone_nat_of_succ_le fun n => subset_trans subset_closure (h.1 x n).2.2

private theorem shrink {X : Type u} [TopologicalSpace X] {U : X → ℕ → Set X}
    (h : LocalBase U) {O : Set X} (ho : IsOpen O) {x : X} (hx : x ∈ O) :
    ∃ j, ∀ k, j ≤ k → U x (k + 1) ⊆ O := by
  obtain ⟨j, hj⟩ := h.2 x O ho hx
  exact ⟨j, fun k hk => (antibase h x hk).trans hj⟩

private theorem basic_anti {X : Type u} [TopologicalSpace X] {U : X → ℕ → Set X}
    (h : LocalBase U) (p : X × List ℕ) : Antitone (fun j => basic U j p) := by
  intro a b hab q hq
  rcases hq with hq | ⟨x, t, ht, hk, hx, he⟩
  · exact Or.inl hq
  · exact Or.inr ⟨x, t, ht, fun k hk' => hab.trans (hk k hk'),
      antibase h p.1 (show t.head! + a + 1 ≤ t.head! + b + 1 by omega) hx, he⟩

private theorem basic_inside {X : Type u} [TopologicalSpace X] {U : X → ℕ → Set X}
    (h : LocalBase U) {j : ℕ} {p q : X × List ℕ} (hq : q ∈ basic U j p) :
    ∃ k, basic U k q ⊆ basic U j p := by
  rcases hq with rfl | ⟨x, t, ht, hall, hx, rfl⟩
  · exact ⟨j, Subset.rfl⟩
  obtain ⟨m, hm⟩ := shrink h (h.1 p.1 (t.head! + j + 1)).1 hx
  refine ⟨max m j, ?_⟩
  rintro r (rfl | ⟨y, s, hs, hsall, hy, rfl⟩)
  · exact Or.inr ⟨x, t, ht, hall, hx, rfl⟩
  refine Or.inr ⟨y, t ++ s, by simp [ht], ?_, ?_, by simp [List.append_assoc]⟩
  · intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hall k hk
    · exact (le_max_right m j).trans (hsall k hk)
  · cases t with
    | nil => exact (ht rfl).elim
    | cons a t =>
      exact hm _ (by omega) hy

private theorem open_inside {X : Type u} [TopologicalSpace X] {U : X → ℕ → Set X}
    (h : LocalBase U) {O : Set (X × List ℕ)} (ho : IsOpen[reedTopology U] O) :
    ∀ p ∈ O, ∃ j, basic U j p ⊆ O := by
  change TopologicalSpace.GenerateOpen _ O at ho
  induction ho with
  | basic s hs =>
    obtain ⟨j, q, rfl⟩ := hs
    exact fun p hp => basic_inside h hp
  | univ => exact fun p _ => ⟨0, subset_univ _⟩
  | inter s t _ _ ihs iht =>
    intro p hp
    obtain ⟨a, ha⟩ := ihs p hp.1
    obtain ⟨b, hb⟩ := iht p hp.2
    exact ⟨max a b, subset_inter ((basic_anti h p (le_max_left a b)).trans ha)
      ((basic_anti h p (le_max_right a b)).trans hb)⟩
  | sUnion S _ ih =>
    intro p hp
    obtain ⟨s, hs, hp⟩ := mem_sUnion.mp hp
    obtain ⟨j, hj⟩ := ih s hs p hp
    exact ⟨j, hj.trans (subset_sUnion_of_mem hs)⟩

private theorem reed_basic_open {X : Type u} (U : X → ℕ → Set X) (j : ℕ)
    (p : X × List ℕ) : IsOpen[reedTopology U] (basic U j p) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨j, p, rfl⟩

private theorem projection_open {X : Type u} [TopologicalSpace X] {U : X → ℕ → Set X}
    (h : LocalBase U) {O : Set X} (ho : IsOpen O) :
    IsOpen[reedTopology U] (Prod.fst ⁻¹' O) := by
  classical
  have hp (p : X × List ℕ) (hx : p.1 ∈ O) :
      ∃ j, basic U j p ⊆ Prod.fst ⁻¹' O := by
    obtain ⟨j, hj⟩ := shrink h ho hx
    refine ⟨j, ?_⟩
    rintro q (rfl | ⟨x, t, ht, hk, hy, rfl⟩)
    · exact hx
    · exact hj _ (by omega) hy
  letI := reedTopology U
  rw [show Prod.fst ⁻¹' O = ⋃ p : {p : X × List ℕ // p.1 ∈ O},
    basic U (Classical.choose (hp p.1 p.2)) p.1 by
      ext p
      exact ⟨fun hmem => mem_iUnion.mpr ⟨⟨p, hmem⟩, Or.inl rfl⟩,
        fun hmem => by
          obtain ⟨q, hq⟩ := mem_iUnion.mp hmem
          exact Classical.choose_spec (hp q.1 q.2) hq⟩]
  exact isOpen_iUnion fun p => reed_basic_open U _ _

private theorem cell_bdd {Z : Type u} (T : TopologicalSpace Z) :
    BddAbove (range fun F : {F : Set (Set Z) // IsCellular T F} => #F.1) := by
  exact ⟨#(Set Z), by rintro _ ⟨F, rfl⟩; exact mk_subtype_le _⟩

private instance cellular_index_nonempty {Z : Type u} (T : TopologicalSpace Z) :
    Nonempty {F : Set (Set Z) // IsCellular T F} :=
  ⟨⟨∅, by simp [IsCellular]⟩⟩

private theorem family_le {Z : Type u} {T : TopologicalSpace Z} {F : Set (Set Z)}
    (hF : IsCellular T F) : #F ≤ cellularity T :=
  le_ciSup (cell_bdd T) ⟨F, hF⟩

private theorem indexed_le {I Z : Type u} {T : TopologicalSpace Z} (f : I → Set Z)
    (hf : ∀ i, IsOpen[T] (f i) ∧ (f i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (f i) (f j)) : #I ≤ cellularity T := by
  have hi : Function.Injective f := by
    intro i j he
    by_contra hn
    obtain ⟨x, hx⟩ := (hf i).2
    exact Set.disjoint_left.mp (hd hn) hx (he ▸ hx)
  refine (mk_le_of_injective (f := fun i => (⟨f i, mem_range_self i⟩ : range f))
    (fun _ _ he => hi (congrArg Subtype.val he))).trans (family_le ?_)
  constructor
  · rintro _ ⟨i, rfl⟩
    exact hf i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    exact hd (ne_of_apply_ne f hij)

private theorem cell_lower {X : Type u} [T : TopologicalSpace X] {U : X → ℕ → Set X}
    (h : LocalBase U) : cellularity T ≤ cellularity (reedTopology U) := by
  apply ciSup_le
  intro F
  refine indexed_le (fun s : F.1 => Prod.fst ⁻¹' s.1) (fun s => ?_) (fun s t hst => ?_)
  · obtain ⟨hs, x, hx⟩ := F.2.1 s.1 s.2
    exact ⟨projection_open h hs, ⟨(x, []), hx⟩⟩
  · exact (F.2.2 s.2 t.2 (fun he => hst (Subtype.ext he))).preimage Prod.fst

private theorem reed_aleph {X : Type u} (U : X → ℕ → Set X) (x : X) :
    ℵ₀ ≤ cellularity (reedTopology U) := by
  have hc : #(ULift.{u} ℕ) = ℵ₀ := by simp
  rw [← hc]
  refine indexed_le (fun n : ULift.{u} ℕ => basic U 0 (x, [n.down]))
    (fun n => ⟨reed_basic_open U 0 _, ⟨_, Or.inl rfl⟩⟩) ?_
  have key (n : ℕ) (p : X × List ℕ) (hp : p ∈ basic U 0 (x, [n])) :
      p.2.head? = some n := by
    rcases hp with rfl | ⟨y, t, ht, hk, hy, rfl⟩ <;> rfl
  intro i j hij
  exact Set.disjoint_left.mpr fun p hp hq => hij (ULift.ext _ _ (Option.some.inj ((key i.down p hp).symm.trans (key j.down p hq))))

private theorem cell_upper {X : Type u} [T : TopologicalSpace X] {U : X → ℕ → Set X}
    (h : LocalBase U) : cellularity (reedTopology U) ≤ max (cellularity T) ℵ₀ := by
  classical
  apply ciSup_le
  intro F
  have patch (s : F.1) : ∃ (l : List ℕ) (O : Set X), IsOpen O ∧ O.Nonempty ∧
      ∀ x ∈ O, (x, l) ∈ s.1 := by
    obtain ⟨hs, p, hp⟩ := F.2.1 s.1 s.2
    obtain ⟨j, hj⟩ := open_inside h hs p hp
    refine ⟨p.2 ++ [j], U p.1 (j + j + 2), (h.1 p.1 (j+j+1)).1,
      ⟨p.1, (h.1 p.1 (j+j+1)).2.1⟩, fun x hx => hj ?_⟩
    exact Or.inr ⟨x, [j], by simp, by simp, hx, rfl⟩
  choose l O ho hn hs using patch
  have bound (a : List ℕ) : #(l ⁻¹' {a}) ≤ max (cellularity T) ℵ₀ := by
    apply (le_max_left (cellularity T) ℵ₀).trans'
    refine indexed_le (fun s => O s.1) (fun s => ⟨ho s.1, hn s.1⟩) ?_
    intro s t hst
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hd := F.2.2 s.1.2 t.1.2 (fun he => hst (Subtype.ext (Subtype.ext he)))
    have hsl : l s.1 = a := mem_singleton_iff.mp s.2
    have htl : l t.1 = a := mem_singleton_iff.mp t.2
    exact Set.disjoint_left.mp hd (show (x,a) ∈ s.1.1 by simpa only [hsl] using hs s.1 x hx)
      (show (x,a) ∈ t.1.1 by simpa only [htl] using hs t.1 x hy)
  have hmul := lift_mk_le_lift_mk_mul_of_lift_mk_preimage_le l (fun a => by
    simpa only [lift_uzero] using bound a)
  refine (by simpa only [lift_uzero] using hmul : #F.1 ≤ lift.{u} #(List ℕ) * _).trans ?_
  exact mul_le_of_le (le_max_right _ _) (by simp) le_rfl

private theorem empty_cell {Z : Type u} [IsEmpty Z] (T : TopologicalSpace Z) :
    cellularity T = 0 := by
  apply le_antisymm ?_ zero_le
  apply ciSup_le
  intro F
  haveI : IsEmpty F.1 := ⟨fun s => let ⟨z, _⟩ := (F.2.1 s.1 s.2).2; isEmptyElim z⟩
  simp

private theorem regular_base (X : Type u) [TopologicalSpace X] [RegularSpace X]
    [FirstCountableTopology X] : ∃ U : X → ℕ → Set X, LocalBase U := by
  classical
  have bases (x : X) : ∃ B : ℕ → Set X,
      (∀ n, IsOpen (B n) ∧ x ∈ B n) ∧ ∀ O, IsOpen O → x ∈ O → ∃ n, B n ⊆ O := by
    obtain ⟨B, hB, hbasis⟩ := (nhds_basis_opens x).exists_antitone_subbasis
    exact ⟨B, fun n => ⟨(hB n).2, (hB n).1⟩,
      fun O ho hx => by simpa using (hbasis.mem_iff.mp (ho.mem_nhds hx))⟩
  choose B hB hb using bases
  have shr (x : X) (V : Set X) (hv : V ∈ 𝓝 x) :
      ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ⊆ V := by
    obtain ⟨C, hC, hsub⟩ := (closed_nhds_basis x).mem_iff.mp hv
    obtain ⟨W, hwc, hwo, hwx⟩ := mem_nhds_iff.mp hC.1
    exact ⟨W, hwo, hwx, (closure_minimal hwc hC.2).trans hsub⟩
  have step (x : X) (n : ℕ) (V : {V : Set X // IsOpen V ∧ x ∈ V}) :
      ∃ W : {W : Set X // IsOpen W ∧ x ∈ W}, closure W.1 ⊆ V.1 ∩ B x n := by
    obtain ⟨W, hwo, hwx, hw⟩ := shr x _ ((V.2.1.inter (hB x n).1).mem_nhds ⟨V.2.2, (hB x n).2⟩)
    exact ⟨⟨W, hwo, hwx⟩, hw⟩
  choose W hw using step
  let V (x : X) (n : ℕ) : {V : Set X // IsOpen V ∧ x ∈ V} :=
    Nat.rec ⟨univ, isOpen_univ, mem_univ x⟩ (W x) n
  refine ⟨fun x n => (V x n).1, fun x n => ⟨(V x (n+1)).2.1, (V x (n+1)).2.2,
    (hw x (n+1) (V x (n+1))).trans inter_subset_left⟩, ?_⟩
  intro x O ho hx
  obtain ⟨n, hn⟩ := hb x O ho hx
  exact ⟨n, (subset_closure.trans ((hw x n (V x n)).trans inter_subset_right)).trans hn⟩

private theorem eq_iff {X : Type u} [T : TopologicalSpace X] {U : X → ℕ → Set X}
    (h : LocalBase U) :
    (cellularity (reedTopology U) = cellularity T ↔ ℵ₀ ≤ cellularity T ∨ IsEmpty X) := by
  rcases isEmpty_or_nonempty X with he | ⟨⟨x⟩⟩
  · letI := he
    simp [empty_cell, he]
  constructor
  · intro he
    exact Or.inl (he ▸ reed_aleph U x)
  · rintro (ha | he)
    · exact le_antisymm ((cell_upper h).trans (max_eq_left ha).le) (cell_lower h)
    · exact (he.false x).elim

private theorem infinite_cell {X : Type u} [T : TopologicalSpace X] [T2Space X]
    [Infinite X] : ℵ₀ ≤ cellularity T := by
  apply aleph0_le.mpr
  intro n
  let f : ULift.{u} (Fin n) → X := fun i => Infinite.natEmbedding X i.down
  have hf : Function.Injective f := fun i j h =>
    ULift.ext _ _ (Fin.ext ((Infinite.natEmbedding X).injective h))
  obtain ⟨O, ho, hd⟩ := (Set.finite_range f).t2_separation
  have hcard : #(ULift.{u} (Fin n)) = n := by simp
  rw [← hcard]
  exact indexed_le (O ∘ f) (fun i => ⟨(ho _).2, ⟨f i, (ho _).1⟩⟩)
    (fun i j hij => hd (mem_range_self i) (mem_range_self j) (hf.ne hij))

theorem OMA.solution : type_of% @OMA.S_mo_291809_c2.main := by
  classical
  refine ⟨regular_base, ?_, fun X _ _ _ U h => eq_iff h, ?_⟩
  · intro X T _ _ U h
    exact le_antisymm (max_le (cell_upper h) (le_max_right _ _))
      (max_le ((cell_lower h).trans (le_max_left _ _)) (le_max_right _ _))
  · intro X T _ _ U h
    rw [eq_iff h]
    apply or_congr_left
    constructor
    · intro ha
      apply Cardinal.aleph0_le_mk_iff.mp
      refine ha.trans (ciSup_le fun F => ?_)
      choose f hf using fun s : F.1 => (F.2.1 s.1 s.2).2
      refine mk_le_of_injective (f := f) (fun s t hst => ?_)
      by_contra hn
      exact Set.disjoint_left.mp (F.2.2 s.2 t.2 (fun he => hn (Subtype.ext he))) (hf s)
        (hst ▸ hf t)
    · intro hi
      letI := hi
      exact infinite_cell
