import OMAStatements.S_mo_207997
import Mathlib

-- Problem: mo-207997
-- Upstream: https://mathoverflow.net/questions/207997
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_207997

open Set Filter PiNat OMA.S_mo_207997

abbrev Word := List Bool

noncomputable def enum : ℕ ≃ Word :=
  Classical.choice nonempty_equiv_of_countable

def cmp (s t : Word) : Prop := s <+: t ∨ t <+: s

def chain (C : Set Word) : Prop := ∀ s ∈ C, ∀ t ∈ C, cmp s t

def hit (m j : ℕ) (s : Word) : Prop :=
  ∃ i ≤ m, ∀ r ≤ j, ∃ k, s[Nat.pair i (Nat.pair r k)]? = some true

theorem hit_mono {m j : ℕ} {s t : Word} (hst : s <+: t) : hit m j s → hit m j t :=
  fun ⟨i, hi, h⟩ => ⟨i, hi, fun r hr => (h r hr).imp fun _ hk => by
    obtain ⟨hl, hv⟩ := List.getElem?_eq_some_iff.1 hk
    exact hv ▸ List.prefix_iff_getElem?.1 hst _ hl⟩

def good (m : ℕ) (C : Set Word) : Prop :=
  chain C ∧ ∀ j, ∃ s ∈ C, hit m j s

theorem good_mono {m m' C} (h : m ≤ m') (hg : good m C) : good m' C :=
  ⟨hg.1, fun j => let ⟨s, hs, i, hi, hr⟩ := hg.2 j; ⟨s, hs, i, hi.trans h, hr⟩⟩

def treeIdeal (S : Set Word) : Prop :=
  ∃ L m, ∃ F : Set (Set Word), F.Finite ∧ (∀ C ∈ F, good m C) ∧
    ∀ s ∈ S, L ≤ s.length → s ∈ ⋃₀ F

theorem prefix_of_cmp {s t : Word} (h : cmp s t) (hl : s.length ≤ t.length) : s <+: t :=
  h.elim id fun h => by rw [h.eq_of_length_le hl]

def coherent (L : ℕ) (S : Set Word) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, L ≤ s.length → L ≤ t.length →
    s.take L = t.take L → cmp s t

def extensionProp (L m : ℕ) (S : Set Word) : Prop :=
  ∀ s ∈ S, L ≤ s.length → ∀ j, ∃ t ∈ S, s <+: t ∧ hit m j t

theorem separate (C D : Set Word) (hc : chain C) (hd : chain D) :
    ∀ᶠ L in atTop, ∀ s ∈ C, ∀ t ∈ D, L ≤ s.length → L ≤ t.length →
      s.take L = t.take L → cmp s t := by
  by_cases hh : ∀ s ∈ C, ∀ t ∈ D, cmp s t
  · exact .of_forall fun _ s hs t ht _ _ _ => hh s hs t ht
  · push Not at hh
    obtain ⟨u, hu, v, hv, huv⟩ := hh
    filter_upwards [eventually_ge_atTop u.length, eventually_ge_atTop v.length]
      with L hul hvl s hs t ht hsl htl he
    have h1 : u <+: s.take L :=
      List.prefix_take_iff.2 ⟨prefix_of_cmp (hc u hu s hs) (hul.trans hsl), hul⟩
    have h2 : v <+: t.take L :=
      List.prefix_take_iff.2 ⟨prefix_of_cmp (hd v hv t ht) (hvl.trans htl), hvl⟩
    exact (huv (List.prefix_or_prefix_of_prefix h1 (he ▸ h2))).elim

theorem ideal_iff (S : Set Word) :
    treeIdeal S ↔ ∃ L m, coherent L S ∧ extensionProp L m S := by
  constructor
  · rintro ⟨L₀, m, F, hf, hF, hcover⟩
    have hr (C : Set Word) : ∀ᶠ L in atTop, (∀ N, ∃ s ∈ S, s ∈ C ∧ N ≤ s.length) ∨
        ∀ s ∈ S, s ∈ C → s.length < L := by
      refine eventually_or_distrib_left.2 (or_iff_not_imp_left.2 fun h => ?_)
      push Not at h
      obtain ⟨N, h⟩ := h
      filter_upwards [eventually_ge_atTop N] with L hL s hs hC using (h s hs hC).trans_le hL
    obtain ⟨L, h0, h1, h2⟩ := ((eventually_ge_atTop L₀).and <|
      (hf.eventually_all.2 fun C hC => hf.eventually_all.2 fun D hD =>
        separate C D (hF C hC).1 (hF D hD).1).and <| hf.eventually_all.2 fun C _ => hr C).exists
    refine ⟨L, m, fun s hs t ht hsl htl he => ?_, fun s hs hsl j => ?_⟩
    · obtain ⟨C, hC, hsC⟩ := hcover s hs (h0.trans hsl)
      obtain ⟨D, hD, htD⟩ := hcover t ht (h0.trans htl)
      exact h1 C hC D hD s hsC t htD hsl htl he
    · obtain ⟨C, hC, hsC⟩ := hcover s hs (h0.trans hsl)
      obtain ⟨u, huC, hu⟩ := (hF C hC).2 j
      obtain ⟨t, htS, htC, htL⟩ :=
        (h2 C hC).resolve_right (fun h => (h s hs hsC).not_ge hsl) (max s.length u.length)
      have key (v) (hv : v ∈ C) (hl : v.length ≤ t.length) :=
        prefix_of_cmp ((hF C hC).1 v hv t htC) hl
      exact ⟨t, htS, key s hsC (le_of_max_le_left htL),
        hit_mono (key u huC (le_of_max_le_right htL)) hu⟩
  · rintro ⟨L, m, hc, he⟩
    refine ⟨L, m, (fun p => {s | s ∈ S ∧ p <+: s}) '' {p | p.length = L ∧ ∃ s ∈ S, p <+: s},
      ((List.finite_length_eq Bool L).subset fun _ h => h.1).image _, ?_,
      fun s hs hsl => ⟨_, mem_image_of_mem _ ⟨List.length_take_of_le hsl, s, hs,
        List.take_prefix L s⟩, hs, List.take_prefix L s⟩⟩
    rintro _ ⟨p, ⟨rfl, s, hs, hp⟩, rfl⟩
    refine ⟨fun u hu v hv => hc u hu.1 v hv.1 hu.2.length_le hv.2.length_le
      ((List.prefix_iff_eq_take.1 hu.2).symm.trans (List.prefix_iff_eq_take.1 hv.2)), fun j => ?_⟩
    obtain ⟨t, ht, hst, hh⟩ := he s hs hp.length_le j
    exact ⟨t, ⟨ht, hp.trans hst⟩, hh⟩

theorem tree_finite {S : Set Word} (hS : S.Finite) : treeIdeal S := by
  obtain ⟨L, hL⟩ := (hS.image List.length).exists_le
  refine ⟨L+1, 0, ∅, finite_empty, by simp, fun s hs hsl => ?_⟩
  have := hL _ (mem_image_of_mem _ hs)
  omega

theorem tree_subset {S T : Set Word} (h : S ⊆ T) (ht : treeIdeal T) : treeIdeal S :=
  let ⟨L, m, F, hf, hF, hc⟩ := ht
  ⟨L, m, F, hf, hF, fun s hs => hc s (h hs)⟩

theorem tree_union {S T : Set Word} (hs : treeIdeal S) (ht : treeIdeal T) :
    treeIdeal (S ∪ T) := by
  obtain ⟨L, m, F, hf, hF, hc⟩ := hs
  obtain ⟨L', m', F', hf', hF', hc'⟩ := ht
  refine ⟨max L L', max m m', F ∪ F', hf.union hf',
    fun C h => h.elim (fun h => good_mono (le_max_left _ _) (hF C h))
      fun h => good_mono (le_max_right _ _) (hF' C h), fun s hs hsl => ?_⟩
  rw [sUnion_union]
  exact hs.imp (hc s · (le_of_max_le_left hsl)) (hc' s · (le_of_max_le_right hsl))

theorem tree_proper : ¬ treeIdeal univ := by
  intro h
  obtain ⟨L, m, hc, -⟩ := (ideal_iff univ).1 h
  have := hc (.replicate L false ++ [false]) trivial (.replicate L false ++ [true]) trivial
    (by simp) (by simp) (by simp)
  simp [cmp] at this

def natIdeal : Set (Set ℕ) := {S | treeIdeal (enum.symm ⁻¹' S)}

theorem natIdeal_ideal : IsIdealOnNat natIdeal :=
  ⟨fun _ hs => tree_finite (hs.preimage enum.symm.injective.injOn),
    fun _ _ h => tree_subset (preimage_mono h), fun _ _ => tree_union, tree_proper⟩

theorem clopen (n : ℕ) : IsClopen {x : ℕ → Bool | x n} :=
  (isClopen_discrete {true}).preimage (continuous_apply n)

theorem openImp {X : Type*} [TopologicalSpace X] {p q : X → Prop} (hp : IsClosed {x | p x})
    (hq : IsOpen {x | q x}) : IsOpen {x | p x → q x} := by
  simp only [imp_iff_not_or]
  exact hp.isOpen_compl.union hq

theorem code_sigma : codeSet natIdeal ∈ Sigma03 (ℕ → Bool) := by
  let U (p : ℕ × ℕ) (q : Word × Word × ℕ) : Set (ℕ → Bool) :=
    {x | x (enum.symm q.1) → p.1 ≤ q.1.length →
      (x (enum.symm q.2.1) → p.1 ≤ q.2.1.length → q.1.take p.1 = q.2.1.take p.1 →
        cmp q.1 q.2.1) ∧ ∃ t, x (enum.symm t) ∧ q.1 <+: t ∧ hit p.2 q.2.2 t}
  have hU (p q) : IsOpen (U p q) := openImp (clopen _).1 <| openImp isClosed_const <|
    (openImp (clopen _).1 isOpen_const).and <| by
      simp only [ofPred_exists]
      exact isOpen_iUnion fun t => (clopen _).2.and isOpen_const
  have h : codeSet natIdeal = ⋃ p, ⋂ q, U p q := by
    ext x
    rw [mem_iUnion]
    simp only [mem_iInter]
    change treeIdeal {s | x (enum.symm s)} ↔ _
    rw [ideal_iff]
    exact ⟨fun ⟨L, m, hc, he⟩ => ⟨(L, m), fun q hs hl => ⟨(hc _ hs _ · hl), he _ hs hl _⟩⟩,
      fun ⟨p, h⟩ => ⟨p.1, p.2, fun s hs t ht hsl => (h (s, t, 0) hs hsl).1 ht,
        fun s hs hsl j => (h (s, s, j) hs hsl).2⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Word × Word × ℕ)
  refine ⟨fun i => ⋃ j, (U i.unpair (f j))ᶜ, fun i => ⟨_, fun j => hU _ _, rfl⟩, ?_⟩
  simp only [h, compl_iUnion, compl_compl, hf.iInter_comp (U _),
    Nat.surjective_unpair.iUnion_comp fun p => ⋂ q, U p q]

theorem inside_iff {U : Set (ℕ → ℕ)} (hU : IsOpen U) (x : ℕ → ℕ) :
    (∃ n, cylinder x n ⊆ U) ↔ x ∈ U := by
  refine ⟨fun ⟨n, hn⟩ => hn (self_mem_cylinder x n), fun hx => ?_⟩
  obtain ⟨_, ⟨y, n, rfl⟩, hx, h⟩ :=
    (isTopologicalBasis_cylinders _).exists_subset_of_mem_open hx hU
  exact ⟨n, (mem_cylinder_iff_eq.1 hx) ▸ h⟩

open Classical in
noncomputable def encoding (U : ℕ → ℕ → Set (ℕ → ℕ)) (x : ℕ → ℕ) (n : ℕ) : Bool :=
  decide (cylinder x n.unpair.2.unpair.2 ⊆ U n.unpair.1 n.unpair.2.unpair.1)

theorem encoding_continuous (U : ℕ → ℕ → Set (ℕ → ℕ)) : Continuous (encoding U) :=
  continuous_pi fun n => ((IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    eventually_of_mem ((isOpen_cylinder _ x n.unpair.2.unpair.2).mem_nhds (self_mem_cylinder _ _))
      fun y hy => by simp [encoding, mem_cylinder_iff_eq.1 hy]).continuous

theorem encoding_good (U : ℕ → ℕ → Set (ℕ → ℕ)) (hU : ∀ i j, IsOpen (U i j)) (x : ℕ → ℕ) :
    (∃ i, ∀ j, ∃ k, encoding U x (Nat.pair i (Nat.pair j k)) = true) ↔ ∃ i, ∀ j, x ∈ U i j := by
  simp [encoding, inside_iff (hU _ _)]

def branches (x : ℕ → Bool) : Set Word := {s | ∀ i : Fin s.length, s[i] = x i}

theorem ofFn_mem (x : ℕ → Bool) (n : ℕ) : List.ofFn (fun i : Fin n => x i) ∈ branches x :=
  fun _ => by simp

theorem good_branch (x : ℕ → Bool) : treeIdeal (branches x) ↔
    ∃ i, ∀ j, ∃ k, x (Nat.pair i (Nat.pair j k)) = true := by
  constructor
  · intro h
    obtain ⟨L, m, -, he⟩ := (ideal_iff _).1 h
    have hpre (j) : ∃ i ≤ m, ∀ r ≤ j, ∃ k, x (Nat.pair i (Nat.pair r k)) = true := by
      obtain ⟨t, ht, -, i, hi, h⟩ := he _ (ofFn_mem x L) (by simp) j
      refine ⟨i, hi, fun r hr => (h r hr).imp fun k hk => ?_⟩
      obtain ⟨hl, hv⟩ := List.getElem?_eq_some_iff.1 hk
      exact (ht ⟨_, hl⟩).symm.trans hv
    by_contra hn
    push Not at hn
    choose d hd using hn
    obtain ⟨i, hi, h⟩ := hpre ((Finset.range (m+1)).sup d)
    obtain ⟨k, hk⟩ := h (d i) (Finset.le_sup (Finset.mem_range_succ_iff.2 hi))
    exact hd i k hk
  · rintro ⟨i, hi⟩
    refine ⟨0, i, {branches x}, finite_singleton _, ?_, fun s hs _ => by simpa⟩
    rintro _ rfl
    have key : ∀ s ∈ branches x, ∀ t ∈ branches x, s.length ≤ t.length → s <+: t :=
      fun s hs t ht h => List.prefix_iff_getElem.2
        ⟨h, fun a ha => (hs ⟨a, ha⟩).trans (ht ⟨a, ha.trans_le h⟩).symm⟩
    refine ⟨fun s hs t ht => (le_total _ _).imp (key s hs t ht) (key t ht s hs), fun j => ?_⟩
    choose k hk using hi
    obtain ⟨n, hn⟩ :=
      ((Finset.range (j+1)).image fun r => Nat.pair i (Nat.pair r (k r))).exists_nat_subset_range
    refine ⟨_, ofFn_mem x n, i, le_rfl, fun r hr => ⟨k r, ?_⟩⟩
    have := Finset.mem_range.1 (hn (Finset.mem_image_of_mem _ (Finset.mem_range_succ_iff.2 hr)))
    simp [this, hk r]

open Classical in
noncomputable def branchCode (x : ℕ → Bool) (n : ℕ) : Bool := decide (enum n ∈ branches x)

theorem branchCode_continuous : Continuous branchCode :=
  continuous_pi fun n => ((IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    eventually_of_mem ((isOpen_cylinder _ x (enum n).length).mem_nhds (self_mem_cylinder _ _))
      fun y hy => decide_eq_decide.2 (by simp [branches, hy _ (Fin.isLt _)])).continuous

theorem code_complete : IsSigma03Complete (codeSet natIdeal) := by
  refine ⟨code_sigma, ?_⟩
  rintro _ ⟨B, hB, rfl⟩
  choose U hU h using hB
  refine ⟨_, branchCode_continuous.comp (encoding_continuous U), ?_⟩
  ext x
  simp [codeSet, natIdeal, branchCode, h, good_branch, encoding_good U hU]

end OMA.Aux_mo_207997

theorem OMA.solution : type_of% @OMA.S_mo_207997.main := by
  exact ⟨_, OMA.Aux_mo_207997.natIdeal_ideal, OMA.Aux_mo_207997.code_complete⟩
