import OMAStatements.S_mo_361723
import Mathlib

/- 图操作、整矩阵消元、胞腔塔及交换引理，含公开 PR 371338。
   由 lefttosolve2/open-math-agents 中 mo-361723.R1 系列改编，Apache-2.0。
   原证明与归约作者 @bigdegenenergy。本文件重组了声明、依赖和证明。 -/

section
open CategoryTheory Limits AlgebraicTopology OMA.S_mo_361723

namespace Suspension361723.Graph

private structure FinSimpComplex (V : Type) where
  faces : Finset (Finset V)
  nonempty_of_mem : ∀ s ∈ faces, s.Nonempty
  down_closed : ∀ s ∈ faces, ∀ t : Finset V, t.Nonempty → t ⊆ s → t ∈ faces

private def IsElemCollapse {V : Type} (K K' : FinSimpComplex V) : Prop :=
  ∃ (σ τ : Finset V),
    σ ∈ K.faces ∧ τ ∈ K.faces ∧ τ ⊂ σ ∧ σ.card = τ.card + 1 ∧
    (∀ ρ ∈ K.faces, ¬ (σ ⊂ ρ)) ∧
    (∀ ρ ∈ K.faces, τ ⊂ ρ → ρ = σ) ∧
    ∀ ρ : Finset V, ρ ∈ K'.faces ↔ ρ ∈ K.faces ∧ ρ ≠ σ ∧ ρ ≠ τ

private noncomputable def cliqueComplex {V : Type} [Fintype V] (G : SimpleGraph V) :
    FinSimpComplex V := by
  classical
  exact
    { faces := Finset.univ.filter fun s : Finset V => s.Nonempty ∧ G.IsClique (s : Set V)
      nonempty_of_mem := fun s hs => (Finset.mem_filter.mp hs).2.1
      down_closed := fun s hs t ht hts => by
        rw [Finset.mem_filter] at hs ⊢
        exact ⟨Finset.mem_univ _, ht, hs.2.2.subset (Finset.coe_subset.mpr hts)⟩ }

private lemma mem_cliqueComplex {V : Type} [Fintype V] {G : SimpleGraph V} {s : Finset V} :
    s ∈ (cliqueComplex G).faces ↔ s.Nonempty ∧ G.IsClique (s : Set V) := by
  classical
  simp [cliqueComplex]

private lemma icontractible_iff_of_iso {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IContractible G ↔ IContractible H :=
  ⟨IContractible.relabel e, IContractible.relabel e.symm⟩

private lemma icontractible_iff_induce_ne {V : Type} {G : SimpleGraph V} (v : V)
    (hN : IContractible (G.induce (G.neighborSet v))) :
    IContractible G ↔ IContractible (G.induce {w | w ≠ v}) :=
  ⟨IContractible.deleteVertex v hN, IContractible.addVertex v hN⟩

private lemma icontractible_iff_deleteEdge {V : Type} {G : SimpleGraph V} {v w : V}
    (h : G.Adj v w)
    (hN : IContractible (G.induce (G.neighborSet v ∩ G.neighborSet w))) :
    IContractible G ↔ IContractible (G.deleteEdges {s(v, w)}) :=
  ⟨IContractible.deleteEdge h hN, IContractible.addEdge h hN⟩

private lemma icontractible_of_cone_aux :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n →
      ∀ a : V, (∀ v : V, v ≠ a → G.Adj a v) → IContractible G := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hcard a ha
    classical
    by_cases huniq : ∀ w : V, w = a
    · exact IContractible.point G a huniq
    · push Not at huniq
      obtain ⟨x, hxa⟩ := huniq
      have hax : G.Adj a x := ha x hxa
      have hN : IContractible (G.induce (G.neighborSet x)) := by
        have hcardN : Fintype.card (G.neighborSet x) < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (G.loopless.irrefl x)
        refine ih (Fintype.card (G.neighborSet x)) hcardN
          (G.induce (G.neighborSet x)) rfl ⟨a, hax.symm⟩ ?_
        intro v hv
        have hva : v.1 ≠ a := fun h => hv (Subtype.ext h)
        exact ha v.1 hva
      have hR : IContractible (G.induce {w | w ≠ x}) := by
        have hcardR : Fintype.card {w : V | w ≠ x} < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (x := x) (by simp)
        refine ih (Fintype.card {w : V | w ≠ x}) hcardR
          (G.induce {w | w ≠ x}) rfl ⟨a, hxa.symm⟩ ?_
        intro v hv
        have hva : v.1 ≠ a := fun h => hv (Subtype.ext h)
        exact ha v.1 hva
      exact IContractible.addVertex x hN hR

private lemma icontractible_of_cone {V : Type} [Fintype V] (G : SimpleGraph V) (a : V)
    (ha : ∀ v : V, v ≠ a → G.Adj a v) : IContractible G :=
  icontractible_of_cone_aux (Fintype.card V) G rfl a ha

private def compGraph {V : Type} (S : Finset (Finset V)) :
    SimpleGraph {ρ : Finset V // ρ ∈ S} where
  Adj a b := a.1 ⊂ b.1 ∨ b.1 ⊂ a.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> exact ssubset_irrefl a.1 h⟩

private lemma icontractible_horn {V : Type} [DecidableEq V] (σ : Finset V) (v : V) (hv : v ∈ σ)
    (hne_tau : (σ.erase v).Nonempty) :
    ∀ k : ℕ, ∀ S : Finset (Finset V),
      (S.filter (fun ρ => v ∉ ρ)).card = k →
      (∀ ρ ∈ S, ρ.Nonempty ∧ ρ ⊂ σ ∧ ρ ≠ σ.erase v) →
      (∀ ρ : Finset V, ρ.Nonempty → ρ ⊂ σ → v ∈ ρ → ρ ∈ S) →
      IContractible (compGraph S) := by
  intro k
  induction k with
  | zero =>
    intro S hk hS_sub hS_sup
    have hv_in_all : ∀ ρ ∈ S, v ∈ ρ := by
      intro ρ hρ
      by_contra hnv
      have hmem : ρ ∈ S.filter (fun ρ => v ∉ ρ) := Finset.mem_filter.mpr ⟨hρ, hnv⟩
      have hpos : 0 < (S.filter (fun ρ => v ∉ ρ)).card := Finset.card_pos.mpr ⟨ρ, hmem⟩
      omega
    have hsing_ssub : ({v} : Finset V) ⊂ σ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.singleton_subset_iff.mpr hv, ?_⟩
      intro heq
      obtain ⟨u, hu⟩ := hne_tau
      have hu_mem : u ∈ σ := Finset.mem_of_mem_erase hu
      have huv : u ≠ v := Finset.ne_of_mem_erase hu
      rw [← heq] at hu_mem
      exact huv (Finset.mem_singleton.mp hu_mem)
    have hsing_mem : ({v} : Finset V) ∈ S :=
      hS_sup {v} (Finset.singleton_nonempty v) hsing_ssub (Finset.mem_singleton_self v)
    refine icontractible_of_cone (compGraph S) ⟨{v}, hsing_mem⟩ ?_
    intro ρ hρne
    left
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.singleton_subset_iff.mpr (hv_in_all ρ.1 ρ.2), ?_⟩
    intro heq
    exact hρne (Subtype.ext heq.symm)
  | succ k ih =>
    intro S hk hS_sub hS_sup
    classical
    have hfilt_ne : (S.filter (fun ρ => v ∉ ρ)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨ρ₀, hρ₀_filt, hρ₀_max⟩ :=
      Finset.exists_max_image (S.filter (fun ρ => v ∉ ρ)) Finset.card hfilt_ne
    have hρ₀_mem : ρ₀ ∈ S := (Finset.mem_filter.mp hρ₀_filt).1
    have hv_not_ρ₀ : v ∉ ρ₀ := (Finset.mem_filter.mp hρ₀_filt).2
    have hρ₀_props := hS_sub ρ₀ hρ₀_mem
    have hρ₀_ssub_tau : ρ₀ ⊂ σ.erase v := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, hρ₀_props.2.2⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxv => hv_not_ρ₀ (hxv ▸ hx), hρ₀_props.2.1.1 hx⟩
    have hins_ssub : insert v ρ₀ ⊂ σ := by
      obtain ⟨u, hu_tau, hu_not_ρ₀⟩ := Finset.exists_of_ssubset hρ₀_ssub_tau
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.insert_subset hv hρ₀_props.2.1.1, ?_⟩
      intro heq
      have hu_in : u ∈ insert v ρ₀ := heq.symm ▸ Finset.mem_of_mem_erase hu_tau
      rcases Finset.mem_insert.mp hu_in with huv | huρ
      · exact (Finset.ne_of_mem_erase hu_tau) huv
      · exact hu_not_ρ₀ huρ
    have hins_mem : insert v ρ₀ ∈ S :=
      hS_sup (insert v ρ₀) (Finset.insert_nonempty v ρ₀) hins_ssub (Finset.mem_insert_self v ρ₀)
    have hρ₀_ssub_ins : ρ₀ ⊂ insert v ρ₀ := Finset.ssubset_insert hv_not_ρ₀
    have hN : IContractible ((compGraph S).induce ((compGraph S).neighborSet ⟨ρ₀, hρ₀_mem⟩)) := by
      refine icontractible_of_cone _ ⟨⟨insert v ρ₀, hins_mem⟩, Or.inl hρ₀_ssub_ins⟩ ?_
      intro η hηne
      have hη_adj : ρ₀ ⊂ η.1.1 ∨ η.1.1 ⊂ ρ₀ := η.2
      rcases hη_adj with hgt | hlt
      · have hv_in_η : v ∈ η.1.1 := by
          by_contra hvn
          have hη_filt : η.1.1 ∈ S.filter (fun ρ => v ∉ ρ) :=
            Finset.mem_filter.mpr ⟨η.1.2, hvn⟩
          have hle := hρ₀_max η.1.1 hη_filt
          have hltc := Finset.card_lt_card hgt
          omega
        left
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.insert_subset hv_in_η hgt.1, ?_⟩
        intro heq
        exact hηne (Subtype.ext (Subtype.ext heq.symm))
      · right
        exact hlt.trans hρ₀_ssub_ins
    have hR_erase : IContractible (compGraph (S.erase ρ₀)) := by
      refine ih (S.erase ρ₀) ?_ ?_ ?_
      · have hfilt_eq : (S.erase ρ₀).filter (fun ρ => v ∉ ρ) =
            (S.filter (fun ρ => v ∉ ρ)).erase ρ₀ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          tauto
        rw [hfilt_eq, Finset.card_erase_of_mem hρ₀_filt, hk]
        simp
      · intro ρ hρ
        exact hS_sub ρ (Finset.mem_of_mem_erase hρ)
      · intro ρ hne hsub hvρ
        exact Finset.mem_erase.mpr ⟨fun h => hv_not_ρ₀ (h ▸ hvρ), hS_sup ρ hne hsub hvρ⟩
    have hiso : compGraph (S.erase ρ₀) ≃g (compGraph S).induce {x | x ≠ ⟨ρ₀, hρ₀_mem⟩} :=
      { toFun := fun x => ⟨⟨x.1, Finset.mem_of_mem_erase x.2⟩,
          fun h => (Finset.ne_of_mem_erase x.2) (congrArg Subtype.val h)⟩
        invFun := fun x => ⟨x.1.1, Finset.mem_erase.mpr ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro _ _; rfl }
    exact IContractible.addVertex ⟨ρ₀, hρ₀_mem⟩ hN ((icontractible_iff_of_iso hiso).mp hR_erase)

private lemma icontractible_compGraph_iff_of_collapse {V : Type} {K K' : FinSimpComplex V}
    (hcol : IsElemCollapse K K') :
    IContractible (compGraph K.faces) ↔ IContractible (compGraph K'.faces) := by
  classical
  obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, hmax, hfree, hK'⟩ := hcol
  have hστ_ne : (⟨σ, hσ⟩ : {s // s ∈ K.faces}) ≠ ⟨τ, hτ⟩ :=
    fun h => (ne_of_lt hτσ) (congrArg Subtype.val h).symm

  have hNτ : IContractible ((compGraph K.faces).induce ((compGraph K.faces).neighborSet ⟨τ, hτ⟩)) := by
    refine icontractible_of_cone _ ⟨⟨σ, hσ⟩, Or.inl hτσ⟩ ?_
    intro ρ hρne
    rcases ρ.2 with hgt | hlt
    · exfalso
      exact hρne (Subtype.ext (Subtype.ext (hfree ρ.1.1 ρ.1.2 hgt)))
    · right
      exact hlt.trans hτσ
  rw [icontractible_iff_induce_ne ⟨τ, hτ⟩ hNτ]

  let G₁ := (compGraph K.faces).induce {x : {s // s ∈ K.faces} | x ≠ ⟨τ, hτ⟩}
  let σ₁ : {x : {s // s ∈ K.faces} | x ≠ ⟨τ, hτ⟩} := ⟨⟨σ, hσ⟩, hστ_ne⟩
  obtain ⟨v, hvσ, hvτ⟩ := Finset.exists_of_ssubset hτσ
  have hτ_eq : τ = σ.erase v := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxv => hvτ (hxv ▸ hx), hτσ.1 hx⟩
    · rw [Finset.card_erase_of_mem hvσ]
      omega
  have hne_tau : (σ.erase v).Nonempty := hτ_eq ▸ K.nonempty_of_mem τ hτ
  let S : Finset (Finset V) := K.faces.filter (fun ρ => ρ ⊂ σ ∧ ρ ≠ τ)
  have hhorn : IContractible (compGraph S) := by
    refine icontractible_horn σ v hvσ hne_tau (S.filter (fun ρ => v ∉ ρ)).card S rfl ?_ ?_
    · intro ρ hρ
      have h := Finset.mem_filter.mp hρ
      exact ⟨K.nonempty_of_mem ρ h.1, h.2.1, hτ_eq ▸ h.2.2⟩
    · intro ρ hne hsub hvρ
      refine Finset.mem_filter.mpr ⟨K.down_closed σ hσ ρ hne hsub.1, hsub, ?_⟩
      intro h
      exact hvτ (h ▸ hvρ)
  have hisoNσ : compGraph S ≃g G₁.induce (G₁.neighborSet σ₁) :=
    { toFun := fun ρ =>
        let h := Finset.mem_filter.mp ρ.2
        ⟨⟨⟨ρ.1, h.1⟩, fun heq => h.2.2 (congrArg Subtype.val heq)⟩, Or.inr h.2.1⟩
      invFun := fun ρ =>
        ⟨ρ.1.1.1, Finset.mem_filter.mpr ⟨ρ.1.1.2, by
          rcases ρ.2 with hgt | hlt
          · exact False.elim (hmax ρ.1.1.1 ρ.1.1.2 hgt)
          · exact hlt,
          fun heq => ρ.1.2 (Subtype.ext heq)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro _ _; rfl }
  have hNσ : IContractible (G₁.induce (G₁.neighborSet σ₁)) :=
    (icontractible_iff_of_iso hisoNσ).mp hhorn
  rw [icontractible_iff_induce_ne σ₁ hNσ]

  have hisoK' : G₁.induce {x | x ≠ σ₁} ≃g compGraph K'.faces :=
    { toFun := fun x => ⟨x.1.1.1, (hK' x.1.1.1).mpr ⟨x.1.1.2,
        fun h => x.2 (Subtype.ext (Subtype.ext h)),
        fun h => x.1.2 (Subtype.ext h)⟩⟩
      invFun := fun x =>
        let hx := (hK' x.1).mp x.2
        ⟨⟨⟨x.1, hx.1⟩, fun h => hx.2.2 (congrArg Subtype.val h)⟩,
         fun h => hx.2.1 (congrArg (fun y => y.1.1) h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro _ _; simp [compGraph, G₁] }
  exact icontractible_iff_of_iso hisoK'

private def liftPair {V : Type} [DecidableEq V] {H : SimpleGraph V} {w₁ w₂ : V}
    (σ : Finset ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)) : Finset V :=
  insert w₁ (insert w₂ (σ.map ⟨Subtype.val, Subtype.val_injective⟩))

private lemma liftPair_isClique {V : Type} [DecidableEq V] {H : SimpleGraph V} {w₁ w₂ : V}
    (hadjH : H.Adj w₁ w₂)
    {σ : Finset ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)}
    (hσ : (H.induce (H.neighborSet w₁ ∩ H.neighborSet w₂)).IsClique (σ : Set _)) :
    H.IsClique (liftPair σ : Set V) := by
  intro a ha b hb hab
  simp only [liftPair, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
    Finset.mem_map, Function.Embedding.coeFn_mk] at ha hb
  rcases ha with ha | ha | ⟨a', ha', rfl⟩
  · subst ha
    rcases hb with hb | hb | ⟨b', hb', rfl⟩
    · exact False.elim (hab hb.symm)
    · subst hb; exact hadjH
    · exact b'.2.1
  · subst ha
    rcases hb with hb | hb | ⟨b', hb', rfl⟩
    · subst hb; exact hadjH.symm
    · exact False.elim (hab hb.symm)
    · exact b'.2.2
  · rcases hb with hb | hb | ⟨b', hb', rfl⟩
    · subst hb; exact a'.2.1.symm
    · subst hb; exact a'.2.2.symm
    · exact hσ ha' hb' (fun h => hab (congrArg Subtype.val h))

private lemma mem_liftPair_iff {V : Type} [DecidableEq V] {H : SimpleGraph V} {w₁ w₂ : V}
    (σ : Finset ↑(H.neighborSet w₁ ∩ H.neighborSet w₂))
    (a : ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)) :
    a.1 ∈ liftPair σ ↔ a ∈ σ := by
  simp only [liftPair, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (h1 | h2 | ⟨b, hb, hba⟩)
    · exfalso; have := a.2.1; rw [h1] at this; exact H.loopless.irrefl w₁ this
    · exfalso; have := a.2.2; rw [h2] at this; exact H.loopless.irrefl w₂ this
    · exact Subtype.ext hba ▸ hb
  · intro ha
    exact Or.inr (Or.inr ⟨a, ha, rfl⟩)

private lemma liftPair_subset_iff {V : Type} [DecidableEq V] {H : SimpleGraph V} {w₁ w₂ : V}
    (a b : Finset ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)) :
    liftPair a ⊆ liftPair b ↔ a ⊆ b := by
  constructor
  · intro h x hx
    have hx' : x.1 ∈ liftPair b := h ((mem_liftPair_iff a x).mpr hx)
    exact (mem_liftPair_iff b x).mp hx'
  · intro h x hx
    simp only [liftPair, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at hx ⊢
    rcases hx with hx | hx | ⟨y, hy, rfl⟩
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr ⟨y, h hy, rfl⟩)

private lemma liftPair_ssubset_iff {V : Type} [DecidableEq V] {H : SimpleGraph V} {w₁ w₂ : V}
    (a b : Finset ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)) :
    liftPair a ⊂ liftPair b ↔ a ⊂ b := by
  rw [Finset.ssubset_iff_subset_ne, Finset.ssubset_iff_subset_ne, liftPair_subset_iff]
  constructor
  · rintro ⟨hsub, hne⟩
    exact ⟨hsub, fun heq => hne (by rw [heq])⟩
  · rintro ⟨hsub, hne⟩
    refine ⟨hsub, fun heq => hne ?_⟩
    exact Finset.Subset.antisymm ((liftPair_subset_iff a b).mp heq.le)
      ((liftPair_subset_iff b a).mp heq.ge)

private lemma liftPair_card_ge_two {V : Type} [DecidableEq V] {H : SimpleGraph V} {w₁ w₂ : V}
    (hne : w₁ ≠ w₂) (σ : Finset ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)) :
    2 ≤ (liftPair σ).card := by
  calc 2 = ({w₁, w₂} : Finset V).card := (Finset.card_pair hne).symm
    _ ≤ (liftPair σ).card := Finset.card_le_card (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz]; exact Finset.mem_insert_self w₁ _
      · rw [hz]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self w₂ _))

private def KGraph {V : Type} (H : SimpleGraph V) (S : Finset V) (G' : SimpleGraph V) :
    SimpleGraph ({w : V // w ∈ S} ⊕ {τ : Finset V // H.IsClique (τ : Set V)}) where
  Adj
    | .inl w₁, .inl w₂ => G'.Adj w₁.1 w₂.1
    | .inr τ₁, .inr τ₂ => τ₁.1 ⊂ τ₂.1 ∨ τ₂.1 ⊂ τ₁.1
    | .inl w, .inr τ => w.1 ∈ τ.1
    | .inr τ, .inl w => w.1 ∈ τ.1
  symm := ⟨by
    rintro (w₁ | τ₁) (w₂ | τ₂) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (w | τ) h
    · exact G'.loopless.irrefl w.1 h
    · rcases h with h | h <;> exact ssubset_irrefl τ.1 h⟩

private lemma icontractible_KGraph_no_edges {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (G' : SimpleGraph V) :
    ∀ k : ℕ, ∀ S : Finset V, S.card = k →
      (∀ w₁ ∈ S, ∀ w₂ ∈ S, ¬ G'.Adj w₁ w₂) →
      IContractible (KGraph H S G') := by
  intro k
  induction k with
  | zero =>
    intro S hS _
    classical
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp hS
    refine icontractible_of_cone (KGraph H S G') (.inr ⟨∅, by simp⟩) ?_
    rintro (w | τ) hne
    · exfalso
      rw [hS_empty] at w
      exact Finset.notMem_empty w.1 w.2
    · left
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.empty_subset _, ?_⟩
      intro heq
      exact hne (congrArg Sum.inr (Subtype.ext heq.symm))
  | succ k ih =>
    intro S hS hno
    classical
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hsing_cl : H.IsClique (({w} : Finset V) : Set V) := by simp
    have hN : IContractible ((KGraph H S G').induce ((KGraph H S G').neighborSet (.inl ⟨w, hw⟩))) := by
      refine icontractible_of_cone _ ⟨.inr ⟨{w}, hsing_cl⟩, Finset.mem_singleton_self w⟩ ?_
      rintro ⟨u | τ, hu⟩ hne
      · exfalso
        exact hno w hw u.1 u.2 hu
      · left
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.singleton_subset_iff.mpr hu, ?_⟩
        intro heq
        exact hne (Subtype.ext (congrArg Sum.inr (Subtype.ext heq.symm)))
    have hR : IContractible (KGraph H (S.erase w) G') := by
      refine ih (S.erase w) ?_ ?_
      · rw [Finset.card_erase_of_mem hw, hS]; simp
      · intro a ha b hb
        exact hno a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    have hiso : KGraph H (S.erase w) G' ≃g (KGraph H S G').induce {x | x ≠ .inl ⟨w, hw⟩} :=
      { toFun := fun x => match x with
          | .inl u => ⟨.inl ⟨u.1, Finset.mem_of_mem_erase u.2⟩,
              fun h => (Finset.ne_of_mem_erase u.2) (by
                injection h with h'
                exact congrArg Subtype.val h')⟩
          | .inr τ => ⟨.inr τ, fun h => by cases h⟩
        invFun := fun x => match x with
          | ⟨.inl u, hu⟩ => .inl ⟨u.1, Finset.mem_erase.mpr
              ⟨fun h => hu (congrArg Sum.inl (Subtype.ext h)), u.2⟩⟩
          | ⟨.inr τ, _⟩ => .inr τ
        left_inv := by rintro (u | τ) <;> rfl
        right_inv := by rintro ⟨u | τ, h⟩ <;> rfl
        map_rel_iff' := by rintro (u₁ | τ₁) (u₂ | τ₂) <;> rfl }
    exact IContractible.addVertex (.inl ⟨w, hw⟩) hN ((icontractible_iff_of_iso hiso).mp hR)

section
open Classical

private lemma icontractible_KGraph_aux :
    ∀ n : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V),
      Fintype.card V = n →
      ∀ m : ℕ, ∀ (S : Finset V) (G' : SimpleGraph V),
        G' ≤ H →
        (S.offDiag.filter (fun p => G'.Adj p.1 p.2)).card = m →
        IContractible (KGraph H S G') := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    intro V _ _ H hcard m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro S G' hle hm
      by_cases hno : ∀ w₁ ∈ S, ∀ w₂ ∈ S, ¬ G'.Adj w₁ w₂
      · exact icontractible_KGraph_no_edges H G' S.card S rfl hno
      · push Not at hno
        obtain ⟨w₁, hw₁, w₂, hw₂, hadj⟩ := hno
        have hne12 : w₁ ≠ w₂ := G'.ne_of_adj hadj
        have hadjH : H.Adj w₁ w₂ := hle hadj
        let W₀ := ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)
        let H₀ : SimpleGraph W₀ := H.induce (H.neighborSet w₁ ∩ H.neighborSet w₂)
        let G₀' : SimpleGraph W₀ := G'.induce (H.neighborSet w₁ ∩ H.neighborSet w₂)
        have hle₀ : G₀' ≤ H₀ := fun _ _ h => hle h
        let S₀ : Finset W₀ :=
          Finset.univ.filter (fun u : W₀ => u.1 ∈ S ∧ G'.Adj w₁ u.1 ∧ G'.Adj w₂ u.1)
        have hcard₀ : Fintype.card W₀ < n := by
          rw [← hcard]
          exact Fintype.card_subtype_lt (fun h => H.loopless.irrefl w₁ h.1)
        have hK₀ : IContractible (KGraph H₀ S₀ G₀') :=
          ih_n (Fintype.card W₀) hcard₀ H₀ rfl
            (S₀.offDiag.filter (fun p => G₀'.Adj p.1 p.2)).card S₀ G₀' hle₀ rfl
        have hisoN : KGraph H₀ S₀ G₀' ≃g
            (KGraph H S G').induce
              ((KGraph H S G').neighborSet (.inl ⟨w₁, hw₁⟩) ∩
               (KGraph H S G').neighborSet (.inl ⟨w₂, hw₂⟩)) :=
          { toFun := fun x => match x with
              | .inl u =>
                have hu := (Finset.mem_filter.mp u.2).2
                ⟨.inl ⟨u.1.1, hu.1⟩, ⟨hu.2.1, hu.2.2⟩⟩
              | .inr σ =>
                ⟨.inr ⟨liftPair σ.1, liftPair_isClique hadjH σ.2⟩,
                  ⟨Finset.mem_insert_self w₁ _,
                   Finset.mem_insert_of_mem (Finset.mem_insert_self w₂ _)⟩⟩
            invFun := fun x => match x with
              | ⟨.inl u, hu⟩ =>
                let u₀ : W₀ := ⟨u.1, ⟨hle hu.1, hle hu.2⟩⟩
                .inl ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u.2, hu.1, hu.2⟩⟩⟩
              | ⟨.inr τ, _⟩ =>
                let σ : Finset W₀ := Finset.univ.filter (fun u : W₀ => u.1 ∈ τ.1)
                have hσ_cl : H₀.IsClique (σ : Set W₀) := by
                  intro a ha b hb hab
                  have ha' : a.1 ∈ τ.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                  have hb' : b.1 ∈ τ.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
                  exact τ.2 ha' hb' (fun h => hab (Subtype.ext h))
                .inr ⟨σ, hσ_cl⟩
            left_inv := by
              rintro (u | σ)
              · rfl
              · apply congrArg Sum.inr
                apply Subtype.ext
                ext a
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact mem_liftPair_iff σ.1 a
            right_inv := by
              rintro ⟨u | τ, hu⟩
              · rfl
              · apply Subtype.ext
                apply congrArg Sum.inr
                apply Subtype.ext
                ext x
                simp only [liftPair, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
                  Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
                constructor
                · rintro (rfl | rfl | ⟨b, hb, rfl⟩)
                  · exact hu.1
                  · exact hu.2
                  · exact hb
                · intro hx
                  by_cases hx1 : x = w₁
                  · exact Or.inl hx1
                  · by_cases hx2 : x = w₂
                    · exact Or.inr (Or.inl hx2)
                    · exact Or.inr (Or.inr ⟨⟨x, ⟨τ.2 hu.1 hx (Ne.symm hx1),
                        τ.2 hu.2 hx (Ne.symm hx2)⟩⟩, hx, rfl⟩)
            map_rel_iff' := by
              rintro (u₁ | σ₁) (u₂ | σ₂)
              · rfl
              · exact mem_liftPair_iff σ₂.1 u₁.1
              · exact mem_liftPair_iff σ₁.1 u₂.1
              · change (liftPair σ₁.1 ⊂ liftPair σ₂.1 ∨ liftPair σ₂.1 ⊂ liftPair σ₁.1) ↔
                  (σ₁.1 ⊂ σ₂.1 ∨ σ₂.1 ⊂ σ₁.1)
                rw [liftPair_ssubset_iff, liftPair_ssubset_iff] }
        have hN : IContractible ((KGraph H S G').induce
            ((KGraph H S G').neighborSet (.inl ⟨w₁, hw₁⟩) ∩
             (KGraph H S G').neighborSet (.inl ⟨w₂, hw₂⟩))) :=
          (icontractible_iff_of_iso hisoN).mp hK₀
        let G'' := G'.deleteEdges {s(w₁, w₂)}
        have hle'' : G'' ≤ H := le_trans (SimpleGraph.deleteEdges_le _) hle
        have hm'' : (S.offDiag.filter (fun p => G''.Adj p.1 p.2)).card < m := by
          rw [← hm]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(w₁, w₂), Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hw₁, hw₂, hne12⟩, hadj⟩, ?_⟩
            simp [G'', SimpleGraph.deleteEdges_adj]
          · intro p hp
            have hp' := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr ⟨hp'.1, SimpleGraph.deleteEdges_le _ hp'.2⟩
        have hK'' : IContractible (KGraph H S G'') :=
          ih_m _ hm'' S G'' hle'' (congrArg Finset.card (by ext p; simp))
        have hisoDel : KGraph H S G'' ≃g
            (KGraph H S G').deleteEdges {s(.inl ⟨w₁, hw₁⟩, .inl ⟨w₂, hw₂⟩)} :=
          { toEquiv := Equiv.refl _
            map_rel_iff' := by
              rintro (u₁ | τ₁) (u₂ | τ₂)
              · simp only [Equiv.refl_apply, SimpleGraph.deleteEdges_adj, KGraph, G'',
                  Set.mem_singleton_iff, Sym2.eq_iff]
                constructor
                · rintro ⟨h, hne⟩
                  refine ⟨h, ?_⟩
                  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                  · exact hne (Or.inl ⟨congrArg Sum.inl (Subtype.ext h1), congrArg Sum.inl (Subtype.ext h2)⟩)
                  · exact hne (Or.inr ⟨congrArg Sum.inl (Subtype.ext h1), congrArg Sum.inl (Subtype.ext h2)⟩)
                · rintro ⟨h, hne⟩
                  refine ⟨h, ?_⟩
                  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                  · exact hne (Or.inl ⟨by injection h1 with h1'; exact congrArg Subtype.val h1',
                      by injection h2 with h2'; exact congrArg Subtype.val h2'⟩)
                  · exact hne (Or.inr ⟨by injection h1 with h1'; exact congrArg Subtype.val h1',
                      by injection h2 with h2'; exact congrArg Subtype.val h2'⟩)
              · simp [SimpleGraph.deleteEdges_adj, KGraph]
              · simp [SimpleGraph.deleteEdges_adj, KGraph]
              · simp [SimpleGraph.deleteEdges_adj, KGraph] }
        exact IContractible.addEdge (v := .inl ⟨w₁, hw₁⟩) (w := .inl ⟨w₂, hw₂⟩) hadj hN
          ((icontractible_iff_of_iso hisoDel).mp hK'')

private lemma icontractible_KGraph {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) (G' : SimpleGraph V) (hle : G' ≤ H) :
    IContractible (KGraph H S G') :=
  icontractible_KGraph_aux (Fintype.card V) H rfl
    (S.offDiag.filter (fun p => G'.Adj p.1 p.2)).card S G' hle rfl

private def MidGraph {V : Type} [Fintype V] (H G' : SimpleGraph V) :
    SimpleGraph {s : Finset V // s ∈ (cliqueComplex H).faces} where
  Adj s t := (s.1 ⊂ t.1 ∨ t.1 ⊂ s.1) ∨
    (∃ u v : V, s.1 = {u} ∧ t.1 = {v} ∧ G'.Adj u v)
  symm := ⟨by
    intro s t h
    rcases h with (h | h) | ⟨u, v, hs, ht, huv⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨v, u, ht, hs, huv.symm⟩⟩
  loopless := ⟨by
    intro s h
    rcases h with (h | h) | ⟨u, v, hs, ht, huv⟩
    · exact ssubset_irrefl s.1 h
    · exact ssubset_irrefl s.1 h
    · have : u = v := Finset.singleton_injective (hs.symm.trans ht)
      exact G'.loopless.irrefl u (this ▸ huv)⟩

private lemma icontractible_midGraph_iff_aux {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) :
    ∀ m : ℕ, ∀ G' : SimpleGraph V, G' ≤ H →
      ((Finset.univ : Finset V).offDiag.filter (fun p => G'.Adj p.1 p.2)).card = m →
      (IContractible (MidGraph H G') ↔ IContractible (compGraph (cliqueComplex H).faces)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G' hle hm
    by_cases hno : ∀ u v : V, ¬ G'.Adj u v
    · have hiso : MidGraph H G' ≃g compGraph (cliqueComplex H).faces :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := by
            intro s t
            simp only [Equiv.refl_apply, compGraph, MidGraph]
            constructor
            · exact Or.inl
            · rintro (h | ⟨u, v, _, _, huv⟩)
              · exact h
              · exact False.elim (hno u v huv) }
      exact icontractible_iff_of_iso hiso
    · push Not at hno
      obtain ⟨w₁, w₂, hadj⟩ := hno
      have hne12 : w₁ ≠ w₂ := G'.ne_of_adj hadj
      have hadjH : H.Adj w₁ w₂ := hle hadj
      have hw₁_mem : ({w₁} : Finset V) ∈ (cliqueComplex H).faces :=
        mem_cliqueComplex.mpr ⟨Finset.singleton_nonempty w₁, by simp⟩
      have hw₂_mem : ({w₂} : Finset V) ∈ (cliqueComplex H).faces :=
        mem_cliqueComplex.mpr ⟨Finset.singleton_nonempty w₂, by simp⟩
      let s₁ : {s : Finset V // s ∈ (cliqueComplex H).faces} := ⟨{w₁}, hw₁_mem⟩
      let s₂ : {s : Finset V // s ∈ (cliqueComplex H).faces} := ⟨{w₂}, hw₂_mem⟩
      have hadjMid : (MidGraph H G').Adj s₁ s₂ := Or.inr ⟨w₁, w₂, rfl, rfl, hadj⟩
      let W₀ := ↑(H.neighborSet w₁ ∩ H.neighborSet w₂)
      let H₀ : SimpleGraph W₀ := H.induce (H.neighborSet w₁ ∩ H.neighborSet w₂)
      let G₀' : SimpleGraph W₀ := G'.induce (H.neighborSet w₁ ∩ H.neighborSet w₂)
      let S₀ : Finset W₀ :=
        Finset.univ.filter (fun u : W₀ => G'.Adj w₁ u.1 ∧ G'.Adj w₂ u.1)
      have hK₀ : IContractible (KGraph H₀ S₀ G₀') :=
        icontractible_KGraph H₀ S₀ G₀' (fun _ _ h => hle h)
      have hisoN : KGraph H₀ S₀ G₀' ≃g
          (MidGraph H G').induce ((MidGraph H G').neighborSet s₁ ∩ (MidGraph H G').neighborSet s₂) :=
        { toFun := fun x => match x with
            | .inl u =>
              have hu := (Finset.mem_filter.mp u.2).2
              ⟨⟨{u.1.1}, mem_cliqueComplex.mpr ⟨Finset.singleton_nonempty _, by simp⟩⟩,
               ⟨Or.inr ⟨w₁, u.1.1, rfl, rfl, hu.1⟩, Or.inr ⟨w₂, u.1.1, rfl, rfl, hu.2⟩⟩⟩
            | .inr σ =>
              have hτ_mem : liftPair σ.1 ∈ (cliqueComplex H).faces :=
                mem_cliqueComplex.mpr ⟨Finset.insert_nonempty _ _, liftPair_isClique hadjH σ.2⟩
              have h1_ssub : ({w₁} : Finset V) ⊂ liftPair σ.1 := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self w₁ _), ?_⟩
                intro heq
                have := liftPair_card_ge_two hne12 σ.1
                rw [← heq, Finset.card_singleton] at this
                omega
              have h2_ssub : ({w₂} : Finset V) ⊂ liftPair σ.1 := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.singleton_subset_iff.mpr
                  (Finset.mem_insert_of_mem (Finset.mem_insert_self w₂ _)), ?_⟩
                intro heq
                have := liftPair_card_ge_two hne12 σ.1
                rw [← heq, Finset.card_singleton] at this
                omega
              ⟨⟨liftPair σ.1, hτ_mem⟩, ⟨Or.inl (Or.inl h1_ssub), Or.inl (Or.inl h2_ssub)⟩⟩
          invFun := fun x =>
            if hcard1 : x.1.1.card = 1 then
              let u := (Finset.card_eq_one.mp hcard1).choose
              have hu_eq : x.1.1 = {u} := (Finset.card_eq_one.mp hcard1).choose_spec
              have hu1 : G'.Adj w₁ u := by
                rcases x.2.1 with (h1 | h1) | ⟨a, b, ha, hb, hab⟩
                · exfalso; have := Finset.card_lt_card h1; rw [hu_eq] at this; simp [s₁] at this
                · exfalso; have := Finset.card_lt_card h1; rw [hu_eq] at this; simp [s₁] at this
                · exact (Finset.singleton_injective ha) ▸
                    (Finset.singleton_injective (hu_eq.symm.trans hb)) ▸ hab
              have hu2 : G'.Adj w₂ u := by
                rcases x.2.2 with (h2 | h2) | ⟨a, b, ha, hb, hab⟩
                · exfalso; have := Finset.card_lt_card h2; rw [hu_eq] at this; simp [s₂] at this
                · exfalso; have := Finset.card_lt_card h2; rw [hu_eq] at this; simp [s₂] at this
                · exact (Finset.singleton_injective ha) ▸
                    (Finset.singleton_injective (hu_eq.symm.trans hb)) ▸ hab
              .inl ⟨⟨u, ⟨hle hu1, hle hu2⟩⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hu1, hu2⟩⟩⟩
            else
              let σ : Finset W₀ := Finset.univ.filter (fun u : W₀ => u.1 ∈ x.1.1)
              have hσ_cl : H₀.IsClique (σ : Set W₀) := by
                intro a ha b hb hab
                have ha' : a.1 ∈ x.1.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                have hb' : b.1 ∈ x.1.1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
                exact (mem_cliqueComplex.mp x.1.2).2 ha' hb' (fun h => hab (Subtype.ext h))
              .inr ⟨σ, hσ_cl⟩
          left_inv := by
            rintro (u | σ)
            · simp only [Finset.card_singleton, ↓reduceDIte]
              apply congrArg Sum.inl
              apply Subtype.ext
              apply Subtype.ext
              have h := (Finset.card_eq_one.mp (Finset.card_singleton u.1.1)).choose_spec
              exact (Finset.singleton_injective h).symm
            · have hcard_gt : (liftPair σ.1).card ≠ 1 := by
                have := liftPair_card_ge_two hne12 σ.1; omega
              simp only [hcard_gt, ↓reduceDIte]
              apply congrArg Sum.inr
              apply Subtype.ext
              ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact mem_liftPair_iff σ.1 a
          right_inv := by
            intro x
            by_cases hcard1 : x.1.1.card = 1
            · simp only [hcard1, ↓reduceDIte]
              apply Subtype.ext
              apply Subtype.ext
              exact ((Finset.card_eq_one.mp hcard1).choose_spec).symm
            · simp only [hcard1, ↓reduceDIte]
              have hw1_in : w₁ ∈ x.1.1 := by
                rcases x.2.1 with (h1 | h1) | ⟨_, _, _, hb, _⟩
                · exact Finset.singleton_subset_iff.mp h1.1
                · exfalso
                  have hlt := Finset.card_lt_card h1
                  have hpos := Finset.card_pos.mpr (mem_cliqueComplex.mp x.1.2).1
                  simp only [s₁, Finset.card_singleton] at hlt
                  omega
                · exfalso; exact hcard1 (by rw [hb, Finset.card_singleton])
              have hw2_in : w₂ ∈ x.1.1 := by
                rcases x.2.2 with (h2 | h2) | ⟨_, _, _, hb, _⟩
                · exact Finset.singleton_subset_iff.mp h2.1
                · exfalso
                  have hlt := Finset.card_lt_card h2
                  have hpos := Finset.card_pos.mpr (mem_cliqueComplex.mp x.1.2).1
                  simp only [s₂, Finset.card_singleton] at hlt
                  omega
                · exfalso; exact hcard1 (by rw [hb, Finset.card_singleton])
              apply Subtype.ext
              apply Subtype.ext
              ext z
              simp only [liftPair, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
                Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
              constructor
              · rintro (rfl | rfl | ⟨b, hb, rfl⟩)
                · exact hw1_in
                · exact hw2_in
                · exact hb
              · intro hz
                by_cases hz1 : z = w₁
                · exact Or.inl hz1
                · by_cases hz2 : z = w₂
                  · exact Or.inr (Or.inl hz2)
                  · have hcl := (mem_cliqueComplex.mp x.1.2).2
                    exact Or.inr (Or.inr ⟨⟨z, ⟨hcl hw1_in hz (Ne.symm hz1),
                      hcl hw2_in hz (Ne.symm hz2)⟩⟩, hz, rfl⟩)
          map_rel_iff' := by
            rintro (u₁ | σ₁) (u₂ | σ₂)
            · change ((({u₁.1.1} : Finset V) ⊂ {u₂.1.1} ∨ ({u₂.1.1} : Finset V) ⊂ {u₁.1.1}) ∨
                ∃ a b, ({u₁.1.1} : Finset V) = {a} ∧ ({u₂.1.1} : Finset V) = {b} ∧ G'.Adj a b) ↔
                G'.Adj u₁.1.1 u₂.1.1
              constructor
              · rintro ((h | h) | ⟨a, b, ha, hb, hab⟩)
                · exfalso; have hlt := Finset.card_lt_card h; simp at hlt
                · exfalso; have hlt := Finset.card_lt_card h; simp at hlt
                · rw [Finset.singleton_injective ha, Finset.singleton_injective hb]; exact hab
              · intro h; exact Or.inr ⟨u₁.1.1, u₂.1.1, rfl, rfl, h⟩
            · have hgt := liftPair_card_ge_two hne12 σ₂.1
              change ((({u₁.1.1} : Finset V) ⊂ liftPair σ₂.1 ∨ liftPair σ₂.1 ⊂ {u₁.1.1}) ∨
                ∃ a b, ({u₁.1.1} : Finset V) = {a} ∧ liftPair σ₂.1 = {b} ∧ G'.Adj a b) ↔
                u₁.1 ∈ σ₂.1
              constructor
              · rintro ((h | h) | ⟨_, _, _, hb, _⟩)
                · exact (mem_liftPair_iff σ₂.1 u₁.1).mp (Finset.singleton_subset_iff.mp h.1)
                · exfalso; have hlt := Finset.card_lt_card h; rw [Finset.card_singleton] at hlt; omega
                · exfalso; rw [hb, Finset.card_singleton] at hgt; omega
              · intro hu
                left; left
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.singleton_subset_iff.mpr ((mem_liftPair_iff σ₂.1 u₁.1).mpr hu), ?_⟩
                intro heq; rw [← heq, Finset.card_singleton] at hgt; omega
            · have hgt := liftPair_card_ge_two hne12 σ₁.1
              change ((liftPair σ₁.1 ⊂ {u₂.1.1} ∨ ({u₂.1.1} : Finset V) ⊂ liftPair σ₁.1) ∨
                ∃ a b, liftPair σ₁.1 = {a} ∧ ({u₂.1.1} : Finset V) = {b} ∧ G'.Adj a b) ↔
                u₂.1 ∈ σ₁.1
              constructor
              · rintro ((h | h) | ⟨_, _, ha, _, _⟩)
                · exfalso; have hlt := Finset.card_lt_card h; rw [Finset.card_singleton] at hlt; omega
                · exact (mem_liftPair_iff σ₁.1 u₂.1).mp (Finset.singleton_subset_iff.mp h.1)
                · exfalso; rw [ha, Finset.card_singleton] at hgt; omega
              · intro hu
                left; right
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.singleton_subset_iff.mpr ((mem_liftPair_iff σ₁.1 u₂.1).mpr hu), ?_⟩
                intro heq; rw [← heq, Finset.card_singleton] at hgt; omega
            · have hgt1 := liftPair_card_ge_two hne12 σ₁.1
              change ((liftPair σ₁.1 ⊂ liftPair σ₂.1 ∨ liftPair σ₂.1 ⊂ liftPair σ₁.1) ∨
                ∃ a b, liftPair σ₁.1 = {a} ∧ liftPair σ₂.1 = {b} ∧ G'.Adj a b) ↔
                (σ₁.1 ⊂ σ₂.1 ∨ σ₂.1 ⊂ σ₁.1)
              constructor
              · rintro ((h | h) | ⟨_, _, ha, _, _⟩)
                · exact Or.inl ((liftPair_ssubset_iff σ₁.1 σ₂.1).mp h)
                · exact Or.inr ((liftPair_ssubset_iff σ₂.1 σ₁.1).mp h)
                · exfalso; rw [ha, Finset.card_singleton] at hgt1; omega
              · rintro (h | h)
                · exact Or.inl (Or.inl ((liftPair_ssubset_iff σ₁.1 σ₂.1).mpr h))
                · exact Or.inl (Or.inr ((liftPair_ssubset_iff σ₂.1 σ₁.1).mpr h)) }
      have hN : IContractible ((MidGraph H G').induce
          ((MidGraph H G').neighborSet s₁ ∩ (MidGraph H G').neighborSet s₂)) :=
        (icontractible_iff_of_iso hisoN).mp hK₀
      rw [icontractible_iff_deleteEdge hadjMid hN]
      let G'' := G'.deleteEdges {s(w₁, w₂)}
      have hisoDel : (MidGraph H G').deleteEdges {s(s₁, s₂)} ≃g MidGraph H G'' :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := by
            intro a b
            simp only [Equiv.refl_apply, SimpleGraph.deleteEdges_adj, MidGraph, G'',
              Set.mem_singleton_iff, Sym2.eq_iff]
            constructor
            · rintro ((h | h) | ⟨u, v, ha, hb, huv, hne⟩)
              · refine ⟨Or.inl (Or.inl h), ?_⟩
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
                · have := Finset.card_lt_card h; simp [s₁, s₂] at this
              · refine ⟨Or.inl (Or.inr h), ?_⟩
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
                · have := Finset.card_lt_card h; simp [s₁, s₂] at this
              · refine ⟨Or.inr ⟨u, v, ha, hb, huv⟩, ?_⟩
                rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact hne (Or.inl ⟨Finset.singleton_injective (ha.symm.trans (congrArg Subtype.val h1)),
                    Finset.singleton_injective (hb.symm.trans (congrArg Subtype.val h2))⟩)
                · exact hne (Or.inr ⟨Finset.singleton_injective (ha.symm.trans (congrArg Subtype.val h1)),
                    Finset.singleton_injective (hb.symm.trans (congrArg Subtype.val h2))⟩)
            · rintro ⟨(h | h) | ⟨u, v, ha, hb, huv⟩, hne⟩
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · refine Or.inr ⟨u, v, ha, hb, huv, ?_⟩
                rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                · exact hne (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
                · exact hne (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩) }
      rw [icontractible_iff_of_iso hisoDel]
      have hm'' : ((Finset.univ : Finset V).offDiag.filter (fun p => G''.Adj p.1 p.2)).card < m := by
        rw [← hm]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(w₁, w₂), Finset.mem_filter.mpr
            ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne12⟩, hadj⟩, ?_⟩
          simp [G'', SimpleGraph.deleteEdges_adj]
        · intro p hp
          have hp' := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hp'.1, SimpleGraph.deleteEdges_le _ hp'.2⟩
      exact ih _ hm'' G'' (le_trans (SimpleGraph.deleteEdges_le _) hle)
        (congrArg Finset.card (by ext p; simp))

private lemma icontractible_of_midGraph_full_aux {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) :
    ∀ k : ℕ, ∀ F : Finset {s : Finset V // s ∈ (cliqueComplex H).faces},
      (F.filter (fun s => 2 ≤ s.1.card)).card = k →
      (∀ v : V, ∃ s ∈ F, s.1 = {v}) →
      (∀ s ∈ F, 2 ≤ s.1.card → ∀ t : {s : Finset V // s ∈ (cliqueComplex H).faces},
        s.1 ⊂ t.1 → t ∈ F) →
      IContractible ((MidGraph H H).induce (F : Set _)) →
      IContractible H := by
  intro k
  induction k with
  | zero =>
    intro F hk hsing _ hI
    have hall1 : ∀ s ∈ F, s.1.card = 1 := by
      intro s hs
      have hne := (mem_cliqueComplex.mp s.2).1
      have hpos : 1 ≤ s.1.card := Finset.card_pos.mpr hne
      by_contra hne1
      have hge2 : 2 ≤ s.1.card := by omega
      have hmem : s ∈ F.filter (fun s => 2 ≤ s.1.card) := Finset.mem_filter.mpr ⟨hs, hge2⟩
      have := Finset.card_pos.mpr ⟨s, hmem⟩
      omega
    have hiso : (MidGraph H H).induce (F : Set _) ≃g H :=
      { toFun := fun s => (Finset.card_eq_one.mp (hall1 s.1 s.2)).choose
        invFun := fun v => ⟨(hsing v).choose, (hsing v).choose_spec.1⟩
        left_inv := fun s => by
          apply Subtype.ext
          apply Subtype.ext
          have h1 := (Finset.card_eq_one.mp (hall1 s.1 s.2)).choose_spec
          have h2 := (hsing ((Finset.card_eq_one.mp (hall1 s.1 s.2)).choose)).choose_spec.2
          exact h2.trans h1.symm
        right_inv := fun v => by
          have h1 := (Finset.card_eq_one.mp (hall1 (hsing v).choose (hsing v).choose_spec.1)).choose_spec
          have h2 := (hsing v).choose_spec.2
          exact Finset.singleton_injective (h1.symm.trans h2)
        map_rel_iff' := by
          intro a b
          have ha := (Finset.card_eq_one.mp (hall1 a.1 a.2)).choose_spec
          have hb := (Finset.card_eq_one.mp (hall1 b.1 b.2)).choose_spec
          simp only [SimpleGraph.induce_adj, MidGraph, Equiv.coe_fn_mk]
          constructor
          · intro hab
            exact Or.inr ⟨_, _, ha, hb, hab⟩
          · rintro ((h | h) | ⟨u, v, hau, hbv, huv⟩)
            · exfalso; have := Finset.card_lt_card h; rw [ha, hb] at this; simp at this
            · exfalso; have := Finset.card_lt_card h; rw [ha, hb] at this; simp at this
            · have hu := Finset.singleton_injective (ha.symm.trans hau)
              have hv := Finset.singleton_injective (hb.symm.trans hbv)
              rw [hu, hv]; exact huv }
    exact (icontractible_iff_of_iso hiso).mp hI
  | succ k ih =>
    intro F hk hsing hup hI
    classical
    have hfilt_ne : (F.filter (fun s => 2 ≤ s.1.card)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨σ, hσ_filt, hσ_min⟩ :=
      Finset.exists_min_image (F.filter (fun s => 2 ≤ s.1.card)) (fun s => s.1.card) hfilt_ne
    have hσ_mem : σ ∈ F := (Finset.mem_filter.mp hσ_filt).1
    have hσ_ge2 : 2 ≤ σ.1.card := (Finset.mem_filter.mp hσ_filt).2
    obtain ⟨v₀, hv₀⟩ := (mem_cliqueComplex.mp σ.2).1
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hsing v₀
    have hs₀_ssub : s₀.1 ⊂ σ.1 := by
      rw [hs₀_eq, Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.singleton_subset_iff.mpr hv₀, ?_⟩
      intro heq
      rw [← heq, Finset.card_singleton] at hσ_ge2
      omega
    have hN : IContractible (((MidGraph H H).induce (F : Set _)).induce
        (((MidGraph H H).induce (F : Set _)).neighborSet ⟨σ, hσ_mem⟩)) := by
      refine icontractible_of_cone _ ⟨⟨s₀, hs₀_mem⟩, Or.inl (Or.inr hs₀_ssub)⟩ ?_
      intro τ hτne
      rcases τ.2 with (hgt | hlt) | ⟨_, _, ha, _, _⟩
      · left; left
        exact hs₀_ssub.trans hgt
      · have hτ_card1 : τ.1.1.1.card = 1 := by
          have hpos : 1 ≤ τ.1.1.1.card := Finset.card_pos.mpr (mem_cliqueComplex.mp τ.1.1.2).1
          by_contra hne1
          have hge2 : 2 ≤ τ.1.1.1.card := by omega
          have hτ_filt : τ.1.1 ∈ F.filter (fun s => 2 ≤ s.1.card) :=
            Finset.mem_filter.mpr ⟨τ.1.2, hge2⟩
          have hle := hσ_min τ.1.1 hτ_filt
          have hltc := Finset.card_lt_card hlt
          dsimp only [Function.Embedding.subtype_apply] at hltc
          omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hτ_card1
        have huσ : u ∈ σ.1 := Finset.singleton_subset_iff.mp (hu ▸ hlt.1)
        have huv₀ : v₀ ≠ u := by
          intro h
          apply hτne
          apply Subtype.ext
          apply Subtype.ext
          apply Subtype.ext
          rw [hu, hs₀_eq, h]
        right
        exact ⟨v₀, u, hs₀_eq, hu, (mem_cliqueComplex.mp σ.2).2 hv₀ huσ huv₀⟩
      · exfalso
        dsimp only [Function.Embedding.subtype_apply] at ha
        rw [ha, Finset.card_singleton] at hσ_ge2
        omega
    have hI_del := IContractible.deleteVertex ⟨σ, hσ_mem⟩ hN hI
    have hiso : ((MidGraph H H).induce (F : Set _)).induce {x | x ≠ ⟨σ, hσ_mem⟩} ≃g
        (MidGraph H H).induce ((F.erase σ : Finset _) : Set _) :=
      { toFun := fun x => ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun h => x.2 (Subtype.ext h), x.1.2⟩)⟩
        invFun := fun x =>
          have hx := Finset.mem_erase.mp (Finset.mem_coe.mp x.2)
          ⟨⟨x.1, hx.2⟩, fun h => hx.1 (congrArg Subtype.val h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := by intro _ _; rfl }
    refine ih (F.erase σ) ?_ ?_ ?_ ((icontractible_iff_of_iso hiso).mp hI_del)
    · have hfeq : (F.erase σ).filter (fun s => 2 ≤ s.1.card) =
          (F.filter (fun s => 2 ≤ s.1.card)).erase σ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_erase]
        tauto
      rw [hfeq, Finset.card_erase_of_mem hσ_filt, hk]
      simp
    · intro v
      obtain ⟨s, hsF, hseq⟩ := hsing v
      refine ⟨s, Finset.mem_erase.mpr ⟨?_, hsF⟩, hseq⟩
      intro h
      rw [← h, hseq, Finset.card_singleton] at hσ_ge2
      omega
    · intro s hsF hsge2 t hst
      have hsF' := Finset.mem_of_mem_erase hsF
      have htF := hup s hsF' hsge2 t hst
      refine Finset.mem_erase.mpr ⟨?_, htF⟩
      intro htσ
      rw [htσ] at hst
      have hle := hσ_min s (Finset.mem_filter.mpr ⟨hsF', hsge2⟩)
      have hltc := Finset.card_lt_card hst
      omega

private theorem icontractible_of_compGraph {W : Type} [Fintype W] (H : SimpleGraph W)
    (hsd : IContractible (compGraph (cliqueComplex H).faces)) : IContractible H := by
  classical
  have hmid : IContractible (MidGraph H H) :=
    (icontractible_midGraph_iff_aux H _ H le_rfl rfl).mpr hsd
  let U : Finset {s : Finset W // s ∈ (cliqueComplex H).faces} := Finset.univ
  have hisoUniv : MidGraph H H ≃g (MidGraph H H).induce (U : Set _) :=
    { toFun := fun x => ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intro _ _; rfl }
  refine icontractible_of_midGraph_full_aux H _ U rfl ?_ ?_
    ((icontractible_iff_of_iso hisoUniv).mp hmid)
  · intro v
    exact ⟨⟨{v}, mem_cliqueComplex.mpr ⟨Finset.singleton_nonempty v, by simp⟩⟩,
      Finset.mem_univ _, rfl⟩
  · intro _ _ _ t _
    exact Finset.mem_univ t

end

private def Claim1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    Nonempty (graphHomology G 0 ≅ ModuleCat.of ℤ ℤ) →
    SimplyConnectedSpace ↥(cliqueRealization (suspension G))

private def Claim2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
    Nonempty (graphHomology G 0 ≅ ModuleCat.of ℤ ℤ) →
    (∀ n : ℕ, 0 < n → IsZero (graphHomology G n)) →
    ∀ n : ℕ, 0 < n → IsZero (graphHomology (suspension G) n)

private def Claim3 : Prop :=
  ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
    SimplyConnectedSpace ↥(cliqueRealization H) →
    (∀ n : ℕ, 0 < n → IsZero (graphHomology H n)) →
    ContractibleSpace ↥(cliqueRealization H)

private def Claim4 : Prop :=
  ∀ {W : Type} [Fintype W] (H : SimpleGraph W),
    ContractibleSpace ↥(cliqueRealization H) →
    ∃ F : Finset (Finset W),
      (∀ s : Finset W, s ∈ F ↔ s.Nonempty ∧ H.IsClique (s : Set W)) ∧
      ∀ (P : ∀ {V : Type}, Finset (Finset V) → Prop),
        (∀ {V : Type} (v : V), P ({{v}} : Finset (Finset V))) →
        (∀ {V U : Type} {A : Finset (Finset V)} {B : Finset (Finset U)}
          (e : {s : Finset V // s ∈ A} ≃ {t : Finset U // t ∈ B}),
          (∀ s₁ s₂, s₁.1 ⊆ s₂.1 ↔ (e s₁).1 ⊆ (e s₂).1) → P A → P B) →
        (∀ {V : Type} {A B : Finset (Finset V)} (σ τ : Finset V),
          (∀ s ∈ A, s.Nonempty) →
          (∀ s ∈ A, ∀ t : Finset V, t.Nonempty → t ⊆ s → t ∈ A) →
          σ ∈ A → τ ∈ A → τ ⊂ σ → σ.card = τ.card + 1 →
          (∀ ρ ∈ A, ¬ (σ ⊂ ρ)) →
          (∀ ρ ∈ A, τ ⊂ ρ → ρ = σ) →
          (∀ ρ : Finset V, ρ ∈ B ↔ ρ ∈ A ∧ ρ ≠ σ ∧ ρ ≠ τ) →
          (P A ↔ P B)) →
        P F

private theorem assemble : Claim1 → Claim2 → Claim3 → Claim4 → type_of% @OMA.S_mo_361723.main := by
  intro h1 h2 h3 h4 V _ G h0 hpos
  have hsc : SimplyConnectedSpace ↥(cliqueRealization (suspension G)) := h1 G h0
  have hacyc : ∀ n : ℕ, 0 < n → IsZero (graphHomology (suspension G) n) := h2 G h0 hpos
  have hcontr : ContractibleSpace ↥(cliqueRealization (suspension G)) := h3 (suspension G) hsc hacyc
  obtain ⟨F, hF_mem, hF_simp⟩ := h4 (suspension G) hcontr
  have hF_eq : F = (cliqueComplex (suspension G)).faces := by
    ext s
    rw [hF_mem, mem_cliqueComplex]
  subst hF_eq
  let P : ∀ {U : Type}, Finset (Finset U) → Prop := fun {U} A =>
    IContractible (compGraph A)
  have hP : P (cliqueComplex (suspension G)).faces := by
    refine hF_simp P ?_ ?_ ?_
    · intro U v
      have hmem : ({v} : Finset U) ∈ ({{v}} : Finset (Finset U)) := Finset.mem_singleton_self _
      refine IContractible.point (compGraph ({{v}} : Finset (Finset U))) ⟨{v}, hmem⟩ ?_
      intro w
      exact Subtype.ext (Finset.mem_singleton.mp w.2)
    · intro U U' A B e he hPA
      have hiso : compGraph A ≃g compGraph B :=
        { toEquiv := e
          map_rel_iff' := by
            intro s₁ s₂
            have hss : ∀ a b, a.1 ⊂ b.1 ↔ (e a).1 ⊂ (e b).1 := by
              intro a b
              rw [Finset.ssubset_iff_subset_ne, Finset.ssubset_iff_subset_ne]
              constructor
              · rintro ⟨hsub, hne⟩
                refine ⟨(he a b).mp hsub, ?_⟩
                intro heq
                exact hne (congrArg Subtype.val (e.injective (Subtype.ext heq)))
              · rintro ⟨hsub, hne⟩
                refine ⟨(he a b).mpr hsub, ?_⟩
                intro heq
                exact hne (congrArg (fun x => (e x).1) (Subtype.ext heq))
            dsimp only [compGraph]
            exact or_congr (hss s₁ s₂).symm (hss s₂ s₁).symm }
      exact IContractible.relabel hiso hPA
    · intro U A B σ τ hneA hdcA hσ hτ hτσ hcard hmax hfree hB
      have hneB : ∀ s ∈ B, s.Nonempty := fun s hs => hneA s ((hB s).mp hs).1
      have hdcB : ∀ s ∈ B, ∀ t : Finset U, t.Nonempty → t ⊆ s → t ∈ B := by
        intro s hs t ht hts
        have hs' := (hB s).mp hs
        refine (hB t).mpr ⟨hdcA s hs'.1 t ht hts, ?_, ?_⟩
        · intro h
          subst h
          rcases eq_or_ssubset_of_subset hts with rfl | hss
          · exact hs'.2.1 rfl
          · exact hmax s hs'.1 hss
        · intro h
          subst h
          rcases eq_or_ssubset_of_subset hts with rfl | hss
          · exact hs'.2.2 rfl
          · exact hs'.2.1 (hfree s hs'.1 hss)
      have hcol : IsElemCollapse ⟨A, hneA, hdcA⟩ ⟨B, hneB, hdcB⟩ :=
        ⟨σ, τ, hσ, hτ, hτσ, hcard, hmax, hfree, hB⟩
      exact icontractible_compGraph_iff_of_collapse hcol
  exact icontractible_of_compGraph (suspension G) hP

end Suspension361723.Graph
end

section
open CategoryTheory AlgebraicTopology OMA.S_mo_361723 Finset Sum Matrix Function

namespace Suspension361723.MatrixSteps

open Classical

private def IsElemColOp {r : ℕ} (E : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  (∃ j k : Fin r, j ≠ k ∧ ∃ s : Bool, E = transvection j k (if s then 1 else -1)) ∨
  ∃ j : Fin r, E = diagonal (update 1 j (-1))

private def ColStep {r : ℕ} (A B : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ E, IsElemColOp E ∧ B = A * E

private abbrev ColEquiv {r : ℕ} : Matrix (Fin r) (Fin r) ℤ → Matrix (Fin r) (Fin r) ℤ → Prop :=
  Relation.ReflTransGen ColStep

private lemma colStep_transvection_pm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    {j k : Fin r} (hjk : j ≠ k) (s : Bool) :
    ColStep A (A * transvection j k (if s then 1 else -1)) :=
  ⟨_, Or.inl ⟨j, k, hjk, s, rfl⟩, rfl⟩

private lemma colStep_negCol {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (j : Fin r) :
    ColStep A (A * diagonal (update 1 j (-1))) :=
  ⟨_, Or.inr ⟨j, rfl⟩, rfl⟩

private lemma isUnit_det_of_isElemColOp {r : ℕ} {E : Matrix (Fin r) (Fin r) ℤ}
    (hE : IsElemColOp E) : IsUnit E.det := by
  rcases hE with ⟨j, k, hjk, s, rfl⟩ | ⟨j, rfl⟩
  · rw [det_transvection_of_ne _ _ hjk]
    exact isUnit_one
  · rw [det_diagonal]
    have hprod : ∏ i : Fin r, update (1 : Fin r → ℤ) j (-1) i = -1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      rw [update_self]
      have hrest : ∏ i ∈ Finset.univ.erase j, update (1 : Fin r → ℤ) j (-1) i = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        rw [update_of_ne (Finset.ne_of_mem_erase hi)]
        rfl
      rw [hrest, mul_one]
    rw [hprod]
    exact isUnit_one.neg

private lemma isUnit_det_of_colStep {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℤ}
    (h : ColStep A B) (hA : IsUnit A.det) : IsUnit B.det := by
  rcases h with ⟨E, hE, rfl⟩
  rw [det_mul]
  exact hA.mul (isUnit_det_of_isElemColOp hE)

private lemma isUnit_det_of_colEquiv {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℤ}
    (h : ColEquiv A B) (hA : IsUnit A.det) : IsUnit B.det := by
  induction h with
  | refl => exact hA
  | tail _ hstep ih => exact isUnit_det_of_colStep hstep ih

private lemma transvection_add_mul {r : ℕ} {j k : Fin r} (hjk : j ≠ k) (a b : ℤ) :
    transvection j k a * transvection j k b = transvection j k (a + b) := by
  have hmul : Matrix.single j k a * Matrix.single j k b = 0 := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hxk : k = x
    · subst hxk; simp [hjk]
    · simp [hxk]
  simp only [transvection, add_mul, mul_add, one_mul, mul_one, hmul, add_zero, add_assoc]
  ext p q
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> ring

private lemma colEquiv_transvection {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    {j k : Fin r} (hjk : j ≠ k) (c : ℤ) :
    ColEquiv A (A * transvection j k c) := by
  have hnat : ∀ n : ℕ, ColEquiv A (A * transvection j k (n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, transvection_zero, mul_one]
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      have hstep : ColStep (A * transvection j k (n : ℤ))
          (A * transvection j k (n : ℤ) * transvection j k 1) :=
        colStep_transvection_pm _ hjk true
      rw [Matrix.mul_assoc, transvection_add_mul hjk] at hstep
      exact ih.tail (by simpa [Nat.cast_succ] using hstep)
  have hneg : ∀ n : ℕ, ColEquiv A (A * transvection j k (-(n : ℤ))) := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, transvection_zero, mul_one]
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      have hstep : ColStep (A * transvection j k (-(n : ℤ)))
          (A * transvection j k (-(n : ℤ)) * transvection j k (-1)) :=
        colStep_transvection_pm _ hjk false
      rw [Matrix.mul_assoc, transvection_add_mul hjk] at hstep
      have heq : -(n : ℤ) + -1 = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq] at hstep
      exact ih.tail hstep
  rcases Int.eq_nat_or_neg c with ⟨n, rfl | rfl⟩
  · exact hnat n
  · exact hneg n

private lemma mul_transvection_apply {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    {j k : Fin r} (_hjk : j ≠ k) (c : ℤ) (a b : Fin r) :
    (A * transvection j k c) a b = if b = k then A a k + c * A a j else A a b := by
  rw [transvection, Matrix.mul_add, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
  by_cases hbk : b = k
  · subst hbk
    rw [if_pos rfl, Finset.sum_eq_single j]
    · simp; ring
    · intro x _ hxj; simp [hxj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [if_neg hbk, Finset.sum_eq_zero]
    · ring
    · intro x _; simp [Ne.symm hbk]

private lemma mul_negCol_apply {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (j a b : Fin r) :
    (A * diagonal (update (1 : Fin r → ℤ) j (-1))) a b = if b = j then -A a j else A a b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · simp only [diagonal_apply_eq, Function.update_apply]
    split_ifs with hbj
    · subst hbj; ring
    · simp [Pi.one_apply]
  · intro x _ hxb
    rw [diagonal_apply_ne _ hxb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma colEquiv_swap {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    {j k : Fin r} (hjk : j ≠ k) :
    ColEquiv A (A.submatrix id (Equiv.swap j k)) := by
  let A1 := A * transvection j k 1
  let A2 := A1 * transvection k j (-1)
  let A3 := A2 * transvection j k 1
  let A4 := A3 * diagonal (update 1 j (-1))
  have h1 : ColStep A A1 := colStep_transvection_pm A hjk true
  have h2 : ColStep A1 A2 := colStep_transvection_pm A1 hjk.symm false
  have h3 : ColStep A2 A3 := colStep_transvection_pm A2 hjk true
  have h4 : ColStep A3 A4 := colStep_negCol A3 j
  have heq : A4 = A.submatrix id (Equiv.swap j k) := by
    ext a b
    dsimp only [A4, A3, A2, A1, submatrix_apply, id_eq]
    rw [mul_negCol_apply]
    by_cases hbj : b = j
    · subst hbj
      rw [if_pos rfl, Equiv.swap_apply_left]
      rw [mul_transvection_apply _ hjk, if_neg hjk]
      rw [mul_transvection_apply _ hjk.symm, if_pos rfl]
      rw [mul_transvection_apply _ hjk, if_neg hjk]
      rw [mul_transvection_apply _ hjk, if_pos rfl]
      ring
    · by_cases hbk : b = k
      · subst hbk
        rw [if_neg hjk.symm, Equiv.swap_apply_right]
        rw [mul_transvection_apply _ hjk, if_pos rfl]
        rw [mul_transvection_apply _ hjk.symm, if_neg hjk.symm]
        rw [mul_transvection_apply _ hjk.symm, if_pos rfl]
        rw [mul_transvection_apply _ hjk, if_pos rfl]
        rw [mul_transvection_apply _ hjk, if_neg hjk]
        ring
      · rw [if_neg hbj, Equiv.swap_apply_of_ne_of_ne hbj hbk]
        rw [mul_transvection_apply _ hjk, if_neg hbk]
        rw [mul_transvection_apply _ hjk.symm, if_neg hbj]
        rw [mul_transvection_apply _ hjk, if_neg hbk]
  rw [← heq]
  exact (((Relation.ReflTransGen.single h1).tail h2).tail h3).tail h4

private lemma reduce_row0_aux {r : ℕ} :
    ∀ n : ℕ, ∀ A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
      ∑ j : Fin (r + 1), (A 0 j).natAbs = n →
      ∃ B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
        ColEquiv A B ∧ ∀ j k : Fin (r + 1), B 0 j ≠ 0 → B 0 k ≠ 0 → j = k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hsum
    by_cases huniq : ∀ j k : Fin (r + 1), A 0 j ≠ 0 → A 0 k ≠ 0 → j = k
    · exact ⟨A, Relation.ReflTransGen.refl, huniq⟩
    · push Not at huniq
      obtain ⟨j, k, hj, hk, hjk⟩ := huniq
      have hex : ∃ p q : Fin (r + 1), p ≠ q ∧ A 0 p ≠ 0 ∧ A 0 q ≠ 0 ∧
          (A 0 p).natAbs ≤ (A 0 q).natAbs := by
        by_cases hle : (A 0 j).natAbs ≤ (A 0 k).natAbs
        · exact ⟨j, k, hjk, hj, hk, hle⟩
        · exact ⟨k, j, hjk.symm, hk, hj, Nat.le_of_not_le hle⟩
      obtain ⟨p, q, hpq, hp, hq, hle⟩ := hex
      have hsign : ∃ s : Bool, (A 0 q + (if s then 1 else -1) * A 0 p).natAbs < (A 0 q).natAbs := by
        by_cases hsame : (0 < A 0 q ∧ 0 < A 0 p) ∨ (A 0 q < 0 ∧ A 0 p < 0)
        · refine ⟨false, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
          omega
        · refine ⟨true, ?_⟩
          simp only [↓reduceIte, one_mul]
          omega
      obtain ⟨s, hlt⟩ := hsign
      let A' := A * transvection p q (if s then 1 else -1)
      have hstep : ColStep A A' := colStep_transvection_pm A hpq s
      have hsum' : ∑ i : Fin (r + 1), (A' 0 i).natAbs < n := by
        rw [← hsum]
        apply Finset.sum_lt_sum
        · intro i _
          dsimp only [A']
          rw [mul_transvection_apply _ hpq]
          by_cases hiq : i = q
          · subst hiq; rw [if_pos rfl]; exact Nat.le_of_lt hlt
          · rw [if_neg hiq]
        · refine ⟨q, Finset.mem_univ q, ?_⟩
          dsimp only [A']
          rw [mul_transvection_apply _ hpq, if_pos rfl]
          exact hlt
      obtain ⟨B, hAB, hB⟩ := ih _ hsum' A' rfl
      exact ⟨B, Relation.ReflTransGen.head hstep hAB, hB⟩

private lemma colEquiv_lift_succ {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℤ}
    (h : ColEquiv A B) :
    ∀ M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
      M 0 0 = 1 → (∀ j : Fin r, M 0 j.succ = 0) →
      M.submatrix Fin.succ Fin.succ = A →
      ∃ N : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
        ColEquiv M N ∧ N 0 0 = 1 ∧ (∀ j : Fin r, N 0 j.succ = 0) ∧
        N.submatrix Fin.succ Fin.succ = B := by
  induction h with
  | refl =>
    intro M h00 h0s hsub
    exact ⟨M, Relation.ReflTransGen.refl, h00, h0s, hsub⟩
  | @tail B C _ hstep ih =>
    intro M h00 h0s hsub
    obtain ⟨N, hMN, hN00, hN0s, hNsub⟩ := ih M h00 h0s hsub
    rcases hstep with ⟨E, hE, rfl⟩
    rcases hE with ⟨j, k, hjk, s, rfl⟩ | ⟨j, rfl⟩
    · let N' := N * transvection j.succ k.succ (if s then 1 else -1)
      have hjs : j.succ ≠ k.succ := Fin.succ_injective _ |>.ne hjk
      refine ⟨N', hMN.tail (colStep_transvection_pm N hjs s), ?_, ?_, ?_⟩
      · dsimp only [N']
        rw [mul_transvection_apply _ hjs, if_neg (Fin.succ_ne_zero k).symm]
        exact hN00
      · intro i
        dsimp only [N']
        rw [mul_transvection_apply _ hjs]
        by_cases hik : i.succ = k.succ
        · rw [if_pos hik, hN0s k, hN0s j]; ring
        · rw [if_neg hik]; exact hN0s i
      · ext a b
        dsimp only [N', submatrix_apply]
        rw [mul_transvection_apply _ hjs, ← hNsub, mul_transvection_apply _ hjk]
        by_cases hbk : b = k
        · subst hbk; simp [submatrix_apply]
        · have hbs : b.succ ≠ k.succ := Fin.succ_injective _ |>.ne hbk
          simp [hbk, hbs, submatrix_apply]
    · let N' := N * diagonal (update 1 j.succ (-1))
      refine ⟨N', hMN.tail (colStep_negCol N j.succ), ?_, ?_, ?_⟩
      · dsimp only [N']
        rw [mul_negCol_apply, if_neg (Fin.succ_ne_zero j).symm]
        exact hN00
      · intro i
        dsimp only [N']
        rw [mul_negCol_apply]
        split_ifs with hij
        · rw [hN0s j]; ring
        · exact hN0s i
      · ext a b
        dsimp only [N', submatrix_apply]
        rw [mul_negCol_apply, ← hNsub, mul_negCol_apply]
        by_cases hbj : b = j
        · subst hbj; simp [submatrix_apply]
        · have hbs : b.succ ≠ j.succ := Fin.succ_injective _ |>.ne hbj
          simp [hbj, hbs, submatrix_apply]

private lemma colEquiv_clear_col0_aux {r : ℕ} :
    ∀ m : ℕ, ∀ k : ℕ, k ≤ r → r - k = m →
      ∀ M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
        M 0 0 = 1 → (∀ j : Fin r, M 0 j.succ = 0) →
        M.submatrix Fin.succ Fin.succ = 1 →
        (∀ i : Fin r, i.1 < k → M i.succ 0 = 0) →
        ColEquiv M 1 := by
  intro m
  induction m with
  | zero =>
    intro k hkr hsub0 M h00 h0s hsub hzero
    have hdone : k = r := by omega
    subst hdone
    have hMeq : M = 1 := by
      ext a b
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp [h00]
        | succ b' => simp [h0s b', one_apply, (Fin.succ_ne_zero b').symm]
      | succ a' =>
        cases b using Fin.cases with
        | zero => simp [hzero a' a'.2, one_apply, Fin.succ_ne_zero a']
        | succ b' =>
          have := congrFun (congrFun hsub a') b'
          simpa [submatrix_apply, one_apply] using this
    rw [hMeq]
  | succ m ih =>
    intro k hkr hsubm M h00 h0s hsub hzero
    have hklt : k < r := by omega
    let idx : Fin r := ⟨k, hklt⟩
    let M' := M * transvection idx.succ 0 (-M idx.succ 0)
    have hstep : ColEquiv M M' := colEquiv_transvection M (Fin.succ_ne_zero idx) (-M idx.succ 0)
    have hM'00 : M' 0 0 = 1 := by
      dsimp only [M']
      rw [mul_transvection_apply _ (Fin.succ_ne_zero idx), if_pos rfl, h00, h0s idx]
      ring
    have hM'0s : ∀ j : Fin r, M' 0 j.succ = 0 := by
      intro j
      dsimp only [M']
      rw [mul_transvection_apply _ (Fin.succ_ne_zero idx), if_neg (Fin.succ_ne_zero j)]
      exact h0s j
    have hM'sub : M'.submatrix Fin.succ Fin.succ = 1 := by
      ext a b
      dsimp only [M', submatrix_apply]
      rw [mul_transvection_apply _ (Fin.succ_ne_zero idx), if_neg (Fin.succ_ne_zero b)]
      exact congrFun (congrFun hsub a) b
    have hM'zero : ∀ i : Fin r, i.1 < k + 1 → M' i.succ 0 = 0 := by
      intro i hi
      dsimp only [M']
      rw [mul_transvection_apply _ (Fin.succ_ne_zero idx), if_pos rfl]
      have hsub_val : M i.succ idx.succ = if i = idx then 1 else 0 := by
        have := congrFun (congrFun hsub i) idx
        simpa [submatrix_apply, one_apply] using this
      rw [hsub_val]
      by_cases hie : i = idx
      · subst hie; simp
      · rw [if_neg hie, mul_zero, add_zero]
        have hilt : i.1 < k := by
          have hne : i.1 ≠ k := fun h => hie (Fin.ext h)
          omega
        exact hzero i hilt
    exact hstep.trans (ih (k + 1) (by omega) (by omega) M' hM'00 hM'0s hM'sub hM'zero)

private theorem colEquiv_one_of_isUnit_det :
    ∀ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ), IsUnit A.det → ColEquiv A 1 := by
  intro r
  induction r with
  | zero =>
    intro A _
    have : A = 1 := Subsingleton.elim A 1
    rw [this]
  | succ r ih =>
    intro A hA
    obtain ⟨B, hAB, hBuniq⟩ := reduce_row0_aux (∑ j : Fin (r + 1), (A 0 j).natAbs) A rfl
    have hBdet : IsUnit B.det := isUnit_det_of_colEquiv hAB hA
    have hex0 : ∃ j₀ : Fin (r + 1), B 0 j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : B.det = 0 := by
        rw [det_succ_row_zero]
        apply Finset.sum_eq_zero
        intro j _
        rw [hall j]
        ring
      rw [hzero] at hBdet
      exact not_isUnit_zero hBdet
    obtain ⟨j₀, hj₀⟩ := hex0
    have hBC : ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
        ColEquiv B C ∧ C 0 0 ≠ 0 ∧ ∀ j : Fin r, C 0 j.succ = 0 := by
      by_cases h0 : j₀ = 0
      · subst h0
        refine ⟨B, Relation.ReflTransGen.refl, hj₀, ?_⟩
        intro j
        by_contra hne
        exact Fin.succ_ne_zero j (hBuniq j.succ 0 hne hj₀)
      · refine ⟨B.submatrix id (Equiv.swap 0 j₀), colEquiv_swap B (Ne.symm h0), ?_, ?_⟩
        · simpa [submatrix_apply, Equiv.swap_apply_left] using hj₀
        · intro j
          simp only [submatrix_apply, id_eq]
          by_cases hje : j.succ = j₀
          · rw [hje, Equiv.swap_apply_right]
            by_contra hne
            exact h0 (hBuniq j₀ 0 hj₀ hne)
          · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) hje]
            by_contra hne
            exact hje (hBuniq j.succ j₀ hne hj₀)
    obtain ⟨C, hBC, hC00, hC0s⟩ := hBC
    have hCdet : IsUnit C.det := isUnit_det_of_colEquiv hBC hBdet
    have hdet_eq : C.det = C 0 0 * (C.submatrix Fin.succ Fin.succ).det := by
      rw [det_succ_row_zero, Finset.sum_eq_single (0 : Fin (r + 1))]
      · simp [Fin.succAbove_zero]
      · intro j _ hj
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
        rw [hC0s j']
        ring
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdet_eq] at hCdet
    have hunit00 : IsUnit (C 0 0) := isUnit_of_mul_isUnit_left hCdet
    have hunitSub : IsUnit (C.submatrix Fin.succ Fin.succ).det := isUnit_of_mul_isUnit_right hCdet
    have hC00_pm : C 0 0 = 1 ∨ C 0 0 = -1 := Int.isUnit_iff.mp hunit00
    have hCD : ∃ D : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ,
        ColEquiv C D ∧ D 0 0 = 1 ∧ (∀ j : Fin r, D 0 j.succ = 0) ∧
        IsUnit (D.submatrix Fin.succ Fin.succ).det := by
      rcases hC00_pm with h1 | hm1
      · exact ⟨C, Relation.ReflTransGen.refl, h1, hC0s, hunitSub⟩
      · let D := C * diagonal (update 1 0 (-1))
        refine ⟨D, Relation.ReflTransGen.single (colStep_negCol C 0), ?_, ?_, ?_⟩
        · dsimp only [D]; rw [mul_negCol_apply, if_pos rfl, hm1]; ring
        · intro j; dsimp only [D]; rw [mul_negCol_apply, if_neg (Fin.succ_ne_zero j)]; exact hC0s j
        · have hsub_eq : D.submatrix Fin.succ Fin.succ = C.submatrix Fin.succ Fin.succ := by
            ext a b
            dsimp only [D, submatrix_apply]
            rw [mul_negCol_apply, if_neg (Fin.succ_ne_zero b)]
          rw [hsub_eq]
          exact hunitSub
    obtain ⟨D, hCD, hD00, hD0s, hDsub⟩ := hCD
    have hSubRed : ColEquiv (D.submatrix Fin.succ Fin.succ) 1 := ih _ hDsub
    obtain ⟨M, hDM, hM00, hM0s, hMsub⟩ := colEquiv_lift_succ hSubRed D hD00 hD0s rfl
    have hM1 : ColEquiv M 1 := colEquiv_clear_col0_aux r 0 (Nat.zero_le r) (Nat.sub_zero r) M hM00 hM0s hMsub
      (fun i hi => absurd hi (Nat.not_lt_zero _))
    exact (((hAB.trans hBC).trans hCD).trans hDM).trans hM1

private def IsSimpComplex {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private lemma isSimpComplex_collapse {Z : Type} [DecidableEq Z] {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hτ : τ ∈ C) (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    IsSimpComplex ((C.erase σ).erase τ) := by
  intro s hs
  have hs' := Finset.mem_erase.mp hs
  have hs'' := Finset.mem_erase.mp hs'.2
  refine ⟨(hC s hs''.2).1, fun t hts ht => ?_⟩
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hC s hs''.2).2 t hts ht⟩⟩
  · intro htτ
    subst htτ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs'.1 rfl
    · exact hs''.1 (hfree s hs''.2 hss)
  · intro htσ
    subst htσ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs''.1 rfl
    · exact hss.ne' (hfree s hs''.2 (hτσ.trans hss))

private lemma batch_collapse {Z : Type} [DecidableEq Z]
    (P : Finset (Finset Z) → Prop)
    (hcol : ∀ {C : Finset (Finset Z)} (σ τ : Finset Z), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) :
    ∀ k : ℕ, ∀ (C S : Finset (Finset Z)) (x : Z),
      S.card = k → IsSimpComplex C → S ⊆ C →
      (∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S) →
      (∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) →
      (P C ↔ P (C \ (S ∪ S.image (insert x)))) := by
  intro k
  induction k with
  | zero =>
    intro C S x hk _ _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    simp
  | succ k ih =>
    intro C S x hk hC hSC hpair hclosed
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨τ, hτS, hτmax⟩ := Finset.exists_max_image S Finset.card hSne
    let σ := insert x τ
    have hxτ : x ∉ τ := (hpair τ hτS).1
    have hσC : σ ∈ C := (hpair τ hτS).2.1
    have hτC : τ ∈ C := hSC hτS
    have hτσ : τ ⊂ σ := Finset.ssubset_insert hxτ
    have hcard : σ.card = τ.card + 1 := Finset.card_insert_of_notMem hxτ
    have hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ := by
      intro ρ hρC hτρ
      rcases hclosed τ hτS ρ hρC hτρ with hρS | hρT
      · exfalso
        have hle := hτmax ρ hρS
        have hlt := Finset.card_lt_card hτρ
        omega
      · obtain ⟨τ', hτ'S, rfl⟩ := Finset.mem_image.mp hρT
        have hτsub : τ ⊆ τ' := by
          intro a ha
          have ha' := hτρ.1 ha
          rcases Finset.mem_insert.mp ha' with rfl | hmem
          · exact absurd ha hxτ
          · exact hmem
        have hle := hτmax τ' hτ'S
        have heq : τ = τ' := Finset.eq_of_subset_of_card_le hτsub hle
        rw [← heq]
    have hstep : P C ↔ P ((C.erase σ).erase τ) := hcol σ τ hC hσC hτC hτσ hcard hfree
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : IsSimpComplex C' := isSimpComplex_collapse hC hτC hτσ hfree
    have hS'card : S'.card = k := by
      rw [Finset.card_erase_of_mem hτS, hk]; simp
    have hS'C' : S' ⊆ C' := by
      intro s hs
      have hs' := Finset.mem_erase.mp hs
      refine Finset.mem_erase.mpr ⟨hs'.1, Finset.mem_erase.mpr ⟨?_, hSC hs'.2⟩⟩
      intro hsσ
      subst hsσ
      exact (hpair τ hτS).2.2 hs'.2
    have hpair' : ∀ t ∈ S', x ∉ t ∧ insert x t ∈ C' ∧ insert x t ∉ S' := by
      intro t ht
      have ht' := Finset.mem_erase.mp ht
      have hp := hpair t ht'.2
      refine ⟨hp.1, ?_, fun h => hp.2.2 (Finset.mem_of_mem_erase h)⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hp.2.1⟩⟩
      · intro h; exact hxτ (h ▸ Finset.mem_insert_self x t)
      · intro h
        dsimp only [σ] at h
        apply ht'.1
        ext a
        constructor
        · intro ha
          have : a ∈ insert x τ := h ▸ Finset.mem_insert_of_mem ha
          rcases Finset.mem_insert.mp this with rfl | haτ
          · exact absurd ha hp.1
          · exact haτ
        · intro ha
          have : a ∈ insert x t := h.symm ▸ Finset.mem_insert_of_mem ha
          rcases Finset.mem_insert.mp this with rfl | hat
          · exact absurd ha hxτ
          · exact hat
    have hclosed' : ∀ t ∈ S', ∀ ρ ∈ C', t ⊂ ρ → ρ ∈ S' ∨ ρ ∈ S'.image (insert x) := by
      intro t ht ρ hρ htρ
      have ht' := Finset.mem_erase.mp ht
      have hρ' := Finset.mem_erase.mp hρ
      have hρ'' := Finset.mem_erase.mp hρ'.2
      rcases hclosed t ht'.2 ρ hρ''.2 htρ with hρS | hρT
      · left; exact Finset.mem_erase.mpr ⟨hρ'.1, hρS⟩
      · right
        obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hρT
        refine Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨?_, huS⟩, rfl⟩
        intro huτ
        subst huτ
        exact hρ''.1 rfl
    have hrec := ih C' S' x hS'card hC' hS'C' hpair' hclosed'
    have hset : C' \ (S' ∪ S'.image (insert x)) = C \ (S ∪ S.image (insert x)) := by
      ext s
      simp only [C', S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hsτ, hsσ, hsC⟩, hnot⟩
        refine ⟨hsC, ?_⟩
        rintro (hsS | ⟨u, huS, rfl⟩)
        · exact hnot (Or.inl ⟨hsτ, hsS⟩)
        · by_cases huτ : u = τ
          · subst huτ; exact hsσ rfl
          · exact hnot (Or.inr ⟨u, ⟨huτ, huS⟩, rfl⟩)
      · rintro ⟨hsC, hnot⟩
        have hsτ : s ≠ τ := fun h => hnot (Or.inl (h ▸ hτS))
        have hsσ : s ≠ σ := fun h => hnot (Or.inr ⟨τ, hτS, h.symm⟩)
        refine ⟨⟨hsτ, hsσ, hsC⟩, ?_⟩
        rintro (⟨_, hsS⟩ | ⟨u, ⟨_, huS⟩, rfl⟩)
        · exact hnot (Or.inl hsS)
        · exact hnot (Or.inr ⟨u, huS, rfl⟩)
    rw [hset] at hrec
    exact hstep.trans hrec

private abbrev StdV (n r : ℕ) := Option (Fin r × Fin (n + 1))
private abbrev StdU (n r : ℕ) := StdV n r ⊕ Fin r × Option (Fin (n + 2))

private noncomputable def stdW (n r : ℕ) : Finset (Finset (StdV n r)) :=
  univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1

private noncomputable def stdS0 (n r : ℕ) : Fin r → Finset (Finset (Fin (n + 2))) :=
  fun _ => univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1

private def stdf0 (n r : ℕ) : Fin r → Fin (n + 2) → StdV n r :=
  fun j => Fin.cases (motive := fun _ => StdV n r) none fun k => some (j, k)

private lemma stdf0_injective (n r : ℕ) (j : Fin r) : Function.Injective (stdf0 n r j) := by
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => rfl
    | succ b' => simp [stdf0] at hab
  | succ a' =>
    cases b using Fin.cases with
    | zero => simp [stdf0] at hab
    | succ b' =>
      simp only [stdf0, Fin.cases_succ, Option.some.injEq, Prod.mk.injEq] at hab
      exact congrArg Fin.succ hab.2

private noncomputable def stdK (n r : ℕ) : Finset (Finset (StdU n r)) :=
  univ.filter fun s => s.Nonempty ∧
    (s ∈ (stdW n r).image (image inl) ∨ ∃ j, ∃ σ ∈ stdS0 n r j,
      let g u := inr (j, some u)
      s ⊆ insert (inr (j, none)) (σ.image g) ∨
      ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ stdf0 n r j))

private noncomputable def stdKHatLayer (n r : ℕ) (jmax : ℕ) : Finset (Finset (StdU n r)) :=
  univ.filter fun s => s.Nonempty ∧
    (s = {inl none} ∨ ∃ j : Fin r, j.1 < jmax ∧ ∃ σ ∈ stdS0 n r j, ∃ k : Fin (n + 2),
      s ⊆ insert (inr (j, none))
        ((σ.filter (· ≤ k)).image (fun u => inr (j, some u)) ∪
         (σ.filter (k ≤ ·)).image (inl ∘ stdf0 n r j)))

private lemma isSimpComplex_stdKHatLayer (n r jmax : ℕ) :
    IsSimpComplex (stdKHatLayer n r jmax) := by
  intro s hs
  rw [stdKHatLayer, Finset.mem_filter] at hs
  refine ⟨hs.2.1, fun t hts ht => ?_⟩
  rw [stdKHatLayer, Finset.mem_filter]
  refine ⟨Finset.mem_univ t, ht, ?_⟩
  rcases hs.2.2 with rfl | ⟨j, hj, σ, hσ, k, hsub⟩
  · left
    exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
      ⟨ht, fun x hx => Finset.mem_singleton.mp (hts hx)⟩
  · right
    exact ⟨j, hj, σ, hσ, k, hts.trans hsub⟩

private lemma mem_stdKHatLayer_of_mem_stdK (n r : ℕ) {s : Finset (StdU n r)}
    (hs : s ∈ stdK n r) : s ∈ stdKHatLayer n r r := by
  rw [stdK, Finset.mem_filter] at hs
  rw [stdKHatLayer, Finset.mem_filter]
  refine ⟨Finset.mem_univ s, hs.2.1, ?_⟩
  rcases hs.2.2 with hW | ⟨j, σ, hσ, hcone | ⟨k, hcyl⟩⟩
  · obtain ⟨t, htW, rfl⟩ := Finset.mem_image.mp hW
    rw [stdW, Finset.mem_filter] at htW
    by_cases hnone : t = {none}
    · left; subst hnone; simp
    · have hex : ∃ a, some a ∈ t := by
        by_contra hno
        push Not at hno
        apply hnone
        refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨htW.2.1, fun x hx => ?_⟩
        cases x with
        | none => rfl
        | some a => exact absurd hx (hno a)
      obtain ⟨⟨j, k0⟩, hjk0⟩ := hex
      right
      let σ : Finset (Fin (n + 2)) := univ.filter fun u => stdf0 n r j u ∈ t
      have hσ_img : σ.image (stdf0 n r j) = t := by
        ext v
        simp only [Finset.mem_image, σ, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hv
          cases v with
          | none => exact ⟨0, by simpa [stdf0] using hv, rfl⟩
          | some b =>
            have hbj : b.1 = j := htW.2.2.2 b (j, k0) hv hjk0
            cases b with
            | mk bi bk =>
              dsimp only at hbj
              subst hbj
              exact ⟨bk.succ, by simpa [stdf0] using hv, rfl⟩
      have hσ_mem : σ ∈ stdS0 n r j := by
        rw [stdS0, Finset.mem_filter]
        refine ⟨Finset.mem_univ σ, ?_, ?_⟩
        · exact ⟨k0.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [stdf0] using hjk0⟩⟩
        · rw [← Finset.card_image_of_injective σ (stdf0_injective n r j), hσ_img]
          exact htW.2.2.1
      refine ⟨j, j.2, σ, hσ_mem, 0, ?_⟩
      intro x hx
      rw [← hσ_img, Finset.image_image] at hx
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      simpa using hx
  · right
    refine ⟨j, j.2, σ, hσ, Fin.last (n + 1), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp (hcone hx) with rfl | hx'
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
      have hfilt : σ.filter (· ≤ Fin.last (n + 1)) = σ := by
        ext u; simp [Fin.le_last]
      rw [hfilt]; exact hx'
  · right
    exact ⟨j, j.2, σ, hσ, k, hcyl.trans (Finset.subset_insert _ _)⟩

private noncomputable def stdKMid (n r : ℕ) (j0 : ℕ) (v0 : ℕ) : Finset (Finset (StdU n r)) :=
  (stdKHatLayer n r r).filter fun s =>
    s ∈ stdK n r ∨
    ∃ j : Fin r, inr (j, none) ∈ s ∧
      (j0 < j.1 ∨ (j.1 = j0 ∧ ∀ u : Fin (n + 2), u.1 < v0 → inl (stdf0 n r j u) ∉ s))

private lemma stdKMid_init (n r : ℕ) : stdKMid n r 0 0 = stdKHatLayer n r r := by
  ext s
  simp only [stdKMid, Finset.mem_filter, and_iff_left_iff_imp]
  intro hs
  by_cases hsK : s ∈ stdK n r
  · exact Or.inl hsK
  · right
    rw [stdKHatLayer, Finset.mem_filter] at hs
    rcases hs.2.2 with rfl | ⟨j, _, σ, hσ, k, hsub⟩
    · exfalso
      apply hsK
      rw [stdK, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, Finset.singleton_nonempty _, Or.inl ?_⟩
      refine Finset.mem_image.mpr ⟨{none}, ?_, by simp⟩
      rw [stdW, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp, by simp⟩
    · have hapex : inr (j, none) ∈ s := by
        by_contra hno
        apply hsK
        rw [stdK, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hs.2.1, Or.inr ⟨j, σ, hσ, Or.inr ⟨k, ?_⟩⟩⟩
        intro x hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hx'
        · exact absurd hx hno
        · exact hx'
      refine ⟨j, hapex, ?_⟩
      by_cases hj0 : j.1 = 0
      · exact Or.inr ⟨hj0, fun u hu => absurd hu (Nat.not_lt_zero _)⟩
      · exact Or.inl (Nat.pos_of_ne_zero hj0)

private lemma stdKMid_end (n r : ℕ) : stdKMid n r r 0 = stdK n r := by
  ext s
  simp only [stdKMid, Finset.mem_filter]
  constructor
  · rintro ⟨_, hsK | ⟨j, _, hj | ⟨hj, _⟩⟩⟩
    · exact hsK
    · omega
    · omega
  · intro hsK
    exact ⟨mem_stdKHatLayer_of_mem_stdK n r hsK, Or.inl hsK⟩

private lemma stdKMid_step_j (n r : ℕ) (j0 : ℕ) :
    stdKMid n r j0 (n + 2) = stdKMid n r (j0 + 1) 0 := by
  ext s
  simp only [stdKMid, Finset.mem_filter, and_congr_right_iff]
  intro hs
  constructor
  · rintro (hsK | ⟨j, hapex, hgt | ⟨heq, hno⟩⟩)
    · exact Or.inl hsK
    · right
      by_cases hj1 : j.1 = j0 + 1
      · exact ⟨j, hapex, Or.inr ⟨hj1, fun u hu => absurd hu (Nat.not_lt_zero _)⟩⟩
      · exact ⟨j, hapex, Or.inl (by omega)⟩
    · left
      rw [stdKHatLayer, Finset.mem_filter] at hs
      rcases hs.2.2 with rfl | ⟨j', _, σ, hσ, k, hsub⟩
      · simp at hapex
      · have hjj : j' = j := by
          rcases Finset.mem_insert.mp (hsub hapex) with h | h
          · injection h with h; injection h with h; exact h.symm
          · rcases Finset.mem_union.mp h with h1 | h2
            · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
            · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
        subst hjj
        rw [stdK, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hs.2.1, Or.inr ⟨j', σ, hσ, Or.inl ?_⟩⟩
        intro x hx
        rcases Finset.mem_insert.mp (hsub hx) with rfl | hmem
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_union.mp hmem with h1 | h2
          · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, (Finset.mem_filter.mp hu).1, rfl⟩)
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
            exact absurd hx (hno u u.2)
  · rintro (hsK | ⟨j, hapex, hgt | ⟨heq, _⟩⟩)
    · exact Or.inl hsK
    · exact Or.inr ⟨j, hapex, Or.inl (by omega)⟩
    · exact Or.inr ⟨j, hapex, Or.inl (by omega)⟩

private lemma isSimpComplex_stdKMid (n r j0 v0 : ℕ) :
    IsSimpComplex (stdKMid n r j0 v0) := by
  intro s hs
  rw [stdKMid, Finset.mem_filter] at hs
  have hhat := isSimpComplex_stdKHatLayer n r r s hs.1
  refine ⟨hhat.1, fun t hts ht => ?_⟩
  rw [stdKMid, Finset.mem_filter]
  refine ⟨hhat.2 t hts ht, ?_⟩
  rcases hs.2 with hsK | ⟨j, hapex, hcond⟩
  · left
    rw [stdK, Finset.mem_filter] at hsK ⊢
    refine ⟨Finset.mem_univ t, ht, ?_⟩
    rcases hsK.2.2 with hW | ⟨j, σ, hσ, h1 | ⟨k, h2⟩⟩
    · left
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hW
      rw [stdW, Finset.mem_filter] at hw
      let w' := w.filter fun v => inl v ∈ t
      have hw'img : w'.image inl = t := by
        ext x
        simp only [Finset.mem_image, w', Finset.mem_filter]
        constructor
        · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
        · intro hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hx)
          exact ⟨v, ⟨hv, hx⟩, rfl⟩
      refine Finset.mem_image.mpr ⟨w', ?_, hw'img⟩
      rw [stdW, Finset.mem_filter]
      have hw'sub : w' ⊆ w := Finset.filter_subset _ _
      refine ⟨Finset.mem_univ _, ?_, (Finset.card_le_card hw'sub).trans hw.2.2.1,
        fun a b ha hb => hw.2.2.2 a b (hw'sub ha) (hw'sub hb)⟩
      obtain ⟨x, hx⟩ := ht
      rw [← hw'img] at hx
      obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hx
      exact ⟨v, hv⟩
    · exact Or.inr ⟨j, σ, hσ, Or.inl (hts.trans h1)⟩
    · exact Or.inr ⟨j, σ, hσ, Or.inr ⟨k, hts.trans h2⟩⟩
  · by_cases ht_apex : inr (j, none) ∈ t
    · right
      refine ⟨j, ht_apex, ?_⟩
      rcases hcond with hgt | ⟨heq, hno⟩
      · exact Or.inl hgt
      · exact Or.inr ⟨heq, fun u hu hmem => hno u hu (hts hmem)⟩
    · left
      have hhat_s := hs.1
      rw [stdKHatLayer, Finset.mem_filter] at hhat_s
      rcases hhat_s.2.2 with rfl | ⟨j', _, σ, hσ, k, hsub⟩
      · simp at hapex
      · have hjj : j' = j := by
          rcases Finset.mem_insert.mp (hsub hapex) with h | h
          · injection h with h; injection h with h; exact h.symm
          · rcases Finset.mem_union.mp h with h1 | h2
            · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
            · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
        subst hjj
        rw [stdK, Finset.mem_filter]
        refine ⟨Finset.mem_univ t, ht, Or.inr ⟨j', σ, hσ, Or.inr ⟨k, ?_⟩⟩⟩
        intro x hx
        rcases Finset.mem_insert.mp (hsub (hts hx)) with rfl | hmem
        · exact absurd hx ht_apex
        · exact hmem

private lemma stdKMid_step_v (n r : ℕ)
    (P : Finset (Finset (StdU n r)) → Prop)
    (hcol : ∀ {C : Finset (Finset (StdU n r))} (σ τ), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ)))
    (j : Fin r) (v : Fin (n + 2)) :
    P (stdKMid n r j.1 v.1) ↔ P (stdKMid n r j.1 (v.1 + 1)) := by
  let C := stdKMid n r j.1 v.1
  let x : StdU n r := inr (j, some v)
  let S := C.filter fun s =>
    inr (j, none) ∈ s ∧ inl (stdf0 n r j v) ∈ s ∧ x ∉ s
  have hSC : S ⊆ C := Finset.filter_subset _ _
  have hmem_iff : ∀ s ∈ C, s ∈ stdKMid n r j.1 (v.1 + 1) ↔
      s ∉ S ∧ s ∉ S.image (insert x) := by
    intro s hsC
    have hsC' := hsC
    dsimp only [C] at hsC'
    rw [stdKMid, Finset.mem_filter] at hsC'
    constructor
    · intro hsNext
      have hsNext0 := hsNext
      rw [stdKMid, Finset.mem_filter] at hsNext
      have hnotS : s ∉ S := by
        intro hsS
        have hsS' := (Finset.mem_filter.mp hsS).2
        rcases hsNext.2 with hsK | ⟨j', hapex', hgt | ⟨heq, hno⟩⟩
        · rw [stdK, Finset.mem_filter] at hsK
          rcases hsK.2.2 with hW | ⟨j', σ, _, h1 | ⟨k, h2⟩⟩
          · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hW
            rw [← hw] at hsS'
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp hsS'.1
            simp at h
          · have hjj : j' = j := by
              rcases Finset.mem_insert.mp (h1 hsS'.1) with h | h
              · injection h with h; injection h with h; exact h.symm
              · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
            subst hjj
            rcases Finset.mem_insert.mp (h1 hsS'.2.1) with h | h
            · simp at h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
          · rcases Finset.mem_union.mp (h2 hsS'.1) with h | h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
        · have hhat := hsC'.1
          rw [stdKHatLayer, Finset.mem_filter] at hhat
          rcases hhat.2.2 with rfl | ⟨j2, _, σ, _, k, hsub⟩
          · simp at hapex'
          · have hj1 : j2 = j := by
              rcases Finset.mem_insert.mp (hsub hsS'.1) with h | h
              · injection h with h; injection h with h; exact h.symm
              · rcases Finset.mem_union.mp h with h1 | h2
                · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
                · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
            have hj2 : j2 = j' := by
              rcases Finset.mem_insert.mp (hsub hapex') with h | h
              · injection h with h; injection h with h; exact h.symm
              · rcases Finset.mem_union.mp h with h1 | h2
                · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
                · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
            have : j = j' := hj1.symm.trans hj2
            subst this; omega
        · have hhat := hsC'.1
          rw [stdKHatLayer, Finset.mem_filter] at hhat
          rcases hhat.2.2 with rfl | ⟨j2, _, σ, _, k, hsub⟩
          · simp at hapex'
          · have hj1 : j2 = j := by
              rcases Finset.mem_insert.mp (hsub hsS'.1) with h | h
              · injection h with h; injection h with h; exact h.symm
              · rcases Finset.mem_union.mp h with h1 | h2
                · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
                · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
            have hj2 : j2 = j' := by
              rcases Finset.mem_insert.mp (hsub hapex') with h | h
              · injection h with h; injection h with h; exact h.symm
              · rcases Finset.mem_union.mp h with h1 | h2
                · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
                · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
            have : j' = j := hj2.symm.trans hj1
            subst this
            exact hno v (Nat.lt_succ_self _) hsS'.2.1
      refine ⟨hnotS, ?_⟩
      intro hsT
      obtain ⟨τ, hτS, rfl⟩ := Finset.mem_image.mp hsT
      have hτS' := (Finset.mem_filter.mp hτS).2
      have hnext_τ : τ ∈ stdKMid n r j.1 (v.1 + 1) :=
        (isSimpComplex_stdKMid n r j.1 (v.1 + 1) _ hsNext0).2 τ (Finset.subset_insert _ _)
          ⟨inr (j, none), hτS'.1⟩

      rw [stdKMid, Finset.mem_filter] at hnext_τ
      rcases hnext_τ.2 with hsK | ⟨j', hapex', hgt | ⟨heq, hno⟩⟩
      · rw [stdK, Finset.mem_filter] at hsK
        rcases hsK.2.2 with hW | ⟨j', σ, _, h1 | ⟨k, h2⟩⟩
        · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hW
          rw [← hw] at hτS'
          obtain ⟨_, _, h⟩ := Finset.mem_image.mp hτS'.1; simp at h
        · have hjj : j' = j := by
            rcases Finset.mem_insert.mp (h1 hτS'.1) with h | h
            · injection h with h; injection h with h; exact h.symm
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
          subst hjj
          rcases Finset.mem_insert.mp (h1 hτS'.2.1) with h | h
          · simp at h
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
        · rcases Finset.mem_union.mp (h2 hτS'.1) with h | h
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
          · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
      · have hhat := hnext_τ.1
        rw [stdKHatLayer, Finset.mem_filter] at hhat
        rcases hhat.2.2 with rfl | ⟨j2, _, σ, _, k, hsub⟩
        · simp at hapex'
        · have hj1 : j2 = j := by
            rcases Finset.mem_insert.mp (hsub hτS'.1) with h | h
            · injection h with h; injection h with h; exact h.symm
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
          have hj2 : j2 = j' := by
            rcases Finset.mem_insert.mp (hsub hapex') with h | h
            · injection h with h; injection h with h; exact h.symm
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
          have : j = j' := hj1.symm.trans hj2
          subst this; omega
      · have hhat := hnext_τ.1
        rw [stdKHatLayer, Finset.mem_filter] at hhat
        rcases hhat.2.2 with rfl | ⟨j2, _, σ, _, k, hsub⟩
        · simp at hapex'
        · have hj1 : j2 = j := by
            rcases Finset.mem_insert.mp (hsub hτS'.1) with h | h
            · injection h with h; injection h with h; exact h.symm
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
          have hj2 : j2 = j' := by
            rcases Finset.mem_insert.mp (hsub hapex') with h | h
            · injection h with h; injection h with h; exact h.symm
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
          have : j' = j := hj2.symm.trans hj1
          subst this
          exact hno v (Nat.lt_succ_self _) hτS'.2.1
    · rintro ⟨hnotS, hnotT⟩
      rw [stdKMid, Finset.mem_filter]
      refine ⟨hsC'.1, ?_⟩
      rcases hsC'.2 with hsK | ⟨j', hapex', hgt | ⟨heq, hno⟩⟩
      · exact Or.inl hsK
      · exact Or.inr ⟨j', hapex', Or.inl hgt⟩
      · have hjj : j' = j := Fin.ext heq
        subst hjj
        refine Or.inr ⟨j', hapex', Or.inr ⟨rfl, fun u hu hmem => ?_⟩⟩
        by_cases huv : u.1 = v.1
        · have hu_eq : u = v := Fin.ext huv
          subst hu_eq
          by_cases hxs : x ∈ s
          · apply hnotT
            refine Finset.mem_image.mpr ⟨s.erase x, ?_, Finset.insert_erase hxs⟩
            rw [Finset.mem_filter]
            have hne : (s.erase x).Nonempty := ⟨inr (j', none), Finset.mem_erase.mpr ⟨by simp [x], hapex'⟩⟩
            have herC : s.erase x ∈ C := (isSimpComplex_stdKMid n r j'.1 u.1 s hsC).2 _ (Finset.erase_subset _ _) hne
            exact ⟨herC, Finset.mem_erase.mpr ⟨by simp [x], hapex'⟩,
              Finset.mem_erase.mpr ⟨by simp [x], hmem⟩, Finset.notMem_erase _ _⟩
          · exact hnotS (Finset.mem_filter.mpr ⟨hsC, hapex', hmem, hxs⟩)
        · exact hno u (by omega) hmem
  have hpair : ∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S := by
    intro τ hτS
    have hτS' := Finset.mem_filter.mp hτS
    refine ⟨hτS'.2.2.2, ?_, fun h => (Finset.mem_filter.mp h).2.2.2 (Finset.mem_insert_self x τ)⟩
    have hτC := hτS'.1
    dsimp only [C] at hτC
    rw [stdKMid, Finset.mem_filter] at hτC
    have hτhat := hτC.1
    rw [stdKHatLayer, Finset.mem_filter] at hτhat
    rcases hτhat.2.2 with rfl | ⟨j', _, σ, hσ, k, hsub⟩
    · have := hτS'.2.1; simp at this
    · have hjj : j' = j := by
        rcases Finset.mem_insert.mp (hsub hτS'.2.1) with h | h
        · injection h with h; injection h with h; exact h.symm
        · rcases Finset.mem_union.mp h with h1 | h2
          · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
          · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
      subst hjj

      have hv_in : v ∈ σ ∧ k ≤ v := by
        rcases Finset.mem_insert.mp (hsub hτS'.2.2.1) with h | h
        · simp at h
        · rcases Finset.mem_union.mp h with h1 | h2
          · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
          · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h2
            have huf : stdf0 n r j' u = stdf0 n r j' v := inl.inj hu_eq
            have hueq : u = v := stdf0_injective n r j' huf
            subst hueq
            exact Finset.mem_filter.mp hu

      have hno_lt : ∀ u : Fin (n + 2), u.1 < v.1 → inl (stdf0 n r j' u) ∉ τ := by
        rcases hτC.2 with hτK | ⟨j2, hapex2, hgt | ⟨heq, hno⟩⟩
        · exfalso
          rw [stdK, Finset.mem_filter] at hτK
          rcases hτK.2.2 with hW | ⟨j2, σ2, _, h1 | ⟨k2, h2⟩⟩
          · obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hW
            rw [← hw] at hτS'
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp hτS'.2.1; simp at h
          · have h2j : j2 = j' := by
              rcases Finset.mem_insert.mp (h1 hτS'.2.1) with h | h
              · injection h with h; injection h with h; exact h.symm
              · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
            subst h2j
            rcases Finset.mem_insert.mp (h1 hτS'.2.2.1) with h | h
            · simp at h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
          · rcases Finset.mem_union.mp (h2 hτS'.2.1) with h | h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
            · obtain ⟨_, _, h⟩ := Finset.mem_image.mp h; simp at h
        · exfalso
          have h2j : j' = j2 := by
            rcases Finset.mem_insert.mp (hsub hapex2) with h | h
            · injection h with h; injection h with h; exact h.symm
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
          subst h2j; omega
        · have h2j : j' = j2 := by
            rcases Finset.mem_insert.mp (hsub hapex2) with h | h
            · injection h with h; injection h with h; exact h.symm
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp at h2
          subst h2j; exact hno
      dsimp only [C]
      rw [stdKMid, Finset.mem_filter]
      refine ⟨?_, Or.inr ⟨j', Finset.mem_insert_of_mem hτS'.2.1, Or.inr ⟨rfl, fun u hu hmem => ?_⟩⟩⟩
      · rw [stdKHatLayer, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, Or.inr ⟨j', j'.2, σ, hσ, v, ?_⟩⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyτ
        · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
          exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv_in.1, le_rfl⟩, rfl⟩
        · rcases Finset.mem_insert.mp (hsub hyτ) with rfl | hmem
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_union.mp hmem with h1 | h2
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
              have hu' := Finset.mem_filter.mp hu
              refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
              exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu'.1, hu'.2.trans hv_in.2⟩, rfl⟩
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
              have hu' := Finset.mem_filter.mp hu
              have hvu : v ≤ u := by
                by_contra hlt
                exact hno_lt u (Nat.lt_of_not_le hlt) hyτ
              refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
              exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu'.1, hvu⟩, rfl⟩
      · rcases Finset.mem_insert.mp hmem with h | h
        · simp [x] at h
        · exact hno_lt u hu h
  have hclosed : ∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x) := by
    intro τ hτS ρ hρC hτρ
    have hτS' := (Finset.mem_filter.mp hτS).2
    by_cases hxρ : x ∈ ρ
    · right
      refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
      rw [Finset.mem_filter]
      have hne : (ρ.erase x).Nonempty := ⟨inr (j, none), Finset.mem_erase.mpr ⟨by simp [x], hτρ.1 hτS'.1⟩⟩
      have herC : ρ.erase x ∈ C := (isSimpComplex_stdKMid n r j.1 v.1 ρ hρC).2 _ (Finset.erase_subset _ _) hne
      exact ⟨herC, Finset.mem_erase.mpr ⟨by simp [x], hτρ.1 hτS'.1⟩,
        Finset.mem_erase.mpr ⟨by simp [x], hτρ.1 hτS'.2.1⟩, Finset.notMem_erase _ _⟩
    · left
      exact Finset.mem_filter.mpr ⟨hρC, hτρ.1 hτS'.1, hτρ.1 hτS'.2.1, hxρ⟩
  have hbatch := batch_collapse P hcol S.card C S x rfl (isSimpComplex_stdKMid n r j.1 v.1) hSC hpair hclosed
  have hset : C \ (S ∪ S.image (insert x)) = stdKMid n r j.1 (v.1 + 1) := by
    ext s
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨hsC, hnot⟩
      exact (hmem_iff s hsC).mpr hnot
    · intro hsNext
      have hsC : s ∈ C := by
        dsimp only [C]
        rw [stdKMid, Finset.mem_filter] at hsNext ⊢
        refine ⟨hsNext.1, ?_⟩
        rcases hsNext.2 with hsK | ⟨j', hapex', hgt | ⟨heq, hno⟩⟩
        · exact Or.inl hsK
        · exact Or.inr ⟨j', hapex', Or.inl hgt⟩
        · exact Or.inr ⟨j', hapex', Or.inr ⟨heq, fun u hu => hno u (Nat.lt_succ_of_lt hu)⟩⟩
      exact ⟨hsC, (hmem_iff s hsC).mp hsNext⟩
  rw [hset] at hbatch
  exact hbatch

private lemma P_stdKHat_iff_stdK (n r : ℕ)
    (P : Finset (Finset (StdU n r)) → Prop)
    (hcol : ∀ {C : Finset (Finset (StdU n r))} (σ τ), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) :
    P (stdKHatLayer n r r) ↔ P (stdK n r) := by
  rw [← stdKMid_init n r, ← stdKMid_end n r]
  have hstep_j : ∀ j0 : ℕ, j0 < r → (P (stdKMid n r j0 0) ↔ P (stdKMid n r (j0 + 1) 0)) := by
    intro j0 hj0
    rw [← stdKMid_step_j n r j0]
    have hstep_v : ∀ v : ℕ, v ≤ n + 2 → (P (stdKMid n r j0 0) ↔ P (stdKMid n r j0 v)) := by
      intro v
      induction v with
      | zero => intro _; exact Iff.rfl
      | succ v ih =>
        intro hv
        exact (ih (by omega)).trans (stdKMid_step_v n r P hcol ⟨j0, hj0⟩ ⟨v, hv⟩)
    exact hstep_v (n + 2) le_rfl
  have hwalk : ∀ j0 : ℕ, j0 ≤ r → (P (stdKMid n r 0 0) ↔ P (stdKMid n r j0 0)) := by
    intro j0
    induction j0 with
    | zero => intro _; exact Iff.rfl
    | succ j0 ih =>
      intro hj0
      exact (ih (by omega)).trans (hstep_j j0 hj0)
  exact hwalk r le_rfl

private lemma P_stdKHatLayer_step (n r : ℕ)
    (P : Finset (Finset (StdU n r)) → Prop)
    (hcol : ∀ {C : Finset (Finset (StdU n r))} (σ τ), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ)))
    (j : Fin r) :
    P (stdKHatLayer n r (j.1 + 1)) ↔ P (stdKHatLayer n r j.1) := by
  let C := stdKHatLayer n r (j.1 + 1)
  let x : StdU n r := inr (j, none)
  let pS : Finset (StdU n r) → Prop := fun s =>
    x ∉ s ∧ s ≠ {inl none} ∧
    ∃ σ ∈ stdS0 n r j, ∃ k : Fin (n + 2),
      s ⊆ (σ.filter (· ≤ k)).image (fun u => inr (j, some u)) ∪
          (σ.filter (k ≤ ·)).image (inl ∘ stdf0 n r j)
  let S := C.filter pS
  have hmemS : ∀ s, s ∈ S ↔ s ∈ C ∧ pS s := fun s => by
    dsimp only [S]
    exact Finset.mem_filter
  have hSC : S ⊆ C := fun s hs => ((hmemS s).mp hs).1
  have hpair : ∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S := by
    intro τ hτS
    have hτS' := ((hmemS τ).mp hτS).2
    refine ⟨hτS'.1, ?_, fun h => ((hmemS _).mp h).2.1 (Finset.mem_insert_self x τ)⟩
    obtain ⟨σ, hσ, k, hsub⟩ := hτS'.2.2
    dsimp only [C]
    rw [stdKHatLayer, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, Or.inr ⟨j, Nat.lt_succ_self _, σ, hσ, k, ?_⟩⟩
    exact Finset.insert_subset_insert x hsub
  have hclosed : ∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x) := by
    intro τ hτS ρ hρC hτρ
    have hτS' := ((hmemS τ).mp hτS).2
    have hτne : τ.Nonempty := (isSimpComplex_stdKHatLayer n r (j.1 + 1) τ (hSC hτS)).1
    have hτhas_j : ∃ y ∈ τ, (∃ u, y = inr (j, some u)) ∨ (∃ k, y = inl (some (j, k))) := by
      by_contra hno
      push Not at hno
      apply hτS'.2.1
      refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hτne, fun y hy => ?_⟩
      obtain ⟨σ, _, k, hsub⟩ := hτS'.2.2
      rcases Finset.mem_union.mp (hsub hy) with h1 | h2
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
        exact absurd rfl ((hno _ hy).1 u)
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
        cases u using Fin.cases with
        | zero => simp [stdf0]
        | succ k' => exact absurd (by simp [stdf0]) ((hno _ hy).2 k')
    obtain ⟨y, hyτ, hyj⟩ := hτhas_j
    have hyρ : y ∈ ρ := hτρ.1 hyτ
    have hρhat := hρC
    dsimp only [C] at hρhat
    rw [stdKHatLayer, Finset.mem_filter] at hρhat
    rcases hρhat.2.2 with rfl | ⟨j', _, σ, hσ, k, hsub⟩
    · rcases hyj with ⟨u, rfl⟩ | ⟨k, rfl⟩ <;> simp at hyρ
    · have hjj : j' = j := by
        rcases Finset.mem_insert.mp (hsub hyρ) with h | h
        · rcases hyj with ⟨u, rfl⟩ | ⟨k, rfl⟩ <;> simp at h
        · rcases Finset.mem_union.mp h with h1 | h2
          · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h1
            rcases hyj with ⟨u', rfl⟩ | ⟨k', rfl⟩
            · exact (Prod.mk.inj (inr.inj hu)).1
            · simp at hu
          · obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h2
            rcases hyj with ⟨u', rfl⟩ | ⟨k', rfl⟩
            · simp at hu
            · cases u using Fin.cases with
              | zero => simp [stdf0] at hu
              | succ k2 =>
                simp only [Function.comp_apply, stdf0, Fin.cases_succ, inl.injEq,
                  Option.some.injEq, Prod.mk.injEq] at hu
                exact hu.1
      subst hjj
      by_cases hxρ : x ∈ ρ
      · right
        refine Finset.mem_image.mpr ⟨ρ.erase x, ?_, Finset.insert_erase hxρ⟩
        rw [hmemS]
        have hyer : y ∈ ρ.erase x := Finset.mem_erase.mpr ⟨by rcases hyj with ⟨u, rfl⟩ | ⟨k, rfl⟩ <;> simp [x], hyρ⟩
        have herC : ρ.erase x ∈ C := (isSimpComplex_stdKHatLayer n r (j'.1 + 1) ρ hρC).2 _ (Finset.erase_subset _ _) ⟨y, hyer⟩
        refine ⟨herC, Finset.notMem_erase _ _, ?_, σ, hσ, k, ?_⟩
        · intro heq; rw [heq] at hyer; rcases hyj with ⟨u, rfl⟩ | ⟨k, rfl⟩ <;> simp at hyer
        · intro z hz
          have hz' := Finset.mem_erase.mp hz
          rcases Finset.mem_insert.mp (hsub hz'.2) with h | h
          · exact absurd h hz'.1
          · exact h
      · left
        refine (hmemS ρ).mpr ⟨hρC, hxρ, ?_, σ, hσ, k, ?_⟩
        · intro heq; rw [heq] at hyρ; rcases hyj with ⟨u, rfl⟩ | ⟨k, rfl⟩ <;> simp at hyρ
        · intro z hz
          rcases Finset.mem_insert.mp (hsub hz) with rfl | h
          · exact absurd hz hxρ
          · exact h
  have hbatch := batch_collapse P hcol S.card C S x rfl (isSimpComplex_stdKHatLayer n r (j.1 + 1)) hSC hpair hclosed
  let C1 := C \ (S ∪ S.image (insert x))
  have hC1_eq : C1 = insert {x, inl none} (insert {x} (stdKHatLayer n r j.1)) := by
    ext s
    simp only [C1, Finset.mem_sdiff, Finset.mem_union, not_or, Finset.mem_insert]
    constructor
    · rintro ⟨hsC, hnotS, hnotT⟩
      have hsC' := hsC
      dsimp only [C] at hsC'
      rw [stdKHatLayer, Finset.mem_filter] at hsC'
      rcases hsC'.2.2 with rfl | ⟨j', hj', σ, hσ, k, hsub⟩
      · right; right
        rw [stdKHatLayer, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.singleton_nonempty _, Or.inl rfl⟩
      · by_cases hlt : j'.1 < j.1
        · right; right
          rw [stdKHatLayer, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hsC'.2.1, Or.inr ⟨j', hlt, σ, hσ, k, hsub⟩⟩
        · have hjj : j' = j := Fin.ext (by omega)
          subst hjj
          by_cases hxs : x ∈ s
          · by_cases honly : s = {x}
            · right; left; exact honly
            · by_cases hpair2 : s = {x, inl none}
              · left; exact hpair2
              · exfalso
                apply hnotT
                refine Finset.mem_image.mpr ⟨s.erase x, ?_, Finset.insert_erase hxs⟩
                have hne : (s.erase x).Nonempty := by
                  by_contra hemp
                  rw [Finset.not_nonempty_iff_eq_empty] at hemp
                  apply honly
                  rw [← Finset.insert_erase hxs, hemp]
                  simp
                have herne : s.erase x ≠ {inl none} := by
                  intro heq
                  apply hpair2
                  rw [← Finset.insert_erase hxs, heq]
                have herC : s.erase x ∈ C :=
                  (isSimpComplex_stdKHatLayer n r (j'.1 + 1) s hsC).2 _ (Finset.erase_subset _ _) hne
                refine (hmemS _).mpr ⟨herC, Finset.notMem_erase _ _, herne, σ, hσ, k, ?_⟩
                intro z hz
                have hz' := Finset.mem_erase.mp hz
                rcases Finset.mem_insert.mp (hsub hz'.2) with h | h
                · exact absurd h hz'.1
                · exact h
          · by_cases hbase : s = {inl none}
            · right; right
              rw [stdKHatLayer, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, hbase ▸ Finset.singleton_nonempty _, Or.inl hbase⟩
            · exfalso
              apply hnotS
              refine (hmemS s).mpr ⟨hsC, hxs, hbase, σ, hσ, k, ?_⟩
              intro z hz
              rcases Finset.mem_insert.mp (hsub hz) with rfl | h
              · exact absurd hz hxs
              · exact h
    · rintro (rfl | rfl | hsPrev)
      · have hmem : ({x, inl none} : Finset (StdU n r)) ∈ C := by
          dsimp only [C]
          rw [stdKHatLayer, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Finset.insert_nonempty _ _, Or.inr ⟨j, Nat.lt_succ_self _, {0}, ?_, 0, ?_⟩⟩
          · rw [stdS0, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hz']
              refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
              exact Finset.mem_image.mpr ⟨0, by simp, by simp [stdf0]⟩
        refine ⟨hmem, fun h => ((hmemS _).mp h).2.1 (Finset.mem_insert_self _ _), ?_⟩
        intro hT
        obtain ⟨τ, hτS, heq⟩ := Finset.mem_image.mp hT
        have hτS' := ((hmemS τ).mp hτS).2
        apply hτS'.2.1
        ext z
        constructor
        · intro hz
          have : z ∈ ({x, inl none} : Finset (StdU n r)) := heq ▸ Finset.mem_insert_of_mem hz
          rcases Finset.mem_insert.mp this with rfl | hz'
          · exact absurd hz hτS'.1
          · exact hz'
        · intro hz
          rw [Finset.mem_singleton.mp hz]
          have : inl none ∈ insert x τ := heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          rcases Finset.mem_insert.mp this with h | h
          · simp [x] at h
          · exact h
      · have hmem : ({x} : Finset (StdU n r)) ∈ C := by
          dsimp only [C]
          rw [stdKHatLayer, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Finset.singleton_nonempty _, Or.inr ⟨j, Nat.lt_succ_self _, {0}, ?_, 0, ?_⟩⟩
          · rw [stdS0, Finset.mem_filter]; exact ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp⟩
          · intro z hz; rw [Finset.mem_singleton.mp hz]; exact Finset.mem_insert_self _ _
        refine ⟨hmem, fun h => ((hmemS _).mp h).2.1 (Finset.mem_singleton_self _), ?_⟩
        intro hT
        obtain ⟨τ, hτS, heq⟩ := Finset.mem_image.mp hT
        have hτne : τ.Nonempty := (isSimpComplex_stdKHatLayer n r (j.1 + 1) τ (hSC hτS)).1
        obtain ⟨z, hz⟩ := hτne
        have : z ∈ ({x} : Finset (StdU n r)) := heq ▸ Finset.mem_insert_of_mem hz
        rw [Finset.mem_singleton.mp this] at hz
        exact ((hmemS τ).mp hτS).2.1 hz
      · have hsC : s ∈ C := by
          dsimp only [C]
          rw [stdKHatLayer, Finset.mem_filter] at hsPrev ⊢
          refine ⟨Finset.mem_univ _, hsPrev.2.1, ?_⟩
          rcases hsPrev.2.2 with rfl | ⟨j', hj', σ, hσ, k, hsub⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨j', Nat.lt_succ_of_lt hj', σ, hσ, k, hsub⟩
        have hxns : x ∉ s := by
          rw [stdKHatLayer, Finset.mem_filter] at hsPrev
          intro hxs
          rcases hsPrev.2.2 with rfl | ⟨j', hj', σ, _, k, hsub⟩
          · simp [x] at hxs
          · rcases Finset.mem_insert.mp (hsub hxs) with h | h
            · injection h with h; injection h with h; omega
            · rcases Finset.mem_union.mp h with h1 | h2
              · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp [x] at h1
              · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp [x] at h2
        refine ⟨hsC, ?_, fun hT => ?_⟩
        · intro hsS
          have hsS' := ((hmemS s).mp hsS).2
          rw [stdKHatLayer, Finset.mem_filter] at hsPrev
          rcases hsPrev.2.2 with rfl | ⟨j', hj', σ', _, k', hsub'⟩
          · exact hsS'.2.1 rfl
          · obtain ⟨σ, _, k, hsub⟩ := hsS'.2.2
            have hne := hsPrev.2.1
            have : s = {inl none} := by
              refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, fun z hz => ?_⟩
              rcases Finset.mem_union.mp (hsub hz) with h1 | h2
              · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
                rcases Finset.mem_insert.mp (hsub' hz) with h | h
                · simp at h
                · rcases Finset.mem_union.mp h with h1' | h2'
                  · obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1'
                    injection h1' with h1'; injection h1' with h1'; omega
                  · obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2'; simp at h2'
              · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
                cases u using Fin.cases with
                | zero => simp [stdf0]
                | succ k2 =>
                  rcases Finset.mem_insert.mp (hsub' hz) with h | h
                  · simp at h
                  · rcases Finset.mem_union.mp h with h1' | h2'
                    · obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1'; simp at h1'
                    · obtain ⟨u', _, h2'⟩ := Finset.mem_image.mp h2'
                      cases u' using Fin.cases with
                      | zero => simp [stdf0] at h2'
                      | succ k3 =>
                        simp only [Function.comp_apply, stdf0, Fin.cases_succ, inl.injEq,
                          Option.some.injEq, Prod.mk.injEq] at h2'
                        omega
            exact hsS'.2.1 this
        · obtain ⟨τ, _, heq⟩ := Finset.mem_image.mp hT
          exact hxns (heq ▸ Finset.mem_insert_self x τ)

  have hC1_simp : IsSimpComplex C1 := by
    rw [hC1_eq]
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs1
    · refine ⟨Finset.insert_nonempty _ _, fun t hts ht => ?_⟩
      simp only [Finset.mem_insert]
      by_cases hxt : x ∈ t
      · by_cases hnt : inl none ∈ t
        · left
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun hz => by simpa using hts hz, by rintro (rfl | rfl); exacts [hxt, hnt]⟩
        · right; left
          refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun z hz => ?_⟩
          rcases Finset.mem_insert.mp (hts hz) with rfl | hz'
          · rfl
          · exact absurd (Finset.mem_singleton.mp hz' ▸ hz) hnt
      · right; right
        have ht_eq : t = {inl none} := by
          refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ht, fun z hz => ?_⟩
          rcases Finset.mem_insert.mp (hts hz) with rfl | hz'
          · exact absurd hz hxt
          · exact Finset.mem_singleton.mp hz'
        rw [ht_eq, stdKHatLayer, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.singleton_nonempty _, Or.inl rfl⟩
    · rcases Finset.mem_insert.mp hs1 with rfl | hs2
      · refine ⟨Finset.singleton_nonempty _, fun t hts ht => ?_⟩
        simp only [Finset.mem_insert]
        right; left
        exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
          ⟨ht, fun z hz => Finset.mem_singleton.mp (hts hz)⟩
      · have hprev := isSimpComplex_stdKHatLayer n r j.1 s hs2
        exact ⟨hprev.1, fun t hts ht => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hprev.2 t hts ht))⟩
  have hfinal : P C1 ↔ P (stdKHatLayer n r j.1) := by
    have hnot_prev : ∀ s ∈ stdKHatLayer n r j.1, x ∉ s := by
      intro s hs hxs
      rw [stdKHatLayer, Finset.mem_filter] at hs
      rcases hs.2.2 with rfl | ⟨j', hj', _, _, _, hsub⟩
      · simp [x] at hxs
      · rcases Finset.mem_insert.mp (hsub hxs) with h | h
        · injection h with h; injection h with h; omega
        · rcases Finset.mem_union.mp h with h1 | h2
          · obtain ⟨_, _, h1⟩ := Finset.mem_image.mp h1; simp [x] at h1
          · obtain ⟨_, _, h2⟩ := Finset.mem_image.mp h2; simp [x] at h2
    have hstep := hcol {x, inl none} {x} hC1_simp
      (by rw [hC1_eq]; exact Finset.mem_insert_self _ _)
      (by rw [hC1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      (by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨by intro z hz; rw [Finset.mem_singleton.mp hz]; exact Finset.mem_insert_self _ _, ?_⟩
        intro h
        have : inl none ∈ ({x} : Finset (StdU n r)) := h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp [x] at this)
      (by rw [Finset.card_pair (by simp [x]), Finset.card_singleton])
      (by
        intro ρ hρ hss
        rw [hC1_eq] at hρ
        rcases Finset.mem_insert.mp hρ with rfl | hρ1
        · rfl
        · rcases Finset.mem_insert.mp hρ1 with rfl | hρ2
          · exact absurd rfl hss.ne
          · exfalso
            exact hnot_prev ρ hρ2 (hss.1 (Finset.mem_singleton_self x)))
    have her : (C1.erase {x, inl none}).erase {x} = stdKHatLayer n r j.1 := by
      ext s
      rw [hC1_eq]
      simp only [Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2, rfl | rfl | hs⟩
        · exact absurd rfl h2
        · exact absurd rfl h1
        · exact hs
      · intro hs
        refine ⟨fun h => hnot_prev s hs (h ▸ Finset.mem_singleton_self x),
          fun h => hnot_prev s hs (h ▸ Finset.mem_insert_self _ _), Or.inr (Or.inr hs)⟩
    rw [her] at hstep
    exact hstep
  exact hbatch.trans hfinal

private lemma P_stdK_of_point (n r : ℕ)
    (P : Finset (Finset (StdU n r)) → Prop)
    (hpt : P ({{inl none}} : Finset (Finset (StdU n r))))
    (hcol : ∀ {C : Finset (Finset (StdU n r))} (σ τ), IsSimpComplex C →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) :
    P (stdK n r) := by
  rw [← P_stdKHat_iff_stdK n r P hcol]
  have hbase : stdKHatLayer n r 0 = {{inl none}} := by
    ext s
    simp only [stdKHatLayer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | ⟨j, hj, _⟩⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Finset.singleton_nonempty _, Or.inl rfl⟩
  have hind : ∀ k : ℕ, k ≤ r → P (stdKHatLayer n r k) := by
    intro k
    induction k with
    | zero => intro _; rw [hbase]; exact hpt
    | succ k ih =>
      intro hk
      exact (P_stdKHatLayer_step n r P hcol ⟨k, hk⟩).mpr (ih (by omega))
  exact hind r le_rfl

private def Claim1 : Prop :=
  ∀ {X : Type} [Fintype X] (G : SimpleGraph X) (F : Finset (Finset X)),
  (∀ s, s ∈ F ↔ s.Nonempty ∧ G.IsClique (s : Set X)) → ContractibleSpace ↥(cliqueRealization G) →
  ∃ (n r m : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (S : Fin r → Finset (Finset (Fin m)))
    (f : Fin r → Fin m → Option (Fin r × Fin (n + 1))), 2 ≤ n ∧ IsUnit A.det ∧
  let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let K := univ.filter fun s : Finset (V ⊕ Fin r × Option (Fin m)) => s.Nonempty ∧
    (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
      s ⊆ insert (inr (j, none)) (σ.image g) ∨
      ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let R j := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
  let Hn := (singularHomologyFunctor _ n).obj (ModuleCat.of ℤ ℤ)
  (∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W) ∧
  (∃ (ψ : Fin r → Fin m → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)) (hpf : ∀ i j, C(↥(R j), ↥B)),
    (∀ j, ∀ σ ∈ S j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧ (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
    (∀ j, Bijective (hΨ j)) ∧ (∀ i j x, let q k := ∑ u with f j u = some (i, k), x.1 u
      (hpf i j x).1 = fun | none => 1 - ∑ k, q k | some k => q k) ∧
    ∀ i j, Hn.map (TopCat.ofHom (hpf i j)) = A i j • Hn.map (TopCat.ofHom (hΨ j))) ∧
  ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
    (∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
      (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) →
    (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ))) → P K → P F

private def Claim2 : Prop :=
  ∀ n r : ℕ, 2 ≤ n →
  let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let F m := Fin r → Finset (Finset (Fin m)); let Fm m := Fin r → Fin m → V
  let K m (S : F m) (f : Fm m) := univ.filter fun s : Finset (V ⊕ Fin r × Option (Fin m)) =>
    s.Nonempty ∧ (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
    s ⊆ insert (inr (j, none)) (σ.image g) ∨ ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let Hn := (singularHomologyFunctor _ n).obj (ModuleCat.of ℤ ℤ)
  let Q m (M : Matrix (Fin r) (Fin r) ℤ) (S : F m) (f : Fm m) :=
    let R j := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
    (∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W) ∧
    ∃ (ψ : Fin r → Fin m → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)) (hpf : ∀ i j, C(↥(R j), ↥B)),
    (∀ j, ∀ σ ∈ S j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧ (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
    (∀ j, Bijective (hΨ j)) ∧ (∀ i j x, let q k := ∑ u with f j u = some (i, k), x.1 u
      (hpf i j x).1 = fun | none => 1 - ∑ k, q k | some k => q k) ∧
    ∀ i j, Hn.map (TopCat.ofHom (hpf i j)) = M i j • Hn.map (TopCat.ofHom (hΨ j))
  ∀ m A E S f, ((∃ j k, j ≠ k ∧ ∃ s : Bool, E = transvection j k (if s then 1 else -1)) ∨
    ∃ j, E = diagonal (update 1 j (-1))) → Q m A S f → ∃ m2 S2 f2, Q m2 (A * E) S2 f2 ∧
  ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
    (∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
    (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) →
    (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
    σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
    (P C ↔ P ((C.erase σ).erase τ))) → P (K m2 S2 f2) → P (K m S f)

private def Claim3 : Prop :=
  ∀ n r : ℕ, 2 ≤ n →
  let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let F m := Fin r → Finset (Finset (Fin m)); let Fm m := Fin r → Fin m → V
  let K m (S : F m) (f : Fm m) := univ.filter fun s : Finset (V ⊕ Fin r × Option (Fin m)) =>
    s.Nonempty ∧ (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
    s ⊆ insert (inr (j, none)) (σ.image g) ∨ ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let Hn := (singularHomologyFunctor _ n).obj (ModuleCat.of ℤ ℤ)
  let S0 : F (n + 2) := fun _ => univ.filter fun s => s.Nonempty ∧ s.card ≤ n + 1
  let f0 : Fm (n + 2) := fun j => Fin.cases (motive := fun _ => V) none fun k => some (j, k)
  ∀ m (S : F m) (f : Fm m),
  let R j := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
  (∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W) →
  (∃ (ψ : Fin r → Fin m → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)) (hpf : ∀ i j, C(↥(R j), ↥B)),
    (∀ j, ∀ σ ∈ S j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧ (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
    (∀ j, Bijective (hΨ j)) ∧ (∀ i j x, let q k := ∑ u with f j u = some (i, k), x.1 u
      (hpf i j x).1 = fun | none => 1 - ∑ k, q k | some k => q k) ∧
    ∀ i j, Hn.map (TopCat.ofHom (hpf i j)) = (if i = j then (1 : ℤ) else 0) • Hn.map (TopCat.ofHom (hΨ j))) →
  ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
    (∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
    (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) →
    (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
    σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
    (P C ↔ P ((C.erase σ).erase τ))) → P (K (n + 2) S0 f0) → P (K m S f)

private theorem assemble : Claim1 → Claim2 → Claim3 → Suspension361723.Graph.Claim4 := by
  intro h1 h2 h3 X _ G hcontr
  classical
  let F : Finset (Finset X) := univ.filter fun s => s.Nonempty ∧ G.IsClique (s : Set X)
  have hF_mem : ∀ s : Finset X, s ∈ F ↔ s.Nonempty ∧ G.IsClique (s : Set X) := by
    intro s; simp [F]
  refine ⟨F, hF_mem, ?_⟩
  intro P hpt hiso hcol
  have hcol' : ∀ {Z : Type} {C : Finset (Finset Z)} (σ τ : Finset Z),
      (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
      σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
      (P C ↔ P ((C.erase σ).erase τ)) := by
    intro Z C σ τ hC hσ hτ hτσ hcard hfree
    refine hcol σ τ (fun s hs => (hC s hs).1) (fun s hs t ht hts => (hC s hs).2 t hts ht)
      hσ hτ hτσ hcard ?_ hfree ?_
    · intro ρ hρ hσρ
      exact hσρ.ne' (hfree ρ hρ (hτσ.trans hσρ))
    · intro ρ
      simp only [Finset.mem_erase]
      tauto
  obtain ⟨n, r, m, A, S, f, hn2, hAdet, hSf, hdeg, hKF⟩ := h1 G F hF_mem hcontr
  have hA1 : ColEquiv A 1 := colEquiv_one_of_isUnit_det A hAdet
  let O := Option (Fin (n + 1))
  let V := Option (Fin r × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let Fm m' := Fin r → Fin m' → V
  let K m' (S' : Fin r → Finset (Finset (Fin m'))) (f' : Fm m') :=
    univ.filter fun s : Finset (V ⊕ Fin r × Option (Fin m')) =>
      s.Nonempty ∧ (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S' j, let g u := inr (j, some u)
        s ⊆ insert (inr (j, none)) (σ.image g) ∨
        ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f' j))
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
  let Hn := (singularHomologyFunctor _ n).obj (ModuleCat.of ℤ ℤ)
  let D m' (M : Matrix (Fin r) (Fin r) ℤ) (S' : Fin r → Finset (Finset (Fin m'))) (f' : Fm m') :=
    let R j := {x : Fin m' → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S' j, ∀ u, 0 < x u → u ∈ σ}
    (∀ j, ∀ σ ∈ S' j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S' j) ∧ σ.image (f' j) ∈ W) ∧
    ∃ (ψ : Fin r → Fin m' → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)) (hpf : ∀ i j, C(↥(R j), ↥B)),
      (∀ j, ∀ σ ∈ S' j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧ (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
      (∀ j, Bijective (hΨ j)) ∧
      (∀ i j x, let q k := ∑ u with f' j u = some (i, k), x.1 u
        (hpf i j x).1 = fun | none => 1 - ∑ k, q k | some k => q k) ∧
      ∀ i j, Hn.map (TopCat.ofHom (hpf i j)) = M i j • Hn.map (TopCat.ofHom (hΨ j))
  have hwalk : ∀ {A0 B0 : Matrix (Fin r) (Fin r) ℤ}, ColEquiv A0 B0 →
      ∀ (m0 : ℕ) (S0 : Fin r → Finset (Finset (Fin m0))) (f0 : Fm m0),
      D m0 A0 S0 f0 → ∃ m1 S1 f1, D m1 B0 S1 f1 ∧ (P (K m1 S1 f1) → P (K m0 S0 f0)) := by
    intro A0 B0 hAB
    induction hAB with
    | refl =>
      intro m0 S0 f0 hD0
      exact ⟨m0, S0, f0, hD0, id⟩
    | @tail B0 C0 _ hstep ih =>
      intro m0 S0 f0 hD0
      obtain ⟨m1, S1, f1, hD1, hP10⟩ := ih m0 S0 f0 hD0
      rcases hstep with ⟨E, hE, rfl⟩
      obtain ⟨m2, S2, f2, hD2, hP21⟩ := h2 n r hn2 m1 B0 E S1 f1 hE hD1
      exact ⟨m2, S2, f2, hD2, fun hP2 => hP10 (hP21 P hiso hcol' hP2)⟩
  obtain ⟨m1, S1, f1, ⟨hSf1, hdeg1⟩, hP10⟩ := hwalk hA1 m S f ⟨hSf, hdeg⟩
  have hPstd : P (stdK n r) :=
    P_stdK_of_point n r (P (V := StdU n r)) (hpt (inl none)) (fun σ τ hC hσ hτ hτσ hcard hfree => by
      convert hcol' σ τ hC hσ hτ hτσ hcard hfree)
  have hdeg1' : let O := Option (Fin (n + 1)); let V := Option (Fin r × Fin (n + 1))
      let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
      let R j := {x : Fin m1 → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S1 j, ∀ u, 0 < x u → u ∈ σ}
      let Hn := (singularHomologyFunctor _ n).obj (ModuleCat.of ℤ ℤ)
      ∃ (ψ : Fin r → Fin m1 → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)) (hpf : ∀ i j, C(↥(R j), ↥B)),
        (∀ j, ∀ σ ∈ S1 j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧ (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
        (∀ j, Bijective (hΨ j)) ∧
        (∀ i j x, let q k := ∑ u with f1 j u = some (i, k), x.1 u
          (hpf i j x).1 = fun | none => 1 - ∑ k, q k | some k => q k) ∧
        ∀ i j, Hn.map (TopCat.ofHom (hpf i j)) = (if i = j then (1 : ℤ) else 0) • Hn.map (TopCat.ofHom (hΨ j)) := by
    obtain ⟨ψ, hΨ, hpf, h1', h2', h3', h4', h5'⟩ := hdeg1
    refine ⟨ψ, hΨ, hpf, h1', h2', h3', h4', fun i j => ?_⟩
    simpa [Matrix.one_apply] using h5' i j
  have hP1 := h3 n r hn2 m1 S1 f1 hSf1 hdeg1' P hiso hcol' hPstd
  have hPK := hP10 hP1
  exact hKF P hiso hcol' hPK

end Suspension361723.MatrixSteps
end

section
open CategoryTheory AlgebraicTopology OMA.S_mo_361723 Finset Sum Matrix Function

namespace Suspension361723.Cellular

open Classical

private def IsSimpComplex {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private def simpReal {Z : Type} [Fintype Z] (C : Finset (Finset Z)) : Set (Z → ℝ) :=
  {x | x ∈ stdSimplex ℝ Z ∧ ∃ σ ∈ C, ∀ u, 0 < x u → u ∈ σ}

private noncomputable def verts {Z : Type} (C : Finset (Finset Z)) : Finset Z :=
  C.biUnion id

private def activeReal {Z : Type} (C : Finset (Finset Z)) : Set (↥(verts C) → ℝ) :=
  {x | x ∈ stdSimplex ℝ ↥(verts C) ∧ ∃ σ ∈ C, ∀ u : ↥(verts C), 0 < x u → u.1 ∈ σ}

private def orderReal {Z : Type} (C : Finset (Finset Z)) : Set (↥C → ℝ) :=
  {x | x ∈ stdSimplex ℝ ↥C ∧ ∀ a b : ↥C, 0 < x a → 0 < x b → a.1 ⊆ b.1 ∨ b.1 ⊆ a.1}

private lemma mem_verts_of_mem {Z : Type} {C : Finset (Finset Z)} {σ : Finset Z} {v : Z}
    (hσ : σ ∈ C) (hv : v ∈ σ) : v ∈ verts C :=
  Finset.mem_biUnion.mpr ⟨σ, hσ, hv⟩

private lemma cliqueRealization_eq_simpReal {X : Type} [Fintype X] (G : SimpleGraph X)
    (F : Finset (Finset X)) (hF : ∀ s, s ∈ F ↔ s.Nonempty ∧ G.IsClique (s : Set X)) :
    cliqueRealization G = simpReal F := by
  ext x
  simp only [cliqueRealization, simpReal, Set.mem_ofPred_eq, and_congr_right_iff]
  intro hx
  constructor
  · intro hcl
    let σ : Finset X := univ.filter fun u => 0 < x u
    have hσne : σ.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hzero : ∀ u : X, x u = 0 := by
        intro u
        have hle := hx.1 u
        by_contra hne
        have hpos : 0 < x u := lt_of_le_of_ne hle (Ne.symm hne)
        have hmem : u ∈ σ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩
        rw [h] at hmem
        simp at hmem
      have hsum : ∑ u : X, x u = 0 := Finset.sum_eq_zero fun u _ => hzero u
      linarith [hx.2]
    refine ⟨σ, (hF σ).mpr ⟨hσne, ?_⟩, fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    intro v hv w hw hvw
    exact hcl v w hvw (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2
  · rintro ⟨σ, hσ, hsupp⟩ v w hvw hv hw
    exact ((hF σ).mp hσ).2 (hsupp v hv) (hsupp w hw) hvw

private noncomputable def simpReal_homeo_activeReal {Z : Type} [Fintype Z]
    (C : Finset (Finset Z)) : ↥(simpReal C) ≃ₜ ↥(activeReal C) where
  toFun x := ⟨fun u => x.1 u.1, by
    refine ⟨⟨fun u => x.2.1.1 u.1, ?_⟩, ?_⟩
    · have hzero : ∀ u : Z, u ∉ verts C → x.1 u = 0 := by
        intro u hu
        obtain ⟨σ, hσ, hsupp⟩ := x.2.2
        by_contra hne
        have hpos : 0 < x.1 u := lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne)
        exact hu (mem_verts_of_mem hσ (hsupp u hpos))
      calc ∑ u : ↥(verts C), x.1 u.1
          = ∑ u ∈ verts C, x.1 u := by
            rw [← Finset.sum_coe_sort (verts C) x.1]
        _ = ∑ u : Z, x.1 u :=
            Finset.sum_subset (Finset.subset_univ _) fun u _ hu => hzero u hu
        _ = 1 := x.2.1.2
    · obtain ⟨σ, hσ, hsupp⟩ := x.2.2
      exact ⟨σ, hσ, fun u hu => hsupp u.1 hu⟩⟩
  invFun y := ⟨fun u => if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0, by
    refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
    · dsimp only
      split_ifs with h
      · exact y.2.1.1 ⟨u, h⟩
      · exact le_rfl
    · calc ∑ u : Z, (if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0)
          = ∑ u ∈ verts C, (if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0) :=
            (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by simp [hu]).symm
        _ = ∑ u : ↥(verts C), y.1 u := by
            rw [← Finset.sum_coe_sort (verts C) (fun u => if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0)]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [u.2]
        _ = 1 := y.2.1.2
    · obtain ⟨σ, hσ, hsupp⟩ := y.2.2
      refine ⟨σ, hσ, fun u hu => ?_⟩
      by_cases h : u ∈ verts C
      · simp only [dif_pos h] at hu
        exact hsupp ⟨u, h⟩ hu
      · simp only [dif_neg h] at hu
        exact absurd hu (lt_irrefl 0)⟩
  left_inv x := by
    apply Subtype.ext
    funext u
    dsimp only
    split_ifs with h
    · rfl
    · obtain ⟨σ, hσ, hsupp⟩ := x.2.2
      symm
      by_contra hne
      have hpos : 0 < x.1 u := lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne)
      exact h (mem_verts_of_mem hσ (hsupp u hpos))
  right_inv y := by
    apply Subtype.ext
    funext u
    simp [u.2]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    exact (continuous_apply u.1).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    by_cases h : u ∈ verts C
    · simp only [dif_pos h]
      exact (continuous_apply (⟨u, h⟩ : ↥(verts C))).comp continuous_subtype_val
    · simp only [dif_neg h]
      exact continuous_const

private noncomputable def orderReal_homeo_of_facePosetIso {Z Y : Type}
    {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D)
    (he : ∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) :
    ↥(orderReal C) ≃ₜ ↥(orderReal D) where
  toFun x := ⟨fun b => x.1 (e.symm b), by
    refine ⟨⟨fun b => x.2.1.1 (e.symm b), ?_⟩, ?_⟩
    · rw [Equiv.sum_comp e.symm x.1]; exact x.2.1.2
    · intro a b ha hb
      rcases x.2.2 (e.symm a) (e.symm b) ha hb with h | h
      · left; simpa using (he (e.symm a) (e.symm b)).mp h
      · right; simpa using (he (e.symm b) (e.symm a)).mp h⟩
  invFun y := ⟨fun a => y.1 (e a), by
    refine ⟨⟨fun a => y.2.1.1 (e a), ?_⟩, ?_⟩
    · rw [Equiv.sum_comp e y.1]; exact y.2.1.2
    · intro a b ha hb
      rcases y.2.2 (e a) (e b) ha hb with h | h
      · left; exact (he a b).mpr h
      · right; exact (he b a).mpr h⟩
  left_inv x := by apply Subtype.ext; funext a; simp
  right_inv y := by apply Subtype.ext; funext b; simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
    exact (continuous_apply (e.symm b)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    exact (continuous_apply (e a)).comp continuous_subtype_val

private lemma compactSpace_orderReal {Z : Type} (C : Finset (Finset Z)) :
    CompactSpace ↥(orderReal C) := by
  have heq : orderReal C =
      stdSimplex ℝ ↥C ∩
        ⋂ (a : ↥C) (b : ↥C) (_ : ¬ (a.1 ⊆ b.1 ∨ b.1 ⊆ a.1)),
          ({x : ↥C → ℝ | x a = 0} ∪ {x : ↥C → ℝ | x b = 0}) := by
    ext x
    simp only [orderReal, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    constructor
    · rintro ⟨hx, hch⟩
      refine ⟨hx, fun a b hnc => ?_⟩
      by_cases ha : x a = 0
      · exact Or.inl ha
      · right
        by_contra hb
        have hpa : 0 < x a := lt_of_le_of_ne (hx.1 a) (Ne.symm ha)
        have hpb : 0 < x b := lt_of_le_of_ne (hx.1 b) (Ne.symm hb)
        exact hnc (hch a b hpa hpb)
    · rintro ⟨hx, hcl⟩
      refine ⟨hx, fun a b ha hb => ?_⟩
      by_contra hnc
      rcases hcl a b hnc with h | h
      · exact (ne_of_gt ha) h
      · exact (ne_of_gt hb) h
  rw [← isCompact_iff_compactSpace, heq]
  refine IsCompact.inter_right (isCompact_stdSimplex ℝ ↥C) ?_
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
  exact (isClosed_eq (continuous_apply a) continuous_const).union
    (isClosed_eq (continuous_apply b) continuous_const)

private lemma compactSpace_simpReal {Z : Type} [Fintype Z] (C : Finset (Finset Z)) :
    CompactSpace ↥(simpReal C) := by
  have heq : simpReal C =
      stdSimplex ℝ Z ∩ ⋃ σ ∈ C, ⋂ (u : Z) (_ : u ∉ σ), {x : Z → ℝ | x u = 0} := by
    ext x
    simp only [simpReal, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hx, σ, hσ, hsupp⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hne
      exact hu (hsupp u (lt_of_le_of_ne (hx.1 u) (Ne.symm hne)))
    · rintro ⟨hx, σ, hσ, hzero⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hnot
      exact (ne_of_gt hu) (hzero u hnot)
  rw [← isCompact_iff_compactSpace, heq]
  refine IsCompact.inter_right (isCompact_stdSimplex ℝ Z) ?_
  refine C.finite_toSet.isClosed_biUnion fun σ _ => isClosed_iInter fun u => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_apply u) continuous_const

private noncomputable def baryFun {Z : Type} (C : Finset (Finset Z)) (y : ↥C → ℝ)
    (v : ↥(verts C)) : ℝ :=
  ∑ a : ↥C with v.1 ∈ a.1, y a / (a.1.card : ℝ)

private lemma sum_baryFun {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (y : ↥C → ℝ) : ∑ v : ↥(verts C), baryFun C y v = ∑ a : ↥C, y a := by
  simp only [baryFun]
  have h1 : ∀ v : ↥(verts C),
      (∑ a : ↥C with v.1 ∈ a.1, y a / (a.1.card : ℝ)) =
      ∑ a : ↥C, if v.1 ∈ a.1 then y a / (a.1.card : ℝ) else 0 := by
    intro v; rw [Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun v : ↥(verts C) => v.1 ∈ a.1).card = a.1.card := by
    refine Finset.card_bij (fun (v : ↥(verts C)) _ => v.1) ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v1 _ v2 _ h; exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, mem_verts_of_mem a.2 hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  rw [hcard]
  have hne : (a.1.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hC a.1 a.2).1)
  exact mul_div_cancel₀ (y a) hne

private lemma baryFun_mem_activeReal {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (y : ↥(orderReal C)) : baryFun C y.1 ∈ activeReal C := by
  refine ⟨⟨fun v => ?_, ?_⟩, ?_⟩
  · refine Finset.sum_nonneg fun a _ => div_nonneg (y.2.1.1 a) (Nat.cast_nonneg _)
  · rw [sum_baryFun hC y.1, y.2.1.2]
  · let suppY : Finset ↥C := Finset.univ.filter fun a => 0 < y.1 a
    have hne : suppY.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hzero : ∀ a : ↥C, y.1 a = 0 := by
        intro a
        by_contra hne'
        have hpos : 0 < y.1 a := lt_of_le_of_ne (y.2.1.1 a) (Ne.symm hne')
        have hmem : a ∈ suppY := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩
        rw [h] at hmem; simp at hmem
      have hsum : ∑ a : ↥C, y.1 a = 0 := Finset.sum_eq_zero fun a _ => hzero a
      linarith [y.2.1.2]
    obtain ⟨σ, hσsupp, hσmax⟩ := Finset.exists_max_image suppY (fun a => a.1.card) hne
    have hsub_all : ∀ a ∈ suppY, a.1 ⊆ σ.1 := by
      intro a ha
      rcases y.2.2 a σ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hσsupp).2 with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hσmax a ha)).symm.subset
    refine ⟨σ.1, σ.2, fun v hv => ?_⟩
    by_contra hvnot
    have hzero : baryFun C y.1 v = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hva : v.1 ∈ a.1 := (Finset.mem_filter.mp ha).2
      have hya : y.1 a = 0 := by
        by_contra hne'
        have hpos : 0 < y.1 a := lt_of_le_of_ne (y.2.1.1 a) (Ne.symm hne')
        have ha_mem : a ∈ suppY := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩
        exact hvnot (hsub_all a ha_mem hva)
      simp [hya]
    linarith

private noncomputable def minIn {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) : ℝ :=
  (Finset.univ.filter fun v : ↥(verts C) => v.1 ∈ a.1).inf'
    (by
      obtain ⟨w, hw⟩ := (hC a.1 a.2).1
      exact ⟨⟨w, mem_verts_of_mem a.2 hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩)
    x

private noncomputable def maxOut {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) : ℝ :=
  (insert (0 : ℝ) ((Finset.univ.filter fun v : ↥(verts C) => v.1 ∉ a.1).image x)).max'
    (Finset.insert_nonempty _ _)

private noncomputable def baryInvFun {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) : ℝ :=
  (a.1.card : ℝ) * max 0 (minIn hC x a - maxOut C x a)

private lemma minIn_le {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) {v : ↥(verts C)} (hv : v.1 ∈ a.1) :
    minIn hC x a ≤ x v :=
  Finset.inf'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)

private lemma le_minIn {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) {r : ℝ} (h : ∀ v : ↥(verts C), v.1 ∈ a.1 → r ≤ x v) :
    r ≤ minIn hC x a :=
  Finset.le_inf' _ _ fun v hv => h v (Finset.mem_filter.mp hv).2

private lemma exists_minIn_eq {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) :
    ∃ v : ↥(verts C), v.1 ∈ a.1 ∧ x v = minIn hC x a := by
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.univ.filter fun v : ↥(verts C) => v.1 ∈ a.1)
    (by
      obtain ⟨w, hw⟩ := (hC a.1 a.2).1
      exact ⟨⟨w, mem_verts_of_mem a.2 hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩)
    x
  exact ⟨v, (Finset.mem_filter.mp hv).2, heq.symm⟩

private lemma zero_le_maxOut {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) : 0 ≤ maxOut C x a :=
  Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

private lemma le_maxOut {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) {v : ↥(verts C)} (hv : v.1 ∉ a.1) :
    x v ≤ maxOut C x a :=
  Finset.le_max' _ (x v) (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩))

private lemma maxOut_le {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) {r : ℝ} (hr0 : 0 ≤ r)
    (h : ∀ v : ↥(verts C), v.1 ∉ a.1 → x v ≤ r) : maxOut C x a ≤ r := by
  refine Finset.max'_le _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact hr0
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy'
    exact h v (Finset.mem_filter.mp hv).2

private lemma sum_pred_telescope :
    ∀ n : ℕ, ∀ S : Finset ℝ, S.card = n → (∀ t ∈ S, 0 < t) →
      ∑ t ∈ S, (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) =
      (insert (0 : ℝ) S).max' (Finset.insert_nonempty _ _) := by
  intro n
  induction n with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    simp
  | succ n ih =>
    intro S hcard hpos
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let M : ℝ := S.max' hSne
    have hM_mem : M ∈ S := Finset.max'_mem S hSne
    let S' : Finset ℝ := S.erase M
    have hS'card : S'.card = n := by rw [Finset.card_erase_of_mem hM_mem, hcard]; simp
    have hS'pos : ∀ t ∈ S', 0 < t := fun t ht => hpos t (Finset.mem_of_mem_erase ht)
    have hih := ih S' hS'card hS'pos
    have hfilt_M : S.filter (· < M) = S' := by
      ext t
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨htS, htlt⟩; exact ⟨ne_of_lt htlt, htS⟩
      · rintro ⟨htne, htS⟩
        exact ⟨htS, lt_of_le_of_ne (Finset.le_max' S t htS) htne⟩
    have hfilt_lt : ∀ t ∈ S', S.filter (· < t) = S'.filter (· < t) := by
      intro t ht
      have ht' := Finset.mem_erase.mp ht
      have htlt : t < M := lt_of_le_of_ne (Finset.le_max' S t ht'.2) ht'.1
      ext u
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨huS, hult⟩
        exact ⟨⟨ne_of_lt (hult.trans htlt), huS⟩, hult⟩
      · rintro ⟨⟨_, huS⟩, hult⟩
        exact ⟨huS, hult⟩
    have hmax_ins : (insert (0 : ℝ) S).max' (Finset.insert_nonempty _ _) = M := by
      refine le_antisymm ?_ (Finset.le_max' _ M (Finset.mem_insert_of_mem hM_mem))
      refine Finset.max'_le _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact le_of_lt (hpos M hM_mem)
      · exact Finset.le_max' S y hyS
    rw [← Finset.add_sum_erase S _ hM_mem, hfilt_M]
    have hsum_eq :
        ∑ t ∈ S', (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) =
        ∑ t ∈ S', (t - (insert (0 : ℝ) (S'.filter (· < t))).max' (Finset.insert_nonempty _ _)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hfilt_lt t ht]
    change (M - (insert (0 : ℝ) S').max' (Finset.insert_nonempty _ _)) +
      ∑ t ∈ S', (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) = _
    rw [hsum_eq, hih, hmax_ins]
    ring

private lemma baryInv_bary {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (y : ↥(orderReal C)) : baryInvFun hC (baryFun C y.1) = y.1 := by
  funext a
  simp only [baryInvFun]
  have hcard_pos : (0 : ℝ) < (a.1.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hC a.1 a.2).1)
  have hcard_ne : (a.1.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  by_cases hya : 0 < y.1 a
  · let S_ge : Finset ↥C := Finset.univ.filter fun b => a.1 ⊆ b.1
    let S_gt : Finset ↥C := Finset.univ.filter fun b => a.1 ⊂ b.1
    have hval_in : ∀ v : ↥(verts C), v.1 ∈ a.1 →
        (∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ)) ≤ baryFun C y.1 v := by
      intro v hv
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2 hv⟩
    have hmin_ge : (∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ)) ≤ minIn hC (baryFun C y.1) a :=
      le_minIn hC _ a hval_in
    have hmin_le : minIn hC (baryFun C y.1) a ≤ ∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ) := by
      let subSupp : Finset ↥C := Finset.univ.filter fun b => b.1 ⊂ a.1 ∧ 0 < y.1 b
      have hex_v0 : ∃ v0 : ↥(verts C), v0.1 ∈ a.1 ∧ ∀ b ∈ subSupp, v0.1 ∉ b.1 := by
        by_cases hsub : subSupp.Nonempty
        · obtain ⟨bmax, hbmax, hbmax_card⟩ := Finset.exists_max_image subSupp (fun b => b.1.card) hsub
          have hss : bmax.1 ⊂ a.1 := (Finset.mem_filter.mp hbmax).2.1
          obtain ⟨w, hwa, hwb⟩ := Finset.exists_of_ssubset hss
          refine ⟨⟨w, mem_verts_of_mem a.2 hwa⟩, hwa, fun b hb hwb' => hwb ?_⟩
          rcases y.2.2 b bmax (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hbmax).2.2 with h1 | h2
          · exact h1 hwb'
          · exact (Finset.eq_of_subset_of_card_le h2 (hbmax_card b hb)).symm.subset hwb'
        · rw [Finset.not_nonempty_iff_eq_empty] at hsub
          obtain ⟨w, hwa⟩ := (hC a.1 a.2).1
          exact ⟨⟨w, mem_verts_of_mem a.2 hwa⟩, hwa, fun b hb => by rw [hsub] at hb; simp at hb⟩
      obtain ⟨v0, hv0a, hv0not⟩ := hex_v0
      have hbv0 : baryFun C y.1 v0 = ∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ) := by
        simp only [baryFun]
        symm
        refine Finset.sum_subset ?_ ?_
        · intro b hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2 hv0a⟩
        · intro b hb hnotge_mem
          have hv0b : v0.1 ∈ b.1 := (Finset.mem_filter.mp hb).2
          have hnotge : ¬ (a.1 ⊆ b.1) := fun h =>
            hnotge_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
          have hyb : y.1 b = 0 := by
            by_contra hne'
            have hpb : 0 < y.1 b := lt_of_le_of_ne (y.2.1.1 b) (Ne.symm hne')
            rcases y.2.2 a b hya hpb with h1 | h2
            · exact hnotge h1
            · have hss : b.1 ⊂ a.1 := Finset.ssubset_iff_subset_ne.mpr
                ⟨h2, fun heq => hnotge (heq ▸ subset_rfl)⟩
              exact hv0not b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hss, hpb⟩) hv0b
          simp [hyb]
      rw [← hbv0]
      exact minIn_le hC _ a hv0a
    have hmin_eq : minIn hC (baryFun C y.1) a = ∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ) :=
      le_antisymm hmin_le hmin_ge
    have hmax_le : maxOut C (baryFun C y.1) a ≤ ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) := by
      refine maxOut_le C _ a (Finset.sum_nonneg fun b _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _)) ?_
      intro v hvnot
      simp only [baryFun]
      have hsub : (Finset.univ.filter fun b : ↥C => v.1 ∈ b.1 ∧ 0 < y.1 b) ⊆ S_gt := by
        intro b hb
        have hb' := (Finset.mem_filter.mp hb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
        rcases y.2.2 a b hya hb'.2 with h1 | h2
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨h1, fun heq => hvnot (heq ▸ hb'.1)⟩
        · exact absurd (h2 hb'.1) hvnot
      calc ∑ b : ↥C with v.1 ∈ b.1, y.1 b / (b.1.card : ℝ)
          = ∑ b : ↥C with v.1 ∈ b.1 ∧ 0 < y.1 b, y.1 b / (b.1.card : ℝ) := by
            symm
            refine Finset.sum_subset (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) ?_
            intro b hb hnot
            have hnotpos : ¬ (0 < y.1 b) := fun hp =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩)
            have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
            simp [hy0]
        _ ≤ ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
    have hmax_ge : (∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ)) ≤ maxOut C (baryFun C y.1) a := by
      let supSupp : Finset ↥C := Finset.univ.filter fun b => a.1 ⊂ b.1 ∧ 0 < y.1 b
      by_cases hsup : supSupp.Nonempty
      · obtain ⟨bmin, hbmin, hbmin_card⟩ := Finset.exists_min_image supSupp (fun b => b.1.card) hsup
        have hss : a.1 ⊂ bmin.1 := (Finset.mem_filter.mp hbmin).2.1
        obtain ⟨w, hwb, hwa⟩ := Finset.exists_of_ssubset hss
        let v1 : ↥(verts C) := ⟨w, mem_verts_of_mem bmin.2 hwb⟩
        have hle_v1 : ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) ≤ baryFun C y.1 v1 := by
          have hsub : supSupp ⊆ Finset.univ.filter fun b : ↥C => v1.1 ∈ b.1 := by
            intro b hb
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
            rcases y.2.2 bmin b (Finset.mem_filter.mp hbmin).2.2 (Finset.mem_filter.mp hb).2.2 with h1 | h2
            · exact h1 hwb
            · exact (Finset.eq_of_subset_of_card_le h2 (hbmin_card b hb)).symm.subset hwb
          calc ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ)
              = ∑ b ∈ supSupp, y.1 b / (b.1.card : ℝ) := by
                symm
                refine Finset.sum_subset (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) ?_
                intro b hb hnot
                have hnotpos : ¬ (0 < y.1 b) := fun hp =>
                  hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩)
                have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
                simp [hy0]
            _ ≤ baryFun C y.1 v1 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
        exact hle_v1.trans (le_maxOut C _ a hwa)
      · rw [Finset.not_nonempty_iff_eq_empty] at hsup
        have hsum0 : ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          have hnotpos : ¬ (0 < y.1 b) := fun hp => by
            have hm : b ∈ supSupp := Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩
            rw [hsup] at hm; simp at hm
          have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
          simp [hy0]
        rw [hsum0]
        exact zero_le_maxOut C _ a
    have hmax_eq : maxOut C (baryFun C y.1) a = ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) :=
      le_antisymm hmax_le hmax_ge
    have hS_eq : S_ge = insert a S_gt := by
      ext b
      simp only [S_ge, S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases eq_or_ssubset_of_subset h with heq | hss
        · exact Or.inl (Subtype.ext heq.symm)
        · exact Or.inr hss
      · rintro (rfl | hss)
        · exact subset_rfl
        · exact hss.subset
    have ha_not : a ∉ S_gt := by simp [S_gt]
    rw [hmin_eq, hmax_eq, hS_eq, Finset.sum_insert ha_not]
    have hdiff : y.1 a / (a.1.card : ℝ) + ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) -
        ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) = y.1 a / (a.1.card : ℝ) := by ring
    rw [hdiff, max_eq_right (div_nonneg (le_of_lt hya) (le_of_lt hcard_pos)),
      mul_div_cancel₀ _ hcard_ne]
  · have hya0 : y.1 a = 0 := le_antisymm (le_of_not_gt hya) (y.2.1.1 a)
    rw [hya0]
    suffices hle : minIn hC (baryFun C y.1) a ≤ maxOut C (baryFun C y.1) a by
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
    let supSupp : Finset ↥C := Finset.univ.filter fun b => a.1 ⊆ b.1 ∧ 0 < y.1 b
    by_cases hsup : supSupp.Nonempty
    · obtain ⟨bmin, hbmin, hbmin_card⟩ := Finset.exists_min_image supSupp (fun b => b.1.card) hsup
      have hsub_ab : a.1 ⊆ bmin.1 := (Finset.mem_filter.mp hbmin).2.1
      have hne_ab : a.1 ≠ bmin.1 := by
        intro heq
        have : a = bmin := Subtype.ext heq
        subst this
        exact absurd (Finset.mem_filter.mp hbmin).2.2 (by linarith)
      have hss_ab : a.1 ⊂ bmin.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ab, hne_ab⟩
      obtain ⟨w1, hw1b, hw1a⟩ := Finset.exists_of_ssubset hss_ab
      let v1 : ↥(verts C) := ⟨w1, mem_verts_of_mem bmin.2 hw1b⟩
      let subSupp : Finset ↥C := Finset.univ.filter fun b => b.1 ⊂ bmin.1 ∧ 0 < y.1 b
      have hex_v0 : ∃ v0 : ↥(verts C), v0.1 ∈ a.1 ∧ ∀ b ∈ subSupp, v0.1 ∉ b.1 := by
        by_cases hsub : subSupp.Nonempty
        · obtain ⟨bmax, hbmax, hbmax_card⟩ := Finset.exists_max_image subSupp (fun b => b.1.card) hsub
          have hnot_sub : ¬ (a.1 ⊆ bmax.1) := by
            intro h
            have hmem : bmax ∈ supSupp := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp hbmax).2.2⟩
            have hle_c := hbmin_card bmax hmem
            have hlt_c := Finset.card_lt_card (Finset.mem_filter.mp hbmax).2.1
            omega
          obtain ⟨w0, hw0a, hw0b⟩ := Finset.not_subset.mp hnot_sub
          refine ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, fun b hb hw0b' => hw0b ?_⟩
          rcases y.2.2 b bmax (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hbmax).2.2 with h1 | h2
          · exact h1 hw0b'
          · exact (Finset.eq_of_subset_of_card_le h2 (hbmax_card b hb)).symm.subset hw0b'
        · rw [Finset.not_nonempty_iff_eq_empty] at hsub
          obtain ⟨w0, hw0a⟩ := (hC a.1 a.2).1
          exact ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, fun b hb => by rw [hsub] at hb; simp at hb⟩
      obtain ⟨v0, hv0a, hv0not⟩ := hex_v0
      have hbv0_le_bv1 : baryFun C y.1 v0 ≤ baryFun C y.1 v1 := by
        simp only [baryFun]
        have hsub : (Finset.univ.filter fun b : ↥C => v0.1 ∈ b.1 ∧ 0 < y.1 b) ⊆
            (Finset.univ.filter fun b : ↥C => v1.1 ∈ b.1) := by
          intro b hb
          have hb' := (Finset.mem_filter.mp hb).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
          rcases y.2.2 bmin b (Finset.mem_filter.mp hbmin).2.2 hb'.2 with h1 | h2
          · exact h1 hw1b
          · rcases eq_or_ssubset_of_subset h2 with heq | hss
            · rw [heq]; exact hw1b
            · exact absurd hb'.1 (hv0not b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hss, hb'.2⟩))
        calc ∑ b : ↥C with v0.1 ∈ b.1, y.1 b / (b.1.card : ℝ)
            = ∑ b : ↥C with v0.1 ∈ b.1 ∧ 0 < y.1 b, y.1 b / (b.1.card : ℝ) := by
              symm
              refine Finset.sum_subset (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) ?_
              intro b hb hnot
              have hnotpos : ¬ (0 < y.1 b) := fun hp =>
                hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩)
              have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
              simp [hy0]
          _ ≤ ∑ b : ↥C with v1.1 ∈ b.1, y.1 b / (b.1.card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
      exact (minIn_le hC _ a hv0a).trans (hbv0_le_bv1.trans (le_maxOut C _ a hw1a))
    · rw [Finset.not_nonempty_iff_eq_empty] at hsup
      let allSupp : Finset ↥C := Finset.univ.filter fun b => 0 < y.1 b
      have hex_zero : ∃ v0 : ↥(verts C), v0.1 ∈ a.1 ∧ baryFun C y.1 v0 = 0 := by
        by_cases hall : allSupp.Nonempty
        · obtain ⟨bmax, hbmax, hbmax_card⟩ := Finset.exists_max_image allSupp (fun b => b.1.card) hall
          have hnot_sub : ¬ (a.1 ⊆ bmax.1) := by
            intro h
            have hm : bmax ∈ supSupp := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp hbmax).2⟩
            rw [hsup] at hm; simp at hm
          obtain ⟨w0, hw0a, hw0b⟩ := Finset.not_subset.mp hnot_sub
          refine ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, ?_⟩
          refine Finset.sum_eq_zero fun b hb => ?_
          have hyb : y.1 b = 0 := by
            by_contra hne'
            have hpb : 0 < y.1 b := lt_of_le_of_ne (y.2.1.1 b) (Ne.symm hne')
            rcases y.2.2 b bmax hpb (Finset.mem_filter.mp hbmax).2 with h1 | h2
            · exact hw0b (h1 (Finset.mem_filter.mp hb).2)
            · have heq := Finset.eq_of_subset_of_card_le h2 (hbmax_card b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpb⟩))
              exact hw0b (heq.symm.subset (Finset.mem_filter.mp hb).2)
          simp [hyb]
        · rw [Finset.not_nonempty_iff_eq_empty] at hall
          obtain ⟨w0, hw0a⟩ := (hC a.1 a.2).1
          refine ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, ?_⟩
          refine Finset.sum_eq_zero fun b _ => ?_
          have hnotpos : ¬ (0 < y.1 b) := fun hp => by
            have hm : b ∈ allSupp := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hp⟩
            rw [hall] at hm; simp at hm
          have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
          simp [hy0]
      obtain ⟨v0, hv0a, hv0z⟩ := hex_zero
      calc minIn hC (baryFun C y.1) a ≤ baryFun C y.1 v0 := minIn_le hC _ a hv0a
        _ = 0 := hv0z
        _ ≤ maxOut C (baryFun C y.1) a := zero_le_maxOut C _ a

private lemma bary_baryInv {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(activeReal C)) : baryFun C (baryInvFun hC x.1) = x.1 := by
  funext v
  obtain ⟨σ, hσC, hσsupp⟩ := x.2.2
  let S : Finset ℝ := (Finset.univ.image x.1).filter fun t => 0 < t ∧ t ≤ x.1 v
  let U : ℝ → Finset Z := fun t => (Finset.univ.filter fun u : ↥(verts C) => t ≤ x.1 u).image Subtype.val
  have hU_mem : ∀ t ∈ S, U t ∈ C := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨u0, _, hu0⟩ := Finset.mem_image.mp ht'.1
    have hUne : (U t).Nonempty :=
      ⟨u0.1, Finset.mem_image.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, le_of_eq hu0.symm⟩, rfl⟩⟩
    have hUsub : U t ⊆ σ := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact hσsupp u (lt_of_lt_of_le ht'.2.1 (Finset.mem_filter.mp hu).2)
    exact (hC σ hσC).2 (U t) hUsub hUne
  have hterm_eq : ∀ a : ↥C, baryInvFun hC x.1 a / (a.1.card : ℝ) = max 0 (minIn hC x.1 a - maxOut C x.1 a) := by
    intro a
    simp only [baryInvFun]
    have hne : (a.1.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hC a.1 a.2).1)
    exact mul_div_cancel_left₀ _ hne
  simp only [baryFun, hterm_eq]
  let A_pos : Finset ↥C := Finset.univ.filter fun a => v.1 ∈ a.1 ∧ maxOut C x.1 a < minIn hC x.1 a
  have hsum_restrict :
      (∑ a : ↥C with v.1 ∈ a.1, max 0 (minIn hC x.1 a - maxOut C x.1 a)) =
      ∑ a ∈ A_pos, (minIn hC x.1 a - maxOut C x.1 a) := by
    calc (∑ a : ↥C with v.1 ∈ a.1, max 0 (minIn hC x.1 a - maxOut C x.1 a))
        = ∑ a ∈ A_pos, max 0 (minIn hC x.1 a - maxOut C x.1 a) := by
          symm
          refine Finset.sum_subset (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2.1⟩) ?_
          intro a ha hnot
          have hle : minIn hC x.1 a ≤ maxOut C x.1 a := by
            by_contra hlt
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2, lt_of_not_ge hlt⟩)
          exact max_eq_left (sub_nonpos.mpr hle)
      _ = ∑ a ∈ A_pos, (minIn hC x.1 a - maxOut C x.1 a) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          exact max_eq_right (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp ha).2.2))
  rw [hsum_restrict]
  have hU_min : ∀ (t : ℝ) (ht : t ∈ S), minIn hC x.1 ⟨U t, hU_mem t ht⟩ = t := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨u0, _, hu0⟩ := Finset.mem_image.mp ht'.1
    refine le_antisymm ?_ ?_
    · have hu0_mem : u0.1 ∈ U t :=
        Finset.mem_image.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, le_of_eq hu0.symm⟩, rfl⟩
      calc minIn hC x.1 ⟨U t, hU_mem t ht⟩ ≤ x.1 u0 := minIn_le hC x.1 ⟨U t, hU_mem t ht⟩ hu0_mem
        _ = t := hu0
    · refine le_minIn hC x.1 ⟨U t, hU_mem t ht⟩ fun u hu => ?_
      obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hu
      have : u' = u := Subtype.ext heq
      subst this
      exact (Finset.mem_filter.mp hu').2
  have hU_max : ∀ (t : ℝ) (ht : t ∈ S), maxOut C x.1 ⟨U t, hU_mem t ht⟩ =
      (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _) := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    refine le_antisymm ?_ ?_
    · refine maxOut_le C x.1 ⟨U t, hU_mem t ht⟩ (Finset.le_max' _ 0 (Finset.mem_insert_self _ _)) ?_
      intro u hu_not
      have hult : x.1 u < t := by
        by_contra hge
        exact hu_not (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_of_not_gt hge⟩, rfl⟩)
      by_cases hupos : 0 < x.1 u
      · refine Finset.le_max' _ (x.1 u) (Finset.mem_insert_of_mem ?_)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u),
          hupos, (le_of_lt hult).trans ht'.2.2⟩, hult⟩
      · have hu0 : x.1 u = 0 := le_antisymm (le_of_not_gt hupos) (x.2.1.1 u)
        rw [hu0]
        exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
    · refine Finset.max'_le _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact zero_le_maxOut C x.1 _
      · have hy'' := Finset.mem_filter.mp hy'
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy''.1).1
        refine le_maxOut C x.1 ⟨U t, hU_mem t ht⟩ ?_
        intro hu_mem
        obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hu_mem
        have : u' = u := Subtype.ext heq
        subst this
        exact absurd (Finset.mem_filter.mp hu').2 (not_le.mpr hy''.2)
  have hbij_sum :
      ∑ a ∈ A_pos, (minIn hC x.1 a - maxOut C x.1 a) =
      ∑ t ∈ S, (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) := by
    refine Finset.sum_bij (fun a _ => minIn hC x.1 a) ?_ ?_ ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      obtain ⟨u0, _, hu0⟩ := exists_minIn_eq hC x.1 a
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u0, Finset.mem_univ u0, hu0⟩, ?_, ?_⟩
      · exact lt_of_le_of_lt (zero_le_maxOut C x.1 a) ha'.2.2
      · exact minIn_le hC x.1 a ha'.2.1
    · intro a1 ha1 a2 ha2 heq
      have ha1' := (Finset.mem_filter.mp ha1).2
      have ha2' := (Finset.mem_filter.mp ha2).2
      apply Subtype.ext
      ext w
      constructor
      · intro hw
        let u : ↥(verts C) := ⟨w, mem_verts_of_mem a1.2 hw⟩
        have hge : minIn hC x.1 a2 ≤ x.1 u := heq ▸ minIn_le hC x.1 a1 hw
        by_contra hnot
        exact absurd (hge.trans (le_maxOut C x.1 a2 hnot)) (not_le.mpr ha2'.2)
      · intro hw
        let u : ↥(verts C) := ⟨w, mem_verts_of_mem a2.2 hw⟩
        have hge : minIn hC x.1 a1 ≤ x.1 u := heq.symm ▸ minIn_le hC x.1 a2 hw
        by_contra hnot
        exact absurd (hge.trans (le_maxOut C x.1 a1 hnot)) (not_le.mpr ha1'.2)
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      let a : ↥C := ⟨U t, hU_mem t ht⟩
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_, ?_⟩, hU_min t ht⟩
      · exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ht'.2.2⟩, rfl⟩
      · rw [hU_min t ht, hU_max t ht, Finset.max'_lt_iff]
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact ht'.2.1
        · exact (Finset.mem_filter.mp hy').2
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      let t := minIn hC x.1 a
      have htS : t ∈ S := by
        obtain ⟨u0, _, hu0⟩ := exists_minIn_eq hC x.1 a
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u0, Finset.mem_univ u0, hu0⟩,
          lt_of_le_of_lt (zero_le_maxOut C x.1 a) ha'.2.2, minIn_le hC x.1 a ha'.2.1⟩
      have ha_eq : a = ⟨U t, hU_mem t htS⟩ := by
        apply Subtype.ext
        ext w
        constructor
        · intro hw
          exact Finset.mem_image.mpr ⟨⟨w, mem_verts_of_mem a.2 hw⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, minIn_le hC x.1 a hw⟩, rfl⟩
        · intro hw
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          by_contra hnot
          exact absurd ((Finset.mem_filter.mp hu).2.trans (le_maxOut C x.1 a hnot)) (not_le.mpr ha'.2.2)
      rw [ha_eq, hU_min t htS, hU_max t htS]
  rw [hbij_sum, sum_pred_telescope S.card S rfl (fun t ht => (Finset.mem_filter.mp ht).2.1)]
  by_cases hvpos : 0 < x.1 v
  · have hxvS : x.1 v ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), hvpos, le_rfl⟩
    refine le_antisymm ?_ (Finset.le_max' _ (x.1 v) (Finset.mem_insert_of_mem hxvS))
    refine Finset.max'_le _ _ _ fun y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact le_of_lt hvpos
    · exact (Finset.mem_filter.mp hyS).2.2
  · have hv0 : x.1 v = 0 := le_antisymm (le_of_not_gt hvpos) (x.2.1.1 v)
    have hS_empty : S = ∅ := by
      ext t
      simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩
      linarith
    rw [hS_empty, hv0]
    simp

private lemma baryInv_mem_orderReal {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(activeReal C)) : baryInvFun hC x.1 ∈ orderReal C := by
  refine ⟨⟨fun a => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _), ?_⟩, ?_⟩
  · calc ∑ a : ↥C, baryInvFun hC x.1 a
        = ∑ v : ↥(verts C), baryFun C (baryInvFun hC x.1) v := (sum_baryFun hC _).symm
      _ = ∑ v : ↥(verts C), x.1 v := by rw [bary_baryInv hC x]
      _ = 1 := x.2.1.2
  · intro a b ha hb
    by_contra hnc
    push Not at hnc
    obtain ⟨w1, hw1a, hw1b⟩ := Finset.not_subset.mp hnc.1
    obtain ⟨w2, hw2b, hw2a⟩ := Finset.not_subset.mp hnc.2
    have ha_lt : maxOut C x.1 a < minIn hC x.1 a := by
      simp only [baryInvFun] at ha
      have hpos : 0 < max 0 (minIn hC x.1 a - maxOut C x.1 a) :=
        pos_of_mul_pos_right ha (Nat.cast_nonneg _)
      by_contra hle
      have : max 0 (minIn hC x.1 a - maxOut C x.1 a) = 0 :=
        max_eq_left (sub_nonpos.mpr (le_of_not_gt hle))
      linarith
    have hb_lt : maxOut C x.1 b < minIn hC x.1 b := by
      simp only [baryInvFun] at hb
      have hpos : 0 < max 0 (minIn hC x.1 b - maxOut C x.1 b) :=
        pos_of_mul_pos_right hb (Nat.cast_nonneg _)
      by_contra hle
      have : max 0 (minIn hC x.1 b - maxOut C x.1 b) = 0 :=
        max_eq_left (sub_nonpos.mpr (le_of_not_gt hle))
      linarith
    let v1 : ↥(verts C) := ⟨w1, mem_verts_of_mem a.2 hw1a⟩
    let v2 : ↥(verts C) := ⟨w2, mem_verts_of_mem b.2 hw2b⟩
    have h1 : x.1 v2 < x.1 v1 :=
      lt_of_le_of_lt (le_maxOut C x.1 a hw2a) (lt_of_lt_of_le ha_lt (minIn_le hC x.1 a hw1a))
    have h2 : x.1 v1 < x.1 v2 :=
      lt_of_le_of_lt (le_maxOut C x.1 b hw1b) (lt_of_lt_of_le hb_lt (minIn_le hC x.1 b hw2b))
    linarith

private noncomputable def orderReal_homeo_activeReal {Z : Type} {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) : ↥(orderReal C) ≃ₜ ↥(activeReal C) := by
  haveI : CompactSpace ↥(orderReal C) := compactSpace_orderReal C
  let e : ↥(orderReal C) ≃ ↥(activeReal C) :=
    { toFun := fun y => ⟨baryFun C y.1, baryFun_mem_activeReal hC y⟩
      invFun := fun x => ⟨baryInvFun hC x.1, baryInv_mem_orderReal hC x⟩
      left_inv := fun y => Subtype.ext (baryInv_bary hC y)
      right_inv := fun x => Subtype.ext (bary_baryInv hC x) }
  have hcont : Continuous e := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp continuous_subtype_val).div_const _
  exact hcont.homeoOfEquivCompactToT2 (f := e)

private lemma isSimpComplex_collapse {Z : Type} {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    IsSimpComplex ((C.erase σ).erase τ) := by
  intro s hs
  have hs' := Finset.mem_erase.mp hs
  have hs'' := Finset.mem_erase.mp hs'.2
  refine ⟨(hC s hs''.2).1, fun t hts ht => ?_⟩
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hC s hs''.2).2 t hts ht⟩⟩
  · intro htτ
    subst htτ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs'.1 rfl
    · exact hs''.1 (hfree s hs''.2 hss)
  · intro htσ
    subst htσ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs''.1 rfl
    · exact hss.ne' (hfree s hs''.2 (hτσ.trans hss))

private lemma orderReal_hequiv_of_collapse {Z : Type} {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hσ : σ ∈ C) (hτ : τ ∈ C) (hτσ : τ ⊂ σ) (hcard : σ.card = τ.card + 1)
    (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(orderReal C) ↥(orderReal ((C.erase σ).erase τ))) := by
  let C' := (C.erase σ).erase τ
  have hC' : IsSimpComplex C' := isSimpComplex_collapse hC hτσ hfree
  have hC'sub : C' ⊆ C := fun s hs => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
  have hverts_sub : verts C' ⊆ verts C := by
    intro w hw
    obtain ⟨s, hs, hws⟩ := Finset.mem_biUnion.mp hw
    exact mem_verts_of_mem (hC'sub hs) hws

  let subReal : Set (↥(verts C) → ℝ) :=
    {x | x ∈ stdSimplex ℝ ↥(verts C) ∧ ∃ ρ ∈ C', ∀ u : ↥(verts C), 0 < x u → u.1 ∈ ρ}
  have hsub_homeo : ↥subReal ≃ₜ ↥(activeReal C') :=
    { toFun := fun x => ⟨fun u => x.1 ⟨u.1, hverts_sub u.2⟩, by
        refine ⟨⟨fun u => x.2.1.1 _, ?_⟩, ?_⟩
        · have hzero : ∀ u : ↥(verts C), u.1 ∉ verts C' → x.1 u = 0 := by
            intro u hu
            obtain ⟨ρ, hρ, hsupp⟩ := x.2.2
            by_contra hne
            exact hu (mem_verts_of_mem hρ (hsupp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))))
          have hbij : ∑ u : ↥(verts C'), x.1 ⟨u.1, hverts_sub u.2⟩ =
              ∑ u : ↥(verts C) with u.1 ∈ verts C', x.1 u := by
            refine Finset.sum_bij (fun u _ => ⟨u.1, hverts_sub u.2⟩) ?_ ?_ ?_ ?_
            · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
            · intro u1 _ u2 _ h; exact Subtype.ext (congrArg (fun z : ↥(verts C) => z.1) h)
            · intro u hu; exact ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [hbij]
          calc ∑ u : ↥(verts C) with u.1 ∈ verts C', x.1 u
              = ∑ u : ↥(verts C), x.1 u :=
                Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu =>
                  hzero u (fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))
            _ = 1 := x.2.1.2
        · obtain ⟨ρ, hρ, hsupp⟩ := x.2.2
          exact ⟨ρ, hρ, fun u hu => hsupp ⟨u.1, hverts_sub u.2⟩ hu⟩⟩
      invFun := fun y => ⟨fun u => if h : u.1 ∈ verts C' then y.1 ⟨u.1, h⟩ else 0, by
        refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
        · dsimp only
          split_ifs with h
          · exact y.2.1.1 ⟨u.1, h⟩
          · exact le_rfl
        · calc ∑ u : ↥(verts C), (if h : u.1 ∈ verts C' then y.1 ⟨u.1, h⟩ else 0)
              = ∑ u : ↥(verts C) with u.1 ∈ verts C', (if h : u.1 ∈ verts C' then y.1 ⟨u.1, h⟩ else 0) :=
                (Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => by
                  have hnot : u.1 ∉ verts C' := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
                  simp [hnot]).symm
            _ = ∑ u : ↥(verts C'), y.1 u := by
                symm
                refine Finset.sum_bij (fun u _ => ⟨u.1, hverts_sub u.2⟩) ?_ ?_ ?_ ?_
                · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
                · intro u1 _ u2 _ h; exact Subtype.ext (congrArg (fun z : ↥(verts C) => z.1) h)
                · intro u hu; exact ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩
                · intro u _; simp [u.2]
            _ = 1 := y.2.1.2
        · obtain ⟨ρ, hρ, hsupp⟩ := y.2.2
          refine ⟨ρ, hρ, fun u hu => ?_⟩
          by_cases h : u.1 ∈ verts C'
          · simp only [dif_pos h] at hu
            exact hsupp ⟨u.1, h⟩ hu
          · simp only [dif_neg h] at hu
            exact absurd hu (lt_irrefl 0)⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext u
        dsimp only
        split_ifs with h
        · rfl
        · obtain ⟨ρ, hρ, hsupp⟩ := x.2.2
          symm
          by_contra hne
          exact h (mem_verts_of_mem hρ (hsupp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))))
      right_inv := fun y => by apply Subtype.ext; funext u; simp [u.2]
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
        exact (continuous_apply (⟨u.1, hverts_sub u.2⟩ : ↥(verts C))).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
        by_cases h : u.1 ∈ verts C'
        · simp only [dif_pos h]
          exact (continuous_apply (⟨u.1, h⟩ : ↥(verts C'))).comp continuous_subtype_val
        · simp only [dif_neg h]
          exact continuous_const }

  have hsdiff_card : (σ \ τ).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hτσ.subset]; omega
  obtain ⟨v, hv_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card
  have hv_mem : v ∈ σ \ τ := hv_sdiff ▸ Finset.mem_singleton_self v
  have hvσ : v ∈ σ := (Finset.mem_sdiff.mp hv_mem).1
  have hvτ : v ∉ τ := (Finset.mem_sdiff.mp hv_mem).2
  have hσ_eq : σ = insert v τ := by
    ext w
    simp only [Finset.mem_insert]
    constructor
    · intro hw
      by_cases hwτ : w ∈ τ
      · exact Or.inr hwτ
      · left
        have : w ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hw, hwτ⟩
        rw [hv_sdiff] at this
        exact Finset.mem_singleton.mp this
    · rintro (rfl | hwτ)
      · exact hvσ
      · exact hτσ.subset hwτ
  have hτne : τ.Nonempty := (hC τ hτ).1
  let τV : Finset ↥(verts C) := Finset.univ.filter fun u => u.1 ∈ τ
  have hτVne : τV.Nonempty := by
    obtain ⟨w, hw⟩ := hτne
    exact ⟨⟨w, mem_verts_of_mem hτ hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have hτVcard : τV.card = τ.card := by
    refine Finset.card_bij (fun (u : ↥(verts C)) _ => u.1) ?_ ?_ ?_
    · intro u hu; exact (Finset.mem_filter.mp hu).2
    · intro u1 _ u2 _ h; exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, mem_verts_of_mem hτ hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  let vV : ↥(verts C) := ⟨v, mem_verts_of_mem hσ hvσ⟩

  let mFun : ↥(activeReal C) → ℝ := fun x => τV.inf' hτVne (fun u => x.1 u)
  have hmFun_cont : Continuous mFun := by
    have hall : ∀ s : Finset ↥(verts C), ∀ hs : s.Nonempty,
        Continuous fun x : ↥(activeReal C) => s.inf' hs fun u => x.1 u := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · have heq : (fun x : ↥(activeReal C) => (insert a s).inf' (Finset.insert_nonempty a s) fun u => x.1 u) =
              fun x => min (x.1 a) (s.inf' hs fun u => x.1 u) := by
            funext x; exact Finset.inf'_insert hs (fun u => x.1 u)
          rw [heq]
          exact ((continuous_apply a).comp continuous_subtype_val).min (ih hs)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          have heq : (fun x : ↥(activeReal C) => (insert a (∅ : Finset ↥(verts C))).inf' (Finset.insert_nonempty a ∅) fun u => x.1 u) =
              fun x => x.1 a := by
            funext x
            exact Finset.inf'_singleton (f := fun u : ↥(verts C) => x.1 u)
          rw [heq]
          exact (continuous_apply a).comp continuous_subtype_val
    exact hall τV hτVne
  have hm_nonneg : ∀ x : ↥(activeReal C), 0 ≤ mFun x := fun x =>
    Finset.le_inf' _ _ fun u _ => x.2.1.1 u
  have hm_le : ∀ x : ↥(activeReal C), ∀ u : ↥(verts C), u.1 ∈ τ → mFun x ≤ x.1 u := fun x u hu =>
    Finset.inf'_le (fun u => x.1 u) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

  let Hval : unitInterval × ↥(activeReal C) → ↥(verts C) → ℝ := fun p u =>
    if u.1 ∈ τ then p.2.1 u - (p.1 : ℝ) * mFun p.2
    else if u.1 = v then p.2.1 u + (p.1 : ℝ) * (τ.card : ℝ) * mFun p.2
    else p.2.1 u
  have hH_mem : ∀ p : unitInterval × ↥(activeReal C), Hval p ∈ activeReal C := by
    intro ⟨t, x⟩
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
    · dsimp only [Hval]
      split_ifs with h1 h2
      · have hle : (t : ℝ) * mFun x ≤ mFun x := mul_le_of_le_one_left (hm_nonneg x) ht1
        linarith [hm_le x u h1]
      · have hmul : 0 ≤ (t : ℝ) * (τ.card : ℝ) * mFun x :=
          mul_nonneg (mul_nonneg ht0 (Nat.cast_nonneg _)) (hm_nonneg x)
        linarith [x.2.1.1 u]
      · exact x.2.1.1 u
    · have hsum_split :
          (∑ u : ↥(verts C), Hval (t, x) u) =
          (∑ u : ↥(verts C), x.1 u) +
          (∑ u : ↥(verts C),
            if u.1 ∈ τ then -((t : ℝ) * mFun x)
            else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [Hval]
        split_ifs <;> ring
      rw [hsum_split, x.2.1.2]
      have hzero_delta :
          (∑ u : ↥(verts C),
            if u.1 ∈ τ then -((t : ℝ) * mFun x)
            else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
            else 0) = 0 := by
        have hdisj : Disjoint τV ({vV} : Finset ↥(verts C)) := by
          rw [Finset.disjoint_singleton_right]
          intro h
          exact hvτ (Finset.mem_filter.mp h).2
        have hsub_zero : ∀ u : ↥(verts C), u ∉ τV ∪ {vV} →
            (if u.1 ∈ τ then -((t : ℝ) * mFun x)
             else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
             else 0) = 0 := by
          intro u hu
          have h1 : u.1 ∉ τ := fun h => hu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))
          have h2 : u.1 ≠ v := fun h => hu (Finset.mem_union_right _ (Finset.mem_singleton.mpr (Subtype.ext h)))
          simp [h1, h2]
        rw [← Finset.sum_subset (Finset.subset_univ (τV ∪ {vV})) (fun u _ hu => hsub_zero u hu)]
        rw [Finset.sum_union hdisj, Finset.sum_singleton]
        have hs1 : ∑ u ∈ τV,
            (if u.1 ∈ τ then -((t : ℝ) * mFun x)
             else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
             else 0) = -((τ.card : ℝ) * ((t : ℝ) * mFun x)) := by
          calc ∑ u ∈ τV, (if u.1 ∈ τ then -((t : ℝ) * mFun x)
                else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x else 0)
              = ∑ _u ∈ τV, -((t : ℝ) * mFun x) := by
                refine Finset.sum_congr rfl fun u hu => ?_
                rw [if_pos (Finset.mem_filter.mp hu).2]
            _ = (τV.card : ℝ) * -((t : ℝ) * mFun x) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = -((τ.card : ℝ) * ((t : ℝ) * mFun x)) := by rw [hτVcard]; ring
        rw [hs1, if_neg hvτ, if_pos rfl]
        ring
      rw [hzero_delta, add_zero]
    · by_cases hm0 : mFun x = 0
      · have heq : Hval (t, x) = x.1 := by
          funext u; dsimp only [Hval]; rw [hm0]; split_ifs <;> ring
        rw [heq]; exact x.2.2
      · have hmpos : 0 < mFun x := lt_of_le_of_ne (hm_nonneg x) (Ne.symm hm0)
        obtain ⟨ρ, hρC, hρsupp⟩ := x.2.2
        have hτρ : τ ⊆ ρ := fun w hw =>
          hρsupp ⟨w, mem_verts_of_mem hτ hw⟩ (lt_of_lt_of_le hmpos (hm_le x ⟨w, mem_verts_of_mem hτ hw⟩ hw))
        have hρ_le_σ : ρ ⊆ σ := by
          rcases eq_or_ssubset_of_subset hτρ with rfl | hss
          · exact hτσ.subset
          · rw [hfree ρ hρC hss]
        refine ⟨σ, hσ, fun u hu => ?_⟩
        dsimp only [Hval] at hu
        split_ifs at hu with h1 h2
        · exact hτσ.subset h1
        · rw [h2]; exact hvσ
        · exact hρ_le_σ (hρsupp u hu)
  have hH_one_mem : ∀ x : ↥(activeReal C), Hval (1, x) ∈ subReal := by
    intro x
    have hact := hH_mem (1, x)
    refine ⟨hact.1, ?_⟩
    by_cases hm0 : mFun x = 0
    · have heq : Hval (1, x) = x.1 := by
        funext u; dsimp only [Hval]; rw [hm0]; split_ifs <;> ring
      rw [heq]
      obtain ⟨u0, hu0, hxu0⟩ := Finset.exists_mem_eq_inf' hτVne (fun u => x.1 u)
      have hxu0_zero : x.1 u0 = 0 := by
        have : mFun x = x.1 u0 := hxu0
        linarith
      obtain ⟨ρ, hρC, hρsupp⟩ := x.2.2
      let ρ' : Finset Z := ρ.erase u0.1
      have hρ'sub : ρ' ⊆ ρ := Finset.erase_subset _ _
      have hρ'supp : ∀ u : ↥(verts C), 0 < x.1 u → u.1 ∈ ρ' := by
        intro u hu
        refine Finset.mem_erase.mpr ⟨?_, hρsupp u hu⟩
        intro heq'
        have : u = u0 := Subtype.ext heq'
        subst this
        linarith
      have hρ'ne : ρ'.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hz : ∀ u : ↥(verts C), x.1 u = 0 := by
          intro u; by_contra hne
          have hmem := hρ'supp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))
          rw [h] at hmem; simp at hmem
        have hsum : ∑ u : ↥(verts C), x.1 u = 0 := Finset.sum_eq_zero fun u _ => hz u
        linarith [x.2.1.2]
      have hρ'C : ρ' ∈ C := (hC ρ hρC).2 ρ' hρ'sub hρ'ne
      have hu0τ : u0.1 ∈ τ := (Finset.mem_filter.mp hu0).2
      have hρ'ne_τ : ρ' ≠ τ := fun h => (Finset.notMem_erase u0.1 ρ) (show u0.1 ∈ ρ' from h.symm ▸ hu0τ)
      have hρ'ne_σ : ρ' ≠ σ := fun h => (Finset.notMem_erase u0.1 ρ) (show u0.1 ∈ ρ' from h.symm ▸ hτσ.subset hu0τ)
      exact ⟨ρ', Finset.mem_erase.mpr ⟨hρ'ne_τ, Finset.mem_erase.mpr ⟨hρ'ne_σ, hρ'C⟩⟩, hρ'supp⟩
    · have hmpos : 0 < mFun x := lt_of_le_of_ne (hm_nonneg x) (Ne.symm hm0)
      obtain ⟨u0, hu0, hxu0⟩ := Finset.exists_mem_eq_inf' hτVne (fun u => x.1 u)
      have hu0τ : u0.1 ∈ τ := (Finset.mem_filter.mp hu0).2
      have hxu0_eq : x.1 u0 = mFun x := hxu0.symm
      let σ' : Finset Z := σ.erase u0.1
      have hσ'sub : σ' ⊆ σ := Finset.erase_subset _ _
      have hσ'ne : σ'.Nonempty := ⟨v, Finset.mem_erase.mpr ⟨fun h => hvτ (h ▸ hu0τ), hvσ⟩⟩
      have hσ'C : σ' ∈ C := (hC σ hσ).2 σ' hσ'sub hσ'ne
      have hσ'ne_τ : σ' ≠ τ := fun h => hvτ (h ▸ Finset.mem_erase.mpr ⟨fun h' => hvτ (h' ▸ hu0τ), hvσ⟩)
      have hσ'ne_σ : σ' ≠ σ := by
        intro h
        have hmem : u0.1 ∈ σ' := h.symm ▸ hτσ.subset hu0τ
        exact Finset.notMem_erase u0.1 σ hmem
      refine ⟨σ', Finset.mem_erase.mpr ⟨hσ'ne_τ, Finset.mem_erase.mpr ⟨hσ'ne_σ, hσ'C⟩⟩, ?_⟩
      intro u hu
      have hmem_σ : u.1 ∈ σ := by
        obtain ⟨ρ, hρC, hρsupp⟩ := x.2.2
        have hτρ : τ ⊆ ρ := fun w hw =>
          hρsupp ⟨w, mem_verts_of_mem hτ hw⟩ (lt_of_lt_of_le hmpos (hm_le x ⟨w, mem_verts_of_mem hτ hw⟩ hw))
        have hρ_le_σ : ρ ⊆ σ := by
          rcases eq_or_ssubset_of_subset hτρ with rfl | hss
          · exact hτσ.subset
          · rw [hfree ρ hρC hss]
        dsimp only [Hval] at hu
        split_ifs at hu with h1 h2
        · exact hτσ.subset h1
        · rw [h2]; exact hvσ
        · exact hρ_le_σ (hρsupp u hu)
      refine Finset.mem_erase.mpr ⟨?_, hmem_σ⟩
      intro hu_eq
      have : u = u0 := Subtype.ext hu_eq
      subst this
      dsimp only [Hval] at hu
      rw [if_pos hu0τ, hxu0_eq] at hu
      simp at hu
  have hH_cont : Continuous fun p : unitInterval × ↥(activeReal C) => (⟨Hval p, hH_mem p⟩ : ↥(activeReal C)) := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    dsimp only [Hval]
    split_ifs
    · exact ((continuous_apply u).comp (continuous_subtype_val.comp continuous_snd)).sub
        ((continuous_subtype_val.comp continuous_fst).mul (hmFun_cont.comp continuous_snd))
    · exact ((continuous_apply u).comp (continuous_subtype_val.comp continuous_snd)).add
        (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul (hmFun_cont.comp continuous_snd))
    · exact (continuous_apply u).comp (continuous_subtype_val.comp continuous_snd)
  let rMap : C(↥(activeReal C), ↥subReal) :=
    ⟨fun x => ⟨Hval (1, x), hH_one_mem x⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp (hH_cont.comp (continuous_const.prodMk continuous_id))) _⟩
  let iMap : C(↥subReal, ↥(activeReal C)) :=
    ⟨fun y => ⟨y.1, y.2.1, by obtain ⟨ρ, hρ, hsupp⟩ := y.2.2; exact ⟨ρ, hC'sub hρ, hsupp⟩⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  have hm_zero_of_subReal : ∀ y : ↥subReal, mFun (iMap y) = 0 := by
    intro y
    obtain ⟨ρ, hρC', hρsupp⟩ := y.2.2
    have hnot_sub : ¬ (τ ⊆ ρ) := by
      intro hsub
      have hρC : ρ ∈ C := hC'sub hρC'
      rcases eq_or_ssubset_of_subset hsub with rfl | hss
      · exact (Finset.mem_erase.mp hρC').1 rfl
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hρC').2).1 (hfree ρ hρC hss)
    obtain ⟨w, hwτ, hwρ⟩ := Finset.not_subset.mp hnot_sub
    let uw : ↥(verts C) := ⟨w, mem_verts_of_mem hτ hwτ⟩
    have hyw : y.1 uw = 0 := by
      by_contra hne
      exact hwρ (hρsupp uw (lt_of_le_of_ne (y.2.1.1 uw) (Ne.symm hne)))
    refine le_antisymm ?_ (hm_nonneg _)
    calc mFun (iMap y) ≤ (iMap y).1 uw := hm_le (iMap y) uw hwτ
      _ = 0 := hyw
  have hri : rMap.comp iMap = ContinuousMap.id ↥subReal := by
    ext y u
    change Hval (1, iMap y) u = y.1 u
    dsimp only [Hval]
    rw [hm_zero_of_subReal y]
    change (if u.1 ∈ τ then y.1 u - (1 : unitInterval) * 0
      else if u.1 = v then y.1 u + (1 : unitInterval) * (τ.card : ℝ) * 0 else y.1 u) = y.1 u
    split_ifs <;> ring
  have hir : ContinuousMap.Homotopy (ContinuousMap.id ↥(activeReal C)) (iMap.comp rMap) :=
    { toContinuousMap := ⟨fun p => ⟨Hval p, hH_mem p⟩, hH_cont⟩
      map_zero_left := fun x => by
        apply Subtype.ext; funext u
        dsimp only [Hval]; split_ifs <;> simp
      map_one_left := fun x => by
        apply Subtype.ext; funext u; rfl }
  have hact_hequiv : ContinuousMap.HomotopyEquiv ↥(activeReal C) ↥subReal :=
    { toFun := rMap
      invFun := iMap
      left_inv := ⟨hir.symm⟩
      right_inv := by rw [hri] }
  let e1 : ↥(orderReal C) ≃ₜ ↥(activeReal C) := orderReal_homeo_activeReal hC
  let e2 : ↥(activeReal C') ≃ₜ ↥(orderReal C') := (orderReal_homeo_activeReal hC').symm
  exact ⟨(e1.toHomotopyEquiv.trans hact_hequiv).trans (hsub_homeo.toHomotopyEquiv.trans e2.toHomotopyEquiv)⟩

private lemma contractible_of_simpleEquiv {Z Y : Type} [Fintype Z] [Fintype Y]
    {F : Finset (Finset Z)} {K : Finset (Finset Y)}
    (hF : IsSimpComplex F) (hK : IsSimpComplex K)
    (hcontrF : ContractibleSpace ↥(simpReal F))
    (hKF : ∀ P : ∀ {W : Type}, Finset (Finset W) → Prop,
      (∀ {W U : Type} {C : Finset (Finset W)} {D : Finset (Finset U)} (e : C ≃ D),
        (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) →
      (∀ {W : Type} {C : Finset (Finset W)} (σ τ),
        (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
        σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
        (P C ↔ P ((C.erase σ).erase τ))) →
      P K → P F) :
    ContractibleSpace ↥(simpReal K) := by
  by_contra hnotK
  have hnot_ordK : ¬ ContractibleSpace ↥(orderReal K) := by
    intro hc
    apply hnotK
    exact (((simpReal_homeo_activeReal K).trans (orderReal_homeo_activeReal hK).symm).contractibleSpace_iff).mpr hc
  have hnot_ordF : ¬ ContractibleSpace ↥(orderReal F) :=
    hKF (fun {W} C => ¬ ContractibleSpace ↥(orderReal C))
      (fun {W U} {C} {D} e he hnotC hD =>
        hnotC (((orderReal_homeo_of_facePosetIso e he).contractibleSpace_iff).mpr hD))
      (fun {W} {C} σ τ hC hσ hτ hτσ hcard hfree => by
        obtain ⟨heq⟩ := orderReal_hequiv_of_collapse hC hσ hτ hτσ hcard hfree
        exact not_congr heq.contractibleSpace_iff)
      hnot_ordK
  apply hnot_ordF
  exact (((orderReal_homeo_activeReal hF).trans (simpReal_homeo_activeReal F).symm).contractibleSpace_iff).mpr hcontrF

private noncomputable def mkHpf (n r1 r2 m : ℕ)
    (S : Fin r2 → Finset (Finset (Fin m)))
    (f : Fin r2 → Fin m → Option (Fin r1 × Fin (n + 1)))
    (hSf : ∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧
      σ.image (f j) ∈ univ.filter fun s : Finset (Option (Fin r1 × Fin (n + 1))) =>
        s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1)
    (i : Fin r1) (j : Fin r2) :
    C(↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ},
      ↥{x : Option (Fin (n + 1)) → ℝ | x ∈ stdSimplex ℝ (Option (Fin (n + 1))) ∧ ∃ a, x a = 0}) :=
  ⟨fun x =>
    let q : Fin (n + 1) → ℝ := fun k => ∑ u with f j u = some (i, k), x.1 u
    ⟨fun | none => 1 - ∑ k : Fin (n + 1), q k | some k => q k, by
      have hq_nonneg : ∀ k : Fin (n + 1), 0 ≤ q k := fun k =>
        Finset.sum_nonneg fun u _ => x.2.1.1 u
      have hq_sum_le : ∑ k : Fin (n + 1), q k ≤ 1 := by
        let T : Finset (Fin m) := Finset.univ.filter fun u => ∃ k : Fin (n + 1), f j u = some (i, k)
        have hpart : ∑ k : Fin (n + 1), q k = ∑ u ∈ T, x.1 u := by
          have h1 : ∀ k : Fin (n + 1), q k = ∑ u ∈ T with f j u = some (i, k), x.1 u := by
            intro k
            dsimp only [q]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext u
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h; exact ⟨⟨k, h⟩, h⟩
            · rintro ⟨_, h⟩; exact h
          simp_rw [h1]
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => match f j u with
            | some (_, k) => k | none => 0) (s := T) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext u
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨k', hk'⟩, hu⟩
            rw [hu]
            exact ⟨⟨k, rfl⟩, rfl⟩
          · rintro ⟨⟨k', hk'⟩, hk⟩
            rw [hk'] at hk
            subst hk
            exact ⟨⟨k', hk'⟩, hk'⟩
        rw [hpart, ← x.2.1.2]
        exact Finset.sum_le_univ_sum_of_nonneg x.2.1.1
      refine ⟨⟨fun a => ?_, ?_⟩, ?_⟩
      · cases a with
        | none => linarith
        | some k => exact hq_nonneg k
      · rw [Fintype.sum_option]; ring
      · obtain ⟨σ, hσS, hsupp⟩ := x.2.2
        have hW := (Finset.mem_filter.mp (hSf j σ hσS).2.2).2
        by_cases hall : ∀ k : Fin (n + 1), some (i, k) ∈ σ.image (f j)
        · refine ⟨none, ?_⟩
          have hsub : (Finset.univ.image fun k : Fin (n + 1) => (some (i, k) : Option (Fin r1 × Fin (n + 1)))) ⊆
              σ.image (f j) := by
            intro v hv
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv
            exact hall k
          have hcard_img : (Finset.univ.image fun k : Fin (n + 1) => (some (i, k) : Option (Fin r1 × Fin (n + 1)))).card =
              n + 1 := by
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj (Option.some.inj h)).2)]
            simp
          have heq_img : σ.image (f j) =
              Finset.univ.image fun k : Fin (n + 1) => (some (i, k) : Option (Fin r1 × Fin (n + 1))) :=
            (Finset.eq_of_subset_of_card_le hsub (hcard_img.symm ▸ hW.2.1)).symm
          have hsum_one : ∑ k : Fin (n + 1), q k = 1 := by
            let T : Finset (Fin m) := Finset.univ.filter fun u => ∃ k : Fin (n + 1), f j u = some (i, k)
            have hpart : ∑ k : Fin (n + 1), q k = ∑ u ∈ T, x.1 u := by
              have h1 : ∀ k : Fin (n + 1), q k = ∑ u ∈ T with f j u = some (i, k), x.1 u := by
                intro k; dsimp only [q]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext u; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun h => ⟨⟨k, h⟩, h⟩, fun h => h.2⟩
              simp_rw [h1]
              rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => match f j u with
                | some (_, k) => k | none => 0) (s := T) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr ?_ (fun _ _ => rfl)
              ext u; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨⟨k', hk'⟩, hu⟩; rw [hu]; exact ⟨⟨k, rfl⟩, rfl⟩
              · rintro ⟨⟨k', hk'⟩, hk⟩; rw [hk'] at hk; subst hk; exact ⟨⟨k', hk'⟩, hk'⟩
            rw [hpart, ← x.2.1.2]
            refine Finset.sum_subset (Finset.subset_univ _) fun u _ huT => ?_
            by_contra hne
            have huσ : u ∈ σ := hsupp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))
            have hfu : f j u ∈ σ.image (f j) := Finset.mem_image_of_mem _ huσ
            rw [heq_img] at hfu
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hfu
            exact huT (Finset.mem_filter.mpr ⟨Finset.mem_univ u, k, hk.symm⟩)
          linarith
        · push Not at hall
          obtain ⟨k, hk⟩ := hall
          refine ⟨some k, ?_⟩
          dsimp only [q]
          refine Finset.sum_eq_zero fun u hu => ?_
          by_contra hne
          have huσ : u ∈ σ := hsupp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))
          exact hk (Finset.mem_image.mpr ⟨u, huσ, (Finset.mem_filter.mp hu).2⟩)⟩, by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    cases a with
    | none =>
      exact continuous_const.sub (continuous_finsetSum Finset.univ fun k _ =>
        continuous_finsetSum _ fun u _ => (continuous_apply u).comp continuous_subtype_val)
    | some k =>
      exact continuous_finsetSum _ fun u _ => (continuous_apply u).comp continuous_subtype_val⟩

private lemma int_end_eq_zsmul (φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) :
    φ = (φ.hom (1 : ℤ)) • 𝟙 (ModuleCat.of ℤ ℤ) := by
  apply ModuleCat.hom_ext
  ext
  simp

private lemma eq_of_bijective_mulVec {r1 r2 : ℕ} (A : Matrix (Fin r1) (Fin r2) ℤ)
    (hbij : Function.Bijective (Matrix.mulVec A)) : r2 = r1 := by
  let e : (Fin r2 → ℤ) ≃ₗ[ℤ] (Fin r1 → ℤ) := LinearEquiv.ofBijective (Matrix.mulVecLin A) hbij
  have h := e.finrank_eq
  simpa [Module.finrank_fin_fun] using h

private lemma isUnit_det_of_bijective_mulVec {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (hbij : Function.Bijective (Matrix.mulVec A)) : IsUnit A.det := by
  let e : (Fin r → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) := LinearEquiv.ofBijective (Matrix.mulVecLin A) hbij
  let B : Matrix (Fin r) (Fin r) ℤ := LinearMap.toMatrix' e.symm.toLinearMap
  have hAB : A * B = 1 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hBv : B *ᵥ v = e.symm v := by
      simp [B]
    rw [hBv]
    exact e.apply_symm_apply v
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨B.det, hdet⟩

private lemma isSimpComplex_KModel2 (n r1 r2 m : ℕ)
    (S : Fin r2 → Finset (Finset (Fin m)))
    (f : Fin r2 → Fin m → Option (Fin r1 × Fin (n + 1))) :
    let V := Option (Fin r1 × Fin (n + 1))
    let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
      ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
    let K := univ.filter fun s : Finset (V ⊕ Fin r2 × Option (Fin m)) => s.Nonempty ∧
      (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
        s ⊆ insert (inr (j, none)) (σ.image g) ∨
        ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
    IsSimpComplex K := by
  intro V W K s hs
  rw [Finset.mem_filter] at hs
  refine ⟨hs.2.1, fun t hts ht => ?_⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ t, ht, ?_⟩
  rcases hs.2.2 with hW | ⟨j, σ, hσ, hcone | ⟨k, hcyl⟩⟩
  · left
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hW
    rw [Finset.mem_filter] at hw
    let w' := w.filter fun v => inl v ∈ t
    have hw'img : w'.image inl = t := by
      ext x
      simp only [Finset.mem_image, w', Finset.mem_filter]
      constructor
      · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
      · intro hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hx)
        exact ⟨v, ⟨hv, hx⟩, rfl⟩
    refine Finset.mem_image.mpr ⟨w', ?_, hw'img⟩
    rw [Finset.mem_filter]
    have hw'sub : w' ⊆ w := Finset.filter_subset _ _
    refine ⟨Finset.mem_univ _, ?_, (Finset.card_le_card hw'sub).trans hw.2.2.1,
      fun a b ha hb => hw.2.2.2 a b (hw'sub ha) (hw'sub hb)⟩
    obtain ⟨x, hx⟩ := ht
    rw [← hw'img] at hx
    obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hx
    exact ⟨v, hv⟩
  · exact Or.inr ⟨j, σ, hσ, Or.inl (hts.trans hcone)⟩
  · exact Or.inr ⟨j, σ, hσ, Or.inr ⟨k, hts.trans hcyl⟩⟩

private def Claim1 : Prop :=
  ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    (∀ s ∈ F, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) →
    ContractibleSpace ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ (Fin N) ∧ ∃ σ ∈ F, ∀ u, 0 < x u → u ∈ σ} →
    ∃ (n r1 r2 m : ℕ) (S : Fin r2 → Finset (Finset (Fin m)))
      (f : Fin r2 → Fin m → Option (Fin r1 × Fin (n + 1))),
      2 ≤ n ∧
      let O := Option (Fin (n + 1))
      let V := Option (Fin r1 × Fin (n + 1))
      let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
        ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
      let K := univ.filter fun s : Finset (V ⊕ Fin r2 × Option (Fin m)) => s.Nonempty ∧
        (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
          s ⊆ insert (inr (j, none)) (σ.image g) ∨
          ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
      let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
      let R j := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
      (∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W) ∧
      (∃ (ψ : Fin r2 → Fin m → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)),
        (∀ j, ∀ σ ∈ S j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧
        (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
        (∀ j, Bijective (hΨ j))) ∧
      ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
        (∀ {Z Y : Type} {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D),
          (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) →
        (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ),
          (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
          (P C ↔ P ((C.erase σ).erase τ))) →
        P K → P F

private def Claim2 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let B := {x : Option (Fin (n + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
    Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥B) ≅
      ModuleCat.of ℤ ℤ)

private def Claim3 : Prop :=
  ∀ (n r1 r2 m : ℕ) (S : Fin r2 → Finset (Finset (Fin m)))
    (f : Fin r2 → Fin m → Option (Fin r1 × Fin (n + 1)))
    (A : Matrix (Fin r1) (Fin r2) ℤ),
    2 ≤ n →
    let O := Option (Fin (n + 1))
    let V := Option (Fin r1 × Fin (n + 1))
    let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
      ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
    let K := univ.filter fun s : Finset (V ⊕ Fin r2 × Option (Fin m)) => s.Nonempty ∧
      (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
        s ⊆ insert (inr (j, none)) (σ.image g) ∨
        ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
    let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
    let R j := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
    let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
    (∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f j) ∈ W) →
    (∃ (ψ : Fin r2 → Fin m → O → ℝ) (hΨ : ∀ j, C(↥(R j), ↥B)) (hpf : Fin r1 → ∀ j, C(↥(R j), ↥B)),
      (∀ j, ∀ σ ∈ S j, ∃ a, ∀ u ∈ σ, ψ j u a = 0) ∧
      (∀ j x a, (hΨ j x).1 a = ∑ u, x.1 u * ψ j u a) ∧
      (∀ j, Bijective (hΨ j)) ∧
      (∀ i j x, let q k := ∑ u with f j u = some (i, k), x.1 u
        (hpf i j x).1 = fun | none => 1 - ∑ k, q k | some k => q k) ∧
      ∀ i j, Hn.map (TopCat.ofHom (hpf i j)) = A i j • Hn.map (TopCat.ofHom (hΨ j))) →
    ContractibleSpace ↥{x : (V ⊕ Fin r2 × Option (Fin m)) → ℝ |
      x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ K, ∀ u, 0 < x u → u ∈ σ} →
    Function.Bijective (Matrix.mulVec A)

private theorem assemble : Claim1 → Claim2 → Claim3 → Suspension361723.MatrixSteps.Claim1 := by
  intro h1 h2 h3
  unfold Suspension361723.MatrixSteps.Claim1
  intro X _ G F hF hcontr

  let N := Fintype.card X
  let eX : X ≃ Fin N := Fintype.equivFin X
  let F' : Finset (Finset (Fin N)) := F.image (Finset.image eX)
  have hF_simp : IsSimpComplex F := by
    intro s hs
    have hs' := (hF s).mp hs
    exact ⟨hs'.1, fun t hts ht => (hF t).mpr ⟨ht, hs'.2.subset (Finset.coe_subset.mpr hts)⟩⟩
  have hF'_simp : IsSimpComplex F' := by
    intro s hs
    obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨(hF_simp s0 hs0).1.image eX, fun t hts ht => ?_⟩
    let t0 : Finset X := t.image eX.symm
    have ht0_sub : t0 ⊆ s0 := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨x', hx', hxy⟩ := Finset.mem_image.mp (hts hy)
      rw [← hxy, Equiv.symm_apply_apply]; exact hx'
    have ht0_img : t0.image eX = t := by
      ext y; simp [t0, Finset.mem_image]
    exact Finset.mem_image.mpr ⟨t0, (hF_simp s0 hs0).2 t0 ht0_sub (ht.image _), ht0_img⟩

  let eF : ↥F' ≃ ↥F :=
    { toFun := fun s => ⟨s.1.image eX.symm, by
        obtain ⟨s0, hs0, hs0eq⟩ := Finset.mem_image.mp s.2
        have : s.1.image eX.symm = s0 := by
          rw [← hs0eq]; ext x; simp [Finset.mem_image]
        rw [this]; exact hs0⟩
      invFun := fun s => ⟨s.1.image eX, Finset.mem_image_of_mem _ s.2⟩
      left_inv := fun s => by apply Subtype.ext; ext y; simp [Finset.mem_image]
      right_inv := fun s => by apply Subtype.ext; ext x; simp [Finset.mem_image] }
  have heF : ∀ a b : ↥F', a.1 ⊆ b.1 ↔ (eF a).1 ⊆ (eF b).1 := by
    intro a b
    constructor
    · intro h x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨y, h hy, rfl⟩
    · intro h y hy
      have hx : eX.symm y ∈ (eF b).1 := h (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      obtain ⟨y', hy', hy'eq⟩ := Finset.mem_image.mp hx
      have : y' = y := eX.symm.injective hy'eq
      exact this ▸ hy'

  have hcontrF : ContractibleSpace ↥(simpReal F) := by
    rw [← cliqueRealization_eq_simpReal G F hF]
    exact hcontr
  have hcontrF' : ContractibleSpace ↥(simpReal F') := by
    have he1 : ↥(simpReal F') ≃ₜ ↥(orderReal F') :=
      (simpReal_homeo_activeReal F').trans (orderReal_homeo_activeReal hF'_simp).symm
    have he2 : ↥(orderReal F') ≃ₜ ↥(orderReal F) := orderReal_homeo_of_facePosetIso eF heF
    have he3 : ↥(orderReal F) ≃ₜ ↥(simpReal F) :=
      (orderReal_homeo_activeReal hF_simp).trans (simpReal_homeo_activeReal F).symm
    exact ((he1.trans (he2.trans he3)).contractibleSpace_iff).mpr hcontrF

  obtain ⟨n, r1, r2, m, S, f, hn2, hSf, ⟨ψ, hΨ, hψ0, hΨeq, hΨbij⟩, hKF'⟩ := h1 N F' hF'_simp hcontrF'
  let O := Option (Fin (n + 1))
  let V := Option (Fin r1 × Fin (n + 1))
  let W := univ.filter fun s : Finset V => s.Nonempty ∧ s.card ≤ n + 1 ∧
    ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let K := univ.filter fun s : Finset (V ⊕ Fin r2 × Option (Fin m)) => s.Nonempty ∧
    (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
      s ⊆ insert (inr (j, none)) (σ.image g) ∨
      ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f j))
  let B := {x : O → ℝ | x ∈ stdSimplex ℝ O ∧ ∃ a, x a = 0}
  let R := fun j : Fin r2 => {x : Fin m → ℝ | x ∈ stdSimplex ℝ (Fin m) ∧ ∃ σ ∈ S j, ∀ u, 0 < x u → u ∈ σ}
  let Hn := (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

  have hK_simp : IsSimpComplex K := isSimpComplex_KModel2 n r1 r2 m S f
  have hcontrK : ContractibleSpace ↥(simpReal K) :=
    contractible_of_simpleEquiv hF'_simp hK_simp hcontrF' hKF'

  let hpf : ∀ (i : Fin r1) (j : Fin r2), C(↥(R j), ↥B) := mkHpf n r1 r2 m S f hSf
  obtain ⟨eB⟩ := h2 n hn2
  let hΨ_homeo : ∀ j : Fin r2, ↥(R j) ≃ₜ ↥B := fun j => by
    haveI : CompactSpace ↥(R j) := compactSpace_simpReal (S j)
    exact (hΨ j).continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (hΨ j) (hΨbij j))
  have hΨ_homeo_apply : ∀ (j : Fin r2) (x : ↥(R j)), hΨ_homeo j x = hΨ j x := fun _ _ => rfl
  let gMap : ∀ (i : Fin r1) (j : Fin r2), C(↥B, ↥B) := fun i j =>
    (hpf i j).comp ⟨(hΨ_homeo j).symm, (hΨ_homeo j).symm.continuous⟩
  let A : Matrix (Fin r1) (Fin r2) ℤ := fun i j =>
    (eB.inv ≫ Hn.map (TopCat.ofHom (gMap i j)) ≫ eB.hom).hom (1 : ℤ)
  have hdegA : ∀ (i : Fin r1) (j : Fin r2),
      Hn.map (TopCat.ofHom (hpf i j)) = A i j • Hn.map (TopCat.ofHom (hΨ j)) := by
    intro i j
    let φ : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ :=
      eB.inv ≫ Hn.map (TopCat.ofHom (gMap i j)) ≫ eB.hom
    have hφ : φ = A i j • 𝟙 (ModuleCat.of ℤ ℤ) := int_end_eq_zsmul φ
    have hg_hom : Hn.map (TopCat.ofHom (gMap i j)) = A i j • 𝟙 (Hn.obj (TopCat.of ↥B)) := by
      calc Hn.map (TopCat.ofHom (gMap i j))
          = eB.hom ≫ φ ≫ eB.inv := by simp [φ, Category.assoc]
        _ = eB.hom ≫ (A i j • 𝟙 (ModuleCat.of ℤ ℤ)) ≫ eB.inv := by rw [hφ]
        _ = A i j • (eB.hom ≫ 𝟙 (ModuleCat.of ℤ ℤ) ≫ eB.inv) := by
            simp
        _ = A i j • 𝟙 (Hn.obj (TopCat.of ↥B)) := by simp; rfl
    have hcomp_eq : (gMap i j).comp (hΨ j) = hpf i j := by
      ext x a
      simp only [ContinuousMap.comp_apply, gMap, ContinuousMap.coe_mk]
      rw [← hΨ_homeo_apply j x, (hΨ_homeo j).symm_apply_apply]
    have htop_comp : TopCat.ofHom (hpf i j) = TopCat.ofHom (hΨ j) ≫ TopCat.ofHom (gMap i j) := by
      rw [← hcomp_eq]; rfl
    rw [htop_comp, Functor.map_comp, hg_hom, Preadditive.comp_zsmul, Category.comp_id]

  have hbijA : Function.Bijective (Matrix.mulVec A) :=
    h3 n r1 r2 m S f A hn2 hSf ⟨ψ, hΨ, hpf, hψ0, hΨeq, hΨbij, fun _ _ _ => rfl, hdegA⟩ hcontrK
  have hr_eq : r2 = r1 := eq_of_bijective_mulVec A hbijA
  subst hr_eq
  have hAdet : IsUnit A.det := isUnit_det_of_bijective_mulVec A hbijA

  refine ⟨n, r2, m, A, S, f, hn2, hAdet, hSf,
    ⟨ψ, hΨ, hpf, hψ0, hΨeq, hΨbij, fun _ _ _ => rfl, hdegA⟩, ?_⟩
  intro P hiso hcol hPK
  exact hiso eF heF (hKF' P hiso hcol hPK)

end Suspension361723.Cellular
end

section
open Finset Sum Function

namespace Suspension361723.Tower

open Classical

private lemma facePoset_iso_of_inj {Z Y : Type} [DecidableEq Z] [DecidableEq Y]
    {C : Finset (Finset Z)} {D : Finset (Finset Y)} (φ : Z → Y) (hφ : Function.Injective φ)
    (hmap : ∀ s ∈ C, s.image φ ∈ D) (hsurj : ∀ t ∈ D, ∃ s ∈ C, s.image φ = t) :
    ∃ e : {s : Finset Z // s ∈ C} ≃ {t : Finset Y // t ∈ D},
      ∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1 := by
  have hinj : Function.Injective (fun a : {s : Finset Z // s ∈ C} =>
      (⟨a.1.image φ, hmap a.1 a.2⟩ : {t : Finset Y // t ∈ D})) := by
    intro a b hab
    apply Subtype.ext
    exact Finset.image_injective hφ (congrArg Subtype.val hab)
  have hsurj' : Function.Surjective (fun a : {s : Finset Z // s ∈ C} =>
      (⟨a.1.image φ, hmap a.1 a.2⟩ : {t : Finset Y // t ∈ D})) := by
    rintro ⟨t, ht⟩
    obtain ⟨s, hs, rfl⟩ := hsurj t ht
    exact ⟨⟨s, hs⟩, rfl⟩
  let e := Equiv.ofBijective _ ⟨hinj, hsurj'⟩
  refine ⟨e, fun a b => ?_⟩
  change a.1 ⊆ b.1 ↔ a.1.image φ ⊆ b.1.image φ
  exact (Finset.image_subset_image_iff hφ).symm

private def Claim1 : Prop :=
  ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    (∀ s ∈ F, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) →
    ContractibleSpace ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ F, ∀ u, 0 < x u → u ∈ σ} →
    let Tw k D r := ∃ (M : ℕ → ℕ) (X : ∀ j, Finset (Finset (Fin (M j)))),
      (∃ e : Fin (M k) ≃ Option (Fin r × Fin (k + 1)), ∀ s, s ∈ X k ↔
        s.image e ∈ univ.filter fun t : Finset _ => t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1) ∧
      (∀ j, k ≤ j → j < D → ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin (M j))
        (e' : (Fin (M j) ⊕ Fin r' × Option (Fin m)) ≃ Fin (M (j + 1))),
        let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
        let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
        let Ks := univ.filter fun s : Finset (Fin (M j) ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ (X j).image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
        (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X j) ∧
        (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
          (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
        ∀ s, s ∈ X (j + 1) ↔ s.image e'.symm ∈ Ks) ∧
      ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
        (∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E) →
        (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))) →
        P (X D) → P F
    ∃ D r, 3 ≤ D ∧ Tw 1 D r

private def Claim2 : Prop :=
  ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    (∀ s ∈ F, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) →
    ContractibleSpace ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ F, ∀ u, 0 < x u → u ∈ σ} →
    let Tw k D r := ∃ (M : ℕ → ℕ) (X : ∀ j, Finset (Finset (Fin (M j)))),
      (∃ e : Fin (M k) ≃ Option (Fin r × Fin (k + 1)), ∀ s, s ∈ X k ↔
        s.image e ∈ univ.filter fun t : Finset _ => t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1) ∧
      (∀ j, k ≤ j → j < D → ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin (M j))
        (e' : (Fin (M j) ⊕ Fin r' × Option (Fin m)) ≃ Fin (M (j + 1))),
        let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
        let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
        let Ks := univ.filter fun s : Finset (Fin (M j) ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ (X j).image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
        (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X j) ∧
        (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
          (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
        ∀ s, s ∈ X (j + 1) ↔ s.image e'.symm ∈ Ks) ∧
      ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
        (∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E) →
        (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))) →
        P (X D) → P F
    ∀ k D r, 1 ≤ k → k + 2 ≤ D → Tw k D (r + 1) → Tw k D r

private def Claim3 : Prop :=
  ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    (∀ s ∈ F, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) →
    let Tw k D r := ∃ (M : ℕ → ℕ) (X : ∀ j, Finset (Finset (Fin (M j)))),
      (∃ e : Fin (M k) ≃ Option (Fin r × Fin (k + 1)), ∀ s, s ∈ X k ↔
        s.image e ∈ univ.filter fun t : Finset _ => t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1) ∧
      (∀ j, k ≤ j → j < D → ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin (M j))
        (e' : (Fin (M j) ⊕ Fin r' × Option (Fin m)) ≃ Fin (M (j + 1))),
        let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
        let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
        let Ks := univ.filter fun s : Finset (Fin (M j) ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ (X j).image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
        (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X j) ∧
        (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
          (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
        ∀ s, s ∈ X (j + 1) ↔ s.image e'.symm ∈ Ks) ∧
      ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
        (∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E) →
        (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))) →
        P (X D) → P F
    ∀ k D, 1 ≤ k → k + 2 ≤ D → Tw k D 0 → ∃ r', Tw (k + 1) D r'

private theorem assemble : Claim1 → Claim2 → Claim3 → Suspension361723.Cellular.Claim1 := by
  intro h1 h2 h3
  unfold Suspension361723.Cellular.Claim1
  intro N F hF hcontr
  let Tw k D r : Prop := ∃ (M : ℕ → ℕ) (X : ∀ j, Finset (Finset (Fin (M j)))),
    (∃ e : Fin (M k) ≃ Option (Fin r × Fin (k + 1)), ∀ s, s ∈ X k ↔
      s.image e ∈ univ.filter fun t : Finset _ => t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1) ∧
    (∀ j, k ≤ j → j < D → ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin (M j))
      (e' : (Fin (M j) ⊕ Fin r' × Option (Fin m)) ≃ Fin (M (j + 1))),
      let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
      let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
      let Ks := univ.filter fun s : Finset (Fin (M j) ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
        (s ∈ (X j).image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
          s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
      (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X j) ∧
      (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
        (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
      ∀ s, s ∈ X (j + 1) ↔ s.image e'.symm ∈ Ks) ∧
    ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
      (∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E) →
      (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
        σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))) →
      P (X D) → P F

  obtain ⟨D, r0, hD3, hT0⟩ := h1 N F hF hcontr

  have hclear : ∀ k r : ℕ, 1 ≤ k → k + 2 ≤ D → Tw k D r → Tw k D 0 := by
    intro k r hk hle
    induction r with
    | zero => exact id
    | succ r ih => intro hTr; exact ih (h2 N F hF hcontr k D r hk hle hTr)

  have hclimb : ∀ t : ℕ, t + 1 ≤ D - 1 → ∃ r, Tw (t + 1) D r := by
    intro t
    induction t with
    | zero => intro _; exact ⟨r0, hT0⟩
    | succ t ih =>
      intro hle
      obtain ⟨r, hTr⟩ := ih (by omega)
      have h0 : Tw (t + 1) D 0 := hclear (t + 1) r (by omega) (by omega) hTr
      exact h3 N F hF (t + 1) D (by omega) (by omega) h0

  let n := D - 1
  have hn2 : 2 ≤ n := by omega
  have hDn : n + 1 = D := by omega
  obtain ⟨r1, hTn⟩ := hclimb (n - 1) (by omega)
  have hTn' : Tw n (n + 1) r1 := by
    have h1eq : n - 1 + 1 = n := by omega
    rw [h1eq, ← hDn] at hTn
    exact hTn

  obtain ⟨M, X, ⟨eBase, hBase⟩, hSteps, hEquiv⟩ := hTn'
  obtain ⟨r2, m, S, f, eStep, hSf, ⟨ψ, hΨ, hψ0, hΨeq, hΨbij⟩, hXstep⟩ :=
    hSteps n le_rfl (Nat.lt_succ_self n)
  let V := Option (Fin r1 × Fin (n + 1))
  let W : Finset (Finset V) := univ.filter fun s : Finset V =>
    s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let f' : Fin r2 → Fin m → V := fun j u => eBase (f j u)
  let K : Finset (Finset (V ⊕ Fin r2 × Option (Fin m))) :=
    univ.filter fun s : Finset (V ⊕ Fin r2 × Option (Fin m)) => s.Nonempty ∧
      (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
        s ⊆ insert (inr (j, none)) (σ.image g) ∨
        ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f' j))
  have hSf' : ∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f' j) ∈ W := by
    intro j σ hσ
    have h1 := hSf j σ hσ
    refine ⟨h1.1, h1.2.1, ?_⟩
    have himg : σ.image (f' j) = (σ.image (f j)).image eBase := by rw [Finset.image_image]; rfl
    rw [himg]
    exact (hBase (σ.image (f j))).mp h1.2.2

  let φ : V ⊕ Fin r2 × Option (Fin m) → Fin (M (n + 1)) :=
    fun x => eStep (Sum.map eBase.symm id x)
  have hφ_inj : Function.Injective φ :=
    eStep.injective.comp (Sum.map_injective.mpr ⟨eBase.symm.injective, Function.injective_id⟩)
  have hmap_K : ∀ s ∈ K, s.image φ ∈ X (n + 1) := by
    intro s hs
    rw [hXstep]
    have hs' := (Finset.mem_filter.mp hs).2
    have himg_eq : (s.image φ).image eStep.symm = s.image (Sum.map eBase.symm id) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun x _ => by simp [φ]
    rw [himg_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'.1.image _, ?_⟩
    rcases hs'.2 with hWin | ⟨j, σ, hσ, hcone | ⟨k, hcyl⟩⟩
    · left
      obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hWin
      have hwXn : w.image eBase.symm ∈ X n := by
        rw [hBase]
        have : (w.image eBase.symm).image eBase = w := by rw [Finset.image_image]; simp
        rw [this]; exact hwW
      refine Finset.mem_image.mpr ⟨w.image eBase.symm, hwXn, ?_⟩
      rw [Finset.image_image, Finset.image_image]; rfl
    · right
      refine ⟨j, σ, hσ, Or.inl ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
      · exact Finset.mem_insert_self _ _
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx2
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
    · right
      refine ⟨j, σ, hσ, Or.inr ⟨k, ?_⟩⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, ?_⟩)
        simp [f']
  have hsurj_K : ∀ t ∈ X (n + 1), ∃ s ∈ K, s.image φ = t := by
    intro t ht
    rw [hXstep] at ht
    have ht' := (Finset.mem_filter.mp ht).2
    let ψinv : Fin (M (n + 1)) → V ⊕ Fin r2 × Option (Fin m) :=
      fun y => Sum.map eBase id (eStep.symm y)
    have hne_t : t.Nonempty := by
      obtain ⟨x, hx⟩ := ht'.1; obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hx; exact ⟨y, hy⟩
    refine ⟨t.image ψinv, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_t.image ψinv, ?_⟩
      rcases ht'.2 with hXin | ⟨j, σ, hσ, hcone | ⟨k, hcyl⟩⟩
      · left
        obtain ⟨w, hwXn, hwimg⟩ := Finset.mem_image.mp hXin
        refine Finset.mem_image.mpr ⟨w.image eBase, (hBase w).mp hwXn, ?_⟩
        have hstep1 : t.image ψinv = (t.image eStep.symm).image (Sum.map eBase id) := by
          rw [Finset.image_image]; rfl
        rw [hstep1, ← hwimg, Finset.image_image, Finset.image_image]; rfl
      · right
        refine ⟨j, σ, hσ, Or.inl ?_⟩
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rcases Finset.mem_insert.mp (hcone (Finset.mem_image_of_mem eStep.symm hy)) with h1 | h2
        · simp [ψinv, h1]
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h2
          simp only [ψinv, ← hu_eq, Sum.map_inr, id_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
      · right
        refine ⟨j, σ, hσ, Or.inr ⟨k, ?_⟩⟩
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rcases Finset.mem_union.mp (hcyl (Finset.mem_image_of_mem eStep.symm hy)) with h1 | h2
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
          simp only [ψinv, ← hu_eq, Sum.map_inr, id_eq]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h2
          simp only [ψinv, ← hu_eq, Function.comp_apply, Sum.map_inl]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
    · rw [Finset.image_image]
      have hid : φ ∘ ψinv = id := by
        funext y; simp [φ, ψinv, Sum.map_map]
      simp [hid]
  obtain ⟨eK, heK⟩ := facePoset_iso_of_inj φ hφ_inj hmap_K hsurj_K
  refine ⟨n, r1, r2, m, S, f', hn2, hSf', ⟨ψ, hΨ, hψ0, hΨeq, hΨbij⟩, ?_⟩
  intro P hiso hcol hPK
  exact hEquiv P hiso hcol (hiso eK heK hPK)

end Suspension361723.Tower
end

section
open Finset Sum Function

namespace Suspension361723.Trade

open Classical

private def IsSimpComplex {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private def simpReal {Z : Type} [Fintype Z] (C : Finset (Finset Z)) : Set (Z → ℝ) :=
  {x | x ∈ stdSimplex ℝ Z ∧ ∃ σ ∈ C, ∀ u, 0 < x u → u ∈ σ}

private noncomputable def verts {Z : Type} (C : Finset (Finset Z)) : Finset Z :=
  C.biUnion id

private def activeReal {Z : Type} (C : Finset (Finset Z)) : Set (↥(verts C) → ℝ) :=
  {x | x ∈ stdSimplex ℝ ↥(verts C) ∧ ∃ σ ∈ C, ∀ u : ↥(verts C), 0 < x u → u.1 ∈ σ}

private def orderReal {Z : Type} (C : Finset (Finset Z)) : Set (↥C → ℝ) :=
  {x | x ∈ stdSimplex ℝ ↥C ∧ ∀ a b : ↥C, 0 < x a → 0 < x b → a.1 ⊆ b.1 ∨ b.1 ⊆ a.1}

private lemma mem_verts_of_mem {Z : Type} {C : Finset (Finset Z)} {σ : Finset Z} {v : Z}
    (hσ : σ ∈ C) (hv : v ∈ σ) : v ∈ verts C :=
  Finset.mem_biUnion.mpr ⟨σ, hσ, hv⟩

private noncomputable def simpReal_homeo_activeReal {Z : Type} [Fintype Z]
    (C : Finset (Finset Z)) : ↥(simpReal C) ≃ₜ ↥(activeReal C) where
  toFun x := ⟨fun u => x.1 u.1, by
    refine ⟨⟨fun u => x.2.1.1 u.1, ?_⟩, ?_⟩
    · have hzero : ∀ u : Z, u ∉ verts C → x.1 u = 0 := by
        intro u hu
        obtain ⟨σ, hσ, hsupp⟩ := x.2.2
        by_contra hne
        have hpos : 0 < x.1 u := lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne)
        exact hu (mem_verts_of_mem hσ (hsupp u hpos))
      calc ∑ u : ↥(verts C), x.1 u.1
          = ∑ u ∈ verts C, x.1 u := by
            rw [← Finset.sum_coe_sort (verts C) x.1]
        _ = ∑ u : Z, x.1 u :=
            Finset.sum_subset (Finset.subset_univ _) fun u _ hu => hzero u hu
        _ = 1 := x.2.1.2
    · obtain ⟨σ, hσ, hsupp⟩ := x.2.2
      exact ⟨σ, hσ, fun u hu => hsupp u.1 hu⟩⟩
  invFun y := ⟨fun u => if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0, by
    refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
    · dsimp only
      split_ifs with h
      · exact y.2.1.1 ⟨u, h⟩
      · exact le_rfl
    · calc ∑ u : Z, (if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0)
          = ∑ u ∈ verts C, (if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0) :=
            (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by simp [hu]).symm
        _ = ∑ u : ↥(verts C), y.1 u := by
            rw [← Finset.sum_coe_sort (verts C) (fun u => if h : u ∈ verts C then y.1 ⟨u, h⟩ else 0)]
            refine Finset.sum_congr rfl fun u _ => ?_
            simp [u.2]
        _ = 1 := y.2.1.2
    · obtain ⟨σ, hσ, hsupp⟩ := y.2.2
      refine ⟨σ, hσ, fun u hu => ?_⟩
      by_cases h : u ∈ verts C
      · simp only [dif_pos h] at hu
        exact hsupp ⟨u, h⟩ hu
      · simp only [dif_neg h] at hu
        exact absurd hu (lt_irrefl 0)⟩
  left_inv x := by
    apply Subtype.ext
    funext u
    dsimp only
    split_ifs with h
    · rfl
    · obtain ⟨σ, hσ, hsupp⟩ := x.2.2
      symm
      by_contra hne
      have hpos : 0 < x.1 u := lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne)
      exact h (mem_verts_of_mem hσ (hsupp u hpos))
  right_inv y := by
    apply Subtype.ext
    funext u
    simp [u.2]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    exact (continuous_apply u.1).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    by_cases h : u ∈ verts C
    · simp only [dif_pos h]
      exact (continuous_apply (⟨u, h⟩ : ↥(verts C))).comp continuous_subtype_val
    · simp only [dif_neg h]
      exact continuous_const

private noncomputable def orderReal_homeo_of_facePosetIso {Z Y : Type}
    {C : Finset (Finset Z)} {D : Finset (Finset Y)} (e : C ≃ D)
    (he : ∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) :
    ↥(orderReal C) ≃ₜ ↥(orderReal D) where
  toFun x := ⟨fun b => x.1 (e.symm b), by
    refine ⟨⟨fun b => x.2.1.1 (e.symm b), ?_⟩, ?_⟩
    · rw [Equiv.sum_comp e.symm x.1]; exact x.2.1.2
    · intro a b ha hb
      rcases x.2.2 (e.symm a) (e.symm b) ha hb with h | h
      · left; simpa using (he (e.symm a) (e.symm b)).mp h
      · right; simpa using (he (e.symm b) (e.symm a)).mp h⟩
  invFun y := ⟨fun a => y.1 (e a), by
    refine ⟨⟨fun a => y.2.1.1 (e a), ?_⟩, ?_⟩
    · rw [Equiv.sum_comp e y.1]; exact y.2.1.2
    · intro a b ha hb
      rcases y.2.2 (e a) (e b) ha hb with h | h
      · left; exact (he a b).mpr h
      · right; exact (he b a).mpr h⟩
  left_inv x := by apply Subtype.ext; funext a; simp
  right_inv y := by apply Subtype.ext; funext b; simp
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun b => ?_) _
    exact (continuous_apply (e.symm b)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    exact (continuous_apply (e a)).comp continuous_subtype_val

private lemma compactSpace_orderReal {Z : Type} (C : Finset (Finset Z)) :
    CompactSpace ↥(orderReal C) := by
  have heq : orderReal C =
      stdSimplex ℝ ↥C ∩
        ⋂ (a : ↥C) (b : ↥C) (_ : ¬ (a.1 ⊆ b.1 ∨ b.1 ⊆ a.1)),
          ({x : ↥C → ℝ | x a = 0} ∪ {x : ↥C → ℝ | x b = 0}) := by
    ext x
    simp only [orderReal, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    constructor
    · rintro ⟨hx, hch⟩
      refine ⟨hx, fun a b hnc => ?_⟩
      by_cases ha : x a = 0
      · exact Or.inl ha
      · right
        by_contra hb
        have hpa : 0 < x a := lt_of_le_of_ne (hx.1 a) (Ne.symm ha)
        have hpb : 0 < x b := lt_of_le_of_ne (hx.1 b) (Ne.symm hb)
        exact hnc (hch a b hpa hpb)
    · rintro ⟨hx, hcl⟩
      refine ⟨hx, fun a b ha hb => ?_⟩
      by_contra hnc
      rcases hcl a b hnc with h | h
      · exact (ne_of_gt ha) h
      · exact (ne_of_gt hb) h
  rw [← isCompact_iff_compactSpace, heq]
  refine IsCompact.inter_right (isCompact_stdSimplex ℝ ↥C) ?_
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
  exact (isClosed_eq (continuous_apply a) continuous_const).union
    (isClosed_eq (continuous_apply b) continuous_const)

private lemma compactSpace_simpReal {Z : Type} [Fintype Z] (C : Finset (Finset Z)) :
    CompactSpace ↥(simpReal C) := by
  have heq : simpReal C =
      stdSimplex ℝ Z ∩ ⋃ σ ∈ C, ⋂ (u : Z) (_ : u ∉ σ), {x : Z → ℝ | x u = 0} := by
    ext x
    simp only [simpReal, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hx, σ, hσ, hsupp⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hne
      exact hu (hsupp u (lt_of_le_of_ne (hx.1 u) (Ne.symm hne)))
    · rintro ⟨hx, σ, hσ, hzero⟩
      refine ⟨hx, σ, hσ, fun u hu => ?_⟩
      by_contra hnot
      exact (ne_of_gt hu) (hzero u hnot)
  rw [← isCompact_iff_compactSpace, heq]
  refine IsCompact.inter_right (isCompact_stdSimplex ℝ Z) ?_
  refine C.finite_toSet.isClosed_biUnion fun σ _ => isClosed_iInter fun u => isClosed_iInter fun _ => ?_
  exact isClosed_eq (continuous_apply u) continuous_const

private noncomputable def baryFun {Z : Type} (C : Finset (Finset Z)) (y : ↥C → ℝ)
    (v : ↥(verts C)) : ℝ :=
  ∑ a : ↥C with v.1 ∈ a.1, y a / (a.1.card : ℝ)

private lemma sum_baryFun {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (y : ↥C → ℝ) : ∑ v : ↥(verts C), baryFun C y v = ∑ a : ↥C, y a := by
  simp only [baryFun]
  have h1 : ∀ v : ↥(verts C),
      (∑ a : ↥C with v.1 ∈ a.1, y a / (a.1.card : ℝ)) =
      ∑ a : ↥C, if v.1 ∈ a.1 then y a / (a.1.card : ℝ) else 0 := by
    intro v; rw [Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun v : ↥(verts C) => v.1 ∈ a.1).card = a.1.card := by
    refine Finset.card_bij (fun (v : ↥(verts C)) _ => v.1) ?_ ?_ ?_
    · intro v hv; exact (Finset.mem_filter.mp hv).2
    · intro v1 _ v2 _ h; exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, mem_verts_of_mem a.2 hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  rw [hcard]
  have hne : (a.1.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hC a.1 a.2).1)
  exact mul_div_cancel₀ (y a) hne

private lemma baryFun_mem_activeReal {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (y : ↥(orderReal C)) : baryFun C y.1 ∈ activeReal C := by
  refine ⟨⟨fun v => ?_, ?_⟩, ?_⟩
  · refine Finset.sum_nonneg fun a _ => div_nonneg (y.2.1.1 a) (Nat.cast_nonneg _)
  · rw [sum_baryFun hC y.1, y.2.1.2]
  · let suppY : Finset ↥C := Finset.univ.filter fun a => 0 < y.1 a
    have hne : suppY.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hzero : ∀ a : ↥C, y.1 a = 0 := by
        intro a
        by_contra hne'
        have hpos : 0 < y.1 a := lt_of_le_of_ne (y.2.1.1 a) (Ne.symm hne')
        have hmem : a ∈ suppY := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩
        rw [h] at hmem; simp at hmem
      have hsum : ∑ a : ↥C, y.1 a = 0 := Finset.sum_eq_zero fun a _ => hzero a
      linarith [y.2.1.2]
    obtain ⟨σ, hσsupp, hσmax⟩ := Finset.exists_max_image suppY (fun a => a.1.card) hne
    have hsub_all : ∀ a ∈ suppY, a.1 ⊆ σ.1 := by
      intro a ha
      rcases y.2.2 a σ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hσsupp).2 with h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hσmax a ha)).symm.subset
    refine ⟨σ.1, σ.2, fun v hv => ?_⟩
    by_contra hvnot
    have hzero : baryFun C y.1 v = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hva : v.1 ∈ a.1 := (Finset.mem_filter.mp ha).2
      have hya : y.1 a = 0 := by
        by_contra hne'
        have hpos : 0 < y.1 a := lt_of_le_of_ne (y.2.1.1 a) (Ne.symm hne')
        have ha_mem : a ∈ suppY := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩
        exact hvnot (hsub_all a ha_mem hva)
      simp [hya]
    linarith

private noncomputable def minIn {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) : ℝ :=
  (Finset.univ.filter fun v : ↥(verts C) => v.1 ∈ a.1).inf'
    (by
      obtain ⟨w, hw⟩ := (hC a.1 a.2).1
      exact ⟨⟨w, mem_verts_of_mem a.2 hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩)
    x

private noncomputable def maxOut {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) : ℝ :=
  (insert (0 : ℝ) ((Finset.univ.filter fun v : ↥(verts C) => v.1 ∉ a.1).image x)).max'
    (Finset.insert_nonempty _ _)

private noncomputable def baryInvFun {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) : ℝ :=
  (a.1.card : ℝ) * max 0 (minIn hC x a - maxOut C x a)

private lemma minIn_le {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) {v : ↥(verts C)} (hv : v.1 ∈ a.1) :
    minIn hC x a ≤ x v :=
  Finset.inf'_le x (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)

private lemma le_minIn {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) {r : ℝ} (h : ∀ v : ↥(verts C), v.1 ∈ a.1 → r ≤ x v) :
    r ≤ minIn hC x a :=
  Finset.le_inf' _ _ fun v hv => h v (Finset.mem_filter.mp hv).2

private lemma exists_minIn_eq {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(verts C) → ℝ) (a : ↥C) :
    ∃ v : ↥(verts C), v.1 ∈ a.1 ∧ x v = minIn hC x a := by
  obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.univ.filter fun v : ↥(verts C) => v.1 ∈ a.1)
    (by
      obtain ⟨w, hw⟩ := (hC a.1 a.2).1
      exact ⟨⟨w, mem_verts_of_mem a.2 hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩)
    x
  exact ⟨v, (Finset.mem_filter.mp hv).2, heq.symm⟩

private lemma zero_le_maxOut {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) : 0 ≤ maxOut C x a :=
  Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

private lemma le_maxOut {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) {v : ↥(verts C)} (hv : v.1 ∉ a.1) :
    x v ≤ maxOut C x a :=
  Finset.le_max' _ (x v) (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩, rfl⟩))

private lemma maxOut_le {Z : Type} (C : Finset (Finset Z))
    (x : ↥(verts C) → ℝ) (a : ↥C) {r : ℝ} (hr0 : 0 ≤ r)
    (h : ∀ v : ↥(verts C), v.1 ∉ a.1 → x v ≤ r) : maxOut C x a ≤ r := by
  refine Finset.max'_le _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.mp hy with rfl | hy'
  · exact hr0
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy'
    exact h v (Finset.mem_filter.mp hv).2

private lemma sum_pred_telescope :
    ∀ n : ℕ, ∀ S : Finset ℝ, S.card = n → (∀ t ∈ S, 0 < t) →
      ∑ t ∈ S, (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) =
      (insert (0 : ℝ) S).max' (Finset.insert_nonempty _ _) := by
  intro n
  induction n with
  | zero =>
    intro S hcard _
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    simp
  | succ n ih =>
    intro S hcard hpos
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let M : ℝ := S.max' hSne
    have hM_mem : M ∈ S := Finset.max'_mem S hSne
    let S' : Finset ℝ := S.erase M
    have hS'card : S'.card = n := by rw [Finset.card_erase_of_mem hM_mem, hcard]; simp
    have hS'pos : ∀ t ∈ S', 0 < t := fun t ht => hpos t (Finset.mem_of_mem_erase ht)
    have hih := ih S' hS'card hS'pos
    have hfilt_M : S.filter (· < M) = S' := by
      ext t
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨htS, htlt⟩; exact ⟨ne_of_lt htlt, htS⟩
      · rintro ⟨htne, htS⟩
        exact ⟨htS, lt_of_le_of_ne (Finset.le_max' S t htS) htne⟩
    have hfilt_lt : ∀ t ∈ S', S.filter (· < t) = S'.filter (· < t) := by
      intro t ht
      have ht' := Finset.mem_erase.mp ht
      have htlt : t < M := lt_of_le_of_ne (Finset.le_max' S t ht'.2) ht'.1
      ext u
      simp only [S', Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨huS, hult⟩
        exact ⟨⟨ne_of_lt (hult.trans htlt), huS⟩, hult⟩
      · rintro ⟨⟨_, huS⟩, hult⟩
        exact ⟨huS, hult⟩
    have hmax_ins : (insert (0 : ℝ) S).max' (Finset.insert_nonempty _ _) = M := by
      refine le_antisymm ?_ (Finset.le_max' _ M (Finset.mem_insert_of_mem hM_mem))
      refine Finset.max'_le _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact le_of_lt (hpos M hM_mem)
      · exact Finset.le_max' S y hyS
    rw [← Finset.add_sum_erase S _ hM_mem, hfilt_M]
    have hsum_eq :
        ∑ t ∈ S', (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) =
        ∑ t ∈ S', (t - (insert (0 : ℝ) (S'.filter (· < t))).max' (Finset.insert_nonempty _ _)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hfilt_lt t ht]
    change (M - (insert (0 : ℝ) S').max' (Finset.insert_nonempty _ _)) +
      ∑ t ∈ S', (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) = _
    rw [hsum_eq, hih, hmax_ins]
    ring

private lemma baryInv_bary {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (y : ↥(orderReal C)) : baryInvFun hC (baryFun C y.1) = y.1 := by
  funext a
  simp only [baryInvFun]
  have hcard_pos : (0 : ℝ) < (a.1.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hC a.1 a.2).1)
  have hcard_ne : (a.1.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  by_cases hya : 0 < y.1 a
  · let S_ge : Finset ↥C := Finset.univ.filter fun b => a.1 ⊆ b.1
    let S_gt : Finset ↥C := Finset.univ.filter fun b => a.1 ⊂ b.1
    have hval_in : ∀ v : ↥(verts C), v.1 ∈ a.1 →
        (∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ)) ≤ baryFun C y.1 v := by
      intro v hv
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2 hv⟩
    have hmin_ge : (∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ)) ≤ minIn hC (baryFun C y.1) a :=
      le_minIn hC _ a hval_in
    have hmin_le : minIn hC (baryFun C y.1) a ≤ ∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ) := by
      let subSupp : Finset ↥C := Finset.univ.filter fun b => b.1 ⊂ a.1 ∧ 0 < y.1 b
      have hex_v0 : ∃ v0 : ↥(verts C), v0.1 ∈ a.1 ∧ ∀ b ∈ subSupp, v0.1 ∉ b.1 := by
        by_cases hsub : subSupp.Nonempty
        · obtain ⟨bmax, hbmax, hbmax_card⟩ := Finset.exists_max_image subSupp (fun b => b.1.card) hsub
          have hss : bmax.1 ⊂ a.1 := (Finset.mem_filter.mp hbmax).2.1
          obtain ⟨w, hwa, hwb⟩ := Finset.exists_of_ssubset hss
          refine ⟨⟨w, mem_verts_of_mem a.2 hwa⟩, hwa, fun b hb hwb' => hwb ?_⟩
          rcases y.2.2 b bmax (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hbmax).2.2 with h1 | h2
          · exact h1 hwb'
          · exact (Finset.eq_of_subset_of_card_le h2 (hbmax_card b hb)).symm.subset hwb'
        · rw [Finset.not_nonempty_iff_eq_empty] at hsub
          obtain ⟨w, hwa⟩ := (hC a.1 a.2).1
          exact ⟨⟨w, mem_verts_of_mem a.2 hwa⟩, hwa, fun b hb => by rw [hsub] at hb; simp at hb⟩
      obtain ⟨v0, hv0a, hv0not⟩ := hex_v0
      have hbv0 : baryFun C y.1 v0 = ∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ) := by
        simp only [baryFun]
        symm
        refine Finset.sum_subset ?_ ?_
        · intro b hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2 hv0a⟩
        · intro b hb hnotge_mem
          have hv0b : v0.1 ∈ b.1 := (Finset.mem_filter.mp hb).2
          have hnotge : ¬ (a.1 ⊆ b.1) := fun h =>
            hnotge_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
          have hyb : y.1 b = 0 := by
            by_contra hne'
            have hpb : 0 < y.1 b := lt_of_le_of_ne (y.2.1.1 b) (Ne.symm hne')
            rcases y.2.2 a b hya hpb with h1 | h2
            · exact hnotge h1
            · have hss : b.1 ⊂ a.1 := Finset.ssubset_iff_subset_ne.mpr
                ⟨h2, fun heq => hnotge (heq ▸ subset_rfl)⟩
              exact hv0not b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hss, hpb⟩) hv0b
          simp [hyb]
      rw [← hbv0]
      exact minIn_le hC _ a hv0a
    have hmin_eq : minIn hC (baryFun C y.1) a = ∑ b ∈ S_ge, y.1 b / (b.1.card : ℝ) :=
      le_antisymm hmin_le hmin_ge
    have hmax_le : maxOut C (baryFun C y.1) a ≤ ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) := by
      refine maxOut_le C _ a (Finset.sum_nonneg fun b _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _)) ?_
      intro v hvnot
      simp only [baryFun]
      have hsub : (Finset.univ.filter fun b : ↥C => v.1 ∈ b.1 ∧ 0 < y.1 b) ⊆ S_gt := by
        intro b hb
        have hb' := (Finset.mem_filter.mp hb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
        rcases y.2.2 a b hya hb'.2 with h1 | h2
        · exact Finset.ssubset_iff_subset_ne.mpr ⟨h1, fun heq => hvnot (heq ▸ hb'.1)⟩
        · exact absurd (h2 hb'.1) hvnot
      calc ∑ b : ↥C with v.1 ∈ b.1, y.1 b / (b.1.card : ℝ)
          = ∑ b : ↥C with v.1 ∈ b.1 ∧ 0 < y.1 b, y.1 b / (b.1.card : ℝ) := by
            symm
            refine Finset.sum_subset (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) ?_
            intro b hb hnot
            have hnotpos : ¬ (0 < y.1 b) := fun hp =>
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩)
            have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
            simp [hy0]
        _ ≤ ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
    have hmax_ge : (∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ)) ≤ maxOut C (baryFun C y.1) a := by
      let supSupp : Finset ↥C := Finset.univ.filter fun b => a.1 ⊂ b.1 ∧ 0 < y.1 b
      by_cases hsup : supSupp.Nonempty
      · obtain ⟨bmin, hbmin, hbmin_card⟩ := Finset.exists_min_image supSupp (fun b => b.1.card) hsup
        have hss : a.1 ⊂ bmin.1 := (Finset.mem_filter.mp hbmin).2.1
        obtain ⟨w, hwb, hwa⟩ := Finset.exists_of_ssubset hss
        let v1 : ↥(verts C) := ⟨w, mem_verts_of_mem bmin.2 hwb⟩
        have hle_v1 : ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) ≤ baryFun C y.1 v1 := by
          have hsub : supSupp ⊆ Finset.univ.filter fun b : ↥C => v1.1 ∈ b.1 := by
            intro b hb
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
            rcases y.2.2 bmin b (Finset.mem_filter.mp hbmin).2.2 (Finset.mem_filter.mp hb).2.2 with h1 | h2
            · exact h1 hwb
            · exact (Finset.eq_of_subset_of_card_le h2 (hbmin_card b hb)).symm.subset hwb
          calc ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ)
              = ∑ b ∈ supSupp, y.1 b / (b.1.card : ℝ) := by
                symm
                refine Finset.sum_subset (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) ?_
                intro b hb hnot
                have hnotpos : ¬ (0 < y.1 b) := fun hp =>
                  hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩)
                have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
                simp [hy0]
            _ ≤ baryFun C y.1 v1 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
        exact hle_v1.trans (le_maxOut C _ a hwa)
      · rw [Finset.not_nonempty_iff_eq_empty] at hsup
        have hsum0 : ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          have hnotpos : ¬ (0 < y.1 b) := fun hp => by
            have hm : b ∈ supSupp := Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩
            rw [hsup] at hm; simp at hm
          have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
          simp [hy0]
        rw [hsum0]
        exact zero_le_maxOut C _ a
    have hmax_eq : maxOut C (baryFun C y.1) a = ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) :=
      le_antisymm hmax_le hmax_ge
    have hS_eq : S_ge = insert a S_gt := by
      ext b
      simp only [S_ge, S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases eq_or_ssubset_of_subset h with heq | hss
        · exact Or.inl (Subtype.ext heq.symm)
        · exact Or.inr hss
      · rintro (rfl | hss)
        · exact subset_rfl
        · exact hss.subset
    have ha_not : a ∉ S_gt := by simp [S_gt]
    rw [hmin_eq, hmax_eq, hS_eq, Finset.sum_insert ha_not]
    have hdiff : y.1 a / (a.1.card : ℝ) + ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) -
        ∑ b ∈ S_gt, y.1 b / (b.1.card : ℝ) = y.1 a / (a.1.card : ℝ) := by ring
    rw [hdiff, max_eq_right (div_nonneg (le_of_lt hya) (le_of_lt hcard_pos)),
      mul_div_cancel₀ _ hcard_ne]
  · have hya0 : y.1 a = 0 := le_antisymm (le_of_not_gt hya) (y.2.1.1 a)
    rw [hya0]
    suffices hle : minIn hC (baryFun C y.1) a ≤ maxOut C (baryFun C y.1) a by
      rw [max_eq_left (sub_nonpos.mpr hle), mul_zero]
    let supSupp : Finset ↥C := Finset.univ.filter fun b => a.1 ⊆ b.1 ∧ 0 < y.1 b
    by_cases hsup : supSupp.Nonempty
    · obtain ⟨bmin, hbmin, hbmin_card⟩ := Finset.exists_min_image supSupp (fun b => b.1.card) hsup
      have hsub_ab : a.1 ⊆ bmin.1 := (Finset.mem_filter.mp hbmin).2.1
      have hne_ab : a.1 ≠ bmin.1 := by
        intro heq
        have : a = bmin := Subtype.ext heq
        subst this
        exact absurd (Finset.mem_filter.mp hbmin).2.2 (by linarith)
      have hss_ab : a.1 ⊂ bmin.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ab, hne_ab⟩
      obtain ⟨w1, hw1b, hw1a⟩ := Finset.exists_of_ssubset hss_ab
      let v1 : ↥(verts C) := ⟨w1, mem_verts_of_mem bmin.2 hw1b⟩
      let subSupp : Finset ↥C := Finset.univ.filter fun b => b.1 ⊂ bmin.1 ∧ 0 < y.1 b
      have hex_v0 : ∃ v0 : ↥(verts C), v0.1 ∈ a.1 ∧ ∀ b ∈ subSupp, v0.1 ∉ b.1 := by
        by_cases hsub : subSupp.Nonempty
        · obtain ⟨bmax, hbmax, hbmax_card⟩ := Finset.exists_max_image subSupp (fun b => b.1.card) hsub
          have hnot_sub : ¬ (a.1 ⊆ bmax.1) := by
            intro h
            have hmem : bmax ∈ supSupp := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp hbmax).2.2⟩
            have hle_c := hbmin_card bmax hmem
            have hlt_c := Finset.card_lt_card (Finset.mem_filter.mp hbmax).2.1
            omega
          obtain ⟨w0, hw0a, hw0b⟩ := Finset.not_subset.mp hnot_sub
          refine ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, fun b hb hw0b' => hw0b ?_⟩
          rcases y.2.2 b bmax (Finset.mem_filter.mp hb).2.2 (Finset.mem_filter.mp hbmax).2.2 with h1 | h2
          · exact h1 hw0b'
          · exact (Finset.eq_of_subset_of_card_le h2 (hbmax_card b hb)).symm.subset hw0b'
        · rw [Finset.not_nonempty_iff_eq_empty] at hsub
          obtain ⟨w0, hw0a⟩ := (hC a.1 a.2).1
          exact ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, fun b hb => by rw [hsub] at hb; simp at hb⟩
      obtain ⟨v0, hv0a, hv0not⟩ := hex_v0
      have hbv0_le_bv1 : baryFun C y.1 v0 ≤ baryFun C y.1 v1 := by
        simp only [baryFun]
        have hsub : (Finset.univ.filter fun b : ↥C => v0.1 ∈ b.1 ∧ 0 < y.1 b) ⊆
            (Finset.univ.filter fun b : ↥C => v1.1 ∈ b.1) := by
          intro b hb
          have hb' := (Finset.mem_filter.mp hb).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
          rcases y.2.2 bmin b (Finset.mem_filter.mp hbmin).2.2 hb'.2 with h1 | h2
          · exact h1 hw1b
          · rcases eq_or_ssubset_of_subset h2 with heq | hss
            · rw [heq]; exact hw1b
            · exact absurd hb'.1 (hv0not b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hss, hb'.2⟩))
        calc ∑ b : ↥C with v0.1 ∈ b.1, y.1 b / (b.1.card : ℝ)
            = ∑ b : ↥C with v0.1 ∈ b.1 ∧ 0 < y.1 b, y.1 b / (b.1.card : ℝ) := by
              symm
              refine Finset.sum_subset (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2.1⟩) ?_
              intro b hb hnot
              have hnotpos : ¬ (0 < y.1 b) := fun hp =>
                hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ b, (Finset.mem_filter.mp hb).2, hp⟩)
              have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
              simp [hy0]
          _ ≤ ∑ b : ↥C with v1.1 ∈ b.1, y.1 b / (b.1.card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun b _ _ => div_nonneg (y.2.1.1 b) (Nat.cast_nonneg _))
      exact (minIn_le hC _ a hv0a).trans (hbv0_le_bv1.trans (le_maxOut C _ a hw1a))
    · rw [Finset.not_nonempty_iff_eq_empty] at hsup
      let allSupp : Finset ↥C := Finset.univ.filter fun b => 0 < y.1 b
      have hex_zero : ∃ v0 : ↥(verts C), v0.1 ∈ a.1 ∧ baryFun C y.1 v0 = 0 := by
        by_cases hall : allSupp.Nonempty
        · obtain ⟨bmax, hbmax, hbmax_card⟩ := Finset.exists_max_image allSupp (fun b => b.1.card) hall
          have hnot_sub : ¬ (a.1 ⊆ bmax.1) := by
            intro h
            have hm : bmax ∈ supSupp := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h, (Finset.mem_filter.mp hbmax).2⟩
            rw [hsup] at hm; simp at hm
          obtain ⟨w0, hw0a, hw0b⟩ := Finset.not_subset.mp hnot_sub
          refine ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, ?_⟩
          refine Finset.sum_eq_zero fun b hb => ?_
          have hyb : y.1 b = 0 := by
            by_contra hne'
            have hpb : 0 < y.1 b := lt_of_le_of_ne (y.2.1.1 b) (Ne.symm hne')
            rcases y.2.2 b bmax hpb (Finset.mem_filter.mp hbmax).2 with h1 | h2
            · exact hw0b (h1 (Finset.mem_filter.mp hb).2)
            · have heq := Finset.eq_of_subset_of_card_le h2 (hbmax_card b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hpb⟩))
              exact hw0b (heq.symm.subset (Finset.mem_filter.mp hb).2)
          simp [hyb]
        · rw [Finset.not_nonempty_iff_eq_empty] at hall
          obtain ⟨w0, hw0a⟩ := (hC a.1 a.2).1
          refine ⟨⟨w0, mem_verts_of_mem a.2 hw0a⟩, hw0a, ?_⟩
          refine Finset.sum_eq_zero fun b _ => ?_
          have hnotpos : ¬ (0 < y.1 b) := fun hp => by
            have hm : b ∈ allSupp := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hp⟩
            rw [hall] at hm; simp at hm
          have hy0 : y.1 b = 0 := le_antisymm (le_of_not_gt hnotpos) (y.2.1.1 b)
          simp [hy0]
      obtain ⟨v0, hv0a, hv0z⟩ := hex_zero
      calc minIn hC (baryFun C y.1) a ≤ baryFun C y.1 v0 := minIn_le hC _ a hv0a
        _ = 0 := hv0z
        _ ≤ maxOut C (baryFun C y.1) a := zero_le_maxOut C _ a

private lemma bary_baryInv {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(activeReal C)) : baryFun C (baryInvFun hC x.1) = x.1 := by
  funext v
  obtain ⟨σ, hσC, hσsupp⟩ := x.2.2
  let S : Finset ℝ := (Finset.univ.image x.1).filter fun t => 0 < t ∧ t ≤ x.1 v
  let U : ℝ → Finset Z := fun t => (Finset.univ.filter fun u : ↥(verts C) => t ≤ x.1 u).image Subtype.val
  have hU_mem : ∀ t ∈ S, U t ∈ C := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨u0, _, hu0⟩ := Finset.mem_image.mp ht'.1
    have hUne : (U t).Nonempty :=
      ⟨u0.1, Finset.mem_image.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, le_of_eq hu0.symm⟩, rfl⟩⟩
    have hUsub : U t ⊆ σ := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      exact hσsupp u (lt_of_lt_of_le ht'.2.1 (Finset.mem_filter.mp hu).2)
    exact (hC σ hσC).2 (U t) hUsub hUne
  have hterm_eq : ∀ a : ↥C, baryInvFun hC x.1 a / (a.1.card : ℝ) = max 0 (minIn hC x.1 a - maxOut C x.1 a) := by
    intro a
    simp only [baryInvFun]
    have hne : (a.1.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (hC a.1 a.2).1)
    exact mul_div_cancel_left₀ _ hne
  simp only [baryFun, hterm_eq]
  let A_pos : Finset ↥C := Finset.univ.filter fun a => v.1 ∈ a.1 ∧ maxOut C x.1 a < minIn hC x.1 a
  have hsum_restrict :
      (∑ a : ↥C with v.1 ∈ a.1, max 0 (minIn hC x.1 a - maxOut C x.1 a)) =
      ∑ a ∈ A_pos, (minIn hC x.1 a - maxOut C x.1 a) := by
    calc (∑ a : ↥C with v.1 ∈ a.1, max 0 (minIn hC x.1 a - maxOut C x.1 a))
        = ∑ a ∈ A_pos, max 0 (minIn hC x.1 a - maxOut C x.1 a) := by
          symm
          refine Finset.sum_subset (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2.1⟩) ?_
          intro a ha hnot
          have hle : minIn hC x.1 a ≤ maxOut C x.1 a := by
            by_contra hlt
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.mem_filter.mp ha).2, lt_of_not_ge hlt⟩)
          exact max_eq_left (sub_nonpos.mpr hle)
      _ = ∑ a ∈ A_pos, (minIn hC x.1 a - maxOut C x.1 a) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          exact max_eq_right (sub_nonneg.mpr (le_of_lt (Finset.mem_filter.mp ha).2.2))
  rw [hsum_restrict]
  have hU_min : ∀ (t : ℝ) (ht : t ∈ S), minIn hC x.1 ⟨U t, hU_mem t ht⟩ = t := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    obtain ⟨u0, _, hu0⟩ := Finset.mem_image.mp ht'.1
    refine le_antisymm ?_ ?_
    · have hu0_mem : u0.1 ∈ U t :=
        Finset.mem_image.mpr ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ u0, le_of_eq hu0.symm⟩, rfl⟩
      calc minIn hC x.1 ⟨U t, hU_mem t ht⟩ ≤ x.1 u0 := minIn_le hC x.1 ⟨U t, hU_mem t ht⟩ hu0_mem
        _ = t := hu0
    · refine le_minIn hC x.1 ⟨U t, hU_mem t ht⟩ fun u hu => ?_
      obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hu
      have : u' = u := Subtype.ext heq
      subst this
      exact (Finset.mem_filter.mp hu').2
  have hU_max : ∀ (t : ℝ) (ht : t ∈ S), maxOut C x.1 ⟨U t, hU_mem t ht⟩ =
      (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _) := by
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    refine le_antisymm ?_ ?_
    · refine maxOut_le C x.1 ⟨U t, hU_mem t ht⟩ (Finset.le_max' _ 0 (Finset.mem_insert_self _ _)) ?_
      intro u hu_not
      have hult : x.1 u < t := by
        by_contra hge
        exact hu_not (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, le_of_not_gt hge⟩, rfl⟩)
      by_cases hupos : 0 < x.1 u
      · refine Finset.le_max' _ (x.1 u) (Finset.mem_insert_of_mem ?_)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ u),
          hupos, (le_of_lt hult).trans ht'.2.2⟩, hult⟩
      · have hu0 : x.1 u = 0 := le_antisymm (le_of_not_gt hupos) (x.2.1.1 u)
        rw [hu0]
        exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
    · refine Finset.max'_le _ _ _ fun y hy => ?_
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact zero_le_maxOut C x.1 _
      · have hy'' := Finset.mem_filter.mp hy'
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hy''.1).1
        refine le_maxOut C x.1 ⟨U t, hU_mem t ht⟩ ?_
        intro hu_mem
        obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hu_mem
        have : u' = u := Subtype.ext heq
        subst this
        exact absurd (Finset.mem_filter.mp hu').2 (not_le.mpr hy''.2)
  have hbij_sum :
      ∑ a ∈ A_pos, (minIn hC x.1 a - maxOut C x.1 a) =
      ∑ t ∈ S, (t - (insert (0 : ℝ) (S.filter (· < t))).max' (Finset.insert_nonempty _ _)) := by
    refine Finset.sum_bij (fun a _ => minIn hC x.1 a) ?_ ?_ ?_ ?_
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      obtain ⟨u0, _, hu0⟩ := exists_minIn_eq hC x.1 a
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u0, Finset.mem_univ u0, hu0⟩, ?_, ?_⟩
      · exact lt_of_le_of_lt (zero_le_maxOut C x.1 a) ha'.2.2
      · exact minIn_le hC x.1 a ha'.2.1
    · intro a1 ha1 a2 ha2 heq
      have ha1' := (Finset.mem_filter.mp ha1).2
      have ha2' := (Finset.mem_filter.mp ha2).2
      apply Subtype.ext
      ext w
      constructor
      · intro hw
        let u : ↥(verts C) := ⟨w, mem_verts_of_mem a1.2 hw⟩
        have hge : minIn hC x.1 a2 ≤ x.1 u := heq ▸ minIn_le hC x.1 a1 hw
        by_contra hnot
        exact absurd (hge.trans (le_maxOut C x.1 a2 hnot)) (not_le.mpr ha2'.2)
      · intro hw
        let u : ↥(verts C) := ⟨w, mem_verts_of_mem a2.2 hw⟩
        have hge : minIn hC x.1 a1 ≤ x.1 u := heq.symm ▸ minIn_le hC x.1 a2 hw
        by_contra hnot
        exact absurd (hge.trans (le_maxOut C x.1 a1 hnot)) (not_le.mpr ha1'.2)
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      let a : ↥C := ⟨U t, hU_mem t ht⟩
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_, ?_⟩, hU_min t ht⟩
      · exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ht'.2.2⟩, rfl⟩
      · rw [hU_min t ht, hU_max t ht, Finset.max'_lt_iff]
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact ht'.2.1
        · exact (Finset.mem_filter.mp hy').2
    · intro a ha
      have ha' := Finset.mem_filter.mp ha
      let t := minIn hC x.1 a
      have htS : t ∈ S := by
        obtain ⟨u0, _, hu0⟩ := exists_minIn_eq hC x.1 a
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u0, Finset.mem_univ u0, hu0⟩,
          lt_of_le_of_lt (zero_le_maxOut C x.1 a) ha'.2.2, minIn_le hC x.1 a ha'.2.1⟩
      have ha_eq : a = ⟨U t, hU_mem t htS⟩ := by
        apply Subtype.ext
        ext w
        constructor
        · intro hw
          exact Finset.mem_image.mpr ⟨⟨w, mem_verts_of_mem a.2 hw⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, minIn_le hC x.1 a hw⟩, rfl⟩
        · intro hw
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
          by_contra hnot
          exact absurd ((Finset.mem_filter.mp hu).2.trans (le_maxOut C x.1 a hnot)) (not_le.mpr ha'.2.2)
      rw [ha_eq, hU_min t htS, hU_max t htS]
  rw [hbij_sum, sum_pred_telescope S.card S rfl (fun t ht => (Finset.mem_filter.mp ht).2.1)]
  by_cases hvpos : 0 < x.1 v
  · have hxvS : x.1 v ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ v), hvpos, le_rfl⟩
    refine le_antisymm ?_ (Finset.le_max' _ (x.1 v) (Finset.mem_insert_of_mem hxvS))
    refine Finset.max'_le _ _ _ fun y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact le_of_lt hvpos
    · exact (Finset.mem_filter.mp hyS).2.2
  · have hv0 : x.1 v = 0 := le_antisymm (le_of_not_gt hvpos) (x.2.1.1 v)
    have hS_empty : S = ∅ := by
      ext t
      simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨_, h1, h2⟩
      linarith
    rw [hS_empty, hv0]
    simp

private lemma baryInv_mem_orderReal {Z : Type} {C : Finset (Finset Z)} (hC : IsSimpComplex C)
    (x : ↥(activeReal C)) : baryInvFun hC x.1 ∈ orderReal C := by
  refine ⟨⟨fun a => mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _), ?_⟩, ?_⟩
  · calc ∑ a : ↥C, baryInvFun hC x.1 a
        = ∑ v : ↥(verts C), baryFun C (baryInvFun hC x.1) v := (sum_baryFun hC _).symm
      _ = ∑ v : ↥(verts C), x.1 v := by rw [bary_baryInv hC x]
      _ = 1 := x.2.1.2
  · intro a b ha hb
    by_contra hnc
    push Not at hnc
    obtain ⟨w1, hw1a, hw1b⟩ := Finset.not_subset.mp hnc.1
    obtain ⟨w2, hw2b, hw2a⟩ := Finset.not_subset.mp hnc.2
    have ha_lt : maxOut C x.1 a < minIn hC x.1 a := by
      simp only [baryInvFun] at ha
      have hpos : 0 < max 0 (minIn hC x.1 a - maxOut C x.1 a) :=
        pos_of_mul_pos_right ha (Nat.cast_nonneg _)
      by_contra hle
      have : max 0 (minIn hC x.1 a - maxOut C x.1 a) = 0 :=
        max_eq_left (sub_nonpos.mpr (le_of_not_gt hle))
      linarith
    have hb_lt : maxOut C x.1 b < minIn hC x.1 b := by
      simp only [baryInvFun] at hb
      have hpos : 0 < max 0 (minIn hC x.1 b - maxOut C x.1 b) :=
        pos_of_mul_pos_right hb (Nat.cast_nonneg _)
      by_contra hle
      have : max 0 (minIn hC x.1 b - maxOut C x.1 b) = 0 :=
        max_eq_left (sub_nonpos.mpr (le_of_not_gt hle))
      linarith
    let v1 : ↥(verts C) := ⟨w1, mem_verts_of_mem a.2 hw1a⟩
    let v2 : ↥(verts C) := ⟨w2, mem_verts_of_mem b.2 hw2b⟩
    have h1 : x.1 v2 < x.1 v1 :=
      lt_of_le_of_lt (le_maxOut C x.1 a hw2a) (lt_of_lt_of_le ha_lt (minIn_le hC x.1 a hw1a))
    have h2 : x.1 v1 < x.1 v2 :=
      lt_of_le_of_lt (le_maxOut C x.1 b hw1b) (lt_of_lt_of_le hb_lt (minIn_le hC x.1 b hw2b))
    linarith

private noncomputable def orderReal_homeo_activeReal {Z : Type} {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) : ↥(orderReal C) ≃ₜ ↥(activeReal C) := by
  haveI : CompactSpace ↥(orderReal C) := compactSpace_orderReal C
  let e : ↥(orderReal C) ≃ ↥(activeReal C) :=
    { toFun := fun y => ⟨baryFun C y.1, baryFun_mem_activeReal hC y⟩
      invFun := fun x => ⟨baryInvFun hC x.1, baryInv_mem_orderReal hC x⟩
      left_inv := fun y => Subtype.ext (baryInv_bary hC y)
      right_inv := fun x => Subtype.ext (bary_baryInv hC x) }
  have hcont : Continuous e := by
    refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
    exact continuous_finsetSum _ fun a _ =>
      ((continuous_apply a).comp continuous_subtype_val).div_const _
  exact hcont.homeoOfEquivCompactToT2 (f := e)

private lemma isSimpComplex_collapse {Z : Type} {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    IsSimpComplex ((C.erase σ).erase τ) := by
  intro s hs
  have hs' := Finset.mem_erase.mp hs
  have hs'' := Finset.mem_erase.mp hs'.2
  refine ⟨(hC s hs''.2).1, fun t hts ht => ?_⟩
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hC s hs''.2).2 t hts ht⟩⟩
  · intro htτ
    subst htτ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs'.1 rfl
    · exact hs''.1 (hfree s hs''.2 hss)
  · intro htσ
    subst htσ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs''.1 rfl
    · exact hss.ne' (hfree s hs''.2 (hτσ.trans hss))

private lemma orderReal_hequiv_of_collapse {Z : Type} {C : Finset (Finset Z)}
    (hC : IsSimpComplex C) {σ τ : Finset Z}
    (hσ : σ ∈ C) (hτ : τ ∈ C) (hτσ : τ ⊂ σ) (hcard : σ.card = τ.card + 1)
    (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(orderReal C) ↥(orderReal ((C.erase σ).erase τ))) := by
  let C' := (C.erase σ).erase τ
  have hC' : IsSimpComplex C' := isSimpComplex_collapse hC hτσ hfree
  have hC'sub : C' ⊆ C := fun s hs => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs)
  have hverts_sub : verts C' ⊆ verts C := by
    intro w hw
    obtain ⟨s, hs, hws⟩ := Finset.mem_biUnion.mp hw
    exact mem_verts_of_mem (hC'sub hs) hws

  let subReal : Set (↥(verts C) → ℝ) :=
    {x | x ∈ stdSimplex ℝ ↥(verts C) ∧ ∃ ρ ∈ C', ∀ u : ↥(verts C), 0 < x u → u.1 ∈ ρ}
  have hsub_homeo : ↥subReal ≃ₜ ↥(activeReal C') :=
    { toFun := fun x => ⟨fun u => x.1 ⟨u.1, hverts_sub u.2⟩, by
        refine ⟨⟨fun u => x.2.1.1 _, ?_⟩, ?_⟩
        · have hzero : ∀ u : ↥(verts C), u.1 ∉ verts C' → x.1 u = 0 := by
            intro u hu
            obtain ⟨ρ, hρ, hsupp⟩ := x.2.2
            by_contra hne
            exact hu (mem_verts_of_mem hρ (hsupp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))))
          have hbij : ∑ u : ↥(verts C'), x.1 ⟨u.1, hverts_sub u.2⟩ =
              ∑ u : ↥(verts C) with u.1 ∈ verts C', x.1 u := by
            refine Finset.sum_bij (fun u _ => ⟨u.1, hverts_sub u.2⟩) ?_ ?_ ?_ ?_
            · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
            · intro u1 _ u2 _ h; exact Subtype.ext (congrArg (fun z : ↥(verts C) => z.1) h)
            · intro u hu; exact ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          rw [hbij]
          calc ∑ u : ↥(verts C) with u.1 ∈ verts C', x.1 u
              = ∑ u : ↥(verts C), x.1 u :=
                Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu =>
                  hzero u (fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))
            _ = 1 := x.2.1.2
        · obtain ⟨ρ, hρ, hsupp⟩ := x.2.2
          exact ⟨ρ, hρ, fun u hu => hsupp ⟨u.1, hverts_sub u.2⟩ hu⟩⟩
      invFun := fun y => ⟨fun u => if h : u.1 ∈ verts C' then y.1 ⟨u.1, h⟩ else 0, by
        refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
        · dsimp only
          split_ifs with h
          · exact y.2.1.1 ⟨u.1, h⟩
          · exact le_rfl
        · calc ∑ u : ↥(verts C), (if h : u.1 ∈ verts C' then y.1 ⟨u.1, h⟩ else 0)
              = ∑ u : ↥(verts C) with u.1 ∈ verts C', (if h : u.1 ∈ verts C' then y.1 ⟨u.1, h⟩ else 0) :=
                (Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => by
                  have hnot : u.1 ∉ verts C' := fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
                  simp [hnot]).symm
            _ = ∑ u : ↥(verts C'), y.1 u := by
                symm
                refine Finset.sum_bij (fun u _ => ⟨u.1, hverts_sub u.2⟩) ?_ ?_ ?_ ?_
                · intro u _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩
                · intro u1 _ u2 _ h; exact Subtype.ext (congrArg (fun z : ↥(verts C) => z.1) h)
                · intro u hu; exact ⟨⟨u.1, (Finset.mem_filter.mp hu).2⟩, Finset.mem_univ _, rfl⟩
                · intro u _; simp [u.2]
            _ = 1 := y.2.1.2
        · obtain ⟨ρ, hρ, hsupp⟩ := y.2.2
          refine ⟨ρ, hρ, fun u hu => ?_⟩
          by_cases h : u.1 ∈ verts C'
          · simp only [dif_pos h] at hu
            exact hsupp ⟨u.1, h⟩ hu
          · simp only [dif_neg h] at hu
            exact absurd hu (lt_irrefl 0)⟩
      left_inv := fun x => by
        apply Subtype.ext
        funext u
        dsimp only
        split_ifs with h
        · rfl
        · obtain ⟨ρ, hρ, hsupp⟩ := x.2.2
          symm
          by_contra hne
          exact h (mem_verts_of_mem hρ (hsupp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))))
      right_inv := fun y => by apply Subtype.ext; funext u; simp [u.2]
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
        exact (continuous_apply (⟨u.1, hverts_sub u.2⟩ : ↥(verts C))).comp continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
        by_cases h : u.1 ∈ verts C'
        · simp only [dif_pos h]
          exact (continuous_apply (⟨u.1, h⟩ : ↥(verts C'))).comp continuous_subtype_val
        · simp only [dif_neg h]
          exact continuous_const }

  have hsdiff_card : (σ \ τ).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hτσ.subset]; omega
  obtain ⟨v, hv_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card
  have hv_mem : v ∈ σ \ τ := hv_sdiff ▸ Finset.mem_singleton_self v
  have hvσ : v ∈ σ := (Finset.mem_sdiff.mp hv_mem).1
  have hvτ : v ∉ τ := (Finset.mem_sdiff.mp hv_mem).2
  have hσ_eq : σ = insert v τ := by
    ext w
    simp only [Finset.mem_insert]
    constructor
    · intro hw
      by_cases hwτ : w ∈ τ
      · exact Or.inr hwτ
      · left
        have : w ∈ σ \ τ := Finset.mem_sdiff.mpr ⟨hw, hwτ⟩
        rw [hv_sdiff] at this
        exact Finset.mem_singleton.mp this
    · rintro (rfl | hwτ)
      · exact hvσ
      · exact hτσ.subset hwτ
  have hτne : τ.Nonempty := (hC τ hτ).1
  let τV : Finset ↥(verts C) := Finset.univ.filter fun u => u.1 ∈ τ
  have hτVne : τV.Nonempty := by
    obtain ⟨w, hw⟩ := hτne
    exact ⟨⟨w, mem_verts_of_mem hτ hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  have hτVcard : τV.card = τ.card := by
    refine Finset.card_bij (fun (u : ↥(verts C)) _ => u.1) ?_ ?_ ?_
    · intro u hu; exact (Finset.mem_filter.mp hu).2
    · intro u1 _ u2 _ h; exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, mem_verts_of_mem hτ hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
  let vV : ↥(verts C) := ⟨v, mem_verts_of_mem hσ hvσ⟩

  let mFun : ↥(activeReal C) → ℝ := fun x => τV.inf' hτVne (fun u => x.1 u)
  have hmFun_cont : Continuous mFun := by
    have hall : ∀ s : Finset ↥(verts C), ∀ hs : s.Nonempty,
        Continuous fun x : ↥(activeReal C) => s.inf' hs fun u => x.1 u := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · have heq : (fun x : ↥(activeReal C) => (insert a s).inf' (Finset.insert_nonempty a s) fun u => x.1 u) =
              fun x => min (x.1 a) (s.inf' hs fun u => x.1 u) := by
            funext x; exact Finset.inf'_insert hs (fun u => x.1 u)
          rw [heq]
          exact ((continuous_apply a).comp continuous_subtype_val).min (ih hs)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          have heq : (fun x : ↥(activeReal C) => (insert a (∅ : Finset ↥(verts C))).inf' (Finset.insert_nonempty a ∅) fun u => x.1 u) =
              fun x => x.1 a := by
            funext x
            exact Finset.inf'_singleton (f := fun u : ↥(verts C) => x.1 u)
          rw [heq]
          exact (continuous_apply a).comp continuous_subtype_val
    exact hall τV hτVne
  have hm_nonneg : ∀ x : ↥(activeReal C), 0 ≤ mFun x := fun x =>
    Finset.le_inf' _ _ fun u _ => x.2.1.1 u
  have hm_le : ∀ x : ↥(activeReal C), ∀ u : ↥(verts C), u.1 ∈ τ → mFun x ≤ x.1 u := fun x u hu =>
    Finset.inf'_le (fun u => x.1 u) (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

  let Hval : unitInterval × ↥(activeReal C) → ↥(verts C) → ℝ := fun p u =>
    if u.1 ∈ τ then p.2.1 u - (p.1 : ℝ) * mFun p.2
    else if u.1 = v then p.2.1 u + (p.1 : ℝ) * (τ.card : ℝ) * mFun p.2
    else p.2.1 u
  have hH_mem : ∀ p : unitInterval × ↥(activeReal C), Hval p ∈ activeReal C := by
    intro ⟨t, x⟩
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    refine ⟨⟨fun u => ?_, ?_⟩, ?_⟩
    · dsimp only [Hval]
      split_ifs with h1 h2
      · have hle : (t : ℝ) * mFun x ≤ mFun x := mul_le_of_le_one_left (hm_nonneg x) ht1
        linarith [hm_le x u h1]
      · have hmul : 0 ≤ (t : ℝ) * (τ.card : ℝ) * mFun x :=
          mul_nonneg (mul_nonneg ht0 (Nat.cast_nonneg _)) (hm_nonneg x)
        linarith [x.2.1.1 u]
      · exact x.2.1.1 u
    · have hsum_split :
          (∑ u : ↥(verts C), Hval (t, x) u) =
          (∑ u : ↥(verts C), x.1 u) +
          (∑ u : ↥(verts C),
            if u.1 ∈ τ then -((t : ℝ) * mFun x)
            else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
            else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [Hval]
        split_ifs <;> ring
      rw [hsum_split, x.2.1.2]
      have hzero_delta :
          (∑ u : ↥(verts C),
            if u.1 ∈ τ then -((t : ℝ) * mFun x)
            else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
            else 0) = 0 := by
        have hdisj : Disjoint τV ({vV} : Finset ↥(verts C)) := by
          rw [Finset.disjoint_singleton_right]
          intro h
          exact hvτ (Finset.mem_filter.mp h).2
        have hsub_zero : ∀ u : ↥(verts C), u ∉ τV ∪ {vV} →
            (if u.1 ∈ τ then -((t : ℝ) * mFun x)
             else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
             else 0) = 0 := by
          intro u hu
          have h1 : u.1 ∉ τ := fun h => hu (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩))
          have h2 : u.1 ≠ v := fun h => hu (Finset.mem_union_right _ (Finset.mem_singleton.mpr (Subtype.ext h)))
          simp [h1, h2]
        rw [← Finset.sum_subset (Finset.subset_univ (τV ∪ {vV})) (fun u _ hu => hsub_zero u hu)]
        rw [Finset.sum_union hdisj, Finset.sum_singleton]
        have hs1 : ∑ u ∈ τV,
            (if u.1 ∈ τ then -((t : ℝ) * mFun x)
             else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x
             else 0) = -((τ.card : ℝ) * ((t : ℝ) * mFun x)) := by
          calc ∑ u ∈ τV, (if u.1 ∈ τ then -((t : ℝ) * mFun x)
                else if u.1 = v then (t : ℝ) * (τ.card : ℝ) * mFun x else 0)
              = ∑ _u ∈ τV, -((t : ℝ) * mFun x) := by
                refine Finset.sum_congr rfl fun u hu => ?_
                rw [if_pos (Finset.mem_filter.mp hu).2]
            _ = (τV.card : ℝ) * -((t : ℝ) * mFun x) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = -((τ.card : ℝ) * ((t : ℝ) * mFun x)) := by rw [hτVcard]; ring
        rw [hs1, if_neg hvτ, if_pos rfl]
        ring
      rw [hzero_delta, add_zero]
    · by_cases hm0 : mFun x = 0
      · have heq : Hval (t, x) = x.1 := by
          funext u; dsimp only [Hval]; rw [hm0]; split_ifs <;> ring
        rw [heq]; exact x.2.2
      · have hmpos : 0 < mFun x := lt_of_le_of_ne (hm_nonneg x) (Ne.symm hm0)
        obtain ⟨ρ, hρC, hρsupp⟩ := x.2.2
        have hτρ : τ ⊆ ρ := fun w hw =>
          hρsupp ⟨w, mem_verts_of_mem hτ hw⟩ (lt_of_lt_of_le hmpos (hm_le x ⟨w, mem_verts_of_mem hτ hw⟩ hw))
        have hρ_le_σ : ρ ⊆ σ := by
          rcases eq_or_ssubset_of_subset hτρ with rfl | hss
          · exact hτσ.subset
          · rw [hfree ρ hρC hss]
        refine ⟨σ, hσ, fun u hu => ?_⟩
        dsimp only [Hval] at hu
        split_ifs at hu with h1 h2
        · exact hτσ.subset h1
        · rw [h2]; exact hvσ
        · exact hρ_le_σ (hρsupp u hu)
  have hH_one_mem : ∀ x : ↥(activeReal C), Hval (1, x) ∈ subReal := by
    intro x
    have hact := hH_mem (1, x)
    refine ⟨hact.1, ?_⟩
    by_cases hm0 : mFun x = 0
    · have heq : Hval (1, x) = x.1 := by
        funext u; dsimp only [Hval]; rw [hm0]; split_ifs <;> ring
      rw [heq]
      obtain ⟨u0, hu0, hxu0⟩ := Finset.exists_mem_eq_inf' hτVne (fun u => x.1 u)
      have hxu0_zero : x.1 u0 = 0 := by
        have : mFun x = x.1 u0 := hxu0
        linarith
      obtain ⟨ρ, hρC, hρsupp⟩ := x.2.2
      let ρ' : Finset Z := ρ.erase u0.1
      have hρ'sub : ρ' ⊆ ρ := Finset.erase_subset _ _
      have hρ'supp : ∀ u : ↥(verts C), 0 < x.1 u → u.1 ∈ ρ' := by
        intro u hu
        refine Finset.mem_erase.mpr ⟨?_, hρsupp u hu⟩
        intro heq'
        have : u = u0 := Subtype.ext heq'
        subst this
        linarith
      have hρ'ne : ρ'.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hz : ∀ u : ↥(verts C), x.1 u = 0 := by
          intro u; by_contra hne
          have hmem := hρ'supp u (lt_of_le_of_ne (x.2.1.1 u) (Ne.symm hne))
          rw [h] at hmem; simp at hmem
        have hsum : ∑ u : ↥(verts C), x.1 u = 0 := Finset.sum_eq_zero fun u _ => hz u
        linarith [x.2.1.2]
      have hρ'C : ρ' ∈ C := (hC ρ hρC).2 ρ' hρ'sub hρ'ne
      have hu0τ : u0.1 ∈ τ := (Finset.mem_filter.mp hu0).2
      have hρ'ne_τ : ρ' ≠ τ := fun h => (Finset.notMem_erase u0.1 ρ) (show u0.1 ∈ ρ' from h.symm ▸ hu0τ)
      have hρ'ne_σ : ρ' ≠ σ := fun h => (Finset.notMem_erase u0.1 ρ) (show u0.1 ∈ ρ' from h.symm ▸ hτσ.subset hu0τ)
      exact ⟨ρ', Finset.mem_erase.mpr ⟨hρ'ne_τ, Finset.mem_erase.mpr ⟨hρ'ne_σ, hρ'C⟩⟩, hρ'supp⟩
    · have hmpos : 0 < mFun x := lt_of_le_of_ne (hm_nonneg x) (Ne.symm hm0)
      obtain ⟨u0, hu0, hxu0⟩ := Finset.exists_mem_eq_inf' hτVne (fun u => x.1 u)
      have hu0τ : u0.1 ∈ τ := (Finset.mem_filter.mp hu0).2
      have hxu0_eq : x.1 u0 = mFun x := hxu0.symm
      let σ' : Finset Z := σ.erase u0.1
      have hσ'sub : σ' ⊆ σ := Finset.erase_subset _ _
      have hσ'ne : σ'.Nonempty := ⟨v, Finset.mem_erase.mpr ⟨fun h => hvτ (h ▸ hu0τ), hvσ⟩⟩
      have hσ'C : σ' ∈ C := (hC σ hσ).2 σ' hσ'sub hσ'ne
      have hσ'ne_τ : σ' ≠ τ := fun h => hvτ (h ▸ Finset.mem_erase.mpr ⟨fun h' => hvτ (h' ▸ hu0τ), hvσ⟩)
      have hσ'ne_σ : σ' ≠ σ := by
        intro h
        have hmem : u0.1 ∈ σ' := h.symm ▸ hτσ.subset hu0τ
        exact Finset.notMem_erase u0.1 σ hmem
      refine ⟨σ', Finset.mem_erase.mpr ⟨hσ'ne_τ, Finset.mem_erase.mpr ⟨hσ'ne_σ, hσ'C⟩⟩, ?_⟩
      intro u hu
      have hmem_σ : u.1 ∈ σ := by
        obtain ⟨ρ, hρC, hρsupp⟩ := x.2.2
        have hτρ : τ ⊆ ρ := fun w hw =>
          hρsupp ⟨w, mem_verts_of_mem hτ hw⟩ (lt_of_lt_of_le hmpos (hm_le x ⟨w, mem_verts_of_mem hτ hw⟩ hw))
        have hρ_le_σ : ρ ⊆ σ := by
          rcases eq_or_ssubset_of_subset hτρ with rfl | hss
          · exact hτσ.subset
          · rw [hfree ρ hρC hss]
        dsimp only [Hval] at hu
        split_ifs at hu with h1 h2
        · exact hτσ.subset h1
        · rw [h2]; exact hvσ
        · exact hρ_le_σ (hρsupp u hu)
      refine Finset.mem_erase.mpr ⟨?_, hmem_σ⟩
      intro hu_eq
      have : u = u0 := Subtype.ext hu_eq
      subst this
      dsimp only [Hval] at hu
      rw [if_pos hu0τ, hxu0_eq] at hu
      simp at hu
  have hH_cont : Continuous fun p : unitInterval × ↥(activeReal C) => (⟨Hval p, hH_mem p⟩ : ↥(activeReal C)) := by
    refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    dsimp only [Hval]
    split_ifs
    · exact ((continuous_apply u).comp (continuous_subtype_val.comp continuous_snd)).sub
        ((continuous_subtype_val.comp continuous_fst).mul (hmFun_cont.comp continuous_snd))
    · exact ((continuous_apply u).comp (continuous_subtype_val.comp continuous_snd)).add
        (((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul (hmFun_cont.comp continuous_snd))
    · exact (continuous_apply u).comp (continuous_subtype_val.comp continuous_snd)
  let rMap : C(↥(activeReal C), ↥subReal) :=
    ⟨fun x => ⟨Hval (1, x), hH_one_mem x⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp (hH_cont.comp (continuous_const.prodMk continuous_id))) _⟩
  let iMap : C(↥subReal, ↥(activeReal C)) :=
    ⟨fun y => ⟨y.1, y.2.1, by obtain ⟨ρ, hρ, hsupp⟩ := y.2.2; exact ⟨ρ, hC'sub hρ, hsupp⟩⟩,
      Continuous.subtype_mk continuous_subtype_val _⟩
  have hm_zero_of_subReal : ∀ y : ↥subReal, mFun (iMap y) = 0 := by
    intro y
    obtain ⟨ρ, hρC', hρsupp⟩ := y.2.2
    have hnot_sub : ¬ (τ ⊆ ρ) := by
      intro hsub
      have hρC : ρ ∈ C := hC'sub hρC'
      rcases eq_or_ssubset_of_subset hsub with rfl | hss
      · exact (Finset.mem_erase.mp hρC').1 rfl
      · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hρC').2).1 (hfree ρ hρC hss)
    obtain ⟨w, hwτ, hwρ⟩ := Finset.not_subset.mp hnot_sub
    let uw : ↥(verts C) := ⟨w, mem_verts_of_mem hτ hwτ⟩
    have hyw : y.1 uw = 0 := by
      by_contra hne
      exact hwρ (hρsupp uw (lt_of_le_of_ne (y.2.1.1 uw) (Ne.symm hne)))
    refine le_antisymm ?_ (hm_nonneg _)
    calc mFun (iMap y) ≤ (iMap y).1 uw := hm_le (iMap y) uw hwτ
      _ = 0 := hyw
  have hri : rMap.comp iMap = ContinuousMap.id ↥subReal := by
    ext y u
    change Hval (1, iMap y) u = y.1 u
    dsimp only [Hval]
    rw [hm_zero_of_subReal y]
    change (if u.1 ∈ τ then y.1 u - (1 : unitInterval) * 0
      else if u.1 = v then y.1 u + (1 : unitInterval) * (τ.card : ℝ) * 0 else y.1 u) = y.1 u
    split_ifs <;> ring
  have hir : ContinuousMap.Homotopy (ContinuousMap.id ↥(activeReal C)) (iMap.comp rMap) :=
    { toContinuousMap := ⟨fun p => ⟨Hval p, hH_mem p⟩, hH_cont⟩
      map_zero_left := fun x => by
        apply Subtype.ext; funext u
        dsimp only [Hval]; split_ifs <;> simp
      map_one_left := fun x => by
        apply Subtype.ext; funext u; rfl }
  have hact_hequiv : ContinuousMap.HomotopyEquiv ↥(activeReal C) ↥subReal :=
    { toFun := rMap
      invFun := iMap
      left_inv := ⟨hir.symm⟩
      right_inv := by rw [hri] }
  let e1 : ↥(orderReal C) ≃ₜ ↥(activeReal C) := orderReal_homeo_activeReal hC
  let e2 : ↥(activeReal C') ≃ₜ ↥(orderReal C') := (orderReal_homeo_activeReal hC').symm
  exact ⟨(e1.toHomotopyEquiv.trans hact_hequiv).trans (hsub_homeo.toHomotopyEquiv.trans e2.toHomotopyEquiv)⟩

private lemma contractible_of_simpleEquiv {Z Y : Type} [Fintype Z] [Fintype Y]
    {F : Finset (Finset Z)} {K : Finset (Finset Y)}
    (hF : IsSimpComplex F) (hK : IsSimpComplex K)
    (hcontrF : ContractibleSpace ↥(simpReal F))
    (hKF : ∀ P : ∀ {W : Type}, Finset (Finset W) → Prop,
      (∀ {W U : Type} {C : Finset (Finset W)} {D : Finset (Finset U)} (e : C ≃ D),
        (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P D) →
      (∀ {W : Type} {C : Finset (Finset W)} (σ τ),
        (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
        σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) →
        (P C ↔ P ((C.erase σ).erase τ))) →
      P K → P F) :
    ContractibleSpace ↥(simpReal K) := by
  by_contra hnotK
  have hnot_ordK : ¬ ContractibleSpace ↥(orderReal K) := by
    intro hc
    apply hnotK
    exact (((simpReal_homeo_activeReal K).trans (orderReal_homeo_activeReal hK).symm).contractibleSpace_iff).mpr hc
  have hnot_ordF : ¬ ContractibleSpace ↥(orderReal F) :=
    hKF (fun {W} C => ¬ ContractibleSpace ↥(orderReal C))
      (fun {W U} {C} {D} e he hnotC hD =>
        hnotC (((orderReal_homeo_of_facePosetIso e he).contractibleSpace_iff).mpr hD))
      (fun {W} {C} σ τ hC hσ hτ hτσ hcard hfree => by
        obtain ⟨heq⟩ := orderReal_hequiv_of_collapse hC hσ hτ hτσ hcard hfree
        exact not_congr heq.contractibleSpace_iff)
      hnot_ordK
  apply hnot_ordF
  exact (((orderReal_homeo_activeReal hF).trans (simpReal_homeo_activeReal F).symm).contractibleSpace_iff).mpr hcontrF

private def Simp {Z : Type} (C : Finset (Finset Z)) : Prop :=
  ∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C

private def EC {Z : Type} (C C' : Finset (Finset Z)) : Prop :=
  Simp C ∧ ∃ σ τ, σ ∈ C ∧ τ ∈ C ∧ τ ⊂ σ ∧ σ.card = τ.card + 1 ∧ (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) ∧
    C' = (C.erase σ).erase τ

private abbrev Red {Z : Type} : Finset (Finset Z) → Finset (Finset Z) → Prop := Relation.ReflTransGen EC

private lemma simp_collapse {Z : Type} {C : Finset (Finset Z)}
    (hC : Simp C) {σ τ : Finset Z}
    (hτσ : τ ⊂ σ) (hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) :
    Simp ((C.erase σ).erase τ) := by
  intro s hs
  have hs' := Finset.mem_erase.mp hs
  have hs'' := Finset.mem_erase.mp hs'.2
  refine ⟨(hC s hs''.2).1, fun t hts ht => ?_⟩
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, (hC s hs''.2).2 t hts ht⟩⟩
  · intro htτ
    subst htτ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs'.1 rfl
    · exact hs''.1 (hfree s hs''.2 hss)
  · intro htσ
    subst htσ
    rcases eq_or_ssubset_of_subset hts with rfl | hss
    · exact hs''.1 rfl
    · exact hss.ne' (hfree s hs''.2 (hτσ.trans hss))

private lemma EC.simp {Z : Type} {C C' : Finset (Finset Z)} (h : EC C C') : Simp C' := by
  obtain ⟨hC, σ, τ, _, _, h3, _, h5, rfl⟩ := h
  exact simp_collapse hC h3 h5

private lemma EC.sub {Z : Type} {C C' : Finset (Finset Z)} (h : EC C C') : C' ⊆ C := by
  obtain ⟨hC, σ, τ, _, _, h3, _, h5, rfl⟩ := h
  exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)

private lemma Red.sub {Z : Type} {C C' : Finset (Finset Z)} (h : Red C C') : C' ⊆ C := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | tail _ h ih => exact h.sub.trans ih

private lemma batch_collapse {Z : Type}
    :
    ∀ k : ℕ, ∀ (C S : Finset (Finset Z)) (x : Z),
      S.card = k → Simp C → S ⊆ C →
      (∀ τ ∈ S, x ∉ τ ∧ insert x τ ∈ C ∧ insert x τ ∉ S) →
      (∀ τ ∈ S, ∀ ρ ∈ C, τ ⊂ ρ → ρ ∈ S ∨ ρ ∈ S.image (insert x)) →
      Red C (C \ (S ∪ S.image (insert x))) := by
  intro k
  induction k with
  | zero =>
    intro C S x hk _ _ _ _
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    have h0 : C \ (∅ ∪ (∅ : Finset (Finset Z)).image (insert x)) = C := by simp
    rw [h0]
  | succ k ih =>
    intro C S x hk hC hSC hpair hclosed
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨τ, hτS, hτmax⟩ := Finset.exists_max_image S Finset.card hSne
    let σ := insert x τ
    have hxτ : x ∉ τ := (hpair τ hτS).1
    have hσC : σ ∈ C := (hpair τ hτS).2.1
    have hτC : τ ∈ C := hSC hτS
    have hτσ : τ ⊂ σ := Finset.ssubset_insert hxτ
    have hcard : σ.card = τ.card + 1 := Finset.card_insert_of_notMem hxτ
    have hfree : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ := by
      intro ρ hρC hτρ
      rcases hclosed τ hτS ρ hρC hτρ with hρS | hρT
      · exfalso
        have hle := hτmax ρ hρS
        have hlt := Finset.card_lt_card hτρ
        omega
      · obtain ⟨τ', hτ'S, rfl⟩ := Finset.mem_image.mp hρT
        have hτsub : τ ⊆ τ' := by
          intro a ha
          rcases Finset.mem_insert.mp (hτρ.1 ha) with rfl | hmem
          · exact absurd ha hxτ
          · exact hmem
        have hle := hτmax τ' hτ'S
        have heq : τ = τ' := Finset.eq_of_subset_of_card_le hτsub hle
        rw [← heq]
    have hstep : Red C ((C.erase σ).erase τ) := Relation.ReflTransGen.single ⟨hC, σ, τ, hσC, hτC, hτσ, hcard, hfree, rfl⟩
    let C' := (C.erase σ).erase τ
    let S' := S.erase τ
    have hC' : Simp C' := simp_collapse hC hτσ hfree
    have hS'card : S'.card = k := by
      rw [Finset.card_erase_of_mem hτS, hk]; simp
    have hS'C' : S' ⊆ C' := by
      intro s hs
      have hs' := Finset.mem_erase.mp hs
      refine Finset.mem_erase.mpr ⟨hs'.1, Finset.mem_erase.mpr ⟨?_, hSC hs'.2⟩⟩
      intro hsσ
      subst hsσ
      exact (hpair τ hτS).2.2 hs'.2
    have hpair' : ∀ t ∈ S', x ∉ t ∧ insert x t ∈ C' ∧ insert x t ∉ S' := by
      intro t ht
      have ht' := Finset.mem_erase.mp ht
      have hp := hpair t ht'.2
      refine ⟨hp.1, ?_, fun h => hp.2.2 (Finset.mem_of_mem_erase h)⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hp.2.1⟩⟩
      · intro h; exact hxτ (h ▸ Finset.mem_insert_self x t)
      · intro h
        dsimp only [σ] at h
        apply ht'.1
        ext a
        constructor
        · intro ha
          rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_of_mem ha) with rfl | haτ
          · exact absurd ha hp.1
          · exact haτ
        · intro ha
          rcases Finset.mem_insert.mp (h.symm ▸ Finset.mem_insert_of_mem ha) with rfl | hat
          · exact absurd ha hxτ
          · exact hat
    have hclosed' : ∀ t ∈ S', ∀ ρ ∈ C', t ⊂ ρ → ρ ∈ S' ∨ ρ ∈ S'.image (insert x) := by
      intro t ht ρ hρ htρ
      have ht' := Finset.mem_erase.mp ht
      have hρ' := Finset.mem_erase.mp hρ
      have hρ'' := Finset.mem_erase.mp hρ'.2
      rcases hclosed t ht'.2 ρ hρ''.2 htρ with hρS | hρT
      · left; exact Finset.mem_erase.mpr ⟨hρ'.1, hρS⟩
      · right
        obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hρT
        refine Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨?_, huS⟩, rfl⟩
        intro huτ
        subst huτ
        exact hρ''.1 rfl
    have hrec := ih C' S' x hS'card hC' hS'C' hpair' hclosed'
    have hset : C' \ (S' ∪ S'.image (insert x)) = C \ (S ∪ S.image (insert x)) := by
      ext s
      simp only [C', S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨hsτ, hsσ, hsC⟩, hnot⟩
        refine ⟨hsC, ?_⟩
        rintro (hsS | ⟨u, huS, rfl⟩)
        · exact hnot (Or.inl ⟨hsτ, hsS⟩)
        · by_cases huτ : u = τ
          · subst huτ; exact hsσ rfl
          · exact hnot (Or.inr ⟨u, ⟨huτ, huS⟩, rfl⟩)
      · rintro ⟨hsC, hnot⟩
        have hsτ : s ≠ τ := fun h => hnot (Or.inl (h ▸ hτS))
        have hsσ : s ≠ σ := fun h => hnot (Or.inr ⟨τ, hτS, h.symm⟩)
        refine ⟨⟨hsτ, hsσ, hsC⟩, ?_⟩
        rintro (⟨_, hsS⟩ | ⟨u, ⟨_, huS⟩, rfl⟩)
        · exact hnot (Or.inl hsS)
        · exact hnot (Or.inr ⟨u, huS, rfl⟩)
    rw [hset] at hrec
    exact hstep.trans hrec

private lemma matching {A ι : Type} [PartialOrder ι]
    (κ : Finset A → ι) (x : ι → A) :
    ∀ (n : ℕ) (Z R : Finset (Finset A)), R.card ≤ n → Simp Z → R ⊆ Z →
      (∀ s ∈ R, ∀ s' ∈ Z, s ⊂ s' → s' ∈ R ∧ κ s' ≤ κ s) →
      (∀ s ∈ R, insert (x (κ s)) s ∈ R ∧ κ (insert (x (κ s)) s) = κ s) →
      (∀ s ∈ R, s.erase (x (κ s)) ∈ R ∧ κ (s.erase (x (κ s))) = κ s) →
      Red Z (Z \ R) := by
  intro n
  induction n with
  | zero =>
    intro Z R hR _ _ _ _ _
    have : R = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this; rw [Finset.sdiff_empty]
  | succ n ih =>
    intro Z R hR hZ hRZ hup hins hers
    rcases R.eq_empty_or_nonempty with rfl | hRne
    · rw [Finset.sdiff_empty]
    obtain ⟨k, hk⟩ := (R.image κ).exists_minimal (hRne.image κ)
    obtain ⟨s0, hs0R, hs0k⟩ := Finset.mem_image.mp hk.1
    have hmin : ∀ s ∈ R, κ s ≤ k → κ s = k := fun s hs h =>
      le_antisymm h (hk.2 (Finset.mem_image_of_mem κ hs) h)
    let S := R.filter fun s => κ s = k ∧ x k ∉ s
    let Rk := R.filter fun s => κ s = k
    have hSmem : ∀ s, s ∈ S ↔ s ∈ R ∧ κ s = k ∧ x k ∉ s := fun s => Finset.mem_filter
    have hRkmem : ∀ s, s ∈ Rk ↔ s ∈ R ∧ κ s = k := fun s => Finset.mem_filter
    have hset : S ∪ S.image (insert (x k)) = Rk := by
      ext s
      rw [Finset.mem_union, Finset.mem_image, hRkmem]
      constructor
      · rintro (h | ⟨t, ht, rfl⟩)
        · exact ⟨((hSmem s).mp h).1, ((hSmem s).mp h).2.1⟩
        · obtain ⟨h1, h2, _⟩ := (hSmem t).mp ht
          have := hins t h1; rw [h2] at this; exact this
      · rintro ⟨h1, h2⟩
        by_cases hx : x k ∈ s
        · right
          have := hers s h1; rw [h2] at this
          exact ⟨s.erase (x k), (hSmem _).mpr ⟨this.1, this.2, Finset.notMem_erase _ _⟩, Finset.insert_erase hx⟩
        · exact Or.inl ((hSmem s).mpr ⟨h1, h2, hx⟩)
    have hupk : ∀ s ∈ Rk, ∀ s' ∈ Z, s ⊂ s' → s' ∈ Rk := by
      intro s hs s' hs' hss
      obtain ⟨h1, h2⟩ := (hRkmem s).mp hs
      obtain ⟨h3, h4⟩ := hup s h1 s' hs' hss
      exact (hRkmem s').mpr ⟨h3, hmin s' h3 (h2 ▸ h4)⟩
    have hb := batch_collapse S.card Z S (x k) rfl hZ (fun s hs => hRZ ((hSmem s).mp hs).1)
      (by
        intro τ hτ
        obtain ⟨h1, h2, h3⟩ := (hSmem τ).mp hτ
        have h4 := hins τ h1; rw [h2] at h4
        exact ⟨h3, hRZ h4.1, fun h => ((hSmem _).mp h).2.2 (Finset.mem_insert_self _ _)⟩)
      (by
        intro τ hτ ρ hρ hτρ
        have hτk : τ ∈ Rk := by rw [← hset]; exact Finset.mem_union_left _ hτ
        have := hupk τ hτk ρ hρ hτρ
        rw [← hset] at this; exact Finset.mem_union.mp this)
    rw [hset] at hb
    have hRkR : Rk ⊆ R := Finset.filter_subset _ _
    have hs0Rk : s0 ∈ Rk := (hRkmem s0).mpr ⟨hs0R, hs0k⟩
    have hcard : (R \ Rk).card ≤ n := by
      have h1 : (R \ Rk).card < R.card := Finset.card_lt_card
        ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h hs0R)).2 hs0Rk⟩
      omega
    have hrec := ih (Z \ Rk) (R \ Rk) hcard
      (by
        intro s hs
        obtain ⟨hsZ, hsk⟩ := Finset.mem_sdiff.mp hs
        refine ⟨(hZ s hsZ).1, fun t hts ht => Finset.mem_sdiff.mpr ⟨(hZ s hsZ).2 t hts ht, fun htk => hsk ?_⟩⟩
        rcases eq_or_ssubset_of_subset hts with rfl | hss
        · exact htk
        · exact hupk t htk s hsZ hss)
      (Finset.sdiff_subset_sdiff hRZ (Finset.Subset.refl _))
      (by
        intro s hs s' hs' hss
        obtain ⟨h1, h2⟩ := hup s (Finset.mem_sdiff.mp hs).1 s' (Finset.mem_sdiff.mp hs').1 hss
        exact ⟨Finset.mem_sdiff.mpr ⟨h1, (Finset.mem_sdiff.mp hs').2⟩, h2⟩)
      (by
        intro s hs
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨h3, h4⟩ := hins s h1
        exact ⟨Finset.mem_sdiff.mpr ⟨h3, fun h => h2 ((hRkmem s).mpr ⟨h1, h4 ▸ ((hRkmem _).mp h).2⟩)⟩, h4⟩)
      (by
        intro s hs
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
        obtain ⟨h3, h4⟩ := hers s h1
        exact ⟨Finset.mem_sdiff.mpr ⟨h3, fun h => h2 ((hRkmem s).mpr ⟨h1, h4 ▸ ((hRkmem _).mp h).2⟩)⟩, h4⟩)
    have hfin : (Z \ Rk) \ (R \ Rk) = Z \ R := by
      ext s; simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun h => h3 ⟨h, h2⟩⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h => h2 (hRkR h)⟩, fun h => h2 h.1⟩
    rw [hfin] at hrec
    exact hb.trans hrec

private lemma matchRed {A ι : Type} [inst : DecidableEq A] [PartialOrder ι] {Z B : Finset (Finset A)}
    (hZ : Simp Z) (hB : Simp B) (hBZ : B ⊆ Z)
    (κ : Finset A → ι) (x : ι → A) (hmono : ∀ s s', s ⊆ s' → κ s' ≤ κ s)
    (hins : ∀ s ∈ Z, s ∉ B → insert (x (κ s)) s ∈ Z ∧ κ (insert (x (κ s)) s) = κ s)
    (hers : ∀ s ∈ Z, s ∉ B → (s.erase (x (κ s))).Nonempty ∧ s.erase (x (κ s)) ∉ B ∧
      κ (s.erase (x (κ s))) = κ s) : Red Z B := by
  have hinst : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hinst
  have h := matching κ x _ Z (Z \ B) le_rfl hZ Finset.sdiff_subset
    (fun s hs s' hs' hss => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
      exact ⟨Finset.mem_sdiff.mpr ⟨hs', fun h => h2 ((hB s' h).2 s hss.subset (hZ s h1).1)⟩, hmono _ _ hss.subset⟩)
    (fun s hs => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨h3, h4⟩ := hins s h1 h2
      exact ⟨Finset.mem_sdiff.mpr ⟨h3, fun h => h2 ((hB _ h).2 s (Finset.subset_insert _ _) (hZ s h1).1)⟩, h4⟩)
    (fun s hs => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨h3, h4, h5⟩ := hers s h1 h2
      exact ⟨Finset.mem_sdiff.mpr ⟨(hZ s h1).2 _ (Finset.erase_subset _ _) h3, h4⟩, h5⟩)
  rwa [Finset.sdiff_sdiff_eq_self hBZ] at h

private lemma EC_mk {Z : Type} [inst : DecidableEq Z] {C C' : Finset (Finset Z)} (hC : Simp C) (σ τ : Finset Z) (h1 : σ ∈ C) (h2 : τ ∈ C)
    (h3 : τ ⊂ σ) (h4 : σ.card = τ.card + 1) (h5 : ∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) (h6 : ∀ s, s ∈ C' ↔ s ≠ τ ∧ s ≠ σ ∧ s ∈ C) : EC C C' := by
  have hinst : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst hinst
  refine ⟨hC, σ, τ, h1, h2, h3, h4, h5, ?_⟩
  ext s
  rw [Finset.mem_erase, Finset.mem_erase, h6]

private lemma EC_mem {Z : Type} {C D : Finset (Finset Z)} {σ τ : Finset Z} (h : D = (C.erase σ).erase τ) :
    ∀ s, s ∈ D ↔ s ≠ τ ∧ s ≠ σ ∧ s ∈ C := by
  intro s; rw [h, Finset.mem_erase, Finset.mem_erase]

private noncomputable def Img {V Z : Type} [Fintype Z] (a : V → Z) (C : Finset (Finset V)) : Finset (Finset Z) :=
  univ.filter fun s => ∃ w ∈ C, ∀ y, y ∈ s ↔ ∃ v ∈ w, a v = y

private lemma mem_Img {V Z : Type} [Fintype Z] {a : V → Z} {C : Finset (Finset V)} {s : Finset Z} :
    s ∈ Img a C ↔ ∃ w ∈ C, ∀ y, y ∈ s ↔ ∃ v ∈ w, a v = y := by
  simp [Img]

private lemma image_mem_Img {V Z : Type} [Fintype Z] [DecidableEq Z] {a : V → Z} {C : Finset (Finset V)} {w : Finset V} (h : w ∈ C) :
    w.image a ∈ Img a C := mem_Img.mpr ⟨w, h, fun y => Finset.mem_image⟩

private lemma mem_Img_iff {V Z : Type} [Fintype Z] [DecidableEq Z] {a : V → Z} {C : Finset (Finset V)} {s : Finset Z} :
    s ∈ Img a C ↔ ∃ w ∈ C, w.image a = s := by
  rw [mem_Img]
  constructor
  · rintro ⟨w, h, h'⟩; exact ⟨w, h, by ext y; rw [h', Finset.mem_image]⟩
  · rintro ⟨w, h, rfl⟩; exact ⟨w, h, fun y => Finset.mem_image⟩

private lemma simp_Img {V Z : Type} [Fintype Z] {a : V → Z} {C : Finset (Finset V)} (hC : Simp C) : Simp (Img a C) := by
  intro s hs
  obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
  refine ⟨(hC w hw).1.image a, fun t hts ht => mem_Img.mpr ⟨w.filter fun v => a v ∈ t, ?_, ?_⟩⟩
  · refine (hC w hw).2 _ (Finset.filter_subset _ _) ?_
    obtain ⟨y, hy⟩ := ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hy)
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hts hy)
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2

private lemma Img_Img {V Z Y : Type} [Fintype Z] [Fintype Y] (a : V → Z) (b : Z → Y) (C : Finset (Finset V)) :
    Img b (Img a C) = Img (b ∘ a) C := by
  ext s
  rw [mem_Img_iff, mem_Img_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_Img_iff.mp hw
    exact ⟨u, hu, (Finset.image_image).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.image a, image_mem_Img hu, Finset.image_image⟩

private lemma image_mem_iff {V Z : Type} [Fintype Z] [DecidableEq Z] {a : V → Z} (ha : Injective a) {C : Finset (Finset V)} {w : Finset V} :
    w.image a ∈ Img a C ↔ w ∈ C := by
  constructor
  · intro h
    obtain ⟨u, hu, h'⟩ := mem_Img_iff.mp h
    rwa [← Finset.image_injective ha h']
  · exact image_mem_Img

private lemma EC_Img {V Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) {C C' : Finset (Finset V)} (h : EC C C') :
    EC (Img a C) (Img a C') := by
  obtain ⟨hC, σ, τ, h1, h2, h3, h4, h5, rfl⟩ := h
  refine ⟨simp_Img hC, σ.image a, τ.image a, image_mem_Img h1, image_mem_Img h2, ?_, ?_, ?_, ?_⟩
  · exact (Finset.image_ssubset_image ha).mpr h3
  · rw [Finset.card_image_of_injective _ ha, Finset.card_image_of_injective _ ha, h4]
  · intro ρ hρ hτρ
    obtain ⟨u, hu, rfl⟩ := mem_Img_iff.mp hρ
    rw [h5 u hu ((Finset.image_ssubset_image ha).mp hτρ)]
  · ext s
    rw [Finset.mem_erase, Finset.mem_erase]
    constructor
    · intro hs
      obtain ⟨u, hu, rfl⟩ := mem_Img_iff.mp hs
      rw [Finset.mem_erase, Finset.mem_erase] at hu
      exact ⟨fun h => hu.1 (Finset.image_injective ha h), fun h => hu.2.1 (Finset.image_injective ha h), image_mem_Img hu.2.2⟩
    · rintro ⟨h6, h7, h8⟩
      obtain ⟨u, hu, rfl⟩ := mem_Img_iff.mp h8
      exact image_mem_Img (Finset.mem_erase.mpr ⟨fun h => h6 (h ▸ rfl), Finset.mem_erase.mpr ⟨fun h => h7 (h ▸ rfl), hu⟩⟩)

private lemma Red_Img {V Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) {C C' : Finset (Finset V)} (h : Red C C') :
    Red (Img a C) (Img a C') :=
  by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.tail (EC_Img ha h)

variable {V ι L : Type} [Fintype V] [Fintype ι] [Fintype L] [LinearOrder L]

private def Base (X : Finset (Finset V)) (s : Finset (V ⊕ ι × Option L)) : Prop := ∃ w ∈ X, ∀ y ∈ s, ∃ v ∈ w, y = inl v
private def Cone (S : ι → Finset (Finset L)) (s : Finset (V ⊕ ι × Option L)) : Prop :=
  ∃ i, ∃ σ ∈ S i, ∀ y ∈ s, y = inr (i, none) ∨ ∃ u ∈ σ, y = inr (i, some u)
private def Cyl (S : ι → Finset (Finset L)) (f : ι → L → V) (s : Finset (V ⊕ ι × Option L)) : Prop :=
  ∃ i, ∃ σ ∈ S i, ∃ t, ∀ y ∈ s, (∃ u ∈ σ, u ≤ t ∧ y = inr (i, some u)) ∨ ∃ u ∈ σ, t ≤ u ∧ y = inl (f i u)
private def Cyl2 (S : ι → Finset (Finset L)) (f f' : ι → L → V) (s : Finset (V ⊕ ι × Option L)) : Prop :=
  ∃ i, ∃ σ ∈ S i, ∃ t, ∀ y ∈ s, (∃ u ∈ σ, u ≤ t ∧ y = inr (i, some u)) ∨ ∃ u ∈ σ, t ≤ u ∧ (y = inl (f i u) ∨ y = inl (f' i u))

private noncomputable def Att (X : Finset (Finset V)) (S : ι → Finset (Finset L)) (f : ι → L → V) :
    Finset (Finset (V ⊕ ι × Option L)) :=
  univ.filter fun s => s.Nonempty ∧ (Base X s ∨ Cone S s ∨ Cyl S f s)
private noncomputable def Dbl (X : Finset (Finset V)) (S : ι → Finset (Finset L)) (f f' : ι → L → V) :
    Finset (Finset (V ⊕ ι × Option L)) :=
  univ.filter fun s => s.Nonempty ∧ (Base X s ∨ Cone S s ∨ Cyl2 S f f' s)

private lemma mem_Att {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} {s} :
    s ∈ Att X S f ↔ s.Nonempty ∧ (Base X s ∨ Cone S s ∨ Cyl S f s) := by simp [Att]
private lemma mem_Dbl {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f f' : ι → L → V} {s} :
    s ∈ Dbl X S f f' ↔ s.Nonempty ∧ (Base X s ∨ Cone S s ∨ Cyl2 S f f' s) := by simp [Dbl]

private lemma Base.mono {X : Finset (Finset V)} {s t : Finset (V ⊕ ι × Option L)} (h : Base X s) (hts : t ⊆ s) : Base X t := by
  obtain ⟨w, hw, h⟩ := h; exact ⟨w, hw, fun y hy => h y (hts hy)⟩
private lemma Cone.mono {S : ι → Finset (Finset L)} {s t : Finset (V ⊕ ι × Option L)} (h : Cone S s) (hts : t ⊆ s) : Cone S t := by
  obtain ⟨i, w, hw, h⟩ := h; exact ⟨i, w, hw, fun y hy => h y (hts hy)⟩
private lemma Cyl.mono {S : ι → Finset (Finset L)} {f : ι → L → V} {s t : Finset (V ⊕ ι × Option L)} (h : Cyl S f s) (hts : t ⊆ s) : Cyl S f t := by
  obtain ⟨i, w, hw, k, h⟩ := h; exact ⟨i, w, hw, k, fun y hy => h y (hts hy)⟩
private lemma Cyl2.mono {S : ι → Finset (Finset L)} {f f' : ι → L → V} {s t : Finset (V ⊕ ι × Option L)} (h : Cyl2 S f f' s) (hts : t ⊆ s) : Cyl2 S f f' t := by
  obtain ⟨i, w, hw, k, h⟩ := h; exact ⟨i, w, hw, k, fun y hy => h y (hts hy)⟩

private lemma simp_Att {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} : Simp (Att X S f) := by
  intro s hs
  obtain ⟨h, h'⟩ := mem_Att.mp hs
  exact ⟨h, fun t hts ht => mem_Att.mpr ⟨ht, h'.imp (·.mono hts) (Or.imp (·.mono hts) (·.mono hts))⟩⟩
private lemma simp_Dbl {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f f' : ι → L → V} : Simp (Dbl X S f f') := by
  intro s hs
  obtain ⟨h, h'⟩ := mem_Dbl.mp hs
  exact ⟨h, fun t hts ht => mem_Dbl.mpr ⟨ht, h'.imp (·.mono hts) (Or.imp (·.mono hts) (·.mono hts))⟩⟩

private lemma Dbl_comm (X : Finset (Finset V)) (S : ι → Finset (Finset L)) (f f' : ι → L → V) : Dbl X S f f' = Dbl X S f' f := by
  ext s
  rw [mem_Dbl, mem_Dbl]
  have : Cyl2 S f f' s ↔ Cyl2 S f' f s := by
    unfold Cyl2
    simp only [or_comm (a := _ = inl (f _ _))]
  rw [this]

private noncomputable def nv (s : Finset (V ⊕ ι × Option L)) : Finset (ι × L) := univ.filter fun p => inr (p.1, some p.2) ∈ s

private lemma mem_nv {s : Finset (V ⊕ ι × Option L)} {p} : p ∈ nv s ↔ inr (p.1, some p.2) ∈ s := by simp [nv]

private noncomputable def tg (z : V ⊕ ι × Option L) (f : ι → L → V) (K : (Finset (ι × L))ᵒᵈ) : V ⊕ ι × Option L :=
  if h : ∃ p ∈ OrderDual.ofDual K, ∀ q ∈ OrderDual.ofDual K, q.2 ≤ p.2 then inl (f h.choose.1 h.choose.2) else z

private lemma tg_spec (z : V ⊕ ι × Option L) (f : ι → L → V) {s : Finset (V ⊕ ι × Option L)} (h : (nv s).Nonempty) :
    ∃ p ∈ nv s, (∀ q ∈ nv s, q.2 ≤ p.2) ∧ tg z f (OrderDual.toDual (nv s)) = inl (f p.1 p.2) := by
  have h' : ∃ p ∈ OrderDual.ofDual (OrderDual.toDual (nv s)), ∀ q ∈ OrderDual.ofDual (OrderDual.toDual (nv s)), q.2 ≤ p.2 :=
    Finset.exists_max_image (nv s) (fun p => p.2) h
  refine ⟨h'.choose, h'.choose_spec.1, h'.choose_spec.2, ?_⟩
  unfold tg
  rw [dif_pos h']

private lemma nv_insert (s : Finset (V ⊕ ι × Option L)) (v : V) : nv (insert (inl v) s) = nv s := by
  ext p; simp [mem_nv]
private lemma nv_erase (s : Finset (V ⊕ ι × Option L)) (v : V) : nv (s.erase (inl v)) = nv s := by
  ext p; simp [mem_nv]
private lemma nv_mono {s s' : Finset (V ⊕ ι × Option L)} (h : s ⊆ s') : OrderDual.toDual (nv s') ≤ OrderDual.toDual (nv s) := by
  rw [OrderDual.toDual_le_toDual]
  intro p hp; exact mem_nv.mpr (h (mem_nv.mp hp))

private lemma red_Dbl {Q : Finset (Finset V)} {S : ι → Finset (Finset L)} {f f' : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ Q, ∀ u ∈ σ, f i u ∈ w ∧ f' i u ∈ w) : Red (Dbl Q S f f') (Att Q S f) := by
  rcases isEmpty_or_nonempty (V ⊕ ι × Option L) with he | ⟨⟨z⟩⟩
  · have : Dbl Q S f f' = Att Q S f := by
      ext s
      rw [mem_Dbl, mem_Att]
      constructor
      · rintro ⟨⟨y, _⟩, _⟩; exact he.elim y
      · rintro ⟨⟨y, _⟩, _⟩; exact he.elim y
    rw [this]
  have key : ∀ s ∈ Dbl Q S f f', s ∉ Att Q S f → ∃ i, ∃ σ ∈ S i, ∃ u₀ ∈ σ, inr (i, some u₀) ∈ s ∧
      tg z f (OrderDual.toDual (nv s)) = inl (f i u₀) ∧
      ∀ y ∈ s, (∃ u ∈ σ, u ≤ u₀ ∧ y = inr (i, some u)) ∨ ∃ u ∈ σ, u₀ ≤ u ∧ (y = inl (f i u) ∨ y = inl (f' i u)) := by
    intro s hs hsn
    obtain ⟨hne, hb | hc | ⟨i, σ, hσ, t, h⟩⟩ := mem_Dbl.mp hs
    · exact (hsn (mem_Att.mpr ⟨hne, Or.inl hb⟩)).elim
    · exact (hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inl hc)⟩)).elim
    · have hK : (nv s).Nonempty := by
        by_contra hK
        rw [Finset.not_nonempty_iff_eq_empty] at hK
        obtain ⟨w, hw, hw'⟩ := hf i σ hσ
        refine hsn (mem_Att.mpr ⟨hne, Or.inl ⟨w, hw, fun y hy => ?_⟩⟩)
        rcases h y hy with ⟨u, hu, _, rfl⟩ | ⟨u, hu, _, rfl | rfl⟩
        · have : (i, u) ∈ nv s := mem_nv.mpr hy
          rw [hK] at this; exact absurd this (Finset.notMem_empty _)
        · exact ⟨_, (hw' u hu).1, rfl⟩
        · exact ⟨_, (hw' u hu).2, rfl⟩
      obtain ⟨⟨i', u₀⟩, hp, hmax, htg⟩ := tg_spec z f hK
      have hp' := mem_nv.mp hp
      rcases h _ hp' with ⟨u, hu, hut, he⟩ | ⟨u, _, _, he | he⟩
      · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨i', σ, hσ, u₀, hu, hp', htg, fun y hy => ?_⟩
        rcases h y hy with ⟨v, hv, _, rfl⟩ | ⟨v, hv, htv, h''⟩
        · exact Or.inl ⟨v, hv, hmax (i', v) (mem_nv.mpr hy), rfl⟩
        · exact Or.inr ⟨v, hv, hut.trans htv, h''⟩
      · simp at he
      · simp at he
  refine matchRed simp_Dbl simp_Att ?_ (fun s => OrderDual.toDual (nv s)) (tg z f) (fun s s' h => nv_mono h) ?_ ?_
  · intro s hs
    obtain ⟨h, h'⟩ := mem_Att.mp hs
    refine mem_Dbl.mpr ⟨h, h'.imp id (Or.imp id ?_)⟩
    rintro ⟨i, σ, hσ, t, h⟩
    exact ⟨i, σ, hσ, t, fun y hy => (h y hy).imp id fun ⟨u, h1, h2, h3⟩ => ⟨u, h1, h2, Or.inl h3⟩⟩
  · intro s hs hsn
    obtain ⟨i, σ, hσ, u₀, hu₀, h1, h2, h3⟩ := key s hs hsn
    rw [h2]
    refine ⟨mem_Dbl.mpr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr ⟨i, σ, hσ, u₀, fun y hy => ?_⟩)⟩, by rw [nv_insert]⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Or.inr ⟨u₀, hu₀, le_rfl, Or.inl rfl⟩
    · exact h3 y hy
  · intro s hs hsn
    obtain ⟨i, σ, hσ, u₀, hu₀, h1, h2, h3⟩ := key s hs hsn
    rw [h2]
    have hmem : inr (i, some u₀) ∈ s.erase (inl (f i u₀)) := Finset.mem_erase.mpr ⟨by simp, h1⟩
    refine ⟨⟨_, hmem⟩, fun hA => hsn ?_, by rw [nv_erase]⟩
    have hle : ∀ u, inr (i, some u) ∈ s → u ≤ u₀ := by
      intro u hu
      rcases h3 _ hu with ⟨v, _, hv, he⟩ | ⟨v, _, _, he | he⟩
      · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq, true_and] at he
        exact he ▸ hv
      · simp at he
      · simp at he
    obtain ⟨_, ⟨w, _, hb⟩ | ⟨i', σ', hσ', hc⟩ | ⟨i', σ', hσ', t, hc⟩⟩ := mem_Att.mp hA
    · obtain ⟨v, _, hv⟩ := hb _ hmem; simp at hv
    · have hu₀' : i = i' ∧ u₀ ∈ σ' := by
        rcases hc _ hmem with h | ⟨u, hu, h⟩
        · simp at h
        · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at h
          exact ⟨h.1, h.2 ▸ hu⟩
      obtain ⟨rfl, hu₀'⟩ := hu₀'
      refine mem_Att.mpr ⟨⟨_, h1⟩, Or.inr (Or.inr ⟨i, σ', hσ', u₀, fun y hy => ?_⟩)⟩
      by_cases hyf : y = inl (f i u₀)
      · exact Or.inr ⟨u₀, hu₀', le_rfl, hyf⟩
      · rcases hc y (Finset.mem_erase.mpr ⟨hyf, hy⟩) with rfl | ⟨u, hu, rfl⟩
        · rcases h3 _ hy with ⟨u, _, _, h⟩ | ⟨u, _, _, h | h⟩ <;> simp at h
        · exact Or.inl ⟨u, hu, hle u hy, rfl⟩
    · have hu₀' : i = i' ∧ u₀ ∈ σ' ∧ u₀ ≤ t := by
        rcases hc _ hmem with ⟨u, hu, hut, h⟩ | ⟨u, _, _, h⟩
        · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at h
          exact ⟨h.1, h.2 ▸ hu, h.2 ▸ hut⟩
        · simp at h
      obtain ⟨rfl, hu₀', hut⟩ := hu₀'
      refine mem_Att.mpr ⟨⟨_, h1⟩, Or.inr (Or.inr ⟨i, σ', hσ', u₀, fun y hy => ?_⟩)⟩
      by_cases hyf : y = inl (f i u₀)
      · exact Or.inr ⟨u₀, hu₀', le_rfl, hyf⟩
      · rcases hc y (Finset.mem_erase.mpr ⟨hyf, hy⟩) with ⟨u, hu, _, rfl⟩ | ⟨u, hu, htu, rfl⟩
        · exact Or.inl ⟨u, hu, hle u hy, rfl⟩
        · exact Or.inr ⟨u, hu, hut.trans htu, rfl⟩

private lemma inl_mem_Att {X : Finset (Finset V)} (hX : Simp X) {S : ι → Finset (Finset L)} {f : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) {σ : Finset V} (hσ : σ.Nonempty) :
    σ.image inl ∈ Att X S f ↔ σ ∈ X := by
  constructor
  · intro h
    have hin : ∀ v ∈ σ, (inl v : V ⊕ ι × Option L) ∈ σ.image inl := fun v hv => Finset.mem_image_of_mem _ hv
    obtain ⟨_, ⟨w, hw, hb⟩ | ⟨i', σ', hσ', hc⟩ | ⟨i', σ', hσ', t, hc⟩⟩ := mem_Att.mp h
    · refine (hX w hw).2 σ (fun v hv => ?_) hσ
      obtain ⟨v', hv', he⟩ := hb _ (hin v hv)
      rw [inl.injEq] at he; exact he ▸ hv'
    · obtain ⟨v, hv⟩ := hσ
      rcases hc _ (hin v hv) with h | ⟨u, _, h⟩ <;> simp at h
    · obtain ⟨w, hw, hw'⟩ := hf i' σ' hσ'
      refine (hX w hw).2 σ (fun v hv => ?_) hσ
      rcases hc _ (hin v hv) with ⟨u, _, _, h⟩ | ⟨u, hu, _, h⟩
      · simp at h
      · rw [inl.injEq] at h; exact h ▸ hw' u hu
  · intro h
    refine mem_Att.mpr ⟨hσ.image _, Or.inl ⟨σ, h, fun y hy => ?_⟩⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy; exact ⟨v, hv, rfl⟩

private lemma base_eq {X : Finset (Finset V)} (hX : Simp X) {s : Finset (V ⊕ ι × Option L)} (hs : s.Nonempty)
    (h : Base X s) : ∃ w ∈ X, s = w.image inl := by
  obtain ⟨w, hw, h⟩ := h
  refine ⟨w.filter fun v => inl v ∈ s, (hX w hw).2 _ (Finset.filter_subset _ _) ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hs
    obtain ⟨v, hv, rfl⟩ := h y hy
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩⟩
  · ext y
    rw [Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨v, hv, rfl⟩ := h y hy
      exact ⟨v, Finset.mem_filter.mpr ⟨hv, hy⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact (Finset.mem_filter.mp hv).2

private lemma red_Att {Q X : Finset (Finset V)} (hX : Simp X) {S : ι → Finset (Finset L)} {f : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) (h : Red Q X) : Red (Att Q S f) (Att X S f) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Relation.ReflTransGen.refl
  | head hE hR ih =>
    rename_i C C'
    refine Relation.ReflTransGen.head ?_ ih
    have hC'X := Red.sub hR
    have hC' := hE.simp
    have hCC := hE.sub
    obtain ⟨hC, σ, τ, h1, h2, h3, h4, h5, hdef⟩ := hE
    have hσ' : σ ∉ C' := by rw [hdef]; simp
    have hτ' : τ ∉ C' := by rw [hdef]; simp
    have hfC : ∀ i, ∀ σ ∈ S i, ∃ w ∈ C, ∀ u ∈ σ, f i u ∈ w := fun i σ hσ => by
      obtain ⟨w, hw, h⟩ := hf i σ hσ; exact ⟨w, hCC (hC'X hw), h⟩
    have hfC' : ∀ i, ∀ σ ∈ S i, ∃ w ∈ C', ∀ u ∈ σ, f i u ∈ w := fun i σ hσ => by
      obtain ⟨w, hw, h⟩ := hf i σ hσ; exact ⟨w, hC'X hw, h⟩
    have hin : Injective (inl : V → V ⊕ ι × Option L) := inl_injective
    refine EC_mk simp_Att (σ.image inl) (τ.image inl) ((inl_mem_Att hC hfC (hC σ h1).1).mpr h1)
      ((inl_mem_Att hC hfC (hC τ h2).1).mpr h2) ((Finset.image_ssubset_image hin).mpr h3) ?_ ?_ ?_
    · rw [Finset.card_image_of_injective _ hin, Finset.card_image_of_injective _ hin, h4]
    · intro ρ hρ hτρ
      obtain ⟨hne, hb | ⟨i', σ', hσ', hc⟩ | ⟨i', σ', hσ', t, hc⟩⟩ := mem_Att.mp hρ
      · obtain ⟨w, hw, rfl⟩ := base_eq hC hne hb
        rw [h5 w hw ((Finset.image_ssubset_image hin).mp hτρ)]
      · obtain ⟨v, hv⟩ := (hC τ h2).1
        rcases hc _ (hτρ.subset (Finset.mem_image_of_mem _ hv)) with h | ⟨u, _, h⟩ <;> simp at h
      · obtain ⟨w, hw, hw'⟩ := hfC' i' σ' hσ'
        refine (hτ' ((hC' w hw).2 τ (fun v hv => ?_) (hC τ h2).1)).elim
        rcases hc _ (hτρ.subset (Finset.mem_image_of_mem _ hv)) with ⟨u, _, _, h⟩ | ⟨u, hu, _, h⟩
        · simp at h
        · rw [inl.injEq] at h; exact h ▸ hw' u hu
    · intro s
      constructor
      · intro hs
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact hτ' ((inl_mem_Att hC' hfC' (hC τ h2).1).mp hs)
        · rintro rfl; exact hσ' ((inl_mem_Att hC' hfC' (hC σ h1).1).mp hs)
        · obtain ⟨hne, h⟩ := mem_Att.mp hs
          exact mem_Att.mpr ⟨hne, h.imp (fun ⟨w, hw, h⟩ => ⟨w, hCC hw, h⟩) id⟩
      · rintro ⟨h6, h7, h8⟩
        obtain ⟨hne, h | h⟩ := mem_Att.mp h8
        · obtain ⟨w, hw, rfl⟩ := base_eq hC hne h
          refine (inl_mem_Att hC' hfC' (hC w hw).1).mpr ?_
          rw [hdef]
          exact Finset.mem_erase.mpr ⟨fun h => h6 (h ▸ rfl), Finset.mem_erase.mpr ⟨fun h => h7 (h ▸ rfl), hw⟩⟩
        · exact mem_Att.mpr ⟨hne, Or.inr h⟩

private lemma Img_Att {Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) (X : Finset (Finset V))
    (S : ι → Finset (Finset L)) (f : ι → L → V) :
    Img (Sum.map a id) (Att X S f) = Att (Img a X) S (fun i u => a (f i u)) := by
  have hinj : Injective (Sum.map a (id : ι × Option L → _)) := Sum.map_injective.mpr ⟨ha, injective_id⟩
  ext s
  constructor
  · intro hs
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
    obtain ⟨hne, h⟩ := mem_Att.mp hw
    refine mem_Att.mpr ⟨hne.image _, ?_⟩
    rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
    · refine Or.inl ⟨w'.image a, image_mem_Img hw', fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v, hv, rfl⟩ := h x hx
      exact ⟨a v, Finset.mem_image_of_mem _ hv, rfl⟩
    · refine Or.inr (Or.inl ⟨i, σ, hσ, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, rfl⟩
    · refine Or.inr (Or.inr ⟨i, σ, hσ, t, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
      · exact Or.inl ⟨u, hu, hut, rfl⟩
      · exact Or.inr ⟨u, hu, hut, rfl⟩
  · intro hs
    obtain ⟨hne, h⟩ := mem_Att.mp hs
    have hr : ∀ y ∈ s, ∃ x, Sum.map a id x = y := by
      intro y hy
      rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
      · obtain ⟨v, hv, rfl⟩ := h y hy
        obtain ⟨w, _, rfl⟩ := mem_Img_iff.mp hw'
        obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨inl v', rfl⟩
      · rcases h y hy with rfl | ⟨u, hu, rfl⟩
        · exact ⟨inr _, rfl⟩
        · exact ⟨inr _, rfl⟩
      · rcases h y hy with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
        · exact ⟨inr _, rfl⟩
        · exact ⟨inl _, rfl⟩
    refine mem_Img.mpr ⟨univ.filter fun x => Sum.map a id x ∈ s, mem_Att.mpr ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨y, hy⟩ := hne
      obtain ⟨x, rfl⟩ := hr y hy
      exact ⟨x, by simpa using hy⟩
    · rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
      · obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hw'
        refine Or.inl ⟨w, hw, fun x hx => ?_⟩
        obtain ⟨v, hv, he⟩ := h _ (Finset.mem_filter.mp hx).2
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
        exact ⟨v', hv', hinj he⟩
      · refine Or.inr (Or.inl ⟨i, σ, hσ, fun x hx => ?_⟩)
        rcases h _ (Finset.mem_filter.mp hx).2 with he | ⟨u, hu, he⟩
        · exact Or.inl (hinj he)
        · exact Or.inr ⟨u, hu, hinj he⟩
      · refine Or.inr (Or.inr ⟨i, σ, hσ, t, fun x hx => ?_⟩)
        rcases h _ (Finset.mem_filter.mp hx).2 with ⟨u, hu, hut, he⟩ | ⟨u, hu, hut, he⟩
        · exact Or.inl ⟨u, hu, hut, hinj he⟩
        · exact Or.inr ⟨u, hu, hut, hinj he⟩
    · intro y
      constructor
      · intro hy
        obtain ⟨x, rfl⟩ := hr y hy
        exact ⟨x, by simpa using hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2

private def Good {V V' : Type} [Fintype V] [Fintype V'] (X : Finset (Finset V)) (Y : Finset (Finset V')) (p : V → V') : Prop :=
  Simp X ∧ Simp Y ∧ (∀ τ ∈ X, ∃ w ∈ Y, ∀ v ∈ τ, p v ∈ w) ∧
  ∃ (Z : Type) (_ : Fintype Z) (Q : Finset (Finset Z)) (a : V → Z) (b : V' → Z), Injective a ∧ Injective b ∧
    Red Q (Img a X) ∧ Red Q (Img b Y) ∧ ∀ τ ∈ X, ∃ w ∈ Q, ∀ v ∈ τ, a v ∈ w ∧ b (p v) ∈ w

private lemma legal_comp {V V' : Type} {X : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : ∀ τ ∈ X, ∃ w ∈ Y, ∀ v ∈ τ, p v ∈ w) {S : ι → Finset (Finset L)} {f : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) :
    ∀ i, ∀ σ ∈ S i, ∃ w ∈ Y, ∀ u ∈ σ, p (f i u) ∈ w := by
  intro i σ hσ
  obtain ⟨w, hw, h1⟩ := hf i σ hσ
  obtain ⟨w', hw', h2⟩ := h w hw
  exact ⟨w', hw', fun u hu => h2 _ (h1 u hu)⟩

private lemma Good.att {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} {Y : Finset (Finset V')} {p : V → V'}
    (h : Good X Y p) {S : ι → Finset (Finset L)} {f : ι → L → V}
    (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) :
    Good (Att X S f) (Att Y S fun i u => p (f i u)) (Sum.map p id) := by
  obtain ⟨hX, hY, hp, Z, hZ, Q, a, b, ha, hb, hQa, hQb, hc⟩ := h
  have hleg : ∀ i, ∀ σ ∈ S i, ∃ w ∈ Q, ∀ u ∈ σ, a (f i u) ∈ w ∧ b (p (f i u)) ∈ w := by
    intro i σ hσ
    obtain ⟨w, hw, h1⟩ := hf i σ hσ
    obtain ⟨w', hw', h2⟩ := hc w hw
    exact ⟨w', hw', fun u hu => h2 _ (h1 u hu)⟩
  refine ⟨simp_Att, simp_Att, ?_, Z ⊕ ι × Option L, inferInstance,
    Dbl Q S (fun i u => a (f i u)) (fun i u => b (p (f i u))), Sum.map a id, Sum.map b id,
    Sum.map_injective.mpr ⟨ha, injective_id⟩, Sum.map_injective.mpr ⟨hb, injective_id⟩, ?_, ?_, ?_⟩
  · intro τ hτ
    refine ⟨τ.image (Sum.map p id), ?_, fun v hv => Finset.mem_image_of_mem _ hv⟩
    obtain ⟨hne, h⟩ := mem_Att.mp hτ
    refine mem_Att.mpr ⟨hne.image _, ?_⟩
    rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
    · obtain ⟨w, hw, h2⟩ := hp w' hw'
      refine Or.inl ⟨w, hw, fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v, hv, rfl⟩ := h x hx
      exact ⟨p v, h2 v hv, rfl⟩
    · refine Or.inr (Or.inl ⟨i, σ, hσ, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨u, hu, rfl⟩
    · refine Or.inr (Or.inr ⟨i, σ, hσ, t, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
      · exact Or.inl ⟨u, hu, hut, rfl⟩
      · exact Or.inr ⟨u, hu, hut, rfl⟩
  · rw [Img_Att ha]
    refine (red_Dbl hleg).trans (red_Att (simp_Img hX) ?_ hQa)
    intro i σ hσ
    obtain ⟨w, hw, h1⟩ := hf i σ hσ
    exact ⟨w.image a, image_mem_Img hw, fun u hu => Finset.mem_image_of_mem _ (h1 u hu)⟩
  · rw [Img_Att hb, Dbl_comm]
    refine (red_Dbl fun i σ hσ => ?_).trans (red_Att (simp_Img hY) ?_ hQb)
    · obtain ⟨w, hw, h1⟩ := hleg i σ hσ
      exact ⟨w, hw, fun u hu => (h1 u hu).symm⟩
    · intro i σ hσ
      obtain ⟨w, hw, h1⟩ := legal_comp hp hf i σ hσ
      exact ⟨w.image b, image_mem_Img hw, fun u hu => Finset.mem_image_of_mem _ (h1 u hu)⟩
  · intro τ hτ
    refine ⟨τ.image (Sum.map a id) ∪ τ.image (Sum.map b id ∘ Sum.map p id), ?_, fun v hv =>
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv),
       Finset.mem_union_right _ (Finset.mem_image_of_mem (Sum.map b id ∘ Sum.map p id) hv)⟩⟩
    obtain ⟨hne, h⟩ := mem_Att.mp hτ
    have hsplit : ∀ y ∈ τ.image (Sum.map a id) ∪ τ.image (Sum.map b id ∘ Sum.map p id),
        ∃ x ∈ τ, y = Sum.map a id x ∨ y = Sum.map b id (Sum.map p id x) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact ⟨x, hx, Or.inl rfl⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact ⟨x, hx, Or.inr rfl⟩
    refine mem_Dbl.mpr ⟨(hne.image _).mono Finset.subset_union_left, ?_⟩
    rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
    · obtain ⟨w, hw, h2⟩ := hc w' hw'
      refine Or.inl ⟨w, hw, fun y hy => ?_⟩
      obtain ⟨x, hx, hy⟩ := hsplit y hy
      obtain ⟨v, hv, rfl⟩ := h x hx
      rcases hy with rfl | rfl
      · exact ⟨_, (h2 v hv).1, rfl⟩
      · exact ⟨_, (h2 v hv).2, rfl⟩
    · refine Or.inr (Or.inl ⟨i, σ, hσ, fun y hy => ?_⟩)
      obtain ⟨x, hx, hy⟩ := hsplit y hy
      rcases h x hx with rfl | ⟨u, hu, rfl⟩
      · rcases hy with rfl | rfl <;> exact Or.inl rfl
      · rcases hy with rfl | rfl <;> exact Or.inr ⟨u, hu, rfl⟩
    · refine Or.inr (Or.inr ⟨i, σ, hσ, t, fun y hy => ?_⟩)
      obtain ⟨x, hx, hy⟩ := hsplit y hy
      rcases h x hx with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
      · rcases hy with rfl | rfl <;> exact Or.inl ⟨u, hu, hut, rfl⟩
      · rcases hy with rfl | rfl
        · exact Or.inr ⟨u, hu, hut, Or.inl rfl⟩
        · exact Or.inr ⟨u, hu, hut, Or.inr rfl⟩

private lemma Good.restrict {V V' U : Type} [Fintype V] [Fintype V'] [Fintype U] {T : Finset (Finset V)} {Y : Finset (Finset V')}
    {p : V → V'} (h : Good T Y p) {X : Finset (Finset U)} (hX : Simp X) {g : U → V} (hg : Injective g) (hr : Red T (Img g X)) :
    Good X Y (p ∘ g) := by
  obtain ⟨hT, hY, hp, Z, hZ, Q, a, b, ha, hb, hQa, hQb, hc⟩ := h
  have hin : ∀ τ ∈ X, τ.image g ∈ T := fun τ hτ => Red.sub hr (image_mem_Img hτ)
  refine ⟨hX, hY, ?_, Z, hZ, Q, a ∘ g, b, ha.comp hg, hb, ?_, hQb, ?_⟩
  · intro τ hτ
    obtain ⟨w, hw, h⟩ := hp _ (hin τ hτ)
    exact ⟨w, hw, fun v hv => h _ (Finset.mem_image_of_mem _ hv)⟩
  · rw [← Img_Img]
    exact hQa.trans (Red_Img ha hr)
  · intro τ hτ
    obtain ⟨w, hw, h⟩ := hc _ (hin τ hτ)
    exact ⟨w, hw, fun v hv => h _ (Finset.mem_image_of_mem _ hv)⟩

private lemma Img_id {V : Type} [Fintype V] (C : Finset (Finset V)) : Img id C = C := by
  ext s; rw [mem_Img_iff]; simp

private lemma Good.right {V V' W : Type} [Fintype V] [Fintype V'] [Fintype W] {X : Finset (Finset V)} {Y : Finset (Finset V')}
    {p : V → V'} (h : Good X Y p) (e : V' ≃ W) : Good X (Img e Y) (e ∘ p) := by
  obtain ⟨hT, hY, hp, Z, hZ, Q, a, b, ha, hb, hQa, hQb, hc⟩ := h
  refine ⟨hT, simp_Img hY, ?_, Z, hZ, Q, a, b ∘ e.symm, ha, hb.comp e.symm.injective, hQa, ?_, ?_⟩
  · intro τ hτ
    obtain ⟨w, hw, h⟩ := hp τ hτ
    exact ⟨w.image e, image_mem_Img hw, fun v hv => Finset.mem_image_of_mem _ (h v hv)⟩
  · rw [Img_Img]
    have : (b ∘ e.symm) ∘ e = b := by funext x; simp
    rw [this]; exact hQb
  · intro τ hτ
    obtain ⟨w, hw, h⟩ := hc τ hτ
    exact ⟨w, hw, fun v hv => ⟨(h v hv).1, by simpa using (h v hv).2⟩⟩

private lemma Good.left {V V' W : Type} [Fintype V] [Fintype V'] [Fintype W] {X : Finset (Finset V)} {Y : Finset (Finset V')}
    {p : V → V'} (h : Good X Y p) (e : V ≃ W) : Good (Img e X) Y (p ∘ e.symm) := by
  refine h.restrict (simp_Img h.1) e.symm.injective ?_
  rw [Img_Img]
  have : (e.symm : W → V) ∘ e = id := by funext x; simp
  rw [this, Img_id]

private def IsoP (P : ∀ {Z : Type}, Finset (Finset Z) → Prop) : Prop :=
  ∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E
private def ColP (P : ∀ {Z : Type}, Finset (Finset Z) → Prop) : Prop :=
  ∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
    σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))

private lemma red_iff {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hc : ColP P) {Z : Type} {C C' : Finset (Finset Z)}
    (h : Red C C') : P C ↔ P C' := by
  induction h with
  | refl => exact Iff.rfl
  | tail _ h ih =>
    obtain ⟨h0, σ, τ, h1, h2, h3, h4, h5, rfl⟩ := h
    exact ih.trans (hc σ τ h0 h1 h2 h3 h4 h5)

private lemma Img_equiv {V Z : Type} [Fintype Z] {a : V → Z} (ha : Injective a) (C : Finset (Finset V)) :
    ∃ e : C ≃ Img a C, ∀ s t, s.1 ⊆ t.1 ↔ (e s).1 ⊆ (e t).1 := by
  let g : C → Img a C := fun s => ⟨s.1.image a, image_mem_Img s.2⟩
  have hg : Bijective g := by
    constructor
    · intro s t h
      exact Subtype.ext (Finset.image_injective ha (congrArg Subtype.val h))
    · rintro ⟨t, ht⟩
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp ht
      exact ⟨⟨w, hw⟩, rfl⟩
  exact ⟨Equiv.ofBijective g hg, fun s t => (Finset.image_subset_image_iff ha).symm⟩

private lemma img_iff {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hi : IsoP P) {V Z : Type} [Fintype Z] {a : V → Z}
    (ha : Injective a) (C : Finset (Finset V)) : P C ↔ P (Img a C) := by
  obtain ⟨e, he⟩ := Img_equiv ha C
  refine ⟨hi e he, hi e.symm fun s t => ?_⟩
  have := he (e.symm s) (e.symm t)
  rw [e.apply_symm_apply, e.apply_symm_apply] at this
  exact this.symm

private lemma Good.iff {V V' : Type} [Fintype V] [Fintype V'] {X : Finset (Finset V)} {Y : Finset (Finset V')}
    {p : V → V'} (h : Good X Y p) {P : ∀ {Z : Type}, Finset (Finset Z) → Prop} (hi : IsoP P) (hc : ColP P) : P Y ↔ P X := by
  obtain ⟨hT, hY, hp, Z, hZ, Q, a, b, ha, hb, hQa, hQb, _⟩ := h
  rw [img_iff hi hb, ← red_iff hc hQb, red_iff hc hQa, ← img_iff hi ha]

private lemma red_free {X X' : Finset (Finset V)} {S S' : ι → Finset (Finset L)} {f : ι → L → V} {i₀ : ι} {E₀ : Finset L}
    {E : Finset V} (hX : Simp X) (hX' : ∀ s, s ∈ X' ↔ s = E ∨ s ∈ X)
    (hS' : ∀ i σ, σ ∈ S' i ↔ σ ∈ S i ∧ (i = i₀ → σ ≠ E₀))
    (hleg : ∀ i, ∀ σ ∈ S' i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w)
    (hS0 : Simp (S i₀)) (hE₀ : E₀ ∈ S i₀) (hcard : 2 ≤ E₀.card) (hmax : ∀ θ ∈ S i₀, E₀ ⊆ θ → θ = E₀)
    (hup : ∀ u ∈ E₀, ∀ v, u ≤ v → v ∈ E₀) (hinj : ∀ u ∈ E₀, ∀ v ∈ E₀, f i₀ u = f i₀ v → u = v)
    (hE : ∀ v, v ∈ E ↔ ∃ u ∈ E₀, f i₀ u = v) (hEn : E ∉ X) (hEX : ∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X) :
    Red (Att X' S f) (Att X S' f) := by
  have hEne : E₀.Nonempty := Finset.card_pos.mp (by omega)
  have hEE : E.Nonempty := by obtain ⟨u, hu⟩ := hEne; exact ⟨_, (hE _).mpr ⟨u, hu, rfl⟩⟩
  have hdel : ∀ u ∈ E₀, E₀.erase u ∈ S' i₀ := by
    intro u hu
    refine (hS' _ _).mpr ⟨(hS0 _ hE₀).2 _ (Finset.erase_subset _ _) ?_, fun _ h => ?_⟩
    · apply Finset.card_pos.mp; rw [Finset.card_erase_of_mem hu]; omega
    · exact absurd (h ▸ hu) (Finset.notMem_erase _ _)

  have key : ∀ s ∈ Att X' S f, s ∉ Att X S' f →
      (∀ u ∈ E₀, (inr (i₀, some u) : V ⊕ ι × Option L) ∈ s ∨ inl (f i₀ u) ∈ s) ∧
      ((∀ y ∈ s, y = inr (i₀, none) ∨ ∃ u ∈ E₀, y = inr (i₀, some u)) ∨
       ∃ t, ∀ y ∈ s, (∃ u ∈ E₀, u ≤ t ∧ y = inr (i₀, some u)) ∨ ∃ u ∈ E₀, t ≤ u ∧ y = inl (f i₀ u)) := by
    intro s hs hsn
    obtain ⟨hne, ⟨w, hw, h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩⟩ := mem_Att.mp hs
    · rcases (hX' w).mp hw with rfl | hw
      · refine ⟨fun u hu => Or.inr ?_, Or.inr ⟨E₀.min' hEne, fun y hy => ?_⟩⟩
        · by_contra hnu
          refine hsn (mem_Att.mpr ⟨hne, Or.inl ⟨w.erase (f i₀ u), ?_, fun y hy => ?_⟩⟩)
          · obtain ⟨y, hy⟩ := hne
            obtain ⟨v, hv, rfl⟩ := h y hy
            refine hEX _ (Finset.erase_subset _ _) ⟨v, Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hy), hv⟩⟩ fun h => ?_
            have := (hE (f i₀ u)).mpr ⟨u, hu, rfl⟩
            rw [← h] at this
            exact absurd this (Finset.notMem_erase _ _)
          · obtain ⟨v, hv, rfl⟩ := h y hy
            exact ⟨v, Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hy), hv⟩, rfl⟩
        · obtain ⟨v, hv, rfl⟩ := h y hy
          obtain ⟨u, hu, rfl⟩ := (hE v).mp hv
          exact Or.inr ⟨u, hu, Finset.min'_le _ _ hu, rfl⟩
      · exact (hsn (mem_Att.mpr ⟨hne, Or.inl ⟨w, hw, h⟩⟩)).elim
    · by_cases hσ' : i = i₀ ∧ σ = E₀
      · obtain ⟨rfl, rfl⟩ := hσ'
        refine ⟨fun u hu => ?_, Or.inl h⟩
        by_contra hnu
        push Not at hnu
        refine hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inl ⟨i, σ.erase u, hdel u hu, fun y hy => ?_⟩)⟩)
        rcases h y hy with rfl | ⟨v, hv, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨v, Finset.mem_erase.mpr ⟨fun h => hnu.1 (h ▸ hy), hv⟩, rfl⟩
      · refine (hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inl ⟨i, σ, (hS' _ _).mpr ⟨hσ, fun h1 h2 => hσ' ⟨h1, h2⟩⟩, h⟩)⟩)).elim
    · by_cases hσ' : i = i₀ ∧ σ = E₀
      · obtain ⟨rfl, rfl⟩ := hσ'
        refine ⟨fun u hu => ?_, Or.inr ⟨t, h⟩⟩
        by_contra hnu
        push Not at hnu
        refine hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inr ⟨i, σ.erase u, hdel u hu, t, fun y hy => ?_⟩)⟩)
        rcases h y hy with ⟨v, hv, hvt, rfl⟩ | ⟨v, hv, hvt, rfl⟩
        · exact Or.inl ⟨v, Finset.mem_erase.mpr ⟨fun h => hnu.1 (h ▸ hy), hv⟩, hvt, rfl⟩
        · exact Or.inr ⟨v, Finset.mem_erase.mpr ⟨fun h => hnu.2 (h ▸ hy), hv⟩, hvt, rfl⟩
      · refine (hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inr ⟨i, σ, (hS' _ _).mpr ⟨hσ, fun h1 h2 => hσ' ⟨h1, h2⟩⟩, t, h⟩)⟩)).elim
  have hEw : ∀ w ∈ X, ¬ ∀ u ∈ E₀, f i₀ u ∈ w := by
    intro w hw h
    refine hEn ((hX w hw).2 E (fun v hv => ?_) hEE)
    obtain ⟨u, hu, rfl⟩ := (hE v).mp hv; exact h u hu
  have hcov : ∀ s ∈ Att X S' f, ¬ ∀ u ∈ E₀, (inr (i₀, some u) : V ⊕ ι × Option L) ∈ s ∨ inl (f i₀ u) ∈ s := by
    intro s hs hc
    obtain ⟨hne, ⟨w, hw, h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩⟩ := mem_Att.mp hs
    · refine hEw w hw fun u hu => ?_
      rcases hc u hu with h' | h' <;> obtain ⟨v, hv, h2⟩ := h _ h'
      · simp at h2
      · rw [inl.injEq] at h2; exact h2 ▸ hv
    · have : ∀ u ∈ E₀, i₀ = i ∧ u ∈ σ := by
        intro u hu
        rcases hc u hu with h' | h' <;> rcases h _ h' with h2 | ⟨v, hv, h2⟩
        · simp at h2
        · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at h2; exact ⟨h2.1, h2.2 ▸ hv⟩
        · simp at h2
        · simp at h2
      obtain ⟨u, hu⟩ := hEne
      obtain ⟨rfl, _⟩ := this u hu
      obtain ⟨h1, h2⟩ := (hS' _ _).mp hσ
      exact h2 rfl (hmax σ h1 fun u hu => (this u hu).2)
    · by_cases hex : ∃ u ∈ E₀, (inr (i₀, some u) : V ⊕ ι × Option L) ∈ s
      · obtain ⟨u₁, hu₁, h1⟩ := hex
        have h2 : i₀ = i ∧ u₁ ≤ t := by
          rcases h _ h1 with ⟨v, hv, hvt, h2⟩ | ⟨v, hv, hvt, h2⟩
          · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at h2; exact ⟨h2.1, h2.2 ▸ hvt⟩
          · simp at h2
        obtain ⟨rfl, h3⟩ := h2
        obtain ⟨h4, h5⟩ := (hS' _ _).mp hσ
        refine h5 rfl (hmax σ h4 fun u hu => ?_)
        rcases hc u hu with h' | h' <;> rcases h _ h' with ⟨v, hv, hvt, h2⟩ | ⟨v, hv, hvt, h2⟩
        · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq] at h2; exact h2.2 ▸ hv
        · simp at h2
        · simp at h2
        · rw [inl.injEq] at h2
          exact hinj u hu v (hup u₁ hu₁ v (h3.trans hvt)) h2 ▸ hv
      · push Not at hex
        obtain ⟨w, hw, hw'⟩ := hleg i σ hσ
        refine hEw w hw fun u hu => ?_
        rcases h _ ((hc u hu).resolve_left (hex u hu)) with ⟨v, hv, hvt, h2⟩ | ⟨v, hv, hvt, h2⟩
        · simp at h2
        · rw [inl.injEq] at h2; exact h2 ▸ hw' v hv
  let κ : Finset (V ⊕ ι × Option L) → (Finset L)ᵒᵈ := fun s => OrderDual.toDual (E₀.filter fun u => inl (f i₀ u) ∈ s)
  let x : (Finset L)ᵒᵈ → V ⊕ ι × Option L := fun K =>
    if h : (OrderDual.ofDual K).Nonempty then inr (i₀, some ((OrderDual.ofDual K).min' h)) else inr (i₀, none)
  have hx : ∀ s, (∃ e ∈ E₀, inl (f i₀ e) ∈ s ∧ (∀ u ∈ E₀, inl (f i₀ u) ∈ s → e ≤ u) ∧ x (κ s) = inr (i₀, some e)) ∨
      ((∀ u ∈ E₀, inl (f i₀ u) ∉ s) ∧ x (κ s) = inr (i₀, none)) := by
    intro s
    by_cases h : (E₀.filter fun u => (inl (f i₀ u) : V ⊕ ι × Option L) ∈ s).Nonempty
    · left
      have h1 := Finset.mem_filter.mp (Finset.min'_mem _ h)
      refine ⟨_, h1.1, h1.2, fun u hu hus => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hu, hus⟩), ?_⟩
      exact dif_pos h
    · right
      refine ⟨fun u hu hus => h ⟨u, Finset.mem_filter.mpr ⟨hu, hus⟩⟩, dif_neg h⟩
  have hκi : ∀ s p, κ (insert (inr p) s) = κ s := by intro s p; simp [κ]
  have hκe : ∀ s p, κ (s.erase (inr p)) = κ s := by intro s p; simp [κ]
  refine matchRed simp_Att simp_Att ?_ κ x ?_ ?_ ?_
  · intro s hs
    obtain ⟨hne, h⟩ := mem_Att.mp hs
    refine mem_Att.mpr ⟨hne, h.imp (fun ⟨w, hw, h⟩ => ⟨w, (hX' w).mpr (Or.inr hw), h⟩) (Or.imp ?_ ?_)⟩
    · rintro ⟨i, σ, hσ, h⟩; exact ⟨i, σ, ((hS' _ _).mp hσ).1, h⟩
    · rintro ⟨i, σ, hσ, h⟩; exact ⟨i, σ, ((hS' _ _).mp hσ).1, h⟩
  · intro s s' h
    change OrderDual.toDual _ ≤ OrderDual.toDual _
    rw [OrderDual.toDual_le_toDual]
    intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨h1, h h2⟩
  · intro s hs hsn
    obtain ⟨hc, hsh⟩ := key s hs hsn
    rcases hx s with ⟨e, he, h1, h2, h3⟩ | ⟨h1, h2⟩
    · rw [h3]
      refine ⟨mem_Att.mpr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr ⟨i₀, E₀, hE₀, e, fun y hy => ?_⟩)⟩, hκi _ _⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inl ⟨e, he, le_rfl, rfl⟩
      rcases hsh with hsh | ⟨t, hsh⟩
      · rcases hsh _ h1 with h | ⟨u, _, h⟩ <;> simp at h
      have hte : t ≤ e := by
        rcases hsh _ h1 with ⟨v, hv, hvt, h⟩ | ⟨v, hv, hvt, h⟩
        · simp at h
        · rw [inl.injEq] at h; exact hinj e he v hv h ▸ hvt
      rcases hsh y hy with ⟨v, hv, hvt, rfl⟩ | ⟨v, hv, hvt, rfl⟩
      · exact Or.inl ⟨v, hv, hvt.trans hte, rfl⟩
      · exact Or.inr ⟨v, hv, h2 v hv hy, rfl⟩
    · rw [h2]
      refine ⟨mem_Att.mpr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inl ⟨i₀, E₀, hE₀, fun y hy => ?_⟩)⟩, hκi _ _⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inl rfl
      rcases hsh with hsh | ⟨t, hsh⟩
      · exact hsh y hy
      · rcases hsh y hy with ⟨v, hv, hvt, rfl⟩ | ⟨v, hv, hvt, rfl⟩
        · exact Or.inr ⟨v, hv, rfl⟩
        · exact (h1 v hv hy).elim
  · intro s hs hsn
    obtain ⟨hc, hsh⟩ := key s hs hsn
    have hc' : ∀ u ∈ E₀, (inr (i₀, some u) : V ⊕ ι × Option L) ∈ s.erase (x (κ s)) ∨ inl (f i₀ u) ∈ s.erase (x (κ s)) := by
      intro u hu
      rcases hx s with ⟨e, he, h1, h2, h3⟩ | ⟨h1, h2⟩
      · rw [h3]
        by_cases hue : u = e
        · subst hue; exact Or.inr (Finset.mem_erase.mpr ⟨by simp, h1⟩)
        · exact (hc u hu).imp (fun h => Finset.mem_erase.mpr ⟨by simpa using hue, h⟩) fun h => Finset.mem_erase.mpr ⟨by simp, h⟩
      · rw [h2]
        exact (hc u hu).imp (fun h => Finset.mem_erase.mpr ⟨by simp, h⟩) fun h => Finset.mem_erase.mpr ⟨by simp, h⟩
    refine ⟨?_, fun h => hcov _ h hc', ?_⟩
    · obtain ⟨u, hu⟩ := hEne
      rcases hc' u hu with h | h <;> exact ⟨_, h⟩
    · rcases hx s with ⟨e, he, h1, h2, h3⟩ | ⟨h1, h2⟩
      · rw [h3]; exact hκe _ _
      · rw [h2]; exact hκe _ _

private noncomputable def tr (i₀ : ι) (s : Finset (V ⊕ ι × Option L)) : Finset L := univ.filter fun u => inr (i₀, some u) ∈ s
private lemma mem_tr {i₀ : ι} {s : Finset (V ⊕ ι × Option L)} {u : L} : u ∈ tr i₀ s ↔ inr (i₀, some u) ∈ s := by simp [tr]
private noncomputable def ch (i₀ : ι) (σ : Finset L) : Finset (V ⊕ ι × Option L) :=
  insert (inr (i₀, none)) (σ.image fun u => inr (i₀, some u))
private lemma mem_ch {i₀ : ι} {σ : Finset L} {y : V ⊕ ι × Option L} :
    y ∈ ch i₀ σ ↔ y = inr (i₀, none) ∨ ∃ u ∈ σ, y = inr (i₀, some u) := by
  simp only [ch, Finset.mem_insert, Finset.mem_image, eq_comm]
private lemma tr_ch (i₀ : ι) (σ : Finset L) : tr i₀ (ch i₀ σ : Finset (V ⊕ ι × Option L)) = σ := by
  ext u; rw [mem_tr, mem_ch]; simp

private lemma cone_face {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} {i₀ : ι} (hS0 : Simp (S i₀))
    {s : Finset (V ⊕ ι × Option L)} (hs : s ∈ Att X S f) (hc : inr (i₀, none) ∈ s) :
    s = ch i₀ (tr i₀ s) ∧ (tr i₀ s = ∅ ∨ tr i₀ s ∈ S i₀) := by
  obtain ⟨hne, ⟨w, hw, h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩⟩ := mem_Att.mp hs
  · obtain ⟨v, _, h⟩ := h _ hc; simp at h
  · have : i₀ = i := by
      rcases h _ hc with h | ⟨u, _, h⟩
      · simpa using h
      · simp at h
    subst this
    refine ⟨?_, ?_⟩
    · ext y
      rw [mem_ch]
      constructor
      · intro hy
        rcases h y hy with rfl | ⟨u, hu, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨u, mem_tr.mpr hy, rfl⟩
      · rintro (rfl | ⟨u, hu, rfl⟩)
        · exact hc
        · exact mem_tr.mp hu
    · rcases (tr i₀ s).eq_empty_or_nonempty with h' | h'
      · exact Or.inl h'
      · refine Or.inr ((hS0 σ hσ).2 _ (fun u hu => ?_) h')
        rcases h _ (mem_tr.mp hu) with h | ⟨v, hv, h⟩
        · simp at h
        · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq, true_and] at h; exact h ▸ hv
  · rcases h _ hc with ⟨v, _, _, h⟩ | ⟨v, _, _, h⟩ <;> simp at h

private noncomputable def Cn (A : Finset (Finset (V ⊕ ι × Option L))) (i₀ : ι) (C : Finset (Finset L)) :
    Finset (Finset (V ⊕ ι × Option L)) := A.filter fun s => inr (i₀, none) ∈ s → tr i₀ s = ∅ ∨ tr i₀ s ∈ C

private lemma mem_Cn {A : Finset (Finset (V ⊕ ι × Option L))} {i₀ : ι} {C : Finset (Finset L)} {s} :
    s ∈ Cn A i₀ C ↔ s ∈ A ∧ (inr (i₀, none) ∈ s → tr i₀ s = ∅ ∨ tr i₀ s ∈ C) := by simp [Cn]

private lemma ch_mem {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} {i₀ : ι} {σ : Finset L} (h : σ ∈ S i₀) :
    ch i₀ σ ∈ Att X S f :=
  mem_Att.mpr ⟨⟨_, mem_ch.mpr (Or.inl rfl)⟩, Or.inr (Or.inl ⟨i₀, σ, h, fun y hy => mem_ch.mp hy⟩)⟩

private lemma ch_inj {i₀ : ι} {σ τ : Finset L} (h : (ch i₀ σ : Finset (V ⊕ ι × Option L)) = ch i₀ τ) : σ = τ := by
  rw [← tr_ch (V := V) i₀ σ, h, tr_ch]

private lemma simp_Cn {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} {i₀ : ι} {C : Finset (Finset L)} (hC : Simp C) :
    Simp (Cn (Att X S f) i₀ C) := by
  intro s hs
  obtain ⟨h1, h2⟩ := mem_Cn.mp hs
  refine ⟨(simp_Att s h1).1, fun t hts ht => mem_Cn.mpr ⟨(simp_Att s h1).2 t hts ht, fun hc => ?_⟩⟩
  have hsub : tr i₀ t ⊆ tr i₀ s := fun u hu => mem_tr.mpr (hts (mem_tr.mp hu))
  rcases (tr i₀ t).eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · rcases h2 (hts hc) with h' | h'
    · rw [h'] at hsub; exact Or.inl (Finset.subset_empty.mp hsub)
    · exact Or.inr ((hC _ h').2 _ hsub h)

private lemma EC_Cn {X : Finset (Finset V)} {S : ι → Finset (Finset L)} {f : ι → L → V} {i₀ : ι} (hS0 : Simp (S i₀))
    {C C' : Finset (Finset L)} (hCS : C ⊆ S i₀) (h : EC C C') : EC (Cn (Att X S f) i₀ C) (Cn (Att X S f) i₀ C') := by
  obtain ⟨hC, σ, τ, h1, h2, h3, h4, h5, hdef⟩ := h
  have hmem : ∀ s, s ∈ C' ↔ s ≠ τ ∧ s ≠ σ ∧ s ∈ C := EC_mem hdef
  have hin : ∀ ρ ∈ C, (ch i₀ ρ : Finset (V ⊕ ι × Option L)) ∈ Cn (Att X S f) i₀ C := fun ρ hρ =>
    mem_Cn.mpr ⟨ch_mem (hCS hρ), fun _ => Or.inr (by rw [tr_ch]; exact hρ)⟩
  have hcard : ∀ ρ : Finset L, (ch i₀ ρ : Finset (V ⊕ ι × Option L)).card = ρ.card + 1 := by
    intro ρ
    unfold ch
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective]
    intro a b h; simpa using h
  have hss : (ch i₀ τ : Finset (V ⊕ ι × Option L)) ⊆ ch i₀ σ := by
    intro y hy
    rcases mem_ch.mp hy with h | ⟨u, hu, h⟩
    · exact mem_ch.mpr (Or.inl h)
    · exact mem_ch.mpr (Or.inr ⟨u, h3.subset hu, h⟩)
  refine EC_mk (simp_Cn hC) (ch i₀ σ) (ch i₀ τ) (hin σ h1) (hin τ h2) ⟨hss, fun h => ?_⟩ (by rw [hcard, hcard, h4]) ?_ ?_
  · have := Finset.card_le_card h
    rw [hcard, hcard] at this; omega
  · intro ρ hρ hτρ
    obtain ⟨h6, h7⟩ := mem_Cn.mp hρ
    have hc : inr (i₀, none) ∈ ρ := hτρ.subset (mem_ch.mpr (Or.inl rfl))
    have h8 := (cone_face hS0 h6 hc).1
    have hsub : τ ⊆ tr i₀ ρ := fun u hu => mem_tr.mpr (hτρ.subset (mem_ch.mpr (Or.inr ⟨u, hu, rfl⟩)))
    have hne : τ ≠ tr i₀ ρ := by
      intro h; rw [← h] at h8; exact hτρ.ne h8.symm
    rcases h7 hc with h9 | h9
    · rw [h9] at hsub hne; exact (hne (Finset.subset_empty.mp hsub)).elim
    · rw [h8, h5 _ h9 (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)]
  · intro s
    rw [mem_Cn, mem_Cn]
    constructor
    · rintro ⟨h6, h7⟩
      refine ⟨?_, ?_, h6, fun hc => (h7 hc).imp id fun h => ((hmem _).mp h).2.2⟩
      · rintro rfl
        rcases h7 (mem_ch.mpr (Or.inl rfl)) with h | h <;> rw [tr_ch] at h
        · exact (hC τ h2).1.ne_empty h
        · exact ((hmem _).mp h).1 rfl
      · rintro rfl
        rcases h7 (mem_ch.mpr (Or.inl rfl)) with h | h <;> rw [tr_ch] at h
        · exact (hC σ h1).1.ne_empty h
        · exact ((hmem _).mp h).2.1 rfl
    · rintro ⟨h6, h7, h8, h9⟩
      refine ⟨h8, fun hc => (h9 hc).imp id fun h => (hmem _).mpr ⟨?_, ?_, h⟩⟩
      · intro h'; exact h6 (h' ▸ (cone_face hS0 h8 hc).1)
      · intro h'; exact h7 (h' ▸ (cone_face hS0 h8 hc).1)

private lemma red_disc {X : Finset (Finset V)} {S S' : ι → Finset (Finset L)} {f : ι → L → V} {i₀ : ι} {v : L}
    (hS' : ∀ i σ, σ ∈ S' i ↔ σ ∈ S i ∧ i ≠ i₀)
    (hleg : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w)
    (hS0 : Simp (S i₀)) (hD : Red (S i₀) {{v}}) : Red (Att X S f) (Att X S' f) := by
  have h1 : ∀ C, Red C {{v}} → C ⊆ S i₀ → Red (Cn (Att X S f) i₀ C) (Cn (Att X S f) i₀ {{v}}) := by
    intro C h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | head hE hR ih => intro hC; exact Relation.ReflTransGen.head (EC_Cn hS0 hC hE) (ih (hE.sub.trans hC))
  have h2 : Cn (Att X S f) i₀ (S i₀) = Att X S f := by
    ext s
    rw [mem_Cn]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hc => (cone_face hS0 h hc).2⟩⟩
  have hv : ({v} : Finset L) ∈ S i₀ := Red.sub hD (Finset.mem_singleton_self _)
  have hsv : Simp ({{v}} : Finset (Finset L)) := by
    intro s hs
    rw [Finset.mem_singleton] at hs; subst hs
    refine ⟨Finset.singleton_nonempty _, fun t hts ht => ?_⟩
    rw [Finset.mem_singleton]
    exact (Finset.subset_singleton_iff.mp hts).resolve_left ht.ne_empty
  let A₀ := (Att X S f).filter fun s => inr (i₀, none) ∉ s
  have hA₀ : ∀ s, s ∈ A₀ ↔ s ∈ Att X S f ∧ inr (i₀, none) ∉ s := fun s => Finset.mem_filter
  have hsA₀ : Simp A₀ := by
    intro s hs
    obtain ⟨h3, h4⟩ := (hA₀ s).mp hs
    exact ⟨(simp_Att s h3).1, fun t hts ht => (hA₀ t).mpr ⟨(simp_Att s h3).2 t hts ht, fun h => h4 (hts h)⟩⟩
  have h3 : Red (Cn (Att X S f) i₀ {{v}}) A₀ := by
    refine matchRed (ι := Unit) (simp_Cn hsv) hsA₀ ?_ (fun _ => ()) (fun _ => inr (i₀, some v)) (fun _ _ _ => le_rfl) ?_ ?_
    · intro s hs
      obtain ⟨h3, h4⟩ := (hA₀ s).mp hs
      exact mem_Cn.mpr ⟨h3, fun h => (h4 h).elim⟩
    · intro s hs hsn
      obtain ⟨h4, h5⟩ := mem_Cn.mp hs
      have hc : inr (i₀, none) ∈ s := by by_contra h; exact hsn ((hA₀ s).mpr ⟨h4, h⟩)
      refine ⟨?_, rfl⟩
      have h6 := (cone_face hS0 h4 hc).1
      have h7 : insert (inr (i₀, some v)) s = ch i₀ {v} := by
        ext y
        rw [Finset.mem_insert, mem_ch, h6, mem_ch]
        rcases h5 hc with h | h
        · rw [h]; simp; tauto
        · rw [Finset.mem_singleton.mp h]; simp; tauto
      rw [h7]
      exact mem_Cn.mpr ⟨ch_mem hv, fun _ => Or.inr (by rw [tr_ch]; exact Finset.mem_singleton_self _)⟩
    · intro s hs hsn
      obtain ⟨h4, h5⟩ := mem_Cn.mp hs
      have hc : inr (i₀, none) ∈ s := by by_contra h; exact hsn ((hA₀ s).mpr ⟨h4, h⟩)
      have hc' : inr (i₀, none) ∈ s.erase (inr (i₀, some v)) := Finset.mem_erase.mpr ⟨by simp, hc⟩
      exact ⟨⟨_, hc'⟩, fun h => ((hA₀ _).mp h).2 hc', rfl⟩
  have h4 : Red A₀ (Att X S' f) := by
    let κ : Finset (V ⊕ ι × Option L) → (Finset L)ᵒᵈ := fun s => OrderDual.toDual (tr i₀ s)
    let x : (Finset L)ᵒᵈ → V ⊕ ι × Option L := fun K =>
      if h : (OrderDual.ofDual K).Nonempty then inl (f i₀ ((OrderDual.ofDual K).max' h)) else inr (i₀, none)
    have key : ∀ s ∈ A₀, s ∉ Att X S' f → ∃ σ ∈ S i₀, ∃ u₀ ∈ σ, inr (i₀, some u₀) ∈ s ∧ x (κ s) = inl (f i₀ u₀) ∧
        ∀ y ∈ s, (∃ u ∈ σ, u ≤ u₀ ∧ y = inr (i₀, some u)) ∨ ∃ u ∈ σ, u₀ ≤ u ∧ y = inl (f i₀ u) := by
      intro s hs hsn
      obtain ⟨hs, hc⟩ := (hA₀ s).mp hs
      have fin : ∀ (hK : (tr i₀ s).Nonempty), inr (i₀, some ((tr i₀ s).max' hK)) ∈ s ∧ x (κ s) = inl (f i₀ ((tr i₀ s).max' hK)) ∧
          ∀ u, inr (i₀, some u) ∈ s → u ≤ (tr i₀ s).max' hK := fun hK =>
        ⟨mem_tr.mp (Finset.max'_mem _ hK), dif_pos hK, fun u hu => Finset.le_max' _ _ (mem_tr.mpr hu)⟩
      obtain ⟨hne, hb | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩⟩ := mem_Att.mp hs
      · exact (hsn (mem_Att.mpr ⟨hne, Or.inl hb⟩)).elim
      · by_cases hi : i = i₀
        · subst hi
          have h' : ∀ y ∈ s, ∃ u ∈ σ, y = inr (i, some u) := fun y hy =>
            (h y hy).resolve_left fun h => hc (h ▸ hy)
          have hK : (tr i s).Nonempty := by
            obtain ⟨y, hy⟩ := hne
            obtain ⟨u, hu, rfl⟩ := h' y hy; exact ⟨u, mem_tr.mpr hy⟩
          obtain ⟨f1, f2, f3⟩ := fin hK
          obtain ⟨u, hu, he⟩ := h' _ f1
          simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq, true_and] at he
          refine ⟨σ, hσ, _, he ▸ hu, f1, f2, fun y hy => ?_⟩
          obtain ⟨u, hu, rfl⟩ := h' y hy
          exact Or.inl ⟨u, hu, f3 u hy, rfl⟩
        · exact (hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inl ⟨i, σ, (hS' _ _).mpr ⟨hσ, hi⟩, h⟩)⟩)).elim
      · by_cases hi : i = i₀
        · subst hi
          have hK : (tr i s).Nonempty := by
            by_contra hK
            rw [Finset.not_nonempty_iff_eq_empty] at hK
            obtain ⟨w, hw, hw'⟩ := hleg i σ hσ
            refine hsn (mem_Att.mpr ⟨hne, Or.inl ⟨w, hw, fun y hy => ?_⟩⟩)
            rcases h y hy with ⟨u, hu, _, rfl⟩ | ⟨u, hu, _, rfl⟩
            · have := mem_tr.mpr hy; rw [hK] at this; exact absurd this (Finset.notMem_empty _)
            · exact ⟨_, hw' u hu, rfl⟩
          obtain ⟨f1, f2, f3⟩ := fin hK
          have hu₀ : (tr i s).max' hK ∈ σ ∧ (tr i s).max' hK ≤ t := by
            rcases h _ f1 with ⟨u, hu, hut, he⟩ | ⟨u, hu, hut, he⟩
            · simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq, true_and] at he
              rw [he]; exact ⟨hu, hut⟩
            · simp at he
          refine ⟨σ, hσ, _, hu₀.1, f1, f2, fun y hy => ?_⟩
          rcases h y hy with ⟨u, hu, _, rfl⟩ | ⟨u, hu, hut, rfl⟩
          · exact Or.inl ⟨u, hu, f3 u hy, rfl⟩
          · exact Or.inr ⟨u, hu, hu₀.2.trans hut, rfl⟩
        · exact (hsn (mem_Att.mpr ⟨hne, Or.inr (Or.inr ⟨i, σ, (hS' _ _).mpr ⟨hσ, hi⟩, t, h⟩)⟩)).elim
    have hno : ∀ s ∈ Att X S' f, ∀ o, inr (i₀, o) ∉ s := by
      intro s hs o ho
      obtain ⟨hne, ⟨w, hw, h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩⟩ := mem_Att.mp hs
      · obtain ⟨v, _, h⟩ := h _ ho; simp at h
      · refine ((hS' _ _).mp hσ).2 ?_
        rcases h _ ho with h | ⟨u, _, h⟩ <;> simp only [inr.injEq, Prod.mk.injEq] at h <;> exact h.1.symm
      · refine ((hS' _ _).mp hσ).2 ?_
        rcases h _ ho with ⟨u, _, _, h⟩ | ⟨u, _, _, h⟩
        · simp only [inr.injEq, Prod.mk.injEq] at h; exact h.1.symm
        · simp at h
    have hκi : ∀ s v, κ (insert (inl v) s) = κ s := by intro s v; simp [κ, tr]
    have hκe : ∀ s v, κ (s.erase (inl v)) = κ s := by intro s v; simp [κ, tr]
    refine matchRed hsA₀ simp_Att ?_ κ x ?_ ?_ ?_
    · intro s hs
      refine (hA₀ s).mpr ⟨?_, hno s hs none⟩
      obtain ⟨hne, h⟩ := mem_Att.mp hs
      refine mem_Att.mpr ⟨hne, h.imp id (Or.imp ?_ ?_)⟩
      · rintro ⟨i, σ, hσ, h⟩; exact ⟨i, σ, ((hS' _ _).mp hσ).1, h⟩
      · rintro ⟨i, σ, hσ, h⟩; exact ⟨i, σ, ((hS' _ _).mp hσ).1, h⟩
    · intro s s' h
      change OrderDual.toDual _ ≤ OrderDual.toDual _
      rw [OrderDual.toDual_le_toDual]
      intro u hu; exact mem_tr.mpr (h (mem_tr.mp hu))
    · intro s hs hsn
      obtain ⟨σ, hσ, u₀, hu₀, f1, f2, f3⟩ := key s hs hsn
      rw [f2]
      refine ⟨(hA₀ _).mpr ⟨mem_Att.mpr ⟨Finset.insert_nonempty _ _, Or.inr (Or.inr ⟨i₀, σ, hσ, u₀, fun y hy => ?_⟩)⟩, ?_⟩, hκi _ _⟩
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · exact Or.inr ⟨u₀, hu₀, le_rfl, rfl⟩
        · exact f3 y hy
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · simp at h
        · exact ((hA₀ s).mp hs).2 h
    · intro s hs hsn
      obtain ⟨σ, hσ, u₀, hu₀, f1, f2, f3⟩ := key s hs hsn
      rw [f2]
      have hm : inr (i₀, some u₀) ∈ s.erase (inl (f i₀ u₀)) := Finset.mem_erase.mpr ⟨by simp, f1⟩
      exact ⟨⟨_, hm⟩, fun h => hno _ h _ hm, hκe _ _⟩
  have h5 := h1 _ hD (Finset.Subset.refl _)
  rw [h2] at h5
  exact (h5.trans h3).trans h4

private lemma Img_pad {ι' L' : Type} [Fintype ι'] [Fintype L'] [LinearOrder L'] {X : Finset (Finset V)}
    {S : ι → Finset (Finset L)} {f : ι → L → V} {S₂ : ι' → Finset (Finset L')} {f₂ : ι' → L' → V} (ε : ι → ι') (hε : Injective ε)
    (η : L ↪o L') (hS : ∀ i₂ σ₂, σ₂ ∈ S₂ i₂ ↔ ∃ i, ε i = i₂ ∧ σ₂ ∈ Img η (S i)) (hf : ∀ i u, f₂ (ε i) (η u) = f i u) :
    Injective (Sum.map (id : V → V) (Prod.map ε (Option.map η))) ∧
    Img (Sum.map (id : V → V) (Prod.map ε (Option.map η))) (Att X S f) = Att X S₂ f₂ := by
  have hinj : Injective (Sum.map (id : V → V) (Prod.map ε (Option.map η))) :=
    Sum.map_injective.mpr ⟨injective_id, hε.prodMap (Option.map_injective η.injective)⟩
  refine ⟨hinj, ?_⟩
  ext s
  constructor
  · intro hs
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
    obtain ⟨hne, h⟩ := mem_Att.mp hw
    refine mem_Att.mpr ⟨hne.image _, ?_⟩
    rcases h with ⟨w', hw', h⟩ | ⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩
    · refine Or.inl ⟨w', hw', fun y hy => ?_⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨v, hv, rfl⟩ := h x hx
      exact ⟨v, hv, rfl⟩
    · refine Or.inr (Or.inl ⟨ε i, σ.image η, (hS _ _).mpr ⟨i, rfl, image_mem_Img hσ⟩, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with rfl | ⟨u, hu, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨η u, Finset.mem_image_of_mem _ hu, rfl⟩
    · refine Or.inr (Or.inr ⟨ε i, σ.image η, (hS _ _).mpr ⟨i, rfl, image_mem_Img hσ⟩, η t, fun y hy => ?_⟩)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases h x hx with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
      · exact Or.inl ⟨η u, Finset.mem_image_of_mem _ hu, η.le_iff_le.mpr hut, rfl⟩
      · exact Or.inr ⟨η u, Finset.mem_image_of_mem _ hu, η.le_iff_le.mpr hut, by rw [hf]; rfl⟩
  · intro hs
    obtain ⟨hne, h⟩ := mem_Att.mp hs
    rcases h with ⟨w', hw', h⟩ | ⟨i₂, σ₂, hσ₂, h⟩ | ⟨i₂, σ₂, hσ₂, t, h⟩
    · refine mem_Img.mpr ⟨univ.filter fun x => Sum.map id (Prod.map ε (Option.map η)) x ∈ s, mem_Att.mpr ⟨?_, Or.inl ⟨w', hw', ?_⟩⟩, ?_⟩
      · obtain ⟨y, hy⟩ := hne
        obtain ⟨v, hv, rfl⟩ := h y hy
        exact ⟨inl v, by simpa using hy⟩
      · intro x hx
        obtain ⟨v, hv, hxv⟩ := h _ (Finset.mem_filter.mp hx).2
        exact ⟨v, hv, hinj hxv⟩
      · intro y
        constructor
        · intro hy
          obtain ⟨v, hv, rfl⟩ := h y hy
          exact ⟨inl v, by simpa using hy, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
    · obtain ⟨i, rfl, hσ₃⟩ := (hS _ _).mp hσ₂
      obtain ⟨σ, hσ, rfl⟩ := mem_Img_iff.mp hσ₃
      have h' : ∀ y ∈ s, y = Sum.map id (Prod.map ε (Option.map η)) (inr (i, none)) ∨
          ∃ u ∈ σ, y = Sum.map id (Prod.map ε (Option.map η)) (inr (i, some u)) := by
        intro y hy
        rcases h y hy with rfl | ⟨u, hu, rfl⟩
        · exact Or.inl rfl
        · obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
          exact Or.inr ⟨u', hu', rfl⟩
      refine mem_Img.mpr ⟨univ.filter fun x => Sum.map id (Prod.map ε (Option.map η)) x ∈ s,
        mem_Att.mpr ⟨?_, Or.inr (Or.inl ⟨i, σ, hσ, ?_⟩)⟩, ?_⟩
      · obtain ⟨y, hy⟩ := hne
        rcases h' y hy with rfl | ⟨u, hu, rfl⟩ <;> exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      · intro x hx
        rcases h' _ (Finset.mem_filter.mp hx).2 with h2 | ⟨u, hu, h2⟩
        · exact Or.inl (hinj h2)
        · exact Or.inr ⟨u, hu, hinj h2⟩
      · intro y
        constructor
        · intro hy
          rcases h' y hy with rfl | ⟨u, hu, rfl⟩ <;> exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2
    · obtain ⟨i, rfl, hσ₃⟩ := (hS _ _).mp hσ₂
      obtain ⟨σ, hσ, rfl⟩ := mem_Img_iff.mp hσ₃
      have h' : ∀ y ∈ s, (∃ u ∈ σ, η u ≤ t ∧ y = Sum.map id (Prod.map ε (Option.map η)) (inr (i, some u))) ∨
          ∃ u ∈ σ, t ≤ η u ∧ y = Sum.map id (Prod.map ε (Option.map η)) (inl (f i u)) := by
        intro y hy
        rcases h y hy with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩ <;> obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
        · exact Or.inl ⟨u', hu', hut, rfl⟩
        · exact Or.inr ⟨u', hu', hut, by rw [hf]; rfl⟩

      have ht : ∃ t' : L, (∀ u, inr (i, some u) ∈ (univ.filter fun x => Sum.map id (Prod.map ε (Option.map η)) x ∈ s) → u ≤ t') ∧
          ∀ u ∈ σ, t ≤ η u → (∃ x ∈ s, x = Sum.map id (Prod.map ε (Option.map η)) (inl (f i u))) → t' ≤ u := by
        by_cases hK : ((σ.filter fun u => t ≤ η u)).Nonempty
        · refine ⟨(σ.filter fun u => t ≤ η u).min' hK, fun u hu => ?_, fun u hu htu _ => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hu, htu⟩)⟩
          have h1 := (Finset.mem_filter.mp (Finset.min'_mem _ hK)).2
          rcases h' _ (Finset.mem_filter.mp hu).2 with ⟨v, _, hvt, h2⟩ | ⟨v, _, _, h2⟩
          · have h3 := hinj h2
            simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq, true_and] at h3
            rw [h3]
            exact η.le_iff_le.mp (hvt.trans h1)
          · have h3 := hinj h2; simp at h3
        · have hσne : σ.Nonempty := by
            obtain ⟨y, hy⟩ := hne
            rcases h' y hy with ⟨u, hu, _⟩ | ⟨u, hu, _⟩ <;> exact ⟨u, hu⟩
          refine ⟨σ.max' hσne, fun u hu => ?_, fun u hu htu _ => (hK ⟨u, Finset.mem_filter.mpr ⟨hu, htu⟩⟩).elim⟩
          rcases h' _ (Finset.mem_filter.mp hu).2 with ⟨v, hv, hvt, h2⟩ | ⟨v, _, _, h2⟩
          · have h3 := hinj h2
            simp only [inr.injEq, Prod.mk.injEq, Option.some.injEq, true_and] at h3
            rw [h3]; exact Finset.le_max' _ _ hv
          · have h3 := hinj h2; simp at h3
      obtain ⟨t', ht1, ht2⟩ := ht
      refine mem_Img.mpr ⟨univ.filter fun x => Sum.map id (Prod.map ε (Option.map η)) x ∈ s,
        mem_Att.mpr ⟨?_, Or.inr (Or.inr ⟨i, σ, hσ, t', ?_⟩)⟩, ?_⟩
      · obtain ⟨y, hy⟩ := hne
        rcases h' y hy with ⟨u, hu, _, rfl⟩ | ⟨u, hu, _, rfl⟩ <;> exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        rcases h' _ hx' with ⟨u, hu, hut, h2⟩ | ⟨u, hu, hut, h2⟩
        · have h3 := hinj h2
          subst h3
          exact Or.inl ⟨u, hu, ht1 u hx, rfl⟩
        · exact Or.inr ⟨u, hu, ht2 u hu hut ⟨_, hx', h2⟩, hinj h2⟩
      · intro y
        constructor
        · intro hy
          rcases h' y hy with ⟨u, hu, _, rfl⟩ | ⟨u, hu, _, rfl⟩ <;> exact ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact (Finset.mem_filter.mp hx).2

private def Sph (j m : ℕ) (T : Finset (Finset (Fin m))) : Prop :=
  ∃ (ψ : Fin m → Option (Fin (j + 1)) → ℝ)
    (h : C(↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ T, ∀ u, 0 < x u → u ∈ σ},
      ↥{x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
    (∀ σ ∈ T, ∃ a, ∀ u ∈ σ, ψ u a = 0) ∧ (∀ x a, (h x).1 a = ∑ u, x.1 u * ψ u a) ∧ Bijective h

private lemma sph_pad {j m m' : ℕ} (η : Fin m ↪o Fin m') {T : Finset (Finset (Fin m))} (h : Sph j m T) : Sph j m' (Img η T) := by
  obtain ⟨ψ, h, h1, h2, h3⟩ := h
  have hoff : ∀ x : Fin m' → ℝ, x ∈ stdSimplex ℝ (Fin m') → (∃ σ ∈ Img η T, ∀ u, 0 < x u → u ∈ σ) → ∀ u, u ∉ Set.range η → x u = 0 := by
    rintro x hx ⟨σ, hσ, h4⟩ u hu
    by_contra h5
    have h6 := h4 u (lt_of_le_of_ne (hx.1 u) (Ne.symm h5))
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hσ
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h6
    exact hu ⟨v, rfl⟩
  have hsum : ∀ (x : Fin m' → ℝ), (∀ u, u ∉ Set.range η → x u = 0) → ∑ v, x (η v) = ∑ u, x u := by
    intro x hx
    refine Finset.sum_of_injOn η (η.injective.injOn) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun u _ hu => hx u ?_) (fun _ _ => rfl)
    simpa using hu
  let φ : C(↥{x : Fin m' → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ Img η T, ∀ u, 0 < x u → u ∈ σ},
      ↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ T, ∀ u, 0 < x u → u ∈ σ}) :=
    ⟨fun x => ⟨fun v => x.1 (η v), ⟨fun v => x.2.1.1 _, by
        rw [hsum x.1 (hoff x.1 x.2.1 x.2.2)]; exact x.2.1.2⟩, by
        obtain ⟨σ, hσ, h4⟩ := x.2.2
        obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hσ
        refine ⟨w, hw, fun u hu => ?_⟩
        obtain ⟨v, hv, h5⟩ := Finset.mem_image.mp (h4 _ hu)
        exact η.injective h5 ▸ hv⟩,
      by
        refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
        exact (continuous_apply (η v)).comp continuous_subtype_val⟩
  have hφ : ∀ x v, (φ x).1 v = x.1 (η v) := fun _ _ => rfl
  refine ⟨Function.extend η ψ 0, h.comp φ, ?_, ?_, h3.comp ⟨?_, ?_⟩⟩
  · intro σ hσ
    obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hσ
    obtain ⟨a, ha⟩ := h1 w hw
    refine ⟨a, fun u hu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    rw [η.injective.extend_apply]; exact ha v hv
  · intro x a
    rw [ContinuousMap.comp_apply, h2]
    rw [← hsum (fun u => x.1 u * Function.extend η ψ 0 u a) fun u hu => by simp [hoff x.1 x.2.1 x.2.2 u hu]]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [η.injective.extend_apply, hφ]
  · intro x y hxy
    apply Subtype.ext
    funext u
    by_cases hu : u ∈ Set.range η
    · obtain ⟨v, rfl⟩ := hu
      rw [← hφ, ← hφ, hxy]
    · rw [hoff x.1 x.2.1 x.2.2 u hu, hoff y.1 y.2.1 y.2.2 u hu]
  · intro y
    have he : ∀ v, Function.extend η y.1 0 (η v) = y.1 v := fun v => η.injective.extend_apply _ _ _
    have he' : ∀ u, u ∉ Set.range η → Function.extend η y.1 0 u = 0 := fun u hu => by
      rw [Function.extend_apply' _ _ _ (by simpa using hu)]; rfl
    refine ⟨⟨Function.extend η y.1 0, ⟨fun u => ?_, ?_⟩, ?_⟩, ?_⟩
    · by_cases hu : u ∈ Set.range η
      · obtain ⟨v, rfl⟩ := hu; rw [he]; exact y.2.1.1 v
      · rw [he' u hu]
    · rw [← hsum _ he']; simp only [he]; exact y.2.1.2
    · obtain ⟨σ, hσ, h4⟩ := y.2.2
      refine ⟨σ.image η, image_mem_Img hσ, fun u hu => ?_⟩
      by_cases hur : u ∈ Set.range η
      · obtain ⟨v, rfl⟩ := hur; rw [he] at hu; exact Finset.mem_image_of_mem _ (h4 v hu)
      · rw [he' u hur] at hu; exact absurd hu (lt_irrefl _)
    · apply Subtype.ext; funext v; exact he v

private lemma trade {a r m m₀ j : ℕ} {X T : Finset (Finset (Fin a))} {S : Fin r → Finset (Finset (Fin m))} {f : Fin r → Fin m → Fin a}
    {S₀ : Finset (Finset (Fin m₀))} {f₀ : Fin m₀ → Fin a} {E₀ : Finset (Fin m₀)} {v : Fin m₀} {E : Finset (Fin a)}
    (hX : Simp X) (hT : ∀ s, s ∈ T ↔ s = E ∨ s ∈ X)
    (hS : ∀ i, Simp (S i)) (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) (hSs : ∀ i, Sph j m (S i))
    (hS0 : Simp S₀) (hE₀ : E₀ ∈ S₀) (hcard : 2 ≤ E₀.card) (hmax : ∀ θ ∈ S₀, E₀ ⊆ θ → θ = E₀)
    (hup : ∀ u ∈ E₀, ∀ v, u ≤ v → v ∈ E₀) (hinj : ∀ u ∈ E₀, ∀ v ∈ E₀, f₀ u = f₀ v → u = v)
    (hE : ∀ v, v ∈ E ↔ ∃ u ∈ E₀, f₀ u = v) (hEn : E ∉ X) (hEX : ∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X)
    (hf₀ : ∀ θ ∈ S₀, θ ≠ E₀ → ∃ w ∈ X, ∀ u ∈ θ, f₀ u ∈ w) (hS0s : Sph j m₀ S₀)
    {D : Finset (Finset (Fin m₀))} (hD : ∀ σ, σ ∈ D ↔ σ ∈ S₀ ∧ σ ≠ E₀) (hDr : Red D {{v}}) :
    ∃ (r' m' : ℕ) (S' : Fin r' → Finset (Finset (Fin m'))) (f' : Fin r' → Fin m' → Fin a),
      (∀ i, Simp (S' i)) ∧ (∀ i, ∀ σ ∈ S' i, ∃ w ∈ T, ∀ u ∈ σ, f' i u ∈ w) ∧ (∀ i, Sph j m' (S' i)) ∧
      ∃ g : (Fin a ⊕ Fin r × Option (Fin m)) → (Fin a ⊕ Fin r' × Option (Fin m')), Injective g ∧
        Red (Att T S' f') (Img g (Att X S f)) := by
  have hEne : E₀.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hEne
  let η : Fin m ↪o Fin (m + m₀) := Fin.castAddOrderEmb m₀
  let η₀ : Fin m₀ ↪o Fin (m + m₀) := Fin.natAddOrderEmb m
  let S' : Fin (r + 1) → Finset (Finset (Fin (m + m₀))) := Fin.cons (Img η₀ S₀) fun i => Img η (S i)
  let f' : Fin (r + 1) → Fin (m + m₀) → Fin a :=
    Fin.cons (Function.extend η₀ f₀ fun _ => f₀ u₀) fun i => Function.extend η (f i) fun _ => f₀ u₀
  have hS'0 : S' 0 = Img η₀ S₀ := rfl
  have hS's : ∀ i, S' (Fin.succ i) = Img η (S i) := fun i => rfl
  have hf'0 : ∀ u, f' 0 (η₀ u) = f₀ u := fun u => η₀.injective.extend_apply f₀ (fun _ => f₀ u₀) u
  have hf's : ∀ i u, f' (Fin.succ i) (η u) = f i u := fun i u => η.injective.extend_apply (f i) (fun _ => f₀ u₀) u
  let S₁ : Fin (r + 1) → Finset (Finset (Fin (m + m₀))) := Fin.cons (Img η₀ D) fun i => Img η (S i)
  let S₂ : Fin (r + 1) → Finset (Finset (Fin (m + m₀))) := Fin.cons ∅ fun i => Img η (S i)
  have hS₁0 : S₁ 0 = Img η₀ D := rfl
  have hS₁s : ∀ i, S₁ (Fin.succ i) = Img η (S i) := fun i => rfl
  have hS₂0 : S₂ 0 = ∅ := rfl
  have hS₂s : ∀ i, S₂ (Fin.succ i) = Img η (S i) := fun i => rfl
  have hDs : D ⊆ S₀ := fun σ h => ((hD σ).mp h).1
  have hsD : Simp D := by
    intro s hs
    obtain ⟨h1, h2⟩ := (hD s).mp hs
    refine ⟨(hS0 s h1).1, fun t hts ht => (hD t).mpr ⟨(hS0 s h1).2 t hts ht, ?_⟩⟩
    rintro rfl; exact h2 (hmax s h1 hts)
  have hSS : ∀ i σ, σ ∈ S₁ i ↔ σ ∈ S' i ∧ (i = 0 → σ ≠ E₀.image η₀) := by
    intro i σ
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hS₁0, hS'0]
      constructor
      · intro h
        obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp h
        exact ⟨image_mem_Img (hDs hw), fun _ h' => ((hD w).mp hw).2 (Finset.image_injective η₀.injective h')⟩
      · rintro ⟨h, h'⟩
        obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp h
        exact image_mem_Img ((hD w).mpr ⟨hw, fun h2 => h' rfl (h2 ▸ rfl)⟩)
    · rw [hS₁s, hS's]
      exact ⟨fun h => ⟨h, fun h' => (Fin.succ_ne_zero i h').elim⟩, fun h => h.1⟩
  have hleg1 : ∀ i, ∀ σ ∈ S₁ i, ∃ w ∈ X, ∀ u ∈ σ, f' i u ∈ w := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro σ hσ
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp (hS₁0 ▸ hσ)
      obtain ⟨h1, h2⟩ := (hD w).mp hw
      obtain ⟨w', hw', h3⟩ := hf₀ w h1 h2
      refine ⟨w', hw', fun u hu => ?_⟩
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      rw [hf'0]; exact h3 u' hu'
    · intro σ hσ
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp (hS₁s i ▸ hσ)
      obtain ⟨w', hw', h3⟩ := hf i w hw
      refine ⟨w', hw', fun u hu => ?_⟩
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      rw [hf's]; exact h3 u' hu'
  have hET : E ∈ T := (hT E).mpr (Or.inl rfl)
  obtain ⟨hg, hpad⟩ := Img_pad (V := Fin a) (X := X) (S := S) (f := f) (S₂ := S₂) (f₂ := f') Fin.succ (Fin.succ_injective r) η
    (by
      intro i₂ σ₂
      constructor
      · refine Fin.cases ?_ (fun i => ?_) i₂
        · intro h; rw [hS₂0] at h; exact absurd h (Finset.notMem_empty _)
        · intro h; exact ⟨i, rfl, hS₂s i ▸ h⟩
      · rintro ⟨i, rfl, h⟩; rw [hS₂s]; exact h) hf's
  refine ⟨r + 1, m + m₀, S', f', ?_, ?_, ?_, _, hg, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hS'0]; exact simp_Img hS0
    · rw [hS's]; exact simp_Img (hS i)
  · intro i σ hσ
    by_cases h : i = 0 ∧ σ = E₀.image η₀
    · obtain ⟨rfl, rfl⟩ := h
      refine ⟨E, hET, fun u hu => ?_⟩
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      rw [hf'0]; exact (hE _).mpr ⟨u', hu', rfl⟩
    · obtain ⟨w, hw, h1⟩ := hleg1 i σ ((hSS i σ).mpr ⟨hσ, fun h1 h2 => h ⟨h1, h2⟩⟩)
      exact ⟨w, (hT w).mpr (Or.inr hw), h1⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [hS'0]; exact sph_pad η₀ hS0s
    · rw [hS's]; exact sph_pad η (hSs i)
  · rw [hpad]
    refine Relation.ReflTransGen.trans (red_free (i₀ := 0) (E₀ := E₀.image η₀) (E := E) hX hT hSS hleg1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ hEn hEX)
      (red_disc (i₀ := 0) (v := η₀ v) ?_ hleg1 ?_ ?_)
    · rw [hS'0]; exact simp_Img hS0
    · rw [hS'0]; exact image_mem_Img hE₀
    · rw [Finset.card_image_of_injective _ η₀.injective]; exact hcard
    · intro θ hθ h
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp (hS'0 ▸ hθ)
      rw [hmax w hw ((Finset.image_subset_image_iff η₀.injective).mp h)]
    · intro u hu v huv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      have h1 : m + u'.1 ≤ v.1 := huv
      have hv := v.2
      have h2 : η₀ ⟨v.1 - m, by omega⟩ = v := by
        apply Fin.ext; change m + (v.1 - m) = v.1; omega
      rw [← h2]
      refine Finset.mem_image_of_mem _ (hup u' hu' _ ?_)
      change u'.1 ≤ v.1 - m; omega
    · intro u hu v hv h
      obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
      rw [hf'0, hf'0] at h; rw [hinj u' hu' v' hv' h]
    · intro w
      rw [hE]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨η₀ u, Finset.mem_image_of_mem _ hu, hf'0 u⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
        exact ⟨u', hu', (hf'0 u').symm⟩
    · intro i σ
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [hS₂0]; simp
      · rw [hS₂s, hS₁s]; simp [Fin.succ_ne_zero]
    · rw [hS₁0]; exact simp_Img hsD
    · rw [hS₁0]
      have h1 := Red_Img η₀.injective hDr
      have h2 : Img η₀ ({{v}} : Finset (Finset (Fin m₀))) = {{η₀ v}} := by
        ext s
        rw [mem_Img_iff]
        simp [eq_comm]
      rw [h2] at h1; exact h1

private def W (r k : ℕ) (t : Finset (Option (Fin r × Fin (k + 1)))) : Prop :=
  t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1

private lemma W_mono {r k : ℕ} {t t' : Finset (Option (Fin r × Fin (k + 1)))} (h : W r k t) (hs : t' ⊆ t) (hn : t'.Nonempty) : W r k t' :=
  ⟨hn, (Finset.card_le_card hs).trans h.2.1, fun a b ha hb => h.2.2 a b (hs ha) (hs hb)⟩

private def qq {r k : ℕ} : Option (Fin (r + 1) × Fin (k + 1)) → Option (Fin r × Fin (k + 1))
  | none => none
  | some (i, c) => Fin.cases (motive := fun _ => Option (Fin r × Fin (k + 1))) none (fun i' => some (i', c)) i

private def ss {r k : ℕ} : Option (Fin r × Fin (k + 1)) → Option (Fin (r + 1) × Fin (k + 1))
  | none => none
  | some (i, c) => some (i.succ, c)

private lemma qq_ss {r k : ℕ} (x : Option (Fin r × Fin (k + 1))) : qq (ss x) = x := by
  rcases x with _ | ⟨i, c⟩ <;> simp [qq, ss]

private lemma ss_qq {r k : ℕ} (y : Option (Fin (r + 1) × Fin (k + 1))) :
    (ss (qq y) = y ∧ ∀ c, y ≠ some (0, c)) ∨ ((∃ c, y = some (0, c)) ∧ qq y = none) := by
  rcases y with _ | ⟨i, c⟩
  · left; exact ⟨rfl, by simp⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · right; exact ⟨⟨c, rfl⟩, by simp [qq]⟩
    · left; exact ⟨by simp [qq, ss], by simp [Fin.succ_ne_zero]⟩

private lemma simp_of_iff {a r k : ℕ} (e : Fin a ≃ Option (Fin r × Fin (k + 1))) {X : Finset (Finset (Fin a))}
    (h : ∀ s, s ∈ X ↔ W r k (s.image e)) : Simp X := by
  intro s hs
  have hs' := (h s).mp hs
  exact ⟨Finset.image_nonempty.mp hs'.1, fun t hts ht => (h t).mpr (W_mono hs' (Finset.image_subset_image hts) (ht.image _))⟩

private lemma bottom {a r k : ℕ} (e : Fin a ≃ Option (Fin (r + 1) × Fin (k + 1))) {X T : Finset (Finset (Fin a))}
    (h : ∀ s, s ∈ X ↔ W (r + 1) k (s.image e)) {E : Finset (Fin a)}
    (hE : ∀ v, v ∈ E ↔ e v = none ∨ ∃ c, e v = some (0, c)) (hT : ∀ s, s ∈ T ↔ s = E ∨ s ∈ X)
    {b : ℕ} (e₂ : Fin b ≃ Option (Fin r × Fin (k + 1))) {Y : Finset (Finset (Fin b))} (hY : ∀ s, s ∈ Y ↔ W r k (s.image e₂)) :
    E.card = k + 2 ∧ (∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X) ∧ E ∉ X ∧ ∃ p, Good T Y p := by
  have hcard : E.card = k + 2 := by
    have h1 : E = (univ : Finset (Option (Fin (k + 1)))).image fun o => e.symm (o.map fun c => (0, c)) := by
      ext v
      rw [hE, Finset.mem_image]
      constructor
      · rintro (h1 | ⟨c, h1⟩)
        · exact ⟨none, Finset.mem_univ _, by simp [← h1]⟩
        · exact ⟨some c, Finset.mem_univ _, by simp [← h1]⟩
      · rintro ⟨_ | c, _, rfl⟩
        · left; simp
        · right; exact ⟨c, by simp⟩
    rw [h1, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      refine Option.map_injective (fun c c' h => ?_) (e.symm.injective hxy)
      simpa using h
  have hEX : ∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X := by
    intro t ht hne hn
    refine (h t).mpr ⟨hne.image _, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ e.injective]
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht, hn⟩)
      omega
    · intro x y hx hy
      have h0 : ∀ x, some x ∈ t.image e → x.1 = 0 := by
        intro x hx
        obtain ⟨v, hv, h1⟩ := Finset.mem_image.mp hx
        rcases (hE v).mp (ht hv) with h2 | ⟨c, h2⟩ <;> rw [h2] at h1
        · simp at h1
        · rw [Option.some.injEq] at h1; rw [← h1]
      rw [h0 x hx, h0 y hy]
  have hEn : E ∉ X := by
    intro hh
    have := ((h E).mp hh).2.1
    rw [Finset.card_image_of_injective _ e.injective] at this; omega
  have hX := simp_of_iff e h
  have hY' := simp_of_iff e₂ hY
  have hET : E ∈ T := (hT E).mpr (Or.inl rfl)
  have hTs : Simp T := by
    intro s hs
    rcases (hT s).mp hs with rfl | hs
    · refine ⟨Finset.card_pos.mp (by omega), fun t hts ht => (hT t).mpr ?_⟩
      by_cases hh : t = s
      · exact Or.inl hh
      · exact Or.inr (hEX t hts ht hh)
    · exact ⟨(hX s hs).1, fun t hts ht => (hT t).mpr (Or.inr ((hX s hs).2 t hts ht))⟩
  let p : Fin a → Fin b := fun v => e₂.symm (qq (e v))
  let g : Fin b → Fin a := fun x => e.symm (ss (e₂ x))
  have hpg : ∀ x, p (g x) = x := by intro x; simp [p, g, qq_ss]
  have hg : Injective g := fun x y hxy => by rw [← hpg x, hxy, hpg]
  have hEv : ∀ v, v ∈ E → g (p v) = e.symm none := by
    intro v hv
    rcases (hE v).mp hv with h1 | ⟨c, h1⟩ <;> simp [p, g, h1, qq, ss]

  have hcl : ∀ τ ∈ T, (∀ v ∈ τ, v ∈ E) ∨ (τ ∈ X ∧ ∀ v ∈ τ, g (p v) = v) := by
    intro τ hτ
    by_cases hall : ∀ v ∈ τ, v ∈ E
    · exact Or.inl hall
    right
    have hτX : τ ∈ X := ((hT τ).mp hτ).resolve_left fun h' => hall (h' ▸ fun v hv => hv)
    refine ⟨hτX, fun v hv => ?_⟩
    push Not at hall
    obtain ⟨v₀, hv₀, h1⟩ := hall
    rw [hE] at h1
    push Not at h1
    have hw := ((h τ).mp hτX).2.2
    rcases ss_qq (e v) with ⟨h2, _⟩ | ⟨⟨c, h2⟩, _⟩
    · simp [p, g, h2]
    · exfalso
      rcases h3 : e v₀ with _ | ⟨i, c'⟩
      · exact h1.1 h3
      · have := hw (0, c) (i, c') (h2 ▸ Finset.mem_image_of_mem _ hv) (h3 ▸ Finset.mem_image_of_mem _ hv₀)
        simp only at this
        subst this
        exact h1.2 c' h3
  have hYX : ∀ w ∈ Y, w.image g ∈ X := by
    intro w hw
    have h1 := (hY w).mp hw
    refine (h _).mpr ⟨(Finset.image_nonempty.mp h1.1).image _ |>.image _, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ e.injective, Finset.card_image_of_injective _ hg, ← Finset.card_image_of_injective _ e₂.injective]
      exact h1.2.1
    · have h2 : ∀ x, some x ∈ (w.image g).image e → ∃ y, some y ∈ w.image e₂ ∧ x.1 = Fin.succ y.1 := by
        intro x hx
        obtain ⟨v, hv, h3⟩ := Finset.mem_image.mp hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        rcases h4 : e₂ u with _ | y
        · simp [g, h4, ss] at h3
        · refine ⟨y, h4 ▸ Finset.mem_image_of_mem _ hu, ?_⟩
          simp only [g, h4, ss, Equiv.apply_symm_apply, Option.some.injEq] at h3
          rw [← h3]
      intro x y hx hy
      obtain ⟨x', hx', h3⟩ := h2 x hx
      obtain ⟨y', hy', h4⟩ := h2 y hy
      rw [h3, h4, h1.2.2 x' y' hx' hy']
  have hXY : ∀ τ ∈ X, (∀ v ∈ τ, g (p v) = v) → τ.image p ∈ Y := by
    intro τ hτ hfix
    have h1 := (h τ).mp hτ
    refine (hY _).mpr ⟨(Finset.image_nonempty.mp h1.1).image _ |>.image _, ?_, ?_⟩
    · refine Finset.card_image_le.trans (Finset.card_image_le.trans ?_)
      rw [← Finset.card_image_of_injective _ e.injective]; exact h1.2.1
    · have h2 : ∀ x, some x ∈ (τ.image p).image e₂ → ∃ y, some y ∈ τ.image e ∧ y.1 = Fin.succ x.1 := by
        intro x hx
        obtain ⟨v, hv, h3⟩ := Finset.mem_image.mp hx
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        refine ⟨(Fin.succ x.1, x.2), ?_, rfl⟩
        have h4 := hfix u hu
        rw [Finset.mem_image]
        refine ⟨u, hu, ?_⟩
        rw [← h4]
        simp only [g, h3, ss, Equiv.apply_symm_apply]
      intro x y hx hy
      obtain ⟨x', hx', h3⟩ := h2 x hx
      obtain ⟨y', hy', h4⟩ := h2 y hy
      exact Fin.succ_injective _ (by rw [← h3, ← h4, h1.2.2 x' y' hx' hy'])
  let z₀ := e.symm none
  have hz₀ : z₀ ∈ E := (hE _).mpr (Or.inl (by simp [z₀]))
  refine ⟨hcard, hEX, hEn, p, hTs, hY', ?_, Fin a, inferInstance, T, id, g, injective_id, hg, ?_, ?_, ?_⟩
  · intro τ hτ
    rcases hcl τ hτ with h1 | ⟨h1, h2⟩
    · refine ⟨{e₂.symm none}, (hY _).mpr ⟨by simp, by simp, by simp⟩, fun v hv => ?_⟩
      rw [Finset.mem_singleton]
      apply hg
      rw [hEv v (h1 v hv)]; simp [g, ss]
    · exact ⟨_, hXY τ h1 h2, fun v hv => Finset.mem_image_of_mem _ hv⟩
  · rw [Img_id]
  · have key : ∀ s ∈ T, s ∉ Img g Y → (∀ v ∈ s, v ∈ E) ∧ ∃ v ∈ s, v ≠ z₀ ∧ ∀ x, g x ≠ v := by
      intro s hs hsn
      rcases hcl s hs with h1 | ⟨h1, h2⟩
      · refine ⟨h1, ?_⟩
        by_contra hno
        push Not at hno
        refine hsn (mem_Img.mpr ⟨{e₂.symm none}, (hY _).mpr ⟨by simp, by simp, by simp⟩, fun y => ?_⟩)
        have h3 : ∀ y ∈ s, y = z₀ := by
          intro y hy
          by_contra hyz
          obtain ⟨x, hx⟩ := hno y hy hyz
          have h4 := hEv y (h1 y hy)
          rw [← hx, hpg] at h4
          exact hyz (hx ▸ h4)
        have h5 : z₀ ∈ s := by obtain ⟨y, hy⟩ := (hTs s hs).1; exact h3 y hy ▸ hy
        have h6 : g (e₂.symm none) = z₀ := by simp [g, ss, z₀]
        constructor
        · intro hy; exact ⟨_, Finset.mem_singleton_self _, by rw [h6, h3 y hy]⟩
        · rintro ⟨v, hv, rfl⟩; rw [Finset.mem_singleton.mp hv, h6]; exact h5
      · refine (hsn (mem_Img.mpr ⟨_, hXY s h1 h2, fun y => ?_⟩)).elim
        constructor
        · intro hy; exact ⟨p y, Finset.mem_image_of_mem _ hy, h2 y hy⟩
        · rintro ⟨v, hv, rfl⟩
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          rw [h2 u hu]; exact hu
    refine matchRed (ι := Unit) hTs (simp_Img hY') ?_ (fun _ => ()) (fun _ => z₀) (fun _ _ _ => le_rfl) ?_ ?_
    · intro s hs
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
      exact (hT _).mpr (Or.inr (hYX w hw))
    · intro s hs hsn
      refine ⟨(hTs E hET).2 _ (fun v hv => ?_) (Finset.insert_nonempty _ _), rfl⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hz₀
      · exact (key s hs hsn).1 v hv
    · intro s hs hsn
      obtain ⟨_, v, hv, hvz, hvg⟩ := key s hs hsn
      have hm : v ∈ s.erase z₀ := Finset.mem_erase.mpr ⟨hvz, hv⟩
      refine ⟨⟨v, hm⟩, fun hh => ?_, rfl⟩
      obtain ⟨w, _, h1⟩ := mem_Img.mp hh
      obtain ⟨x, _, hx⟩ := (h1 v).mp hm
      exact hvg x hx
  · intro τ hτ
    rcases hcl τ hτ with h1 | ⟨h1, h2⟩
    · exact ⟨E, hET, fun v hv => ⟨h1 v hv, by rw [hEv v (h1 v hv)]; exact hz₀⟩⟩
    · exact ⟨τ, hτ, fun v hv => ⟨hv, by rw [h2 v hv]; exact hv⟩⟩

private def Claim1 : Prop :=
  ∀ (j a r m : ℕ) (X : Finset (Finset (Fin a))) (S : Fin r → Finset (Finset (Fin m))) (f : Fin r → Fin m → Fin a) (E : Finset (Fin a)),
    (∀ s ∈ X, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ X) →
    let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
    let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
    let V := Fin a ⊕ Fin r × Option (Fin m)
    let K := univ.filter fun s : Finset V => s.Nonempty ∧
      (s ∈ X.image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
        s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
    (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X) →
    (∃ (ψ : Fin r → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
      (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) →
    E.card ≤ j + 1 → (∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X) →
    (∃ G : C(↥{x : V → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E.image inl},
        ↥{x : V → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ K, ∀ u, 0 < x u → u ∈ σ}),
      ∀ x, (∃ u ∈ E.image inl, x.1 u = 0) → (G x).1 = x.1) →
    ∃ G : C(↥{x : Fin a → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E}, ↥{x : Fin a → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ}),
      ∀ x, (∃ u ∈ E, x.1 u = 0) → (G x).1 = x.1

private def Claim2 : Prop :=
  ∀ (k N : ℕ) (X : Finset (Finset (Fin N))) (E : Finset (Fin N)), 1 ≤ k →
    (∀ s ∈ X, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ X) → E.card = k + 2 → E ∉ X →
    (∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X) →
    (∃ G : C(↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E},
        ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ}),
      ∀ x, (∃ u ∈ E, x.1 u = 0) → (G x).1 = x.1) →
    ∃ (m : ℕ) (S : Finset (Finset (Fin m))) (f : Fin m → Fin N) (E₀ : Finset (Fin m)) (v : Fin m),
      (∀ s ∈ S, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ S) ∧ E₀ ∈ S ∧ (∀ θ ∈ S, E₀ ⊆ θ → θ = E₀) ∧
      (∀ u ∈ E₀, ∀ w, u ≤ w → w ∈ E₀) ∧ (∀ u ∈ E₀, ∀ w ∈ E₀, f u = f w → u = w) ∧ E₀.image f = E ∧
      (∀ θ ∈ S, θ ≠ E₀ → θ.image f ∈ X) ∧
      (∃ (ψ : Fin m → Option (Fin (k + 1 + 1)) → ℝ)
        (h : C(↥{x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ},
          ↥{x : Option (Fin (k + 1 + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
        (∀ σ ∈ S, ∃ a, ∀ u ∈ σ, ψ u a = 0) ∧ (∀ x a, (h x).1 a = ∑ u, x.1 u * ψ u a) ∧ Bijective h) ∧
      ∀ Q : Finset (Finset (Fin m)) → Prop, Q {{v}} →
        (∀ (C : Finset (Finset (Fin m))) (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → Q ((C.erase σ).erase τ) → Q C) →
        Q (S.erase E₀)

private def Claim3 : Prop :=
  ∀ (N : ℕ) (X : Finset (Finset (Fin N))) (E : Finset (Fin N)), (∀ s ∈ X, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ X) →
    ContractibleSpace ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ} →
    (∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X) →
    ∃ G : C(↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E}, ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ X, ∀ u, 0 < x u → u ∈ σ}),
      ∀ x, (∃ u ∈ E, x.1 u = 0) → (G x).1 = x.1

open Classical

private def LayD (j a b : ℕ) (X : Finset (Finset (Fin a))) (Y : Finset (Finset (Fin b))) (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m)))
    (f : Fin r' → Fin m → Fin a) (e' : (Fin a ⊕ Fin r' × Option (Fin m)) ≃ Fin b) : Prop :=
        let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
        let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
        let Ks := univ.filter fun s : Finset (Fin a ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ X.image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
        (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X) ∧
        (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
          (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
        ∀ s, s ∈ Y ↔ s.image e'.symm ∈ Ks

private lemma ks_iff {a r' m : ℕ} {X : Finset (Finset (Fin a))} (hX : Simp X) (S : Fin r' → Finset (Finset (Fin m)))
    (f : Fin r' → Fin m → Fin a) (s : Finset (Fin a ⊕ Fin r' × Option (Fin m))) :
    (s ∈ univ.filter fun s : Finset (Fin a ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ X.image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i)))
    ↔ s ∈ Att X S f := by
  rw [Finset.mem_filter, mem_Att]
  simp only [Finset.mem_univ, true_and]
  refine and_congr_right fun hne => or_congr ?_ ?_
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hw, fun y hy => ?_⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy; exact ⟨v, hv, rfl⟩
    · intro h
      obtain ⟨w, hw, rfl⟩ := base_eq hX hne h
      refine ⟨w, hw, ?_⟩
      ext y; simp only [Finset.mem_image]
  · constructor
    · rintro ⟨i, σ, hσ, h | ⟨t, h⟩⟩
      · refine Or.inl ⟨i, σ, hσ, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp (h hy) with h | h
        · exact Or.inl h
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h; exact Or.inr ⟨u, hu, rfl⟩
      · refine Or.inr ⟨i, σ, hσ, t, fun y hy => ?_⟩
        rcases Finset.mem_union.mp (h hy) with h | h <;> obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h
        · exact Or.inl ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2, rfl⟩
        · exact Or.inr ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2, rfl⟩
    · rintro (⟨i, σ, hσ, h⟩ | ⟨i, σ, hσ, t, h⟩)
      · refine ⟨i, σ, hσ, Or.inl fun y hy => ?_⟩
        rcases h y hy with rfl | ⟨u, hu, rfl⟩
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
      · refine ⟨i, σ, hσ, Or.inr ⟨t, fun y hy => ?_⟩⟩
        rcases h y hy with ⟨u, hu, hut, rfl⟩ | ⟨u, hu, hut, rfl⟩
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hu, hut⟩))
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hut⟩, rfl⟩)

private lemma mem_Img_equiv {V Z : Type} [Fintype Z] [DecidableEq V] (e : V ≃ Z) {C : Finset (Finset V)} {s : Finset Z} :
    s ∈ Img e C ↔ s.image e.symm ∈ C := by
  rw [mem_Img]
  constructor
  · rintro ⟨w, hw, h⟩
    have : s.image e.symm = w := by
      ext v
      rw [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨v, hv, rfl⟩ := (h y).mp hy; simpa using hv
      · intro hv; exact ⟨e v, (h _).mpr ⟨v, hv, rfl⟩, by simp⟩
    rwa [this]
  · intro h
    refine ⟨_, h, fun y => ?_⟩
    constructor
    · intro hy; exact ⟨e.symm y, Finset.mem_image_of_mem _ hy, by simp⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv; simpa using hy

private lemma lay_iff {j a b : ℕ} {X : Finset (Finset (Fin a))} (hX : Simp X) {Y : Finset (Finset (Fin b))} {r' m : ℕ}
    {S : Fin r' → Finset (Finset (Fin m))} {f : Fin r' → Fin m → Fin a} {e' : (Fin a ⊕ Fin r' × Option (Fin m)) ≃ Fin b} :
    LayD j a b X Y r' m S f e' ↔ (∀ i, Simp (S i)) ∧ (∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) ∧ (∀ i, Sph j m (S i)) ∧
      Y = Img e' (Att X S f) := by
  unfold LayD
  constructor
  · rintro ⟨h1, ⟨ψ, hΨ, h2, h3, h4⟩, h5⟩
    refine ⟨fun i σ hσ => ⟨(h1 i σ hσ).1, (h1 i σ hσ).2.1⟩, fun i σ hσ => ⟨_, (h1 i σ hσ).2.2, fun u hu => Finset.mem_image_of_mem _ hu⟩,
      fun i => ⟨ψ i, hΨ i, h2 i, h3 i, h4 i⟩, ?_⟩
    ext s
    rw [h5, mem_Img_equiv]
    exact ks_iff hX S f _
  · rintro ⟨h1, h2, h3, rfl⟩
    choose ψ hΨ h4 h5 h6 using h3
    refine ⟨fun i σ hσ => ⟨(h1 i σ hσ).1, (h1 i σ hσ).2, ?_⟩, ⟨ψ, hΨ, h4, h5, h6⟩, fun s => ?_⟩
    · obtain ⟨w, hw, h⟩ := h2 i σ hσ
      refine (hX w hw).2 _ (fun y hy => ?_) ((h1 i σ hσ).1.image _)
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy; exact h u hu
    · rw [mem_Img_equiv]
      exact (ks_iff hX S f _).symm

private def Ext {V : Type} [Fintype V] (C : Finset (Finset V)) (E : Finset V) : Prop :=
  ∃ G : C(↥{x : V → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E}, ↥{x : V → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ C, ∀ u, 0 < x u → u ∈ σ}),
    ∀ x, (∃ u ∈ E, x.1 u = 0) → (G x).1 = x.1

private lemma ext_transport {V Z : Type} [Fintype V] [Fintype Z] (e : V ≃ Z) {C : Finset (Finset V)} {E : Finset V} {E' : Finset Z}
    (hE : ∀ v, e v ∈ E' ↔ v ∈ E) (h : Ext (Img e C) E') : Ext C E := by
  obtain ⟨G, hG⟩ := h
  let φ : C(↥{x : V → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E}, ↥{x : Z → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E'}) :=
    ⟨fun x => ⟨fun z => x.1 (e.symm z), ⟨fun z => x.2.1.1 _, by rw [e.symm.sum_comp]; exact x.2.1.2⟩,
      fun z hz => by have := (hE _).mpr (x.2.2 _ hz); simpa using this⟩, by
        refine Continuous.subtype_mk (continuous_pi fun z => ?_) _
        exact (continuous_apply (e.symm z)).comp continuous_subtype_val⟩
  let ψ : C(↥{x : Z → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ Img e C, ∀ u, 0 < x u → u ∈ σ},
      ↥{x : V → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ C, ∀ u, 0 < x u → u ∈ σ}) :=
    ⟨fun x => ⟨fun v => x.1 (e v), ⟨fun z => x.2.1.1 _, by rw [e.sum_comp]; exact x.2.1.2⟩, by
        obtain ⟨σ, hσ, h⟩ := x.2.2
        obtain ⟨w, hw, h'⟩ := mem_Img.mp hσ
        refine ⟨w, hw, fun v hv => ?_⟩
        obtain ⟨v', hv', h2⟩ := (h' _).mp (h _ hv)
        exact e.injective h2 ▸ hv'⟩, by
        refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
        exact (continuous_apply (e v)).comp continuous_subtype_val⟩
  refine ⟨ψ.comp (G.comp φ), ?_⟩
  rintro x ⟨u, hu, h0⟩
  have h1 := hG (φ x) ⟨e u, (hE u).mpr hu, by change x.1 (e.symm (e u)) = 0; simpa using h0⟩
  funext v
  change (G (φ x)).1 (e v) = x.1 v
  rw [h1]
  change x.1 (e.symm (e v)) = x.1 v
  simp

private lemma lay_face {a r' m b : ℕ} {X : Finset (Finset (Fin a))} (hX : Simp X) {S : Fin r' → Finset (Finset (Fin m))}
    {f : Fin r' → Fin m → Fin a} (hf : ∀ i, ∀ σ ∈ S i, ∃ w ∈ X, ∀ u ∈ σ, f i u ∈ w) (e' : (Fin a ⊕ Fin r' × Option (Fin m)) ≃ Fin b)
    {t : Finset (Fin a)} (ht : t.Nonempty) : t.image (fun v => e' (inl v)) ∈ Img e' (Att X S f) ↔ t ∈ X := by
  have h3 : t.image (fun v => e' (inl v)) = (t.image inl).image e' := by rw [Finset.image_image]; rfl
  rw [h3, image_mem_iff e'.injective]
  have h4 := inl_mem_Att (S := S) (f := f) hX hf ht
  convert h4

private lemma ext_down (h1 : Claim1) {j a b : ℕ} {X : Finset (Finset (Fin a))} (hX : Simp X) {Y : Finset (Finset (Fin b))} {r' m : ℕ}
    {S : Fin r' → Finset (Finset (Fin m))} {f : Fin r' → Fin m → Fin a} {e' : (Fin a ⊕ Fin r' × Option (Fin m)) ≃ Fin b}
    (hl : LayD j a b X Y r' m S f e') {E : Finset (Fin a)} (hc : E.card ≤ j + 1) (hE : ∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X)
    (h : Ext Y (E.image fun v => e' (inl v))) : Ext X E := by
  obtain ⟨_, _, _, h5⟩ := (lay_iff hX).mp hl
  rw [h5] at h
  have h6 : Ext (Att X S f) (E.image inl) := by
    refine ext_transport e' (fun v => ?_) h
    simp only [Finset.mem_image]
    exact exists_congr fun u => and_congr_right fun _ => e'.injective.eq_iff
  obtain ⟨l1, l2, _⟩ := hl
  refine h1 j a r' m X S f E hX l1 l2 hc hE ?_
  have hK : (univ.filter fun s : Finset (Fin a ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ X.image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))) = Att X S f :=
    Finset.ext fun s => ks_iff hX S f s
  rw [← hK] at h6
  unfold Ext at h6
  convert h6

private abbrev TT := Σ a : ℕ, Finset (Finset (Fin a))
private def Lay (j : ℕ) (s t : TT) : Prop := ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin s.1)
    (e' : (Fin s.1 ⊕ Fin r' × Option (Fin m)) ≃ Fin t.1), LayD j s.1 t.1 s.2 t.2 r' m S f e'

private lemma lay_mk {j b : ℕ} {Y : Finset (Finset (Fin b))} (hY : Simp Y) {r' m : ℕ} {S : Fin r' → Finset (Finset (Fin m))}
    {f : Fin r' → Fin m → Fin b} (h1 : ∀ i, Simp (S i)) (h2 : ∀ i, ∀ σ ∈ S i, ∃ w ∈ Y, ∀ u ∈ σ, f i u ∈ w) (h3 : ∀ i, Sph j m (S i))
    {V : Type} [Fintype V] {Z : Finset (Finset V)} {p} (hG : Good Z (Att Y S f) p) :
    ∃ t : TT, Lay j ⟨b, Y⟩ t ∧ ∃ p, Good Z t.2 p := by
  let e₂ := Fintype.equivFin (Fin b ⊕ Fin r' × Option (Fin m))
  exact ⟨⟨_, Img e₂ (Att Y S f)⟩, ⟨r', m, S, f, e₂, (lay_iff hY).mpr ⟨h1, h2, h3, rfl⟩⟩, _, hG.right e₂⟩

private lemma chain {n₀ D : ℕ} (Inv : ℕ → TT → Prop) (t₀ : TT) (h0 : Inv n₀ t₀)
    (hs : ∀ j t, n₀ ≤ j → j < D → Inv j t → ∃ t', Lay j t t' ∧ Inv (j + 1) t') :
    ∃ u : ℕ → TT, u n₀ = t₀ ∧ ∀ j, n₀ ≤ j → (j ≤ D → Inv j (u j)) ∧ (j < D → Lay j (u j) (u (j + 1))) := by
  have hs' : ∀ j t, ∃ t', n₀ ≤ j → j < D → Inv j t → Lay j t t' ∧ Inv (j + 1) t' := by
    intro j t
    by_cases h : n₀ ≤ j ∧ j < D ∧ Inv j t
    · obtain ⟨t', h'⟩ := hs j t h.1 h.2.1 h.2.2
      exact ⟨t', fun _ _ _ => h'⟩
    · exact ⟨t, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose g hg using hs'
  let w : ℕ → TT := fun i => Nat.rec t₀ (fun i t => g (n₀ + i) t) i
  have hw : ∀ i, n₀ + i ≤ D → Inv (n₀ + i) (w i) := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih => intro h; exact (hg (n₀ + i) (w i) (by omega) (by omega) (ih (by omega))).2
  refine ⟨fun j => w (j - n₀), by simp [w], fun j hj => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 : n₀ + i - n₀ = i := by omega
  have h2 : n₀ + i + 1 - n₀ = i + 1 := by omega
  simp only [h1, h2]
  exact ⟨hw i, fun h => (hg (n₀ + i) (w i) (by omega) h (hw i h.le)).1⟩

private theorem assemble : Claim1 → Claim2 → Claim3 → Suspension361723.Tower.Claim2 := by
  intro h1 h2 h3 N F hF hcon Tw k D r hk hD hT
  obtain ⟨M, X, ⟨e, he⟩, hst, hP⟩ := hT
  have he' : ∀ s, s ∈ X k ↔ W (r + 1) k (s.image e) := by
    intro s; rw [he s, Finset.mem_filter]; unfold W; simp only [Finset.mem_univ, true_and]
  have hXs : ∀ j, k ≤ j → j ≤ D → Simp (X j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact simp_of_iff e he'
    | succ j hj ih =>
      intro hjD
      obtain ⟨r', m, S, f, e', hl⟩ := hst j hj (by omega)
      have hl' : LayD j _ _ (X j) (X (j + 1)) r' m S f e' := hl
      rw [((lay_iff (ih (by omega))).mp hl').2.2.2]
      exact simp_Img simp_Att

  have hconD : ContractibleSpace ↥(simpReal (X D)) :=
    contractible_of_simpleEquiv hF (hXs D (by omega) le_rfl) hcon hP
  have hext : ∀ i j, j + i = D → k + 1 ≤ j → ∀ E : Finset (Fin (M j)), E.card = k + 2 →
      (∀ t ⊆ E, t.Nonempty → t ≠ E → t ∈ X j) → Ext (X j) E := by
    intro i
    induction i with
    | zero =>
      intro j hj hkj E hEc hEX
      obtain rfl : j = D := by omega
      exact h3 _ (X j) E (hXs j (by omega) le_rfl) hconD hEX
    | succ i ih =>
      intro j hj hkj E hEc hEX
      obtain ⟨r', m, S, f, e', hl⟩ := hst j (by omega) (by omega)
      have hl' : LayD j _ _ (X j) (X (j + 1)) r' m S f e' := hl
      have hXj := hXs j (by omega) (by omega)
      obtain ⟨_, g2, _, g4⟩ := (lay_iff hXj).mp hl'
      have hinj' : Injective fun v => e' (inl v) := e'.injective.comp inl_injective
      refine ext_down h1 hXj hl' (by omega) hEX (ih (j + 1) (by omega) (by omega) _ ?_ ?_)
      · rw [Finset.card_image_of_injective _ hinj', hEc]
      · intro t ht hne hn
        obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.mp ht
        have hne' := Finset.image_nonempty.mp hne
        rw [g4]
        exact (lay_face hXj g2 e' hne').mpr (hEX t' ht' hne' fun h => hn (h ▸ rfl))

  let E : Finset (Fin (M k)) := univ.filter fun v => e v = none ∨ ∃ c, e v = some (0, c)
  have hE : ∀ v, v ∈ E ↔ e v = none ∨ ∃ c, e v = some (0, c) := by intro v; simp [E]
  let T : Finset (Finset (Fin (M k))) := univ.filter fun s => s = E ∨ s ∈ X k
  have hT : ∀ s, s ∈ T ↔ s = E ∨ s ∈ X k := by intro s; simp [T]
  let b := Fintype.card (Option (Fin r × Fin (k + 1)))
  let e₂ : Fin b ≃ Option (Fin r × Fin (k + 1)) := (Fintype.equivFin _).symm
  let Y : Finset (Finset (Fin b)) := univ.filter fun s => W r k (s.image e₂)
  have hY : ∀ s, s ∈ Y ↔ W r k (s.image e₂) := by intro s; simp [Y]
  obtain ⟨hEc, hEX, hEn, p, hG⟩ := bottom e he' hE hT e₂ hY

  obtain ⟨r', m, S, f, e', hl⟩ := hst k le_rfl (by omega)
  have hl' : LayD k _ _ (X k) (X (k + 1)) r' m S f e' := hl
  have hXk := hXs k le_rfl (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := (lay_iff hXk).mp hl'
  have g2T : ∀ i, ∀ σ ∈ S i, ∃ w ∈ T, ∀ u ∈ σ, f i u ∈ w := fun i σ hσ => by
    obtain ⟨w, hw, h⟩ := g2 i σ hσ; exact ⟨w, (hT w).mpr (Or.inr hw), h⟩
  have hG1 := (hG.att g2T).left e'
  obtain ⟨t₁, ht₁, p₁, hG1⟩ := lay_mk hG.2.1 g1 (legal_comp hG.2.2.1 g2T) g3 hG1
  have hEne : E.Nonempty := Finset.card_pos.mp (by omega)
  let E₁ : Finset (Fin (M (k + 1))) := E.image fun v => e' (inl v)
  have hinj' : Injective fun v => e' (inl v) := e'.injective.comp inl_injective
  have hE₁ : ∀ y, y ∈ E₁ ↔ ∃ v, e' (inl v) = y ∧ (e v = none ∨ ∃ c, e v = some (0, c)) := by
    intro y
    rw [Finset.mem_image]
    exact ⟨fun ⟨v, hv, h⟩ => ⟨v, h, (hE v).mp hv⟩, fun ⟨v, h, hv⟩ => ⟨v, (hE v).mpr hv, h⟩⟩
  have hinl : ∀ t : Finset (Fin (M k)), t.Nonempty → (t.image (fun v => e' (inl v)) ∈ X (k + 1) ↔ t ∈ X k) := by
    intro t ht
    have h3 : t.image (fun v => e' (inl v)) = (t.image inl).image e' := by rw [Finset.image_image]; rfl
    rw [g4, h3, image_mem_iff e'.injective]
    have h4 := inl_mem_Att (S := S) (f := f) hXk g2 ht
    convert h4
  have hE₁c : E₁.card = k + 2 := by rw [Finset.card_image_of_injective _ hinj', hEc]
  have hE₁n : E₁ ∉ X (k + 1) := fun h => hEn ((hinl E hEne).mp h)
  have hE₁X : ∀ t ⊆ E₁, t.Nonempty → t ≠ E₁ → t ∈ X (k + 1) := by
    intro t ht hne hn
    obtain ⟨t', ht', rfl⟩ := Finset.subset_image_iff.mp ht
    have hne' := Finset.image_nonempty.mp hne
    exact (hinl t' hne').mpr (hEX t' ht' hne' fun h => hn (h ▸ rfl))
  have hT₁ : ∀ s, s ∈ Img e' (Att T S f) ↔ s = E₁ ∨ s ∈ X (k + 1) := by
    intro s
    constructor
    · intro hs
      obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
      obtain ⟨hne, hb | hc⟩ := mem_Att.mp hw
      · obtain ⟨w', hw', h3⟩ := base_eq hG.1 hne hb
        have h5 : w.image e' = w'.image fun v => e' (inl v) := by
          ext y; simp only [h3, Finset.mem_image, exists_exists_and_eq_and]
        rw [h5]
        rcases (hT w').mp hw' with rfl | hw'
        · exact Or.inl rfl
        · exact Or.inr ((hinl w' (hXk w' hw').1).mpr hw')
      · right; rw [g4]; exact image_mem_Img (mem_Att.mpr ⟨hne, Or.inr hc⟩)
    · rintro (rfl | hs)
      · refine mem_Img.mpr ⟨E.image inl, mem_Att.mpr ⟨hEne.image _, Or.inl ⟨E, (hT E).mpr (Or.inl rfl), fun y hy => ?_⟩⟩, fun y => ?_⟩
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy; exact ⟨v, hv, rfl⟩
        · simp only [E₁, Finset.mem_image, exists_exists_and_eq_and]
      · rw [g4] at hs
        obtain ⟨w, hw, rfl⟩ := mem_Img_iff.mp hs
        obtain ⟨hne, h⟩ := mem_Att.mp hw
        exact image_mem_Img (mem_Att.mpr ⟨hne, h.imp (fun ⟨w', hw', h⟩ => ⟨w', (hT w').mpr (Or.inr hw'), h⟩) id⟩)

  have hXk1 := hXs (k + 1) (by omega) (by omega)
  obtain ⟨m₀, S₀, f₀, E₀, v, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ :=
    h2 k (M (k + 1)) (X (k + 1)) E₁ hk hXk1 hE₁c hE₁n hE₁X (hext (D - (k + 1)) (k + 1) (by omega) le_rfl E₁ hE₁c hE₁X)
  have hDr : Red (S₀.erase E₀) {{v}} := by
    refine d9 (fun C => Red C {{v}}) Relation.ReflTransGen.refl ?_
    intro C σ τ q1 q2 q3 q4 q5 q6 q7
    refine Relation.ReflTransGen.head (EC_mk q1 σ τ q2 q3 q4 q5 q6 fun s => ?_) q7
    rw [Finset.mem_erase, Finset.mem_erase]
  obtain ⟨r₂, m₂, S₂, f₂, e₃, hm⟩ := hst (k + 1) (by omega) (by omega)
  have hm' : LayD (k + 1) _ _ (X (k + 1)) (X (k + 1 + 1)) r₂ m₂ S₂ f₂ e₃ := hm
  obtain ⟨n1, n2, n3, n4⟩ := (lay_iff hXk1).mp hm'
  have hE₀c : 2 ≤ E₀.card := by
    have h3 : E₁.card ≤ E₀.card := by rw [← d6]; exact Finset.card_image_le
    omega
  obtain ⟨r₃, m₃, S₃, f₃, q1, q2, q3, g, hg, hred⟩ := trade (E := E₁) (D := S₀.erase E₀) hXk1 hT₁ n1 n2 n3 d1 d2 hE₀c d3 d4 d5
    (fun y => by rw [← d6, Finset.mem_image]) hE₁n hE₁X
    (fun θ hθ hn => ⟨_, d7 θ hθ hn, fun u hu => Finset.mem_image_of_mem _ hu⟩) d8
    (fun σ => by rw [Finset.mem_erase, and_comm]) hDr
  have hG2 := ((hG1.att q2).restrict simp_Att hg hred).left e₃
  rw [← n4] at hG2
  obtain ⟨t₂, ht₂, p₂, hG2⟩ := lay_mk hG1.2.1 q1 (legal_comp hG1.2.2.1 q2) q3 hG2

  obtain ⟨u, hu0, hu⟩ := chain (n₀ := k + 2) (D := D) (fun j t => ∃ p, Good (X j) t.2 p) t₂ ⟨p₂, hG2⟩ (by
    rintro j ⟨b', Y'⟩ hj hjD ⟨p', hG'⟩
    obtain ⟨r₄, m₄, S₄, f₄, e₄, hq⟩ := hst j (by omega) hjD
    have hq' : LayD j _ _ (X j) (X (j + 1)) r₄ m₄ S₄ f₄ e₄ := hq
    obtain ⟨o1, o2, o3, o4⟩ := (lay_iff hG'.1).mp hq'
    have hG3 := (hG'.att o2).left e₄
    rw [← o4] at hG3
    exact lay_mk hG'.2.1 o1 (legal_comp hG'.2.2.1 o2) o3 hG3)
  let U : ℕ → TT := fun j => if j = k then ⟨b, Y⟩ else if j = k + 1 then t₁ else u j
  have hU0 : U k = ⟨b, Y⟩ := by simp [U]
  have hU1 : U (k + 1) = t₁ := by simp [U]
  have hU2 : ∀ j, k + 2 ≤ j → U j = u j := by
    intro j hj
    have h3 : j ≠ k := by omega
    have h4 : j ≠ k + 1 := by omega
    simp [U, h3, h4]
  have hUl : ∀ j, k ≤ j → j < D → Lay j (U j) (U (j + 1)) := by
    intro j hj hjD
    rcases Nat.lt_or_ge j (k + 2) with h3 | h3
    · rcases Nat.lt_or_ge j (k + 1) with h4 | h4
      · obtain rfl : j = k := by omega
        rw [hU0, hU1]; exact ht₁
      · obtain rfl : j = k + 1 := by omega
        rw [hU1, hU2 (k + 1 + 1) (by omega), hu0]; exact ht₂
    · rw [hU2 j h3, hU2 (j + 1) (by omega)]; exact (hu j h3).2 hjD
  refine ⟨fun j => (U j).1, fun j => (U j).2, ?_, ?_, ?_⟩
  · have h3 : ∃ e₅ : Fin (U k).1 ≃ Option (Fin r × Fin (k + 1)), ∀ s, s ∈ (U k).2 ↔ W r k (s.image e₅) := by
      rw [hU0]; exact ⟨e₂, hY⟩
    obtain ⟨e₅, h3⟩ := h3
    refine ⟨e₅, fun s => ?_⟩
    rw [h3 s, Finset.mem_filter]; unfold W; simp only [Finset.mem_univ, true_and]
  · intro j hj hjD
    exact hUl j hj hjD
  · intro P hiso hcol hPD
    refine hP P hiso hcol ?_
    have h3 : P (U D).2 := hPD
    rw [hU2 D hD] at h3
    obtain ⟨p₅, hG5⟩ := (hu D hD).1 le_rfl
    exact (hG5.iff (P := P) hiso hcol).mp h3

end Suspension361723.Trade
end

namespace OMA.R_mo_361723_R2
open Suspension361723

def H1 : Prop := Suspension361723.Graph.Claim1 ∧ Suspension361723.Graph.Claim2 ∧ Suspension361723.Graph.Claim3 ∧ Suspension361723.Cellular.Claim2 ∧ Suspension361723.Cellular.Claim3 ∧ Suspension361723.MatrixSteps.Claim2

def H2 : Prop := Suspension361723.MatrixSteps.Claim3

def H3 : Prop := Suspension361723.Tower.Claim1 ∧ Suspension361723.Tower.Claim3

def H4 : Prop := Suspension361723.Trade.Claim1 ∧ Suspension361723.Trade.Claim2 ∧ Suspension361723.Trade.Claim3

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_361723.main := by
  rintro ⟨hsc, hac, hcw, hs, hb, hslide⟩ hm ⟨hstart, hup⟩ ⟨hdown, hdisc, hcone⟩
  exact Graph.assemble hsc hac hcw (MatrixSteps.assemble
    (Cellular.assemble (Tower.assemble hstart (Trade.assemble hdown hdisc hcone) hup) hs hb)
    hslide hm)

end OMA.R_mo_361723_R2
