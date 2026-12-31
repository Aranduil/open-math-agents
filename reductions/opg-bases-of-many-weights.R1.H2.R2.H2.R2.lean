import OMAReductions.R_opg_bases_of_many_weights_R1_H2_R2

-- Reduction opg-bases-of-many-weights.R1.H2.R2.H2.R2 of step opg-bases-of-many-weights.R1.H2.R2.H2
-- Credit: @GTXFerrari

namespace OMA.R_opg_bases_of_many_weights_R1_H2_R2_H2_R2
open Set Matroid Pointwise OMA.S_opg_bases_of_many_weights
open scoped Classical

/-!
# Parallel prime cosets without cyclicity

Source https://www.openproblemgarden.org/op/bases_of_many_weights
-- Source: https://lefttosolve.com/api/submissions/26e805d9138021c3e55a857d
-- Credit: @GTXFerrari

For each prime subgroup compare the number of full cosets to the sum
of ranks of the label classes modulo this subgroup, minus the rank.
In any counterexample the former is strictly smaller. In two distinct
directions there must be at least two full cosets.

The proof has two parts. A restriction and a cleaned contraction
exclude the possibility that all bases through a point have their
weights in just one full prime coset. A separate induction inside an
incomplete coset counts the rank lost upon grouping the labels.

The normalization and marked growth lemmas are retained from the
cyclic argument, including the original sources for the restriction,
rank computation and @zebramaster's Dyson and exchange arguments.
The pivot count is related to @Falcury's independent-fibre argument
in https://github.com/lefttosolve2/open-math-agents/pull/324115.
-/

section Restrict
variable {α G : Type}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/reductions/opg-bases-of-many-weights.R1.lean#L84-L98 (via LTS Wiki)
/-- The same restriction preserves the rank of every union of weight fibres. -/
private theorem restrict_rank_preimage (M : Matroid α) (w : α → G) (R : Set α) (hR : R ⊆ M.E)
    (hspan : ∀ e ∈ M.E, e ∈ M.closure (R ∩ {a | w a = w e})) (Q : Set G) :
    (M ↾ R).eRk (w ⁻¹' Q) = M.eRk (w ⁻¹' Q) := by
  rw [restrict_eRk_eq', ← M.eRk_inter_ground (w ⁻¹' Q)]
  apply le_antisymm
  · exact M.eRk_mono (inter_subset_inter_right _ hR)
  · rw [← M.eRk_closure_eq (w ⁻¹' Q ∩ R)]
    apply M.eRk_mono
    rintro e ⟨heQ, heE⟩
    exact M.closure_subset_closure
      (show R ∩ {a | w a = w e} ⊆ w ⁻¹' Q ∩ R from fun a ha =>
        ⟨show w a ∈ Q from (show w a = w e from ha.2).symm ▸ heQ, ha.1⟩)
      (hspan e heE)

variable [Finite α]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/reductions/opg-bases-of-many-weights.R1.lean#L26-L82 (via LTS Wiki)
private theorem restrict_weights [AddCommGroup G] (M : Matroid α) (w : α → G) (R : Set α) (hR : R ⊆ M.E)
    (hspan : ∀ e ∈ M.E, e ∈ M.closure (R ∩ {a | w a = w e})) :
    {g | ∃ B, (M ↾ R).IsBase B ∧ g = ∑ᶠ b ∈ B, w b} =
      {g | ∃ B, M.IsBase B ∧ g = ∑ᶠ b ∈ B, w b} := by
  classical
  have hRE : M.E ⊆ M.closure R := fun e he =>
    M.closure_subset_closure inter_subset_left (hspan e he)
  ext g
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hB' := (isBase_restrict_iff hR).mp hB
    exact ⟨B, hB'.indep.isBase_of_ground_subset_closure
      (hB'.closure_eq_closure.symm ▸ hRE), rfl⟩
  · intro hg
    let U : Set (Set α) := {B | M.IsBase B ∧ g = ∑ᶠ b ∈ B, w b}
    obtain ⟨B, hB, hmin⟩ := (toFinite U).exists_minimalFor (fun B => (B \ R).ncard) U hg
    have hBR : B ⊆ R := by
      intro e he
      by_contra heR
      have hecl : e ∉ M.closure (B \ {e}) := by
        intro h
        have hi := hB.1.indep.closure_inter_eq_self_of_subset (sdiff_subset (t := {e}))
        have hm : e ∈ M.closure (B \ {e}) ∩ B := ⟨h, he⟩
        rw [hi] at hm
        exact hm.2 rfl
      obtain ⟨f, hf, hfcl⟩ : ∃ f ∈ R ∩ {a | w a = w e}, f ∉ M.closure (B \ {e}) := by
        by_contra! h
        exact hecl (M.closure_subset_closure_of_subset_closure h (hspan e (hB.1.subset_ground he)))
      have hfB : f ∉ B := by
        intro hfB
        have hfe : f ≠ e := fun h => heR (h ▸ hf.1)
        exact hfcl (M.subset_closure (B \ {e}) (sdiff_subset.trans hB.1.subset_ground) (show f ∈ B \ {e} from ⟨hfB, hfe⟩))
      let B' := insert f (B \ {e})
      have hB' : B' ∈ U := by
        refine ⟨hB.1.exchange_base_of_notMem_closure he hfcl (hR hf.1), ?_⟩
        change g = ∑ᶠ b ∈ insert f (B \ {e}), w b
        have he' : e ∉ B \ {e} := by simp
        have hf' : f ∉ B \ {e} := fun h => hfB h.1
        rw [finsum_mem_insert _ hf' (toFinite _), show w f = w e from hf.2,
          ← finsum_mem_insert _ he' (toFinite _), insert_sdiff_singleton, insert_eq_of_mem he]
        exact hB.2
      have hlt : (B' \ R).ncard < (B \ R).ncard := by
        refine ncard_lt_ncard ?_ (toFinite _)
        refine ⟨?_, ?_⟩
        · rintro a ⟨ha, haR⟩
          rcases ha with rfl | haB
          · exact (haR hf.1).elim
          · exact ⟨haB.1, haR⟩
        · intro h
          have hm : e ∈ B' \ R := h ⟨he, heR⟩
          rcases hm.1 with h | h
          · exact heR (h.symm ▸ hf.1)
          · exact h.2 rfl
      exact (not_le_of_gt hlt) (hmin hB' hlt.le)
    exact ⟨B, (isBase_restrict_iff hR).mpr
      (hB.1.indep.isBasis_of_subset_of_subset_closure hBR
        (hB.1.closure_eq.symm ▸ hR)), hB.2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/reductions/opg-bases-of-many-weights.R1.lean#L101-L132 (via LTS Wiki)
private theorem independent_fibre_restriction [AddCommGroup G] (M : Matroid α) (w : α → G) :
    ∃ R : Set α, R ⊆ M.E ∧
      (∀ g : G, (M ↾ R).Indep (R ∩ {a | w a = g})) ∧
      (M ↾ R).eRank = M.eRank ∧
      (∀ Q : Set G, (M ↾ R).eRk (w ⁻¹' Q) = M.eRk (w ⁻¹' Q)) ∧
      {g | ∃ B, (M ↾ R).IsBase B ∧ g = ∑ᶠ b ∈ B, w b} =
        {g | ∃ B, M.IsBase B ∧ g = ∑ᶠ b ∈ B, w b} := by
  classical
  choose I hI using fun g : G =>
    M.exists_isBasis ({a | w a = g} ∩ M.E) inter_subset_right
  let R := ⋃ g, I g
  have hR : R ⊆ M.E := by
    intro e he
    obtain ⟨g, hg⟩ := mem_iUnion.mp he
    exact (hI g).subset hg |>.2
  have hEq (g : G) : R ∩ {a | w a = g} = I g := by
    ext e
    constructor
    · rintro ⟨heR, hew⟩
      obtain ⟨g', hg'⟩ := mem_iUnion.mp heR
      have h : g' = g := ((hI g').subset hg').1.symm.trans hew
      simpa [h] using hg'
    · exact fun he => ⟨mem_iUnion.mpr ⟨g, he⟩, ((hI g).subset he).1⟩
  have hs : ∀ e ∈ M.E, e ∈ M.closure (R ∩ {a | w a = w e}) := by
    intro e he
    rw [hEq]
    exact (hI (w e)).subset_closure ⟨rfl, he⟩
  refine ⟨R, hR, ?_, ?_, restrict_rank_preimage M w R hR hs, restrict_weights M w R hR hs⟩
  · intro g
    rw [hEq, restrict_indep_iff]
    exact ⟨(hI g).indep, fun e he => mem_iUnion.mpr ⟨g, he⟩⟩
  · simpa [eRk_univ_eq] using restrict_rank_preimage M w R hR hs Set.univ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/reductions/opg-bases-of-many-weights.R1.lean#L478-L506 (via LTS Wiki)
private theorem rank_sum_eq_card_ground [Finite G] (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g})) :
    (∑ᶠ g : G, ((M.eRk {a | w a = g}).toNat : ℤ)) = M.E.ncard := by
  classical
  let F : G → Set α := fun g => M.E ∩ {a | w a = g}
  have hu : (⋃ g, F g) = M.E := by
    ext a
    constructor
    · intro ha
      obtain ⟨g,hg⟩ := mem_iUnion.mp ha
      exact hg.1
    · intro ha
      exact mem_iUnion.mpr ⟨w a,ha,rfl⟩
  have hd : Pairwise (fun g j => Disjoint (F g) (F j)) := by
    intro g j hgj
    rw [Set.disjoint_left]
    intro a ha hb
    exact hgj (ha.2.symm.trans hb.2)
  have hcard := ncard_iUnion_of_finite (s := F) (fun _ => toFinite _) hd
  rw [hu] at hcard
  let _ := Fintype.ofFinite G
  simp_rw [finsum_eq_sum_of_fintype] at hcard ⊢
  rw [hcard]
  push_cast
  apply Finset.sum_congr rfl
  intro g _
  have h := (hi g).eRk_eq_encard
  rw [← M.eRk_inter_ground, inter_comm, h]
  rfl

end Restrict

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/proofs/Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R2.H2.R1.H1.R1.H2.R1.H2.lean#L1295-L1306 (via LTS Wiki)
private theorem contract_rank_add_one {E : Type*} (M : Matroid E) {e : E}
    (he : M.IsNonloop e) (X : Set E) (hX : X ⊆ (M ／ {e}).E) :
    (M ／ {e}).eRk X + 1 = M.eRk (insert e X) := by
  obtain ⟨I, hI⟩ := (M ／ {e}).exists_isBasis X hX
  have hsingle : M.Indep ({e} : Set E) := Matroid.indep_singleton.mpr he
  have hJ := hsingle.union_isBasis_union_of_contract_isBasis hI
  have hnot : e ∉ I := by
    have hg := hI.indep.subset_ground
    rw [Matroid.contract_ground] at hg
    exact fun h => (hg h).2 (Set.mem_singleton e)
  rw [← Set.union_singleton, hJ.eRk_eq_encard, hI.eRk_eq_encard,
    Set.union_singleton, Set.encard_insert_of_notMem hnot, add_comm]

section Exchange
variable {α G : Type}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/proofs/finance-matroid-buyer-pricing.R1.H3.lean#L97-L138 (via LTS Wiki)
/-- Strong (symmetric) basis exchange for any matroid, proved in a few lines via
the fundamental circuit `M.fundCircuit f C` and the flat `M.closure (Z \ {f})`. -/
lemma strong_base_exchange {M : Matroid α} {Z C : Set α} (hZ : M.IsBase Z) (hC : M.IsBase C)
    {f : α} (hfZ : f ∈ Z) (hfC : f ∉ C) :
    ∃ e ∈ C \ Z, M.IsBase (insert f (C \ {e})) ∧ M.IsBase (insert e (Z \ {f})) := by
  have hfE : f ∈ M.E := hZ.subset_ground hfZ
  have hfcl : f ∈ M.closure C := by rw [hC.closure_eq]; exact hfE
  have hK : M.IsCircuit (M.fundCircuit f C) := hC.indep.fundCircuit_isCircuit hfcl hfC
  have hnot_sub : ¬ (M.fundCircuit f C \ {f} ⊆ M.closure (Z \ {f})) := by
    intro hsub
    have hf_mem : f ∈ M.closure (M.fundCircuit f C \ {f}) := hK.mem_closure_sdiff_singleton_of_mem
      (M.mem_fundCircuit f C)
    have hf_in_cl : f ∈ M.closure (Z \ {f}) :=
      M.closure_closure (Z \ {f}) ▸ M.closure_subset_closure hsub hf_mem
    have hnot : f ∉ M.closure (Z \ {f}) := by
      have hind : M.Indep (insert f (Z \ {f})) := by
        simpa [Set.insert_sdiff_singleton, hfZ] using hZ.indep
      exact ((hZ.indep.sdiff {f}).insert_indep_iff_of_notMem (by simp)).mp hind |>.2
    exact hnot hf_in_cl
  obtain ⟨e, ⟨heK, hef⟩, he_ncl⟩ := Set.not_subset.mp hnot_sub
  have heC : e ∈ C := by
    rcases M.fundCircuit_subset_insert f C heK with rfl | h
    · exact absurd rfl hef
    · exact h
  have heE : e ∈ M.E := hC.subset_ground heC
  have heZ : e ∉ Z := fun hz =>
    he_ncl (M.subset_closure (Z \ {f}) (by aesop_mat) ⟨hz, hef⟩)
  have hef' : e ≠ f := by simpa using hef
  have hC_swap : M.IsBase (insert f (C \ {e})) := by
    have hind : M.Indep (insert f C \ {e}) :=
      (hC.indep.mem_fundCircuit_iff hfcl hfC).mp heK
    have hbase := hC.exchange_isBase_of_indep' heC hfC hind
    rwa [← Set.insert_sdiff_singleton_comm hef'.symm] at hbase
  have hZ_swap : M.IsBase (insert e (Z \ {f})) := by
    have hind : M.Indep (insert e (Z \ {f})) :=
      ((hZ.indep.sdiff {f}).insert_indep_iff_of_notMem (by simp [heZ])).mpr ⟨heE, he_ncl⟩
    have hind' : M.Indep (insert e Z \ {f}) := by
      rwa [← Set.insert_sdiff_singleton_comm hef']
    have hbase := hZ.exchange_isBase_of_indep' hfZ heZ hind'
    rwa [← Set.insert_sdiff_singleton_comm hef'] at hbase
  exact ⟨e, ⟨heC, heZ⟩, hC_swap, hZ_swap⟩

end Exchange

variable {α G : Type} [AddCommGroup G]

/-- The Dyson transform carries a whole set of marked weights. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e6640f37c890d939323647e6fb02082cd5595a/proofs/opg-bases-of-many-weights.R1.H1.R1.H1.lean#L22-L72 (via LTS Wiki)
private lemma growth [Finite G] {S A B T : Set G} {U : Set G}
    (free : ∀ V : Set G, U ⊆ V → V ⊆ S → AddAction.stabilizer G V = ⊥)
    (hx : U ⊆ A) (hz : 0 ∈ B)
    (add : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ T) (sub : T ⊆ S) :
    A.ncard + B.ncard ≤ T.ncard + 1 := by
  induction h : B.ncard using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    have at' : A ⊆ T := fun a ha => by simpa using add a ha 0 hz
    by_cases full : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ A
    · have one : B ⊆ {0} := by
        intro b hb
        have inc : b +ᵥ A ⊆ A := by
          intro u hu
          obtain ⟨a,ha,rfl⟩ := mem_vadd_set.mp hu
          simpa [vadd_eq_add,add_comm] using full a ha b hb
        have eq : b +ᵥ A = A := by
          apply eq_of_subset_of_ncard_le inc
          change A.ncard ≤ ((fun a => b + a) '' A).ncard
          rw [ncard_image_of_injective A (fun _ _ e => add_left_cancel e)]
        have stab : b ∈ AddAction.stabilizer G A := AddAction.mem_stabilizer_iff.mpr eq
        rw [free A hx (at'.trans sub)] at stab
        exact AddSubgroup.mem_bot.mp stab
      have := ncard_le_ncard one
      rw [ncard_singleton] at this
      have := ncard_le_ncard at'
      omega
    push Not at full
    obtain ⟨e,he,b,hb,out⟩ := full
    let C := (fun y => e + y) '' B
    let D := {y ∈ B | e + y ∈ A}
    have small : D.ncard < n := by
      rw [← h]
      exact ncard_lt_ncard ⟨fun _ m => m.1,fun m => out (m hb).2⟩
    have hD : 0 ∈ D := ⟨hz,by simpa using he⟩
    have cl : ∀ u ∈ A ∪ C, ∀ v ∈ D, u + v ∈ T := by
      intro u hu v hv
      rcases hu with hu|⟨y,hy,rfl⟩
      · exact add _ hu _ hv.1
      · rw [add_right_comm]
        exact add _ hv.2 _ hy
    have l := ih _ small (A := A ∪ C) (B := D) (hx.trans subset_union_left) hD cl rfl
    have d : A ∩ C = (fun y => e + y) '' D := by
      ext z
      constructor
      · rintro ⟨m,y,hy,rfl⟩
        exact ⟨y,⟨hy,m⟩,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨hy.2,y,hy.1,rfl⟩
    have c := ncard_union_add_ncard_inter A C
    have inj : Function.Injective (fun y : G => e+y) := fun _ _ r => add_left_cancel r
    rw [d,ncard_image_of_injective D inj,show C.ncard = B.ncard from ncard_image_of_injective B inj] at c
    omega

variable [Finite α]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/proofs/opg-bases-of-many-weights.R1.H1.R1.H1.lean#L81-L107 (via LTS Wiki)
theorem changeWeight (M : Matroid α) (w : α → G) {e : α}
    {y g : G} (hy : y ∈ w e +ᵥ baseWeights (M ／ {e}) w)
    (hg : e ∈ M.closure (M.E ∩ {a | w a = g}))
    (he : M.Indep {e}) : y + (g - w e) ∈ baseWeights M w := by
  obtain ⟨z,⟨B,hB,rfl⟩,rfl⟩ := mem_vadd_set.mp hy
  obtain ⟨hD,hdis⟩ := he.contract_isBase_iff.mp hB
  rw [union_singleton] at hD
  have en : e ∉ B := disjoint_singleton_right.mp hdis
  have bad : e ∉ M.closure B := by
    intro h
    have hsub : B ⊆ insert e B := subset_insert _ _
    have hm : e ∈ M.closure B ∩ insert e B := ⟨h,mem_insert _ _⟩
    rw [hD.indep.closure_inter_eq_self_of_subset hsub] at hm
    exact en hm
  obtain ⟨f,hf,hout⟩ : ∃ f ∈ M.E ∩ {a | w a = g}, f ∉ M.closure B := by
    by_contra! none
    exact bad (M.closure_subset_closure_of_subset_closure (X := M.E ∩ {a | w a = g}) (fun a ha => none a ha) hg)
  have nf : f ∉ B := fun l => hout (M.subset_closure _ (hB.subset_ground.trans
    (by rw [contract_ground]; exact sdiff_subset)) l)
  have clear : insert e B \ {e} = B := by simp [en]
  have hb := hD.exchange_base_of_notMem_closure (mem_insert e B)
    (by rwa [clear] : f ∉ M.closure (insert e B \ {e})) hf.1
  rw [clear] at hb
  refine ⟨insert f B,hb,?_⟩
  rw [vadd_eq_add,finsum_mem_insert _ nf (toFinite _),show w f = g from hf.2]
  abel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ada8a518b9e2786254b1c47ada611bf512b2714e/proofs/opg-bases-of-many-weights.R1.H1.R1.H1.lean#L109-L126 (via LTS Wiki)
theorem loss (M : Matroid α) {e : α} (he : M.Indep {e}) (X : Set α) :
    ((M ／ {e}).eRk X).toNat + (if e ∈ M.closure (M.E ∩ X) then 1 else 0) =
    (M.eRk X).toNat := by
  have t := contract_rank_add_one M (indep_singleton.mp he)
    (X ∩ (M ／ {e}).E) inter_subset_right
  rw [eRk_inter_ground] at t
  have u : insert e (X ∩ (M ／ {e}).E) = insert e (M.E ∩ X) := by
    rw [contract_ground]
    ext a
    simp only [mem_insert_iff,mem_inter_iff,mem_sdiff,mem_singleton_iff]
    tauto
  rw [u] at t
  have fin : ∀ (N : Matroid α) (A : Set α), N.eRk A ≠ ⊤ := fun N A =>
    ne_top_of_le_ne_top (encard_ne_top_iff.mpr (Set.toFinite A)) (N.eRk_le_encard _)
  have tr := congrArg ENat.toNat t
  rw [ENat.toNat_add (fin _ _) (by simp),ENat.toNat_one] at tr
  have base : M.eRk (M.E ∩ X) = M.eRk X := by rw [inter_comm,eRk_inter_ground]
  by_cases h : e ∈ M.closure (M.E ∩ X)
  · rw [if_pos h,tr,← M.eRk_closure_eq (insert e _),M.closure_insert_eq_of_mem_closure h,
      M.eRk_closure_eq,base]
  rw [if_neg h,add_zero]
  rw [eRk_insert_eq_add_one (show e ∈ M.E \ M.closure (M.E ∩ X) from
    ⟨he.subset_ground (mem_singleton _),h⟩),base,
    ENat.toNat_add (fin _ _) (by simp),ENat.toNat_one] at tr
  omega

/-- Normalizing each weight fibre of the contraction removes
exactly one element per weight that spans the contracted point. -/
theorem contract_clean [Finite G] (M : Matroid α) (w : α → G) {e : α} (he : M.Indep {e})
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g})) :
    ∃ N : Matroid α, N.E ⊂ M.E ∧ (∀ g, N.Indep (N.E ∩ {a | w a = g})) ∧
      baseWeights N w = baseWeights (M ／ {e}) w ∧
      N.eRank.toNat + 1 = M.eRank.toNat ∧
      N.E.ncard + {g | e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard = M.E.ncard := by
  obtain ⟨R,hR,hj,hr,hQ,hw⟩ := independent_fibre_restriction (M ／ {e}) w
  let N := (M ／ {e}) ↾ R
  have hj' : ∀ g, N.Indep (N.E ∩ {a | w a = g}) := hj
  rw [contract_ground] at hR
  have sub : N.E ⊂ M.E := ⟨hR.trans sdiff_subset,fun incl =>
    (hR (incl (he.subset_ground (mem_singleton e)))).2 rfl⟩
  refine ⟨N,sub,hj',hw,?_,?_⟩
  · have c := contract_rank_add_one M (indep_singleton.mp he)
      (M ／ {e}).E Subset.rfl
    have ee := he.subset_ground (mem_singleton e)
    rw [eRk_ground,contract_ground,insert_sdiff_singleton,insert_eq_of_mem ee,eRk_ground] at c
    have ne : (M ／ {e}).eRank ≠ ⊤ := by
      obtain ⟨B,b⟩ := (M ／ {e}).exists_isBase
      rw [← b.encard_eq_eRank]
      exact encard_ne_top_iff.mpr (toFinite _)
    rw [show N.eRank = (M ／ {e}).eRank from hr,← c,ENat.toNat_add ne (by simp),ENat.toNat_one]
  let _ := Fintype.ofFinite G
  let C := {g | e ∈ M.closure (M.E ∩ {a | w a = g})}
  have step (g : G) :
      ((N.eRk {a | w a = g}).toNat : ℤ) + (if g ∈ C then 1 else 0) =
        ((M.eRk {a | w a = g}).toNat : ℤ) := by
    have m : N.eRk {a | w a = g} = (M ／ {e}).eRk {a | w a = g} := hQ {g}
    rw [m]
    have l := loss M he {a | w a = g}
    by_cases hc : g ∈ C
    · rw [if_pos hc]
      rw [if_pos (show e ∈ M.closure _ from hc)] at l
      exact_mod_cast l
    rw [if_neg hc]
    rw [if_neg (show e ∉ M.closure _ from hc)] at l
    exact_mod_cast l
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun g _ => step g)
  have a := rank_sum_eq_card_ground M w hi
  have b := rank_sum_eq_card_ground N w hj'
  rw [finsum_eq_sum_of_fintype] at a b
  rw [Finset.sum_add_distrib,a,b,Finset.sum_boole] at t
  have n : (Finset.univ.filter fun g => g ∈ C).card = C.ncard := by
    rw [← Set.ncard_coe_finset]
    simp
  rw [n] at t
  exact_mod_cast t

theorem star_eq (M : Matroid α) (w : α → G) {e : α} (he : M.Indep {e}) :
    w e +ᵥ baseWeights (M ／ {e}) w =
    {g | ∃ B, M.IsBase B ∧ e ∈ B ∧ g = ∑ᶠ b ∈ B, w b} := by
  ext y
  constructor
  · intro hy
    obtain ⟨z,⟨B,hB,rfl⟩,rfl⟩ := mem_vadd_set.mp hy
    obtain ⟨b,d⟩ := he.contract_isBase_iff.mp hB
    rw [union_singleton] at b
    exact ⟨insert e B,b,mem_insert _ _,(finsum_mem_insert _ (disjoint_singleton_right.mp d)
      (toFinite _)).symm⟩
  rintro ⟨B,b,eb,rfl⟩
  have q : (M ／ {e}).IsBase (B \ {e}) := he.contract_isBase_iff.mpr
    ⟨by rw [union_singleton,insert_sdiff_singleton,insert_eq_of_mem eb]; exact b,disjoint_sdiff_left⟩
  refine mem_vadd_set.mpr ⟨_,⟨_,q,rfl⟩,?_⟩
  rw [vadd_eq_add,← finsum_mem_insert _ (by simp : e ∉ B \ {e}) (toFinite _),
    insert_sdiff_singleton,insert_eq_of_mem eb]


/-- In rank at most one, independent fibres distinguish all
ground elements and every singleton is a basis. -/
theorem rank_two [Finite G] (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard) :
    2 ≤ M.eRank.toNat := by
  by_contra! small
  obtain ⟨B,b⟩ := M.exists_isBase
  have n : 0 < (baseWeights M w).ncard :=
    (ncard_pos (toFinite _)).mpr ⟨_,B,b,rfl⟩
  have mono {I : Set α} (i : M.Indep I) : I.ncard ≤ 1 := by
    obtain ⟨C,c,h⟩ := indep_iff.mp i
    have r : C.ncard = M.eRank.toNat := by rw [← c.encard_eq_eRank]; rfl
    exact (ncard_le_ncard h).trans (by omega)
  have fib (g : G) := ncard_le_one_iff_subsingleton.mp (mono (hi g))
  have inj : M.E.InjOn w := by
    intro x hx y hy eq
    exact fib (w y) (show x ∈ M.E ∩ {a | w a = w y} from ⟨hx,eq⟩) ⟨hy,rfl⟩
  have point (x : α) (hx : x ∈ M.E) : M.IsBase {x} := by
    obtain ⟨C,c,h⟩ := indep_iff.mp (hi (w x))
    have xc : x ∈ C := h ⟨hx,rfl⟩
    have eq : C = {x} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨xc,fun y hy => (ncard_le_one_iff_subsingleton.mp (mono c.indep)) hy xc⟩
    rwa [← eq]
  have inc : w '' M.E ⊆ baseWeights M w := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨{x},point x hx,by simp⟩
  have u := ncard_le_ncard inc
  rw [inj.ncard_image] at u
  obtain ⟨x,hx⟩ := (ncard_pos (toFinite M.E)).mp (by omega)
  have one : M.eRank.toNat = 1 := by rw [← (point x hx).encard_eq_eRank]; simp
  omega

-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e6640f37c890d939323647e6fb02082cd5595a/reductions/opg-bases-of-many-weights.R1.H1.R1.lean#L107-L118 (via LTS Wiki)
theorem direction [Finite G] {U : Set G} (hU : AddAction.stabilizer G U ≠ ⊥) :
    ∃ a : G, (addOrderOf a).Prime ∧ ∀ x ∈ U, x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ U := by
  let H := AddAction.stabilizer G U
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (fun h => hU ((H.eq_bot_iff_card).mpr h))
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' (G := H) p hdvd
  refine ⟨(a : G), by rwa [AddSubgroup.addOrderOf_coe, ha], fun x hx => vadd_set_subset_iff.mpr ?_⟩
  intro b hb
  have hperiod := AddAction.mem_stabilizer_iff.mp (AddSubgroup.zmultiples_le_of_mem a.property hb)
  rw [vadd_eq_add, add_comm, ← vadd_eq_add, ← hperiod]
  exact Set.vadd_mem_vadd_set hx

/-- Every basis through e has the same available prime direction.
The minimality assumption is used only on the cleaned contraction. -/
theorem star_period [Finite G] (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard)
    (small : ∀ N : Matroid α, N.E ⊂ M.E → (∃ t : G, t +ᵥ baseWeights N w ⊆ baseWeights M w) →
      (∀ g, N.Indep (N.E ∩ {a | w a = g})) →
      AddAction.stabilizer G (baseWeights N w) = ⊥ →
      N.E.ncard + 1 ≤ (baseWeights N w).ncard + N.eRank.toNat)
    (e : α) (h : e ∈ M.E) :
    ∃ a : G, (addOrderOf a).Prime ∧
      ∀ B, M.IsBase B → e ∈ B →
      (∑ᶠ b ∈ B, w b) +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ baseWeights M w := by
  have he : M.Indep {e} := (hi (w e)).subset (singleton_subset_iff.mpr ⟨h,rfl⟩)
  let A := w e +ᵥ baseWeights (M ／ {e}) w
  let S := baseWeights M w
  have sa : A ⊆ S := by
    unfold A
    rw [star_eq M w he]
    rintro z ⟨B,b,_,hz⟩
    exact ⟨B,b,hz⟩
  by_cases per : ∃ U : Set G, A ⊆ U ∧ U ⊆ S ∧ AddAction.stabilizer G U ≠ ⊥
  · obtain ⟨U,u,v,s⟩ := per
    obtain ⟨a,p,ha⟩ := direction s
    refine ⟨a,p,fun B b eb => (ha _ (u ?_)).trans v⟩
    unfold A
    rw [star_eq M w he]
    exact ⟨B,b,eb,rfl⟩
  have free : ∀ U : Set G, A ⊆ U → U ⊆ S → AddAction.stabilizer G U = ⊥ :=
    fun U u v => Classical.byContradiction fun s => per ⟨U,u,v,s⟩
  obtain ⟨N,sub,hj,hw,hr,hc⟩ := contract_clean M w he hi
  have fa := free A Subset.rfl sa
  have ns : AddAction.stabilizer G (baseWeights N w) = ⊥ := by
    apply eq_bot_iff.mpr
    intro t ht
    rw [← fa]
    apply AddAction.mem_stabilizer_iff.mpr
    unfold A
    rw [← hw,vadd_comm t,AddAction.mem_stabilizer_iff.mp ht]
  have l := small N sub ⟨w e,by rw [hw]; exact sa⟩ hj ns
  let C := {g | e ∈ M.closure (M.E ∩ {a | w a = g})}
  let D := (fun g => g - w e) '' C
  have z : 0 ∈ D := ⟨w e,M.subset_closure _ inter_subset_left ⟨h,rfl⟩,sub_self _⟩
  have u := growth free (Subset.rfl : A ⊆ A) z (T := S) (by
    rintro y hy _ ⟨g,hg,rfl⟩
    exact changeWeight M w hy hg he) Subset.rfl
  have d : D.ncard = C.ncard :=
    ncard_image_of_injective _ (fun _ _ eq => sub_left_inj.mp eq)
  have a : A.ncard = (baseWeights N w).ncard := by rw [hw]; exact ncard_vadd_set _ _
  rw [d,a] at u
  change _ + C.ncard = _ at hc
  unfold S at u
  omega

/-- In an aperiodic set no nonzero translation is available everywhere. -/
theorem missing {K : Type} [Finite K] [AddCommGroup K] {S : Set K}
    (hs : AddAction.stabilizer K S = ⊥) {a : K} (pa : (addOrderOf a).Prime) :
    ∃ y ∈ S, y + a ∉ S := by
  by_contra! h
  have e : a +ᵥ S = S := by
    refine eq_of_subset_of_ncard_le ?_ ?_
    · exact vadd_set_subset_iff.mpr (fun y hy => by simpa only [vadd_eq_add, add_comm] using h y hy)
    exact (ncard_vadd_set _ _).ge
  have m := AddAction.mem_stabilizer_iff.mpr e
  rw [hs,AddSubgroup.mem_bot] at m
  exact pa.ne_one (AddMonoid.addOrderOf_eq_one_iff.mpr m)

/-- Minimize the ground set, allowing only translates of subsets of
the original spectrum. This works with a fixed label function. -/
theorem minimal {K : Type} [AddCommGroup K] (M : Matroid α) (w : α → K)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (aper : AddAction.stabilizer K (baseWeights M w) = ⊥)
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard) :
    ∃ N : Matroid α, N.E ⊆ M.E ∧ (∃ t : K, t +ᵥ baseWeights N w ⊆ baseWeights M w) ∧
      (∀ g, N.Indep (N.E ∩ {a | w a = g})) ∧
      AddAction.stabilizer K (baseWeights N w) = ⊥ ∧
      (baseWeights N w).ncard + N.eRank.toNat ≤ N.E.ncard ∧
      ∀ L : Matroid α, L.E ⊂ N.E → (∃ t : K, t +ᵥ baseWeights L w ⊆ baseWeights N w) →
      (∀ g, L.Indep (L.E ∩ {a | w a = g})) →
      AddAction.stabilizer K (baseWeights L w) = ⊥ →
      L.E.ncard + 1 ≤ (baseWeights L w).ncard + L.eRank.toNat := by
  let P (n : ℕ) := ∃ N : Matroid α, N.E.ncard = n ∧ N.E ⊆ M.E ∧
    (∃ t : K, t +ᵥ baseWeights N w ⊆ baseWeights M w) ∧
    (∀ g, N.Indep (N.E ∩ {a | w a = g})) ∧
    AddAction.stabilizer K (baseWeights N w) = ⊥ ∧
    (baseWeights N w).ncard + N.eRank.toNat ≤ N.E.ncard
  have ex : ∃ n, P n := ⟨_,M,rfl,Subset.rfl,⟨0,by simp⟩,hi,aper,bad⟩
  obtain ⟨N,ne,sub,⟨t,ht⟩,i,a,b⟩ := Nat.find_spec ex
  refine ⟨N,sub,⟨t,ht⟩,i,a,b,?_⟩
  rintro L ss ⟨u,hu⟩ j s
  by_contra! h
  have le : (baseWeights L w).ncard + L.eRank.toNat ≤ L.E.ncard := by omega
  have inc : (t+u) +ᵥ baseWeights L w ⊆ baseWeights M w := by
    rw [← vadd_eq_add t u, vadd_assoc]
    exact (vadd_set_subset_vadd_set_iff.mpr hu).trans ht
  exact Nat.find_min ex (ne ▸ ncard_lt_ncard ss : L.E.ncard < Nat.find ex)
    ⟨_,rfl,ss.1.trans sub,⟨_,inc⟩,j,s,le⟩


/-- If the target inequality fails, every base B has another weight y
that can be obtained while retaining any one specified member of B.
The realizing base may depend on the member. -/
theorem common_gain [Finite G] {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard)
    {B : Set α} (b : M.IsBase B) :
    ∃ y ∈ baseWeights M w, y ≠ (∑ᶠ i ∈ B, w i) ∧
      ∀ e ∈ B, ∃ C, M.IsBase C ∧ e ∈ C ∧ y = ∑ᶠ i ∈ C, w i := by
  let _ := Fintype.ofFinite G
  let x := ∑ᶠ i ∈ B, w i
  let S := baseWeights M w
  have hx : x ∈ S := ⟨B,b,rfl⟩
  have rank : B.ncard = M.eRank.toNat := by rw [← b.encard_eq_eRank]; rfl
  have two := rank_two M w hi bad
  obtain ⟨e₀,h₀⟩ := (ncard_pos (toFinite B)).mp (by omega)
  let _ : Nonempty α := ⟨e₀⟩
  by_contra! none
  have omitOne (y : G) (hy : y ∈ S \ {x}) :
      ∃ e ∈ B, ∀ C, M.IsBase C → e ∈ C → y ≠ ∑ᶠ i ∈ C, w i := by
    exact none y hy.1 hy.2
  choose! f hf miss using omitOne
  let A := fun g : G => (M.E \ B) ∩ {a | w a = g}
  let D := fun g : G => (S \ {x}) ∩ {y | y-x + w (f y) = g}
  have count (g : G) : (A g).ncard ≤ (D g).ncard := by
    let F := M.E ∩ {a | w a = g}
    obtain ⟨C,c,fc,sub⟩ := (hi g).exists_isBase_subset_spanning
      (b.spanning_of_superset (show B ⊆ B ∪ F from subset_union_left)
        (union_subset b.subset_ground inter_subset_left)) subset_union_right
    have cmp : A g ⊆ C \ B := fun a h => ⟨fc ⟨h.1.1,h.2⟩,h.1.2⟩
    have sz : (C \ B).ncard = (B \ C).ncard :=
      congrArg ENat.toNat (c.encard_sdiff_comm b)
    let v := fun i => x + (g - w i)
    have pivot (i : α) (ib : i ∈ B \ C) :
        v i ∈ S \ {x} ∧ f (v i) = i := by
      obtain ⟨j,hj,_,swap⟩ := strong_base_exchange b c ib.1 ib.2
      have jg : w j = g := ((sub hj.1).resolve_left hj.2).2
      have ig : w i ≠ g := fun eq => ib.2 (fc ⟨b.subset_ground ib.1,eq⟩)
      have eq : v i = ∑ᶠ a ∈ insert j (B \ {i}), w a := by
        have sp : x = w i + ∑ᶠ a ∈ B \ {i}, w a := by
          rw [← finsum_mem_insert _ (by simp : i ∉ B \ {i}) (toFinite _),
            insert_sdiff_singleton,insert_eq_of_mem ib.1]
        have jn : j ∉ B \ {i} := fun h => hj.2 h.1
        unfold v
        rw [sp,finsum_mem_insert _ jn (toFinite _),jg]
        abel
      have yi : v i ∈ S \ {x} := by
        refine ⟨⟨_,swap,eq⟩,fun h => ig ?_⟩
        have m : x + (g-w i) = x := h
        exact (sub_eq_zero.mp (add_left_cancel (m.trans (add_zero _).symm))).symm
      refine ⟨yi,?_⟩
      by_contra h
      exact miss _ yi _ swap (Or.inr ⟨hf _ yi,h⟩) eq
    refine (ncard_le_ncard cmp).trans (sz.le.trans ?_)
    apply ncard_le_ncard_of_injOn v
    · intro i ib
      obtain ⟨m,t⟩ := pivot i ib
      refine ⟨m,show v i - x + w (f (v i)) = g from ?_⟩
      rw [t]
      unfold v
      abel
    · intro i ib j jb eq
      exact (pivot i ib).2.symm.trans ((congrArg f eq).trans (pivot j jb).2)
  have partition {Z : Type} [Finite Z] (T : Set Z) (l : Z → G) :
      T.ncard = ∑ g : G, (T ∩ {i | l i = g}).ncard := by
    let W := fun g : G => T ∩ {i | l i = g}
    have all : (⋃ g, W g) = T := by
      ext a
      simp [W]
    have dis : Pairwise (Function.onFun Disjoint W) :=
      fun i j h => disjoint_left.mpr fun a ai aj => h (ai.2.symm.trans aj.2)
    have card := ncard_iUnion_of_finite (s := W) (fun _ => toFinite _) dis
    rw [all,finsum_eq_sum_of_fintype] at card
    exact card
  have le : (M.E \ B).ncard ≤ (S \ {x}).ncard := by
    rw [partition (M.E \ B) w,partition (S \ {x}) (fun y => y-x + w (f y))]
    exact Finset.sum_le_sum fun g _ => count g
  have a := ncard_sdiff_add_ncard_of_subset b.subset_ground
  have d := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr hx)
  rw [ncard_singleton] at d
  change S.ncard + M.eRank.toNat ≤ M.E.ncard at bad
  omega

/-- A nonzero member of a subgroup of prime order generates it,
with no restriction on the ambient group. -/
theorem generate [Finite G] {a d : G} (p : (addOrderOf a).Prime) (ne : d ≠ 0)
    (m : d ∈ AddSubgroup.zmultiples a) :
    AddSubgroup.zmultiples d = AddSubgroup.zmultiples a := by
  have eq := ((Nat.dvd_prime p).mp (addOrderOf_dvd_of_mem_zmultiples m)).resolve_left
    (mt AddMonoid.addOrderOf_eq_one_iff.mp ne)
  exact AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem m)
    (by rw [Nat.card_zmultiples,Nat.card_zmultiples,eq])

theorem swap_sum (w : α → G) {B : Set α} {i j : α} (hi : i ∈ B) (hj : j ∉ B) :
    (∑ᶠ t ∈ insert j (B \ {i}), w t) = (∑ᶠ t ∈ B, w t) + (w j - w i) := by
  have sp : (∑ᶠ t ∈ B, w t) = w i + ∑ᶠ t ∈ B \ {i}, w t := by
    rw [← finsum_mem_insert _ (by simp : i ∉ B \ {i}) (toFinite _),
      insert_sdiff_singleton,insert_eq_of_mem hi]
  rw [sp,finsum_mem_insert _ (by simp [hj] : j ∉ B \ {i}) (toFinite _)]
  abel

/-- The fundamental circuit of e over a base in a different coset
is supported, apart from e, on one coset of labels. -/
theorem face_span {M : Matroid α} (w : α → G) {e : α} (he : e ∈ M.E)
    (H : AddSubgroup G) (x y : G)
    (line : ∀ B, M.IsBase B → e ∈ B → (∑ᶠ i ∈ B, w i) - x ∈ H)
    (hy : y ∈ baseWeights M w) (out : y - x ∉ H) :
    e ∈ M.closure (M.E ∩ {i | x + (w i - w e) - y ∈ H}) := by
  obtain ⟨Z,z,rfl⟩ := hy
  have ez : e ∉ Z := fun h => out (line Z z h)
  have sp : e ∈ M.closure Z := by rw [z.closure_eq]; exact he
  have cir := z.indep.fundCircuit_isCircuit sp ez
  refine M.closure_subset_closure (X := M.fundCircuit e Z \ {e}) ?_
    (cir.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit _ _))
  rintro f ⟨hf,nf⟩
  have n : f ≠ e := nf
  have fz : f ∈ Z := (mem_insert_iff.mp (M.fundCircuit_subset_insert e Z hf)).resolve_left n
  have b := z.exchange_isBase_of_indep' fz ez ((z.indep.mem_fundCircuit_iff sp ez).mp hf)
  rw [← Set.insert_sdiff_singleton_comm n.symm] at b
  have l := line _ b (mem_insert _ _)
  rw [swap_sum w fz ez] at l
  refine ⟨z.subset_ground fz, ?_⟩
  change x + (w f - w e) - (∑ᶠ t ∈ Z, w t) ∈ H
  rw [show x + (w f - w e) - (∑ᶠ t ∈ Z, w t) =
    -((∑ᶠ t ∈ Z, w t) + (w e - w f) - x) by abel]
  exact H.neg_mem l

omit [Finite α] in
/-- A basis of the restriction can replace the chosen basis of X
in any extension, independently of the complementary basis. -/
theorem face_join {M : Matroid α} {X I J C : Set α} (i : M.IsBasis I X)
    (j : M.IsBasis J X) (c : (M ／ J).IsBase C) : M.IsBase (I ∪ C) ∧ Disjoint C X := by
  obtain ⟨b,d⟩ := j.indep.contract_isBase_iff.mp c
  have cl (a : α) (ha : a ∈ C) : X ⊆ M.closure ((C ∪ J) \ {a}) := by
    apply j.subset_closure.trans
    apply M.closure_subset_closure
    intro f hf
    exact ⟨Or.inr hf,fun eq => disjoint_left.mp d ha (by rwa [← (show f = a from eq)])⟩
  have dx : Disjoint C X := disjoint_left.mpr fun a ha h =>
    b.indep.notMem_closure_sdiff_of_mem (Or.inl ha) (cl a ha h)
  refine ⟨?_,dx⟩
  have ic : M.Indep (I ∪ C) := by
    rw [i.indep.union_indep_iff_forall_notMem_closure_right
      (b.indep.subset (show C ⊆ C ∪ J from subset_union_left))]
    rintro a ⟨ha,_⟩ h
    apply b.indep.notMem_closure_sdiff_of_mem (Or.inl ha)
    refine M.closure_subset_closure_of_subset_closure ?_ h
    rintro t (ht | ⟨ht,nt⟩)
    · exact cl a ha (i.subset ht)
    exact M.subset_closure _ ((sdiff_subset).trans b.subset_ground) ⟨Or.inl ht,nt⟩
  apply ic.isBase_of_ground_subset_closure
  rw [← b.closure_eq]
  apply M.closure_subset_closure_of_subset_closure
  apply union_subset
  · exact subset_union_right.trans (M.subset_closure _ ic.subset_ground)
  exact (j.subset.trans i.subset_closure).trans (M.closure_subset_closure subset_union_left)

/-- The sum of the two minor spectra belongs to the section at y. -/
theorem face_add {M : Matroid α} (w : α → G) {e : α} (he : M.Indep {e})
    (H : AddSubgroup G) (x y : G)
    (line : ∀ B, M.IsBase B → e ∈ B → (∑ᶠ i ∈ B, w i) - x ∈ H)
    {X J : Set α} (hX : X ⊆ M.E) (ne : e ∉ X) (sp : e ∈ M.closure X)
    (labels : ∀ f ∈ X, x + (w f - w e) - y ∈ H) (j : M.IsBasis J X)
    {u v : G} (hu : u ∈ baseWeights (M ↾ X) w) (hv : v ∈ baseWeights (M ／ J) w) :
    u + v ∈ baseWeights M w ∧ u + v - y ∈ H := by
  obtain ⟨I,b,rfl⟩ := hu
  obtain ⟨C,c,rfl⟩ := hv
  have i := (isBase_restrict_iff hX).mp b
  obtain ⟨l,d⟩ := face_join i j c
  have sum := finsum_mem_union (f := w) (d.mono_right i.subset).symm (toFinite _) (toFinite _)
  rw [← sum]
  refine ⟨⟨_,l,rfl⟩,?_⟩
  have avoid {B} (base : M.IsBase B) (incl : I ⊆ B) : e ∉ B := by
    intro eb
    apply base.indep.notMem_closure_sdiff_of_mem eb
    rw [← i.closure_eq_closure] at sp
    refine M.closure_subset_closure ?_ sp
    exact fun a ha => ⟨incl ha,fun eq => ne ((show a = e from eq) ▸ i.subset ha)⟩
  have el := avoid l subset_union_left
  obtain ⟨Z,z,ez⟩ := he.exists_isBase_superset
  obtain ⟨f,hf,t,_⟩ := strong_base_exchange z l (ez (mem_singleton e)) el
  have fi : f ∈ I := by
    by_contra no
    apply avoid t _ (mem_insert e _)
    exact fun a ha => Or.inr ⟨Or.inl ha,fun eq => no ((show a = f from eq) ▸ ha)⟩
  have m := line _ t (mem_insert e _)
  rw [swap_sum w hf.1 el] at m
  rw [show (∑ᶠ a ∈ I ∪ C, w a) - y =
    ((∑ᶠ a ∈ I ∪ C, w a) + (w e - w f) - x) + (x + (w f - w e) - y) by abel]
  exact H.add_mem m (labels f (i.subset fi))

/-- Outside this label class, contracting J cannot cost more within
any single fibre than contracting e. -/
theorem face_lift {M : Matroid α} (w : α → G) {e : α} (he : M.Indep {e})
    (H : AddSubgroup G) (x y : G)
    (line : ∀ B, M.IsBase B → e ∈ B → (∑ᶠ i ∈ B, w i) - x ∈ H)
    {J : Set α} (j : M.Indep J) (labels : ∀ f ∈ J, x + (w f - w e) - y ∈ H)
    {g : G} (hg : x + (g - w e) - y ∉ H)
    {I : Set α} (i : (M ／ {e}).Indep I) (ig : ∀ f ∈ I, w f = g) :
    (M ／ J).Indep I := by
  obtain ⟨di,t⟩ := he.contract_indep_iff.mp i
  have dj : Disjoint I J := by
    refine disjoint_left.mpr fun a ha h => hg ?_
    rw [← ig a ha]
    exact labels a h
  obtain ⟨B,b,sub⟩ := t.exists_isBase_superset
  have ib : I ⊆ B := subset_union_left.trans sub
  have eb : e ∈ B := sub (Or.inr rfl)
  have cl (a : α) (ha : a ∈ I) : J ⊆ M.closure (B \ {a}) := by
    intro f hf
    by_contra no
    have ea : e ≠ a := fun eq => disjoint_singleton_right.mp di (eq ▸ ha)
    have ex := b.exchange_base_of_notMem_closure (ib ha) no (j.subset_ground hf)
    have ef : e ∈ insert f (B \ {a}) := Or.inr ⟨eb,ea⟩
    have nf : f ∉ B := fun h => no (M.subset_closure _
      (sdiff_subset.trans b.subset_ground) ⟨h,fun eq => disjoint_left.mp dj ha ((show f = a from eq) ▸ hf)⟩)
    have step := H.sub_mem (line _ ex ef) (line _ b eb)
    rw [swap_sum w (ib ha) nf, sub_sub_sub_cancel_right, add_sub_cancel_left, ig a ha] at step
    apply hg
    rw [show x + (g - w e) - y = (x + (w f - w e) - y) - (w f - g) by abel]
    exact H.sub_mem (labels f hf) step
  refine j.contract_indep_iff.mpr ⟨dj,?_⟩
  rw [union_comm,j.union_indep_iff_forall_notMem_closure_right (b.indep.subset ib)]
  rintro a ⟨ha,_⟩ h
  apply b.indep.notMem_closure_sdiff_of_mem (ib ha)
  refine M.closure_subset_closure_of_subset_closure (union_subset (cl a ha) ?_) h
  exact fun f hf => M.subset_closure _ (sdiff_subset.trans b.subset_ground) ⟨ib hf.1,hf.2⟩

omit [Finite α] [AddCommGroup G] in
theorem face_indep {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g})) {X : Set α} (hX : X ⊆ M.E) :
    ∀ g, (M ↾ X).Indep ((M ↾ X).E ∩ {a | w a = g}) :=
  fun g => restrict_indep_iff.mpr
    ⟨(hi g).subset (fun _ ha => ⟨hX ha.1,ha.2⟩), inter_subset_left⟩

/-- Count the ground set by fibres. Those in X are counted in the
restriction. Every other fibre contributes its rank in the cleaned
contraction, with a possible extra unit only if it spans e. -/
theorem face_count [Finite G] {M : Matroid α} (w : α → G) {e : α} (he : M.Indep {e})
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (H : AddSubgroup G) (x y : G)
    (line : ∀ B, M.IsBase B → e ∈ B → (∑ᶠ i ∈ B, w i) - x ∈ H)
    {X J : Set α} (hx : ∀ i, i ∈ X ↔ i ∈ M.E ∧ x + (w i - w e) - y ∈ H)
    (j : M.IsBasis J X) {N : Matroid α} (hn : ∀ g, N.Indep (N.E ∩ {a | w a = g}))
    (r : ∀ g, N.eRk {a | w a = g} = (M ／ J).eRk {a | w a = g}) :
    M.E.ncard ≤ X.ncard + N.E.ncard +
      {g | x + (g - w e) - y ∉ H ∧ e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard := by
  let D := {g | x + (g - w e) - y ∉ H ∧ e ∈ M.closure (M.E ∩ {a | w a = g})}
  let _ := Fintype.ofFinite G
  have step (g : G) : ((M.eRk {a | w a = g}).toNat : ℤ) ≤
      (((M ↾ X).eRk {a | w a = g}).toNat : ℤ) + ((N.eRk {a | w a = g}).toNat : ℤ)
        + (if g ∈ D then 1 else 0) := by
    let F := {a | w a = g}
    by_cases hg : x + (g - w e) - y ∈ H
    · have sub : F ∩ M.E ⊆ F ∩ X := fun a ha =>
        ⟨ha.1,(hx a).mpr ⟨ha.2, by rwa [show w a = g from ha.1]⟩⟩
      have eq : (M ↾ X).eRk F = M.eRk F := by
        rw [restrict_eRk_eq',← M.eRk_inter_ground F]
        exact le_antisymm (M.eRk_mono (inter_subset_inter_right _ j.subset_ground)) (M.eRk_mono sub)
      rw [show (M ↾ X).eRk {a | w a = g} = M.eRk {a | w a = g} from eq]
      split <;> omega
    obtain ⟨I,i⟩ := (M ／ {e}).exists_isBasis (F ∩ (M ／ {e}).E) inter_subset_right
    have li := face_lift w he H x y line j.indep
      (fun f h => ((hx f).mp (j.subset h)).2) hg i.indep (fun f h => (i.subset h).1)
    have le : (M ／ {e}).eRk F ≤ N.eRk F := by
      rw [show N.eRk F = (M ／ J).eRk F from r g,← (M ／ {e}).eRk_inter_ground F,
        ← i.encard_eq_eRk]
      exact li.encard_le_eRk_of_subset (i.subset.trans inter_subset_left)
    have l := ENat.toNat_le_toNat le (ne_top_of_le_ne_top
      (encard_ne_top_iff.mpr (Set.toFinite F)) (N.eRk_le_encard _))
    have d := loss M he F
    by_cases hc : e ∈ M.closure (M.E ∩ F)
    · rw [if_pos (show g ∈ D from ⟨hg,hc⟩)]
      rw [if_pos hc] at d
      unfold F at *
      omega
    rw [if_neg (show g ∉ D from fun h => hc h.2)]
    rw [if_neg hc] at d
    unfold F at *
    omega
  have t := Finset.sum_le_sum (s := Finset.univ) (fun g _ => step g)
  have m := rank_sum_eq_card_ground M w hi
  have a := rank_sum_eq_card_ground (M ↾ X) w (face_indep w hi j.subset_ground)
  have n := rank_sum_eq_card_ground N w hn
  rw [finsum_eq_sum_of_fintype] at m a n
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,m,a,n,Finset.sum_boole] at t
  have card : (Finset.univ.filter fun g => g ∈ D).card = D.ncard := by
    rw [← Set.ncard_coe_finset]
    simp
  rw [card,restrict_ground_eq] at t
  exact_mod_cast t

/-- A proper section of a prime cyclic coset has no nonempty periodic
subset. The same conclusion holds for every subset of the section. -/
theorem section_free [Finite G] {S U : Set G} {a y : G} (p : (addOrderOf a).Prime)
    (miss : y + a ∉ S) (nonempty : U.Nonempty)
    (sub : U ⊆ {z | z ∈ S ∧ z - y ∈ AddSubgroup.zmultiples a}) :
    AddAction.stabilizer G U = ⊥ := by
  by_contra per
  obtain ⟨d,pd,m⟩ := direction per
  obtain ⟨z,hz⟩ := nonempty
  let H := AddSubgroup.zmultiples a
  have zd : z + d ∈ U := vadd_set_subset_iff.mp (m z hz)
    (show d ∈ AddSubgroup.zmultiples d from ⟨1,one_zsmul _⟩)
  have diff := H.sub_mem (sub zd).2 (sub hz).2
  rw [sub_sub_sub_cancel_right,add_sub_cancel_left] at diff
  have nd : d ≠ 0 := fun h => pd.ne_one (AddMonoid.addOrderOf_eq_one_iff.mpr h)
  have ma : y + a - z ∈ AddSubgroup.zmultiples d := by
    rw [generate p nd diff,show y + a - z = a - (z - y) by abel]
    exact H.sub_mem (show a ∈ H from ⟨1,one_zsmul _⟩) (sub hz).2
  have hy : z + (y + a - z) ∈ U := vadd_set_subset_iff.mp (m z hz) ma
  rw [show z + (y + a - z) = y + a by abel] at hy
  exact miss (sub hy).1

/-- Translate one spectrum into the section, and the other to contain
zero. The marked growth estimate then has no periodic obstruction. -/
theorem section_growth [Finite G] {A B T : Set G}
    (free : ∀ U : Set G, U.Nonempty → U ⊆ T → AddAction.stabilizer G U = ⊥)
    (add : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ T) (ha : A.Nonempty) (hb : B.Nonempty) :
    A.ncard + B.ncard ≤ T.ncard + 1 := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have hm : b + a ∈ b +ᵥ A := vadd_mem_vadd_set ha
  have hz : (0 : G) ∈ (-b) +ᵥ B := mem_vadd_set.mpr ⟨_,hb,neg_add_cancel _⟩
  have h := growth (S := T) (T := T) (A := b +ᵥ A)
    (U := b +ᵥ A) (fun V u v => free V ⟨_,u hm⟩ v) Subset.rfl hz (by
      rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
      change b + i + (-b + j) ∈ T
      rw [show b + i + (-b + j) = i + j by abel]
      exact add _ hi _ hj) Subset.rfl
  rwa [ncard_vadd_set,ncard_vadd_set] at h

theorem section_factor [Finite G] {A B T : Set G}
    (free : ∀ U : Set G, U.Nonempty → U ⊆ T → AddAction.stabilizer G U = ⊥)
    (add : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ T) (ha : A.Nonempty) (hb : B.Nonempty) :
    AddAction.stabilizer G A = ⊥ ∧ ∃ t : G, t +ᵥ A ⊆ T := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  have sub : b +ᵥ A ⊆ T := vadd_set_subset_iff.mpr fun x hx => by
    rw [vadd_eq_add,add_comm]
    exact add x hx b hb
  refine ⟨eq_bot_iff.mpr ?_,b,sub⟩
  intro t ht
  have h := free _ ⟨_,vadd_mem_vadd_set ha⟩ sub
  rw [← h]
  apply AddAction.mem_stabilizer_iff.mpr
  rw [vadd_comm t,AddAction.mem_stabilizer_iff.mp ht]

theorem face_rank {M : Matroid α} {X J : Set α} (j : M.IsBasis J X) :
    (M ↾ X).eRank.toNat + (M ／ J).eRank.toNat = M.eRank.toNat := by
  obtain ⟨C,c⟩ := (M ／ J).exists_isBase
  obtain ⟨b,d⟩ := j.indep.contract_isBase_iff.mp c
  have a := (isBase_restrict_iff j.subset_ground).mpr j
  rw [← a.encard_eq_eRank,← c.encard_eq_eRank,← b.encard_eq_eRank,add_comm]
  exact (ncard_union_eq d).symm

/-- Distinct labels spanning e outside the selected class give
distinct weights outside the selected section. -/
theorem face_outside [Finite G] {M : Matroid α} (w : α → G) {e : α} (he : M.Indep {e})
    {x : G} (star : x ∈ w e +ᵥ baseWeights (M ／ {e}) w) (y : G) (H : AddSubgroup G) :
    {z | z ∈ baseWeights M w ∧ z - y ∈ H}.ncard +
      {g | x + (g - w e) - y ∉ H ∧ e ∈ M.closure (M.E ∩ {a | w a = g})}.ncard ≤
    (baseWeights M w).ncard := by
  let T := {z | z ∈ baseWeights M w ∧ z - y ∈ H}
  let D := {g | x + (g - w e) - y ∉ H ∧ e ∈ M.closure (M.E ∩ {a | w a = g})}
  let f : G → G := fun g => x + (g - w e)
  have inj : Function.Injective f := fun _ _ h => sub_left_inj.mp (add_left_cancel h)
  have d : Disjoint T (f '' D) := by
    rw [disjoint_left]
    rintro _ h ⟨g,hg,rfl⟩
    exact hg.1 h.2
  change T.ncard + D.ncard ≤ _
  rw [← ncard_image_of_injective D inj,← ncard_union_eq d]
  refine ncard_le_ncard (union_subset (fun _ h => h.1) ?_)
  rintro _ ⟨g,hg,rfl⟩
  exact changeWeight M w star hg.2 he

/-- A thin star forces every nonempty different section to contain
a periodic subset. The two smaller instances are the restriction to
one coset of labels and a cleaned complementary contraction. -/
theorem section_period [Finite G] {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard)
    (small : ∀ L : Matroid α, L.E ⊂ M.E → (∃ t : G, t +ᵥ baseWeights L w ⊆ baseWeights M w) →
      (∀ g, L.Indep (L.E ∩ {a | w a = g})) →
      AddAction.stabilizer G (baseWeights L w) = ⊥ →
      L.E.ncard + 1 ≤ (baseWeights L w).ncard + L.eRank.toNat)
    {e : α} (he : M.Indep {e}) {x : G} (star : x ∈ w e +ᵥ baseWeights (M ／ {e}) w)
    (H : AddSubgroup G) (line : ∀ B, M.IsBase B → e ∈ B → (∑ᶠ i ∈ B, w i) - x ∈ H)
    {y : G} (hy : y ∈ baseWeights M w) (out : y - x ∉ H) :
    ∃ U : Set G, U.Nonempty ∧ U ⊆ {z | z ∈ baseWeights M w ∧ z - y ∈ H} ∧
      AddAction.stabilizer G U ≠ ⊥ := by
  by_contra! free
  let X := M.E ∩ {i | x + (w i - w e) - y ∈ H}
  let T := {z | z ∈ baseWeights M w ∧ z - y ∈ H}
  have ee := he.subset_ground (mem_singleton e)
  have nx : e ∉ X := by
    intro m
    have h : x + (w e - w e) - y ∈ H := m.2
    rw [sub_self,add_zero] at h
    exact out (by rw [← neg_sub x y]; exact H.neg_mem h)
  have sp : e ∈ M.closure X := face_span w ee H x y line hy out
  have hX : X ⊆ M.E := inter_subset_left
  obtain ⟨J,j⟩ := M.exists_isBasis X hX
  obtain ⟨R,hR,i,r,q,l⟩ := independent_fibre_restriction (M ／ J) w
  let N := (M ／ J) ↾ R
  have nj : J.Nonempty := by
    by_contra empty
    rw [← j.closure_eq_closure,not_nonempty_iff_eq_empty.mp empty] at sp
    exact he.notMem_closure_sdiff_of_mem (mem_singleton e) (by simpa using sp)
  have sub : N.E ⊂ M.E := by
    rw [contract_ground] at hR
    obtain ⟨a,ha⟩ := nj
    exact ⟨hR.trans sdiff_subset,fun incl => (hR (incl (hX (j.subset ha)))).2 ha⟩
  have nw : baseWeights N w = baseWeights (M ／ J) w := l
  have add : ∀ a ∈ baseWeights (M ↾ X) w, ∀ b ∈ baseWeights N w, a + b ∈ T := by
    rw [nw]
    exact fun _ ha _ hb => face_add w he H x y line hX nx sp (fun _ h => h.2) j ha hb
  have nonempty (L : Matroid α) : (baseWeights L w).Nonempty := by
    obtain ⟨B,b⟩ := L.exists_isBase
    exact ⟨_,B,b,rfl⟩
  have one := nonempty (M ↾ X)
  have two := nonempty N
  obtain ⟨fa,a,sa⟩ := section_factor free add one two
  obtain ⟨fb,b,sb⟩ := section_factor free
    (fun v hv u hu => by rw [add_comm]; exact add u hu v hv) two one
  have ts : T ⊆ baseWeights M w := fun _ h => h.1
  have ma := small (M ↾ X) ⟨hX,fun h => nx (h ee)⟩ ⟨a,sa.trans ts⟩ (face_indep w hi hX) fa
  have ni : ∀ g, N.Indep (N.E ∩ {a | w a = g}) := i
  have mb := small N sub ⟨b,sb.trans ts⟩ ni fb
  have grow := section_growth free add one two
  have count := face_count w he hi H x y line (X := X) (fun _ => Iff.rfl) j ni (fun g => q {g})
  have outer := face_outside w he star y H
  have rank := face_rank j
  rw [restrict_ground_eq] at ma
  rw [show N.eRank = (M ／ J).eRank from r] at mb
  omega

/-- The sum of the ranks of a colouring changes by exactly the
number of colours spanning the point of contraction. No independence
of the colour classes is needed. -/
theorem rank_drop {K : Type} [Finite K] (M : Matroid α) (w : α → K) {e : α}
    (he : M.Indep {e}) :
    (∑ᶠ g, ((M ／ {e}).eRk {i | w i = g}).toNat) +
      {g | e ∈ M.closure (M.E ∩ {i | w i = g})}.ncard =
    ∑ᶠ g, (M.eRk {i | w i = g}).toNat := by
  let _ := Fintype.ofFinite K
  let C := {g | e ∈ M.closure (M.E ∩ {i | w i = g})}
  have t := Finset.sum_congr (s₁ := Finset.univ) rfl (fun g _ => loss M he {i | w i = g})
  rw [Finset.sum_add_distrib,Finset.sum_boole] at t
  have c : (Finset.univ.filter fun g => e ∈ M.closure (M.E ∩ {i | w i = g})).card = C.ncard := by
    rw [← Set.ncard_coe_finset]
    simp [C]
  rw [c] at t
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  exact t

omit [Finite α] in
/-- Each outside colour can be charged to a quotient colour spanning
e, with capacity the size of one coset. -/
theorem split_drop [Finite G] (H : AddSubgroup G) (C : Set G) (D : Set (G ⧸ H))
    (x : G) (hx : (x : G ⧸ H) ∈ D) (sub : ∀ g ∈ C, (g : G ⧸ H) ∈ D) :
    C.ncard + Nat.card H ≤ {g ∈ C | g - x ∈ H}.ncard + Nat.card H * D.ncard := by
  let I := {g ∈ C | g - x ∈ H}
  let O := D \ {(x : G ⧸ H)}
  let q : G → G ⧸ H := QuotientAddGroup.mk
  choose f hf using (show ∀ j : G ⧸ H, ∃ g : G, q g = j from QuotientAddGroup.mk_surjective)
  have le : (C \ I).ncard ≤ ((H : Set G) ×ˢ O).ncard := by
    refine ncard_le_ncard_of_injOn (fun g => (g - f (q g),q g)) ?_ ?_
    · rintro g ⟨hg,ng⟩
      refine ⟨QuotientAddGroup.eq_iff_sub_mem.mp (hf (q g)).symm,sub g hg,?_⟩
      exact fun eq => ng ⟨hg,QuotientAddGroup.eq_iff_sub_mem.mp eq⟩
    intro a _ b _ eq
    obtain ⟨u,v⟩ := Prod.mk.inj eq
    rw [v] at u
    exact sub_left_inj.mp u
  have d : O.ncard + 1 = D.ncard := ncard_sdiff_singleton_add_one hx
  have m := ncard_sdiff_add_ncard_of_subset (show I ⊆ C from fun _ h => h.1)
  rw [ncard_prod] at le
  change (C \ I).ncard ≤ Nat.card H * O.ncard at le
  change C.ncard + Nat.card H ≤ I.ncard + Nat.card H * D.ncard
  rw [← d,mul_add,mul_one]
  omega

/-- One contraction within the section through a chosen base. -/
theorem section_step [Finite G] {M : Matroid α} (w : α → G) (H : AddSubgroup G)
    {e : α} (he : M.Indep {e}) {x : G} (hx : x ∈ baseWeights (M ／ {e}) w)
    (free : ∀ U : Set G, U.Nonempty → U ⊆ {z | z ∈ baseWeights M w ∧ z - (w e + x) ∈ H} →
      AddAction.stabilizer G U = ⊥) :
    let T := {z | z ∈ baseWeights (M ／ {e}) w ∧ z - x ∈ H}
    let C := {g | e ∈ M.closure (M.E ∩ {i | w i = g}) ∧ g - w e ∈ H}
    (∀ U : Set G, U.Nonempty → U ⊆ T → AddAction.stabilizer G U = ⊥) ∧
      T.ncard + C.ncard ≤ {z | z ∈ baseWeights M w ∧ z - (w e + x) ∈ H}.ncard + 1 := by
  let T := {z | z ∈ baseWeights (M ／ {e}) w ∧ z - x ∈ H}
  let C := {g | e ∈ M.closure (M.E ∩ {i | w i = g}) ∧ g - w e ∈ H}
  have t : T.Nonempty := ⟨x,hx,by rw [sub_self]; exact H.zero_mem⟩
  have c : C.Nonempty := by
    refine ⟨w e,M.subset_closure _ inter_subset_left ⟨he.subset_ground (mem_singleton e),rfl⟩,?_⟩
    rw [sub_self]
    exact H.zero_mem
  have add : ∀ a ∈ T, ∀ b ∈ C, a + b ∈ {z | z ∈ baseWeights M w ∧ z - (w e + x) ∈ H} := by
    intro a ha b hb
    have m := changeWeight M w (y := w e + a) (vadd_mem_vadd_set ha.1) hb.1 he
    rw [show w e + a + (b - w e) = a + b by abel] at m
    refine ⟨m,?_⟩
    rw [show a + b - (w e + x) = (a - x) + (b - w e) by abel]
    exact H.add_mem ha.2 hb.2
  refine ⟨?_,section_growth free add t c⟩
  intro U n sub
  exact (section_factor free (fun a ha b hb => add a (sub ha) b hb) n c).1

/-- A local estimate for any subgroup. Write r for rank, R for the
sum of ranks of label classes, Q for the sum after grouping labels
modulo H. A nonempty section T without periodic subsets satisfies
R − r + 1 ≤ |T| + |H|(Q − r). -/
theorem section_bound [Finite G] (M : Matroid α) (w : α → G) (H : AddSubgroup G)
    (x : G) (hx : x ∈ baseWeights M w)
    (free : ∀ U : Set G, U.Nonempty → U ⊆ {z | z ∈ baseWeights M w ∧ z - x ∈ H} →
      AddAction.stabilizer G U = ⊥) :
    (∑ᶠ g, (M.eRk {i | w i = g}).toNat) + 1 + Nat.card H * M.eRank.toNat ≤
    {z | z ∈ baseWeights M w ∧ z - x ∈ H}.ncard + M.eRank.toNat +
      Nat.card H * (∑ᶠ k : G ⧸ H, (M.eRk {i | (w i : G ⧸ H) = k}).toNat) := by
  induction rg : M.eRank.toNat using Nat.strong_induction_on generalizing M x with
  | h n ih =>
    obtain ⟨B,b,rfl⟩ := hx
    have size : B.ncard = n := by rw [← b.encard_eq_eRank] at rg; exact rg
    rcases B.eq_empty_or_nonempty with empty | ⟨e,eb⟩
    · have zero : M.eRank = 0 := by rw [← b.encard_eq_eRank,empty,encard_empty]
      have z (Y : Set α) : M.eRk Y = 0 := le_zero_iff.mp ((M.eRk_le_eRank Y).trans zero.le)
      have pos := (ncard_pos (toFinite _)).mpr (show {z | z ∈ baseWeights M w ∧ z - (∑ᶠ i ∈ B, w i) ∈ H}.Nonempty
        from ⟨_,⟨B,b,rfl⟩,by rw [sub_self]; exact H.zero_mem⟩)
      rw [zero,ENat.toNat_zero] at rg
      simp_rw [z,ENat.toNat_zero]
      rw [finsum_zero,finsum_zero]
      simp [← rg]
      omega
    have he : M.Indep {e} := b.indep.subset (singleton_subset_iff.mpr eb)
    have c : (M ／ {e}).IsBase (B \ {e}) := he.contract_isBase_iff.mpr
      ⟨by rw [union_singleton,insert_sdiff_singleton,insert_eq_of_mem eb]; exact b,disjoint_sdiff_left⟩
    have r : (M ／ {e}).eRank.toNat + 1 = n := by
      rw [← c.encard_eq_eRank,← size]
      exact ncard_sdiff_singleton_add_one eb
    let y := ∑ᶠ i ∈ B \ {e}, w i
    have hy : y ∈ baseWeights (M ／ {e}) w := ⟨_,c,rfl⟩
    have sum : (∑ᶠ i ∈ B, w i) = w e + y := by
      unfold y
      rw [← finsum_mem_insert _ (by simp : e ∉ B \ {e}) (toFinite _),
        insert_sdiff_singleton,insert_eq_of_mem eb]
    rw [sum] at free ⊢
    obtain ⟨f,step⟩ := section_step w H he hy free
    have lower := ih _ (by omega : (M ／ {e}).eRank.toNat < n) (M ／ {e}) y hy f rfl
    let l : α → G ⧸ H := fun i => w i
    let C := {g | e ∈ M.closure (M.E ∩ {i | w i = g})}
    let D := {k | e ∈ M.closure (M.E ∩ {i | l i = k})}
    have dc : ∀ g ∈ C, (g : G ⧸ H) ∈ D := by
      intro g hg
      refine M.closure_subset_closure (Y := M.E ∩ {i | l i = (g : G ⧸ H)}) ?_ hg
      exact fun i hi => ⟨hi.1,congrArg (QuotientAddGroup.mk (s := H)) hi.2⟩
    have de : l e ∈ D := M.subset_closure _ inter_subset_left ⟨b.subset_ground eb,rfl⟩
    have drop := split_drop H C D (w e) de dc
    rw [← rank_drop M w he,← rank_drop M l he,mul_add,← r,mul_add,mul_one]
    unfold C D l at *
    simp only [mem_ofPred_eq] at drop
    omega

/-- If one prime direction accounts for sufficiently many full
cosets, the desired bound follows from a single incomplete one.
This is a necessary strict inequality for every prime direction
in the original counterexample, without any minimality assumption. -/
theorem capacity [Finite G] {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard)
    (a : G) (p : (addOrderOf a).Prime) :
    {x : G | x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ baseWeights M w}.ncard +
      addOrderOf a * M.eRank.toNat <
      addOrderOf a * (∑ᶠ k : G ⧸ AddSubgroup.zmultiples a,
        (M.eRk {i | (w i : G ⧸ AddSubgroup.zmultiples a) = k}).toNat) := by
  obtain ⟨z,hz,miss⟩ := missing aper p
  let H := AddSubgroup.zmultiples a
  let S := baseWeights M w
  let F := {x : G | x +ᵥ (H : Set G) ⊆ S}
  let T := {u | u ∈ S ∧ u - z ∈ H}
  have sub : F ⊆ S := by
    intro x h
    exact h (mem_vadd_set.mpr ⟨0,H.zero_mem,add_zero x⟩)
  have d : Disjoint F T := by
    refine disjoint_left.mpr fun u hu h => miss ?_
    have m : z+a-u ∈ H := by
      rw [show z+a-u = a-(u-z) by abel]
      exact H.sub_mem (show a ∈ H from ⟨1,one_zsmul _⟩) h.2
    exact hu (mem_vadd_set.mpr ⟨_,m,by rw [vadd_eq_add]; abel⟩)
  have upper := ncard_le_ncard (union_subset sub (show T ⊆ S from fun _ h => h.1))
  rw [ncard_union_eq d] at upper
  have lower := section_bound M w H z hz (fun _ h u => section_free p miss h u)
  have total : (∑ᶠ g, (M.eRk {i | w i = g}).toNat) = M.E.ncard := by
    have t := rank_sum_eq_card_ground M w hi
    let _ := Fintype.ofFinite G
    rw [finsum_eq_sum_of_fintype] at t ⊢
    exact_mod_cast t
  unfold F T S H at *
  rw [total,Nat.card_zmultiples] at lower
  omega

/-- The full cosets through x and y form a union of known size
contained in the set of all points on full cosets. -/
theorem pair_size [Finite G] {S : Set G} {a x y : G}
    (hx : x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S)
    (hy : y +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S)
    (dy : y-x ∉ AddSubgroup.zmultiples a) :
    let H := (AddSubgroup.zmultiples a : Set G)
    ((x +ᵥ H) ∪ (y +ᵥ H)).ncard = 2 * addOrderOf a ∧
    (x +ᵥ H) ∪ (y +ᵥ H) ⊆ {z : G | z +ᵥ H ⊆ S} := by
  let H := AddSubgroup.zmultiples a
  let L := fun v : G => v +ᵥ (H : Set G)
  have size (v : G) : (L v).ncard = addOrderOf a := by
    unfold L
    rw [ncard_vadd_set,← Nat.card_coe_set_eq]
    exact Nat.card_zmultiples a
  have diff {u v : G} (h : u ∈ L v) : u-v ∈ H := by
    obtain ⟨i,hi,rfl⟩ := mem_vadd_set.mp h
    rwa [vadd_eq_add,add_sub_cancel_left]
  have d : Disjoint (L x) (L y) := by
    refine disjoint_left.mpr fun u i j => dy ?_
    rw [show y-x = (u-x) - (u-y) by abel]
    exact H.sub_mem (diff i) (diff j)
  have sub {v : G} (h : L v ⊆ S) : L v ⊆ {z | L z ⊆ S} := by
    intro u i t j
    apply h
    have m : t-v ∈ H := by
      rw [show t-v = (t-u) + (u-v) by abel]
      exact H.add_mem (diff j) (diff i)
    exact mem_vadd_set.mpr ⟨_,m,by rw [vadd_eq_add]; abel⟩
  refine ⟨?_,union_subset (sub hx) (sub hy)⟩
  change (L x ∪ L y).ncard = _
  rw [ncard_union_eq d,size,size,two_mul]
/-- Each repeated prime direction in an aperiodic counterexample
has quotient rank sum at least rank plus three. -/
theorem quotient_rank [Finite G] {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard)
    {a x y : G} (p : (addOrderOf a).Prime)
    (hx : x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ baseWeights M w)
    (hy : y +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ baseWeights M w)
    (dy : y-x ∉ AddSubgroup.zmultiples a) :
    M.eRank.toNat + 3 ≤ ∑ᶠ k : G ⧸ AddSubgroup.zmultiples a,
      (M.eRk {i | (w i : G ⧸ AddSubgroup.zmultiples a) = k}).toNat := by
  obtain ⟨eq,sub⟩ := pair_size hx hy dy
  have lower := ncard_le_ncard sub
  rw [eq] at lower
  have cap := capacity w hi aper bad a p
  by_contra! h
  have h' := Nat.mul_le_mul_left (addOrderOf a) (Nat.le_of_lt_succ h)
  rw [mul_add,mul_comm _ 2] at h'
  omega

/-- At each ground element there is a common prime direction for
all bases through the element. From any one of them another such
base can be chosen in a different coset. -/
theorem thick_star [Finite G] {M : Matroid α} (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard)
    (small : ∀ L : Matroid α, L.E ⊂ M.E → (∃ t : G, t +ᵥ baseWeights L w ⊆ baseWeights M w) →
      (∀ g, L.Indep (L.E ∩ {a | w a = g})) →
      AddAction.stabilizer G (baseWeights L w) = ⊥ →
      L.E.ncard + 1 ≤ (baseWeights L w).ncard + L.eRank.toNat)
    (e : α) (h : e ∈ M.E) :
    ∃ a : G, (addOrderOf a).Prime ∧
      ∀ B, M.IsBase B → e ∈ B →
      (∑ᶠ i ∈ B, w i) +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ baseWeights M w ∧
        ∃ C, M.IsBase C ∧ e ∈ C ∧
          (∑ᶠ i ∈ C, w i) - (∑ᶠ i ∈ B, w i) ∉ AddSubgroup.zmultiples a := by
  obtain ⟨a,p,f⟩ := star_period M w hi bad small e h
  refine ⟨a,p,fun B b eb => ⟨f B b eb,?_⟩⟩
  by_contra! line
  let x := ∑ᶠ i ∈ B, w i
  let H := AddSubgroup.zmultiples a
  have he : M.Indep {e} := (hi (w e)).subset (singleton_subset_iff.mpr ⟨h,rfl⟩)
  have star : x ∈ w e +ᵥ baseWeights (M ／ {e}) w := by
    rw [star_eq M w he]
    exact ⟨_,b,eb,rfl⟩
  obtain ⟨y,hy,miss⟩ := missing aper p
  have out : y - x ∉ H := by
    intro m
    have n := H.add_mem m (show a ∈ H from ⟨1,one_zsmul _⟩)
    exact miss (f B b eb (mem_vadd_set.mpr ⟨_,n,by change x + (y - x + a) = y + a; abel⟩))
  obtain ⟨U,u,sub,per⟩ := section_period w hi bad small he star H line hy out
  exact per (section_free p miss u sub)

/-- Two distinct prime subgroups with excess rank at least three
are necessary in the given matroid, even before minimization. -/
theorem two_quotients [Finite G] (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard) :
    let S := baseWeights M w
    let F := fun a : G => {z : G | z +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S}
    let Q := fun a : G => ∑ᶠ k : G ⧸ AddSubgroup.zmultiples a,
      (M.eRk {i | (w i : G ⧸ AddSubgroup.zmultiples a) = k}).toNat
    ∃ a b : G, (addOrderOf a).Prime ∧ (addOrderOf b).Prime ∧
      a ∉ AddSubgroup.zmultiples b ∧
      2 * addOrderOf a ≤ (F a).ncard ∧ 2 * addOrderOf b ≤ (F b).ncard ∧
      M.eRank.toNat + 3 ≤ Q a ∧ M.eRank.toNat + 3 ≤ Q b := by
  obtain ⟨N,_,⟨t,tr⟩,ni,ns,nb,small⟩ := minimal M w hi aper bad
  have rank := rank_two N w ni nb
  let S := baseWeights M w
  let F : G → Set G := fun a : G => {z : G | z +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S}
  let Q := fun a : G => ∑ᶠ k : G ⧸ AddSubgroup.zmultiples a,
      (M.eRk {i | (w i : G ⧸ AddSubgroup.zmultiples a) = k}).toNat
  have through (x : G) (hx : x ∈ baseWeights N w) :
      ∃ a : G, (addOrderOf a).Prime ∧
        x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ baseWeights N w ∧
        2 * addOrderOf a ≤ (F a).ncard ∧ M.eRank.toNat + 3 ≤ Q a := by
    obtain ⟨B,b,rfl⟩ := hx
    have card : B.ncard = N.eRank.toNat := by rw [← b.encard_eq_eRank]; rfl
    obtain ⟨e,eb⟩ := (ncard_pos (toFinite B)).mp (by omega)
    obtain ⟨a,p,f⟩ := thick_star w ni ns nb small e (b.subset_ground eb)
    obtain ⟨m,C,c,ec,d⟩ := f B b eb
    have lift {z : G} {L : Set G} (h : z +ᵥ L ⊆ baseWeights N w) :
        (t+z) +ᵥ L ⊆ S := by
      rw [← vadd_eq_add t z,vadd_assoc]
      exact (vadd_set_subset_vadd_set_iff.mpr h).trans tr
    have nd : (t + ∑ᶠ i ∈ C, w i) - (t + ∑ᶠ i ∈ B, w i) ∉ AddSubgroup.zmultiples a := by
      rwa [add_sub_add_left_eq_sub]
    have l := lift (f C c ec).1
    obtain ⟨eq,sub⟩ := pair_size (lift m) l nd
    refine ⟨a,p,m,?_,quotient_rank w hi aper bad p (lift m) l nd⟩
    exact eq.ge.trans (ncard_le_ncard sub)
  obtain ⟨B,b⟩ := N.exists_isBase
  obtain ⟨a,pa,_,fa,qa⟩ := through _ ⟨B,b,rfl⟩
  obtain ⟨u,hu,out⟩ := missing ns pa
  obtain ⟨c,pc,l,fc,qc⟩ := through u hu
  exact ⟨a,c,pa,pc,fun m => out (vadd_set_subset_iff.mp l m),fa,fc,qa,qc⟩

/-- A rank-only sufficient condition. There need be no restriction
on the quotient rank sum in one exceptional prime subgroup. -/
theorem rank_test [Finite G] (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {i | w i = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (limit :
      let Q := fun a : G => ∑ᶠ k : G ⧸ AddSubgroup.zmultiples a,
        (M.eRk {i | (w i : G ⧸ AddSubgroup.zmultiples a) = k}).toNat
      ∀ a b : G, (addOrderOf a).Prime → (addOrderOf b).Prime →
        a ∉ AddSubgroup.zmultiples b →
        Q a ≤ M.eRank.toNat + 2 ∨ Q b ≤ M.eRank.toNat + 2) :
    M.E.ncard + 1 ≤ (baseWeights M w).ncard + M.eRank.toNat := by
  by_contra! no
  obtain ⟨a,b,p,q,d,_,_,u,v⟩ := two_quotients M w hi aper (by omega)
  rcases limit a b p q d with h | h <;> omega

/-- If the two exhibited cosets do not exhaust all full cosets
then a third one is disjoint from both. -/
theorem third_coset [Finite G] {S : Set G} {a x y : G}
    (hx : x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S)
    (hy : y +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S)
    (dy : y-x ∉ AddSubgroup.zmultiples a) :
    let H := (AddSubgroup.zmultiples a : Set G)
    let F := {u : G | u +ᵥ H ⊆ S}
    F = (x +ᵥ H) ∪ (y +ᵥ H) ∨ 3 * addOrderOf a ≤ F.ncard := by
  let H := (AddSubgroup.zmultiples a : Set G)
  let F := {u : G | u +ᵥ H ⊆ S}
  let P := (x +ᵥ H) ∪ (y +ᵥ H)
  obtain ⟨c,s⟩ := pair_size hx hy dy
  by_cases h : F ⊆ P
  · exact Or.inl (h.antisymm s)
  obtain ⟨z,hz,out⟩ := not_subset.mp h
  have sep {v : G} (n : z ∉ v +ᵥ H) : Disjoint (v +ᵥ H) (z +ᵥ H) := by
    apply disjoint_left.mpr
    intro u i j
    obtain ⟨b,hb,rfl⟩ := mem_vadd_set.mp i
    obtain ⟨k,hk,eq⟩ := mem_vadd_set.mp j
    rw [vadd_eq_add,vadd_eq_add] at eq
    have m : z-v ∈ H := by
      rw [show z-v = b-k by rw [show z = v+b-k from (sub_eq_iff_eq_add.mpr eq.symm).symm]; abel]
      exact (AddSubgroup.zmultiples a).sub_mem hb hk
    exact n (mem_vadd_set.mpr ⟨_,m,by rw [vadd_eq_add]; abel⟩)
  have d : Disjoint P (z +ᵥ H) :=
    disjoint_union_left.mpr ⟨sep (fun e => out (Or.inl e)),sep (fun e => out (Or.inr e))⟩
  have dz : z-x ∉ AddSubgroup.zmultiples a :=
    fun m => out (Or.inl (mem_vadd_set.mpr ⟨_,m,by rw [vadd_eq_add]; abel⟩))
  have sub : z +ᵥ H ⊆ F := subset_union_right.trans (pair_size hx hz dz).2
  have le := ncard_le_ncard (union_subset s sub)
  have card : H.ncard = addOrderOf a := (Nat.card_coe_set_eq H).symm.trans (Nat.card_zmultiples a)
  rw [ncard_union_eq d,c,ncard_vadd_set,card] at le
  right
  change 2 * addOrderOf a + addOrderOf a ≤ F.ncard at le
  change 3 * addOrderOf a ≤ F.ncard
  omega

/-- A distinguished element whose bases use both of the only
two full cosets in one prime direction. A is the set of sums through
a point, F is the union of the full cosets, Q is the quotient rank sum. -/
def H1 : Prop :=
  ∀ {α G : Type} [Finite α] [AddCommGroup G] [Finite G] (M : Matroid α) (w : α → G),
    let S := baseWeights M w
    let A := fun e : α => {x | ∃ B, M.IsBase B ∧ e ∈ B ∧ x = ∑ᶠ i ∈ B, w i}
    let F := fun a : G => {z : G | z +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S}
    let Q := fun a : G => ∑ᶠ k : G ⧸ AddSubgroup.zmultiples a,
      (M.eRk {i | (w i : G ⧸ AddSubgroup.zmultiples a) = k}).toNat
    ¬ IsAddCyclic G → (∀ g, M.Indep (M.E ∩ {i | w i = g})) →
    AddAction.stabilizer G S = ⊥ → 2 ≤ M.eRank.toNat →
    M.eRank.toNat + 5 ≤ M.E.ncard →
    (∀ B, M.IsBase B → ∃ y ∈ S, y ≠ (∑ᶠ i ∈ B, w i) ∧ ∀ e ∈ B, y ∈ A e) →
    (∀ a : G, (addOrderOf a).Prime →
      (F a).ncard + addOrderOf a * M.eRank.toNat < addOrderOf a * Q a) →
    (∃ a b : G, (addOrderOf a).Prime ∧ (addOrderOf b).Prime ∧
      a ∉ AddSubgroup.zmultiples b ∧
      2 * addOrderOf a ≤ (F a).ncard ∧ 2 * addOrderOf b ≤ (F b).ncard ∧
      M.eRank.toNat + 3 ≤ Q a ∧ M.eRank.toNat + 3 ≤ Q b) →
    (∀ e ∈ M.E, ∃ a : G, (addOrderOf a).Prime ∧ A e ⊆ F a ∧
      ∃ x ∈ A e, ∃ y ∈ A e, y-x ∉ AddSubgroup.zmultiples a) →
    (∃ e ∈ M.E, ∃ a : G, (addOrderOf a).Prime ∧ A e ⊆ F a ∧
      ∃ x ∈ A e, ∃ y ∈ A e, y-x ∉ AddSubgroup.zmultiples a ∧
        F a = (x +ᵥ (AddSubgroup.zmultiples a : Set G)) ∪
              (y +ᵥ (AddSubgroup.zmultiples a : Set G))) →
    M.E.ncard + 1 ≤ S.ncard + M.eRank.toNat

/-- Each element has a prime direction with three or more full
cosets and quotient rank sum at least four above the rank. -/
def H2 : Prop :=
  ∀ {α G : Type} [Finite α] [AddCommGroup G] [Finite G] (M : Matroid α) (w : α → G),
    let S := baseWeights M w
    let A := fun e : α => {x | ∃ B, M.IsBase B ∧ e ∈ B ∧ x = ∑ᶠ i ∈ B, w i}
    let F := fun a : G => {z : G | z +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S}
    let Q := fun a : G => ∑ᶠ k : G ⧸ AddSubgroup.zmultiples a,
      (M.eRk {i | (w i : G ⧸ AddSubgroup.zmultiples a) = k}).toNat
    ¬ IsAddCyclic G → (∀ g, M.Indep (M.E ∩ {i | w i = g})) →
    AddAction.stabilizer G S = ⊥ → 2 ≤ M.eRank.toNat →
    M.eRank.toNat + 5 ≤ M.E.ncard →
    (∀ B, M.IsBase B → ∃ y ∈ S, y ≠ (∑ᶠ i ∈ B, w i) ∧ ∀ e ∈ B, y ∈ A e) →
    (∀ a : G, (addOrderOf a).Prime →
      (F a).ncard + addOrderOf a * M.eRank.toNat < addOrderOf a * Q a) →
    (∃ a b : G, (addOrderOf a).Prime ∧ (addOrderOf b).Prime ∧
      a ∉ AddSubgroup.zmultiples b ∧
      2 * addOrderOf a ≤ (F a).ncard ∧ 2 * addOrderOf b ≤ (F b).ncard ∧
      M.eRank.toNat + 3 ≤ Q a ∧ M.eRank.toNat + 3 ≤ Q b) →
    (∀ e ∈ M.E, ∃ a : G, (addOrderOf a).Prime ∧ A e ⊆ F a ∧
      3 * addOrderOf a ≤ (F a).ncard ∧ M.eRank.toNat + 4 ≤ Q a ∧
      ∃ x ∈ A e, ∃ y ∈ A e, y-x ∉ AddSubgroup.zmultiples a) →
    M.E.ncard + 1 ≤ S.ncard + M.eRank.toNat

theorem split_estimate [Finite G] (h₁ : H1) (h₂ : H2) (M₀ : Matroid α) (w : α → G)
    (nc : ¬ IsAddCyclic G) (i : ∀ g, M₀.Indep (M₀.E ∩ {a | w a = g}))
    (s : AddAction.stabilizer G (baseWeights M₀ w) = ⊥) :
    M₀.E.ncard + 1 ≤ (baseWeights M₀ w).ncard + M₀.eRank.toNat := by
  by_contra! no
  obtain ⟨M,_,_,hi,aper,bad,small⟩ := minimal M₀ w i s (by omega)
  let S := baseWeights M w
  let A := fun e : α => {x | ∃ B, M.IsBase B ∧ e ∈ B ∧ x = ∑ᶠ i ∈ B, w i}
  let F := fun a : G => {z : G | z +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S}
  let Q := fun a : G => ∑ᶠ k : G ⧸ AddSubgroup.zmultiples a,
      (M.eRk {i | (w i : G ⧸ AddSubgroup.zmultiples a) = k}).toNat
  have rank := rank_two M w hi bad
  have dir := two_quotients M w hi aper bad
  have big : M.eRank.toNat + 5 ≤ M.E.ncard := by
    obtain ⟨a,_,p,_,_,size,_⟩ := dir
    obtain ⟨z,hz,out⟩ := missing aper p
    have proper : F a ⊂ S := by
      constructor
      · intro y h
        exact h (mem_vadd_set.mpr ⟨0,(AddSubgroup.zmultiples a).zero_mem,add_zero y⟩)
      intro h
      exact out (vadd_set_subset_iff.mp (h hz)
        (show a ∈ AddSubgroup.zmultiples a from ⟨1,one_zsmul _⟩))
    have le := ncard_lt_ncard proper
    have two := p.two_le
    change 2 * addOrderOf a ≤ (F a).ncard at size
    change S.ncard + M.eRank.toNat ≤ M.E.ncard at bad
    omega
  have thick : ∀ e ∈ M.E, ∃ a : G, (addOrderOf a).Prime ∧ A e ⊆ F a ∧
      ∃ x ∈ A e, ∃ y ∈ A e, y-x ∉ AddSubgroup.zmultiples a := by
    intro e he
    have ind := (hi (w e)).subset (singleton_subset_iff.mpr ⟨he,rfl⟩)
    obtain ⟨B,b,eb⟩ := ind.exists_isBase_superset
    obtain ⟨a,p,f⟩ := thick_star w hi aper bad small e he
    have mem := eb (mem_singleton e)
    obtain ⟨C,c,ec,d⟩ := (f B b mem).2
    refine ⟨a,p,?_,_,⟨_,b,mem,rfl⟩,_,⟨_,c,ec,rfl⟩,d⟩
    rintro _ ⟨Z,z,ez,rfl⟩
    exact (f Z z ez).1
  have gains : ∀ B, M.IsBase B → ∃ y ∈ S, y ≠ (∑ᶠ i ∈ B, w i) ∧ ∀ e ∈ B, y ∈ A e :=
    fun _ b => common_gain w hi bad b
  have cap := capacity w hi aper bad
  by_cases narrow : ∃ e ∈ M.E, ∃ a : G, (addOrderOf a).Prime ∧ A e ⊆ F a ∧
      ∃ x ∈ A e, ∃ y ∈ A e, y-x ∉ AddSubgroup.zmultiples a ∧
        F a = (x +ᵥ (AddSubgroup.zmultiples a : Set G)) ∪
              (y +ᵥ (AddSubgroup.zmultiples a : Set G))
  · have le := h₁ M w nc hi aper rank big gains cap dir thick narrow
    omega
  have wide : ∀ e ∈ M.E, ∃ a : G, (addOrderOf a).Prime ∧ A e ⊆ F a ∧
      3 * addOrderOf a ≤ (F a).ncard ∧ M.eRank.toNat + 4 ≤ Q a ∧
      ∃ x ∈ A e, ∃ y ∈ A e, y-x ∉ AddSubgroup.zmultiples a := by
    intro e he
    obtain ⟨a,p,h,x,hx,y,hy,d⟩ := thick e he
    have many : 3 * addOrderOf a ≤ (F a).ncard :=
      (third_coset (S := S) (a := a) (x := x) (y := y) (h hx) (h hy) d).resolve_left
        (fun eq => narrow ⟨e,he,a,p,h,x,hx,y,hy,d,eq⟩)
    refine ⟨a,p,h,many,?_,x,hx,y,hy,d⟩
    have k : (F a).ncard + addOrderOf a * M.eRank.toNat < addOrderOf a * Q a := cap a p
    by_contra! l
    have u := Nat.mul_le_mul_left (addOrderOf a) (Nat.le_of_lt_succ l)
    rw [mul_add,mul_comm _ 3] at u
    omega
  have le := h₂ M w nc hi aper rank big gains cap dir wide
  omega

theorem main : H1 → H2 → OMA.R_opg_bases_of_many_weights_R1_H2_R2.H2 := by
  intro h₁ h₂ α G _ _ _ M w nc hi aper _ _ _
  have le := split_estimate h₁ h₂ M w nc hi aper
  omega

end OMA.R_opg_bases_of_many_weights_R1_H2_R2_H2_R2
