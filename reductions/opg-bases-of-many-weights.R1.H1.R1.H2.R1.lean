import OMAReductions.R_opg_bases_of_many_weights_R1_H1_R1

-- Reduction opg-bases-of-many-weights.R1.H1.R1.H2.R1 of step opg-bases-of-many-weights.R1.H1.R1.H2
-- Credit: @GTXFerrari

namespace OMA.R_opg_bases_of_many_weights_R1_H1_R1_H2_R1
open Set Matroid Pointwise OMA.S_opg_bases_of_many_weights
open scoped Classical

/-!
# Prime directions of entire families of matroid bases

Source https://www.openproblemgarden.org/op/bases_of_many_weights

We minimize ground set size in the aperiodic problem before studying a prime
cover. After contracting a nonloop, remove redundant copies within
each weight fibre. Either the contraction already has a period, or
the failure of growth provides a periodic set containing all basis
weights using the given element. This makes the direction depend on
an element of the matroid and works for all associated sums.

The restriction lemmas come from the first reduction. The growth
argument adapts @zebramaster's local proof. The contraction rank
identity is due to @ddanila. The coset lemmas are from @para1lel.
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

/-- Two disjoint bases have a complementary pair of mixed bases
preserving their total weight. Each of the new bases meets both old ones. -/
theorem mixed_exchange {M : Matroid α} (w : α → G)
    {B C : Set α} (b : M.IsBase B) (c : M.IsBase C) (d : Disjoint B C)
    (r : 2 ≤ M.eRank.toNat) :
    ∃ X Y, M.IsBase X ∧ M.IsBase Y ∧
      ((X ∩ B).Nonempty ∧ (X ∩ C).Nonempty) ∧
      ((Y ∩ B).Nonempty ∧ (Y ∩ C).Nonempty) ∧
      (∑ᶠ i ∈ B, w i) + (∑ᶠ i ∈ C, w i) = (∑ᶠ i ∈ X, w i) + (∑ᶠ i ∈ Y, w i) := by
  have two {Z} (z : M.IsBase Z) : 2 ≤ Z.ncard := by
    rw [← z.encard_eq_eRank] at r
    exact r
  have other {Z} (z : M.IsBase Z) (f : α) : (Z \ {f}).Nonempty := by
    have t := two z
    obtain ⟨a,ha,na⟩ := not_subset.mp (show ¬Z ⊆ {f} from fun h => by
      have := ncard_le_ncard h
      rw [ncard_singleton] at this
      omega)
    exact ⟨a,ha,na⟩
  obtain ⟨e,eb⟩ := (ncard_pos (toFinite B)).mp (by have := two b; omega)
  have ec : e ∉ C := disjoint_left.mp d eb
  obtain ⟨f,⟨fc,fb⟩,u,v⟩ := strong_base_exchange b c eb ec
  obtain ⟨i,ib,ne⟩ := other b e
  obtain ⟨j,jc,nf⟩ := other c f
  refine ⟨_,_,v,u,⟨⟨i,Or.inr ⟨ib,ne⟩,ib⟩,⟨f,mem_insert _ _,fc⟩⟩,
    ⟨⟨e,mem_insert _ _,eb⟩,⟨j,Or.inr ⟨jc,nf⟩,jc⟩⟩,?_⟩
  have split {Z : Set α} {x : α} (h : x ∈ Z) :
      ∑ᶠ a ∈ Z, w a = w x + ∑ᶠ a ∈ Z \ {x}, w a := by
    rw [← finsum_mem_insert _ (by simp : x ∉ Z \ {x}) (toFinite _),
      insert_sdiff_singleton,insert_eq_of_mem h]
  rw [split eb,split fc,finsum_mem_insert _ (by simp [fb] : f ∉ B \ {e}) (toFinite _),
    finsum_mem_insert _ (by simp [ec] : e ∉ C \ {f}) (toFinite _)]
  abel

/-- If two weights have disjoint sets of directions, then *any* bases
representing them are disjoint. Their sum occurs as a sum of two weights
which each have a direction in common with both of the original ones. -/
theorem cross_sum {M : Matroid α} {w : α → G} {K : Type} (D : G → Set K)
    (stars : ∀ e ∈ M.E, ∃ p, ∀ B, M.IsBase B → e ∈ B → p ∈ D (∑ᶠ i ∈ B, w i))
    (r : 2 ≤ M.eRank.toNat)
    {x y : G} (hx : x ∈ baseWeights M w) (hy : y ∈ baseWeights M w)
    (apart : Disjoint (D x) (D y)) :
    2 * M.eRank.toNat ≤ M.E.ncard ∧
    ∃ u ∈ baseWeights M w, ∃ v ∈ baseWeights M w, x + y = u + v ∧
      ((D u ∩ D x).Nonempty ∧ (D u ∩ D y).Nonempty) ∧
      ((D v ∩ D x).Nonempty ∧ (D v ∩ D y).Nonempty) := by
  obtain ⟨B,b,rfl⟩ := hx
  obtain ⟨C,c,rfl⟩ := hy
  have meet {X Y} (h : M.IsBase X) (k : M.IsBase Y) (m : (X ∩ Y).Nonempty) :
      (D (∑ᶠ i ∈ X, w i) ∩ D (∑ᶠ i ∈ Y, w i)).Nonempty := by
    obtain ⟨e,i,j⟩ := m
    obtain ⟨p,t⟩ := stars e (h.subset_ground i)
    exact ⟨p,t _ h i,t _ k j⟩
  have d : Disjoint B C := by
    refine disjoint_left.mpr fun e i j => ?_
    obtain ⟨p,g,h⟩ := meet b c ⟨e,i,j⟩
    exact disjoint_left.mp apart g h
  obtain ⟨X,Y,u,v,⟨m,n⟩,⟨j,k⟩,eq⟩ := mixed_exchange w b c d r
  refine ⟨?_,_,⟨_,u,rfl⟩,_,⟨_,v,rfl⟩,eq,⟨meet u b m,meet u c n⟩,meet v b j,meet v c k⟩
  have le := ncard_le_ncard (union_subset b.subset_ground c.subset_ground)
  rw [ncard_union_eq d] at le
  rw [two_mul]
  have eqB : B.ncard = M.eRank.toNat := by rw [← b.encard_eq_eRank]; rfl
  have eqC : C.ncard = M.eRank.toNat := by rw [← c.encard_eq_eRank]; rfl
  rwa [eqB,eqC] at le

variable [Finite G] [IsAddCyclic G]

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

/-- Every point lies on a full prime-order coset which occurs at
least twice. The only additive hypothesis is a two-sum constraint. -/
theorem parallel {S : Set G} (D : G → Set G)
    (hd : ∀ x a, a ∈ D x ↔ (addOrderOf a).Prime ∧
      x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S)
    (hs : AddAction.stabilizer G S = ⊥)
    (cov : ∀ x ∈ S, (D x).Nonempty)
    (two : ∀ x ∈ S, ∀ y ∈ S, ∃ u ∈ S, ∃ v ∈ S, x + y = u + v ∧
      (D u ∩ D x).Nonempty ∧ (D v ∩ D x).Nonempty)
    (x : G) (hx : x ∈ S) :
    ∃ a ∈ D x, ∃ y ∈ S, a ∈ D y ∧ y-x ∉ AddSubgroup.zmultiples a := by
  by_contra! single
  let _ := Fintype.ofFinite G
  let k := ∏ a ∈ (D x).toFinset, addOrderOf a
  have first (z : G) (hz : z ∈ S) (m : (D z ∩ D x).Nonempty) : k • (z-x) = 0 := by
    obtain ⟨a,hz',hx'⟩ := m
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    exact (addOrderOf_dvd_of_mem_zmultiples (single a hx' z hz hz')).trans
      (Finset.dvd_prod_of_mem _ (mem_toFinset.mpr hx'))
  have kill (y : G) (hy : y ∈ S) : k • (y-x) = 0 := by
    obtain ⟨u,hu,v,hv,h,m,n⟩ := two x hx y hy
    have t : y-x = (u-x)+(v-x) := by rw [← add_sub_add_comm,h.symm]; abel
    rw [t,nsmul_add,first u hu m,first v hv n,add_zero]
  have self (a : G) : a ∈ AddSubgroup.zmultiples a := ⟨1,one_zsmul a⟩
  have all (z : G) (hz : z ∈ S) (d : G) (m : d ∈ D z) : d ∈ D x := by
    obtain ⟨pd,t⟩ := (hd _ _).mp m
    have zd : z+d ∈ S := vadd_set_subset_iff.mp t (self d)
    have kz := kill (z+d) zd
    rw [show z+d-x = (z-x)+d by abel,nsmul_add,kill z hz,zero_add] at kz
    obtain ⟨e,he,div⟩ := ((Nat.prime_iff.mp pd).dvd_finsetProd_iff addOrderOf).mp
      (show addOrderOf d ∣ k from addOrderOf_dvd_iff_nsmul_eq_zero.mpr kz)
    obtain ⟨pe,full⟩ := (hd _ _).mp (mem_toFinset.mp he)
    have eq := ((Nat.dvd_prime pe).mp div).resolve_left pd.ne_one
    apply (hd _ _).mpr
    rw [MatroidSpectrum.zmultiples_eq_of_addOrderOf_eq eq]
    exact ⟨pd,full⟩
  obtain ⟨a,ha⟩ := cov x hx
  obtain ⟨pa,full⟩ := (hd _ _).mp ha
  let z := x+a
  have hz : z ∈ S := vadd_set_subset_iff.mp full (self a)
  have line (u : G) (hu : u ∈ S) (m : (D u ∩ D z).Nonempty) :
      u-x ∈ AddSubgroup.zmultiples a := by
    obtain ⟨d,ud,zd⟩ := m
    have xd := all z hz d zd
    have ad : a ∈ AddSubgroup.zmultiples d := by
      simpa only [z,add_sub_cancel_left] using single d xd z hz zd
    have ed := ((Nat.dvd_prime ((hd z d).mp zd).1).mp
      (addOrderOf_dvd_of_mem_zmultiples ad)).resolve_left pa.ne_one
    rw [MatroidSpectrum.zmultiples_eq_of_addOrderOf_eq ed]
    exact single d xd u hu ud
  obtain ⟨y,hy,ny⟩ := missing hs pa
  obtain ⟨u,hu,v,hv,h,m,n⟩ := two z hz y hy
  have t : y+a = x + ((u-x)+(v-x)) := by
    unfold z at h
    rw [← add_sub_add_comm,h.symm]
    abel
  rw [t] at ny
  exact ny (vadd_set_subset_iff.mp full
    ((AddSubgroup.zmultiples a).add_mem (line u hu m) (line v hv n)))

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

/-- Deleting any element either preserves the spectrum exactly at
the threshold or covers what its star missed by a different period. -/
theorem deletion (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard)
    (small : ∀ L : Matroid α, L.E ⊂ M.E → (∃ t : G, t +ᵥ baseWeights L w ⊆ baseWeights M w) →
      (∀ g, L.Indep (L.E ∩ {a | w a = g})) →
      AddAction.stabilizer G (baseWeights L w) = ⊥ →
      L.E.ncard + 1 ≤ (baseWeights L w).ncard + L.eRank.toNat)
    {e : α} (he : e ∈ M.E) {a : G} (pa : (addOrderOf a).Prime)
    (st : ∀ B, M.IsBase B → e ∈ B →
      (∑ᶠ b ∈ B, w b) +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ baseWeights M w) :
    let S := baseWeights M w
    let T := baseWeights (M ＼ {e}) w
    (T = S ∧ S.ncard + M.eRank.toNat = M.E.ncard) ∨
    (T ⊂ S ∧ ∃ b : G, (addOrderOf b).Prime ∧ addOrderOf a ≠ addOrderOf b ∧
      (∀ y ∈ T, y +ᵥ (AddSubgroup.zmultiples b : Set G) ⊆ T) ∧
      ∀ x ∈ S, x ∉ T → x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S) := by
  let N := M ＼ {e}
  let S := baseWeights M w
  let T := baseWeights N w
  obtain ⟨y,⟨B,hb,rfl⟩,miss⟩ := missing aper pa
  have ae : a ∈ AddSubgroup.zmultiples a := ⟨1,one_zsmul a⟩
  have eb : e ∉ B := fun m => miss (vadd_set_subset_iff.mp (st B hb m) ae)
  have co : M.Coindep {e} := coindep_iff_subset_compl_isBase.mpr
    ⟨_,hb,singleton_subset_iff.mpr ⟨he,eb⟩⟩
  have hn : N.IsBase B := co.delete_isBase_iff.mpr ⟨hb,disjoint_singleton_right.mpr eb⟩
  have rk : N.eRank = M.eRank := hn.encard_eq_eRank.symm.trans hb.encard_eq_eRank
  have sub : T ⊆ S := by
    rintro _ ⟨C,c,rfl⟩
    exact ⟨_,(co.delete_isBase_iff.mp c).1,rfl⟩
  have rest (x : G) (hx : x ∈ S) (out : x ∉ T) :
      x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S := by
    obtain ⟨C,c,rfl⟩ := hx
    apply st C c
    by_contra h
    exact out ⟨_,co.delete_isBase_iff.mpr ⟨c,disjoint_singleton_right.mpr h⟩,rfl⟩
  by_cases ht : AddAction.stabilizer G T = ⊥
  · have gs : N.E ⊂ M.E := ⟨sdiff_subset,fun h => (h he).2 rfl⟩
    have hn' : ∀ g, N.Indep (N.E ∩ {u | w u = g}) := by
      intro g
      apply delete_indep_iff.mpr
      exact ⟨(hi g).subset (inter_subset_inter_left _ gs.1),
        disjoint_of_subset_left inter_subset_left disjoint_sdiff_left⟩
    have u := small N gs ⟨0,by rw [zero_vadd]; exact sub⟩ hn' ht
    rw [rk] at u
    change N.E.ncard + 1 ≤ T.ncard + M.eRank.toNat at u
    change S.ncard + M.eRank.toNat ≤ M.E.ncard at bad
    have le := ncard_le_ncard sub
    have cnt := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr he)
    rw [ncard_singleton] at cnt
    change N.E.ncard + 1 = M.E.ncard at cnt
    have eq : T = S := eq_of_subset_of_ncard_le sub (by omega)
    have tight : S.ncard + M.eRank.toNat = M.E.ncard := by omega
    exact Or.inl ⟨eq,tight⟩
  have proper : T ⊂ S := ⟨sub,fun h => ht ((sub.antisymm h).symm ▸ aper)⟩
  obtain ⟨b,pb,hb'⟩ := direction ht
  have ne : addOrderOf a ≠ addOrderOf b := by
    intro eq
    have inc : (∑ᶠ i ∈ B, w i) ∈ T := ⟨B,hn,rfl⟩
    have m := hb' _ inc
    rw [← MatroidSpectrum.zmultiples_eq_of_addOrderOf_eq eq] at m
    exact miss (sub (vadd_set_subset_iff.mp m ae))
  exact Or.inr ⟨proper,b,pb,ne,hb',rest⟩

theorem restrictions {M : Matroid α} {w : α → G}
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (r : 2 ≤ M.eRank.toNat)
    (stars : ∀ e ∈ M.E, ∃ a : G, (addOrderOf a).Prime ∧
      ∀ B, M.IsBase B → e ∈ B →
        (∑ᶠ b ∈ B, w b) +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ baseWeights M w) :
    let S := baseWeights M w
    let D : G → Set G := fun x => {a | (addOrderOf a).Prime ∧
      x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S}
    (∀ x ∈ S, ∃ a ∈ D x, ∃ y ∈ S, a ∈ D y ∧ y-x ∉ AddSubgroup.zmultiples a) ∧
    ∀ x ∈ S, ∀ y ∈ S, Disjoint (D x) (D y) →
      2 * M.eRank.toNat ≤ M.E.ncard ∧
      ∃ u ∈ S, ∃ v ∈ S, x + y = u + v ∧
        ((D u ∩ D x).Nonempty ∧ (D u ∩ D y).Nonempty) ∧
        ((D v ∩ D x).Nonempty ∧ (D v ∩ D y).Nonempty) := by
  let S := baseWeights M w
  let D : G → Set G := fun x => {a | (addOrderOf a).Prime ∧
      x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S}
  have dirs : ∀ e ∈ M.E, ∃ a, ∀ B, M.IsBase B → e ∈ B → a ∈ D (∑ᶠ b ∈ B, w b) := by
    intro e he
    obtain ⟨a,pa,h⟩ := stars e he
    exact ⟨a,fun B b eb => ⟨pa,h B b eb⟩⟩
  have cov (x : G) (hx : x ∈ S) : (D x).Nonempty := by
    obtain ⟨B,h,rfl⟩ := hx
    have n : 2 ≤ B.ncard := by rw [← h.encard_eq_eRank] at r; exact r
    obtain ⟨e,he⟩ := (ncard_pos (toFinite B)).mp (by omega)
    obtain ⟨a,t⟩ := dirs e (h.subset_ground he)
    exact ⟨a,t _ h he⟩
  refine ⟨parallel D (fun _ _ => Iff.rfl) aper cov ?_,
    fun x hx y hy sep => cross_sum D dirs r hx hy sep⟩
  intro x hx y hy
  by_cases sep : Disjoint (D x) (D y)
  · obtain ⟨u,hu,v,hv,h,⟨m,_⟩,n,_⟩ := (cross_sum D dirs r hx hy sep).2
    exact ⟨u,hu,v,hv,h,m,n⟩
  obtain ⟨a,hx',hy'⟩ := not_disjoint_iff.mp sep
  exact ⟨x,hx,y,hy,rfl,⟨a,hx',hx'⟩,a,hy',hx'⟩

/-- Any failure leaves a smaller or equal ground set with the same labels
and a translate of its spectrum inside the original one. Every point
of the new spectrum is covered by a repeated prime direction. -/
theorem obstruction (M₀ : Matroid α) (w : α → G)
    (hi : ∀ g, M₀.Indep (M₀.E ∩ {a | w a = g}))
    (aper : AddAction.stabilizer G (baseWeights M₀ w) = ⊥)
    (bad : (baseWeights M₀ w).ncard + M₀.eRank.toNat ≤ M₀.E.ncard) :
    ∃ M : Matroid α, M.E ⊆ M₀.E ∧ (∃ t : G, t +ᵥ baseWeights M w ⊆ baseWeights M₀ w) ∧
    (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard ∧
    (let S := baseWeights M w
    let D : G → Set G := fun x => {a | (addOrderOf a).Prime ∧
      x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S}
    (∀ g, M.Indep (M.E ∩ {a | w a = g})) ∧
    AddAction.stabilizer G S = ⊥ ∧ 2 ≤ M.eRank.toNat ∧
    (∀ e ∈ M.E, ∃ a : G, (addOrderOf a).Prime ∧
      ∀ B, M.IsBase B → e ∈ B → a ∈ D (∑ᶠ i ∈ B, w i)) ∧
    ((∀ x ∈ S, ∃ a ∈ D x, ∃ y ∈ S, a ∈ D y ∧ y-x ∉ AddSubgroup.zmultiples a) ∧
    ∀ x ∈ S, ∀ y ∈ S, Disjoint (D x) (D y) →
      2 * M.eRank.toNat ≤ M.E.ncard ∧
      ∃ u ∈ S, ∃ v ∈ S, x + y = u + v ∧
        ((D u ∩ D x).Nonempty ∧ (D u ∩ D y).Nonempty) ∧
        ((D v ∩ D x).Nonempty ∧ (D v ∩ D y).Nonempty))) ∧
    (let S := baseWeights M w
     let D : G → Set G := fun x => {a | (addOrderOf a).Prime ∧
      x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S}
     (S.ncard + M.eRank.toNat = M.E.ncard ∧
      ∀ e ∈ M.E, baseWeights (M ＼ {e}) w = S) ∨
     (∃ e ∈ M.E, ∃ a b : G,
      (addOrderOf a).Prime ∧ (addOrderOf b).Prime ∧ addOrderOf a ≠ addOrderOf b ∧
      (∀ B, M.IsBase B → e ∈ B → a ∈ D (∑ᶠ i ∈ B, w i)) ∧
      let T := baseWeights (M ＼ {e}) w
      T ⊂ S ∧ (∀ y ∈ T, y +ᵥ (AddSubgroup.zmultiples b : Set G) ⊆ T) ∧
      ∀ x ∈ S, x ∉ T → a ∈ D x)) := by
  obtain ⟨M,g,u,i,h,b,sm⟩ := minimal M₀ w hi aper bad
  have r := rank_two M w i b
  have s := star_period M w i b sm
  refine ⟨M,g,u,b,⟨i,h,r,?_,restrictions h r s⟩,?_⟩
  · intro e he
    obtain ⟨a,p,l⟩ := s e he
    exact ⟨a,p,fun B j t => ⟨p,l B j t⟩⟩
  by_cases all : ∀ e ∈ M.E, baseWeights (M ＼ {e}) w = baseWeights M w
  · obtain ⟨e,he⟩ := (ncard_pos (toFinite M.E)).mp (by omega)
    obtain ⟨a,p,l⟩ := s e he
    rcases deletion M w i h b sm he p l with ⟨_,eq⟩ | ⟨pr,_⟩
    · exact .inl ⟨eq,all⟩
    exact False.elim (pr.2 (all e he).ge)
  push Not at all
  obtain ⟨e,he,ne⟩ := all
  obtain ⟨a,p,l⟩ := s e he
  rcases deletion M w i h b sm he p l with ⟨eq,_⟩ | ⟨pr,d,pd,neq,st,co⟩
  · exact False.elim (ne eq)
  exact .inr ⟨e,he,a,d,p,pd,neq,fun B j t => ⟨p,l B j t⟩,pr,st,
    fun x hx nx => ⟨p,co x hx nx⟩⟩

/-- Two disjoint cosets in each of two coprime directions can
lose at most four points at their intersections. -/
theorem four_cosets {K : Type} [AddCommGroup K] [Finite K] {S : Set K} {a b x y u v : K}
    (cop : (addOrderOf a).Coprime (addOrderOf b))
    (hx : x +ᵥ (AddSubgroup.zmultiples a : Set K) ⊆ S)
    (hy : y +ᵥ (AddSubgroup.zmultiples a : Set K) ⊆ S)
    (dy : y-x ∉ AddSubgroup.zmultiples a)
    (hu : u +ᵥ (AddSubgroup.zmultiples b : Set K) ⊆ S)
    (hv : v +ᵥ (AddSubgroup.zmultiples b : Set K) ⊆ S)
    (dv : v-u ∉ AddSubgroup.zmultiples b) :
    2 * (addOrderOf a + addOrderOf b) ≤ S.ncard + 4 := by
  let L := fun z t : K => z +ᵥ (AddSubgroup.zmultiples t : Set K)
  have size (z t : K) : (L z t).ncard = addOrderOf t := by
    unfold L
    rw [ncard_vadd_set,← Nat.card_coe_set_eq]
    exact Nat.card_zmultiples t
  have pair {z w t : K} (n : w-z ∉ AddSubgroup.zmultiples t) :
      (L z t ∪ L w t).ncard = 2 * addOrderOf t := by
    have d : Disjoint (L z t) (L w t) := by
      apply disjoint_left.mpr
      rintro i hi hj
      obtain ⟨j,hj',rfl⟩ := mem_vadd_set.mp hi
      obtain ⟨k,hk,h⟩ := mem_vadd_set.mp hj
      rw [vadd_eq_add,vadd_eq_add] at h
      have eq : w-z = j-k := by rw [show w = z+j-k from (sub_eq_iff_eq_add.mpr h.symm).symm]; abel
      exact n (eq.symm ▸ (AddSubgroup.zmultiples t).sub_mem hj' hk)
    rw [ncard_union_eq d,size,size,two_mul]
  have single (i j : K) : (L i a ∩ L j b).ncard ≤ 1 := by
    apply ncard_le_one_iff_subsingleton.mpr
    simpa only [L,singleton_add,← image_vadd,vadd_eq_add] using
      MatroidSpectrum.subsingleton_inter_zmultiples_cosets cop i j
  have row (i : K) : (L i a ∩ (L u b ∪ L v b)).ncard ≤ 2 := by
    rw [inter_union_distrib_left]
    exact (ncard_union_le _ _).trans (Nat.add_le_add (single i u) (single i v))
  have inter : ((L x a ∪ L y a) ∩ (L u b ∪ L v b)).ncard ≤ 4 := by
    rw [union_inter_distrib_right]
    exact (ncard_union_le _ _).trans (Nat.add_le_add (row x) (row y))
  have le : ((L x a ∪ L y a) ∪ (L u b ∪ L v b)).ncard ≤ S.ncard :=
    ncard_le_ncard (union_subset (union_subset hx hy) (union_subset hu hv))
  have c := ncard_union_add_ncard_inter (L x a ∪ L y a) (L u b ∪ L v b)
  rw [pair dy,pair dv] at c
  omega

/-- This necessary configuration is inside the original spectrum,
as one sees by translating four cosets from a minimal example. -/
theorem two_directions (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (bad : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard) :
    let S := baseWeights M w
    ∃ a b x y u v : G, (addOrderOf a).Prime ∧ (addOrderOf b).Prime ∧
      addOrderOf a ≠ addOrderOf b ∧
      addOrderOf a ∣ Nat.card G ∧ addOrderOf b ∣ Nat.card G ∧
      x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S ∧
      y +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S ∧ y-x ∉ AddSubgroup.zmultiples a ∧
      u +ᵥ (AddSubgroup.zmultiples b : Set G) ⊆ S ∧
      v +ᵥ (AddSubgroup.zmultiples b : Set G) ⊆ S ∧ v-u ∉ AddSubgroup.zmultiples b ∧
      2 * (addOrderOf a + addOrderOf b) ≤ S.ncard + 4 := by
  obtain ⟨N,_,⟨t,tr⟩,_,⟨_,ns,_,_,rep,_⟩,_⟩ := obstruction M w hi aper bad
  obtain ⟨B,hb⟩ := N.exists_isBase
  obtain ⟨a,⟨pa,hx⟩,y,_,⟨_,hy⟩,dy⟩ := rep _ ⟨_,hb,rfl⟩
  obtain ⟨u,hu,miss⟩ := missing ns pa
  obtain ⟨b,⟨pb,ub⟩,v,_,⟨_,vb⟩,dv⟩ := rep u hu
  have ne : addOrderOf a ≠ addOrderOf b := by
    intro eq
    rw [← MatroidSpectrum.zmultiples_eq_of_addOrderOf_eq eq] at ub
    have m : a ∈ AddSubgroup.zmultiples a := ⟨1,one_zsmul a⟩
    exact miss (vadd_set_subset_iff.mp ub m)
  have lift {z : G} {A : Set G} (h : z +ᵥ A ⊆ baseWeights N w) :
      (t+z) +ᵥ A ⊆ baseWeights M w := by
    rw [← vadd_eq_add t z,vadd_assoc]
    exact (vadd_set_subset_vadd_set_iff.mpr h).trans tr
  have sh {z i c : G} (h : z-i ∉ AddSubgroup.zmultiples c) :
      (t+z)-(t+i) ∉ AddSubgroup.zmultiples c := by rwa [add_sub_add_left_eq_sub]
  refine ⟨a,b,_,_,_,_,pa,pb,ne,addOrderOf_dvd_natCard _,addOrderOf_dvd_natCard _,
    lift hx,lift hy,sh dy,lift ub,lift vb,sh dv,?_⟩
  exact four_cosets ((Nat.coprime_primes pa pb).mpr ne)
    (lift hx) (lift hy) (sh dy) (lift ub) (lift vb) (sh dv)

/-- A size criterion using only pairs of prime divisors of the group order. -/
theorem nullity_bound (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥)
    (lim : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ∣ Nat.card G → q ∣ Nat.card G →
      M.E.ncard + 4 < M.eRank.toNat + 2*(p+q)) :
    M.E.ncard + 1 ≤ (baseWeights M w).ncard + M.eRank.toNat := by
  by_contra! h
  have b : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard := by omega
  obtain ⟨_,_,_,_,_,_,p,q,n,d,e,_,_,_,_,_,_,l⟩ := two_directions M w hi aper b
  have := lim _ _ p q n d e
  omega

/-- Every sum is attainable after deleting any prescribed element.
The sole cardinality to exclude is the nullity itself. -/
def H1 : Prop :=
  ∀ {α G : Type} [Finite α] [AddCommGroup G] [Finite G] [IsAddCyclic G]
    (M : Matroid α) (w : α → G),
    let S := baseWeights M w
    let D : G → Set G := fun x => {a | (addOrderOf a).Prime ∧
      x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S}
    ((∀ g, M.Indep (M.E ∩ {a | w a = g})) ∧
    AddAction.stabilizer G S = ⊥ ∧ 2 ≤ M.eRank.toNat ∧
    (∀ e ∈ M.E, ∃ a : G, (addOrderOf a).Prime ∧
      ∀ B, M.IsBase B → e ∈ B → a ∈ D (∑ᶠ i ∈ B, w i)) ∧
    ((∀ x ∈ S, ∃ a ∈ D x, ∃ y ∈ S, a ∈ D y ∧ y-x ∉ AddSubgroup.zmultiples a) ∧
    ∀ x ∈ S, ∀ y ∈ S, Disjoint (D x) (D y) →
      2 * M.eRank.toNat ≤ M.E.ncard ∧
      ∃ u ∈ S, ∃ v ∈ S, x + y = u + v ∧
        ((D u ∩ D x).Nonempty ∧ (D u ∩ D y).Nonempty) ∧
        ((D v ∩ D x).Nonempty ∧ (D v ∩ D y).Nonempty))) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Nat.card G ∧ q ∣ Nat.card G ∧
      2 * (p+q) ≤ S.ncard + 4) →
    (S.ncard + M.eRank.toNat = M.E.ncard ∧
      ∀ e ∈ M.E, baseWeights (M ＼ {e}) w = S) →
    False

/-- A distinguished deletion has a proper periodic spectrum. A
different prime direction works for all bases containing the element. -/
def H2 : Prop :=
  ∀ {α G : Type} [Finite α] [AddCommGroup G] [Finite G] [IsAddCyclic G]
    (M : Matroid α) (w : α → G),
    let S := baseWeights M w
    let D : G → Set G := fun x => {a | (addOrderOf a).Prime ∧
      x +ᵥ (AddSubgroup.zmultiples a : Set G) ⊆ S}
    ((∀ g, M.Indep (M.E ∩ {a | w a = g})) ∧
    AddAction.stabilizer G S = ⊥ ∧ 2 ≤ M.eRank.toNat ∧
    (∀ e ∈ M.E, ∃ a : G, (addOrderOf a).Prime ∧
      ∀ B, M.IsBase B → e ∈ B → a ∈ D (∑ᶠ i ∈ B, w i)) ∧
    ((∀ x ∈ S, ∃ a ∈ D x, ∃ y ∈ S, a ∈ D y ∧ y-x ∉ AddSubgroup.zmultiples a) ∧
    ∀ x ∈ S, ∀ y ∈ S, Disjoint (D x) (D y) →
      2 * M.eRank.toNat ≤ M.E.ncard ∧
      ∃ u ∈ S, ∃ v ∈ S, x + y = u + v ∧
        ((D u ∩ D x).Nonempty ∧ (D u ∩ D y).Nonempty) ∧
        ((D v ∩ D x).Nonempty ∧ (D v ∩ D y).Nonempty))) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Nat.card G ∧ q ∣ Nat.card G ∧
      2 * (p+q) ≤ S.ncard + 4) →
    (∃ e ∈ M.E, ∃ a b : G,
      (addOrderOf a).Prime ∧ (addOrderOf b).Prime ∧ addOrderOf a ≠ addOrderOf b ∧
      (∀ B, M.IsBase B → e ∈ B → a ∈ D (∑ᶠ i ∈ B, w i)) ∧
      let T := baseWeights (M ＼ {e}) w
      T ⊂ S ∧ (∀ y ∈ T, y +ᵥ (AddSubgroup.zmultiples b : Set G) ⊆ T) ∧
      ∀ x ∈ S, x ∉ T → a ∈ D x) →
    M.E.ncard + 1 ≤ S.ncard + M.eRank.toNat

/-- The two remaining tasks suffice for every finite cyclic instance
with independent weight fibres and aperiodic basis sums. -/
theorem cyclic (h₁ : H1) (h₂ : H2) (M : Matroid α) (w : α → G)
    (hi : ∀ g, M.Indep (M.E ∩ {a | w a = g}))
    (aper : AddAction.stabilizer G (baseWeights M w) = ⊥) :
    M.E.ncard + 1 ≤ (baseWeights M w).ncard + M.eRank.toNat := by
  by_contra! h
  have b : (baseWeights M w).ncard + M.eRank.toNat ≤ M.E.ncard := by omega
  obtain ⟨N,_,_,bad,common,split⟩ := obstruction M w hi aper b
  have bound :
      let S := baseWeights N w
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Nat.card G ∧ q ∣ Nat.card G ∧
      2 * (p+q) ≤ S.ncard + 4 := by
    obtain ⟨a,d,_,_,_,_,p,q,n,k,l,_,_,_,_,_,_,sz⟩ :=
      two_directions N w common.1 common.2.1 bad
    exact ⟨_,_,p,q,n,k,l,sz⟩
  rcases split with all|pivot
  · exact h₁ N w common bound all
  have u := h₂ N w common bound pivot
  omega

theorem main : H1 → H2 → OMA.R_opg_bases_of_many_weights_R1_H1_R1.H2 := by
  intro h₁ h₂ α G _ _ _ _ M w hi S aper _ a b x y _ _ _ _ _ _ _ _
  exact cyclic h₁ h₂ M w hi aper

end OMA.R_opg_bases_of_many_weights_R1_H1_R1_H2_R1
