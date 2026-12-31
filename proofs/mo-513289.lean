import OMAStatements.S_mo_513289

namespace OMA.S_mo_513289

variable {L M : Type*} [Order.Frame L] [Order.Frame M]

/-- The dissolution opens are order isomorphic to the nuclei, which Mathlib knows to be a frame. -/
def toNuc : DissolutionOpens L ≃o Nucleus L :=
  OrderIso.dual <| (⟨⟨fun S => ⟨S.1, S.2.1, S.2.2⟩, fun S => ⟨S.1, S.2, S.3⟩, fun _ => rfl,
    fun _ => rfl⟩, .rfl⟩ : {S : Set L // IsSublocale S} ≃o Sublocale L).trans nucleusIsoSublocale.symm

instance : CompleteLattice (DissolutionOpens L) := toNuc.symm.toGaloisInsertion.liftCompleteLattice

instance : Order.Frame (DissolutionOpens L) :=
  .ofMinimalAxioms ⟨fun _ _ => toNuc.le_iff_le.1 (by simp [toNuc.map_sSup, inf_iSup_eq])⟩

/-- The closed nucleus at `a`. -/
def closedN (a : L) : Nucleus L :=
  ⟨⟨(a ⊔ ·), fun _ _ => sup_inf_left ..⟩, fun _ => by simp, fun _ => le_sup_right⟩

/-- The open nucleus at `a`. -/
def openN (a : L) : Nucleus L :=
  ⟨⟨(a ⇨ ·), fun _ _ => himp_inf_distrib ..⟩, fun _ => by simp, fun _ => le_himp⟩

lemma compl_closedN (a : L) : IsCompl (closedN a) (openN a) := by
  refine ⟨disjoint_iff_inf_le.2 fun x => ?_, codisjoint_iff_le_sup.2 fun x => ?_⟩
  · show (a ⊔ x) ⊓ (a ⇨ x) ≤ x
    rw [inf_sup_right]
    exact sup_le inf_himp_le inf_le_left
  · exact (himp_eq_top_iff.2 <| le_sup_left.trans <|
      (le_sup_left : closedN a ≤ closedN a ⊔ openN a) x).ge.trans
        (((le_sup_right : openN a ≤ closedN a ⊔ openN a) _).trans_eq (Nucleus.idempotent _))

lemma nucleus_basis (j : Nucleus L) : j = ⨆ b, closedN (j b) ⊓ openN b := by
  refine le_antisymm (fun x => le_trans ?_ <| le_iSup (fun b => closedN (j b) ⊓ openN b) x x)
    (iSup_le fun b x => ?_)
  · show j x ≤ (j x ⊔ x) ⊓ (x ⇨ x)
    simp
  · show (j b ⊔ x) ⊓ (b ⇨ x) ≤ j x
    rw [inf_sup_right]
    exact sup_le ((inf_le_inf_left _ j.le_apply).trans <| j.map_inf.ge.trans <|
      j.monotone inf_himp_le) (inf_le_left.trans j.le_apply)

lemma le_gen {A : Set L} {U : DissolutionOpens L} : U ≤ generatedSublocale A ↔ A ⊆ U.1 :=
  ⟨fun h _ hx => h fun _ _ hS => hS hx, fun h _ hx => hx _ U.2 h⟩

lemma gen_self (U : DissolutionOpens L) : generatedSublocale U.1 = U :=
  le_antisymm (le_gen.1 le_rfl) (le_gen.2 subset_rfl)

lemma gen_iUnion {ι : Type*} (s : Set ι) (P : ι → Set L) :
    generatedSublocale (⋃ i ∈ s, P i) = ⨅ i ∈ s, generatedSublocale (P i) :=
  eq_of_forall_le_iff fun _ => by simp [le_gen]

lemma car_gen (A : Set L) : (generatedSublocale A).1 = implicationMeetHull A := by
  refine Set.Subset.antisymm (fun x hx => hx _ ⟨fun T hT => ?_, ?_⟩ fun b hb => ?_) ?_
  · choose S hS h using hT
    exact ⟨_, Set.iUnion₂_subset hS, by simp only [sInf_eq_iInf] at h ⊢; simp only [iInf_iUnion, h]⟩
  · rintro a _ ⟨T, hT, rfl⟩
    refine ⟨(a ⇨ ·) '' T, ?_, sInf_image.trans gc_inf_himp.u_sInf.symm⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, b, hb, rfl⟩ := hT hz
    exact ⟨a ⊓ c, b, hb, himp_himp ..⟩
  · exact ⟨{b}, Set.singleton_subset_iff.2 ⟨⊤, b, hb, top_himp.symm⟩, sInf_singleton⟩
  · rintro _ ⟨T, hT, rfl⟩
    refine (generatedSublocale A).2.1 T fun z hz => ?_
    obtain ⟨a, b, hb, rfl⟩ := hT hz
    exact (generatedSublocale A).2.2 a b (le_gen.1 le_rfl hb)

lemma car_single (b : L) : (generatedSublocale {b}).1 = Set.range (· ⇨ b) := by
  rw [car_gen]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨S, rfl⟩ : ∃ S, (· ⇨ b) '' S = T := Set.subset_range_iff_exists_image_eq.1 <|
      hT.trans <| by rintro _ ⟨a, _, rfl, rfl⟩; exact ⟨a, rfl⟩
    exact ⟨sSup S, by simp [sSup_eq_iSup, iSup_himp_eq, sInf_image]⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨{a ⇨ b}, Set.singleton_subset_iff.2 ⟨a, b, rfl, rfl⟩, sInf_singleton⟩

lemma g_carrier (f : FrameHom M L) (V : DissolutionOpens M) :
    (dissolutionInverseImage f V).1 = stablePreimage f V.1 := by
  have h : GaloisConnection f (directImage f) := fun _ _ =>
    ⟨fun h => le_sSup h, fun h => (OrderHomClass.mono f h).trans <| (map_sSup f _).trans_le <|
      sSup_le <| Set.forall_mem_image.2 fun _ => id⟩
  refine Set.Subset.antisymm (fun _ hx => hx _ ⟨fun T hT a => ?_, fun a b hb c => by
    rw [himp_himp]; exact hb _⟩ subset_rfl) (le_gen.1 le_rfl)
  change (directImage f ∘ (a ⇨ ·)) (sInf T) ∈ V.1
  rw [(h.compose gc_inf_himp).u_sInf, ← sInf_image]
  exact V.2.1 _ (Set.forall_mem_image.2 fun t ht => hT ht a)

lemma g_gc (f : FrameHom M L) : GaloisConnection (dissolutionInverseImage f) fun U =>
    generatedSublocale (Set.image2 (fun a x => directImage f (a ⇨ x)) Set.univ U.1) := fun V U => by
  change U.1 ⊆ (dissolutionInverseImage f V).1 ↔ V ≤ generatedSublocale _
  rw [g_carrier, le_gen, Set.image2_subset_iff]
  exact ⟨fun h a _ x hx => h hx a, fun h x hx a => h a trivial x hx⟩

lemma meet_eq (U V : DissolutionOpens L) : dissolutionMeet U V = U ⊓ V :=
  eq_of_forall_le_iff fun _ => by rw [le_inf_iff]; exact le_gen.trans Set.union_subset_iff

lemma crit_iff (f : FrameHom M L) : opensCriterion f ↔ ∀ A : Set M,
    dissolutionInverseImage f (generatedSublocale A) =
      ⨅ b ∈ A, dissolutionInverseImage f (generatedSublocale {b}) := by
  refine forall_congr' fun A => ?_
  rw [show {x : L | ∃ b ∈ A, x ∈ stablePreimage f (Set.range fun a : M => a ⇨ b)} =
      ⋃ b ∈ A, (dissolutionInverseImage f (generatedSublocale {b})).1 by
        ext; simp [g_carrier, car_single],
    ← car_gen, ← car_gen, ← g_carrier, gen_iUnion]
  simp only [gen_self]
  exact Subtype.ext_iff.symm

lemma general_solution (f : FrameHom M L) : IsDissolutionOpen f ↔ opensCriterion f := by
  rw [crit_iff]
  constructor
  · rintro ⟨l, gc, _⟩ A
    rw [show generatedSublocale A = ⨅ b ∈ A, generatedSublocale {b} by
      rw [← gen_iUnion, Set.biUnion_of_singleton], gc.u_iInf₂]
  · intro hi
    have r := g_gc f
    obtain ⟨l, gc⟩ : ∃ l, GaloisConnection l (dissolutionInverseImage f) :=
      ⟨fun U => generatedSublocale {b | U ≤ dissolutionInverseImage f (generatedSublocale {b})},
        fun U _ => ⟨fun h => le_trans (by rw [hi]; exact le_iInf₂ fun _ hb => hb) (r.monotone_l h),
          fun h b hb => le_gen.1 le_rfl <| h.trans <| r.monotone_l <| le_gen.2 <|
            Set.singleton_subset_iff.2 hb⟩⟩
    refine ⟨l, gc, fun U V => ?_⟩
    rw [meet_eq, meet_eq]
    have hC (c : DissolutionOpens M) (hc : IsComplemented c) :
        l (U ⊓ dissolutionInverseImage f c) = l U ⊓ c := by
      obtain ⟨d, hd⟩ := hc
      have hg : IsCompl (dissolutionInverseImage f c) (dissolutionInverseImage f d) :=
        IsCompl.of_eq (by rw [← gc.u_inf, hd.inf_eq_bot, r.l_bot])
          (by rw [← r.l_sup, hd.sup_eq_top, gc.u_top])
      exact eq_of_forall_ge_iff fun Z => by
        rw [gc, ← hg.le_sup_right_iff_inf_left_le, ← r.l_sup, ← gc, hd.le_sup_right_iff_inf_left_le]
    have hB (b : M) : IsComplemented (toNuc.symm (closedN (toNuc V b)) ⊓ toNuc.symm (openN b)) :=
      IsComplemented.inf ⟨_, toNuc.symm.isCompl (compl_closedN _)⟩
        ⟨_, (toNuc.symm.isCompl (compl_closedN b)).symm⟩
    rw [show V = ⨆ b, toNuc.symm (closedN (toNuc V b)) ⊓ toNuc.symm (openN b) by
      simp_rw [← map_inf, ← map_iSup, ← nucleus_basis, toNuc.symm_apply_apply],
      r.l_iSup, inf_iSup_eq, gc.l_iSup, inf_iSup_eq]
    exact iSup_congr fun b => hC _ (hB b)

end OMA.S_mo_513289

theorem OMA.solution : type_of% @OMA.S_mo_513289.main := by
  constructor <;> intros <;> apply OMA.S_mo_513289.general_solution
