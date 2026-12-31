import OMAReductions.R_Erdos151_erdos_151_R1_H1_R2_H1_R1_H1_R1
-- Credit: @ThatServerGuy

/-!
An unavoidable missed maximal clique admits a threshold-sized witness.
An independent group of guards can be inserted after removing all its
neighbours. Hall's theorem then gives a matching even after erasing
one position. For pure neighbours this avoids the whole missed clique.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos151.erdos_151.R3.lean#L100-L151
-- The threshold and complement arguments follow LocalFacts151.bound_of_hitting.

section
open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R1_H1_R2_H1_R1_H1_R1.H3 := by
  intro n G F bad tf P
  obtain ⟨M,sub,trap,low⟩ := exists_minimal_le_of_wellFoundedLT
    (fun M : Finset (Finset (Fin n)) => ∀ s : Finset (Fin n), s.card = Erdos151.H n →
      F.IsIndepSet (s : Set (Fin n)) → ∃ t ∈ M, t ⊆ s)
    (univ.filter fun t => G.IsBigMaximalClique t ∧ F.IsIndepSet (t : Set (Fin n))) fun s eq ind => by
      by_contra! none
      refine bad.not_ge (csInf_le' ⟨sᶜ,fun t ht => ?_,by simp [card_compl,eq]⟩)
      by_contra! no
      have ts : t ⊆ s := fun v hv => by simpa using no v hv
      exact none t (mem_filter.mpr ⟨mem_univ _,ht,ind.mono (coe_subset.mpr ts)⟩) ts
  have miss q (hq : q ∈ M) := (mem_filter.mp (sub hq)).2
  obtain ⟨s,hs⟩ := Nat.sSup_mem (s := {k | ∀ R : SimpleGraph (Fin n), R.CliqueFree 3 → ∃ s, R.IsNIndepSet k s})
    ⟨0,fun _ _ => ⟨∅,by simp [isNIndepSet_iff]⟩⟩ ⟨n,fun k hk => by
      obtain ⟨s,hs⟩ := hk F tf
      simpa [hs.card_eq] using card_le_univ s⟩ F tf
  obtain ⟨t,ht,_⟩ := trap s hs.card_eq hs.isIndepSet
  have fail : ¬ _ := fun h => notMem_erase t M (low h (erase_subset t M) ht)
  push Not at fail
  obtain ⟨s,eq,ind,none⟩ := fail
  have unique : ∀ q ∈ M, q ⊆ s → q = t :=
    fun q hq inc => by_contra fun h => none q (mem_erase.mpr ⟨h,hq⟩) inc
  obtain ⟨z,hz,zs⟩ := trap s eq ind
  have ts : t ⊆ s := unique z hz zs ▸ zs
  have card := (card_sdiff_add_card_eq_card ts).trans eq
  refine ⟨t,s \ t,(miss t ht).1,(miss t ht).2,disjoint_sdiff,card,
    ind.mono (coe_subset.mpr sdiff_subset),?_,fun x xt => ?_⟩
  · rintro y ys ⟨x,xt,yx⟩
    exact ind (mem_sdiff.mp ys).1 (ts xt) yx.ne yx
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective'
      fun w : P x => (s.erase x).filter (F.Adj w.val)).mp fun U => by
    rcases U.eq_empty_or_nonempty with rfl | ne
    · simp
    let D := U.image Subtype.val
    have pure : ∀ w ∈ D, G.Adj w x ∧ (∀ u v, G.Adj w u → G.Adj w v → ¬ G.Adj u v) ∧
        ∀ v, G.Adj w v ↔ F.Adj w v :=
      fun w hw => (mem_filter.mp (image_subset_iff.mpr (fun v _ => v.2) hw : w ∈ P x)).2
    have adj : ∀ w ∈ D, F.Adj w x := fun w hw => ((pure w hw).2.2 x).mp (pure w hw).1
    let A := s.filter fun y => ¬ ∃ w ∈ D, F.Adj y w
    have clean : ∀ y ∈ D ∪ A, ∀ w ∈ D, ¬ F.Adj y w := by
      intro y hy w hw yw
      rcases mem_union.mp hy with d|a
      · obtain ⟨yx,p,fix⟩ := pure y d
        exact p w x ((fix w).mpr yw) yx (pure w hw).1
      exact (mem_filter.mp a).2 ⟨w,hw,yw⟩
    have gain : D.card < (s.filter fun y => ∃ w ∈ D, F.Adj y w).card := by
      by_contra! small
      have size : Erdos151.H n ≤ (D ∪ A).card := by
        have apart : Disjoint D A := disjoint_left.mpr fun w hw wa =>
          ind (mem_filter.mp wa).1 (ts xt) (adj w hw).ne (adj w hw)
        have : (s.filter fun y => ∃ w ∈ D, F.Adj y w).card + A.card = s.card :=
          card_filter_add_card_filter_not _
        rw [card_union_of_disjoint apart]
        omega
      obtain ⟨r,rsub,sz⟩ := exists_subset_card_eq size
      obtain ⟨q,hq,qr⟩ := trap r sz fun y hy z hz ne yz => by
        rcases mem_union.mp (rsub hy) with d|a
        · exact clean z (rsub hz) y d yz.symm
        rcases mem_union.mp (rsub hz) with d|b
        · exact clean y (rsub hy) z d yz
        exact ind (mem_filter.mp a).1 (mem_filter.mp b).1 ne yz
      have qs : q ⊆ s := fun y hy => by
        rcases mem_union.mp (rsub (qr hy)) with d|a
        · obtain ⟨big,free⟩ := miss q hq
          obtain ⟨z,zq,zy⟩ := exists_mem_ne big.2 y
          exact (free hy zq zy.symm (((pure y d).2.2 z).mp (big.1.1 hy zq zy.symm))).elim
        exact (mem_filter.mp a).1
      obtain ⟨v,hv⟩ := ne
      have hw : v.val ∈ D := mem_image_of_mem _ hv
      exact clean x (rsub (qr (unique q hq qs ▸ xt))) _ hw (adj _ hw).symm
    rw [card_image_of_injective _ Subtype.val_injective] at gain
    refine Nat.le_of_lt_succ (gain.trans_le ((card_le_card fun y hy => ?_).trans (card_insert_le x _)))
    obtain ⟨ys,w,hw,yw⟩ := mem_filter.mp hy
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    simp only [mem_insert,mem_biUnion,mem_filter,mem_erase]
    exact or_iff_not_imp_left.mpr fun h => ⟨v,hv,⟨h,ys⟩,yw.symm⟩
  have ok' : ∀ w, f w ∈ s \ t ∧ G.Adj w.val (f w) := fun w => by
    obtain ⟨wx,p,fix⟩ := (mem_filter.mp w.2).2
    obtain ⟨m,e⟩ := mem_filter.mp (ok w)
    obtain ⟨ne,fs⟩ := mem_erase.mp m
    have wf := (fix _).mpr e
    exact ⟨mem_sdiff.mpr ⟨fs,fun ft => p _ _ wf wx ((miss t ht).1.1.1 ft xt ne)⟩,wf⟩
  have := Fintype.card_le_of_injective (fun w => (⟨f w,(ok' w).1⟩ : ↥(s \ t)))
    fun _ _ h => inj (congrArg Subtype.val h)
  simp only [Fintype.card_coe] at this
  exact ⟨⟨f,inj,ok'⟩,(Nat.add_le_add_right this _).trans_eq card⟩
end
