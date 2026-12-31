import OMAStatements.S_mo_471289
import Mathlib.SetTheory.Cardinal.Arithmetic

section
open OMA.S_mo_471289 ZFSet Cardinal

namespace OMA.P_mo_471289

variable {x y : ZFSet}

lemma tc_sub (x : ZFSet) : x ⊆ transitiveClosure x := subset_iUnion (iterSUnion · x) 0

lemma tc_trans (x : ZFSet) : (transitiveClosure x).IsTransitive := fun _ ha _ hb =>
  let ⟨n,hn⟩ := mem_iUnion.1 ha
  mem_iUnion.2 ⟨n+1, mem_sUnion_of_mem hb hn⟩

lemma tc_min {t : ZFSet} (h : x ⊆ t) (ht : t.IsTransitive) : transitiveClosure x ⊆ t := by
  have h' n : iterSUnion n x ⊆ t := n.rec h fun _ ih a ha => let ⟨b,hb,hab⟩ := mem_sUnion.1 ha; ht b (ih hb) hab
  exact fun a ha => let ⟨n,hn⟩ := mem_iUnion.1 ha; h' n hn

lemma root (y : ZFSet) : y ∈ transitiveClosure {y} := tc_sub _ (mem_singleton.2 rfl)

lemma tc_h (h : y ∈ HStarTC x) : y ∈ HStar x := fun z hz =>
  h.map (Set.embeddingOfSubset _ _ (tc_trans _ z hz)).trans

lemma empty_tc : transitiveClosure ({∅} : ZFSet) ⊆ {∅} :=
  tc_min (fun _ h => h) (by simp [IsTransitive])

lemma singleton_htc : HStarTC ({∅} : ZFSet) = {∅} := by
  ext y
  refine ⟨fun ⟨e⟩ => (eq_empty y).2 fun a ha => mem_irrefl y ?_, ?_⟩
  · have h z := mem_singleton.1 (e z).2
    have := e.injective (Subtype.ext ((h ⟨a, tc_trans _ _ (root y) ha⟩).trans (h ⟨y, root y⟩).symm))
    exact Subtype.mk.inj this ▸ ha
  · rintro rfl
    exact ⟨Set.embeddingOfSubset _ _ empty_tc⟩

lemma singleton_h (hy : y ∈ HStar ({∅} : ZFSet)) : ({y} : ZFSet) ∈ HStar ({∅} : ZFSet) := by
  intro z hz
  obtain ⟨_|n, hn⟩ := mem_iUnion.1 hz
  · obtain rfl := mem_singleton.1 hn
    exact (le_def _ _).1 (show #({y} : ZFSet) ≤ #({∅} : ZFSet) by simp)
  · have he n : iterSUnion (n+1) ({{y}} : ZFSet) = iterSUnion n {y} := by induction n <;> simp_all [iterSUnion]
    exact hy z (mem_iUnion.2 ⟨n, he n ▸ hn⟩)

lemma singleton_inf : (HStar ({∅} : ZFSet)).Infinite := fun h => by
  obtain ⟨y, -, hy⟩ := ((h.injOn_iff_bijOn_of_mapsTo fun _ => singleton_h).1 singleton_injective.injOn).surjOn (tc_h (y := ∅) (singleton_htc ▸ rfl))
  exact notMem_empty y (hy ▸ mem_singleton.2 rfl)

end OMA.P_mo_471289

open OMA.P_mo_471289

theorem OMA.solution : type_of% @OMA.S_mo_471289.main := by
  refine ⟨fun x => ⟨tc_sub x,tc_trans x,fun _ => tc_min⟩,fun x _ => tc_h,fun x hx => ?_,
    ⟨?_, Set.eq_empty_of_forall_notMem fun y hy => notMem_empty _ (hy.some ⟨y,root y⟩).2⟩,⟨singleton_inf,singleton_htc⟩⟩
  · have hc : ℵ₀ ≤ #x := aleph0_le_mk_iff.2 hx.to_subtype
    have he : HStar x = HStarTC x := by
      refine Set.Subset.antisymm (fun y hy => (le_def _ _).1 ?_) fun _ => tc_h
      have := mk_iUnion_le_lift fun n => (iterSUnion n {y} : Set ZFSet)
      simp only [lift_uzero, mk_nat, lift_aleph0, ← coe_iUnion] at this
      refine this.trans (mul_le_of_le hc hc (ciSup_le' fun n => ?_))
      induction n with
      | zero => exact le_trans (by simp [iterSUnion]) (one_le_aleph0.trans hc)
      | succ n ih =>
        have := mk_biUnion_le SetLike.coe (iterSUnion n {y} : Set ZFSet)
        rw [← Set.sUnion_image, ← coe_sUnion] at this
        exact this.trans <| mul_le_of_le hc ih <| ciSup_le' fun i => (le_def _ _).2 <| hy _ <| mem_iUnion.2 ⟨n, i.2⟩
    refine ⟨he, Cardinal.eq.1 ((le_antisymm ?_ ?_ : #(HStar x) = 2 ^ #x).trans
      ((mk_congr (powersetEquiv x)).trans (mk_powerset _)).symm)⟩
    · let e (y : HStarTC x) : transitiveClosure {y.1} ↪ x := y.2.some
      let R := fun y => {p : _ × _ | ∃ a b, e y a = p.1 ∧ e y b = p.2 ∧ a.1 ∈ b.1}
      have inj : Function.Injective fun y => (({e y ⟨y.1, root _⟩} : Set _), R y) := fun y z h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have hd : ∀ a ha b, e y ⟨a, ha⟩ = e z b → a = b.1 := fun a => a.inductionOn fun a ih ha b hab => by
          ext w
          constructor
          · intro hw
            obtain ⟨c, d, hc, hd, hcd⟩ : (e y ⟨w, tc_trans _ _ ha hw⟩, e z b) ∈ R z := h2 ▸ ⟨_, _, rfl, hab, hw⟩
            obtain rfl := (e z).injective hd
            rwa [ih w hw _ _ hc.symm]
          · intro hw
            obtain ⟨c, d, hc, hd, hcd⟩ : (e z ⟨w, tc_trans _ _ b.2 hw⟩, e z b) ∈ R y := h2 ▸ ⟨_, _, rfl, rfl, hw⟩
            obtain rfl := (e y).injective (hd.trans hab.symm)
            obtain rfl := ih _ hcd c.2 _ hc
            exact hcd
        exact Subtype.ext (hd _ (root _) _ (Set.singleton_injective h1))
      rw [he]
      simpa [mk_set, mul_eq_self hc, mul_eq_self (hc.trans (cantor _).le)] using mk_le_of_injective inj
    · let t := (card x).ord.toZFSet
      have ht : #t = #x := by simp [cardinalMk_coe_sort, t]
      have sub : (powerset t).toSet ⊆ HStar x := fun a ha z hz =>
        (le_def _ _).1 (ht ▸ mk_le_mk_of_subset (mem_powerset.1 (tc_min (fun _ hb => mem_singleton.1 hb ▸ ha) (isOrdinal_toZFSet _).isTransitive.powerset hz)))
      exact (ht ▸ (mk_congr (powersetEquiv t)).trans (mk_powerset _)).ge.trans (mk_le_mk_of_subset sub)
  · ext y
    refine ⟨fun hy => (eq_empty y).2 fun a ha => notMem_empty _ ((hy y (root y)).some ⟨a,ha⟩).2, ?_⟩
    rintro rfl z hz
    obtain rfl := mem_singleton.1 (empty_tc hz)
    exact ⟨.refl _⟩

end
