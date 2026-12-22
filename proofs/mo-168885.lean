import OMAStatements.S_mo_168885

open OMA.S_mo_168885 Equiv Equiv.Perm Finset

namespace OMA.P_mo_168885

variable {n : ℕ}

abbrev Good (d : ℕ) (s : Finset (Fin n)) :=
  {p : Perm s // ∀ x y : s, x ≠ y → p.SameCycle x y → LabelSeparated d x.val y.val}

abbrev Cycles (α : Type*) := {p : Perm α // ∀ x y, p.SameCycle x y}

theorem card_cycles (α : Type*) [Fintype α] :
    Nat.card (Cycles α) = Nat.factorial (Fintype.card α - 1) := by
  classical
  by_cases h : 2 ≤ Fintype.card α
  · haveI := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card α)
    have key (p : Perm α) :
        (∀ x y, p.SameCycle x y) ↔ p.cycleType = {Fintype.card α} := by
      constructor
      · intro hp
        have hm (x : α) : p x ≠ x := by
          obtain ⟨y, hy⟩ := exists_ne x
          exact fun hx => hy ((hp x y).eq_of_left hx).symm
        obtain ⟨x⟩ := (inferInstance : Nonempty α)
        have hc : p.IsCycle := ⟨x, hm x, fun y _ => hp x y⟩
        have hs : p.support = univ := eq_univ_of_forall fun x => mem_support.mpr (hm x)
        simp [hc.cycleType, hs]
      · intro hp
        have hc : p.IsCycle := card_cycleType_eq_one.mp (by simp [hp])
        have hs : p.support = univ := eq_of_subset_of_card_le (subset_univ _) (by
          rw [card_univ, ← sum_cycleType, hp, Multiset.sum_singleton])
        exact fun x y => hc.exists_zpow_eq
          (mem_support.mp (by simp [hs])) (mem_support.mp (by simp [hs]))
    rw [Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype]
    simpa using (card_of_cycleType_singleton (α := α) h (le_refl _))
  · haveI := Fintype.card_le_one_iff_subsingleton.mp (by omega : Fintype.card α ≤ 1)
    haveI : Nonempty (Cycles α) := ⟨⟨1, fun x y => (Subsingleton.elim x y).sameCycle _⟩⟩
    rw [Nat.card_unique, show Fintype.card α - 1 = 0 by omega]
    rfl

noncomputable def splitSet {s c : Finset (Fin n)} (hc : c ⊆ s) : c ⊕ (s \ c : Finset _) ≃ s where
  toFun := Sum.elim (fun x => ⟨x, hc x.2⟩) (fun x => ⟨x, (mem_sdiff.mp x.2).1⟩)
  invFun x := if h : x.val ∈ c then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, mem_sdiff.mpr ⟨x.2, h⟩⟩
  left_inv := by
    rintro (x | x)
    · exact dif_pos x.2
    · exact dif_neg (mem_sdiff.mp x.2).2
  right_inv := by intro x; dsimp; split <;> rfl

theorem cycle_transport {α β : Type*} (e : α ≃ β) (p : Perm α) (x y : α) :
    (e.permCongr p).SameCycle (e x) (e y) ↔ p.SameCycle x y := by
  unfold SameCycle
  apply exists_congr
  intro i
  change ((e.permCongrHom p) ^ i) (e x) = e y ↔ _
  rw [← map_zpow, Equiv.permCongrHom_coe, Equiv.permCongr_apply, e.symm_apply_apply,
    e.injective.eq_iff]

theorem cycle_sum {α β : Type*} (p : Perm α) (q : Perm β) (x y : α ⊕ β) :
    (Equiv.Perm.sumCongr p q).SameCycle x y ↔
      match x, y with
      | .inl a, .inl b => p.SameCycle a b
      | .inr a, .inr b => q.SameCycle a b
      | _, _ => False := by
  have hz (i : ℤ) : Equiv.Perm.sumCongr p q ^ i =
      Equiv.Perm.sumCongr (p ^ i) (q ^ i) := (map_zpow (sumCongrHom α β) (p,q) i).symm
  cases x <;> cases y <;> simp [SameCycle, hz]

noncomputable def orbit {s : Finset (Fin n)} (a : s) (p : Perm s) : Finset (Fin n) := by
  classical
  exact s.filter fun x => ∃ h : x ∈ s, p.SameCycle a ⟨x,h⟩

theorem mem_orbit {s : Finset (Fin n)} (a x : s) (p : Perm s) :
    x.val ∈ orbit a p ↔ p.SameCycle a x := by simp [orbit, x.2]

noncomputable def blocks (d : ℕ) (s : Finset (Fin n)) (a : s) : Finset (Finset (Fin n)) := by
  classical
  exact s.powerset.filter fun c => a.val ∈ c ∧ (↑c : Set (Fin n)).Pairwise (LabelSeparated d)

theorem new_count (d : ℕ) (s : Finset (Fin n)) (a : s) :
    Nat.card (Good d s) = ∑ c ∈ blocks d s a, Nat.factorial (c.card - 1) * Nat.card (Good d (s \ c)) := by
  classical
  let B := blocks d s a
  let data := Σ c : B, Cycles (↥c.val) × Good d (s \ c.val)
  have sub (c : B) : c.val ⊆ s := mem_powerset.mp (mem_filter.mp c.2).1
  have ha (c : B) : a.val ∈ c.val := (mem_filter.mp c.2).2.1
  have sep (c : B) := (mem_filter.mp c.2).2.2
  let e (c : B) := splitSet (sub c)
  let join (c : B) (p : Perm (↥c.val)) (q : Perm (↥(s \ c.val))) :=
    (e c).permCongr (Equiv.Perm.sumCongr p q)
  have cycle (c : B) (p : Perm (↥c.val)) (q : Perm (↥(s \ c.val))) (x y) :=
    (cycle_transport (e c) (Equiv.Perm.sumCongr p q) x y).trans (cycle_sum p q x y)
  have horb (c : B) (p : Cycles (↥c.val)) (q : Good d (s \ c.val)) :
      orbit a (join c p.1 q.1) = c.val := by
    have ea : e c (Sum.inl ⟨a.val, ha c⟩) = a := rfl
    ext x
    constructor
    · intro h
      obtain ⟨hx, _⟩ := mem_filter.mp h
      obtain ⟨y, hy⟩ := (e c).surjective ⟨x,hx⟩
      have hh := (cycle c p.1 q.1 (Sum.inl ⟨a.val, ha c⟩) y)
      rw [ea, hy, ← mem_orbit] at hh
      cases y with
      | inl y =>
        have hyx : y.val = x := congrArg Subtype.val hy
        simpa only [hyx] using y.2
      | inr y => exact False.elim (hh.mp h)
    · intro hx
      have hh := (cycle c p.1 q.1 (Sum.inl ⟨a.val, ha c⟩) (Sum.inl ⟨x,hx⟩)).mpr
        (p.2 _ _)
      rw [ea, ← mem_orbit] at hh
      exact hh
  let f : data → Good d s := fun ⟨c,p,q⟩ => ⟨join c p.1 q.1, by
    intro x y hn hy
    obtain ⟨x', rfl⟩ := (e c).surjective x
    obtain ⟨y', rfl⟩ := (e c).surjective y
    have hh := (cycle c p.1 q.1 x' y').mp hy
    cases x' <;> cases y'
    · rename_i x y
      exact sep c x.2 y.2 (fun h => hn (congrArg (fun z => e c (Sum.inl z)) (Subtype.ext h)))
    · exact hh.elim
    · exact hh.elim
    · exact q.2 _ _ (fun h => hn (congrArg (fun z => e c (Sum.inr z)) h)) hh⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨c,p,q⟩ ⟨c',p',q'⟩ h
      have hj := congrArg Subtype.val h
      have he := congrArg (orbit a) hj
      change orbit a (join c p.1 q.1) = orbit a (join c' p'.1 q'.1) at he
      rw [horb, horb] at he
      obtain rfl : c = c' := Subtype.ext he
      have hh := (e c).permCongr.injective hj
      obtain ⟨hp,hq⟩ := Prod.mk.inj (sumCongrHom_injective hh)
      obtain rfl : p = p' := Subtype.ext hp
      obtain rfl : q = q' := Subtype.ext hq
      rfl
    · intro g
      let c : B := ⟨orbit a g.1, mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
        (mem_orbit a a g.1).mpr (SameCycle.refl ..), by
          intro x hx y hy hn
          obtain ⟨hx', _⟩ := mem_filter.mp hx
          obtain ⟨hy', _⟩ := mem_filter.mp hy
          exact g.2 ⟨x,hx'⟩ ⟨y,hy'⟩ (fun h => hn (congrArg Subtype.val h))
            (((mem_orbit a ⟨x,hx'⟩ g.1).mp hx).symm.trans ((mem_orbit a ⟨y,hy'⟩ g.1).mp hy))⟩⟩
      have maps : Set.MapsTo ((e c).symm.permCongr g.1) (Set.range Sum.inl) (Set.range Sum.inl) := by
        rintro _ ⟨x,rfl⟩
        have hx := (mem_orbit a (e c (Sum.inl x)) g.1).mp x.2
        have hy := (mem_orbit a (g.1 (e c (Sum.inl x))) g.1).mpr
          (hx.trans ⟨1, by rw [zpow_one]⟩)
        refine ⟨⟨_,hy⟩, (e c).injective ?_⟩
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        rfl
      obtain ⟨⟨p,q⟩, hpq⟩ := mem_sumCongrHom_range_of_perm_mapsTo_inl maps
      have hj : join c p q = g.1 := (e c).permCongr.eq_symm_apply.mp hpq
      have pgood : ∀ x y, p.SameCycle x y := by
        intro x y
        apply (cycle c p q (Sum.inl x) (Sum.inl y)).mp
        change (join c p q).SameCycle _ _
        rw [hj]
        exact ((mem_orbit a (e c (Sum.inl x)) g.1).mp x.2).symm.trans
          ((mem_orbit a (e c (Sum.inl y)) g.1).mp y.2)
      have qgood : ∀ x y : (s \ c.val : Finset _), x ≠ y → q.SameCycle x y →
          LabelSeparated d x.val y.val := by
        intro x y hxy hc
        apply g.2 (e c (Sum.inr x)) (e c (Sum.inr y))
          (fun h => hxy (Sum.inr.inj ((e c).injective h)))
        rw [← hj]
        exact (cycle c p q (Sum.inr x) (Sum.inr y)).mpr hc
      exact ⟨⟨c,⟨p,pgood⟩,⟨q,qgood⟩⟩, Subtype.ext hj⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  calc
    _ = ∑ c : B, Nat.factorial (c.val.card - 1) * Nat.card (Good d (s \ c.val)) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Nat.card_prod, card_cycles, Fintype.card_coe]
    _ = _ := Finset.sum_coe_sort B
      (fun c => Nat.factorial (c.card - 1) * Nat.card (Good d (s \ c)))

theorem correct (d : ℕ) (s : Finset (Fin n)) :
    Nat.card (Good d s) = subsetCount d s := by
  classical
  induction s using (measure (fun t : Finset (Fin n) => t.card)).wf.induction with
  | h s ih =>
    unfold subsetCount
    rw [WellFounded.fix_eq]
    by_cases hs : s.Nonempty
    · rw [dif_pos hs, new_count d s ⟨s.min' hs, min'_mem ..⟩, blocks, sum_filter]
      apply sum_congr rfl
      intro c hc
      split_ifs with h <;> try rfl
      congr 1
      apply ih
      apply card_lt_card
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx => (mem_sdiff.mp hx).1, ?_⟩
      intro heq
      have hm : s.min' hs ∈ s \ c := by rw [heq]; exact min'_mem s hs
      exact (mem_sdiff.mp hm).2 h.1
    · rw [dif_neg hs, not_nonempty_iff_eq_empty.mp hs]
      haveI : Nonempty (Good d (∅ : Finset (Fin n))) :=
        ⟨⟨1, fun x => False.elim (notMem_empty x.val x.2)⟩⟩
      exact Nat.card_unique

end OMA.P_mo_168885

open OMA.P_mo_168885

theorem OMA.solution : type_of% @OMA.S_mo_168885.main := by
  intro n d _
  let e := Equiv.subtypeUnivEquiv (fun x : Fin n => Finset.mem_univ x)
  rw [← correct]
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv e.symm.permCongr ?_)
  intro p
  constructor
  · intro h x y hxy hc
    exact h x.val y.val (fun he => hxy (Subtype.ext he))
      ((cycle_transport e.symm p x.val y.val).mp hc)
  · intro h x y hxy hc
    exact h (e.symm x) (e.symm y) (e.symm.injective.ne hxy)
      ((cycle_transport e.symm p x y).mpr hc)
