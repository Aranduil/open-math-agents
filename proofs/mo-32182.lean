import OMAStatements.S_mo_32182

open OMA.S_mo_32182

theorem OMA.solution : type_of% @OMA.S_mo_32182.main := by
  intro A C δ Q R _
  constructor
  · intro h
    refine ⟨fun p => {t | (t.1.val.1, t.2.val.1) ∈ δ p.val.1 ∧
      (t.1.val.2, t.2.val.2) ∈ δ p.val.2}, ?_, ?_⟩
    · intro p
      apply Set.Subset.antisymm
      · rintro _ ⟨t, ht, rfl⟩
        exact ht.1
      · rintro ⟨a, x'⟩ ha
        obtain ⟨b, y', hb, hab, hxy⟩ := h p.property ha
        exact ⟨(⟨(a, b), hab⟩, ⟨(x', y'), hxy⟩), ⟨ha, hb⟩, rfl⟩
    · rintro p _ ⟨t, ht, rfl⟩
      exact ht.2
  · rintro ⟨γ, hfirst, hsecond⟩ x y hxy a x' ha
    let p : {q : A × A // R q.1 q.2} := ⟨(x, y), hxy⟩
    have himage : (a, x') ∈ (fun t => (t.1.val.1, t.2.val.1)) '' γ p := by
      rw [hfirst p]
      exact ha
    obtain ⟨t, ht, heq⟩ := himage
    have hb : (t.1.val.2, t.2.val.2) ∈ δ y :=
      hsecond p ⟨t, ht, rfl⟩
    have ha' : t.1.val.1 = a := congrArg Prod.fst heq
    have hx' : t.2.val.1 = x' := congrArg Prod.snd heq
    exact ⟨t.1.val.2, t.2.val.2, hb, ha' ▸ t.1.property, hx' ▸ t.2.property⟩
