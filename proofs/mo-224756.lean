import OMAStatements.S_mo_224756

open FirstOrder FirstOrder.Language OMA.S_mo_224756
open scoped FirstOrder

theorem OMA.solution : type_of% @OMA.S_mo_224756.main := by
  intro S i _hi T n φ _hTopologicalTheory hModelComplete K L _ _ _ _ _ _ _ _
    _hKRing _hLRing _hKBasis _hLBasis e selected _hSubfamily hCompatible hCanonical t ht c
  obtain ⟨g, hg⟩ := hModelComplete K L e
  obtain ⟨W, hW, htrace⟩ := hCompatible.1 (neighborhood φ c) ⟨c, rfl⟩
  obtain ⟨d, rfl⟩ := hCanonical W hW
  have hd := ht _ hW
  have he : (⇑e : K → L) = ⇑g := (funext hg).symm
  rw [he] at htrace hd ⊢
  have hsub : neighborhood φ d ⊆ neighborhood φ c := by
    rw [← htrace]
    intro x hx
    exact (g.map_boundedFormula φ d (fun _ => x)).2 hx
  let ψ : S.BoundedFormula (Fin n ⊕ Fin n) 1 :=
    (φ.subst (fun j => Term.var (Sum.inl j))).imp
      (φ.subst (fun j => Term.var (Sum.inr j)))
  have h := g.map_boundedFormula ψ.all (Sum.elim d c) Fin.elim0
  simp only [ψ, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_subst, Fin.snoc_zero] at h
  exact h.mpr (fun x hx => hsub hx) t hd
