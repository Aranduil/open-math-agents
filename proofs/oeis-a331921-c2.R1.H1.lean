import OMAReductions.R_oeis_a331921_c2_R1

/-!
# Automorphism tower stabilization for `n = 1` and `n = 2` (`R1.H1`)

`C_1` is trivial, so `MulAut C_1` is trivial and `Aut(C_1) ≃* C_1` (`m = 0`).
`C_2` has cardinality `2`, so its unique automorphism is the identity; thus `Aut(C_2)` is trivial
and `Aut(Aut(C_2)) ≃* Aut(C_2)` (`m = 1`).
-/

open OMA.S_oeis_a331921_c2

private lemma iso_of_subsingleton {G H : Type} [Group G] [Group H]
    [Subsingleton G] [Subsingleton H] : Nonempty (G ≃* H) :=
  ⟨{ toFun := fun _ => 1
     invFun := fun _ => 1
     left_inv := fun _ => Subsingleton.elim _ _
     right_inv := fun _ => Subsingleton.elim _ _
     map_mul' := fun _ _ => by simp }⟩

private lemma subsingleton_mulAut_of_card_le_two {G : Type} [Group G] [Fintype G]
    (hcard : Fintype.card G ≤ 2) : Subsingleton (MulAut G) := by
  classical
  refine ⟨fun f g => ?_⟩
  ext x
  by_cases hx : x = 1
  · simp [hx]
  · have honly : ∀ y : G, y ≠ 1 → y = x := by
      intro y hy
      by_contra hyx
      have hsub : ({1, x, y} : Finset G).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Ne.symm hyx]
        · simp [Ne.symm hx, Ne.symm hy]
      have h3 : 3 ≤ Fintype.card G :=
        calc 3 = ({1, x, y} : Finset G).card := hsub.symm
          _ ≤ Finset.univ.card := Finset.card_le_univ _
          _ = Fintype.card G := rfl
      omega
    have hfx : f x ≠ 1 := fun h => hx (f.injective (by simpa using h))
    have hgx : g x ≠ 1 := fun h => hx (g.injective (by simpa using h))
    rw [honly (f x) hfx, honly (g x) hgx]

theorem OMA.solution : OMA.R_oeis_a331921_c2_R1.H1 := by
  intro n hn
  rcases hn with rfl | rfl
  · refine ⟨0, ?_⟩
    dsimp only [Iso, tower]
    have hsub0 : Subsingleton (Multiplicative (ZMod 1)) :=
      ⟨fun x y => Multiplicative.toAdd.injective (Subsingleton.elim _ _)⟩
    have hsub1 : Subsingleton (MulAut (Multiplicative (ZMod 1))) :=
      subsingleton_mulAut_of_card_le_two (by decide)
    exact @iso_of_subsingleton _ _ (tower 1 (0 + 1)).2 (tower 1 0).2 hsub1 hsub0
  · refine ⟨1, ?_⟩
    dsimp only [Iso, tower]
    have hsub1 : Subsingleton (MulAut (Multiplicative (ZMod 2))) :=
      subsingleton_mulAut_of_card_le_two (by decide)
    have hsub2 : Subsingleton (MulAut (MulAut (Multiplicative (ZMod 2)))) :=
      ⟨fun f g => MulEquiv.ext fun x => @Subsingleton.elim _ hsub1 (f x) (g x)⟩
    exact @iso_of_subsingleton _ _ (tower 2 (1 + 1)).2 (tower 2 1).2 hsub2 hsub1
