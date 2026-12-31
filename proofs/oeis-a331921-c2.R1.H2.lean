import OMAReductions.R_oeis_a331921_c2_R1

/-!
# Automorphism tower stabilization for `n = 3, 4, 6` (`R1.H2`)

For `n ∈ {3, 4, 6}`, `Nat.totient n = 2`, so `Aut(C_n) ≃* (ZMod n)ˣ` has cardinality `2`.
Its automorphism group is therefore trivial, and the tower stabilizes at `m = 2`.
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

private lemma aut_zmod_apply {n : ℕ} [NeZero n] (f : MulAut (Multiplicative (ZMod n)))
    (a : ZMod n) :
    (f (Multiplicative.ofAdd a)).toAdd = a * (f (Multiplicative.ofAdd 1)).toAdd := by
  have ha : Multiplicative.ofAdd a = (Multiplicative.ofAdd (1 : ZMod n)) ^ a.val := by
    apply Multiplicative.toAdd.injective
    simp
  rw [ha, map_pow]
  simp

private def mulAutZModEquiv (n : ℕ) [NeZero n] :
    MulAut (Multiplicative (ZMod n)) ≃* (ZMod n)ˣ where
  toFun f :=
    { val := (f (Multiplicative.ofAdd 1)).toAdd
      inv := (f.symm (Multiplicative.ofAdd 1)).toAdd
      val_inv := by
        have h := aut_zmod_apply f (f.symm (Multiplicative.ofAdd 1)).toAdd
        have h1 : f (Multiplicative.ofAdd (f.symm (Multiplicative.ofAdd 1)).toAdd) =
            Multiplicative.ofAdd 1 := by simp
        rw [h1] at h
        rw [mul_comm]
        simpa using h.symm
      inv_val := by
        have h := aut_zmod_apply f.symm (f (Multiplicative.ofAdd 1)).toAdd
        have h1 : f.symm (Multiplicative.ofAdd (f (Multiplicative.ofAdd 1)).toAdd) =
            Multiplicative.ofAdd 1 := by simp
        rw [h1] at h
        rw [mul_comm]
        simpa using h.symm }
  invFun u :=
    { toFun := fun x => Multiplicative.ofAdd (x.toAdd * u.val)
      invFun := fun x => Multiplicative.ofAdd (x.toAdd * u.inv)
      left_inv := fun x => by simp [mul_assoc]
      right_inv := fun x => by simp [mul_assoc]
      map_mul' := fun x y => by simp [add_mul] }
  left_inv f := by
    ext x
    change Multiplicative.ofAdd (x.toAdd * (f (Multiplicative.ofAdd 1)).toAdd) = f x
    apply Multiplicative.toAdd.injective
    have := aut_zmod_apply f x.toAdd
    simpa using this.symm
  right_inv u := by
    ext; simp
  map_mul' f g := by
    ext
    change (f (g (Multiplicative.ofAdd 1))).toAdd =
      (f (Multiplicative.ofAdd 1)).toAdd * (g (Multiplicative.ofAdd 1)).toAdd
    have h := aut_zmod_apply f (g (Multiplicative.ofAdd 1)).toAdd
    rw [show Multiplicative.ofAdd (g (Multiplicative.ofAdd 1)).toAdd = g (Multiplicative.ofAdd 1)
      from rfl] at h
    rw [h, mul_comm]

private lemma subsingleton_aut_aut_zmod (n : ℕ) [NeZero n] (hphi : Nat.totient n ≤ 2) :
    Subsingleton (MulAut (MulAut (Multiplicative (ZMod n)))) := by
  let e := mulAutZModEquiv n
  letI : Fintype (MulAut (Multiplicative (ZMod n))) := Fintype.ofEquiv _ e.symm.toEquiv
  have hcard : Fintype.card (MulAut (Multiplicative (ZMod n))) ≤ 2 := by
    rw [Fintype.card_congr e.toEquiv, ZMod.card_units_eq_totient]
    exact hphi
  exact subsingleton_mulAut_of_card_le_two hcard

theorem OMA.solution : OMA.R_oeis_a331921_c2_R1.H2 := by
  intro n hn
  refine ⟨2, ?_⟩
  dsimp only [Iso, tower]
  have hsub2 : Subsingleton (MulAut (MulAut (Multiplicative (ZMod n)))) := by
    rcases hn with rfl | rfl | rfl
    · exact subsingleton_aut_aut_zmod 3 (by decide)
    · exact subsingleton_aut_aut_zmod 4 (by decide)
    · exact subsingleton_aut_aut_zmod 6 (by decide)
  have hsub3 : Subsingleton (MulAut (MulAut (MulAut (Multiplicative (ZMod n))))) :=
    ⟨fun f g => MulEquiv.ext fun x => @Subsingleton.elim _ hsub2 (f x) (g x)⟩
  exact @iso_of_subsingleton _ _ (tower n (2 + 1)).2 (tower n 2).2 hsub3 hsub2
