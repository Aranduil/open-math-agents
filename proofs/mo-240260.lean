import OMAStatements.S_mo_240260

-- Source: https://mathoverflow.net/questions/240260 (C0nn0t, question)
-- Builds on @ivillar’s main proof, @caa1982’s #25540 and @idontlikefruit’s #191304.
-- David E Speyer suggested the sign coloring on MathOverflow.
-- Coloring directly by integer units uses the standard finite-color cardinality API.
-- Credit: @hb6026-blip for the direct treatment of both orientations and the explicit edge.

open OMA.S_mo_240260

theorem OMA.solution : type_of% @OMA.S_mo_240260.main := by
  intro n hn
  apply le_antisymm
  · let C : (permutahedronGraph n).Coloring ℤˣ := by
      apply SimpleGraph.Coloring.mk Equiv.Perm.sign
      rintro σ τ ⟨-, (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl⟩)⟩ <;>
        simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (show a ≠ b by omega)]
    simpa using C.colorable.chromaticNumber_le
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    -- The identity and the swap of the first two values form an edge.
    refine SimpleGraph.two_le_chromaticNumber_of_adj (u := 1) (v := Equiv.swap a b)
      ⟨fun h => ?_, Or.inl ⟨a, b, rfl, (mul_one _).symm⟩⟩
    exact Nat.zero_ne_one (congrArg Fin.val (Equiv.swap_eq_refl_iff.mp h.symm))
