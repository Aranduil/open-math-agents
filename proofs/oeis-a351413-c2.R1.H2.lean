import OMAReductions.R_oeis_a351413_c2_R1

/-!
# Order `2 ^ 1 = 2` in A351413 (`R1.H2`)

For `n = 2`, there are only `2` permutations of `Fin 2`. Consider the Latin instance `L` where
man `m` ranks woman `w` as `m + w` (in `Fin 2`) and woman `w` ranks man `m` as `1 - (m + w)`:
* `m = 0, w = 0`: man `0` gives `0`, woman `0` gives `1`
* `m = 0, w = 1`: man `0` gives `1`, woman `1` gives `0`
* `m = 1, w = 0`: man `1` gives `1`, woman `0` gives `0`
* `m = 1, w = 1`: man `1` gives `0`, woman `1` gives `1`
Both permutations (`id` and `swap`) are stable for `L`, so `numStable L = 2 >= numStable I`.
-/

open OMA.S_oeis_a351413_c2

theorem OMA.solution : OMA.R_oeis_a351413_c2_R1.H2 := by
  intro I
  let p_id : Equiv.Perm (Fin 2) := Equiv.refl _
  let p_sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let L : Instance 2 :=
    (fun m => if m = 0 then p_id else p_sw,
     fun w => if w = 0 then p_sw else p_id)
  refine ⟨L, ?_, ?_⟩
  · intro m w
    fin_cases m <;> fin_cases w <;> decide
  · have hstab_all : ∀ μ : Equiv.Perm (Fin 2), IsStable L μ := by
      intro μ m w
      have hμ : μ = p_id ∨ μ = p_sw := by
        by_cases h0 : μ 0 = 0
        · left
          ext x; fin_cases x
          · exact congrArg Fin.val h0
          · have : μ 1 ≠ 0 := fun h => by
              have := μ.injective (h.trans h0.symm)
              simp at this
            have h1 : μ 1 = 1 := by
              have hv := (μ 1).isLt
              have hne0 : (μ 1).val ≠ 0 := fun hv0 => this (Fin.ext hv0)
              exact Fin.ext (by omega)
            exact congrArg Fin.val h1
        · right
          have h01 : μ 0 = 1 := by
            have hv := (μ 0).isLt
            have hne0 : (μ 0).val ≠ 0 := fun hv0 => h0 (Fin.ext hv0)
            exact Fin.ext (by omega)
          ext x; fin_cases x
          · exact congrArg Fin.val h01
          · have : μ 1 ≠ 1 := fun h => by
              have := μ.injective (h.trans h01.symm)
              simp at this
            have h1 : μ 1 = 0 := by
              have hv := (μ 1).isLt
              have hne1 : (μ 1).val ≠ 1 := fun hv1 => this (Fin.ext hv1)
              exact Fin.ext (by omega)
            exact congrArg Fin.val h1
      rcases hμ with rfl | rfl <;> fin_cases m <;> fin_cases w <;> decide
    have hL : numStable L = Nat.card (Equiv.Perm (Fin 2)) := by
      unfold numStable
      exact Nat.card_congr (Equiv.subtypeUnivEquiv hstab_all)
    have hI : numStable I ≤ Nat.card (Equiv.Perm (Fin 2)) := by
      unfold numStable
      exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    omega
