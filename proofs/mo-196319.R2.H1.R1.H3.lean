import OMAReductions.R_mo_196319_R2_H1_R1

-- Credit: @grosslynne397-ai
-- Credit: @sashaMSU
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/409114
-- The quotient coloring equivalence uses the approach of #409115.

open Finset in
theorem OMA.solution : OMA.R_mo_196319_R2_H1_R1.H3 := by
  classical
  intro m E
  let bad (p : Fin m × Fin m) := univ.filter fun c : Fin m → Fin 10 => c p.1 = c p.2
  have clean : Nat.card {c : Fin m → Fin 10 // ∀ p ∈ E, c p.1 ≠ c p.2} =
      (E.inf fun p => (bad p)ᶜ).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext
    simp [mem_inf, bad]
  rw [clean, inclusion_exclusion_card_inf_compl]
  refine sum_congr rfl fun S _ => ?_
  let R := fun i j => (i,j) ∈ S
  have eq (c) : c ∈ S.inf bad ↔ ∀ i j, R i j → c i = c j := by
    simp [mem_inf, bad, R]
  let e : ↥(S.inf bad) ≃ (Quot R → Fin 10) :=
    { toFun := fun c => Quot.lift c.val ((eq _).mp c.property)
      invFun := fun f => ⟨f ∘ Quot.mk R, (eq _).mpr fun i j h => congrArg f (Quot.sound h)⟩
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun q => Quot.inductionOn q fun _ => rfl }
  congr 1
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.cast_pow]
  rfl
