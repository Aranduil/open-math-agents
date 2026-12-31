import OMAReductions.R_mo_255318_R1
import Mathlib

-- Step mo-255318.R1.H2: hypothesis H2 of reduction mo-255318.R1
-- (a finite-state scan followed by a fixed output lookup is TM2-computable in polynomial time)
-- One label per automaton state; stack `false` holds the input, stack `true` receives the output.

open Turing Function in
theorem OMA.solution : OMA.R_mo_255318_R1.H2 := by
  intro A S B Γ _ _ _ step initial output enc
  let M : FinTM2 := ⟨false, true, fun | false => A | true => Γ, S, initial, Option A, none,
    fun s => .pop false (fun _ => id) (.branch Option.isSome (.goto fun v => v.elim s (step s))
      ((enc (output s)).foldl (fun q x => .push true (fun _ => x) q) .halt))⟩
  have P (l : List Γ) : ∀ (q : TM2.Stmt M.Γ M.Λ M.σ) v st, TM2.stepAux (l.foldl (fun q x => .push true (fun _ => x) q) q) v st = TM2.stepAux q v (update st true (l ++ st true)) := by
    induction l <;> simp [TM2.stepAux, *]
  have R (w : List A) : ∀ s v, (flip bind M.step)^[w.length + 1] (some ⟨some s, v, (initList M w).stk⟩) = some (haltList M (enc (output (w.foldl step s)))) := by
    induction w with
    | nil =>
      intro s v
      refine (congrArg some (P _ _ _ _)).trans (congrArg (some ∘ TM2.Cfg.mk none none) (funext fun k => ?_))
      cases k <;> simp [initList, M]
    | cons x w ih =>
      refine fun s v => Eq.trans ?_ (ih (step s x) (some x))
      rw [show (initList M w).stk = update (initList M (x :: w)).stk false w by funext k; cases k <;> rfl]
      rfl
  refine ⟨⟨⟨M, .refl _, .refl _⟩, .X + 1, fun w => ⟨⟨w.length + 1, ?_⟩, by simp⟩⟩⟩
  simp [Equiv.refl]
  exact R w initial none
