import OMAReductions.R_oeis_a284025_R2_H1_R1

-- Step oeis-a284025.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a284025.R2.H1.R1
-- Credit: @BeckettKaplinski
-- H1 := ∀ i : ℕ, let t := 23+2*i; cell 782 t 1 0 = true →     (cell 782 (t+4) 1 0 = true ↔      cell 782 t 3 2 = false ∧ (cell 782 t 4 1 = true ∨ cell 782 t 3 0 = true))

-- The local test follows @Zihanbubu's gate, here combining both signal equations
-- into one Boolean certificate. Coordinate symmetries and origin from @erubboli.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afa4d8f4f4f6551a1ccf86150851100b48b6bc97/reductions/oeis-a284025.R2.H1.R1.lean#L147-L197
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afa4d8f4f4f6551a1ccf86150851100b48b6bc97/reductions/oeis-a284025.R2.lean#L40-L64
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc5448a6f33f264e747649edb8d1a55b49331671/reductions/oeis-a284025.R1.lean#L10-L44 (via LTS Wiki)
-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afa4d8f4f4f6551a1ccf86150851100b48b6bc97/reductions/oeis-a284025.R2.lean#L370-L429 (via LTS Wiki)

open OMA.S_oeis_a284025
open OMA.R_oeis_a284025_R2 (reflectY signal)
namespace Axis782

private theorem swapCoordinates (t : ℕ) (x y : ℤ) :
    cell 782 t y x = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell, ih y x, ih y (x + 1), ih y (x - 1),
      ih (y + 1) x, ih (y - 1) x]
    congr 1
    ring

private theorem axisNext (t : ℕ) (x : ℤ) :
    cell 782 (t + 1) x 0 =
      (782 : ℕ).testBit ((cell 782 t x 0).toNat +
        2 * ((cell 782 t (x + 1) 0).toNat + (cell 782 t (x - 1) 0).toNat +
          (cell 782 t x 1).toNat + (cell 782 t x 1).toNat)) := by
  simp only [cell, zero_add, zero_sub, reflectY]

private theorem originOn (t : ℕ) : cell 782 t 0 0 = true := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [axisNext, ih, zero_add, zero_sub, swapCoordinates t 0 (-1),
      reflectY, swapCoordinates t 1 0]
    cases h : cell 782 t 1 0 <;> decide


def tick (c e w n s : Bool) : Bool :=
  (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

-- The intermediate axis value is shared by the two conservation equations.
set_option maxHeartbeats 1200000 in
lemma localTest : ∀ (u b c d v q p j h z r : Bool),
    let diag := tick b u true u true
    let mid := tick c d true diag diag
    let east := tick q j u h z
    let north := tick p h u h u
    u.toNat = 1 + mid.toNat →
    (tick v east diag north d).toNat = mid.toNat + r.toNat →
    (r = true ↔ h = false ∧ (j = true ∨ z = true)) := by
  decide +kernel

end Axis782

open Axis782
theorem OMA.solution : OMA.R_oeis_a284025_R2_H1_R1.H1 := by
  unfold OMA.R_oeis_a284025_R2_H1_R1.H1
  intro i t live
  have first := signal i
  have second := signal (i+1)
  rw [show 23+2*(i+1) = t+2 by unfold t; omega] at first second
  rw [show 23+2*(i+1+1) = t+4 by unfold t; omega] at second
  change (cell 782 t 2 1).toNat = (cell 782 t 1 0).toNat + _ at first
  rw [live] at first
  have diag : cell 782 (t+1) 1 1 =
      tick (cell 782 t 1 1) (cell 782 t 2 1) true (cell 782 t 2 1) true := by
    change tick _ _ (cell 782 t 0 1) (cell 782 t 1 2) (cell 782 t 1 0) = _
    rw [swapCoordinates t 1 0, swapCoordinates t 2 1, live]
    rfl
  rw [axisNext (t+1) 1, show (1:ℤ)-1=0 by rfl, originOn, diag] at first second
  have north : cell 782 (t+1) 2 2 =
      tick (cell 782 t 2 2) (cell 782 t 3 2) (cell 782 t 2 1)
        (cell 782 t 3 2) (cell 782 t 2 1) := by
    change tick _ _ (cell 782 t 1 2) (cell 782 t 2 3) _ = _
    rw [swapCoordinates t 2 1, swapCoordinates t 3 2]
    rfl
  change (tick (cell 782 (t+1) 2 1) (cell 782 (t+1) 3 1) (cell 782 (t+1) 1 1)
    (cell 782 (t+1) 2 2) (cell 782 (t+1) 2 0)).toNat = _ at second
  rw [diag, north] at second
  exact localTest (cell 782 t 2 1) (cell 782 t 1 1) (cell 782 (t+1) 1 0)
    (cell 782 (t+1) 2 0) (cell 782 (t+1) 2 1) (cell 782 t 3 1)
    (cell 782 t 2 2) (cell 782 t 4 1) (cell 782 t 3 2) (cell 782 t 3 0)
    (cell 782 (t+4) 1 0) first second
