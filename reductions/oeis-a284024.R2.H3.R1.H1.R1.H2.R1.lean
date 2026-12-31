import OMAReductions.R_oeis_a284024_R2_H3_R1_H1_R1
import Mathlib

/-!
# Freezing a strip in Rule 782 with a single corner condition
Credit: @Zihanbubu. Source: https://oeis.org/A284024.
We use reflection, pairing and the clock theorem of @dchaplinsky.
Rows 0 through 5 of the window in columns 6 through 10 are
00000, 10101, 01010, 01010, 10001, 01010. Adjoin the diagonal
site (5,5). Every update is forced, regardless of the environment,
except at the last corner (10,5). There the only obstruction is
simultaneous occupation of two outside sites at even times.
This suffices even for the ancestor's infinite sampling condition.
-/

namespace OMA.R_oeis_a284024_R2_H3_R1_H1_R1_H2_R1
open OMA.S_oeis_a284024

private def strip (t : ℕ) : Prop :=
  cell 782 t 6 0 = false ∧
  cell 782 t 7 0 = false ∧
  cell 782 t 8 0 = false ∧
  cell 782 t 9 0 = false ∧
  cell 782 t 10 0 = false ∧
  cell 782 t 6 1 = true ∧
  cell 782 t 7 1 = false ∧
  cell 782 t 8 1 = true ∧
  cell 782 t 9 1 = false ∧
  cell 782 t 10 1 = true ∧
  cell 782 t 6 2 = false ∧
  cell 782 t 7 2 = true ∧
  cell 782 t 8 2 = false ∧
  cell 782 t 9 2 = true ∧
  cell 782 t 10 2 = false ∧
  cell 782 t 6 3 = false ∧
  cell 782 t 7 3 = true ∧
  cell 782 t 8 3 = false ∧
  cell 782 t 9 3 = true ∧
  cell 782 t 10 3 = false ∧
  cell 782 t 6 4 = true ∧
  cell 782 t 7 4 = false ∧
  cell 782 t 8 4 = false ∧
  cell 782 t 9 4 = false ∧
  cell 782 t 10 4 = true ∧
  cell 782 t 6 5 = false ∧
  cell 782 t 7 5 = true ∧
  cell 782 t 8 5 = false ∧
  cell 782 t 9 5 = true ∧
  cell 782 t 10 5 = false ∧
  cell 782 t 5 5 = false

def H1 : Prop := strip 29

def H2 : Prop := ∀ t : ℕ, 30 ≤ t → t % 2 = 0 →
  cell 782 t 11 5 = false ∨ cell 782 t 10 6 = false

-- Packed-grid method adapted from @dchaplinsky and @drdedge.
-- https://github.com/lefttosolve2/open-math-agents/pull/383125
-- https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284027.R3.lean#L86-L227
set_option maxHeartbeats 5000000 in
theorem tally : H1 := by
  let gate (x a b c d : ℕ) :=
    let any := a ||| b ||| c ||| d
    let many := (a &&& b) ||| (c &&& d) ||| ((a ||| b) &&& (c ||| d))
    (any ^^^ many) ||| (x ^^^ (x &&& any)) ||| (a &&& b &&& c &&& d)
  have bit_gate (x a b c d k : ℕ) :
      (gate x a b c d).testBit k = (782 : ℕ).testBit
        ((x.testBit k).toNat + 2*((a.testBit k).toNat + (b.testBit k).toNat +
         (c.testBit k).toNat + (d.testBit k).toNat)) := by
    simp only [gate, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    generalize x.testBit k = p
    generalize a.testBit k = q
    generalize b.testBit k = r
    generalize c.testBit k = s
    generalize d.testBit k = t
    revert p q r s t
    decide +kernel
  -- The dependency cone fits in rows of width 70, with the origin at bit 2059.
  let idx (i j : ℤ) := (2059 + i + 70*j).toNat
  let grid : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (2^2059)
    (fun _ x => gate x (x >>> 1) (x <<< 1) (x >>> 70) (x <<< 70))
  have packed (t : ℕ) (i j : ℤ)
      (hi : -29 + t ≤ i ∧ i + t ≤ 39) (hj : -29 + t ≤ j ∧ j + t ≤ 34) :
      (grid t).testBit (idx i j) = cell 782 t i j := by
    induction t generalizing i j with
    | zero =>
      change (2^2059 : ℕ).testBit (idx i j) = _
      rw [Nat.testBit_two_pow, cell]
      congr 1
      apply propext
      unfold idx
      omega
    | succ t ih =>
      change (gate (grid t) (grid t >>> 1) (grid t <<< 1)
        (grid t >>> 70) (grid t <<< 70)).testBit (idx i j) = _
      rw [bit_gate, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
        decide_eq_true (show idx i j ≥ 1 by unfold idx; omega),
        decide_eq_true (show idx i j ≥ 70 by unfold idx; omega),
        show 1 + idx i j = idx (i+1) j by unfold idx; omega,
        show 70 + idx i j = idx i (j+1) by unfold idx; omega,
        show idx i j - 1 = idx (i-1) j by unfold idx; omega,
        show idx i j - 70 = idx i (j-1) by unfold idx; omega,
        Bool.true_and, Bool.true_and, ih i j (by omega) (by omega),
        ih (i+1) j (by omega) (by omega), ih (i-1) j (by omega) (by omega),
        ih i (j+1) (by omega) (by omega), ih i (j-1) (by omega) (by omega), cell]
  simp (disch := decide) only [H1, strip, ← packed 29]
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem step (guard : H2) (t : ℕ) (ht : 29 ≤ t) (h : strip t) :
    strip (t + 1) := by
  obtain ⟨h60, h70, h80, h90, h100,
      h61, h71, h81, h91, h101,
      h62, h72, h82, h92, h102,
      h63, h73, h83, h93, h103,
      h64, h74, h84, h94, h104,
      h65, h75, h85, h95, h105,
      h55⟩ := h
  unfold strip
  repeat' apply And.intro
  · rw [cell]
    norm_num only
    rw [OMA.R_oeis_a284024_R2_H3_R1.cell_neg_j t 6 1, h60, h70, h61]
    cases cell 782 t 5 0 <;> rfl
  · rw [cell]
    norm_num only
    rw [OMA.R_oeis_a284024_R2_H3_R1.cell_neg_j t 7 1, h70, h80, h60, h71]
    rfl
  · rw [cell]
    norm_num only
    rw [OMA.R_oeis_a284024_R2_H3_R1.cell_neg_j t 8 1, h80, h90, h70, h81]
    rfl
  · rw [cell]
    norm_num only
    rw [OMA.R_oeis_a284024_R2_H3_R1.cell_neg_j t 9 1, h90, h100, h80, h91]
    rfl
  · rw [cell]
    norm_num only
    rw [OMA.R_oeis_a284024_R2_H3_R1.cell_neg_j t 10 1, h100, h90, h101]
    cases cell 782 t 11 0 <;> rfl
  · rw [cell]
    norm_num only
    rw [h61, h71, h62, h60]
    cases cell 782 t 5 1 <;> rfl
  · rw [cell]
    norm_num only
    rw [h71, h81, h61, h72, h70]
    rfl
  · rw [cell]
    norm_num only
    rw [h81, h91, h71, h82, h80]
    rfl
  · rw [cell]
    norm_num only
    rw [h91, h101, h81, h92, h90]
    rfl
  · rw [cell]
    norm_num only
    rw [h101, h91, h102, h100]
    cases cell 782 t 11 1 <;> rfl
  · rw [cell]
    norm_num only
    rw [h62, h72, h63, h61]
    cases cell 782 t 5 2 <;> rfl
  · rw [cell]
    norm_num only
    rw [h72, h82, h62, h73, h71]
    rfl
  · rw [cell]
    norm_num only
    rw [h82, h92, h72, h83, h81]
    rfl
  · rw [cell]
    norm_num only
    rw [h92, h102, h82, h93, h91]
    rfl
  · rw [cell]
    norm_num only
    rw [h102, h92, h103, h101]
    cases cell 782 t 11 2 <;> rfl
  · rw [cell]
    norm_num only
    rw [h63, h73, h64, h62]
    cases cell 782 t 5 3 <;> rfl
  · rw [cell]
    norm_num only
    rw [h73, h83, h63, h74, h72]
    rfl
  · rw [cell]
    norm_num only
    rw [h83, h93, h73, h84, h82]
    rfl
  · rw [cell]
    norm_num only
    rw [h93, h103, h83, h94, h92]
    rfl
  · rw [cell]
    norm_num only
    rw [h103, h93, h104, h102]
    cases cell 782 t 11 3 <;> rfl
  · rw [cell]
    norm_num only
    rw [h64, h74, h65, h63]
    cases cell 782 t 5 4 <;> rfl
  · rw [cell]
    norm_num only
    rw [h74, h84, h64, h75, h73]
    rfl
  · rw [cell]
    norm_num only
    rw [h84, h94, h74, h85, h83]
    rfl
  · rw [cell]
    norm_num only
    rw [h94, h104, h84, h95, h93]
    rfl
  · rw [cell]
    norm_num only
    rw [h104, h94, h105, h103]
    cases cell 782 t 11 4 <;> rfl
  · rw [cell]
    norm_num only
    rw [h65, h75, h55, h64]
    cases cell 782 t 6 6 <;> rfl
  · rw [cell]
    norm_num only
    rw [h75, h85, h65, h74]
    cases cell 782 t 7 6 <;> rfl
  · rw [cell]
    norm_num only
    rw [h85, h95, h75, h84]
    cases cell 782 t 8 6 <;> rfl
  · rw [cell]
    norm_num only
    rw [h95, h105, h85, h94]
    cases cell 782 t 9 6 <;> rfl
  · by_cases odd : t % 2 = 1
    · rw [OMA.R_oeis_a284024_R2_H3_R1.paired t 10 5 (by omega), h105]
    rw [cell]
    norm_num only
    rw [h105, h95, h104]
    rcases guard t (by omega) (by omega) with l | r
    · rw [l]; cases cell 782 t 10 6 <;> rfl
    · rw [r]; cases cell 782 t 11 5 <;> rfl
  · rw [cell]
    norm_num only
    rw [OMA.R_oeis_a284024_R2_H3_R1.cell_swap t 5 4, OMA.R_oeis_a284024_R2_H3_R1.cell_swap t 6 5, h55, h65]
    cases cell 782 t 5 4 <;> rfl

private theorem fixed (seed : H1) (guard : H2) (t : ℕ) (ht : 29 ≤ t) :
    strip t := by
  induction t, ht using Nat.le_induction with
  | base => exact seed
  | succ t ht ih => exact step guard t ht ih

theorem samples (seed : H1) (guard : H2) : OMA.R_oeis_a284024_R2.H3 := by
  apply OMA.R_oeis_a284024_R2_H3_R1.main
  · intro t ht _
    obtain ⟨h60, h70, h80, h90, h100,
      h61, h71, h81, h91, h101,
      h62, h72, h82, h92, h102,
      h63, h73, h83, h93, h103,
      h64, h74, h84, h94, h104,
      h65, h75, h85, h95, h105,
      h55⟩ := fixed seed guard t ht
    exact h83
  · intro t ht _
    obtain ⟨h60, h70, h80, h90, h100,
      h61, h71, h81, h91, h101,
      h62, h72, h82, h92, h102,
      h63, h73, h83, h93, h103,
      h64, h74, h84, h94, h104,
      h65, h75, h85, h95, h105,
      h55⟩ := fixed seed guard t ht
    exact h65
  · intro t ht _
    have aux (k : ℕ) (hk : 29 ≤ k) : cell 782 k 7 4 = false := by
      obtain ⟨h60, h70, h80, h90, h100,
      h61, h71, h81, h91, h101,
      h62, h72, h82, h92, h102,
      h63, h73, h83, h93, h103,
      h64, h74, h84, h94, h104,
      h65, h75, h85, h95, h105,
      h55⟩ := fixed seed guard k hk
      exact h74
    rw [aux t ht, aux (t+2) (by omega)]

theorem main : H1 → H2 → OMA.R_oeis_a284024_R2_H3_R1_H1_R1.H2 := by
  intro seed guard t ht _
  obtain ⟨h60, h70, h80, h90, h100,
      h61, h71, h81, h91, h101,
      h62, h72, h82, h92, h102,
      h63, h73, h83, h93, h103,
      h64, h74, h84, h94, h104,
      h65, h75, h85, h95, h105,
      h55⟩ := fixed seed guard t ht
  rw [h63, h74, h72, h103, h94, h92]
  decide


end OMA.R_oeis_a284024_R2_H3_R1_H1_R1_H2_R1
