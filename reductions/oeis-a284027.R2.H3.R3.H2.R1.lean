import OMAReductions.R_oeis_a284027_R2_H3_R3

-- Reduction oeis-a284027.R2.H3.R3.H2.R1 of step oeis-a284027.R2.H3.R3.H2
-- Credit: @sturdy4days. AI-assisted.
-- Rule 782 sequence by Robert Price, conjecture by Chai Wah Wu, formalized by @clementtrecourt.
-- Extends @qtyan0721's diagonal 22 patch, adapting the packed grid and local sweep.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e2463dc2f02f4d559ec544215d57a6246d7fa82e/reductions/oeis-a284027.R2.H3.R3.lean (via LTS Wiki)
-- Grid and axis certificates by @qu1r0ra and @eskrishnaram-ai.
-- Pairing follows @thehalvo, initial packing follows @dchaplinsky
-- and @drdedge via our four-step reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403994
-- Related work on diagonal 16 by @ipt01titus.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284025.R1.H1.R2.lean

/-!
# Two corners of a strip in Rule 782

At odd times from 53, ask that (17,8) not be lit together with either
(18,7) or (18,9), and that (18,15) and (17,16) not both be dark.
These three tests control a strip of 42 cells from time 52. Except at
(17,7), (17,9) and (17,15), no new information from outside is needed.
Reflection handles (16,16). The inner patch handles the bend at (14,6).

This simultaneously keeps (16,5) lit, (17,6) dark and (17,5) dark
from time 44. Thus it excludes both five-cell patterns in the parent,
and suffices for all three steps in the reduction of the axis formulas.
-/

namespace OMA.R_oeis_a284027_R2_H3_R3_H2_R1
open OMA.S_oeis_a284027 (cell)
open OMA.R_oeis_a284027_R2 (cell_swap cell_neg_j inv_base inv_step mid_step mid_base)
open OMA.R_oeis_a284027_R2_H3_R3
  (update_raw paired start step1 step2 step3 step4 step5 step6 step7 step8 step9 step10 protect)

def H1 : Prop := ∀ t : ℕ, 52 ≤ t → t % 2 = 1 →
    cell 782 t 17 8 = true → cell 782 t 18 7 = false

def H2 : Prop := ∀ t : ℕ, 52 ≤ t → t % 2 = 1 →
    cell 782 t 17 8 = true → cell 782 t 18 9 = false

def H3 : Prop := ∀ t : ℕ, 52 ≤ t → t % 2 = 1 →
    cell 782 t 18 15 = false → cell 782 t 17 16 = true

-- Packed-grid certificate adapted from @qtyan0721, using radius 73 for time 52.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e2463dc2f02f4d559ec544215d57a6246d7fa82e/reductions/oeis-a284027.R2.H3.R3.lean#L847-L917 (via LTS Wiki)
set_option maxHeartbeats 1100000 in
lemma initial :
    (∀ k : Fin 8, cell 782 (44+k.val) 17 5 = false ∧
      cell 782 (44+k.val) 16 5 = true ∧ cell 782 (44+k.val) 17 6 = false) ∧
    (cell 782 52 17 5 = false ∧
     cell 782 52 16 5 = true ∧
     cell 782 52 17 6 = false ∧
     cell 782 52 13 9 = false ∧
     cell 782 52 13 10 = true ∧
     cell 782 52 13 11 = false ∧
     cell 782 52 14 6 = true) ∧
    (cell 782 52 14 7 = false ∧
     cell 782 52 14 8 = false ∧
     cell 782 52 14 9 = true ∧
     cell 782 52 14 10 = false ∧
     cell 782 52 14 11 = true ∧
     cell 782 52 15 5 = false ∧
     cell 782 52 15 6 = false) ∧
    (cell 782 52 15 7 = true ∧
     cell 782 52 15 8 = true ∧
     cell 782 52 15 9 = false ∧
     cell 782 52 15 10 = false ∧
     cell 782 52 15 11 = false ∧
     cell 782 52 15 12 = true ∧
     cell 782 52 15 13 = false) ∧
    (cell 782 52 15 14 = true ∧
     cell 782 52 15 15 = false ∧
     cell 782 52 16 6 = true ∧
     cell 782 52 16 7 = false ∧
     cell 782 52 16 8 = false ∧
     cell 782 52 16 9 = true ∧
     cell 782 52 16 10 = false) ∧
    (cell 782 52 16 11 = false ∧
     cell 782 52 16 12 = false ∧
     cell 782 52 16 13 = false ∧
     cell 782 52 16 14 = false ∧
     cell 782 52 16 15 = false ∧
     cell 782 52 16 16 = false ∧
     cell 782 52 17 7 = true) ∧
    (cell 782 52 17 9 = false ∧
     cell 782 52 17 10 = true ∧
     cell 782 52 17 11 = false ∧
     cell 782 52 17 12 = true ∧
     cell 782 52 17 13 = false ∧
     cell 782 52 17 14 = true ∧
     cell 782 52 17 15 = false) := by
  let gate (x a b c d : ℕ) : ℕ :=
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

  let idx (n : ℕ) (i j : ℤ) := (n+i).toNat + (n+j).toNat * (2*n+1)
  let grid (n : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ)
    (1 <<< idx n 0 0) (fun _ x => gate x (x >>> 1) (x <<< 1) (x >>> (2*n+1)) (x <<< (2*n+1)))
  have gz (n : ℕ) : grid n 0 = 1 <<< idx n 0 0 := rfl
  have gs (n t : ℕ) : grid n (t+1) = gate (grid n t) (grid n t >>> 1) (grid n t <<< 1)
      (grid n t >>> (2*n+1)) (grid n t <<< (2*n+1)) := rfl
  have exact_grid (n t : ℕ) (i j : ℤ)
      (hi : - (n : ℤ) + t ≤ i ∧ i + t ≤ n)
      (hj : - (n : ℤ) + t ≤ j ∧ j + t ≤ n) :
      (grid n t).testBit (idx n i j) = cell 782 t i j := by
    induction t generalizing i j with
    | zero =>
      rw [gz, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, cell]
      congr 1
      apply propext
      unfold idx
      have h : (n+i).toNat ≤ 2*n := by omega
      constructor
      · intro e
        have eq : (n+j).toNat = (n+(0:ℤ)).toNat := by
          rcases lt_trichotomy (n+j).toNat (n+(0:ℤ)).toNat with l|l|l
          · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
          · exact l
          · have := Nat.mul_le_mul_right (2*n+1) (Nat.succ_le_of_lt l)
            rw [Nat.succ_mul] at this
            omega
        rw [eq] at e
        omega
      · rintro ⟨rfl,rfl⟩
        rfl
    | succ t ih =>
      have v : (n+j).toNat = (n+(j-1)).toNat + 1 := by omega
      have w : (n+(j+1)).toNat = (n+j).toNat + 1 := by omega
      have e : idx n i j = idx n i (j-1) + (2*n+1) := by
        unfold idx
        rw [v, Nat.add_mul, one_mul, add_assoc]
      have f : 2*n+1 + idx n i j = idx n i (j+1) := by
        unfold idx
        rw [w, Nat.add_mul, one_mul]
        omega
      have g : 1 + idx n i j = idx n (i+1) j := by unfold idx; omega
      have h : idx n i j = idx n (i-1) j + 1 := by unfold idx; omega
      rw [gs]
      rw [bit_gate, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, g, f,
        decide_eq_true (show idx n i j ≥ 1 by omega),
        decide_eq_true (show idx n i j ≥ 2*n+1 by omega),
        show idx n i j - 1 = idx n (i-1) j by omega,
        show idx n i j - (2*n+1) = idx n i (j-1) by omega,
        Bool.true_and, Bool.true_and, ih i j (by omega) (by omega),
        ih (i+1) j (by omega) (by omega), ih (i-1) j (by omega) (by omega),
        ih i (j+1) (by omega) (by omega), ih i (j-1) (by omega) (by omega), cell]
  constructor
  · intro k
    rw [← exact_grid 73 (44+k.val) 17 5 (by omega) (by omega),
      ← exact_grid 73 (44+k.val) 16 5 (by omega) (by omega),
      ← exact_grid 73 (44+k.val) 17 6 (by omega) (by omega)]
    revert k
    decide +kernel
  · have tab : (fun i j : Fin 21 => cell 782 52 (i.val : ℤ) (j.val : ℤ)) =
        (fun i j : Fin 21 => (grid 73 52).testBit (idx 73 i.val j.val)) := by
      funext i j
      exact (exact_grid 73 52 _ _ (by omega) (by omega)).symm
    let mask (v : Fin 21 → Fin 21 → Bool) : Prop :=
     (v 17 5 = false ∧
      v 16 5 = true ∧
      v 17 6 = false ∧
      v 13 9 = false ∧
      v 13 10 = true ∧
      v 13 11 = false ∧
      v 14 6 = true) ∧
     (v 14 7 = false ∧
      v 14 8 = false ∧
      v 14 9 = true ∧
      v 14 10 = false ∧
      v 14 11 = true ∧
      v 15 5 = false ∧
      v 15 6 = false) ∧
     (v 15 7 = true ∧
      v 15 8 = true ∧
      v 15 9 = false ∧
      v 15 10 = false ∧
      v 15 11 = false ∧
      v 15 12 = true ∧
      v 15 13 = false) ∧
     (v 15 14 = true ∧
      v 15 15 = false ∧
      v 16 6 = true ∧
      v 16 7 = false ∧
      v 16 8 = false ∧
      v 16 9 = true ∧
      v 16 10 = false) ∧
     (v 16 11 = false ∧
      v 16 12 = false ∧
      v 16 13 = false ∧
      v 16 14 = false ∧
      v 16 15 = false ∧
      v 16 16 = false ∧
      v 17 7 = true) ∧
     (v 17 9 = false ∧
      v 17 10 = true ∧
      v 17 11 = false ∧
      v 17 12 = true ∧
      v 17 13 = false ∧
      v 17 14 = true ∧
      v 17 15 = false)
    change mask (fun i j : Fin 21 => cell 782 52 (i.val : ℤ) (j.val : ℤ))
    rw [tab]
    unfold mask
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    all_goals decide +kernel

-- The only extra information used by this local step is on three pairs.
set_option maxHeartbeats 1200000 in
lemma strip (h₁ : H1) (h₂ : H2) (h₃ : H3) (t : ℕ) (ht : 52 ≤ t)
    (v19_4 : cell 782 t 15 4 = true)
    (v20_4 : cell 782 t 16 4 = false)
    (v21_4 : cell 782 t 17 4 = true)
    (v21_9 : cell 782 t 12 9 = false)
    (v22_10 : cell 782 t 12 10 = true)
    (v23_11 : cell 782 t 12 11 = false)
    (sideA : cell 782 t 14 5 = true → cell 782 t 13 6 = false) :
    let Band (t : ℕ) : Prop :=
     (cell 782 t 17 5 = false ∧
      cell 782 t 16 5 = true ∧
      cell 782 t 17 6 = false ∧
      cell 782 t 13 9 = false ∧
      cell 782 t 13 10 = true ∧
      cell 782 t 13 11 = false ∧
      cell 782 t 14 6 = true) ∧
     (cell 782 t 14 7 = false ∧
      cell 782 t 14 8 = false ∧
      cell 782 t 14 9 = true ∧
      cell 782 t 14 10 = false ∧
      cell 782 t 14 11 = true ∧
      cell 782 t 15 5 = false ∧
      cell 782 t 15 6 = false) ∧
     (cell 782 t 15 7 = true ∧
      cell 782 t 15 8 = true ∧
      cell 782 t 15 9 = false ∧
      cell 782 t 15 10 = false ∧
      cell 782 t 15 11 = false ∧
      cell 782 t 15 12 = true ∧
      cell 782 t 15 13 = false) ∧
     (cell 782 t 15 14 = true ∧
      cell 782 t 15 15 = false ∧
      cell 782 t 16 6 = true ∧
      cell 782 t 16 7 = false ∧
      cell 782 t 16 8 = false ∧
      cell 782 t 16 9 = true ∧
      cell 782 t 16 10 = false) ∧
     (cell 782 t 16 11 = false ∧
      cell 782 t 16 12 = false ∧
      cell 782 t 16 13 = false ∧
      cell 782 t 16 14 = false ∧
      cell 782 t 16 15 = false ∧
      cell 782 t 16 16 = false ∧
      cell 782 t 17 7 = true) ∧
     (cell 782 t 17 9 = false ∧
      cell 782 t 17 10 = true ∧
      cell 782 t 17 11 = false ∧
      cell 782 t 17 12 = true ∧
      cell 782 t 17 13 = false ∧
      cell 782 t 17 14 = true ∧
      cell 782 t 17 15 = false)
    Band t → Band (t+1) := by
  intro Band b
  obtain ⟨⟨b17_5, b16_5, b17_6, b13_9, b13_10, b13_11, b14_6⟩,
    ⟨b14_7, b14_8, b14_9, b14_10, b14_11, b15_5, b15_6⟩,
    ⟨b15_7, b15_8, b15_9, b15_10, b15_11, b15_12, b15_13⟩,
    ⟨b15_14, b15_15, b16_6, b16_7, b16_8, b16_9, b16_10⟩,
    ⟨b16_11, b16_12, b16_13, b16_14, b16_15, b16_16, b17_7⟩,
    ⟨b17_9, b17_10, b17_11, b17_12, b17_13, b17_14, b17_15⟩⟩ := b
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b17_5, b16_5, b17_6, v21_4]
    cases cell 782 t 18 5 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b16_5, b17_5, b15_5, b16_6, v20_4]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b17_6, b16_6, b17_7, b17_5]
    cases cell 782 t 18 6 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b13_9, b14_9, v21_9, b13_10]
    cases cell 782 t 13 8 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b13_10, b14_10, v22_10, b13_11, b13_9]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b13_11, b14_11, v23_11, b13_10]
    cases cell 782 t 13 12 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b14_6, b15_6, b14_7]
    revert sideA
    cases cell 782 t 13 6 <;> cases cell 782 t 14 5 <;> decide
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b14_7, b15_7, b14_8, b14_6]
    cases cell 782 t 13 7 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b14_8, b15_8, b14_9, b14_7]
    cases cell 782 t 13 8 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b14_9, b15_9, b13_9, b14_10, b14_8]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b14_10, b15_10, b13_10, b14_11, b14_9]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b14_11, b15_11, b13_11, b14_10]
    cases cell 782 t 14 12 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b15_5, b16_5, b15_6, v19_4]
    cases cell 782 t 14 5 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b15_6, b16_6, b14_6, b15_7, b15_5]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b15_7, b16_7, b14_7, b15_8, b15_6]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b15_8, b16_8, b14_8, b15_9, b15_7]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b15_9, b16_9, b14_9, b15_10, b15_8]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b15_10, b16_10, b14_10, b15_11, b15_9]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b15_11, b16_11, b14_11, b15_12, b15_10]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b15_12, b16_12, b15_13, b15_11]
    cases cell 782 t 14 12 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b15_13, b16_13, b15_14, b15_12]
    cases cell 782 t 14 13 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b15_14, b16_14, b15_15, b15_13]
    cases cell 782 t 14 14 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b15_15, cell_swap t 15 14, cell_swap t 16 15, b16_15, b15_14]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b16_6, b17_6, b15_6, b16_7, b16_5]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b16_7, b17_7, b15_7, b16_8, b16_6]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b16_8, b15_8, b16_9, b16_7]
    cases cell 782 t 17 8 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b16_9, b17_9, b15_9, b16_10, b16_8]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b16_10, b17_10, b15_10, b16_11, b16_9]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b16_11, b17_11, b15_11, b16_12, b16_10]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b16_12, b17_12, b15_12, b16_13, b16_11]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b16_13, b17_13, b15_13, b16_14, b16_12]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b16_14, b17_14, b15_14, b16_15, b16_13]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b16_15, b17_15, b15_15, b16_16, b16_14]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b16_16, cell_swap t 16 15, cell_swap t 17 16, b16_15]
    cases cell 782 t 17 16 <;> rfl
  · by_cases ho : t % 2 = 1
    · have edge := h₁ t ht ho
      rw [update_raw]
      simp only [Int.reduceAdd, Int.reduceSub, b17_7, b16_7, b17_6]
      revert edge
      cases cell 782 t 18 7 <;> cases cell 782 t 17 8 <;> decide
    · rw [paired t 17 7 (by omega)]
      exact b17_7
  · by_cases ho : t % 2 = 1
    · have edge := h₂ t ht ho
      rw [update_raw]
      simp only [Int.reduceAdd, Int.reduceSub, b17_9, b16_9, b17_10]
      revert edge
      cases cell 782 t 18 9 <;> cases cell 782 t 17 8 <;> decide
    · rw [paired t 17 9 (by omega)]
      exact b17_9
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b17_10, b16_10, b17_11, b17_9]
    cases cell 782 t 18 10 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b17_11, b16_11, b17_12, b17_10]
    cases cell 782 t 18 11 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b17_12, b16_12, b17_13, b17_11]
    cases cell 782 t 18 12 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b17_13, b16_13, b17_14, b17_12]
    cases cell 782 t 18 13 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, b17_14, b16_14, b17_15, b17_13]
    cases cell 782 t 18 14 <;> rfl
  · by_cases ho : t % 2 = 1
    · have edge := h₃ t ht ho
      rw [update_raw]
      simp only [Int.reduceAdd, Int.reduceSub, b17_15, b16_15, b17_14]
      revert edge
      cases cell 782 t 18 15 <;> cases cell 782 t 17 16 <;> decide
    · rw [paired t 17 15 (by omega)]
      exact b17_15

-- Adapt the local links to a single supplied next value.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e2463dc2f02f4d559ec544215d57a6246d7fa82e/reductions/oeis-a284027.R2.H3.R3.lean#L710-L743 (via LTS Wiki)
lemma localLinks (t : ℕ) (dark : cell 782 (t+1) 17 5 = false)
    (v17_4 : cell 782 t 13 4 = false) (v17_5 : cell 782 t 12 5 = false)
    (v18_4 : cell 782 t 14 4 = false) (v18_5 : cell 782 t 13 5 = true)
    (v18_6 : cell 782 t 12 6 = true)
    (v20_3 : cell 782 t 17 3 = false) (v20_4 : cell 782 t 16 4 = false)
    (v21_4 : cell 782 t 17 4 = true)
    (sideA : cell 782 t 14 5 = true → cell 782 t 13 6 = false)
    (sideB : cell 782 t 18 4 = true → cell 782 t 17 5 = false) :
    cell 782 (t+1) 13 5 = true ∧ cell 782 (t+1) 17 4 = true ∧
    (cell 782 (t+1) 14 5 = true → cell 782 (t+1) 13 6 = false) ∧
    (cell 782 (t+1) 18 4 = true → cell 782 (t+1) 17 5 = false) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v18_5, v17_4, v17_5]
    revert sideA
    cases cell 782 t 14 5 <;> cases cell 782 t 13 6 <;> decide
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v21_4, v20_3, v20_4]
    revert sideB
    cases cell 782 t 18 4 <;> cases cell 782 t 17 5 <;> decide
  · simp only [update_raw, Int.reduceAdd, Int.reduceSub, v18_4, v18_5, v18_6]
    generalize cell 782 t 14 5 = p
    generalize cell 782 t 13 6 = q
    generalize cell 782 t 15 5 = x
    generalize cell 782 t 14 6 = y
    generalize cell 782 t 13 7 = k
    revert p q x y k
    decide +kernel
  · exact fun _ => dark

-- Simultaneous induction, adapting @qtyan0721’s sweep and protect.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e2463dc2f02f4d559ec544215d57a6246d7fa82e/reductions/oeis-a284027.R2.H3.R3.lean#L1043-L1514 (via LTS Wiki)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2500 in
lemma traces (h₁ : H1) (h₂ : H2) (h₃ : H3) {Edge : ℕ → Prop}
    (base : Edge 22) (advance : ∀ t, 22 ≤ t → Edge t → Edge (t+1))
    (move : ∀ t, Edge t → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false) →
      cell 782 t 2 0 = false → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ (t+1) + 1 → cell 782 (t+1) x 0 = false))
    (middle22 : ∀ x : ℕ, 3 ≤ x → x + 17 ≤ 22 + 1 → cell 782 22 x 0 = false) :
    ∀ t : ℕ, 44 ≤ t → cell 782 t 17 5 = false ∧
      cell 782 t 16 5 = true ∧ cell 782 t 17 6 = false := by
  let Mid (t : ℕ) : Prop := ∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false
  let Patch (t : ℕ) : Prop :=
     (cell 782 t 2 1 = true ∧
      cell 782 t 3 1 = false ∧
      cell 782 t 2 2 = false ∧
      cell 782 t 4 1 = true ∧
      cell 782 t 3 2 = false ∧
      cell 782 t 5 1 = false ∧
      cell 782 t 4 2 = false ∧
      cell 782 t 3 3 = false ∧
      cell 782 t 6 1 = true) ∧
     (cell 782 t 5 2 = true ∧
      cell 782 t 4 3 = true ∧
      cell 782 t 7 1 = false ∧
      cell 782 t 6 2 = false ∧
      cell 782 t 5 3 = false ∧
      cell 782 t 8 1 = true ∧
      cell 782 t 7 2 = true ∧
      cell 782 t 6 3 = false ∧
      cell 782 t 9 1 = false) ∧
     (cell 782 t 8 2 = false ∧
      cell 782 t 7 3 = true ∧
      cell 782 t 6 4 = true ∧
      cell 782 t 5 5 = false ∧
      cell 782 t 10 1 = true ∧
      cell 782 t 9 2 = true ∧
      cell 782 t 8 3 = false ∧
      cell 782 t 7 4 = false ∧
      cell 782 t 6 5 = false) ∧
     (cell 782 t 11 1 = true ∧
      cell 782 t 10 2 = false ∧
      cell 782 t 9 3 = true ∧
      cell 782 t 8 4 = false ∧
      cell 782 t 7 5 = true ∧
      cell 782 t 6 6 = true ∧
      cell 782 t 12 1 = false ∧
      cell 782 t 11 2 = false ∧
      cell 782 t 10 3 = false) ∧
     (cell 782 t 9 4 = false ∧
      cell 782 t 8 5 = false ∧
      cell 782 t 7 6 = false ∧
      cell 782 t 13 1 = true ∧
      cell 782 t 12 2 = true ∧
      cell 782 t 11 3 = true ∧
      cell 782 t 10 4 = true ∧
      cell 782 t 9 5 = true ∧
      cell 782 t 8 6 = true) ∧
     (cell 782 t 7 7 = false ∧
      cell 782 t 14 1 = true ∧
      cell 782 t 13 2 = false ∧
      cell 782 t 11 4 = false ∧
      cell 782 t 10 5 = false ∧
      cell 782 t 9 6 = false ∧
      cell 782 t 8 7 = false ∧
      cell 782 t 15 1 = false ∧
      cell 782 t 14 2 = false) ∧
     (cell 782 t 12 4 = true ∧
      cell 782 t 11 5 = false ∧
      cell 782 t 10 6 = true ∧
      cell 782 t 9 7 = false ∧
      cell 782 t 8 8 = true ∧
      cell 782 t 16 1 = true ∧
      cell 782 t 15 2 = true ∧
      cell 782 t 14 3 = true ∧
      cell 782 t 13 4 = false) ∧
     (cell 782 t 12 5 = false ∧
      cell 782 t 11 6 = false ∧
      cell 782 t 10 7 = false ∧
      cell 782 t 9 8 = false ∧
      cell 782 t 17 1 = false ∧
      cell 782 t 16 2 = false ∧
      cell 782 t 15 3 = false ∧
      cell 782 t 14 4 = false ∧
      cell 782 t 13 5 = true) ∧
     (cell 782 t 12 6 = true ∧
      cell 782 t 11 7 = false ∧
      cell 782 t 10 8 = true ∧
      cell 782 t 9 9 = true ∧
      cell 782 t 17 2 = true ∧
      cell 782 t 16 3 = false ∧
      cell 782 t 15 4 = true ∧
      cell 782 t 12 7 = false ∧
      cell 782 t 11 8 = false) ∧
     (cell 782 t 10 9 = false ∧
      cell 782 t 17 3 = false ∧
      cell 782 t 16 4 = false ∧
      cell 782 t 12 8 = true ∧
      cell 782 t 11 9 = false ∧
      cell 782 t 10 10 = false ∧
      cell 782 t 17 4 = true ∧
      cell 782 t 12 9 = false ∧
      cell 782 t 11 10 = false) ∧
     (cell 782 t 12 10 = true ∧
      cell 782 t 11 11 = true ∧
      cell 782 t 12 11 = false ∧
      cell 782 t 12 12 = false) ∧
     (cell 782 t 14 5 = true → cell 782 t 13 6 = false) ∧
     (cell 782 t 18 4 = true → cell 782 t 17 5 = false)
  let Band (t : ℕ) : Prop :=
     (cell 782 t 17 5 = false ∧
      cell 782 t 16 5 = true ∧
      cell 782 t 17 6 = false ∧
      cell 782 t 13 9 = false ∧
      cell 782 t 13 10 = true ∧
      cell 782 t 13 11 = false ∧
      cell 782 t 14 6 = true) ∧
     (cell 782 t 14 7 = false ∧
      cell 782 t 14 8 = false ∧
      cell 782 t 14 9 = true ∧
      cell 782 t 14 10 = false ∧
      cell 782 t 14 11 = true ∧
      cell 782 t 15 5 = false ∧
      cell 782 t 15 6 = false) ∧
     (cell 782 t 15 7 = true ∧
      cell 782 t 15 8 = true ∧
      cell 782 t 15 9 = false ∧
      cell 782 t 15 10 = false ∧
      cell 782 t 15 11 = false ∧
      cell 782 t 15 12 = true ∧
      cell 782 t 15 13 = false) ∧
     (cell 782 t 15 14 = true ∧
      cell 782 t 15 15 = false ∧
      cell 782 t 16 6 = true ∧
      cell 782 t 16 7 = false ∧
      cell 782 t 16 8 = false ∧
      cell 782 t 16 9 = true ∧
      cell 782 t 16 10 = false) ∧
     (cell 782 t 16 11 = false ∧
      cell 782 t 16 12 = false ∧
      cell 782 t 16 13 = false ∧
      cell 782 t 16 14 = false ∧
      cell 782 t 16 15 = false ∧
      cell 782 t 16 16 = false ∧
      cell 782 t 17 7 = true) ∧
     (cell 782 t 17 9 = false ∧
      cell 782 t 17 10 = true ∧
      cell 782 t 17 11 = false ∧
      cell 782 t 17 12 = true ∧
      cell 782 t 17 13 = false ∧
      cell 782 t 17 14 = true ∧
      cell 782 t 17 15 = false)
  let Trace (t : ℕ) : Prop := cell 782 t 17 5 = false ∧ cell 782 t 16 5 = true ∧
    cell 782 t 17 6 = false ∧ (52 ≤ t → Band t)
  have readBand (t : ℕ) (b : Band t) : Trace t :=
    ⟨b.1.1, b.1.2.1, b.1.2.2.1, fun _ => b⟩
  have short (t : ℕ) (lo : 44 ≤ t) (hi : t ≤ 52) : Trace t := by
    by_cases h : t = 52
    · subst t
      exact readBand 52 initial.2
    · have w := initial.1 ⟨t-44, by omega⟩
      change cell 782 (44+(t-44)) 17 5 = false ∧ cell 782 (44+(t-44)) 16 5 = true ∧
        cell 782 (44+(t-44)) 17 6 = false at w
      rw [show 44+(t-44) = t by omega] at w
      exact ⟨w.1, w.2.1, w.2.2, fun hp => (h (by omega)).elim⟩
  have grow (t : ℕ) (ht : 44 ≤ t) (zero : cell 782 t 2 0 = false) (mid : Mid t)
      (p : Patch t) (r : Trace t) : Patch (t+1) ∧ Trace (t+1) := by
    obtain ⟨⟨v3_1, v4_1, v4_2, v5_1, v5_2, v6_1, v6_2, v6_3, v7_1⟩,
      ⟨v7_2, v7_3, v8_1, v8_2, v8_3, v9_1, v9_2, v9_3, v10_1⟩,
      ⟨v10_2, v10_3, v10_4, v10_5, v11_1, v11_2, v11_3, v11_4, v11_5⟩,
      ⟨v12_1, v12_2, v12_3, v12_4, v12_5, v12_6, v13_1, v13_2, v13_3⟩,
      ⟨v13_4, v13_5, v13_6, v14_1, v14_2, v14_3, v14_4, v14_5, v14_6⟩,
      ⟨v14_7, v15_1, v15_2, v15_4, v15_5, v15_6, v15_7, v16_1, v16_2⟩,
      ⟨v16_4, v16_5, v16_6, v16_7, v16_8, v17_1, v17_2, v17_3, v17_4⟩,
      ⟨v17_5, v17_6, v17_7, v17_8, v18_1, v18_2, v18_3, v18_4, v18_5⟩,
      ⟨v18_6, v18_7, v18_8, v18_9, v19_2, v19_3, v19_4, v19_7, v19_8⟩,
      ⟨v19_9, v20_3, v20_4, v20_8, v20_9, v20_10, v21_4, v21_9, v21_10⟩,
      ⟨v22_10, v22_11, v23_11, v24_12⟩, sideA, sideB⟩ := p
    have nextTrace : Trace (t+1) := by
      by_cases ht' : 52 ≤ t
      · exact readBand _ (strip h₁ h₂ h₃ t ht' v19_4 v20_4 v21_4 v21_9 v22_10 v23_11 sideA (r.2.2.2 ht'))
      · exact short _ (by omega) (by omega)
    refine ⟨?_, nextTrace⟩
    have v2_0 : cell 782 t 2 0 = false := zero
    have v3_0 : cell 782 t 3 0 = false := mid 3 (by decide) (by omega)
    have v4_0 : cell 782 t 4 0 = false := mid 4 (by decide) (by omega)
    have v5_0 : cell 782 t 5 0 = false := mid 5 (by decide) (by omega)
    have v6_0 : cell 782 t 6 0 = false := mid 6 (by decide) (by omega)
    have v7_0 : cell 782 t 7 0 = false := mid 7 (by decide) (by omega)
    have v8_0 : cell 782 t 8 0 = false := mid 8 (by decide) (by omega)
    have v9_0 : cell 782 t 9 0 = false := mid 9 (by decide) (by omega)
    have v10_0 : cell 782 t 10 0 = false := mid 10 (by decide) (by omega)
    have v11_0 : cell 782 t 11 0 = false := mid 11 (by decide) (by omega)
    have v12_0 : cell 782 t 12 0 = false := mid 12 (by decide) (by omega)
    have v13_0 : cell 782 t 13 0 = false := mid 13 (by decide) (by omega)
    have v14_0 : cell 782 t 14 0 = false := mid 14 (by decide) (by omega)
    have v15_0 : cell 782 t 15 0 = false := mid 15 (by decide) (by omega)
    have v16_0 : cell 782 t 16 0 = false := mid 16 (by decide) (by omega)
    have v17_0 : cell 782 t 17 0 = false := mid 17 (by decide) (by omega)
    obtain ⟨n3_1, n4_1, n4_2, n5_1, n5_2, n6_1, n6_2, n6_3, n7_1, n7_2⟩ :=
      step1 t v3_1 v2_0 v4_1 v4_2 v3_0 v5_1 v5_2 v4_0 v6_1 v6_2 v6_3
        v5_0 v7_1 v7_2 v7_3 v6_0 v8_1 v8_2 v8_3
    obtain ⟨n7_3, n8_1, n8_2, n8_3, n9_1, n9_2, n9_3, n10_1, n10_2, n10_3⟩ :=
      step2 t v7_3 v6_2 v6_3 v8_3 v8_1 v7_0 v7_1 v9_1 v9_2 v8_2 v7_2
        v9_3 v8_0 v10_1 v10_2 v10_3 v10_4 v9_0 v11_1 v11_2 v11_3 v11_4
    obtain ⟨n10_4, n10_5, n11_1, n11_2, n11_3, n11_4, n11_5, n12_1, n12_2, n12_3⟩ :=
      step3 t v10_4 v9_3 v11_4 v11_5 v10_5 v11_1 v10_0 v10_1 v12_1 v12_2 v11_2
        v10_2 v12_3 v11_3 v10_3 v12_4 v12_5 v12_6 v11_0 v13_1 v13_2 v13_3 v13_4
    obtain ⟨n12_4, n12_5, n12_6, n13_1, n13_2, n13_3, n13_4, n13_5, n13_6, n14_1⟩ :=
      step4 t v12_4 v11_3 v11_4 v13_4 v13_5 v12_5 v11_5 v13_6 v12_6 v13_1 v12_0
        v12_1 v14_1 v14_2 v13_2 v12_2 v14_3 v13_3 v12_3 v14_4 v14_5 v14_6 v14_7 v13_0 v15_1 v15_2
    obtain ⟨n14_2, n14_3, n14_4, n14_5, n14_6, n14_7, n15_1, n15_2, n15_4, n15_5⟩ :=
      step5 t v14_2 v13_1 v13_2 v15_2 v14_3 v13_3 v15_4 v14_4 v13_4 v15_5 v14_5
        v13_5 v15_6 v14_6 v13_6 v15_7 v14_7 v15_1 v14_0 v14_1 v16_1 v16_2 v16_4 v16_5 v16_6
    obtain ⟨n15_6, n15_7, n16_1, n16_2, n16_4, n16_5, n16_6, n16_7, n16_8, n17_1⟩ :=
      step6 t v15_6 v14_5 v14_6 v16_6 v16_7 v15_7 v14_7 v16_8 v16_1 v15_0 v15_1
        v17_1 v17_2 v16_2 v15_2 v17_3 v16_4 v15_4 v17_4 v17_5 v16_5 v15_5 v17_6 v17_7 v17_8 v16_0 v18_1 v18_2
    obtain ⟨n17_2, n17_3, n17_4, n17_5, n17_6, n17_7, n17_8, n18_1, n18_2, n18_3⟩ :=
      step7 t v17_2 v16_1 v16_2 v18_2 v18_3 v17_3 v18_4 v17_4 v16_4 v18_5 v17_5
        v16_5 v18_6 v17_6 v16_6 v18_7 v17_7 v16_7 v18_8 v17_8 v16_8 v18_9 v18_1 v17_0 v17_1 v19_2 v19_3 v19_4
    obtain ⟨n18_4, n18_6, n18_7, n18_8, n18_9, n19_2, n19_3, n19_4, n19_7, n19_8⟩ :=
      step8 t v18_4 v17_3 v17_4 v19_4 v18_6 v17_5 v17_6 v19_7 v18_7 v17_7 v19_8
        v18_8 v17_8 v19_9 v18_9 v19_2 v18_1 v18_2 v20_3 v19_3 v18_3 v20_4 v20_8 v20_9
    obtain ⟨n19_9, n20_3, n20_4, n20_8, n20_9, n20_10, n21_9, n21_10, n22_10, n22_11⟩ :=
      step9 t v19_9 v18_8 v18_9 v20_9 v20_10 v20_3 v19_2 v19_3 v21_4 v20_4 v19_4
        v20_8 v19_7 v19_8 v21_9 v21_10 v22_10 v22_11 v23_11
    obtain ⟨n23_11, n24_12⟩ :=
      step10 t v23_11 v22_10 v22_11 v24_12
    obtain ⟨n18_5,n21_4,na,nb⟩ :=
      localLinks t nextTrace.1 v17_4 v17_5 v18_4 v18_5 v18_6 v20_3 v20_4 v21_4 sideA sideB
    exact ⟨⟨n3_1,n4_1,n4_2,n5_1,n5_2,n6_1,n6_2,n6_3,n7_1⟩,
      ⟨n7_2,n7_3,n8_1,n8_2,n8_3,n9_1,n9_2,n9_3,n10_1⟩,
      ⟨n10_2,n10_3,n10_4,n10_5,n11_1,n11_2,n11_3,n11_4,n11_5⟩,
      ⟨n12_1,n12_2,n12_3,n12_4,n12_5,n12_6,n13_1,n13_2,n13_3⟩,
      ⟨n13_4,n13_5,n13_6,n14_1,n14_2,n14_3,n14_4,n14_5,n14_6⟩,
      ⟨n14_7,n15_1,n15_2,n15_4,n15_5,n15_6,n15_7,n16_1,n16_2⟩,
      ⟨n16_4,n16_5,n16_6,n16_7,n16_8,n17_1,n17_2,n17_3,n17_4⟩,
      ⟨n17_5,n17_6,n17_7,n17_8,n18_1,n18_2,n18_3,n18_4,n18_5⟩,
      ⟨n18_6,n18_7,n18_8,n18_9,n19_2,n19_3,n19_4,n19_7,n19_8⟩,
      ⟨n19_9,n20_3,n20_4,n20_8,n20_9,n20_10,n21_4,n21_9,n21_10⟩,
      ⟨n22_10,n22_11,n23_11,n24_12⟩,na,nb⟩
  have early (k : ℕ) (hk : 22 ≤ k) (hle : k ≤ 44) : Edge k ∧ Mid k := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨base,middle22⟩
    | succ k h ih =>
      obtain ⟨e,m⟩ := ih (by omega)
      have hzero : cell 782 k 2 0 = false := by
        have z := start.1 ⟨k-22, by omega⟩
        change cell 782 (22+(k-22)) 2 0 = false at z
        rwa [show 22+(k-22) = k by omega] at z
      exact ⟨advance k h e, move k e m hzero⟩
  have run (t : ℕ) (ht : 44 ≤ t) :
      Edge t ∧ Mid t ∧ cell 782 t 2 0 = false ∧ Patch t ∧ Trace t := by
    induction t, ht using Nat.le_induction with
    | base =>
      obtain ⟨e,m⟩ := early 44 (by decide) le_rfl
      exact ⟨e, m, start.2.2.2.1, start.2.2.2.2, short 44 le_rfl (by decide)⟩
    | succ t ht ih =>
      obtain ⟨e,m,z,p,r⟩ := ih
      refine ⟨advance t (by omega) e, move t e m z, ?_, grow t ht z m p r⟩
      have n : cell 782 t 2 (-1) = cell 782 t 2 1 := cell_neg_j t 2 1
      have h3 : cell 782 t 3 0 = false := m 3 (by decide) (by omega)
      have h21 : cell 782 t 2 1 = true := p.1.1
      simp only [update_raw, Int.reduceAdd, Int.reduceSub, n, z, h21, h3]
      cases cell 782 t 1 0 <;> rfl
  intro t ht
  have r := (run t ht).2.2.2.2
  exact ⟨r.1, r.2.1, r.2.2.1⟩

lemma lights (a : H1) (b : H2) (c : H3) (t : ℕ) (ht : 44 ≤ t) :
    cell 782 t 17 5 = false ∧ cell 782 t 16 5 = true ∧ cell 782 t 17 6 = false :=
  traces a b c inv_base inv_step mid_step mid_base t ht

-- Also supplies the sibling step and the entire inner patch of the axis reduction.
lemma otherPattern (a : H1) (b : H2) (c : H3) : OMA.R_oeis_a284027_R2_H3_R3.H1 := by
  intro t ht _ _ _ _ _
  exact (lights a b c t ht).2.2

lemma axisSteps (a : H1) (b : H2) (c : H3) :
    OMA.R_oeis_a284027_R2.H1 ∧ OMA.R_oeis_a284027_R2.H2 ∧ OMA.R_oeis_a284027_R2.H3 := by
  refine And.right (protect inv_base inv_step mid_step mid_base ?_)
  intro t ht _ _ _
  exact (lights a b c (t+1) (by omega)).1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284027_R2_H3_R3.H2 := by
  intro a b c t ht _ _ dark
  exact (Bool.false_ne_true (dark.symm.trans (lights a b c t ht).2.1)).elim

end OMA.R_oeis_a284027_R2_H3_R3_H2_R1
