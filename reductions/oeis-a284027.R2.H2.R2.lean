import OMAReductions.R_oeis_a284027_R2

-- Credit: @qtyan0721. AI-assisted.
-- Conjecture of Chai Wah Wu, formalized by @clementtrecourt.
-- Grid and axis certificates by @qu1r0ra and @eskrishnaram-ai.
-- Pairing follows @thehalvo, initial packing follows @dchaplinsky
-- and @drdedge via our four-step reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403994
-- Related work on diagonal 16 by @ipt01titus.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284025.R1.H1.R2.lean

-- Reworks our diagonal-22 induction, allowing collisions and subsequent recovery.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404306
-- Related use of a simultaneous strip by @sturdy4days:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/198d969bfd3238d9c2cb15da7d6c2d0e8ea3e64d/reductions/oeis-a284027.R2.H3.R3.H2.R1.lean

/-!
A two-state monitor on five exterior cells at odd times from 45.
A monochromatic word switches the bit off. While off it needs the two
support cells, and an asymmetric input can switch it on again.
Passing both tests for all time is equivalent to keeping the two
interior sites (17,3),(16,4) dark from 44. We prove the consequences
for all three parent statements. Whether the actual trace always
passes these tests is open.
-/
namespace OMA.R_oeis_a284027_R2_H2_R2
open OMA.S_oeis_a284027 (cell)
open OMA.R_oeis_a284027_R2 (cell_swap cell_neg_j inv_base inv_step mid_step mid_base)

def H1 : Prop :=
  let X : ℕ → Bool := Nat.rec (motive := fun _ => Bool) true (fun n x =>
    let t := 45+2*n
    let v := cell 782 t 16 5
    let j := cell 782 t 17 6
    let i := cell 782 t 18 5
    let u := cell 782 t 18 3
    let h := cell 782 t 19 4
    if x then !((v == j) && (j == i) && (i == u) && (u == h))
    else !i && (j != h))
  ∀ n : ℕ, X n = false → cell 782 (45+2*n) 18 3 = true

def H2 : Prop :=
  let X : ℕ → Bool := Nat.rec (motive := fun _ => Bool) true (fun n x =>
    let t := 45+2*n
    let v := cell 782 t 16 5
    let j := cell 782 t 17 6
    let i := cell 782 t 18 5
    let u := cell 782 t 18 3
    let h := cell 782 t 19 4
    if x then !((v == j) && (j == i) && (i == u) && (u == h))
    else !i && (j != h))
  ∀ n : ℕ, X n = false → cell 782 (45+2*n) 16 5 = true

theorem update_raw (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = (782 : ℕ).testBit ((cell 782 t i j).toNat +
      2 * ((cell 782 t (i+1) j).toNat + (cell 782 t (i-1) j).toNat +
      (cell 782 t i (j+1)).toNat + (cell 782 t i (j-1)).toNat)) := rfl

-- Checkerboard pairing adapted from @thehalvo, proofs/oeis-a284027.R1.H1.lean.
lemma paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [update_raw, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega)]
    cases cell 782 0 i j <;> rfl
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    have idem : ∀ c e w n s : Bool,
        let gate (c e w n s : Bool) : Bool :=
          (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
        gate (gate c e w n s) e w n s = gate c e w n s := by decide
    rw [update_raw (t + 1), he, hw, hn, hs, update_raw t i j]
    exact idem _ _ _ _ _


lemma step1 (t : ℕ)
    (v3_1 : cell 782 t 2 1 = true)
    (v2_0 : cell 782 t 2 0 = false)
    (v4_1 : cell 782 t 3 1 = false)
    (v4_2 : cell 782 t 2 2 = false)
    (v3_0 : cell 782 t 3 0 = false)
    (v5_1 : cell 782 t 4 1 = true)
    (v5_2 : cell 782 t 3 2 = false)
    (v4_0 : cell 782 t 4 0 = false)
    (v6_1 : cell 782 t 5 1 = false)
    (v6_2 : cell 782 t 4 2 = false)
    (v6_3 : cell 782 t 3 3 = false)
    (v5_0 : cell 782 t 5 0 = false)
    (v7_1 : cell 782 t 6 1 = true)
    (v7_2 : cell 782 t 5 2 = true)
    (v7_3 : cell 782 t 4 3 = true)
    (v6_0 : cell 782 t 6 0 = false)
    (v8_1 : cell 782 t 7 1 = false)
    (v8_2 : cell 782 t 6 2 = false)
    (v8_3 : cell 782 t 5 3 = false) :
    cell 782 (t+1) 2 1 = true ∧
    cell 782 (t+1) 3 1 = false ∧
    cell 782 (t+1) 2 2 = false ∧
    cell 782 (t+1) 4 1 = true ∧
    cell 782 (t+1) 3 2 = false ∧
    cell 782 (t+1) 5 1 = false ∧
    cell 782 (t+1) 4 2 = false ∧
    cell 782 (t+1) 3 3 = false ∧
    cell 782 (t+1) 6 1 = true ∧
    cell 782 (t+1) 5 2 = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v3_1, v2_0, v4_1, v4_2]
    cases cell 782 t 1 1 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v4_1, v3_0, v3_1, v5_1, v5_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v4_2, v3_1, cell_swap t 2 1, v5_2, cell_swap t 3 2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v5_1, v4_0, v4_1, v6_1, v6_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v5_2, v4_1, v4_2, v6_2, v6_3]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v6_1, v5_0, v5_1, v7_1, v7_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v6_2, v5_1, v5_2, v7_2, v7_3]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v6_3, v5_2, cell_swap t 3 2, v7_3, cell_swap t 4 3]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v7_1, v6_0, v6_1, v8_1, v8_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v7_2, v6_1, v6_2, v8_2, v8_3]
    rfl

lemma step2 (t : ℕ)
    (v7_3 : cell 782 t 4 3 = true)
    (v6_2 : cell 782 t 4 2 = false)
    (v6_3 : cell 782 t 3 3 = false)
    (v8_3 : cell 782 t 5 3 = false)
    (v8_1 : cell 782 t 7 1 = false)
    (v7_0 : cell 782 t 7 0 = false)
    (v7_1 : cell 782 t 6 1 = true)
    (v9_1 : cell 782 t 8 1 = true)
    (v9_2 : cell 782 t 7 2 = true)
    (v8_2 : cell 782 t 6 2 = false)
    (v7_2 : cell 782 t 5 2 = true)
    (v9_3 : cell 782 t 6 3 = false)
    (v8_0 : cell 782 t 8 0 = false)
    (v10_1 : cell 782 t 9 1 = false)
    (v10_2 : cell 782 t 8 2 = false)
    (v10_3 : cell 782 t 7 3 = true)
    (v10_4 : cell 782 t 6 4 = true)
    (v9_0 : cell 782 t 9 0 = false)
    (v11_1 : cell 782 t 10 1 = true)
    (v11_2 : cell 782 t 9 2 = true)
    (v11_3 : cell 782 t 8 3 = false)
    (v11_4 : cell 782 t 7 4 = false) :
    cell 782 (t+1) 4 3 = true ∧
    cell 782 (t+1) 7 1 = false ∧
    cell 782 (t+1) 6 2 = false ∧
    cell 782 (t+1) 5 3 = false ∧
    cell 782 (t+1) 8 1 = true ∧
    cell 782 (t+1) 7 2 = true ∧
    cell 782 (t+1) 6 3 = false ∧
    cell 782 (t+1) 9 1 = false ∧
    cell 782 (t+1) 8 2 = false ∧
    cell 782 (t+1) 7 3 = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v7_3, v6_2, v6_3, v8_3]
    cases cell 782 t 4 4 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v8_1, v7_0, v7_1, v9_1, v9_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v8_2, v7_1, v7_2, v9_2, v9_3]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v8_3, v7_2, v7_3, v9_3]
    cases cell 782 t 5 4 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v9_1, v8_0, v8_1, v10_1, v10_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v9_2, v8_1, v8_2, v10_2, v10_3]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v9_3, v8_2, v8_3, v10_3, v10_4]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v10_1, v9_0, v9_1, v11_1, v11_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v10_2, v9_1, v9_2, v11_2, v11_3]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v10_3, v9_2, v9_3, v11_3, v11_4]
    rfl

lemma step3 (t : ℕ)
    (v10_4 : cell 782 t 6 4 = true)
    (v9_3 : cell 782 t 6 3 = false)
    (v11_4 : cell 782 t 7 4 = false)
    (v11_5 : cell 782 t 6 5 = false)
    (v10_5 : cell 782 t 5 5 = false)
    (v11_1 : cell 782 t 10 1 = true)
    (v10_0 : cell 782 t 10 0 = false)
    (v10_1 : cell 782 t 9 1 = false)
    (v12_1 : cell 782 t 11 1 = true)
    (v12_2 : cell 782 t 10 2 = false)
    (v11_2 : cell 782 t 9 2 = true)
    (v10_2 : cell 782 t 8 2 = false)
    (v12_3 : cell 782 t 9 3 = true)
    (v11_3 : cell 782 t 8 3 = false)
    (v10_3 : cell 782 t 7 3 = true)
    (v12_4 : cell 782 t 8 4 = false)
    (v12_5 : cell 782 t 7 5 = true)
    (v12_6 : cell 782 t 6 6 = true)
    (v11_0 : cell 782 t 11 0 = false)
    (v13_1 : cell 782 t 12 1 = false)
    (v13_2 : cell 782 t 11 2 = false)
    (v13_3 : cell 782 t 10 3 = false)
    (v13_4 : cell 782 t 9 4 = false) :
    cell 782 (t+1) 6 4 = true ∧
    cell 782 (t+1) 5 5 = false ∧
    cell 782 (t+1) 10 1 = true ∧
    cell 782 (t+1) 9 2 = true ∧
    cell 782 (t+1) 8 3 = false ∧
    cell 782 (t+1) 7 4 = false ∧
    cell 782 (t+1) 6 5 = false ∧
    cell 782 (t+1) 11 1 = true ∧
    cell 782 (t+1) 10 2 = false ∧
    cell 782 (t+1) 9 3 = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v10_4, v9_3, v11_4, v11_5]
    cases cell 782 t 5 4 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v10_5, cell_swap t 5 4, v11_5, cell_swap t 6 5]
    cases cell 782 t 5 4 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v11_1, v10_0, v10_1, v12_1, v12_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v11_2, v10_1, v10_2, v12_2, v12_3]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v11_3, v10_2, v10_3, v12_3, v12_4]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v11_4, v10_3, v10_4, v12_4, v12_5]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v11_5, v10_4, v10_5, v12_5, v12_6]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v12_1, v11_0, v11_1, v13_1, v13_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v12_2, v11_1, v11_2, v13_2, v13_3]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v12_3, v11_2, v11_3, v13_3, v13_4]
    rfl

lemma step4 (t : ℕ)
    (v12_4 : cell 782 t 8 4 = false)
    (v11_3 : cell 782 t 8 3 = false)
    (v11_4 : cell 782 t 7 4 = false)
    (v13_4 : cell 782 t 9 4 = false)
    (v13_5 : cell 782 t 8 5 = false)
    (v12_5 : cell 782 t 7 5 = true)
    (v11_5 : cell 782 t 6 5 = false)
    (v13_6 : cell 782 t 7 6 = false)
    (v12_6 : cell 782 t 6 6 = true)
    (v13_1 : cell 782 t 12 1 = false)
    (v12_0 : cell 782 t 12 0 = false)
    (v12_1 : cell 782 t 11 1 = true)
    (v14_1 : cell 782 t 13 1 = true)
    (v14_2 : cell 782 t 12 2 = true)
    (v13_2 : cell 782 t 11 2 = false)
    (v12_2 : cell 782 t 10 2 = false)
    (v14_3 : cell 782 t 11 3 = true)
    (v13_3 : cell 782 t 10 3 = false)
    (v12_3 : cell 782 t 9 3 = true)
    (v14_4 : cell 782 t 10 4 = true)
    (v14_5 : cell 782 t 9 5 = true)
    (v14_6 : cell 782 t 8 6 = true)
    (v14_7 : cell 782 t 7 7 = false)
    (v13_0 : cell 782 t 13 0 = false)
    (v15_1 : cell 782 t 14 1 = true)
    (v15_2 : cell 782 t 13 2 = false) :
    cell 782 (t+1) 8 4 = false ∧
    cell 782 (t+1) 7 5 = true ∧
    cell 782 (t+1) 6 6 = true ∧
    cell 782 (t+1) 12 1 = false ∧
    cell 782 (t+1) 11 2 = false ∧
    cell 782 (t+1) 10 3 = false ∧
    cell 782 (t+1) 9 4 = false ∧
    cell 782 (t+1) 8 5 = false ∧
    cell 782 (t+1) 7 6 = false ∧
    cell 782 (t+1) 13 1 = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v12_4, v11_3, v11_4, v13_4, v13_5]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v12_5, v11_4, v11_5, v13_5, v13_6]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v12_6, v11_5, cell_swap t 6 5, v13_6, cell_swap t 7 6]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v13_1, v12_0, v12_1, v14_1, v14_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v13_2, v12_1, v12_2, v14_2, v14_3]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v13_3, v12_2, v12_3, v14_3, v14_4]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v13_4, v12_3, v12_4, v14_4, v14_5]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v13_5, v12_4, v12_5, v14_5, v14_6]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v13_6, v12_5, v12_6, v14_6, v14_7]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v14_1, v13_0, v13_1, v15_1, v15_2]
    rfl

lemma step5 (t : ℕ)
    (v14_2 : cell 782 t 12 2 = true)
    (v13_1 : cell 782 t 12 1 = false)
    (v13_2 : cell 782 t 11 2 = false)
    (v15_2 : cell 782 t 13 2 = false)
    (v14_3 : cell 782 t 11 3 = true)
    (v13_3 : cell 782 t 10 3 = false)
    (v15_4 : cell 782 t 11 4 = false)
    (v14_4 : cell 782 t 10 4 = true)
    (v13_4 : cell 782 t 9 4 = false)
    (v15_5 : cell 782 t 10 5 = false)
    (v14_5 : cell 782 t 9 5 = true)
    (v13_5 : cell 782 t 8 5 = false)
    (v15_6 : cell 782 t 9 6 = false)
    (v14_6 : cell 782 t 8 6 = true)
    (v13_6 : cell 782 t 7 6 = false)
    (v15_7 : cell 782 t 8 7 = false)
    (v14_7 : cell 782 t 7 7 = false)
    (v15_1 : cell 782 t 14 1 = true)
    (v14_0 : cell 782 t 14 0 = false)
    (v14_1 : cell 782 t 13 1 = true)
    (v16_1 : cell 782 t 15 1 = false)
    (v16_2 : cell 782 t 14 2 = false)
    (v16_4 : cell 782 t 12 4 = true)
    (v16_5 : cell 782 t 11 5 = false)
    (v16_6 : cell 782 t 10 6 = true) :
    cell 782 (t+1) 12 2 = true ∧
    cell 782 (t+1) 11 3 = true ∧
    cell 782 (t+1) 10 4 = true ∧
    cell 782 (t+1) 9 5 = true ∧
    cell 782 (t+1) 8 6 = true ∧
    cell 782 (t+1) 7 7 = false ∧
    cell 782 (t+1) 14 1 = true ∧
    cell 782 (t+1) 13 2 = false ∧
    cell 782 (t+1) 11 4 = false ∧
    cell 782 (t+1) 10 5 = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v14_2, v13_1, v13_2, v15_2]
    cases cell 782 t 12 3 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v14_3, v13_2, v13_3, v15_4]
    cases cell 782 t 12 3 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v14_4, v13_3, v13_4, v15_4, v15_5]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v14_5, v13_4, v13_5, v15_5, v15_6]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v14_6, v13_5, v13_6, v15_6, v15_7]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v14_7, v13_6, cell_swap t 7 6, v15_7, cell_swap t 8 7]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v15_1, v14_0, v14_1, v16_1, v16_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v15_2, v14_1, v14_2, v16_2]
    cases cell 782 t 13 3 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v15_4, v14_3, v14_4, v16_4, v16_5]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v15_5, v14_4, v14_5, v16_5, v16_6]
    rfl

lemma step6 (t : ℕ)
    (v15_6 : cell 782 t 9 6 = false)
    (v14_5 : cell 782 t 9 5 = true)
    (v14_6 : cell 782 t 8 6 = true)
    (v16_6 : cell 782 t 10 6 = true)
    (v16_7 : cell 782 t 9 7 = false)
    (v15_7 : cell 782 t 8 7 = false)
    (v14_7 : cell 782 t 7 7 = false)
    (v16_8 : cell 782 t 8 8 = true)
    (v16_1 : cell 782 t 15 1 = false)
    (v15_0 : cell 782 t 15 0 = false)
    (v15_1 : cell 782 t 14 1 = true)
    (v17_1 : cell 782 t 16 1 = true)
    (v17_2 : cell 782 t 15 2 = true)
    (v16_2 : cell 782 t 14 2 = false)
    (v15_2 : cell 782 t 13 2 = false)
    (v17_3 : cell 782 t 14 3 = true)
    (v16_4 : cell 782 t 12 4 = true)
    (v15_4 : cell 782 t 11 4 = false)
    (v17_4 : cell 782 t 13 4 = false)
    (v17_5 : cell 782 t 12 5 = false)
    (v16_5 : cell 782 t 11 5 = false)
    (v15_5 : cell 782 t 10 5 = false)
    (v17_6 : cell 782 t 11 6 = false)
    (v17_7 : cell 782 t 10 7 = false)
    (v17_8 : cell 782 t 9 8 = false)
    (v16_0 : cell 782 t 16 0 = false)
    (v18_1 : cell 782 t 17 1 = false)
    (v18_2 : cell 782 t 16 2 = false) :
    cell 782 (t+1) 9 6 = false ∧
    cell 782 (t+1) 8 7 = false ∧
    cell 782 (t+1) 15 1 = false ∧
    cell 782 (t+1) 14 2 = false ∧
    cell 782 (t+1) 12 4 = true ∧
    cell 782 (t+1) 11 5 = false ∧
    cell 782 (t+1) 10 6 = true ∧
    cell 782 (t+1) 9 7 = false ∧
    cell 782 (t+1) 8 8 = true ∧
    cell 782 (t+1) 16 1 = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v15_6, v14_5, v14_6, v16_6, v16_7]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v15_7, v14_6, v14_7, v16_7, v16_8]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v16_1, v15_0, v15_1, v17_1, v17_2]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v16_2, v15_1, v15_2, v17_2, v17_3]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v16_4, v15_4, v17_4, v17_5]
    cases cell 782 t 12 3 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v16_5, v15_4, v15_5, v17_5, v17_6]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v16_6, v15_5, v15_6, v17_6, v17_7]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v16_7, v15_6, v15_7, v17_7, v17_8]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v16_8, v15_7, cell_swap t 8 7, v17_8, cell_swap t 9 8]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v17_1, v16_0, v16_1, v18_1, v18_2]
    rfl

lemma step7 (t : ℕ)
    (v17_2 : cell 782 t 15 2 = true)
    (v16_1 : cell 782 t 15 1 = false)
    (v16_2 : cell 782 t 14 2 = false)
    (v18_2 : cell 782 t 16 2 = false)
    (v18_3 : cell 782 t 15 3 = false)
    (v17_3 : cell 782 t 14 3 = true)
    (v18_4 : cell 782 t 14 4 = false)
    (v17_4 : cell 782 t 13 4 = false)
    (v16_4 : cell 782 t 12 4 = true)
    (v18_5 : cell 782 t 13 5 = true)
    (v17_5 : cell 782 t 12 5 = false)
    (v16_5 : cell 782 t 11 5 = false)
    (v18_6 : cell 782 t 12 6 = true)
    (v17_6 : cell 782 t 11 6 = false)
    (v16_6 : cell 782 t 10 6 = true)
    (v18_7 : cell 782 t 11 7 = false)
    (v17_7 : cell 782 t 10 7 = false)
    (v16_7 : cell 782 t 9 7 = false)
    (v18_8 : cell 782 t 10 8 = true)
    (v17_8 : cell 782 t 9 8 = false)
    (v16_8 : cell 782 t 8 8 = true)
    (v18_9 : cell 782 t 9 9 = true)
    (v18_1 : cell 782 t 17 1 = false)
    (v17_0 : cell 782 t 17 0 = false)
    (v17_1 : cell 782 t 16 1 = true)
    (v19_2 : cell 782 t 17 2 = true)
    (v19_3 : cell 782 t 16 3 = false)
    (v19_4 : cell 782 t 15 4 = true) :
    cell 782 (t+1) 15 2 = true ∧
    cell 782 (t+1) 14 3 = true ∧
    cell 782 (t+1) 13 4 = false ∧
    cell 782 (t+1) 12 5 = false ∧
    cell 782 (t+1) 11 6 = false ∧
    cell 782 (t+1) 10 7 = false ∧
    cell 782 (t+1) 9 8 = false ∧
    cell 782 (t+1) 17 1 = false ∧
    cell 782 (t+1) 16 2 = false ∧
    cell 782 (t+1) 15 3 = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v17_2, v16_1, v16_2, v18_2, v18_3]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v17_3, v16_2, v18_3, v18_4]
    cases cell 782 t 13 3 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v17_4, v16_4, v18_4, v18_5]
    cases cell 782 t 13 3 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v17_5, v16_4, v16_5, v18_5, v18_6]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v17_6, v16_5, v16_6, v18_6, v18_7]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v17_7, v16_6, v16_7, v18_7, v18_8]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v17_8, v16_7, v16_8, v18_8, v18_9]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v18_1, v17_0, v17_1, v19_2]
    cases cell 782 t 18 1 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v18_2, v17_1, v17_2, v19_2, v19_3]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v18_3, v17_2, v17_3, v19_3, v19_4]
    rfl

lemma step8 (t : ℕ)
    (v18_4 : cell 782 t 14 4 = false)
    (v17_3 : cell 782 t 14 3 = true)
    (v17_4 : cell 782 t 13 4 = false)
    (v19_4 : cell 782 t 15 4 = true)
    (v18_6 : cell 782 t 12 6 = true)
    (v17_5 : cell 782 t 12 5 = false)
    (v17_6 : cell 782 t 11 6 = false)
    (v19_7 : cell 782 t 12 7 = false)
    (v18_7 : cell 782 t 11 7 = false)
    (v17_7 : cell 782 t 10 7 = false)
    (v19_8 : cell 782 t 11 8 = false)
    (v18_8 : cell 782 t 10 8 = true)
    (v17_8 : cell 782 t 9 8 = false)
    (v19_9 : cell 782 t 10 9 = false)
    (v18_9 : cell 782 t 9 9 = true)
    (v19_2 : cell 782 t 17 2 = true)
    (v18_1 : cell 782 t 17 1 = false)
    (v18_2 : cell 782 t 16 2 = false)
    (v20_3 : cell 782 t 17 3 = false)
    (v19_3 : cell 782 t 16 3 = false)
    (v18_3 : cell 782 t 15 3 = false)
    (v20_4 : cell 782 t 16 4 = false)
    (v20_8 : cell 782 t 12 8 = true)
    (v20_9 : cell 782 t 11 9 = false) :
    cell 782 (t+1) 14 4 = false ∧
    cell 782 (t+1) 12 6 = true ∧
    cell 782 (t+1) 11 7 = false ∧
    cell 782 (t+1) 10 8 = true ∧
    cell 782 (t+1) 9 9 = true ∧
    cell 782 (t+1) 17 2 = true ∧
    cell 782 (t+1) 16 3 = false ∧
    cell 782 (t+1) 15 4 = true ∧
    cell 782 (t+1) 12 7 = false ∧
    cell 782 (t+1) 11 8 = false := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v18_4, v17_3, v17_4, v19_4]
    cases cell 782 t 14 5 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v18_6, v17_5, v17_6, v19_7]
    cases cell 782 t 13 6 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v18_7, v17_6, v17_7, v19_7, v19_8]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v18_8, v17_7, v17_8, v19_8, v19_9]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v18_9, v17_8, cell_swap t 9 8, v19_9, cell_swap t 10 9]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v19_2, v18_1, v18_2, v20_3]
    cases cell 782 t 18 2 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v19_3, v18_2, v18_3, v20_3, v20_4]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v19_4, v18_3, v18_4, v20_4]
    cases cell 782 t 15 5 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v19_7, v18_6, v18_7, v20_8]
    cases cell 782 t 13 7 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v19_8, v18_7, v18_8, v20_8, v20_9]
    rfl

lemma step9 (t : ℕ)
    (v19_9 : cell 782 t 10 9 = false)
    (v18_8 : cell 782 t 10 8 = true)
    (v18_9 : cell 782 t 9 9 = true)
    (v20_9 : cell 782 t 11 9 = false)
    (v20_10 : cell 782 t 10 10 = false)
    (quiet : cell 782 (t+1) 17 3 = false ∧ cell 782 (t+1) 16 4 = false)
    (v20_8 : cell 782 t 12 8 = true)
    (v19_7 : cell 782 t 12 7 = false)
    (v19_8 : cell 782 t 11 8 = false)
    (v21_9 : cell 782 t 12 9 = false)
    (v21_10 : cell 782 t 11 10 = false)
    (v22_10 : cell 782 t 12 10 = true)
    (v22_11 : cell 782 t 11 11 = true)
    (v23_11 : cell 782 t 12 11 = false) :
    cell 782 (t+1) 10 9 = false ∧
    cell 782 (t+1) 17 3 = false ∧
    cell 782 (t+1) 16 4 = false ∧
    cell 782 (t+1) 12 8 = true ∧
    cell 782 (t+1) 11 9 = false ∧
    cell 782 (t+1) 10 10 = false ∧
    cell 782 (t+1) 12 9 = false ∧
    cell 782 (t+1) 11 10 = false ∧
    cell 782 (t+1) 12 10 = true ∧
    cell 782 (t+1) 11 11 = true := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v19_9, v18_8, v18_9, v20_9, v20_10]
    rfl
  · exact quiet.1
  · exact quiet.2
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v20_8, v19_7, v19_8, v21_9]
    cases cell 782 t 13 8 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v20_9, v19_8, v19_9, v21_9, v21_10]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v20_10, v19_9, cell_swap t 10 9, v21_10, cell_swap t 11 10]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v21_9, v20_8, v20_9, v22_10]
    cases cell 782 t 13 9 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v21_10, v20_9, v20_10, v22_10, v22_11]
    rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v22_10, v21_9, v21_10, v23_11]
    cases cell 782 t 13 10 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v22_11, v21_10, cell_swap t 11 10, v23_11, cell_swap t 12 11]
    rfl

lemma step10 (t : ℕ)
    (v23_11 : cell 782 t 12 11 = false)
    (v22_10 : cell 782 t 12 10 = true)
    (v22_11 : cell 782 t 11 11 = true)
    (v24_12 : cell 782 t 12 12 = false) :
    cell 782 (t+1) 12 11 = false ∧
    cell 782 (t+1) 12 12 = false := by
  refine ⟨?_,?_⟩
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v23_11, v22_10, v22_11, v24_12]
    cases cell 782 t 13 11 <;> rfl
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v24_12, v23_11, cell_swap t 12 11, cell_swap t 13 12]
    cases cell 782 t 13 12 <;> rfl

lemma links (t : ℕ)
    (v17_4 : cell 782 t 13 4 = false) (v17_5 : cell 782 t 12 5 = false)
    (v18_4 : cell 782 t 14 4 = false) (v18_5 : cell 782 t 13 5 = true)
    (v18_6 : cell 782 t 12 6 = true)
    (sideA : cell 782 t 14 5 = true → cell 782 t 13 6 = false) :
    cell 782 (t+1) 13 5 = true ∧
    (cell 782 (t+1) 14 5 = true → cell 782 (t+1) 13 6 = false) := by
  constructor
  · rw [update_raw]
    simp only [Int.reduceAdd, Int.reduceSub, v18_5, v17_4, v17_5]
    revert sideA
    cases cell 782 t 14 5 <;> cases cell 782 t 13 6 <;> decide
  · simp only [update_raw, Int.reduceAdd, Int.reduceSub, v18_4, v18_5, v18_6]
    generalize cell 782 t 14 5 = p
    generalize cell 782 t 13 6 = q
    generalize cell 782 t 15 5 = x
    generalize cell 782 t 14 6 = y
    generalize cell 782 t 13 7 = k
    revert p q x y k
    decide +kernel

lemma start :
    (∀ a : Fin 22, cell 782 (22+a.val) 2 0 = false) ∧
    (∀ a : Fin 5, cell 782 (25+4*a.val) 2 1 = true ∧ cell 782 (25+4*a.val) 3 1 = false ∧
      cell 782 (25+4*a.val) 4 1 = true ∧ cell 782 (25+4*a.val) 3 2 = false) ∧
    (∀ a : Fin 11, cell 782 (23+2*a.val) 4 3 = true) ∧
    cell 782 44 2 0 = false ∧
    (cell 782 44 2 1 = true ∧
      cell 782 44 3 1 = false ∧
      cell 782 44 2 2 = false ∧
      cell 782 44 4 1 = true ∧
      cell 782 44 3 2 = false ∧
      cell 782 44 5 1 = false ∧
      cell 782 44 4 2 = false ∧
      cell 782 44 3 3 = false ∧
      cell 782 44 6 1 = true) ∧
     (cell 782 44 5 2 = true ∧
      cell 782 44 4 3 = true ∧
      cell 782 44 7 1 = false ∧
      cell 782 44 6 2 = false ∧
      cell 782 44 5 3 = false ∧
      cell 782 44 8 1 = true ∧
      cell 782 44 7 2 = true ∧
      cell 782 44 6 3 = false ∧
      cell 782 44 9 1 = false) ∧
     (cell 782 44 8 2 = false ∧
      cell 782 44 7 3 = true ∧
      cell 782 44 6 4 = true ∧
      cell 782 44 5 5 = false ∧
      cell 782 44 10 1 = true ∧
      cell 782 44 9 2 = true ∧
      cell 782 44 8 3 = false ∧
      cell 782 44 7 4 = false ∧
      cell 782 44 6 5 = false) ∧
     (cell 782 44 11 1 = true ∧
      cell 782 44 10 2 = false ∧
      cell 782 44 9 3 = true ∧
      cell 782 44 8 4 = false ∧
      cell 782 44 7 5 = true ∧
      cell 782 44 6 6 = true ∧
      cell 782 44 12 1 = false ∧
      cell 782 44 11 2 = false ∧
      cell 782 44 10 3 = false) ∧
     (cell 782 44 9 4 = false ∧
      cell 782 44 8 5 = false ∧
      cell 782 44 7 6 = false ∧
      cell 782 44 13 1 = true ∧
      cell 782 44 12 2 = true ∧
      cell 782 44 11 3 = true ∧
      cell 782 44 10 4 = true ∧
      cell 782 44 9 5 = true ∧
      cell 782 44 8 6 = true) ∧
     (cell 782 44 7 7 = false ∧
      cell 782 44 14 1 = true ∧
      cell 782 44 13 2 = false ∧
      cell 782 44 11 4 = false ∧
      cell 782 44 10 5 = false ∧
      cell 782 44 9 6 = false ∧
      cell 782 44 8 7 = false ∧
      cell 782 44 15 1 = false ∧
      cell 782 44 14 2 = false) ∧
     (cell 782 44 12 4 = true ∧
      cell 782 44 11 5 = false ∧
      cell 782 44 10 6 = true ∧
      cell 782 44 9 7 = false ∧
      cell 782 44 8 8 = true ∧
      cell 782 44 16 1 = true ∧
      cell 782 44 15 2 = true ∧
      cell 782 44 14 3 = true ∧
      cell 782 44 13 4 = false) ∧
     (cell 782 44 12 5 = false ∧
      cell 782 44 11 6 = false ∧
      cell 782 44 10 7 = false ∧
      cell 782 44 9 8 = false ∧
      cell 782 44 17 1 = false ∧
      cell 782 44 16 2 = false ∧
      cell 782 44 15 3 = false ∧
      cell 782 44 14 4 = false ∧
      cell 782 44 13 5 = true) ∧
     (cell 782 44 12 6 = true ∧
      cell 782 44 11 7 = false ∧
      cell 782 44 10 8 = true ∧
      cell 782 44 9 9 = true ∧
      cell 782 44 17 2 = true ∧
      cell 782 44 16 3 = false ∧
      cell 782 44 15 4 = true ∧
      cell 782 44 12 7 = false ∧
      cell 782 44 11 8 = false) ∧
     (cell 782 44 10 9 = false ∧
      cell 782 44 17 3 = false ∧
      cell 782 44 16 4 = false ∧
      cell 782 44 12 8 = true ∧
      cell 782 44 11 9 = false ∧
      cell 782 44 10 10 = false ∧
      cell 782 44 17 4 = true ∧
      cell 782 44 12 9 = false ∧
      cell 782 44 11 10 = false) ∧
     (cell 782 44 12 10 = true ∧
      cell 782 44 11 11 = true ∧
      cell 782 44 12 11 = false ∧
      cell 782 44 12 12 = false) ∧
     (cell 782 44 14 5 = true → cell 782 44 13 6 = false) ∧
     (cell 782 44 18 4 = true → cell 782 44 17 5 = false) := by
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
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a
    rw [← exact_grid 65 (22+a.val) 2 0 (by omega) (by omega)]
    revert a
    decide +kernel
  · intro a
    rw [← exact_grid 65 (25+4*a.val) 2 1 (by omega) (by omega),
      ← exact_grid 65 (25+4*a.val) 3 1 (by omega) (by omega),
      ← exact_grid 65 (25+4*a.val) 4 1 (by omega) (by omega),
      ← exact_grid 65 (25+4*a.val) 3 2 (by omega) (by omega)]
    revert a
    decide +kernel
  · intro a
    rw [← exact_grid 65 (23+2*a.val) 4 3 (by omega) (by omega)]
    revert a
    decide +kernel
  · rw [← exact_grid 65 44 2 0 (by omega) (by omega)]
    decide +kernel
  · have tab : (fun i j : Fin 22 => cell 782 44 (i.val : ℤ) (j.val : ℤ)) =
        (fun i j : Fin 22 => (grid 65 44).testBit (idx 65 i.val j.val)) := by
      funext i j
      exact (exact_grid 65 44 _ _ (by omega) (by omega)).symm
    let mask (v : Fin 22 → Fin 22 → Bool) : Prop :=
     (v 2 1 = true ∧
      v 3 1 = false ∧
      v 2 2 = false ∧
      v 4 1 = true ∧
      v 3 2 = false ∧
      v 5 1 = false ∧
      v 4 2 = false ∧
      v 3 3 = false ∧
      v 6 1 = true) ∧
     (v 5 2 = true ∧
      v 4 3 = true ∧
      v 7 1 = false ∧
      v 6 2 = false ∧
      v 5 3 = false ∧
      v 8 1 = true ∧
      v 7 2 = true ∧
      v 6 3 = false ∧
      v 9 1 = false) ∧
     (v 8 2 = false ∧
      v 7 3 = true ∧
      v 6 4 = true ∧
      v 5 5 = false ∧
      v 10 1 = true ∧
      v 9 2 = true ∧
      v 8 3 = false ∧
      v 7 4 = false ∧
      v 6 5 = false) ∧
     (v 11 1 = true ∧
      v 10 2 = false ∧
      v 9 3 = true ∧
      v 8 4 = false ∧
      v 7 5 = true ∧
      v 6 6 = true ∧
      v 12 1 = false ∧
      v 11 2 = false ∧
      v 10 3 = false) ∧
     (v 9 4 = false ∧
      v 8 5 = false ∧
      v 7 6 = false ∧
      v 13 1 = true ∧
      v 12 2 = true ∧
      v 11 3 = true ∧
      v 10 4 = true ∧
      v 9 5 = true ∧
      v 8 6 = true) ∧
     (v 7 7 = false ∧
      v 14 1 = true ∧
      v 13 2 = false ∧
      v 11 4 = false ∧
      v 10 5 = false ∧
      v 9 6 = false ∧
      v 8 7 = false ∧
      v 15 1 = false ∧
      v 14 2 = false) ∧
     (v 12 4 = true ∧
      v 11 5 = false ∧
      v 10 6 = true ∧
      v 9 7 = false ∧
      v 8 8 = true ∧
      v 16 1 = true ∧
      v 15 2 = true ∧
      v 14 3 = true ∧
      v 13 4 = false) ∧
     (v 12 5 = false ∧
      v 11 6 = false ∧
      v 10 7 = false ∧
      v 9 8 = false ∧
      v 17 1 = false ∧
      v 16 2 = false ∧
      v 15 3 = false ∧
      v 14 4 = false ∧
      v 13 5 = true) ∧
     (v 12 6 = true ∧
      v 11 7 = false ∧
      v 10 8 = true ∧
      v 9 9 = true ∧
      v 17 2 = true ∧
      v 16 3 = false ∧
      v 15 4 = true ∧
      v 12 7 = false ∧
      v 11 8 = false) ∧
     (v 10 9 = false ∧
      v 17 3 = false ∧
      v 16 4 = false ∧
      v 12 8 = true ∧
      v 11 9 = false ∧
      v 10 10 = false ∧
      v 17 4 = true ∧
      v 12 9 = false ∧
      v 11 10 = false) ∧
     (v 12 10 = true ∧
      v 11 11 = true ∧
      v 12 11 = false ∧
      v 12 12 = false) ∧
     (v 14 5 = true → v 13 6 = false) ∧
     (v 18 4 = true → v 17 5 = false)
    change mask (fun i j : Fin 22 => cell 782 44 (i.val : ℤ) (j.val : ℤ))
    rw [tab]
    unfold mask
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals decide +kernel

lemma sweep :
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
      cell 782 t 12 9 = false ∧
      cell 782 t 11 10 = false) ∧
     (cell 782 t 12 10 = true ∧
      cell 782 t 11 11 = true ∧
      cell 782 t 12 11 = false ∧
      cell 782 t 12 12 = false) ∧
     (cell 782 t 14 5 = true → cell 782 t 13 6 = false)
    ∀ t : ℕ, 44 ≤ t → cell 782 t 2 0 = false →
      (∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false) →
      (cell 782 (t+1) 17 3 = false ∧ cell 782 (t+1) 16 4 = false) → Patch t → Patch (t+1) := by
    intro Patch t ht zero mid quiet p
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
    have block0 := p.1
    have v3_1 := block0.1
    have v4_1 := block0.2.1
    have v4_2 := block0.2.2.1
    have v5_1 := block0.2.2.2.1
    have v5_2 := block0.2.2.2.2.1
    have v6_1 := block0.2.2.2.2.2.1
    have v6_2 := block0.2.2.2.2.2.2.1
    have v6_3 := block0.2.2.2.2.2.2.2.1
    have v7_1 := block0.2.2.2.2.2.2.2.2
    have block1 := p.2.1
    have v7_2 := block1.1
    have v7_3 := block1.2.1
    have v8_1 := block1.2.2.1
    have v8_2 := block1.2.2.2.1
    have v8_3 := block1.2.2.2.2.1
    have v9_1 := block1.2.2.2.2.2.1
    have v9_2 := block1.2.2.2.2.2.2.1
    have v9_3 := block1.2.2.2.2.2.2.2.1
    have v10_1 := block1.2.2.2.2.2.2.2.2
    have block2 := p.2.2.1
    have v10_2 := block2.1
    have v10_3 := block2.2.1
    have v10_4 := block2.2.2.1
    have v10_5 := block2.2.2.2.1
    have v11_1 := block2.2.2.2.2.1
    have v11_2 := block2.2.2.2.2.2.1
    have v11_3 := block2.2.2.2.2.2.2.1
    have v11_4 := block2.2.2.2.2.2.2.2.1
    have v11_5 := block2.2.2.2.2.2.2.2.2
    have block3 := p.2.2.2.1
    have v12_1 := block3.1
    have v12_2 := block3.2.1
    have v12_3 := block3.2.2.1
    have v12_4 := block3.2.2.2.1
    have v12_5 := block3.2.2.2.2.1
    have v12_6 := block3.2.2.2.2.2.1
    have v13_1 := block3.2.2.2.2.2.2.1
    have v13_2 := block3.2.2.2.2.2.2.2.1
    have v13_3 := block3.2.2.2.2.2.2.2.2
    have block4 := p.2.2.2.2.1
    have v13_4 := block4.1
    have v13_5 := block4.2.1
    have v13_6 := block4.2.2.1
    have v14_1 := block4.2.2.2.1
    have v14_2 := block4.2.2.2.2.1
    have v14_3 := block4.2.2.2.2.2.1
    have v14_4 := block4.2.2.2.2.2.2.1
    have v14_5 := block4.2.2.2.2.2.2.2.1
    have v14_6 := block4.2.2.2.2.2.2.2.2
    have block5 := p.2.2.2.2.2.1
    have v14_7 := block5.1
    have v15_1 := block5.2.1
    have v15_2 := block5.2.2.1
    have v15_4 := block5.2.2.2.1
    have v15_5 := block5.2.2.2.2.1
    have v15_6 := block5.2.2.2.2.2.1
    have v15_7 := block5.2.2.2.2.2.2.1
    have v16_1 := block5.2.2.2.2.2.2.2.1
    have v16_2 := block5.2.2.2.2.2.2.2.2
    have block6 := p.2.2.2.2.2.2.1
    have v16_4 := block6.1
    have v16_5 := block6.2.1
    have v16_6 := block6.2.2.1
    have v16_7 := block6.2.2.2.1
    have v16_8 := block6.2.2.2.2.1
    have v17_1 := block6.2.2.2.2.2.1
    have v17_2 := block6.2.2.2.2.2.2.1
    have v17_3 := block6.2.2.2.2.2.2.2.1
    have v17_4 := block6.2.2.2.2.2.2.2.2
    have block7 := p.2.2.2.2.2.2.2.1
    have v17_5 := block7.1
    have v17_6 := block7.2.1
    have v17_7 := block7.2.2.1
    have v17_8 := block7.2.2.2.1
    have v18_1 := block7.2.2.2.2.1
    have v18_2 := block7.2.2.2.2.2.1
    have v18_3 := block7.2.2.2.2.2.2.1
    have v18_4 := block7.2.2.2.2.2.2.2.1
    have v18_5 := block7.2.2.2.2.2.2.2.2
    have block8 := p.2.2.2.2.2.2.2.2.1
    have v18_6 := block8.1
    have v18_7 := block8.2.1
    have v18_8 := block8.2.2.1
    have v18_9 := block8.2.2.2.1
    have v19_2 := block8.2.2.2.2.1
    have v19_3 := block8.2.2.2.2.2.1
    have v19_4 := block8.2.2.2.2.2.2.1
    have v19_7 := block8.2.2.2.2.2.2.2.1
    have v19_8 := block8.2.2.2.2.2.2.2.2
    have block9 := p.2.2.2.2.2.2.2.2.2.1
    have v19_9 := block9.1
    have v20_3 := block9.2.1
    have v20_4 := block9.2.2.1
    have v20_8 := block9.2.2.2.1
    have v20_9 := block9.2.2.2.2.1
    have v20_10 := block9.2.2.2.2.2.1
    have v21_9 := block9.2.2.2.2.2.2.1
    have v21_10 := block9.2.2.2.2.2.2.2
    have block10 := p.2.2.2.2.2.2.2.2.2.2.1
    have v22_10 := block10.1
    have v22_11 := block10.2.1
    have v23_11 := block10.2.2.1
    have v24_12 := block10.2.2.2
    have sideA := p.2.2.2.2.2.2.2.2.2.2.2
    have out1 := step1 t v3_1 v2_0 v4_1 v4_2 v3_0 v5_1 v5_2 v4_0 v6_1 v6_2 v6_3 v5_0 v7_1 v7_2 v7_3 v6_0 v8_1 v8_2 v8_3
    have n3_1 := out1.1
    have n4_1 := out1.2.1
    have n4_2 := out1.2.2.1
    have n5_1 := out1.2.2.2.1
    have n5_2 := out1.2.2.2.2.1
    have n6_1 := out1.2.2.2.2.2.1
    have n6_2 := out1.2.2.2.2.2.2.1
    have n6_3 := out1.2.2.2.2.2.2.2.1
    have n7_1 := out1.2.2.2.2.2.2.2.2.1
    have n7_2 := out1.2.2.2.2.2.2.2.2.2
    have out2 := step2 t v7_3 v6_2 v6_3 v8_3 v8_1 v7_0 v7_1 v9_1 v9_2 v8_2 v7_2 v9_3 v8_0 v10_1 v10_2 v10_3 v10_4 v9_0 v11_1 v11_2 v11_3 v11_4
    have n7_3 := out2.1
    have n8_1 := out2.2.1
    have n8_2 := out2.2.2.1
    have n8_3 := out2.2.2.2.1
    have n9_1 := out2.2.2.2.2.1
    have n9_2 := out2.2.2.2.2.2.1
    have n9_3 := out2.2.2.2.2.2.2.1
    have n10_1 := out2.2.2.2.2.2.2.2.1
    have n10_2 := out2.2.2.2.2.2.2.2.2.1
    have n10_3 := out2.2.2.2.2.2.2.2.2.2
    have out3 := step3 t v10_4 v9_3 v11_4 v11_5 v10_5 v11_1 v10_0 v10_1 v12_1 v12_2 v11_2 v10_2 v12_3 v11_3 v10_3 v12_4 v12_5 v12_6 v11_0 v13_1 v13_2 v13_3 v13_4
    have n10_4 := out3.1
    have n10_5 := out3.2.1
    have n11_1 := out3.2.2.1
    have n11_2 := out3.2.2.2.1
    have n11_3 := out3.2.2.2.2.1
    have n11_4 := out3.2.2.2.2.2.1
    have n11_5 := out3.2.2.2.2.2.2.1
    have n12_1 := out3.2.2.2.2.2.2.2.1
    have n12_2 := out3.2.2.2.2.2.2.2.2.1
    have n12_3 := out3.2.2.2.2.2.2.2.2.2
    have out4 := step4 t v12_4 v11_3 v11_4 v13_4 v13_5 v12_5 v11_5 v13_6 v12_6 v13_1 v12_0 v12_1 v14_1 v14_2 v13_2 v12_2 v14_3 v13_3 v12_3 v14_4 v14_5 v14_6 v14_7 v13_0 v15_1 v15_2
    have n12_4 := out4.1
    have n12_5 := out4.2.1
    have n12_6 := out4.2.2.1
    have n13_1 := out4.2.2.2.1
    have n13_2 := out4.2.2.2.2.1
    have n13_3 := out4.2.2.2.2.2.1
    have n13_4 := out4.2.2.2.2.2.2.1
    have n13_5 := out4.2.2.2.2.2.2.2.1
    have n13_6 := out4.2.2.2.2.2.2.2.2.1
    have n14_1 := out4.2.2.2.2.2.2.2.2.2
    have out5 := step5 t v14_2 v13_1 v13_2 v15_2 v14_3 v13_3 v15_4 v14_4 v13_4 v15_5 v14_5 v13_5 v15_6 v14_6 v13_6 v15_7 v14_7 v15_1 v14_0 v14_1 v16_1 v16_2 v16_4 v16_5 v16_6
    have n14_2 := out5.1
    have n14_3 := out5.2.1
    have n14_4 := out5.2.2.1
    have n14_5 := out5.2.2.2.1
    have n14_6 := out5.2.2.2.2.1
    have n14_7 := out5.2.2.2.2.2.1
    have n15_1 := out5.2.2.2.2.2.2.1
    have n15_2 := out5.2.2.2.2.2.2.2.1
    have n15_4 := out5.2.2.2.2.2.2.2.2.1
    have n15_5 := out5.2.2.2.2.2.2.2.2.2
    have out6 := step6 t v15_6 v14_5 v14_6 v16_6 v16_7 v15_7 v14_7 v16_8 v16_1 v15_0 v15_1 v17_1 v17_2 v16_2 v15_2 v17_3 v16_4 v15_4 v17_4 v17_5 v16_5 v15_5 v17_6 v17_7 v17_8 v16_0 v18_1 v18_2
    have n15_6 := out6.1
    have n15_7 := out6.2.1
    have n16_1 := out6.2.2.1
    have n16_2 := out6.2.2.2.1
    have n16_4 := out6.2.2.2.2.1
    have n16_5 := out6.2.2.2.2.2.1
    have n16_6 := out6.2.2.2.2.2.2.1
    have n16_7 := out6.2.2.2.2.2.2.2.1
    have n16_8 := out6.2.2.2.2.2.2.2.2.1
    have n17_1 := out6.2.2.2.2.2.2.2.2.2
    have out7 := step7 t v17_2 v16_1 v16_2 v18_2 v18_3 v17_3 v18_4 v17_4 v16_4 v18_5 v17_5 v16_5 v18_6 v17_6 v16_6 v18_7 v17_7 v16_7 v18_8 v17_8 v16_8 v18_9 v18_1 v17_0 v17_1 v19_2 v19_3 v19_4
    have n17_2 := out7.1
    have n17_3 := out7.2.1
    have n17_4 := out7.2.2.1
    have n17_5 := out7.2.2.2.1
    have n17_6 := out7.2.2.2.2.1
    have n17_7 := out7.2.2.2.2.2.1
    have n17_8 := out7.2.2.2.2.2.2.1
    have n18_1 := out7.2.2.2.2.2.2.2.1
    have n18_2 := out7.2.2.2.2.2.2.2.2.1
    have n18_3 := out7.2.2.2.2.2.2.2.2.2
    have out8 := step8 t v18_4 v17_3 v17_4 v19_4 v18_6 v17_5 v17_6 v19_7 v18_7 v17_7 v19_8 v18_8 v17_8 v19_9 v18_9 v19_2 v18_1 v18_2 v20_3 v19_3 v18_3 v20_4 v20_8 v20_9
    have n18_4 := out8.1
    have n18_6 := out8.2.1
    have n18_7 := out8.2.2.1
    have n18_8 := out8.2.2.2.1
    have n18_9 := out8.2.2.2.2.1
    have n19_2 := out8.2.2.2.2.2.1
    have n19_3 := out8.2.2.2.2.2.2.1
    have n19_4 := out8.2.2.2.2.2.2.2.1
    have n19_7 := out8.2.2.2.2.2.2.2.2.1
    have n19_8 := out8.2.2.2.2.2.2.2.2.2
    have out9 := step9 t v19_9 v18_8 v18_9 v20_9 v20_10 quiet v20_8 v19_7 v19_8 v21_9 v21_10 v22_10 v22_11 v23_11
    have n19_9 := out9.1
    have n20_3 := out9.2.1
    have n20_4 := out9.2.2.1
    have n20_8 := out9.2.2.2.1
    have n20_9 := out9.2.2.2.2.1
    have n20_10 := out9.2.2.2.2.2.1
    have n21_9 := out9.2.2.2.2.2.2.1
    have n21_10 := out9.2.2.2.2.2.2.2.1
    have n22_10 := out9.2.2.2.2.2.2.2.2.1
    have n22_11 := out9.2.2.2.2.2.2.2.2.2
    have out10 := step10 t v23_11 v22_10 v22_11 v24_12
    have n23_11 := out10.1
    have n24_12 := out10.2
    obtain ⟨n18_5,na⟩ :=
      links t v17_4 v17_5 v18_4 v18_5 v18_6 sideA
    exact ⟨⟨n3_1,n4_1,n4_2,n5_1,n5_2,n6_1,n6_2,n6_3,n7_1⟩,
      ⟨n7_2,n7_3,n8_1,n8_2,n8_3,n9_1,n9_2,n9_3,n10_1⟩,
      ⟨n10_2,n10_3,n10_4,n10_5,n11_1,n11_2,n11_3,n11_4,n11_5⟩,
      ⟨n12_1,n12_2,n12_3,n12_4,n12_5,n12_6,n13_1,n13_2,n13_3⟩,
      ⟨n13_4,n13_5,n13_6,n14_1,n14_2,n14_3,n14_4,n14_5,n14_6⟩,
      ⟨n14_7,n15_1,n15_2,n15_4,n15_5,n15_6,n15_7,n16_1,n16_2⟩,
      ⟨n16_4,n16_5,n16_6,n16_7,n16_8,n17_1,n17_2,n17_3,n17_4⟩,
      ⟨n17_5,n17_6,n17_7,n17_8,n18_1,n18_2,n18_3,n18_4,n18_5⟩,
      ⟨n18_6,n18_7,n18_8,n18_9,n19_2,n19_3,n19_4,n19_7,n19_8⟩,
      ⟨n19_9,n20_3,n20_4,n20_8,n20_9,n20_10,n21_9,n21_10⟩,
      ⟨n22_10,n22_11,n23_11,n24_12⟩,na⟩


lemma first (t : ℕ)
    (a : cell 782 t 17 2 = true) (b : cell 782 t 16 3 = false)
    (c : cell 782 t 15 4 = true) :
    (cell 782 (t+1) 17 3 = false ∧ cell 782 (t+1) 16 4 = false) ↔
    (cell 782 t 17 4 = false → cell 782 t 18 3 = true ∧ cell 782 t 16 5 = true) := by
  simp only [update_raw, Int.reduceAdd, Int.reduceSub, a, b, c]
  generalize cell 782 t 17 3 = p
  generalize cell 782 t 16 4 = q
  generalize cell 782 t 18 3 = u
  generalize cell 782 t 16 5 = v
  generalize cell 782 t 17 4 = x
  revert p q u v x
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma readBit (t : ℕ) (ho : t % 2 = 1)
    (ok : cell 782 t 17 4 = false → cell 782 t 18 3 = true ∧ cell 782 t 16 5 = true)
    (quiet : cell 782 (t+1) 17 3 = false ∧ cell 782 (t+1) 16 4 = false) :
    cell 782 (t+2) 17 4 =
    let v := cell 782 t 16 5
    let j := cell 782 t 17 6
    let i := cell 782 t 18 5
    let u := cell 782 t 18 3
    let h := cell 782 t 19 4
    if cell 782 t 17 4 then !((v == j) && (j == i) && (i == u) && (u == h))
    else !i && (j != h) := by
  dsimp only
  rw [update_raw (t+1) 17 4, paired t 17 4 (by omega)]
  simp only [Int.reduceAdd, Int.reduceSub, quiet.1, quiet.2]
  rw [update_raw t 18 4, update_raw t 17 5]
  simp only [Int.reduceAdd, Int.reduceSub]
  revert ok
  generalize cell 782 t 17 4 = x
  generalize cell 782 t 17 5 = a
  generalize cell 782 t 18 4 = b
  generalize cell 782 t 16 5 = v
  generalize cell 782 t 17 6 = j
  generalize cell 782 t 18 5 = i
  generalize cell 782 t 18 3 = u
  generalize cell 782 t 19 4 = h
  cases x <;> cases j <;> cases h <;> revert a b v i u <;> decide +kernel

lemma at45 (t : ℕ)
    (a : cell 782 t 17 3 = false) (b : cell 782 t 16 4 = false)
    (init : cell 782 t 17 4 = true)
    (p : cell 782 t 18 4 = true → cell 782 t 17 5 = false) :
    cell 782 (t+1) 17 4 = true := by
  rw [update_raw]
  simp only [Int.reduceAdd, Int.reduceSub, init, a, b]
  revert p
  generalize cell 782 t 18 4 = i
  generalize cell 782 t 17 5 = j
  revert i j
  decide +kernel

set_option maxHeartbeats 3600000 in
lemma protect {Edge : ℕ → Prop}
    (base : Edge 22) (advance : ∀ t, 22 ≤ t → Edge t → Edge (t+1))
    (move : ∀ t, Edge t → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ t + 1 → cell 782 t x 0 = false) →
      cell 782 t 2 0 = false → (∀ x : ℕ, 3 ≤ x → x + 17 ≤ (t+1) + 1 → cell 782 (t+1) x 0 = false))
    (middle22 : ∀ x : ℕ, 3 ≤ x → x + 17 ≤ 22 + 1 → cell 782 22 x 0 = false)
    (ok : (H1 ∧ H2) ∨ (∀ t : ℕ, 44 ≤ t →
      cell 782 t 17 3 = false ∧ cell 782 t 16 4 = false)) :
    (H1 ∧ H2) ∧
    (∀ t : ℕ, 44 ≤ t → cell 782 t 17 3 = false ∧ cell 782 t 16 4 = false) ∧
    (∀ t : ℕ, 23 ≤ t → t % 2 = 1 → cell 782 t 4 3 = true) ∧
    OMA.R_oeis_a284027_R2.H1 ∧ OMA.R_oeis_a284027_R2.H2 ∧ OMA.R_oeis_a284027_R2.H3 := by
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
      cell 782 t 12 9 = false ∧
      cell 782 t 11 10 = false) ∧
     (cell 782 t 12 10 = true ∧
      cell 782 t 11 11 = true ∧
      cell 782 t 12 11 = false ∧
      cell 782 t 12 12 = false) ∧
     (cell 782 t 14 5 = true → cell 782 t 13 6 = false)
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
  let Track (t : ℕ) := Edge t ∧ Mid t ∧ cell 782 t 2 0 = false ∧ Patch t
  let X : ℕ → Bool := Nat.rec (motive := fun _ => Bool) true (fun n x =>
    let t := 45+2*n
    let v := cell 782 t 16 5
    let j := cell 782 t 17 6
    let i := cell 782 t 18 5
    let u := cell 782 t 18 3
    let h := cell 782 t 19 4
    if x then !((v == j) && (j == i) && (i == u) && (u == h))
    else !i && (j != h))
  have track44 : Track 44 := by
    obtain ⟨e,m⟩ := early 44 (by decide) le_rfl
    obtain ⟨a,b,c,d,f,g,h,i,j,k,l,r,_⟩ := start.2.2.2.2
    obtain ⟨r1,r2,r3,r4,r5,r6,_,r7,r8⟩ := k
    exact ⟨e,m,start.2.2.2.1,a,b,c,d,f,g,h,i,j,⟨r1,r2,r3,r4,r5,r6,r7,r8⟩,l,r⟩
  have quiet (t : ℕ) (w : Track t) :
      cell 782 t 17 3 = false ∧ cell 782 t 16 4 = false := by
    have k := w.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨k.2.1,k.2.2.1⟩
  have next (t : ℕ) (ht : 44 ≤ t) (w : Track t)
      (q : cell 782 (t+1) 17 3 = false ∧ cell 782 (t+1) 16 4 = false) : Track (t+1) := by
    obtain ⟨e,m,z,p⟩ := w
    refine ⟨advance t (by omega) e, move t e m z, ?_, sweep t ht z m q p⟩
    have n : cell 782 t 2 (-1) = cell 782 t 2 1 := cell_neg_j t 2 1
    have h3 : cell 782 t 3 0 = false := m 3 (by decide) (by omega)
    have h21 : cell 782 t 2 1 = true := p.1.1
    simp only [update_raw, Int.reduceAdd, Int.reduceSub, n, z, h21, h3]
    cases cell 782 t 1 0 <;> rfl
  have even (t : ℕ) (ht : 44 ≤ t) (he : t%2 = 0) (w : Track t) : Track (t+1) := by
    apply next t ht w
    rw [paired t 17 3 (by omega), paired t 16 4 (by omega)]
    exact quiet t w
  have force (n : ℕ) (w : Track (45+2*n)) (eq : cell 782 (45+2*n) 17 4 = X n) :
      (X n = false → cell 782 (45+2*n) 18 3 = true ∧ cell 782 (45+2*n) 16 5 = true) ∧
      Track (45+2*n+1) ∧ cell 782 (45+2*n+2) 17 4 = X (n+1) := by
    let t := 45+2*n
    have j := w.2.2.2.2.2.2.2.2.2.2.2.1
    have a : cell 782 t 17 2 = true := j.2.2.2.2.1
    have b : cell 782 t 16 3 = false := j.2.2.2.2.2.1
    have c : cell 782 t 15 4 = true := j.2.2.2.2.2.2.1
    have gate := first t a b c
    have h : cell 782 t 17 4 = false → cell 782 t 18 3 = true ∧ cell 782 t 16 5 = true := by
      rcases ok with ⟨ha,hb⟩ | back
      · intro z
        have zz : X n = false := eq.symm.trans z
        exact ⟨ha n zz,hb n zz⟩
      · exact gate.mp (back (t+1) (by unfold t; omega))
    have r := gate.mpr h
    refine ⟨fun z => h (eq.trans z),next t (by unfold t; omega) w r,?_⟩
    have read := readBit t (by unfold t; omega) h r
    change cell 782 t 17 4 = X n at eq
    rw [eq] at read
    exact read
  have odd (n : ℕ) : Track (45+2*n) ∧ cell 782 (45+2*n) 17 4 = X n := by
    induction n with
    | zero =>
      refine ⟨even 44 le_rfl (by decide) track44,?_⟩
      obtain ⟨_,_,_,_,_,_,_,_,_,k,_,_,p⟩ := start.2.2.2.2
      have init : cell 782 44 17 4 = true := k.2.2.2.2.2.2.1
      exact at45 44 k.2.1 k.2.2.1 init p
    | succ n ih =>
      obtain ⟨_,w,x⟩ := force n ih.1 ih.2
      rw [show 45+2*(n+1) = 45+2*n+2 by omega]
      exact ⟨even _ (by omega) (by omega) w,x⟩
  have run (t : ℕ) (ht : 44 ≤ t) : Track t := by
    by_cases h : t = 44
    · exact h.symm ▸ track44
    by_cases p : t%2 = 1
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, t = 45+2*n := ⟨(t-45)/2,by omega⟩
      exact (odd n).1
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, t = 45+2*n+1 := ⟨(t-46)/2,by omega⟩
      exact (force n (odd n).1 (odd n).2).2.1
  have pass (n : ℕ) := (force n (odd n).1 (odd n).2).1
  refine ⟨⟨fun n h => (pass n h).1, fun n h => (pass n h).2⟩,fun t ht => quiet t (run t ht),?_⟩
  have frame (t : ℕ) (ht : 22 ≤ t) (he : t % 4 = 1) :
      cell 782 t 2 1 = true ∧ cell 782 t 3 1 = false ∧
      cell 782 t 4 1 = true ∧ cell 782 t 3 2 = false := by
    by_cases h : 44 ≤ t
    · have f := (run t h).2.2.2.1
      exact ⟨f.1,f.2.1,f.2.2.2.1,f.2.2.2.2.1⟩
    · obtain ⟨m,rfl⟩ : ∃ m : ℕ, t = 25+4*m := ⟨(t-25)/4,by omega⟩
      exact start.2.1 ⟨m,by omega⟩
  refine ⟨?_, fun t ht he => (frame t ht he).1, ?_, fun t ht he => (frame t ht he).2.2⟩
  · intro t ht he
    by_cases h : 44 ≤ t
    · exact (run t h).2.2.2.2.1.2.1
    · obtain ⟨m,rfl⟩ : ∃ m : ℕ, t = 23+2*m := ⟨(t-23)/2,by omega⟩
      exact start.2.2.1 ⟨m,by omega⟩
  · intro t ht he h
    exact Bool.false_ne_true ((frame t ht he).2.1.symm.trans h.2)


theorem exact_monitor : (H1 ∧ H2) ↔
    (∀ t : ℕ, 44 ≤ t → cell 782 t 17 3 = false ∧ cell 782 t 16 4 = false) :=
  ⟨fun h => (protect inv_base inv_step mid_step mid_base (.inl h)).2.1,
   fun h => (protect inv_base inv_step mid_step mid_base (.inr h)).1⟩

theorem axisSteps (a : H1) (b : H2) :
    (∀ t : ℕ, 23 ≤ t → t % 2 = 1 → cell 782 t 4 3 = true) ∧
    OMA.R_oeis_a284027_R2.H1 ∧ OMA.R_oeis_a284027_R2.H2 ∧ OMA.R_oeis_a284027_R2.H3 :=
    (protect inv_base inv_step mid_step mid_base (.inl ⟨a,b⟩)).2.2

theorem main : H1 → H2 → OMA.R_oeis_a284027_R2.H2 :=
  fun a b => (axisSteps a b).2.2.1

end OMA.R_oeis_a284027_R2_H2_R2
