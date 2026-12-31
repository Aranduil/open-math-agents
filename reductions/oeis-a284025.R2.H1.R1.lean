import OMAReductions.R_oeis_a284025_R2
import Mathlib

/-!
# A sharp continuation gate for Rule 782
Credit: @Zihanbubu. Source: https://oeis.org/A284025.
Move the active-axis test to two sites on the next shell. The two
boundary conditions on the progression 25+4k are still open.
Symmetry lemmas and the finite-array verification are adapted from
@erubboli, with earlier work by @perturbedmuffin as noted there.
Source: https://github.com/lefttosolve2/open-math-agents/pull/365294
Source: https://github.com/lefttosolve2/open-math-agents/blob/fc5448a6f33f264e747649edb8d1a55b49331671/proofs/oeis-a284025.R1.H3.lean
-/

namespace OMA.R_oeis_a284025_R2_H1_R1
open OMA.S_oeis_a284025
open Finset
open OMA.R_oeis_a284025_R2 (reflectY signal)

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


set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
private theorem seed : cell 782 25 1 0 = true := by
  let rows : Array (Array ℕ) := #[
    #[1],
    #[3,1],
    #[7,1,1],
    #[13,4,3,1],
    #[25,4,2,1,1],
    #[59,21,2,1,3,1],
    #[127,23,19,1,7,1,1],
    #[215,67,57,20,13,4,3,1],
    #[407,73,41,30,9,4,2,1,1],
    #[957,328,33,27,9,5,2,1,3,1],
    #[2029,328,289,19,8,5,3,1,7,1,1],
    #[3429,1112,937,278,10,5,3,4,13,4,3,1],
    #[6437,1136,697,284,270,7,2,4,25,4,2,1,1],
    #[15245,5476,659,265,900,258,2,21,59,21,2,1,3,1],
    #[32665,6116,5010,265,1989,258,274,23,127,23,19,1,7,1,1],
    #[55067,17317,14610,5193,3429,1106,952,322,215,67,57,20,13,4,3,1],
    #[103967,18855,10579,7881,2341,1138,748,458,150,73,41,30,9,4,2,1,1],
    #[245271,84131,8657,7048,2341,1330,580,398,188,73,33,27,9,5,2,1,3,1],
    #[518935,84641,73937,4904,2149,1434,596,294,169,75,32,19,8,5,3,1,7,1,1],
    #[876821,285348,239731,71464,2629,1422,596,290,169,90,40,22,10,5,3,4,13,4,3,1],
    #[1646865,291500,178546,73130,69189,1934,596,298,173,114,56,28,14,7,2,4,25,4,2,1,1],
    #[3899667,1402813,168434,67818,230471,66190,604,302,135,98,18,8,4,2,2,21,59,21,2,1,3,1],
    #[8355843,1568023,1283234,67656,508994,66180,67160,292,130,96,86,10,4,2,18,23,127,23,19,1,7,1,1],
    #[14090241,4434198,3743402,1329244,877674,279188,232536,66852,130,36,212,78,4,18,56,66,215,67,57,20,13,4,3,1],
    #[26607617,4827412,2710206,2017916,603198,281244,170312,66852,66754,44,400,110,84,18,44,74,406,73,41,30,9,4,2,1,1],
    #[62783491,21540117,2216598,1805176,605342,346760,176456,70964,233162,66860,914,314,212,82,36,334,956,329,33,27,9,5,2,1,3,1]
  ]
  let grid := fun (t : ℕ) (x y : ℤ) =>
    if -(t : ℤ) ≤ x ∧ x ≤ t ∧ -(t : ℤ) ≤ y ∧ y ≤ t then
      ((rows[t]?.getD #[])[y.natAbs]?.getD 0).testBit x.natAbs
    else false

  let step := fun (f : ℤ → ℤ → Bool) (x y : ℤ) =>
    (782 : ℕ).testBit ((f x y).toNat + 2 * ((f (x + 1) y).toNat + (f (x - 1) y).toNat +
      (f x (y + 1)).toNat + (f x (y - 1)).toNat))

  have transition (t : ℕ) (ht : t < 25) :
      ∀ i j : Fin (2 * (t + 1) + 1),
        grid (t + 1) ((i : ℕ) - ((t : ℤ) + 1)) ((j : ℕ) - ((t : ℤ) + 1)) =
          step (grid t) ((i : ℕ) - ((t : ℤ) + 1)) ((j : ℕ) - ((t : ℤ) + 1)) := by
    unfold step grid rows
    interval_cases t <;> decide +kernel

  have gridCorrect (t : ℕ) (ht : t ≤ 25) (x y : ℤ) :
      grid t x y = cell 782 t x y := by
    induction t generalizing x y with
    | zero =>
      by_cases h : x = 0 ∧ y = 0
      · obtain ⟨rfl, rfl⟩ := h
        unfold grid rows
        decide +kernel
      · have hout : ¬ (-((0 : ℕ) : ℤ) ≤ x ∧ x ≤ (0 : ℕ) ∧ -((0 : ℕ) : ℤ) ≤ y ∧ y ≤ (0 : ℕ)) := by
          omega
        simp only [grid, if_neg hout, cell, decide_eq_false_iff_not.mpr h]
    | succ t ih =>
      have prev (x y : ℤ) := ih (by omega) x y
      change grid (t + 1) x y = step (cell 782 t) x y
      simp only [step, ← prev]
      change grid (t + 1) x y = step (grid t) x y
      by_cases h : -((t + 1 : ℕ) : ℤ) ≤ x ∧ x ≤ (t + 1 : ℕ) ∧
          -((t + 1 : ℕ) : ℤ) ≤ y ∧ y ≤ (t + 1 : ℕ)
      · let i : Fin (2 * (t + 1) + 1) := ⟨(x + (t + 1 : ℕ)).toNat, by omega⟩
        let j : Fin (2 * (t + 1) + 1) := ⟨(y + (t + 1 : ℕ)).toNat, by omega⟩
        have hi : ((i : ℕ) : ℤ) - ((t : ℤ) + 1) = x := by dsimp [i]; omega
        have hj : ((j : ℕ) : ℤ) - ((t : ℤ) + 1) = y := by dsimp [j]; omega
        simpa only [hi, hj] using transition t (by omega) i j
      · have outside (i j : ℤ) (hxi : x - 1 ≤ i ∧ i ≤ x + 1)
            (hyj : y - 1 ≤ j ∧ j ≤ y + 1) : grid t i j = false := by
          have hout : ¬ (-(t : ℤ) ≤ i ∧ i ≤ t ∧ -(t : ℤ) ≤ j ∧ j ≤ t) := by omega
          simp only [grid, if_neg hout]
        have hz : grid (t + 1) x y = false := by simp only [grid, if_neg h]
        rw [hz]
        simp only [step, outside x y (by omega) (by omega),
          outside (x + 1) y (by omega) (by omega), outside (x - 1) y (by omega) (by omega),
          outside x (y + 1) (by omega) (by omega), outside x (y - 1) (by omega) (by omega)]
        decide



  rw [← gridCorrect 25 (by decide)]
  unfold grid rows
  decide +kernel

/-- The exact two-sample continuation test, with no assumption about
the bits in between and no unknown values on the diagonal at radius four. -/
def H1 : Prop :=
  ∀ i : ℕ, let t := 23+2*i; cell 782 t 1 0 = true →
    (cell 782 (t+4) 1 0 = true ↔
     cell 782 t 3 2 = false ∧ (cell 782 t 4 1 = true ∨ cell 782 t 3 0 = true))

/-- Inner of the two sites on the fifth shell. -/
def H2 : Prop := ∀ k : ℕ, cell 782 (25+4*k) 3 2 = false

/-- The outer site supplies a live neighbor (with an axis alternative). -/
def H3 : Prop := ∀ k : ℕ,
  cell 782 (25+4*k) 4 1 = true ∨ cell 782 (25+4*k) 3 0 = true

theorem gate : H1 := by
  intro i
  let t := 23+2*i
  change cell 782 t 1 0 = true → (cell 782 (t+4) 1 0 = true ↔
    cell 782 t 3 2 = false ∧ (cell 782 t 4 1 = true ∨ cell 782 t 3 0 = true))
  intro live
  have e := signal i
  rw [show 23+2*(i+1)=t+2 by unfold t; omega] at e
  change (cell 782 t 2 1).toNat = (cell 782 t 1 0).toNat + _ at e
  rw [live] at e
  have pair : cell 782 t 2 1 = true ∧ cell 782 (t+2) 1 0 = false := by
    cases hs : cell 782 t 2 1 <;> cases ha : cell 782 (t+2) 1 0 <;> simp [hs,ha] at e ⊢
  have e' := signal (i+1)
  rw [show 23+2*(i+1)=t+2 by unfold t; omega,
      show 23+2*(i+1+1)=t+4 by unfold t; omega, pair.2] at e'
  have next : cell 782 (t+4) 1 0 = cell 782 (t+2) 2 1 := by
    cases hs : cell 782 (t+2) 2 1 <;> cases ha : cell 782 (t+4) 1 0 <;>
      simp [hs,ha] at e' ⊢
  let F := fun c e w n s : Bool =>
    (782 : ℕ).testBit (c.toNat + 2*(e.toNat+w.toNat+n.toNat+s.toNat))
  have b : cell 782 (t+1) 1 1 = true := by
    change F (cell 782 t 1 1) (cell 782 t 2 1) (cell 782 t 0 1)
      (cell 782 t 1 2) (cell 782 t 1 0) = true
    rw [swapCoordinates t 1 0, swapCoordinates t 2 1, pair.1, live]
    cases cell 782 t 1 1 <;> rfl
  have c : cell 782 (t+1) 2 0 = false := by
    have off := pair.2
    rw [axisNext (t+1) 1, b, show (1:ℤ)-1=0 by rfl, originOn] at off
    change F (cell 782 (t+1) 1 0) (cell 782 (t+1) 2 0) true true true = false at off
    cases h : cell 782 (t+1) 2 0
    · rfl
    rw [h] at off
    have all (y : Bool) : F y true true true true = true := by cases y <;> rfl
    rw [all] at off
    contradiction
  have cert (s p q h j z : Bool) :
      F s (F q j true h z) true (F p h true h true) false = true ↔
      h = false ∧ (j = true ∨ z = true) := by
    revert s p q h j z
    unfold F
    decide +kernel
  rw [next]
  change F (cell 782 (t+1) 2 1) (cell 782 (t+1) 3 1) (cell 782 (t+1) 1 1)
    (cell 782 (t+1) 2 2) (cell 782 (t+1) 2 0) = true ↔ _
  rw [b,c]
  change F _ (F (cell 782 t 3 1) (cell 782 t 4 1) (cell 782 t 2 1)
    (cell 782 t 3 2) (cell 782 t 3 0)) true
    (F (cell 782 t 2 2) (cell 782 t 3 2) (cell 782 t 1 2) (cell 782 t 2 3)
      (cell 782 t 2 1)) false = true ↔ _
  rw [swapCoordinates t 2 1,swapCoordinates t 3 2,pair.1]
  exact cert _ _ _ _ _ _

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284025_R2.H1 := by
  intro step dark lit
  have on (k : ℕ) : cell 782 (25+4*k) 1 0 = true := by
    induction k with
    | zero => exact seed
    | succ k ih =>
      have s := step (2*k+1)
      dsimp only at s
      rw [show 23+2*(2*k+1)=25+4*k by omega] at s
      rw [show 25+4*(k+1)=25+4*k+4 by omega]
      exact (s ih).mpr ⟨dark k,lit k⟩
  have high (m : ℕ) : m ≤ ∑ i ∈ range (2*m), (cell 782 (23+2*i) 1 0).toNat := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      rw [show 2*(m+1)=2*m+1+1 by omega, sum_range_succ, sum_range_succ,
        show 23+2*(2*m+1)=25+4*m by omega, on m, Bool.toNat_true]
      omega
  intro k N
  refine ⟨2*N, by omega, ?_⟩
  have a := Nat.mul_le_mul_left (2*k) (high N)
  rw [show k*(2*N)=2*k*N by ring]
  exact le_trans a (Nat.le_add_right _ _)

end OMA.R_oeis_a284025_R2_H1_R1
