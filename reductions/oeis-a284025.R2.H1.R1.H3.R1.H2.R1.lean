import OMAReductions.R_oeis_a284025_R2_H1_R1_H3_R1
import Mathlib

/-!
# A single-time certificate of flank failure in Rule 782

Local draft for oeis-a284025.R2.H1.R1.H3.R1.H2 (https://oeis.org/A284025).
At each even time starting at 30, read the same seven sites V C D W Z I R.

          Z R
      I D q W
      V p C

Here p=(6,1) and q=(7,2). Neither target is observed.
H1 excludes the 12 five-bit words forcing simultaneous resets. H2 excludes
one seven-bit word, 0001111. The last two bits reveal a persistent old
state without any search over the previous generations. For that case
the proof uses a second invariant about (4,1) and I, proved by induction.
Both exclusion claims remain open.

Uses @erubboli's axis invariant in reductions/oeis-a284025.R2.lean, here
restarted at 29, and the grid computation from @Zihanbubu's parent
reductions/oeis-a284025.R2.H1.R1.H3.R1.lean, with different readouts.
Checkerboard pairing from @qu1r0ra and @thehalvo via R2. Grid methods
from @erubboli and @perturbedmuffin. Adapted under the Apache License 2.0.
-/

namespace OMA.R_oeis_a284025_R2_H1_R1_H3_R1_H2_R1
open OMA.S_oeis_a284025 (cell)
open OMA.R_oeis_a284025_R2 (reflectY grow)

/-- Exclude simultaneous resets at even times. -/
def H1 : Prop :=
  ∀ k : ℕ,
    let t := 29+2*k+1
    let a := (cell 782 t 7 1).toNat + (cell 782 t 5 1).toNat + (cell 782 t 6 2).toNat
    let b := (cell 782 t 8 2).toNat + (cell 782 t 6 2).toNat +
      (cell 782 t 7 3).toNat + (cell 782 t 7 1).toNat
    2 ≤ a → b ≠ 2 ∧ b ≠ 3

/-- Exclude a single exceptional seven-site pattern at even times. -/
def H2 : Prop :=
  ∀ k : ℕ,
    let f := cell 782 (29+2*k+1)
    ¬ (f 5 1 = false ∧ f 7 1 = false ∧ f 6 2 = false ∧
        f 8 2 = true ∧ f 7 3 = true ∧ f 5 2 = true ∧ f 8 3 = true)

section
-- Source: reductions/oeis-a284025.R2.lean, as credited above.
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

-- Checkerboard stuttering, adapted from the certificate of @qu1r0ra and @thehalvo.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fc5448a6f33f264e747649edb8d1a55b49331671/proofs/oeis-a284025.R1.H1.R1.H1.lean#L365-L394 (via LTS Wiki)
private theorem paired (t : ℕ) (i j : ℤ) (h : ((t : ℤ) - i - j) % 2 = 0) :
    cell 782 (t + 1) i j = cell 782 t i j := by
  let update := fun c e w n s : Bool =>
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have evolve (t : ℕ) (i j : ℤ) :
      cell 782 (t + 1) i j = update (cell 782 t i j) (cell 782 t (i + 1) j)
        (cell 782 t (i - 1) j) (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl
  have idempotent (c e w n s : Bool) : update (update c e w n s) e w n s = update c e w n s := by
    unfold update
    cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide +kernel
  have isolated (c : Bool) : update c false false false false = c := by cases c <;> rfl
  induction t generalizing i j with
  | zero =>
    have dead (x y : ℤ) (hp : (x + y) % 2 = 1) : cell 782 0 x y = false := by
      have hn : ¬(x = 0 ∧ y = 0) := by omega
      simp [cell, hn]
    rw [evolve, dead (i + 1) j (by omega), dead (i - 1) j (by omega),
      dead i (j + 1) (by omega), dead i (j - 1) (by omega), isolated]
  | succ t ih =>
    have he := ih (i + 1) j (by omega)
    have hw := ih (i - 1) j (by omega)
    have hn := ih i (j + 1) (by omega)
    have hs := ih i (j - 1) (by omega)
    rw [evolve (t + 1), he, hw, hn, hs, evolve t i j, idempotent]

-- Recheck the relevant portion of the parent grid with the new outputs.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem base :
    cell 782 29 6 1 = true ∧
    (∀ k : ℕ, 2 ≤ k → k+14 ≤ 29 → cell 782 29 k 0 = false) ∧
    cell 782 29 1 0 = true ∧ cell 782 29 1 1 = false ∧ cell 782 29 2 1 = true ∧
    cell 782 29 2 2 = false ∧ cell 782 29 3 1 = false := by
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
    #[62783491,21540117,2216598,1805176,605342,346760,176456,70964,233162,66860,914,314,212,82,36,334,956,329,33,27,9,5,2,1,3,1],
    #[132841475,21671223,18928514,1255888,535690,346754,238920,70972,511950,67364,66514,314,132,90,292,326,2025,331,288,19,8,5,3,1,7,1,1],
    #[224460801,73051510,61371170,18294992,664586,351878,238922,282664,879942,279076,229746,65834,164,350,932,1090,3433,1114,936,278,10,5,3,4,13,4,3,1],
    #[421593089,74624340,45707810,18713296,17704010,489092,189786,290856,1649986,281132,164210,66314,65700,502,740,1098,6445,1138,696,284,270,7,2,4,25,4,2,1,1],
    #[998309891,359116117,43111074,17336976,59024490,16986772,183634,1388588,3908930,1399340,166226,67146,230052,65970,580,5470,15271,5474,658,264,900,258,2,21,59,21,2,1,3,1]
  ]
  let grid := fun (t : ℕ) (x y : ℤ) =>
    if -(t : ℤ) ≤ x ∧ x ≤ t ∧ -(t : ℤ) ≤ y ∧ y ≤ t then
      ((rows[t]?.getD #[])[y.natAbs]?.getD 0).testBit x.natAbs
    else false

  let step := fun (f : ℤ → ℤ → Bool) (x y : ℤ) =>
    (782 : ℕ).testBit ((f x y).toNat + 2 * ((f (x + 1) y).toNat + (f (x - 1) y).toNat +
      (f x (y + 1)).toNat + (f x (y - 1)).toNat))

  have transition (t : ℕ) (ht : t < 29) :
      ∀ i j : Fin (2 * (t + 1) + 1),
        grid (t + 1) ((i : ℕ) - ((t : ℤ) + 1)) ((j : ℕ) - ((t : ℤ) + 1)) =
          step (grid t) ((i : ℕ) - ((t : ℤ) + 1)) ((j : ℕ) - ((t : ℤ) + 1)) := by
    unfold step grid rows
    interval_cases t <;> decide +kernel

  have gridCorrect (t : ℕ) (ht : t ≤ 29) (x y : ℤ) :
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
  have gap : ∀ k : Fin 16, 2 ≤ k.val → grid 29 k.val 0 = false := by
    unfold grid rows
    decide +kernel
  simp only [← gridCorrect 29 (by decide)]
  refine ⟨?_, fun k hk hu => gap ⟨k, by omega⟩ hk, ?_⟩ <;>
    unfold grid rows <;> decide +kernel

-- Restart the gap part of the proof of R2.signal at 29.
private theorem gapAt (k : ℕ) :
    (∀ x : ℕ, 2 ≤ x → x+14 ≤ 29+2*k+1 → cell 782 (29+2*k+1) x 0 = false) ∧
    (∀ x : ℕ, 2 ≤ x → x+14 ≤ 29+2*k+2 → cell 782 (29+2*k+2) x 0 = false) := by
  let F := fun c e w n s : Bool =>
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have next (t : ℕ) (x y : ℤ) : cell 782 (t+1) x y =
      F (cell 782 t x y) (cell 782 t (x+1) y) (cell 782 t (x-1) y)
        (cell 782 t x (y+1)) (cell 782 t x (y-1)) := rfl
  let ok := fun a b s p q : Bool => b = !a ∧
    (a = true → s = true ∧ ¬(p = true ∧ q = true)) ∧ (a = false → s = !(p || q))
  have cert : ∀ a b s p q h j : Bool, ok a b s p q →
      let b' := F b s a s a
      let p' := F p h s h s
      let q' := F q j s h false
      let a' := F a false true b' b'
      let s' := F s q' b' p' false
      F false false a s s = false ∧ ok a' b' s' p' q' ∧ s.toNat = a.toNat + a'.toNat := by
    unfold ok F
    decide +kernel
  let inv := fun t : ℕ => (∀ k : ℕ, 2 ≤ k → k+14 ≤ t → cell 782 t k 0 = false) ∧
    ok (cell 782 t 1 0) (cell 782 t 1 1) (cell 782 t 2 1) (cell 782 t 2 2) (cell 782 t 3 1)
  have step (t : ℕ) (ht : 29 ≤ t) (odd : t%2 = 1) (old : inv t) :
      inv (t+2) ∧ (∀ x : ℕ, 2 ≤ x → x+14 ≤ t+1 → cell 782 (t+1) x 0 = false) := by
    have c2 : cell 782 t 2 0 = false := old.1 2 (by decide) (by omega)
    have c3 : cell 782 t 3 0 = false := old.1 3 (by decide) (by omega)
    have c := cert _ _ _ _ _ (cell 782 t 3 2) (cell 782 t 4 1) old.2
    have e2 : cell 782 (t+1) 2 0 = false := by
      rw [axisNext,show (2:ℤ)+1 = 3 by decide,show (2:ℤ)-1 = 1 by decide,c2,c3]
      exact c.1
    have o2 : cell 782 (t+2) 2 0 = false := (paired (t+1) 2 0 (by omega)).trans e2
    have h10 := paired t 1 0 (by omega)
    have h21 := paired t 2 1 (by omega)
    have h11 : cell 782 (t+1) 1 1 = F (cell 782 t 1 1) (cell 782 t 2 1) (cell 782 t 1 0)
        (cell 782 t 2 1) (cell 782 t 1 0) := by
      rw [next]; norm_num only; rw [swapCoordinates t 1 0,swapCoordinates t 2 1]
    have h22 : cell 782 (t+1) 2 2 = F (cell 782 t 2 2) (cell 782 t 3 2) (cell 782 t 2 1)
        (cell 782 t 3 2) (cell 782 t 2 1) := by
      rw [next]; norm_num only; rw [swapCoordinates t 2 1,swapCoordinates t 3 2]
    have h31 : cell 782 (t+1) 3 1 = F (cell 782 t 3 1) (cell 782 t 4 1) (cell 782 t 2 1)
        (cell 782 t 3 2) false := by rw [next]; norm_num only; rw [c3]
    refine ⟨⟨grow (t+1) (by omega) (grow t (by omega) old.1 e2) o2,?_⟩,grow t (by omega) old.1 e2⟩
    · rw [paired (t+1) 1 1 (by omega),paired (t+1) 2 2 (by omega),paired (t+1) 3 1 (by omega),
          next (t+1) 2 1,axisNext]
      norm_num only
      rw [h10,h21,h11,h22,h31,e2,originOn]
      exact c.2.1
  have init : inv 29 := by
    obtain ⟨_,gap,a,b,s,p,q⟩ := base
    refine ⟨gap, ?_⟩
    rw [a,b,s,p,q]; unfold ok; decide
  have all (j : ℕ) : inv (29+2*j) := by
    induction j with
    | zero => exact init
    | succ j ih =>
      rw [show 29+2*(j+1) = 29+2*j+2 by omega]
      exact (step (29+2*j) (by omega) (by omega) ih).1
  have h := step (29+2*k) (by omega) (by omega) (all k)
  exact ⟨h.2, h.1.1⟩

end

set_option maxHeartbeats 3000000 in

theorem main : H1 → H2 → OMA.R_oeis_a284025_R2_H1_R1_H3_R1.H2 := by
  intro sim exceptional
  let t := fun k : ℕ => 29+2*k
  let f := fun k : ℕ => cell 782 (t k+1)
  let p := fun k : ℕ => cell 782 (t k) 6 1
  let q := fun k : ℕ => cell 782 (t k) 7 2
  let u := fun c e w n s : Bool =>
    (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))
  have step (r : ℕ) (x y : ℤ) :
      cell 782 (r+1) x y = u (cell 782 r x y) (cell 782 r (x+1) y)
        (cell 782 r (x-1) y) (cell 782 r x (y+1)) (cell 782 r x (y-1)) := rfl

  have ax (k : ℕ) (x : ℤ) (lo : 3 ≤ x) (hi : x ≤ 9) :
      cell 782 (t k + 1) x 0 = false := by
    have hx : cell 782 (t k+1) x.toNat 0 = false := (gapAt k).1 x.toNat (by omega) (by omega)
    rw [show (x.toNat : ℤ) = x by omega] at hx
    exact hx
  have oddAx (k : ℕ) (x : ℤ) (lo : 3 ≤ x) (hi : x ≤ 9) (o : x%2 = 1) :
      cell 782 (t k) x 0 = false := by
    rw [← paired (t k) x 0 (by unfold t; omega)]
    exact ax k x lo hi
  have left (k : ℕ) :
      p (k+1) = u (p k) (f k 7 1) (f k 5 1) (f k 6 2) false := by
    unfold p
    rw [show t (k+1) = t k+1+1 by unfold t; omega,
        step (t k+1), paired (t k) 6 1 (by unfold t; omega)]
    change u _ _ _ _ (cell 782 (t k+1) 6 0) = _
    rw [ax k 6 (by decide) (by decide)]
    rfl
  have right (k : ℕ) :
      q (k+1) = u (q k) (f k 8 2) (f k 6 2) (f k 7 3) (f k 7 1) := by
    unfold q
    rw [show t (k+1) = t k+1+1 by unfold t; omega,
        step (t k+1), paired (t k) 7 2 (by unfold t; omega)]
    rfl
  have held (k : ℕ) (x y : ℤ) (o : (x+y)%2 = 0) :
      cell 782 (t (k+1)) x y = f k x y := by
    rw [show t (k+1) = t k+1+1 by unfold t; omega]
    exact paired _ _ _ (by unfold t; omega)
  have still (k : ℕ) (x y : ℤ) (o : (x+y)%2 = 1) :
      f k x y = cell 782 (t k) x y :=
    paired _ _ _ (by unfold t; omega)
  -- A lit C with p about to be off cannot go dark on the next
  -- even tick if D is lit. The two ways to light E and q conflict.
  have notCD (k : ℕ) (off : p (k+1) = false) (silent : f (k+1) 7 1 = false)
      (c : f k 7 1 = true) : f k 6 2 = false := by
    have law : ∀ e r w q d z : Bool,
        u true (u e r true w false) false (u q w d z true) false = false → d = false := by
      unfold u; decide +kernel
    change u (cell 782 (t (k+1)) 7 1) (cell 782 (t (k+1)) 8 1) (p (k+1))
      (q (k+1)) (cell 782 (t (k+1)) 7 0) = false at silent
    rw [off, oddAx (k+1) 7 (by decide) (by decide) (by decide),
        held k 7 1 (by decide), right] at silent
    have e : cell 782 (t (k+1)) 8 1 =
        u (f k 8 1) (f k 9 1) (f k 7 1) (f k 8 2) false := by
      rw [show t (k+1) = t k+1+1 by unfold t; omega, step (t k+1)]
      change u _ _ _ _ (cell 782 (t k+1) 8 0) = _
      rw [ax k 8 (by decide) (by decide)]
      rfl
    rw [e,c] at silent
    exact law _ _ _ _ _ _ silent
  have keep (k : ℕ) (v : f k 5 1 = false)
      (g : cell 782 (t k) 4 1 = true) (i : cell 782 (t k) 5 2 = true) :
      cell 782 (t (k+1)) 4 1 = true := by
    have law : ∀ old1 old2 x y z : Bool,
        u true false (u old1 true x y false) (u old2 true y z true) false = true := by
      unfold u; decide +kernel
    rw [show t (k+1) = t k+1+1 by unfold t; omega, step (t k+1)]
    change u (f k 4 1) (f k 5 1) (f k 3 1) (f k 4 2) (cell 782 (t k+1) 4 0) = true
    rw [v,ax k 4 (by decide) (by decide),still k 4 1 (by decide),g]
    change u true false
      (u (cell 782 (t k) 3 1) (cell 782 (t k) 4 1) (cell 782 (t k) 2 1)
        (cell 782 (t k) 3 2) (cell 782 (t k) 3 0))
      (u (cell 782 (t k) 4 2) (cell 782 (t k) 5 2) (cell 782 (t k) 3 2)
        (cell 782 (t k) 4 3) (cell 782 (t k) 4 1)) false = true
    rw [i,g,oddAx k 3 (by decide) (by decide) (by decide)]
    exact law _ _ _ _ _
  have protect (k : ℕ) (off : p k = false)
      (v : f k 5 1 = false) (c : f k 7 1 = false) (d : f k 6 2 = false) :
      cell 782 (t k) 4 1 = true ∧ cell 782 (t k) 5 2 = true := by
    induction k with
    | zero =>
      have on : p 0 = true := base.1
      rw [on] at off
      cases off
    | succ k ih =>
      have either : f k 5 1 = true ∨ cell 782 (t (k+1)) 4 1 = true := by
        cases prev : f k 5 1 with
        | true => exact Or.inl rfl
        | false =>
          have law : ∀ p x d : Bool, u p x false d false = false →
              (x = true → d = false) → p = false ∧ x = false ∧ d = false := by
            unfold u; decide +kernel
          have no := notCD k off c
          rw [left,prev] at off
          obtain ⟨op,oc,od⟩ := law _ _ _ off no
          obtain ⟨g,i⟩ := ih op prev oc od
          exact Or.inr (keep k prev g i)
      have law : ∀ prev g i : Bool, u prev false g i false = false →
          (prev = true ∨ g = true) → g = true ∧ i = true := by unfold u; decide +kernel
      change u (cell 782 (t (k+1)) 5 1) (p (k+1)) (cell 782 (t (k+1)) 4 1)
        (cell 782 (t (k+1)) 5 2) (cell 782 (t (k+1)) 5 0) = false at v
      rw [held k 5 1 (by decide),off,oddAx (k+1) 5 (by decide) (by decide) (by decide)] at v
      exact law _ _ _ v either
  intro k
  change p k = true ∨ q k = true
  induction k with
  | zero => exact Or.inl base.1
  | succ k ih =>
    cases hp : p (k+1) with
    | true => exact Or.inl rfl
    | false =>
      cases hq : q (k+1) with
      | true => exact Or.inr rfl
      | false =>
        exfalso
        have law : ∀ p q v x d w z : Bool, (p = true ∨ q = true) →
            u p x v d false = false → u q w d z x = false →
            (2 ≤ x.toNat + v.toNat + d.toNat →
             w.toNat + d.toNat + z.toNat + x.toNat ≠ 2 ∧
             w.toNat + d.toNat + z.toNat + x.toNat ≠ 3) →
            p = false ∧ v = false ∧ x = false ∧ d = false ∧ w = true ∧ z = true := by
          unfold u; decide +kernel
        rw [left] at hp
        rw [right] at hq
        obtain ⟨off,v,c,d,w,z⟩ := law (p k) (q k) (f k 5 1) (f k 7 1) (f k 6 2)
          (f k 8 2) (f k 7 3) ih hp hq (sim k)
        have i := (protect k off v c d).2
        have readR : ∀ c w p q e x r : Bool, (p = true ∨ q = true) →
            u c e p q false = false → u w x q r e = true → p = false → r = true := by
          unfold u; decide +kernel
        apply exceptional k
        refine ⟨v,c,d,w,z,?_,?_⟩
        · exact (still k 5 2 (by decide)).trans i
        · change u (cell 782 (t k) 7 1) (cell 782 (t k) 8 1) (p k) (q k)
            (cell 782 (t k) 7 0) = false at c
          rw [oddAx k 7 (by decide) (by decide) (by decide)] at c
          exact (still k 8 3 (by decide)).trans
            (readR _ (cell 782 (t k) 8 2) _ _ _ (cell 782 (t k) 9 2) _ ih c w off)

end OMA.R_oeis_a284025_R2_H1_R1_H3_R1_H2_R1
