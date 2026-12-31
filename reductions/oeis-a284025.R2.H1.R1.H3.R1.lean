import OMAReductions.R_oeis_a284025_R2_H1_R1
import Mathlib

-- Reduction oeis-a284025.R2.H1.R1.H3.R1 of step oeis-a284025.R2.H1.R1.H3
-- Credit: @Zihanbubu

namespace OMA.R_oeis_a284025_R2_H1_R1_H3_R1


/-!
# Synchronization at the input of a Rule 782 patch

Source: https://oeis.org/A284025. Patch and induction adapted from our
sibling #407214, extending #402842. Symmetry and array methods from
@erubboli and @perturbedmuffin (#365294), checkerboard pairing from
@qu1r0ra and @thehalvo via R2. See also @Chokyotager's patch (3347972)
and @Chihiro-g's observation about (6,4) and (7,3) (2047118).

Two outer input counts control two memory bits. One pulse turns a bit
on, two or more turn it off, silence preserves it. H1 only compares
reset histories, allowing distinct input words and even simultaneous
dark periods. H2 asks for coverage by the flank on odd ticks. Neither
asks about the two memory cells, the inner patch, or the target sites.
Both are open. We prove the stronger first disjunct from them.
-/
open OMA.S_oeis_a284025
open OMA.R_oeis_a284025_R2 (reflectY)

private def patch (t : ℕ) : Prop :=
      cell 782 t 2 0 = false ∧
      cell 782 t 3 0 = false ∧
      cell 782 t 4 0 = false ∧
      cell 782 t 3 1 = false ∧
      cell 782 t 2 2 = false ∧
      cell 782 t 3 2 = false ∧
      cell 782 t 3 3 = false ∧
      cell 782 t 4 2 = false ∧
      cell 782 t 2 1 = true ∧
      cell 782 t 4 1 = true ∧
      cell 782 t 4 3 = true ∧
      ¬(cell 782 t 5 3 = true ∧ cell 782 t 4 4 = true)

private theorem swapCoordinates (t : ℕ) (x y : ℤ) :
    cell 782 t y x = cell 782 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell, ih y x, ih y (x + 1), ih y (x - 1),
      ih (y + 1) x, ih (y - 1) x]
    congr 1
    ring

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


private theorem advance :
  ∀ t : ℕ, patch t → (patch (t+1) ↔ ¬(cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true ∧ cell 782 t 5 2 = true)) := by
  intro t ht
  unfold patch at ht
  obtain ⟨h20,h30,h40,h31,h22,h32,h33,h42,h21,h41,h43,hguard⟩ := ht
  have g20 : cell 782 (t+1) 2 0 = false := by
    change (782 : ℕ).testBit ((cell 782 t 2 0).toNat + 2 * ((cell 782 t 3 0).toNat + (cell 782 t 1 0).toNat + (cell 782 t 2 1).toNat + (cell 782 t 2 (-1)).toNat)) = false
    rw [reflectY t 2 1, h20, h30, h21]
    cases cell 782 t 1 0 <;> decide
  have g30 : cell 782 (t+1) 3 0 = false := by
    change (782 : ℕ).testBit ((cell 782 t 3 0).toNat + 2 * ((cell 782 t 4 0).toNat + (cell 782 t 2 0).toNat + (cell 782 t 3 1).toNat + (cell 782 t 3 (-1)).toNat)) = false
    rw [reflectY t 3 1, h30, h40, h20, h31]
    decide
  have g40 : cell 782 (t+1) 4 0 = false := by
    change (782 : ℕ).testBit ((cell 782 t 4 0).toNat + 2 * ((cell 782 t 5 0).toNat + (cell 782 t 3 0).toNat + (cell 782 t 4 1).toNat + (cell 782 t 4 (-1)).toNat)) = false
    rw [reflectY t 4 1, h40, h30, h41]
    cases cell 782 t 5 0 <;> decide
  have g31 : cell 782 (t+1) 3 1 = false := by
    change (782 : ℕ).testBit ((cell 782 t 3 1).toNat + 2 * ((cell 782 t 4 1).toNat + (cell 782 t 2 1).toNat + (cell 782 t 3 2).toNat + (cell 782 t 3 0).toNat)) = false
    rw [h31, h41, h21, h32, h30]
    decide
  have g22 : cell 782 (t+1) 2 2 = false := by
    change (782 : ℕ).testBit ((cell 782 t 2 2).toNat + 2 * ((cell 782 t 3 2).toNat + (cell 782 t 1 2).toNat + (cell 782 t 2 3).toNat + (cell 782 t 2 1).toNat)) = false
    rw [swapCoordinates t 2 1, swapCoordinates t 3 2, h22, h32, h21]
    decide
  have g32 : cell 782 (t+1) 3 2 = false := by
    change (782 : ℕ).testBit ((cell 782 t 3 2).toNat + 2 * ((cell 782 t 4 2).toNat + (cell 782 t 2 2).toNat + (cell 782 t 3 3).toNat + (cell 782 t 3 1).toNat)) = false
    rw [h32, h42, h22, h33, h31]
    decide
  have g33 : cell 782 (t+1) 3 3 = false := by
    change (782 : ℕ).testBit ((cell 782 t 3 3).toNat + 2 * ((cell 782 t 4 3).toNat + (cell 782 t 2 3).toNat + (cell 782 t 3 4).toNat + (cell 782 t 3 2).toNat)) = false
    rw [swapCoordinates t 3 2, swapCoordinates t 4 3, h33, h43, h32]
    decide
  have g42 : cell 782 (t+1) 4 2 = false := by
    change (782 : ℕ).testBit ((cell 782 t 4 2).toNat + 2 * ((cell 782 t 5 2).toNat + (cell 782 t 3 2).toNat + (cell 782 t 4 3).toNat + (cell 782 t 4 1).toNat)) = false
    rw [h42, h32, h43, h41]
    cases cell 782 t 5 2 <;> decide
  have g21 : cell 782 (t+1) 2 1 = true := by
    change (782 : ℕ).testBit ((cell 782 t 2 1).toNat + 2 * ((cell 782 t 3 1).toNat + (cell 782 t 1 1).toNat + (cell 782 t 2 2).toNat + (cell 782 t 2 0).toNat)) = true
    rw [h21, h31, h22, h20]
    cases cell 782 t 1 1 <;> decide
  have g41 : cell 782 (t+1) 4 1 = true := by
    change (782 : ℕ).testBit ((cell 782 t 4 1).toNat + 2 * ((cell 782 t 5 1).toNat + (cell 782 t 3 1).toNat + (cell 782 t 4 2).toNat + (cell 782 t 4 0).toNat)) = true
    rw [h41, h31, h42, h40]
    cases cell 782 t 5 1 <;> decide
  have g43 : cell 782 (t+1) 4 3 = true := by
    change (782 : ℕ).testBit ((cell 782 t 4 3).toNat + 2 * ((cell 782 t 5 3).toNat + (cell 782 t 3 3).toNat + (cell 782 t 4 4).toNat + (cell 782 t 4 2).toNat)) = true
    rw [h43, h33, h42]
    cases m : cell 782 t 5 3 <;> cases n : cell 782 t 4 4 <;> simp [m,n] at hguard <;> decide

  have edge : (cell 782 (t+1) 5 3 = true ∧ cell 782 (t+1) 4 4 = true) ↔
      cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true ∧ cell 782 t 5 2 = true := by
    change ((782 : ℕ).testBit ((cell 782 t 5 3).toNat + 2 * ((cell 782 t 6 3).toNat + (cell 782 t 4 3).toNat + (cell 782 t 5 4).toNat + (cell 782 t 5 2).toNat)) = true ∧
      (782 : ℕ).testBit ((cell 782 t 4 4).toNat + 2 * ((cell 782 t 5 4).toNat + (cell 782 t 3 4).toNat + (cell 782 t 4 5).toNat + (cell 782 t 4 3).toNat)) = true) ↔ _
    rw [swapCoordinates t 4 3, swapCoordinates t 5 4, h43]
    cases cell 782 t 5 3 <;> cases cell 782 t 4 4 <;>
      cases cell 782 t 5 4 <;> cases cell 782 t 6 3 <;> cases cell 782 t 5 2 <;> decide
  simp only [patch, g20, g30, g40, g31, g22, g32, g33, g42, g21, g41, g43, true_and, edge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem base :
    cell 782 25 4 1 = true ∧ patch 29 ∧
    cell 782 29 5 3 = false ∧ cell 782 29 6 2 = false ∧
    cell 782 29 5 2 = true ∧ cell 782 29 6 3 = false ∧
    cell 782 29 6 4 = true ∧ cell 782 29 7 3 = true := by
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



  unfold patch
  simp only [← gridCorrect 25 (by decide), ← gridCorrect 29 (by decide)]
  unfold grid rows
  decide +kernel


private def off (f : ℕ → ℕ) (t : ℕ) : Prop :=
  ∃ s, 29 ≤ s ∧ s < t ∧ 2 ≤ f s ∧ ∀ r, s < r → r < t → f r ≠ 1

private theorem nextOff (f : ℕ → ℕ) (t : ℕ) (ht : 29 ≤ t) :
    off f (t+1) ↔ 2 ≤ f t ∨ off f t ∧ f t ≠ 1 := by
  constructor
  · rintro ⟨s,hs,lt,h,after⟩
    by_cases he : s = t
    · subst s; exact Or.inl h
    exact Or.inr ⟨⟨s,hs,by omega,h,fun r l u => after r l (by omega)⟩,after t (by omega) (by omega)⟩
  · rintro (h|⟨⟨s,hs,lt,h,after⟩,ne⟩)
    · exact ⟨t,ht,by omega,h,fun r l u => by omega⟩
    refine ⟨s,hs,by omega,h,?_⟩
    intro r l u
    by_cases he : r = t
    · subst r; exact ne
    exact after r l (by omega)

private theorem bitUpdate (c : Bool) (n : ℕ) (hn : n ≤ 3) :
    ((782 : ℕ).testBit (c.toNat + 2*n) = false ↔ 2 ≤ n ∨ c = false ∧ n ≠ 1) := by
  interval_cases n <;> cases c <;> decide +kernel

private theorem bound (x y z : Bool) : x.toNat + y.toNat + z.toNat ≤ 3 := by
  cases x <;> cases y <;> cases z <;> decide

def H1 : Prop :=
  let a := fun t : ℕ => (cell 782 t 5 4).toNat + (cell 782 t 6 5).toNat + (cell 782 t 7 4).toNat
  let b := fun t : ℕ => (cell 782 t 8 3).toNat + (cell 782 t 7 2).toNat + (cell 782 t 7 4).toNat
  let off := fun (f : ℕ → ℕ) (t : ℕ) =>
    ∃ s, 29 ≤ s ∧ s < t ∧ 2 ≤ f s ∧ ∀ r, s < r → r < t → f r ≠ 1
  ∀ t : ℕ, 29 ≤ t → (off a t ↔ off b t)

def H2 : Prop :=
  ∀ k : ℕ, cell 782 (29+2*k) 6 1 = true ∨ cell 782 (29+2*k) 7 2 = true

section
set_option maxHeartbeats 3000000 in
theorem inner (sync : H1) (flank : H2) (t : ℕ) (ht : 29 ≤ t) : patch t := by
  let a := fun t : ℕ => (cell 782 t 5 4).toNat + (cell 782 t 6 5).toNat + (cell 782 t 7 4).toNat
  let b := fun t : ℕ => (cell 782 t 8 3).toNat + (cell 782 t 7 2).toNat + (cell 782 t 7 4).toNat
  have cover (n : ℕ) (lo : 29 ≤ n) : cell 782 n 6 1 = true ∨ cell 782 n 7 2 = true := by
    obtain ⟨k,hk⟩ : ∃ k : ℕ, n = 29+2*k ∨ n = (29+2*k)+1 := ⟨(n-29)/2,by omega⟩
    rcases hk with rfl|rfl
    · exact flank k
    rw [paired (29+2*k) 6 1 (by omega),paired (29+2*k) 7 2 (by omega)]
    exact flank k
  suffices patch t ∧ cell 782 t 5 3 = false ∧ cell 782 t 6 2 = false ∧
      cell 782 t 5 2 = true ∧ cell 782 t 6 3 = false ∧
      (cell 782 t 6 4 = false ↔ off a t) ∧ (cell 782 t 7 3 = false ↔ off b t) from this.1
  induction t,ht using Nat.le_induction with
  | base =>
    obtain ⟨_,hp,h53,h62,h52,h63,x,y⟩ := base
    refine ⟨hp,h53,h62,h52,h63,?_⟩
    have no (f : ℕ → ℕ) : ¬off f 29 := by rintro ⟨s,l,u,_⟩; omega
    simp [x,y,no]
  | succ t ht ih =>
    obtain ⟨hp,h53,h62,h52,h63,x,y⟩ := ih
    have step := (advance t hp).mpr (by simp [h63])
    obtain ⟨_,_,_,_,_,_,_,h42,_,_,h43,_⟩ := hp
    have eq : cell 782 t 6 4 = cell 782 t 7 3 := by
      have m : off a t ↔ off b t := sync t ht
      have e := (x.trans m).trans y.symm
      revert e
      cases cell 782 t 6 4 <;> cases cell 782 t 7 3 <;> decide
    refine ⟨step,?_,?_,?_,?_,?_,?_⟩
    · change ((782 : ℕ).testBit ((cell 782 t 5 3).toNat + 2 * ((cell 782 t 6 3).toNat + (cell 782 t 4 3).toNat + (cell 782 t 5 4).toNat + (cell 782 t 5 2).toNat))) = false
      rw [h53,h63,h43,h52]
      cases cell 782 t 5 4 <;> decide
    · change ((782 : ℕ).testBit ((cell 782 t 6 2).toNat + 2 * ((cell 782 t 7 2).toNat + (cell 782 t 5 2).toNat + (cell 782 t 6 3).toNat + (cell 782 t 6 1).toNat))) = false
      rw [h62,h52,h63]
      rcases cover t ht with h|h
      · rw [h]; cases cell 782 t 7 2 <;> decide
      · rw [h]; cases cell 782 t 6 1 <;> decide
    · change ((782 : ℕ).testBit ((cell 782 t 5 2).toNat + 2 * ((cell 782 t 6 2).toNat + (cell 782 t 4 2).toNat + (cell 782 t 5 3).toNat + (cell 782 t 5 1).toNat))) = true
      rw [h52,h62,h42,h53]
      cases cell 782 t 5 1 <;> decide
    · change ((782 : ℕ).testBit ((cell 782 t 6 3).toNat + 2 * ((cell 782 t 7 3).toNat + (cell 782 t 5 3).toNat + (cell 782 t 6 4).toNat + (cell 782 t 6 2).toNat))) = false
      rw [h63,h53,h62,eq]
      cases cell 782 t 7 3 <;> decide
    · change ((782 : ℕ).testBit ((cell 782 t 6 4).toNat + 2 * ((cell 782 t 7 4).toNat + (cell 782 t 5 4).toNat + (cell 782 t 6 5).toNat + (cell 782 t 6 3).toNat))) = false ↔ off a (t+1)
      have hn : (cell 782 t 7 4).toNat + (cell 782 t 5 4).toNat + (cell 782 t 6 5).toNat + (cell 782 t 6 3).toNat = a t := by
        rw [h63]
        simp only [a, Bool.toNat_false]
        omega
      rw [hn,bitUpdate _ _ (bound _ _ _),nextOff a t ht,x]
    · change ((782 : ℕ).testBit ((cell 782 t 7 3).toNat + 2 * ((cell 782 t 8 3).toNat + (cell 782 t 6 3).toNat + (cell 782 t 7 4).toNat + (cell 782 t 7 2).toNat))) = false ↔ off b (t+1)
      have hn : (cell 782 t 8 3).toNat + (cell 782 t 6 3).toNat + (cell 782 t 7 4).toNat + (cell 782 t 7 2).toNat = b t := by
        rw [h63]
        simp only [b, Bool.toNat_false]
        omega
      rw [hn,bitUpdate _ _ (bound _ _ _),nextOff b t ht,y]

end

theorem main : H1 → H2 → OMA.R_oeis_a284025_R2_H1_R1.H3 := by
  intro h g k
  left
  by_cases z : k = 0
  · subst k; exact base.1
  obtain ⟨_,_,_,_,_,_,_,_,_,u,_,_⟩ := inner h g (25+4*k) (by omega)
  exact u

end OMA.R_oeis_a284025_R2_H1_R1_H3_R1
