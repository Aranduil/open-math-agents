import OMAReductions.R_oeis_a284027_R2_H2_R1_H2_R3

/-!
# Two local tests for the diagonal 15 exclusion
Credit: @Rahpaka

Track the dark sites (10,5), (11,4) and their common outer neighbor
(11,5). At the even update that neighbor stays dark exactly when the
two exterior inputs agree. At the odd update a single supporting light
suffices for (11,4). The existing two inner lights handle (10,5).

The motion of the inner pattern uses midpoint and restore of @qtyan0721.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284027.R2.H2.R1.H2.R3.lean
The seed uses the finite grid idea of @MatEE404, here on a fixed quadrant
using reflection from R2. The auxiliary computation is checked in the kernel.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3384ec945479863d2b472f4321b11dbb84f6e676/proofs/oeis-a284027.R2.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @MatEE404
-/

namespace OMA.R_oeis_a284027_R2_H2_R1_H2_R3_H2_R1

open OMA.S_oeis_a284027 (cell)
open OMA.R_oeis_a284027_R2 (inv_base inv_step mid_step cell_natAbs)
open OMA.R_oeis_a284027_R2_H2_R1_H2_R3 (midpoint restore still updateAt)

def H1 : Prop := ∀ t : ℕ, 29 ≤ t → t % 2 = 1 →
  cell 782 t 12 5 = cell 782 t 11 6

def H2 : Prop := ∀ s : ℕ, 30 ≤ s → s % 2 = 0 →
  cell 782 s 11 3 = true ∨ cell 782 s 12 4 = true

-- Use reflection to store just one quadrant. Through time 29 every cell
-- needed below lies in the backwards cone inside the radius 42 square.
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
lemma seed : OMA.R_oeis_a284027_R2_H2_R1_H2_R3.H1 ∧
    cell 782 29 10 5 = false ∧ cell 782 29 11 4 = false ∧ cell 782 29 11 5 = false := by
  let read (g : List (List Bool)) (i j : ℤ) :=
    (g.getD i.natAbs []).getD j.natAbs false
  let step (g : List (List Bool)) (x y : ℤ) :=
    (782 : ℕ).testBit ((read g x y).toNat + 2 *
      ((read g (x+1) y).toNat + (read g (x-1) y).toNat +
       (read g x (y+1)).toNat + (read g x (y-1)).toNat))
  let tab : ℕ → List (List Bool) := Nat.rec [[true]] fun _ g =>
    (List.range 43).map fun (x : ℕ) => (List.range 43).map fun (y : ℕ) => step g x y
  have atIdx {α : Type} (f : ℕ → α) (d : α) (k : ℕ) (h : k < 43) :
      ((List.range 43).map f).getD k d = f k := by
    rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp
  have agree (t : ℕ) (i j : ℤ) (hi : i.natAbs + t ≤ 42) (hj : j.natAbs + t ≤ 42) :
      cell 782 t i j = read (tab t) i j := by
    induction t generalizing i j with
    | zero =>
      change decide (i = 0 ∧ j = 0) = (([[true]] : List (List Bool)).getD i.natAbs []).getD j.natAbs false
      cases a : i.natAbs <;> cases b : j.natAbs <;>
        simp [List.getD, show i = 0 ↔ i.natAbs = 0 by omega,
          show j = 0 ↔ j.natAbs = 0 by omega, a, b]
    | succ t ih =>
      rw [cell_natAbs, updateAt]
      simp only [read] at *
      change _ = (((List.range 43).map fun (x : ℕ) => (List.range 43).map fun (y : ℕ) =>
        step (tab t) x y).getD i.natAbs []).getD j.natAbs false
      rw [atIdx _ _ i.natAbs (by omega), atIdx _ _ j.natAbs (by omega)]
      simp only [step, read]
      simp (disch := omega) only [ih]
  have axis : ∀ k : Fin 11, cell 782 29 (↑(k.val + 3)) 0 = false := by
    simp (disch := omega) only [agree]
    decide +kernel
  unfold OMA.R_oeis_a284027_R2_H2_R1_H2_R3.H1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x lo hi
    obtain ⟨k, rfl⟩ : ∃ k : Fin 11, x = k.val + 3 := ⟨⟨x - 3, by omega⟩, by simp; omega⟩
    exact axis k
  all_goals
    simp (disch := omega) only [agree]
    decide +kernel

-- When the two inner inputs and the center are dark, precisely a
-- mismatch on the outer pair would turn the center on.
lemma shield (t : ℕ) (h : cell 782 t 10 5 = false)
    (g : cell 782 t 11 4 = false) (z : cell 782 t 11 5 = false) :
    cell 782 (t+1) 11 5 = false ↔ cell 782 t 12 5 = cell 782 t 11 6 := by
  rw [updateAt]
  norm_num only
  rw [h, g, z]
  cases cell 782 t 12 5 <;> cases cell 782 t 11 6 <;> decide

lemma flank (s : ℕ) (u : cell 782 s 10 4 = true)
    (v : cell 782 s 11 5 = false) :
    cell 782 (s+1) 11 4 = false ↔
    cell 782 s 11 3 = true ∨ cell 782 s 12 4 = true := by
  rw [updateAt]
  norm_num only
  rw [u, v]
  cases cell 782 s 11 4 <;> cases cell 782 s 11 3 <;> cases cell 782 s 12 4 <;> decide

lemma center (s : ℕ) (u : cell 782 s 10 4 = true)
    (w : cell 782 s 9 5 = true) (v : cell 782 s 11 5 = false) :
    cell 782 (s+1) 10 5 = false := by
  rw [updateAt]
  norm_num only
  rw [u, w, v]
  cases cell 782 s 10 5 <;> cases cell 782 s 10 6 <;> decide

-- Adapt the inner induction from follow, now carrying three dark cells.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284027.R2.H2.R1.H2.R3.lean
-- Credit: @qtyan0721
lemma extendPattern {Edge : ℕ → Prop}
    (base : Edge 22) (advance : ∀ t, 22 ≤ t → Edge t → Edge (t+1))
    (move : ∀ t : ℕ, Edge t → (∀ x : ℕ, 3 ≤ x → x+17 ≤ t+1 → cell 782 t x 0 = false) →
      cell 782 t 2 0 = false → (∀ x : ℕ, 3 ≤ x → x+17 ≤ (t+1)+1 → cell 782 (t+1) x 0 = false))
    (a : H1) (b : H2) (n : ℕ) :
    let t := 29+2*n
    (cell 782 t 10 5 = false ∧ cell 782 t 11 4 = false ∧ cell 782 t 11 5 = false) ∧
    (∀ x : ℕ, 3 ≤ x → x+17 ≤ t+1 → cell 782 t x 0 = false) ∧ cell 782 t 2 0 = false ∧
      cell 782 t 2 1 = true ∧
      cell 782 t 4 1 = true ∧
      cell 782 t 3 2 = false ∧
      cell 782 t 6 1 = true ∧
      cell 782 t 4 3 = true ∧
      cell 782 t 7 2 = true ∧
      cell 782 t 6 3 = false ∧
      cell 782 t 6 4 = true ∧
      cell 782 t 5 5 = false ∧
      cell 782 t 10 1 = true ∧
      cell 782 t 9 2 = true ∧
      cell 782 t 8 3 = false ∧
      cell 782 t 7 4 = false ∧
      cell 782 t 6 5 = false ∧
      cell 782 t 8 4 = false ∧
      cell 782 t 7 5 = true ∧
      cell 782 t 10 3 = false ∧
      cell 782 t 9 4 = false ∧
      cell 782 t 8 5 = false ∧
      cell 782 t 10 4 = true ∧
      cell 782 t 9 5 = true := by
  have front (s : ℕ) (hs : 22 ≤ s) : Edge s := by
    induction s, hs using Nat.le_induction with
    | base => exact base
    | succ i hi ih => exact advance i hi ih
  induction n with
  | zero => exact ⟨seed.2, seed.1⟩
  | succ n ih =>
    let t := 29+2*n
    have ht : 29 ≤ t := by unfold t; omega
    have odd : t%2 = 1 := by unfold t; omega
    obtain ⟨⟨c,g,z⟩,m,q,h⟩ := ih
    have e := midpoint t ht m q h (by
      intro hlit
      have bad : false = true := c.symm.trans hlit
      cases bad)
    have u := move t (front t (by omega)) m q
    have v : cell 782 (t+1) 2 0 = false := e.2.2.2.2.2.2.2.2.1
    have light : cell 782 (t+1) 10 4 = true := e.2.2.2.2.1
    have light' : cell 782 (t+1) 9 5 = true := e.2.2.2.2.2.1
    have dark := (shield t c g z).mpr (a t ht odd)
    dsimp only
    rw [show 29+2*(n+1) = t+2 by unfold t; omega]
    exact ⟨⟨center (t+1) light light' dark,
      (flank (t+1) light dark).mpr (b (t+1) (by omega) (by omega)),
      (still (t+1) 11 5 (by omega)).trans dark⟩,
      move (t+1) (front (t+1) (by omega)) u v,
      (still (t+1) 2 0 (by omega)).trans v, restore t odd h e⟩

-- The tests characterize the stronger three-site pattern on this orbit.
-- They are sufficient for the requested implication, which by itself
-- would allow the middle site to be on with both flanks off.
theorem dark_iff : (H1 ∧ H2) ↔ ∀ t : ℕ, 29 ≤ t → t % 2 = 1 →
    cell 782 t 10 5 = false ∧ cell 782 t 11 4 = false ∧ cell 782 t 11 5 = false := by
  constructor
  · rintro ⟨a,b⟩ t ht odd
    obtain ⟨n,rfl⟩ : ∃ n, t = 29+2*n := ⟨(t-29)/2,by omega⟩
    exact (extendPattern inv_base inv_step mid_step a b n).1
  · intro d
    have good : OMA.R_oeis_a284027_R2_H2_R1_H2_R3.H2 := by
      intro t ht odd
      simp [(d t ht odd).1]
    constructor
    · intro t ht odd
      obtain ⟨c,g,z⟩ := d t ht odd
      apply (shield t c g z).mp
      exact (still (t+1) 11 5 (by omega)).symm.trans
        (d (t+2) (by omega) (by omega)).2.2
    · intro s hs even
      have next := d (s+1) (by omega) (by omega)
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u,_⟩ :=
        (OMA.R_oeis_a284027_R2_H2_R1_H2_R3.pattern_iff seed.1).mp good (s+1) (by omega) (by omega)
      exact (flank s ((still s 10 4 (by omega)).symm.trans u)
        ((still s 11 5 (by omega)).symm.trans next.2.2)).mp next.2.1

theorem main : H1 → H2 → OMA.R_oeis_a284027_R2_H2_R1_H2_R3.H2 := by
  intro a b t ht odd
  simp [(dark_iff.mp ⟨a,b⟩ t ht odd).1]

end OMA.R_oeis_a284027_R2_H2_R1_H2_R3_H2_R1
