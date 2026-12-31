import OMAReductions.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1

-- Reduction oeis-a284026.R1.H2.R1.H1.R2.H1.R1.H1.R1
-- Credit: @qtyan0721. AI-assisted.
-- Source: https://oeis.org/A284026
-- Chai Wah Wu's conjecture was formalized by @clementtrecourt.
-- Extends @neurofoo's three-site criterion and adapts its coupled induction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406056
-- Uses the interior lemmas of @qtyan0721 and the symmetry, gap and pairing
-- results of @qu1r0ra and @thehalvo via the imported reductions.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403692

/-!
A two-bit test driven only by column 11. At even time t, the two bits
represent (10,4) and (10,6) up to the first failure. The odd intermediate
value of (10,5) tests unanimity of the bits with (11,5). This common signal
either overwrites both bits or permits them to latch ones independently.

The two tests are exactly equivalent to keeping (10,3) and (10,7) dark
at every odd time from 29. This suffices for BOTH hypotheses of the
parent, hence for persistence of (4,3). The tests remain open.
-/

namespace OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1

open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R1.Rule782
open OMA.R_oeis_a284026_R1_H2_R1_H1_R2 (inside outer test43 seed exact_test)
open OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1 (exterior seed28)

/-- Protect the lower end of the interval. -/
def H1 : Prop :=
  let p : ℕ → Bool × Bool := Nat.rec (motive := fun _ => Bool × Bool)
    (true,true) (fun n s =>
      let t := 28+2*n
      let b := cell 782 t 11 5
      let x := (s.1 == s.2) && (s.1 == b)
      let f := fun d a : Bool => if x then !a else d || a
      (f s.1 (cell 782 (t+1) 11 4),f s.2 (cell 782 (t+1) 11 6)))
  ∀ n : ℕ, (p n).1 = true ∨ cell 782 (28+2*n) 11 3 = true

/-- Protect the upper end of the interval. -/
def H2 : Prop :=
  let p : ℕ → Bool × Bool := Nat.rec (motive := fun _ => Bool × Bool)
    (true,true) (fun n s =>
      let t := 28+2*n
      let b := cell 782 t 11 5
      let x := (s.1 == s.2) && (s.1 == b)
      let f := fun d a : Bool => if x then !a else d || a
      (f s.1 (cell 782 (t+1) 11 4),f s.2 (cell 782 (t+1) 11 6)))
  ∀ n : ℕ, (p n).2 = true ∨ cell 782 (28+2*n) 11 7 = true

-- Grid packing adapted from @dchaplinsky and @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284024.R2.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284027.R3.lean#L86-L227 (via LTS Wiki)
lemma frame28 :
    cell 782 28 8 2 = false ∧ cell 782 28 8 4 = false ∧
    cell 782 28 8 6 = true ∧ cell 782 28 8 8 = true ∧
    cell 782 28 9 1 = false ∧ cell 782 28 9 3 = true ∧
    cell 782 28 9 5 = true ∧ cell 782 28 9 7 = false ∧
    cell 782 28 9 9 = true ∧ cell 782 28 10 2 = false ∧
    cell 782 28 10 4 = true ∧ cell 782 28 10 6 = true ∧
    cell 782 28 10 8 = true ∧ cell 782 28 10 10 = false ∧
    cell 782 28 8 1 = true ∧ cell 782 28 10 1 = true := by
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
  repeat' apply And.intro
  all_goals
    rw [← exact_grid 38 28 _ _ (by omega) (by omega)]
    decide +kernel

lemma frame_step (t : ℕ) (lo : 28 ≤ t) (ht : t%2 = 0) (d e : Bool)
    (h64 : cell 782 t 6 4 = true)
    (h66 : cell 782 t 6 6 = true)
    (h73 : cell 782 t 7 3 = true)
    (h75 : cell 782 t 7 5 = true)
    (h77 : cell 782 t 7 7 = false)
    (frame :
    cell 782 t 8 2 = false ∧ cell 782 t 8 4 = false ∧
    cell 782 t 8 6 = true ∧ cell 782 t 8 8 = true ∧
    cell 782 t 9 1 = false ∧ cell 782 t 9 3 = true ∧
    cell 782 t 9 5 = true ∧ cell 782 t 9 7 = false ∧
    cell 782 t 9 9 = true ∧ cell 782 t 10 2 = false ∧
    cell 782 t 10 4 = d ∧ cell 782 t 10 6 = e ∧
    cell 782 t 10 8 = true ∧ cell 782 t 10 10 = false ∧
    cell 782 t 8 1 = true ∧ cell 782 t 10 1 = true) :
    let x := (d == e) && (d == cell 782 t 11 5)
    let f := fun v a : Bool => if x then !a else v || a
    (cell 782 (t+1) 10 3 = false ↔ d = true ∨ cell 782 t 11 3 = true) ∧
    (cell 782 (t+1) 10 7 = false ↔ e = true ∨ cell 782 t 11 7 = true) ∧
    (cell 782 (t+1) 10 3 = false → cell 782 (t+1) 10 7 = false →
    cell 782 (t+2) 8 2 = false ∧ cell 782 (t+2) 8 4 = false ∧
    cell 782 (t+2) 8 6 = true ∧ cell 782 (t+2) 8 8 = true ∧
    cell 782 (t+2) 9 1 = false ∧ cell 782 (t+2) 9 3 = true ∧
    cell 782 (t+2) 9 5 = true ∧ cell 782 (t+2) 9 7 = false ∧
    cell 782 (t+2) 9 9 = true ∧ cell 782 (t+2) 10 2 = false ∧
    cell 782 (t+2) 10 4 = f d (cell 782 (t+1) 11 4) ∧ cell 782 (t+2) 10 6 = f e (cell 782 (t+1) 11 6) ∧
    cell 782 (t+2) 10 8 = true ∧ cell 782 (t+2) 10 10 = false ∧
    cell 782 (t+2) 8 1 = true ∧ cell 782 (t+2) 10 1 = true) := by
  obtain ⟨h82,h84,h86,h88,h91,h93,h95,h97,h99,h102,h104,h106,h108,h1010,a81,a101⟩ := frame
  let x := (d == e) && (d == cell 782 t 11 5)
  have h80 : cell 782 t 8 0 = false :=
    (good safeAxis t (by omega)).2 8 (by decide) (by omega)
  have h90 : cell 782 t 9 0 = false :=
    (good safeAxis t (by omega)).2 9 (by decide) (by omega)
  have h100 : cell 782 t 10 0 = false :=
    (good safeAxis t (by omega)).2 10 (by decide) (by omega)
  have gate3 : cell 782 (t+1) 10 3 = false ↔ d = true ∨ cell 782 t 11 3 = true := by
    rw [cell_succ]
    norm_num only
    rw [h93,h104,h102]
    cases d <;> cases cell 782 t 10 3 <;> cases cell 782 t 11 3 <;> decide
  have gate7 : cell 782 (t+1) 10 7 = false ↔ e = true ∨ cell 782 t 11 7 = true := by
    rw [cell_succ]
    norm_num only
    rw [h97,h108,h106]
    cases e <;> cases cell 782 t 10 7 <;> cases cell 782 t 11 7 <;> decide
  refine ⟨gate3,gate7,?_⟩
  intro h103 h107
  have h74 : cell 782 (t+1) 7 4 = false := by
    rw [cell_succ]
    norm_num only
    rw [h84,h64,h75,h73]
    cases cell 782 t 7 4 <;> rfl
  have h76 : cell 782 (t+1) 7 6 = false := by
    rw [cell_succ]
    norm_num only
    rw [h86,h66,h77,h75]
    cases cell 782 t 7 6 <;> rfl
  have h81 : cell 782 (t+1) 8 1 = true := by
    rw [cell_succ]
    norm_num only
    rw [h91,h82,h80]
    rw [a81]
    cases cell 782 t 7 1 <;> rfl
  have h83 : cell 782 (t+1) 8 3 = false := by
    rw [cell_succ]
    norm_num only
    rw [h93,h73,h84,h82]
    cases cell 782 t 8 3 <;> rfl
  have h85 : cell 782 (t+1) 8 5 = false := by
    rw [cell_succ]
    norm_num only
    rw [h95,h75,h86,h84]
    cases cell 782 t 8 5 <;> rfl
  have h87 : cell 782 (t+1) 8 7 = false := by
    rw [cell_succ]
    norm_num only
    rw [h97,h77,h88,h86]
    cases cell 782 t 8 7 <;> rfl
  have h92 : cell 782 (t+1) 9 2 = true := by
    rw [cell_succ]
    norm_num only
    rw [h102,h82,h93,h91]
    cases cell 782 t 9 2 <;> rfl
  have h94 : cell 782 (t+1) 9 4 = false := by
    rw [cell_succ]
    norm_num only
    rw [h104,h84,h95,h93]
    cases d <;> cases cell 782 t 9 4 <;> rfl
  have h96 : cell 782 (t+1) 9 6 = false := by
    rw [cell_succ]
    norm_num only
    rw [h106,h86,h97,h95]
    cases e <;> cases cell 782 t 9 6 <;> rfl
  have h98 : cell 782 (t+1) 9 8 = false := by
    rw [cell_succ]
    norm_num only
    rw [h108,h88,h99,h97]
    cases cell 782 t 9 8 <;> rfl
  have h101 : cell 782 (t+1) 10 1 = true := by
    rw [cell_succ]
    norm_num only
    rw [h91,h102,h100]
    rw [a101]
    cases cell 782 t 11 1 <;> rfl
  have h105 : cell 782 (t+1) 10 5 = x := by
    rw [cell_succ]
    norm_num only
    rw [h95,h106,h104]
    unfold x
    cases e <;> cases d <;> cases cell 782 t 10 5 <;> cases cell 782 t 11 5 <;> rfl
  have h109 : cell 782 (t+1) 10 9 = false := by
    rw [cell_succ]
    norm_num only
    rw [h99,h1010,h108]
    cases cell 782 t 10 9 <;> cases cell 782 t 11 9 <;> rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [cell_succ (t+1), Rule782Core.paired t 8 2 (by omega), h82]
    norm_num only
    rw [h92,h83,h81]
    cases cell 782 (t+1) 7 2 <;> rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 8 4 (by omega), h84]
    norm_num only
    rw [h94,h74,h85,h83]
    rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 8 6 (by omega), h86]
    norm_num only
    rw [h96,h76,h87,h85]
    rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 8 8 (by omega), h88]
    norm_num only
    rw [cell_swap (t+1) 8 7,cell_swap (t+1) 9 8,h98,h87]
    rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 9 1 (by omega), h91]
    norm_num only
    rw [h101,h81,h92]
    have ax : cell 782 (t+1) 9 0 = false :=
      (good safeAxis (t+1) (by omega)).2 9 (by decide) (by omega)
    rw [ax]
    rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 9 3 (by omega), h93]
    norm_num only
    rw [h103,h83,h94,h92]
    rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 9 5 (by omega), h95]
    norm_num only
    rw [h105,h85,h96,h94]
    cases x <;> rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 9 7 (by omega), h97]
    norm_num only
    rw [h107,h87,h98,h96]
    rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 9 9 (by omega), h99]
    norm_num only
    rw [cell_swap (t+1) 9 8,cell_swap (t+1) 10 9,h109,h98]
    rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 10 2 (by omega), h102]
    norm_num only
    rw [h92,h103,h101]
    cases cell 782 (t+1) 11 2 <;> rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 10 4 (by omega), h104]
    norm_num only
    rw [h94,h105,h103]
    change _ = if x then !cell 782 (t+1) 11 4 else d || cell 782 (t+1) 11 4
    generalize x = w
    cases d <;> cases w <;> cases cell 782 (t+1) 11 4 <;> rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 10 6 (by omega), h106]
    norm_num only
    rw [h96,h107,h105]
    change _ = if x then !cell 782 (t+1) 11 6 else e || cell 782 (t+1) 11 6
    generalize x = w
    cases e <;> cases w <;> cases cell 782 (t+1) 11 6 <;> rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 10 8 (by omega), h108]
    norm_num only
    rw [h98,h109,h107]
    cases cell 782 (t+1) 11 8 <;> rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 10 10 (by omega), h1010]
    norm_num only
    rw [cell_swap (t+1) 10 9,cell_swap (t+1) 11 10,h109]
    cases cell 782 (t+1) 11 10 <;> rfl
  · exact (Rule782Core.paired (t+1) 8 1 (by omega)).trans h81
  · exact (Rule782Core.paired (t+1) 10 1 (by omega)).trans h101

/-- The frame and its interface to the parent. Either formulation of the
test can drive the induction. It is enough that one of them holds at each
step, with no precondition beyond the actual single-cell initial state. -/
lemma propagate (p : ℕ → Bool × Bool) (init : p 0 = (true,true))
    (step : ∀ n : ℕ,
      let t := 28+2*n
      let b := cell 782 t 11 5
      let x := ((p n).1 == (p n).2) && ((p n).1 == b)
      let f := fun v a : Bool => if x then !a else v || a
      p (n+1) = (f (p n).1 (cell 782 (t+1) 11 4),f (p n).2 (cell 782 (t+1) 11 6)))
    (ok : ∀ n : ℕ,
      let t := 28+2*n
      (((p n).1 = true ∨ cell 782 t 11 3 = true) ∧
       ((p n).2 = true ∨ cell 782 t 11 7 = true)) ∨
      (cell 782 (t+1) 10 3 = false ∧ cell 782 (t+1) 10 7 = false))
    (n : ℕ) :
    let t := 27+2*n
    cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧
    cell 782 t 4 1 = true ∧ cell 782 t 4 3 = true ∧
    cell 782 t 5 2 = true ∧ cell 782 t 6 1 = true ∧
    ¬(cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true) ∧
    cell 782 (t+1) 5 5 = false ∧ cell 782 (t+1) 6 6 = true ∧
    cell 782 (t+1) 7 7 = false ∧ cell 782 (t+1) 7 5 = true ∧
    cell 782 (t+1) 6 4 = true ∧ cell 782 (t+1) 7 3 = true ∧
    cell 782 (t+1) 8 2 = false ∧ cell 782 (t+1) 8 4 = false ∧
    cell 782 (t+1) 8 6 = true ∧ cell 782 (t+1) 8 8 = true ∧
    cell 782 (t+1) 9 1 = false ∧ cell 782 (t+1) 9 3 = true ∧
    cell 782 (t+1) 9 5 = true ∧ cell 782 (t+1) 9 7 = false ∧
    cell 782 (t+1) 9 9 = true ∧ cell 782 (t+1) 10 2 = false ∧
    cell 782 (t+1) 10 4 = (p n).1 ∧ cell 782 (t+1) 10 6 = (p n).2 ∧
    cell 782 (t+1) 10 8 = true ∧ cell 782 (t+1) 10 10 = false ∧
    cell 782 (t+1) 8 1 = true ∧ cell 782 (t+1) 10 1 = true := by
  induction n with
  | zero =>
    obtain ⟨s,p0,q,x,y,z,a,_⟩ := seed.2.2.2
    obtain ⟨b,c,d,e,f,g⟩ := seed28
    dsimp only
    rw [init]
    exact ⟨s,p0,q,x,y,z,fun bad => (by decide : (false : Bool) ≠ true)
      (a.symm.trans bad.1),b,c,d,e,f,g,frame28⟩
  | succ n ih =>
    let t := 27+2*n
    have lo : 27 ≤ t := by unfold t; omega
    have ht : t%2 = 1 := by unfold t; omega
    have next : 27+2*(n+1) = t+2 := by unfold t; omega
    have tick : t+1 = 28+2*n := by unfold t; omega
    obtain ⟨s,m,q,x,y,z,valid,a,b,c,d,f,g,fr⟩ := ih
    obtain ⟨S,P,Q⟩ := inside t lo ht s m q x y
    obtain ⟨Y,Z,_,V⟩ := outer t lo ht m q x y z valid
    have lit := (test43 t ht m q x y).mpr valid
    have quiet : cell 782 (t+2) 6 3 = false := by
      rw [V]
      change cell 782 (t+1) 6 4 = true at f
      change cell 782 (t+1) 7 3 = true at g
      rw [f,g]
      cases cell 782 t 6 3 <;> rfl
    obtain ⟨a',b',c',d',f',g'⟩ := exterior (t+1) (by omega) a b c d f g
      fr.2.1 (.inr fr.2.2.2.2.2.1) quiet
    obtain ⟨l,r,u⟩ := frame_step (t+1) (by omega) (by omega) (p n).1 (p n).2
      f b g d c fr
    have guards := ok n
    dsimp only at guards
    rw [← tick] at guards
    have both : cell 782 (t+1+1) 10 3 = false ∧ cell 782 (t+1+1) 10 7 = false := by
      rcases guards with h|h
      · exact ⟨l.mpr h.1,r.mpr h.2⟩
      · exact h
    dsimp only
    rw [next]
    refine ⟨S,P,Q,lit,Y,Z,fun bad => (by decide : (false : Bool) ≠ true)
      (quiet.symm.trans bad.2),a',b',c',d',f',g',?_⟩
    have st := step n
    dsimp only at st
    rw [← tick] at st
    rw [st]
    exact u both.1 both.2

/-- Equality of the two safety tests on the entire orbit, and the
consequence for the three-site criterion. -/
theorem interface_iff :
    ((H1 ∧ H2) ↔ ∀ n : ℕ, cell 782 (28+2*n+1) 10 3 = false ∧
      cell 782 (28+2*n+1) 10 7 = false) ∧
    ((H1 ∧ H2) → OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1.H1 ∧
      OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1.H2) := by
  let p : ℕ → Bool × Bool := Nat.rec (motive := fun _ => Bool × Bool)
    (true,true) (fun n s =>
      let t := 28+2*n
      let b := cell 782 t 11 5
      let x := (s.1 == s.2) && (s.1 == b)
      let f := fun d a : Bool => if x then !a else d || a
      (f s.1 (cell 782 (t+1) 11 4),f s.2 (cell 782 (t+1) 11 6)))
  let A := ∀ n : ℕ, (p n).1 = true ∨ cell 782 (28+2*n) 11 3 = true
  let B := ∀ n : ℕ, (p n).2 = true ∨ cell 782 (28+2*n) 11 7 = true
  let D := ∀ n : ℕ, cell 782 (28+2*n+1) 10 3 = false ∧ cell 782 (28+2*n+1) 10 7 = false
  have go (h : (A ∧ B) ∨ D) (n : ℕ) :
      cell 782 (28+2*n) 8 4 = false ∧ cell 782 (28+2*n) 9 3 = true ∧
      (cell 782 (28+2*n+1) 10 3 = false ↔ (p n).1 = true ∨ cell 782 (28+2*n) 11 3 = true) ∧
      (cell 782 (28+2*n+1) 10 7 = false ↔ (p n).2 = true ∨ cell 782 (28+2*n) 11 7 = true) := by
    have all := propagate p rfl (fun _ => rfl) (fun k =>
      h.elim (fun v => .inl ⟨v.1 k,v.2 k⟩) (fun w => .inr (w k))) n
    dsimp only at all
    rw [show 27+2*n+1 = 28+2*n by omega] at all
    obtain ⟨_,_,_,_,_,_,_,_,b,c,d,f,g,fr⟩ := all
    obtain ⟨l,r,_⟩ := frame_step (28+2*n) (by omega) (by omega) (p n).1 (p n).2
      f b g d c fr
    exact ⟨fr.2.1,fr.2.2.2.2.2.1,l,r⟩
  change ((A ∧ B) ↔ D) ∧ ((A ∧ B) → _)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro h n
    obtain ⟨_,_,l,r⟩ := go (.inl h) n
    exact ⟨l.mpr (h.1 n),r.mpr (h.2 n)⟩
  · intro h
    exact ⟨fun n => (go (.inr h) n).2.2.1.mp (h n).1,
      fun n => (go (.inr h) n).2.2.2.mp (h n).2⟩
  · intro h
    exact ⟨fun n => (go (.inl h) n).1,fun n => .inr (go (.inl h) n).2.1⟩

theorem permanent (h : H1) (k : H2) :
    ∀ t : ℕ, 25 ≤ t → t%2 = 1 → cell 782 t 4 3 = true := by
  obtain ⟨a,b⟩ := interface_iff.2 ⟨h,k⟩
  exact exact_test.mp (OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1.registers a b)

theorem sibling (h : H1) (k : H2) : OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1.H2 :=
  (interface_iff.2 ⟨h,k⟩).2

theorem main : H1 → H2 → OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1.H1 :=
  fun h k => (interface_iff.2 ⟨h,k⟩).1

end OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1
