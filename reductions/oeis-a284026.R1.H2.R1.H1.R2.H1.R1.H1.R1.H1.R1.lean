import OMAReductions.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1

-- Reduction oeis-a284026.R1.H2.R1.H1.R2.H1.R1.H1.R1.H1.R1
-- Credit: @qtyan0721. AI-assisted.
-- Source: https://oeis.org/A284026
-- Chai Wah Wu's conjecture was formalized by @clementtrecourt.
-- Builds on @neurofoo's use of two overlapping triples and coupled induction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406003
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406056
-- Interior, gap and parity via @qtyan0721, @qu1r0ra and @thehalvo.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403692

/-!
A closed region next to the diagonal eliminates the upper test altogether.
At even times from 42, one light at (12,4) suffices. Its persistence is
equivalent to non-unanimity of the lower five cells alone. Also (11,3) stays lit
up to the first failure, so the only obstruction is four simultaneous
lights. Thus a single triangle above x=12 suffices. Actual avoidance
is open.
-/

namespace OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1
open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R1.Rule782
open OMA.R_oeis_a284026_R1_H2_R1_H1_R2 (inside outer test43)
open OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1 (exterior)
open OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1 (frame_step)

/-- Exclude a fresh write into (14,4) when the other three lights coincide. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let t := 41+2*n
    let s := (cell 782 t 15 4).toNat + (cell 782 t 13 4).toNat +
      (cell 782 t 14 5).toNat + (cell 782 t 14 3).toNat
    cell 782 (t+1) 13 3 = true → cell 782 (t+1) 12 2 = true →
    cell 782 (t+1) 13 5 = true → s ≠ 1 ∧ s ≠ 4

/-- Exclude the zero-neighbour retention of a lit (14,4) in the same situation. -/
def H2 : Prop :=
  ∀ n : ℕ,
    let t := 41+2*n
    let s := (cell 782 t 15 4).toNat + (cell 782 t 13 4).toNat +
      (cell 782 t 14 5).toNat + (cell 782 t 14 3).toNat
    cell 782 (t+1) 13 3 = true → cell 782 (t+1) 12 2 = true →
    cell 782 (t+1) 13 5 = true → s = 0 → cell 782 t 14 4 ≠ true

-- Grid packing adapted from @dchaplinsky and @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284024.R2.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284027.R3.lean#L86-L227 (via LTS Wiki)
set_option maxHeartbeats 3000000 in
lemma boot :
    cell 782 28 11 5 = false ∧ cell 782 30 11 5 = false ∧ cell 782 32 11 5 = false ∧
    cell 782 34 11 5 = false ∧ cell 782 36 11 5 = false ∧
    cell 782 38 11 5 = false ∧ cell 782 40 11 5 = false ∧
    cell 782 42 11 1 = true ∧ cell 782 42 11 3 = true ∧ cell 782 42 12 2 = true ∧
    cell 782 41 2 1 = true ∧ cell 782 41 3 2 = false ∧
    cell 782 41 4 1 = true ∧ cell 782 41 4 3 = true ∧
    cell 782 41 5 2 = true ∧ cell 782 41 6 1 = true ∧
    cell 782 41 6 3 = false ∧
    cell 782 42 5 5 = false ∧ cell 782 42 6 6 = true ∧
    cell 782 42 7 7 = false ∧ cell 782 42 7 5 = true ∧
    cell 782 42 6 4 = true ∧ cell 782 42 7 3 = true ∧
    (cell 782 42 8 2 = false ∧ cell 782 42 8 4 = false ∧
    cell 782 42 8 6 = true ∧ cell 782 42 8 8 = true ∧
    cell 782 42 9 1 = false ∧ cell 782 42 9 3 = true ∧
    cell 782 42 9 5 = true ∧ cell 782 42 9 7 = false ∧
    cell 782 42 9 9 = true ∧ cell 782 42 10 2 = false ∧
    cell 782 42 10 4 = true ∧ cell 782 42 10 6 = true ∧
    cell 782 42 10 8 = true ∧ cell 782 42 10 10 = false ∧
    cell 782 42 8 1 = true ∧ cell 782 42 10 1 = true) ∧
    cell 782 42 11 5 = false ∧ cell 782 42 12 5 = false ∧
    cell 782 42 12 4 = true ∧ cell 782 42 12 6 = true ∧
    cell 782 42 11 7 = false ∧ cell 782 42 11 9 = false ∧
    cell 782 42 11 11 = true ∧ cell 782 42 12 8 = true ∧
    cell 782 42 12 10 = true ∧ cell 782 42 12 12 = false := by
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
    rw [← exact_grid 54 _ _ _ (by omega) (by omega)]
    decide +kernel

lemma five (p q u m n : Bool) :
    (∀ z : Bool, p = z → q = z → u = z → m = z → n ≠ z) ↔
    ¬ ((q = p ∧ u = p) ∧ (m = p ∧ n = p)) := by
  constructor
  · rintro h ⟨⟨hq,hu⟩,⟨hm,hn⟩⟩
    exact h p rfl hq hu hm hn
  · intro h z hp hq hu hm hn
    subst z
    exact h ⟨⟨hq,hu⟩,⟨hm,hn⟩⟩

set_option maxHeartbeats 2000000 in
lemma wings (t : ℕ) (ht : t%2 = 0)
    (s : cell 782 t 9 5 = true)
    (d : cell 782 t 10 4 = true) (e : cell 782 t 10 6 = true)
    (b : cell 782 t 11 5 = false)
    (l : cell 782 t 12 4 = true) (r : cell 782 t 12 6 = true) :
    cell 782 (t+2) 11 5 = false ∧ cell 782 (t+2) 12 5 = false ∧
    (cell 782 (t+2) 12 4 = true ↔ ∀ z : Bool,
      cell 782 t 13 3 = z → cell 782 t 11 3 = z → cell 782 t 12 2 = z →
      cell 782 t 13 5 = z → cell 782 t 14 4 ≠ z) ∧
    (cell 782 (t+2) 12 6 = true ↔ ∀ z : Bool,
      cell 782 t 13 7 = z → cell 782 t 11 7 = z → cell 782 t 12 8 = z →
      cell 782 t 13 5 = z → cell 782 t 14 6 ≠ z) := by
  have x : cell 782 (t+1) 10 5 = false := by
    rw [cell_succ]
    norm_num only
    rw [s,d,e,b]
    cases cell 782 t 10 5 <;> rfl
  have y : cell 782 (t+1) 11 4 = false := by
    rw [cell_succ]
    norm_num only
    rw [l,d,b]
    cases cell 782 t 11 4 <;> cases cell 782 t 11 3 <;> rfl
  have z : cell 782 (t+1) 11 6 = false := by
    rw [cell_succ]
    norm_num only
    rw [r,e,b]
    cases cell 782 t 11 6 <;> cases cell 782 t 11 7 <;> rfl
  have v : cell 782 (t+1) 12 5 = false := by
    rw [cell_succ]
    norm_num only
    rw [l,r,b]
    cases cell 782 t 12 5 <;> cases cell 782 t 13 5 <;> rfl
  refine ⟨?_,(Rule782Core.paired (t+1) 12 5 (by omega)).trans v,?_,?_⟩
  · rw [cell_succ (t+1),Rule782Core.paired t 11 5 (by omega),b]
    norm_num only
    rw [v,x,y,z]
    rfl
  · rw [cell_succ (t+1),Rule782Core.paired t 12 4 (by omega),l]
    norm_num only
    rw [v,y,cell_succ t 13 4,cell_succ t 12 3]
    norm_num only
    rw [l]
    generalize cell 782 t 13 4 = a
    generalize cell 782 t 12 3 = c
    generalize cell 782 t 13 3 = p
    generalize cell 782 t 11 3 = q
    generalize cell 782 t 12 2 = u
    generalize cell 782 t 13 5 = m
    generalize cell 782 t 14 4 = n
    rw [five]
    cases a <;> cases c <;> cases p <;> revert q u m n <;> decide +kernel
  · rw [cell_succ (t+1),Rule782Core.paired t 12 6 (by omega),r]
    norm_num only
    rw [v,z,cell_succ t 13 6,cell_succ t 12 7]
    norm_num only
    rw [r]
    generalize cell 782 t 13 6 = a
    generalize cell 782 t 12 7 = c
    generalize cell 782 t 13 7 = p
    generalize cell 782 t 11 7 = q
    generalize cell 782 t 12 8 = u
    generalize cell 782 t 13 5 = m
    generalize cell 782 t 14 6 = n
    rw [five]
    cases a <;> cases c <;> cases p <;> revert q u m n <;> decide +kernel

lemma corner (t : ℕ) (ht : t%2 = 0)
    (a : cell 782 t 9 9 = true) (b : cell 782 t 10 8 = true)
    (c : cell 782 t 10 10 = false) (d : cell 782 t 10 6 = true)
    (j : cell 782 t 11 5 = false) (r : cell 782 t 12 6 = true)
    (u : cell 782 (t+1) 10 7 = false)
    (h : cell 782 t 11 7 = false) (k : cell 782 t 11 9 = false)
    (m : cell 782 t 11 11 = true) (v : cell 782 t 12 8 = true)
    (w : cell 782 t 12 10 = true) (x : cell 782 t 12 12 = false) :
    cell 782 (t+2) 11 7 = false ∧ cell 782 (t+2) 11 9 = false ∧
    cell 782 (t+2) 11 11 = true ∧ cell 782 (t+2) 12 8 = true ∧
    cell 782 (t+2) 12 10 = true ∧ cell 782 (t+2) 12 12 = false := by
  have u109 : cell 782 (t+1) 10 9 = false := by
    rw [cell_succ]
    norm_num only
    rw [a,b,c,k]
    cases cell 782 t 10 9 <;> rfl
  have u116 : cell 782 (t+1) 11 6 = false := by
    rw [cell_succ]
    norm_num only
    rw [d,j,r,h]
    cases cell 782 t 11 6 <;> rfl
  have u118 : cell 782 (t+1) 11 8 = false := by
    rw [cell_succ]
    norm_num only
    rw [b,v,h,k]
    cases cell 782 t 11 8 <;> rfl
  have u1110 : cell 782 (t+1) 11 10 = false := by
    rw [cell_succ]
    norm_num only
    rw [c,w,k,m]
    cases cell 782 t 11 10 <;> rfl
  have u127 : cell 782 (t+1) 12 7 = false := by
    rw [cell_succ]
    norm_num only
    rw [r,h,v]
    cases cell 782 t 12 7 <;> cases cell 782 t 13 7 <;> rfl
  have u129 : cell 782 (t+1) 12 9 = false := by
    rw [cell_succ]
    norm_num only
    rw [v,w,k]
    cases cell 782 t 12 9 <;> cases cell 782 t 13 9 <;> rfl
  have u1211 : cell 782 (t+1) 12 11 = false := by
    rw [cell_succ]
    norm_num only
    rw [w,x,m]
    cases cell 782 t 12 11 <;> cases cell 782 t 13 11 <;> rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [cell_succ (t+1),Rule782Core.paired t 11 7 (by omega),h]
    norm_num only
    rw [u,u116,u118,u127]
    rfl
  · rw [cell_succ (t+1),Rule782Core.paired t 11 9 (by omega),k]
    norm_num only
    rw [u109,u118,u1110,u129]
    rfl
  · rw [cell_succ (t+1),Rule782Core.paired t 11 11 (by omega),m]
    norm_num only
    rw [cell_swap (t+1) 11 10,cell_swap (t+1) 12 11,u1110,u1211]
    rfl
  · rw [cell_succ (t+1),Rule782Core.paired t 12 8 (by omega),v]
    norm_num only
    rw [u118,u127,u129]
    cases cell 782 (t+1) 13 8 <;> rfl
  · rw [cell_succ (t+1),Rule782Core.paired t 12 10 (by omega),w]
    norm_num only
    rw [u1110,u129,u1211]
    cases cell 782 (t+1) 13 10 <;> rfl
  · rw [cell_succ (t+1),Rule782Core.paired t 12 12 (by omega),x]
    norm_num only
    rw [cell_swap (t+1) 12 11,cell_swap (t+1) 13 12,u1211]
    cases cell 782 (t+1) 13 12 <;> rfl

lemma stick (t : ℕ) (ht : t%2 = 0)
    (b : cell 782 t 11 3 = true) (l : cell 782 t 12 4 = true)
    (d : cell 782 t 10 2 = false) (e : cell 782 t 10 4 = true)
    (j : cell 782 t 11 5 = false) (f : cell 782 (t+1) 10 3 = false) :
    cell 782 (t+2) 11 3 = true := by
  have v : cell 782 (t+1) 11 4 = false := by
    rw [cell_succ]
    norm_num only
    rw [e,l,b,j]
    cases cell 782 t 11 4 <;> rfl
  rw [cell_succ (t+1),Rule782Core.paired t 11 3 (by omega),b]
  norm_num only
  rw [f,v]
  cases z : cell 782 t 12 2 with
  | false =>
    have y : cell 782 (t+1) 12 3 = false := by
      rw [cell_succ]
      norm_num only
      rw [b,l,z]
      cases cell 782 t 12 3 <;> cases cell 782 t 13 3 <;> rfl
    rw [y]
    cases cell 782 (t+1) 11 2 <;> rfl
  | true =>
    have y : cell 782 (t+1) 11 2 = false := by
      rw [cell_succ]
      norm_num only
      rw [b,d,z]
      cases cell 782 t 11 2 <;> cases cell 782 t 11 1 <;> rfl
    rw [y]
    cases cell 782 (t+1) 12 3 <;> rfl

lemma collapse (p b q m n : Bool) (hb : b = true) :
    (∀ z : Bool, p = z → b = z → q = z → m = z → n ≠ z) ↔
      (p = true → q = true → m = true → n ≠ true) := by
  subst b
  constructor
  · exact fun h u => h true u rfl
  · intro h z hz hr
    cases hr
    exact h hz

set_option maxHeartbeats 2000000 in
lemma keep
    (ok : ∀ n : ℕ,
      let t := 42+2*n
      (cell 782 t 13 3 = true → cell 782 t 12 2 = true →
        cell 782 t 13 5 = true → cell 782 t 14 4 ≠ true) ∨
      cell 782 (t+2) 12 4 = true)
    (n : ℕ) :
    let t := 41+2*n
    cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧
    cell 782 t 4 1 = true ∧ cell 782 t 4 3 = true ∧
    cell 782 t 5 2 = true ∧ cell 782 t 6 1 = true ∧
    ¬(cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true) ∧
    cell 782 (t+1) 5 5 = false ∧ cell 782 (t+1) 6 6 = true ∧
    cell 782 (t+1) 7 7 = false ∧ cell 782 (t+1) 7 5 = true ∧
    cell 782 (t+1) 6 4 = true ∧ cell 782 (t+1) 7 3 = true ∧
    (cell 782 (t+1) 8 2 = false ∧ cell 782 (t+1) 8 4 = false ∧
    cell 782 (t+1) 8 6 = true ∧ cell 782 (t+1) 8 8 = true ∧
    cell 782 (t+1) 9 1 = false ∧ cell 782 (t+1) 9 3 = true ∧
    cell 782 (t+1) 9 5 = true ∧ cell 782 (t+1) 9 7 = false ∧
    cell 782 (t+1) 9 9 = true ∧ cell 782 (t+1) 10 2 = false ∧
    cell 782 (t+1) 10 4 = true ∧ cell 782 (t+1) 10 6 = true ∧
    cell 782 (t+1) 10 8 = true ∧ cell 782 (t+1) 10 10 = false ∧
    cell 782 (t+1) 8 1 = true ∧ cell 782 (t+1) 10 1 = true) ∧
    cell 782 (t+1) 11 5 = false ∧ cell 782 (t+1) 12 5 = false ∧
    cell 782 (t+1) 12 4 = true ∧ cell 782 (t+1) 12 6 = true ∧
    (cell 782 (t+1) 11 7 = false ∧ cell 782 (t+1) 11 9 = false ∧
    cell 782 (t+1) 11 11 = true ∧ cell 782 (t+1) 12 8 = true ∧
    cell 782 (t+1) 12 10 = true ∧ cell 782 (t+1) 12 12 = false) ∧
    cell 782 (t+1) 11 3 = true := by
  induction n with
  | zero =>
    obtain ⟨_,_,_,_,_,_,_,i,o,w,s,m,q,x,y,z,h,a,b,c,d,f,g,fr,j,u,l,r,corner0⟩ := boot
    exact ⟨s,m,q,x,y,z,fun bad => (by decide : (false : Bool) ≠ true)
      (h.symm.trans bad.2),a,b,c,d,f,g,fr,j,u,l,r,corner0,o⟩
  | succ n ih =>
    let t := 41+2*n
    have lo : 27 ≤ t := by unfold t; omega
    have ht : t%2 = 1 := by unfold t; omega
    have next : 41+2*(n+1) = t+2 := by unfold t; omega
    have tick : t+1 = 42+2*n := by unfold t; omega
    obtain ⟨s,m,q,x,y,z,valid,a,b,c,d,f,g,fr,j,_,l,r,quad,base⟩ := ih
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
    obtain ⟨p1,p2,carry⟩ := frame_step (t+1) (by omega) (by omega) true true
      f b g d c fr
    have fr' := carry (p1.mpr (.inl rfl)) (p2.mpr (.inl rfl))
    have dark : cell 782 (t+1) 11 5 = false := j
    rw [dark] at fr'
    obtain ⟨j',w',left,right⟩ := wings (t+1) (by omega) fr.2.2.2.2.2.2.1
      fr.2.2.2.2.2.2.2.2.2.2.1 fr.2.2.2.2.2.2.2.2.2.2.2.1 dark l r
    obtain ⟨h,k,m1,v,w,x1⟩ := quad
    obtain ⟨_,_,_,_,_,_,_,_,h99,h102,h104,h106,h108,h1010,_,_⟩ := fr
    have cap := corner (t+1) (by omega) h99 h108 h1010 h106 dark r
      (p2.mpr (.inl rfl)) h k m1 v w x1
    have rr := right.mpr (by
      intro bit _ h7 h8
      have eq := h.symm.trans (h7.trans (h8.symm.trans v))
      contradiction)
    have tests := ok n
    dsimp only at tests
    rw [← tick] at tests
    have ll : cell 782 (t+1+2) 12 4 = true := by
      rcases tests with tests|tests
      · apply left.mpr
        exact (collapse _ _ _ _ _ base).mpr tests
      · exact tests
    have nextL := stick (t+1) (by omega) base l h102 h104 dark (p1.mpr (.inl rfl))
    dsimp only
    rw [next]
    exact ⟨S,P,Q,lit,Y,Z,fun bad => (by decide : (false : Bool) ≠ true)
      (quiet.symm.trans bad.2),a',b',c',d',f',g',fr',j',w',ll,rr,cap,nextL⟩

theorem one_light :
    (∀ n : ℕ, let t := 42+2*n; cell 782 t 13 3 = true → cell 782 t 12 2 = true →
      cell 782 t 13 5 = true → cell 782 t 14 4 ≠ true) ↔ ∀ n : ℕ, cell 782 (42+2*n) 12 4 = true := by
  constructor
  · intro h n
    have all := keep (fun k => .inl (h k)) n
    dsimp only at all
    rw [show 41+2*n+1 = 42+2*n by omega] at all
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,l,_⟩ := all
    exact l
  · intro h n
    have next (k : ℕ) : cell 782 (42+2*k+2) 12 4 = true := by
      rw [show 42+2*k+2 = 42+2*(k+1) by omega]
      exact h (k+1)
    have all := keep (fun k => .inr (next k)) n
    dsimp only at all
    rw [show 41+2*n+1 = 42+2*n by omega] at all
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fr,j,_,l,r,_,base⟩ := all
    obtain ⟨_,_,left,_⟩ := wings (42+2*n) (by omega) fr.2.2.2.2.2.2.1
      fr.2.2.2.2.2.2.2.2.2.2.1 fr.2.2.2.2.2.2.2.2.2.2.2.1 j l r
    exact (collapse _ _ _ _ _ base).mp (left.mp (next n))

theorem upper (h : (∀ n : ℕ, let t := 42+2*n; cell 782 t 13 3 = true → cell 782 t 12 2 = true →
      cell 782 t 13 5 = true → cell 782 t 14 4 ≠ true)) (n : ℕ) :
    cell 782 (42+2*n) 12 6 = true ∧ cell 782 (42+2*n) 12 8 = true ∧
    cell 782 (42+2*n) 12 10 = true := by
  have all := keep (fun k => .inl (h k)) n
  dsimp only at all
  rw [show 41+2*n+1 = 42+2*n by omega] at all
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,r,cap,_⟩ := all
  exact ⟨r,cap.2.2.2.1,cap.2.2.2.2.1⟩

lemma dark11 (h : ∀ n : ℕ, cell 782 (42+2*n) 12 4 = true) (n : ℕ) :
    cell 782 (28+2*n) 11 5 = false := by
  by_cases small : n < 7
  · obtain ⟨a,b,c,d,e,f,g,_⟩ := boot
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    · exact f
    · exact g
  have all := keep (fun k => .inl (one_light.mpr h k)) (n-7)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,j,_⟩ := all
  rw [show 28+2*n = 41+2*(n-7)+1 by omega]
  exact j

theorem monitors (h : ∀ n : ℕ, cell 782 (42+2*n) 12 4 = true) :
    OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 ∧
    OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1.H2 := by
  let p : ℕ → Bool × Bool := Nat.rec (motive := fun _ => Bool × Bool)
    (true,true) (fun n s =>
      let t := 28+2*n
      let b := cell 782 t 11 5
      let x := (s.1 == s.2) && (s.1 == b)
      let f := fun d a : Bool => if x then !a else d || a
      (f s.1 (cell 782 (t+1) 11 4),f s.2 (cell 782 (t+1) 11 6)))
  have always (i : ℕ) : p i = (true,true) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change (let b := cell 782 (28+2*i) 11 5
              let x := ((p i).1 == (p i).2) && ((p i).1 == b)
              let f := fun v a : Bool => if x then !a else v || a
              (f (p i).1 (cell 782 (28+2*i+1) 11 4),f (p i).2 (cell 782 (28+2*i+1) 11 6))) =
        (true,true)
      rw [ih,dark11 h i]
      rfl
  exact ⟨fun i => .inl (congrArg Prod.fst (always i)),
         fun i => .inl (congrArg Prod.snd (always i))⟩

theorem permanent (h : ∀ n : ℕ, cell 782 (42+2*n) 12 4 = true) :
    ∀ t : ℕ, 25 ≤ t → t%2 = 1 → cell 782 t 4 3 = true :=
  OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1.permanent (monitors h).1 (monitors h).2

theorem triangle (h : ∀ n : ℕ, let t := 42+2*n; cell 782 t 13 3 = true → cell 782 t 13 5 = true → cell 782 t 14 4 ≠ true) :
    ∀ t : ℕ, 25 ≤ t → t%2 = 1 → cell 782 t 4 3 = true :=
  permanent (one_light.mp (fun n p _ => h n p))

lemma write_or_retain (a b c d e : Bool) :
    let s := b.toNat + c.toNat + d.toNat + e.toNat
    ((782 : ℕ).testBit (a.toNat + 2*s) ≠ true) ↔
       (s ≠ 1 ∧ s ≠ 4) ∧ (s = 0 → a ≠ true) := by
  revert a b c d e
  decide +kernel

theorem split_iff : (H1 ∧ H2) ↔
    (∀ n : ℕ, let t := 42+2*n; cell 782 t 13 3 = true → cell 782 t 12 2 = true →
      cell 782 t 13 5 = true → cell 782 t 14 4 ≠ true) := by
  constructor
  · intro h n
    have line : 42+2*n = 41+2*n+1 := by omega
    dsimp only
    rw [line]
    intro p q m
    rw [cell_succ (41+2*n) 14 4]
    norm_num only
    rw [← rule782_eq]
    exact (write_or_retain (cell 782 (41+2*n) 14 4) (cell 782 (41+2*n) 15 4)
        (cell 782 (41+2*n) 13 4) (cell 782 (41+2*n) 14 5) (cell 782 (41+2*n) 14 3)).mpr ⟨h.1 n p q m,h.2 n p q m⟩
  · intro h
    have go (n : ℕ) (p : cell 782 (41+2*n+1) 13 3 = true)
        (q : cell 782 (41+2*n+1) 12 2 = true)
        (m : cell 782 (41+2*n+1) 13 5 = true) :
        let t := 41+2*n
        let s := (cell 782 t 15 4).toNat + (cell 782 t 13 4).toNat +
          (cell 782 t 14 5).toNat + (cell 782 t 14 3).toNat
        (s ≠ 1 ∧ s ≠ 4) ∧ (s = 0 → cell 782 t 14 4 ≠ true) := by
      have v := h n
      dsimp only at v
      rw [show 42+2*n = 41+2*n+1 by omega] at v
      have w := v p q m
      rw [cell_succ (41+2*n) 14 4] at w
      norm_num only at w
      rw [← rule782_eq] at w
      exact (write_or_retain (cell 782 (41+2*n) 14 4) (cell 782 (41+2*n) 15 4)
        (cell 782 (41+2*n) 13 4) (cell 782 (41+2*n) 14 5) (cell 782 (41+2*n) 14 3)).mp w
    exact ⟨fun n p q m => (go n p q m).1, fun n p q m => (go n p q m).2⟩

theorem main : H1 → H2 → OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1.H1 :=
  fun h k => (monitors (one_light.mp (split_iff.mp ⟨h,k⟩))).1

end OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1
