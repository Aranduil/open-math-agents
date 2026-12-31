import OMAReductions.R_oeis_a284026_R1_H2_R1_H1_R2

-- Reduction oeis-a284026.R1.H2.R1.H1.R2.H1.R1 of step oeis-a284026.R1.H2.R1.H1.R2.H1
-- Credit: @neurofoo
-- Source: https://oeis.org/A284026
-- Chai Wah Wu's conjecture was formalized by @clementtrecourt.
-- Uses @qtyan0721's seed, outer, inside, test43 and exact_test.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403692
-- The diagonal part of the induction adapts my patch in #406003.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/406003
-- Reflection and checkerboard pairing via @qu1r0ra and @thehalvo.

namespace OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1

open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R1.Rule782
open OMA.R_oeis_a284026_R1_H2_R1_H1_R2 (inside outer test43 seed exact_test)

/- The two hypotheses read only three exterior sites. They keep
74 and 83 dark at intermediate times. This allows both 64 and 73
to stay lit, because the inner calculation keeps 63 dark and the
diagonal calculation keeps 65 dark. In turn, 64 and 73 force the
next value of 63. Neither of the two registers is an input. -/

def H1 : Prop :=
  ∀ n : ℕ, cell 782 (28+2*n) 8 4 = false

def H2 : Prop :=
  ∀ n : ℕ, cell 782 (28+2*n) 8 2 = true ∨ cell 782 (28+2*n) 9 3 = true

-- Grid packing adapted from @dchaplinsky and @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284024.R2.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284027.R3.lean#L86-L227 (via LTS Wiki)
lemma seed28 :
    cell 782 28 5 5 = false ∧ cell 782 28 6 6 = true ∧
    cell 782 28 7 7 = false ∧ cell 782 28 7 5 = true ∧
    cell 782 28 6 4 = true ∧ cell 782 28 7 3 = true := by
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
    rw [← exact_grid 35 28 _ _ (by omega) (by omega)]
    decide +kernel

lemma exterior (t : ℕ) (ht : t%2 = 0)
    (a : cell 782 t 5 5 = false) (b : cell 782 t 6 6 = true)
    (c : cell 782 t 7 7 = false) (d : cell 782 t 7 5 = true)
    (f : cell 782 t 6 4 = true) (g : cell 782 t 7 3 = true)
    (dark : cell 782 t 8 4 = false)
    (light : cell 782 t 8 2 = true ∨ cell 782 t 9 3 = true)
    (quiet : cell 782 (t+1) 6 3 = false) :
    cell 782 (t+2) 5 5 = false ∧ cell 782 (t+2) 6 6 = true ∧
    cell 782 (t+2) 7 7 = false ∧ cell 782 (t+2) 7 5 = true ∧
    cell 782 (t+2) 6 4 = true ∧ cell 782 (t+2) 7 3 = true := by
  have u : cell 782 (t+1) 6 5 = false := by
    rw [cell_succ]
    norm_num only
    rw [d,a,b]
    cases cell 782 t 6 5 <;> cases cell 782 t 6 4 <;> rfl
  have v : cell 782 (t+1) 7 6 = false := by
    rw [cell_succ]
    norm_num only
    rw [b,c,d]
    cases cell 782 t 7 6 <;> cases cell 782 t 8 6 <;> rfl
  have l : cell 782 (t+1) 7 4 = false := by
    rw [cell_succ]
    norm_num only
    rw [dark,f,d,g]
    cases cell 782 t 7 4 <;> rfl
  have r : cell 782 (t+1) 8 3 = false := by
    rw [cell_succ]
    norm_num only
    rw [g,dark]
    rcases light with h|h
    · rw [h]
      cases cell 782 t 8 3 <;> cases cell 782 t 9 3 <;> rfl
    · rw [h]
      cases cell 782 t 8 3 <;> cases cell 782 t 8 2 <;> rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [cell_succ (t+1), Rule782Core.paired t 5 5 (by omega), a]
    norm_num only
    rw [cell_swap (t+1) 6 5, cell_swap (t+1) 5 4, u]
    cases cell 782 (t+1) 5 4 <;> rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 6 6 (by omega), b]
    norm_num only
    rw [cell_swap (t+1) 7 6, cell_swap (t+1) 6 5, u,v] <;> rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 7 7 (by omega), c]
    norm_num only
    rw [cell_swap (t+1) 8 7, cell_swap (t+1) 7 6, v]
    cases cell 782 (t+1) 8 7 <;> rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 7 5 (by omega), d]
    norm_num only
    rw [u,v,l]
    cases cell 782 (t+1) 8 5 <;> rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 6 4 (by omega), f]
    norm_num only
    rw [l,u,quiet]
    cases cell 782 (t+1) 5 4 <;> rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 7 3 (by omega), g]
    norm_num only
    rw [r,quiet,l]
    cases cell 782 (t+1) 7 2 <;> rfl

/-- Couple the odd interior at t with the even exterior at t+1. -/
theorem coupled (h : H1) (k : H2) (n : ℕ) :
    let t := 27+2*n
    cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧
    cell 782 t 4 1 = true ∧ cell 782 t 4 3 = true ∧
    cell 782 t 5 2 = true ∧ cell 782 t 6 1 = true ∧
    ¬(cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true) ∧
    cell 782 (t+1) 5 5 = false ∧ cell 782 (t+1) 6 6 = true ∧
    cell 782 (t+1) 7 7 = false ∧ cell 782 (t+1) 7 5 = true ∧
    cell 782 (t+1) 6 4 = true ∧ cell 782 (t+1) 7 3 = true := by
  induction n with
  | zero =>
    obtain ⟨s,p,q,x,y,z,a,_⟩ := seed.2.2.2
    refine ⟨s,p,q,x,y,z,?_,seed28⟩
    exact fun bad => (by decide : (false : Bool) ≠ true) (a.symm.trans bad.1)
  | succ n ih =>
    let t := 27+2*n
    have lo : 27 ≤ t := by unfold t; omega
    have ht : t%2 = 1 := by unfold t; omega
    have step : 27+2*(n+1) = t+2 := by unfold t; omega
    have tick : t+1 = 28+2*n := by unfold t; omega
    obtain ⟨s,p,q,x,y,z,ok,a,b,c,d,f,g⟩ := ih
    obtain ⟨S,P,Q⟩ := inside t lo ht s p q x y
    obtain ⟨Y,Z,_,V⟩ := outer t lo ht p q x y z ok
    have lit := (test43 t ht p q x y).mpr ok
    have quiet : cell 782 (t+2) 6 3 = false := by
      rw [V]
      change cell 782 (t+1) 6 4 = true at f
      change cell 782 (t+1) 7 3 = true at g
      rw [f,g] <;> cases cell 782 t 6 3 <;> rfl
    have nextPatch := exterior (t+1) (by omega) a b c d f g
      (by rw [tick]; exact h n) (by rw [tick]; exact k n) quiet
    dsimp only
    rw [step]
    exact ⟨S,P,Q,lit,Y,Z,fun bad => (by decide : (false : Bool) ≠ true) (quiet.symm.trans bad.2),nextPatch⟩

/-- The two exterior tests imply both register conditions. -/
theorem registers (h : H1) (k : H2) :
    OMA.R_oeis_a284026_R1_H2_R1_H1_R2.H1 ∧ OMA.R_oeis_a284026_R1_H2_R1_H1_R2.H2 := by
  apply exact_test.mpr
  intro t lo ht
  by_cases eq : t = 25
  · subst t; exact seed.2.2.1
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, t=27+2*n := ⟨(t-27)/2, by omega⟩
  exact (coupled h k n).2.2.2.1

/-- In particular this suffices for the entire no-skip condition on the axis. -/
theorem no_skip (h : H1) (k : H2) : OMA.R_oeis_a284026_R1.H2 := by
  obtain ⟨a,b⟩ := registers h k
  exact OMA.R_oeis_a284026_R1_H2_R1.main
    (OMA.R_oeis_a284026_R1_H2_R1_H1_R2.main a b)
    (OMA.R_oeis_a284026_R1_H2_R1_H1_R2.sibling a b)

theorem main : H1 → H2 → OMA.R_oeis_a284026_R1_H2_R1_H1_R2.H1 := by
  intro h k
  exact (registers h k).1

end OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H1_R1
