import OMAReductions.R_oeis_a284026_R1_H2_R1_H1_R2

-- Reduction oeis-a284026.R1.H2.R1.H1.R2.H2.R1 of step oeis-a284026.R1.H2.R1.H1.R2.H2
-- Credit: @neurofoo
-- Source: https://oeis.org/A284026
-- Builds on the two-register criterion and packed seed of @qtyan0721.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403692
-- Uses the symmetry and checkerboard results of @qu1r0ra and @thehalvo.
-- Chai Wah Wu's conjecture was formalized by @clementtrecourt.

namespace OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H2_R1

open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R1.Rule782

/- A sufficient condition involving no register and only a single
even generation at a time. In the patch (55,66,77,75) = (0,1,0,1)
the first three bits reproduce unconditionally after two ticks.
The fourth fails exactly when the two adjacent triples centred
on 84 are both constant. Since they share 84, this is a single
monochrome five-cell obstruction. -/

/-- Exclude the dark obstruction. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let t := 28+2*n
    cell 782 t 8 4 = false → cell 782 t 6 4 = false → cell 782 t 7 3 = false →
    cell 782 t 9 5 = false → cell 782 t 8 6 ≠ false

/-- Exclude the light obstruction. -/
def H2 : Prop :=
  ∀ n : ℕ,
    let t := 28+2*n
    cell 782 t 8 4 = true → cell 782 t 6 4 = true → cell 782 t 7 3 = true →
    cell 782 t 9 5 = true → cell 782 t 8 6 ≠ true

-- Grid packing adapted from @dchaplinsky and @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284024.R2.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284027.R3.lean#L86-L227 (via LTS Wiki)
lemma patch_seed :
    cell 782 28 5 5 = false ∧ cell 782 28 6 6 = true ∧
    cell 782 28 7 7 = false ∧ cell 782 28 7 5 = true := by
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

lemma patch_step (t : ℕ) (ht : t%2 = 0)
    (a : cell 782 t 5 5 = false) (b : cell 782 t 6 6 = true)
    (c : cell 782 t 7 7 = false) (d : cell 782 t 7 5 = true) :
    cell 782 (t+2) 5 5 = false ∧ cell 782 (t+2) 6 6 = true ∧
    cell 782 (t+2) 7 7 = false ∧
    (cell 782 (t+2) 7 5 = true ↔ ∀ z : Bool,
      cell 782 t 8 4 = z → cell 782 t 6 4 = z → cell 782 t 7 3 = z →
      cell 782 t 9 5 = z → cell 782 t 8 6 ≠ z) := by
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
  refine ⟨?_,?_,?_,?_⟩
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
  have l : cell 782 (t+1) 7 4 = true ↔
      cell 782 t 6 4 = cell 782 t 8 4 ∧ cell 782 t 7 3 = cell 782 t 8 4 := by
    rw [cell_succ]
    norm_num only
    rw [d]
    cases cell 782 t 7 4 <;> cases cell 782 t 8 4 <;>
      cases cell 782 t 6 4 <;> cases cell 782 t 7 3 <;> decide
  have r : cell 782 (t+1) 8 5 = true ↔
      cell 782 t 9 5 = cell 782 t 8 4 ∧ cell 782 t 8 6 = cell 782 t 8 4 := by
    rw [cell_succ]
    norm_num only
    rw [d]
    cases cell 782 t 8 5 <;> cases cell 782 t 8 4 <;>
      cases cell 782 t 9 5 <;> cases cell 782 t 8 6 <;> decide
  have test : cell 782 (t+2) 7 5 = true ↔
      ¬(cell 782 (t+1) 7 4 = true ∧ cell 782 (t+1) 8 5 = true) := by
    rw [cell_succ (t+1), Rule782Core.paired t 7 5 (by omega), d]
    norm_num only
    rw [u,v]
    cases cell 782 (t+1) 7 4 <;> cases cell 782 (t+1) 8 5 <;> decide
  rw [test,l,r]
  constructor
  · intro h z hz hf hg hx hy
    subst z
    exact h ⟨⟨hf,hg⟩,⟨hx,hy⟩⟩
  · rintro h ⟨⟨hf,hg⟩,⟨hx,hy⟩⟩
    exact h _ rfl hf hg hx hy

/-- Both exclusions together are necessary and sufficient for the patch,
although only sufficiency is needed for the original register test. -/
theorem patch_iff : (∀ n : ℕ,
    cell 782 (28+2*n) 5 5 = false ∧ cell 782 (28+2*n) 6 6 = true ∧
    cell 782 (28+2*n) 7 7 = false ∧ cell 782 (28+2*n) 7 5 = true) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    have mixed (n : ℕ) (z : Bool) :
        cell 782 (28+2*n) 8 4 = z → cell 782 (28+2*n) 6 4 = z →
        cell 782 (28+2*n) 7 3 = z → cell 782 (28+2*n) 9 5 = z →
        cell 782 (28+2*n) 8 6 ≠ z := by
      obtain ⟨a,b,c,d⟩ := h n
      have e := (h (n+1)).2.2.2
      rw [show 28+2*(n+1) = 28+2*n+2 by omega] at e
      exact (patch_step (28+2*n) (by omega) a b c d).2.2.2.mp e z
    exact ⟨fun n => mixed n false, fun n => mixed n true⟩
  · rintro ⟨h,k⟩ n
    induction n with
    | zero => exact patch_seed
    | succ n ih =>
      obtain ⟨a,b,c,d⟩ := ih
      obtain ⟨u,v,w,e⟩ := patch_step (28+2*n) (by omega) a b c d
      rw [show 28+2*(n+1) = 28+2*n+2 by omega]
      refine ⟨u,v,w,e.mpr ?_⟩
      intro z
      cases z
      · exact h n
      · exact k n

theorem main : H1 → H2 → OMA.R_oeis_a284026_R1_H2_R1_H1_R2.H2 := by
  intro h k
  let b : ℕ → Bool := Nat.rec (motive := fun _ => Bool) true (fun n d =>
    let f := cell 782 (28+2*n) 6 4
    let g := cell 782 (28+2*n) 7 3
    if f = g then d && !f else !cell 782 (28+2*n) 6 2)
  refine ⟨b,rfl,fun _ => rfl,?_⟩
  intro n
  dsimp only
  intro onCell
  have off := (patch_iff.mpr ⟨h,k⟩ n).1
  change cell 782 (28+2*n) 5 5 = true at onCell
  rw [off] at onCell
  contradiction

end OMA.R_oeis_a284026_R1_H2_R1_H1_R2_H2_R1
