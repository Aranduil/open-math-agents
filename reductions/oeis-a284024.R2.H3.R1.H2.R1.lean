import OMAReductions.R_oeis_a284024_R2_H3_R1

-- Reduction oeis-a284024.R2.H3.R1.H2.R1 of step oeis-a284024.R2.H3.R1.H2
-- Credit: @sturdy4days

namespace OMA.R_oeis_a284024_R2_H3_R1_H2_R1

/-!
The two sites (6,5) and (7,6) share the neighbors (6,6) and (7,5).
At an odd time keep both shared sites on and both outer diagonal
sites (5,5) and (7,7) off. Reflection protects the diagonal. The
only way to lose (7,5) is for (7,4) and (8,5) to fire together.

With (7,5) on, simultaneous firing requires the five other neighbors
of those two cells to have a single color. The two hypotheses rule
out these two patterns on the even layers. Neither asks for the
state of any of the six protected cells.
-/

open OMA.S_oeis_a284024 (cell)
open OMA.R_oeis_a284024_R2_H3_R1 (paired cell_swap)

-- Credit: @dchaplinsky
-- The local rule and initial grid certificate are adapted from the parent.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a284024.R2.H3.R1.lean#L619-L705
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d9a7bf23f848cef46345f7630fbda25bf5ee4dac/reductions/oeis-a284024.R2.H3.R1.lean#L67-L70
private lemma gate (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = (782 : ℕ).testBit ((cell 782 t i j).toNat + 2 *
      ((cell 782 t (i + 1) j).toNat + (cell 782 t (i - 1) j).toNat +
      (cell 782 t i (j + 1)).toNat + (cell 782 t i (j - 1)).toNat)) := rfl

-- Credit: @drdedge
-- Packed grid certificate adapted from @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284027.R3.lean#L86-L227 (via LTS Wiki)
set_option maxHeartbeats 25000000 in
private lemma initial :
    cell 782 29 6 5 = false ∧ cell 782 29 7 6 = false ∧
    cell 782 29 5 5 = false ∧ cell 782 29 6 6 = true ∧
    cell 782 29 7 7 = false ∧ cell 782 29 7 5 = true ∧
    cell 782 29 7 4 = false := by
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
  all_goals
    repeat' apply And.intro
  all_goals
    rw [← exact_grid 44 29 _ _ (by omega) (by omega)]
    decide +kernel

-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284027.R2.H2.R1.H2.R2.lean#L12-L94 (via LTS Wiki)
-- The five-input test here uses (x,y) ↦ (x+2,7-y) on the other configuration.
-- If one shared neighbor is on, simultaneous firing needs exactly one
-- live neighbor at both sites or else four at both.
set_option maxHeartbeats 2600000 in
lemma bothOn :
    ∀ a b c d e x y : Bool,
      ((782 : ℕ).testBit (x.toNat + 2 * (c.toNat + a.toNat + 1 + b.toNat)) = true ∧
       (782 : ℕ).testBit (y.toNat + 2 * (e.toNat + 1 + d.toNat + c.toNat)) = true) ↔
      ((a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false) ∨
       (a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true)) := by
  intro a b c
  cases a <;> cases b <;> cases c <;> decide +kernel

def H1 : Prop :=
  ∀ t : ℕ, 30 ≤ t → t % 2 = 0 →
    ¬ (cell 782 t 6 4 = false ∧ cell 782 t 7 3 = false ∧ cell 782 t 8 4 = false ∧
       cell 782 t 8 6 = false ∧ cell 782 t 9 5 = false)

def H2 : Prop :=
  ∀ t : ℕ, 30 ≤ t → t % 2 = 0 →
    ¬ (cell 782 t 6 4 = true ∧ cell 782 t 7 3 = true ∧ cell 782 t 8 4 = true ∧
       cell 782 t 8 6 = true ∧ cell 782 t 9 5 = true)

theorem main : H1 → H2 → OMA.R_oeis_a284024_R2_H3_R1.H2 := by
  intro low high
  have keep (k : ℕ) :
      let t := 29 + 2*k
      cell 782 t 6 5 = false ∧ cell 782 t 7 6 = false ∧
      cell 782 t 5 5 = false ∧ cell 782 t 6 6 = true ∧
      cell 782 t 7 7 = false ∧ cell 782 t 7 5 = true ∧
      ¬ (cell 782 t 7 4 = true ∧ cell 782 t 8 5 = true) := by
    induction k with
    | zero =>
      obtain ⟨a,b,c,d,e,f,g⟩ := initial
      exact ⟨a,b,c,d,e,f,fun p => Bool.false_ne_true (g.symm.trans p.1)⟩
    | succ k ih =>
      generalize heq : 29 + 2*k = t at ih
      have ht : t % 2 = 1 := by omega
      have hb : 29 ≤ t := by omega
      rw [show 29 + 2*(k+1) = t+2 by omega]
      obtain ⟨a65,a76,a55,a66,a77,a75,apart⟩ := ih
      have b55 : cell 782 (t+1) 5 5 = false := by
        rw [gate]
        norm_num only
        rw [cell_swap t 6 5, cell_swap t 5 4, a55, a65]
        cases cell 782 t 5 4 <;> rfl
      have b66 : cell 782 (t+1) 6 6 = true := by
        rw [gate]
        norm_num only
        rw [cell_swap t 7 6, cell_swap t 6 5, a66, a65, a76]
        rfl
      have b77 : cell 782 (t+1) 7 7 = false := by
        rw [gate]
        norm_num only
        rw [cell_swap t 8 7, cell_swap t 7 6, a77, a76]
        cases cell 782 t 8 7 <;> rfl
      have b75 : cell 782 (t+1) 7 5 = true := by
        rw [gate]
        norm_num only
        rw [a65, a76, a75]
        revert apart
        cases cell 782 t 7 4 <;> cases cell 782 t 8 5 <;> decide
      refine ⟨?_, ?_, (paired (t+1) 5 5 (by omega)).trans b55,
        (paired (t+1) 6 6 (by omega)).trans b66,
        (paired (t+1) 7 7 (by omega)).trans b77,
        (paired (t+1) 7 5 (by omega)).trans b75, ?_⟩
      · rw [gate (t+1)]
        norm_num only
        rw [paired t 6 5 (by omega), a65, b75, b55, b66]
        cases cell 782 (t+1) 6 4 <;> rfl
      · rw [gate (t+1)]
        norm_num only
        rw [paired t 7 6 (by omega), a76, b66, b77, b75]
        cases cell 782 (t+1) 8 6 <;> rfl
      · rw [gate (t+1) 7 4, gate (t+1) 8 5]
        norm_num only
        rw [b75]
        intro h
        have bad := (bothOn (cell 782 (t+1) 6 4) (cell 782 (t+1) 7 3) (cell 782 (t+1) 8 4)
          (cell 782 (t+1) 8 6) (cell 782 (t+1) 9 5) (cell 782 (t+1) 7 4) (cell 782 (t+1) 8 5)).mp h
        exact bad.elim (low (t+1) (by omega) (by omega)) (high (t+1) (by omega) (by omega))
  intro t ht ho
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, t = 29 + 2*k := ⟨(t-29)/2, by omega⟩
  exact (keep k).1

end OMA.R_oeis_a284024_R2_H3_R1_H2_R1
