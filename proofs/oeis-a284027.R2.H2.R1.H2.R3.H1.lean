import OMAReductions.R_oeis_a284027_R2_H2_R1_H2_R3

-- Step oeis-a284027.R2.H2.R1.H2.R3.H1: hypothesis H1 of reduction oeis-a284027.R2.H2.R1.H2.R3
-- Credit: @neurofoo
-- Source: https://oeis.org/A284027
-- The required set of sites is due to @qtyan0721 (#403768).
-- The generic simulator below adapts @qtyan0721's local seed proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403692 (via LTS Wiki)

-- Grid packing adapted from @dchaplinsky and @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284024.R2.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284027.R3.lean#L86-L227 (via LTS Wiki)

namespace OMA.A284027Packed
open OMA.S_oeis_a284027 (cell)

def gate (x a b c d : ℕ) : ℕ :=
  let any := a ||| b ||| c ||| d
  let many := (a &&& b) ||| (c &&& d) ||| ((a ||| b) &&& (c ||| d))
  (any ^^^ many) ||| (x ^^^ (x &&& any)) ||| (a &&& b &&& c &&& d)

lemma bit_gate (x a b c d k : ℕ) :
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

def idx (n : ℕ) (i j : ℤ) := (n+i).toNat + (n+j).toNat * (2*n+1)
def grid (n : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ)
  (1 <<< idx n 0 0) (fun _ x => gate x (x >>> 1) (x <<< 1) (x >>> (2*n+1)) (x <<< (2*n+1)))
lemma gz (n : ℕ) : grid n 0 = 1 <<< idx n 0 0 := rfl
lemma gs (n t : ℕ) : grid n (t+1) = gate (grid n t) (grid n t >>> 1) (grid n t <<< 1)
    (grid n t >>> (2*n+1)) (grid n t <<< (2*n+1)) := rfl

/-- The bit is exact if its backward cone fits inside the square.
Signed coordinates and tick zero are included. -/
theorem exact_grid (n t : ℕ) (i j : ℤ)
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

/-- The whole interior zero run, including two extra cells past the
end of the segment required at time 29. -/
lemma axis29 (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 15) : cell 782 29 i 0 = false := by
  rw [← exact_grid 44 29 _ _ (by omega) (by omega)]
  interval_cases i <;> decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
/-- The middle boundary cell is off for the first sixteen odd samples. -/
lemma quiet_prefix (k : ℕ) (hk : k < 16) : cell 782 (29+2*k) 10 5 = false := by
  rw [← exact_grid 69 (29+2*k) _ _ (by omega) (by omega)]
  interval_cases k <;> decide +kernel

/-- Work on the other input can start at time 61. -/
theorem boundary_tail : OMA.R_oeis_a284027_R2_H2_R1_H2_R3.H2 ↔
    ∀ t : ℕ, 61 ≤ t → t%2 = 1 →
      (cell 782 t 10 5 = true → cell 782 t 11 4 = false ∧ cell 782 t 9 6 = false) := by
  constructor
  · exact fun h t lo odd => h t (by omega) odd
  intro h t lo odd lit
  by_cases late : 61 ≤ t
  · exact h t late odd lit
  obtain ⟨k,hk,rfl⟩ : ∃ k < 16, t = 29+2*k := ⟨(t-29)/2,by omega,by omega⟩
  rw [quiet_prefix k hk] at lit
  contradiction

end OMA.A284027Packed

open OMA.A284027Packed

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a284027_R2_H2_R1_H2_R3.H1 := by
  unfold OMA.R_oeis_a284027_R2_H2_R1_H2_R3.H1
  refine ⟨fun i lo hi => axis29 i (by omega) (by omega), axis29 2 (by decide) (by decide), ?_⟩
  repeat' apply And.intro
  all_goals
    rw [← exact_grid 42 29 _ _ (by omega) (by omega)]
    decide +kernel
