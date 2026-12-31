import OMAReductions.R_oeis_a284024_R1_H2_R3

-- Step oeis-a284024.R1.H2.R3.H1
-- Credit: @ipt01titus for the star windows, @sunrulin123 for the moving board.
-- Credit: @thehalvo and @qu1r0ra for the paired update and axis arguments via R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/302948
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381503
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/393409
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8254e0d35677c729a645e85d380cee4f6d41d203/proofs/oeis-a284024.R1.H2.R3.H1.lean

/-!
A guard bit separates rows on a moving 48 by 48 board. Two consecutive
states recur after 64 ticks, so one finite test suffices for all time.
If the input cell has active time s and nonnegative coordinates x,y,
write s=x+y+2j. The start constraint becomes 5s+1 ≤ 12j or j ≥ 32,
and the last allowed time gives j ≤ 42. We check the whole resulting
range, including the sites required one tick earlier by pairing.
-/
namespace OMA.Rule782Interior

open OMA.S_oeis_a284024 (cell)
open OMA.R_oeis_a284024_R1.Rule782 (cell_outside)
open OMA.R_oeis_a284024_R1.Rule782.Rule782Core (paired)

def step (w c e u v : Bool) : Bool :=
  (782 : ℕ).testBit (c.toNat + 2 * (e.toNat + w.toNat + u.toNat + v.toNat))

theorem evolve (t : ℕ) (x y : ℤ) :
    cell 782 (t+1) x y = step (cell 782 t (x-1) y) (cell 782 t x y)
      (cell 782 t (x+1) y) (cell 782 t x (y+1)) (cell 782 t x (y-1)) := by rfl

/-- Coordinates i,j travel with the right edge. Each site's dependencies
lie weakly to the southwest, so any initial rectangle evolves exactly. -/
def act (t : ℕ) (i j : ℤ) := cell 782 t ((t : ℤ)-i-j) (i-j)
def prev : ℕ → ℤ → ℤ → Bool
  | 0 => fun _ _ => false
  | t+1 => act t

theorem act_out (t : ℕ) (i j : ℤ) (h : i < 0 ∨ j < 0) : act t i j = false :=
  cell_outside _ _ _ (by omega)

theorem prev_out (t : ℕ) (i j : ℤ) (h : i < 0 ∨ j < 0) : prev t i j = false := by
  cases t with
  | zero => rfl
  | succ t => exact act_out t i j h

private theorem center (t : ℕ) (i j : ℤ) :
    cell 782 t ((t : ℤ)+1-i-j) (i-j) = prev t (i-1) (j-1) := by
  cases t with
  | zero =>
    simp only [prev, cell, decide_eq_false_iff_not]
    omega
  | succ t =>
    rw [paired t _ _ (by omega), prev, act]
    congr 1 <;> omega

theorem act_step (t : ℕ) (i j : ℤ) :
    act (t+1) i j = step (act t i j) (prev t (i-1) (j-1)) (act t (i-1) (j-1))
      (act t i (j-1)) (act t (i-1) j) := by
  rw [act, evolve, ← center]
  unfold act
  congr 1 <;> congr 1 <;> omega

def raw (w c e n s : ℕ) : ℕ :=
  let a := w ^^^ e
  let b := n ^^^ s
  let f := w &&& e
  let g := n &&& s
  let q := a ||| b ||| c
  (q ^^^ (q &&& (f ||| g ||| (a &&& b)))) ||| (f &&& g)

/-- n bits per row, and one unused bit after each row to prevent wrapping. -/
def rowMask (n : ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => (rowMask n k <<< (n+1)) ||| ((1 <<< n) - 1)

/-- State at two consecutive times. The second entry is zero at time zero. -/
def grid (n : ℕ) : ℕ → ℕ × ℕ
 | 0 => (1,0)
 | t+1 =>
   let q := (grid n t).1
   let c := (grid n t).2
   (raw q (c <<< (n+2)) (q <<< (n+2)) (q <<< (n+1)) (q <<< 1) &&& rowMask n n, q)

/-- The packed rule. The low two-bit sums record parity and simultaneous
occupation in each of the two opposite pairs. -/
private theorem raw_table : ∀ w c e u v : Bool,
    let a := w ^^ e
    let b := u ^^ v
    let f := w && e
    let g := u && v
    let q := a || b || c
    ((q ^^ (q && (f || g || (a && b)))) || (f && g)) = step w c e u v := by
  decide

theorem raw_bit (w c e u v i : ℕ) :
    (raw w c e u v).testBit i =
      step (w.testBit i) (c.testBit i) (e.testBit i) (u.testBit i) (v.testBit i) := by
  simp only [raw, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and]
  exact raw_table ..

def idx (n i j : ℕ) := i+(n+1)*j

private theorem bit_zero (i : ℕ) : (0 : ℕ).testBit i = false := by simp

private theorem bit_one (i : ℕ) : (1 : ℕ).testBit i = decide (0 = i) := by
  simpa only [Nat.pow_zero] using (Nat.testBit_two_pow (n := 0) (m := i))

private theorem mask_bit (n i j r : ℕ) (hi : i ≤ n) (hj : j < r) :
    (rowMask n r).testBit (idx n i j) = decide (i < n) := by
  induction r generalizing j with
  | zero => omega
  | succ r ih =>
    rw [rowMask, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftLeft]
    cases j with
    | zero =>
      rw [show idx n i 0 = i by simp [idx], decide_eq_false (by omega : ¬i ≥ n+1), Bool.false_and, Bool.false_or]
    | succ j =>
      have e : idx n i (j+1) = idx n i j + (n+1) := by
        unfold idx
        rw [Nat.mul_succ, Nat.add_assoc]
      rw [e, Nat.add_sub_cancel, ih j (by omega),
        decide_eq_true (by omega : idx n i j + (n+1) ≥ n+1),
        decide_eq_false (by omega : ¬idx n i j + (n+1) < n), Bool.true_and, Bool.or_false]

/-- The bit following each stored row is a zero guard. -/
structure Packed (n q : ℕ) (f : ℤ → ℤ → Bool) : Prop where
  out : ∀ i j : ℤ, i < 0 ∨ j < 0 → f i j = false
  get : ∀ i j : ℕ, i < n → j < n → q.testBit (idx n i j) = f i j
  guard : ∀ j : ℕ, j < n → q.testBit (idx n n j) = false

theorem Packed.left {n q f} (h : Packed n q f) (i j : ℕ) (hi : i < n) (hj : j < n) :
    (q <<< 1).testBit (idx n i j) = f ((i : ℤ)-1) j := by
  rw [Nat.testBit_shiftLeft]
  cases i with
  | zero =>
    rw [h.out _ _ (by omega)]
    cases j with
    | zero => simp [idx]
    | succ j =>
      have e : idx n 0 (j+1) = idx n n j+1 := by
        unfold idx
        rw [Nat.mul_succ]
        omega
      rw [e, Nat.add_sub_cancel, h.guard j (by omega), Bool.and_false]
  | succ i =>
    have e : idx n (i+1) j = idx n i j + 1 := by unfold idx; omega
    rw [e, Nat.add_sub_cancel, decide_eq_true (by omega : idx n i j + 1 ≥ 1),
      Bool.true_and, h.get i j (by omega) hj, show ((i+1 : ℕ) : ℤ)-1 = i by omega]

theorem Packed.down {n q f} (h : Packed n q f) (i j : ℕ) (hi : i < n) (hj : j < n) :
    (q <<< (n+1)).testBit (idx n i j) = f i ((j : ℤ)-1) := by
  rw [Nat.testBit_shiftLeft]
  cases j with
  | zero =>
    rw [h.out _ _ (by omega)]
    simp [idx, show ¬ i ≥ n+1 by omega]
  | succ j =>
    have e : idx n i (j+1) = idx n i j + (n+1) := by
      unfold idx
      rw [Nat.mul_succ, Nat.add_assoc]
    rw [e, Nat.add_sub_cancel, decide_eq_true (by omega : idx n i j + (n+1) ≥ n+1),
      Bool.true_and, h.get i j hi (by omega), show ((j+1 : ℕ) : ℤ)-1 = j by omega]

theorem Packed.diag {n q f} (h : Packed n q f) (i j : ℕ) (hi : i < n) (hj : j < n) :
    (q <<< (n+2)).testBit (idx n i j) = f ((i : ℤ)-1) ((j : ℤ)-1) := by
  rw [show n+2=1+(n+1) by omega, Nat.shiftLeft_add, Nat.testBit_shiftLeft]
  cases j with
  | zero =>
    rw [h.out _ _ (by omega)]
    simp [idx, show ¬ i ≥ n+1 by omega]
  | succ j =>
    have e : idx n i (j+1) = idx n i j + (n+1) := by
      unfold idx
      rw [Nat.mul_succ, Nat.add_assoc]
    rw [e, Nat.add_sub_cancel, decide_eq_true (by omega : idx n i j + (n+1) ≥ n+1),
      Bool.true_and, h.left i j hi (by omega), show ((j+1 : ℕ) : ℤ)-1 = j by omega]

theorem grid_exact (n : ℕ) (hn : 0 < n) (t : ℕ) :
    Packed n (grid n t).1 (act t) ∧ Packed n (grid n t).2 (prev t) := by
  induction t with
  | zero =>
    refine ⟨⟨act_out _, ?_, ?_⟩, ⟨prev_out _, ?_, ?_⟩⟩
    · intro i j _ _
      have pos : j ≤ (n+1)*j := Nat.le_mul_of_pos_left _ (by omega)
      change (1 : ℕ).testBit _ = _
      rw [bit_one]
      rw [act, cell]
      dsimp only
      apply decide_eq_decide.mpr
      unfold idx
      by_cases hj : j = 0
      · rw [hj, Nat.mul_zero]
        omega
      · omega
    · intro j _
      change (1 : ℕ).testBit _ = _
      rw [bit_one, decide_eq_false (by unfold idx; omega : ¬0 = idx n n j)]
    · intro i j _ _
      exact bit_zero _
    · intro j _
      exact bit_zero _
  | succ t ih =>
    obtain ⟨q,c⟩ := ih
    refine ⟨⟨act_out _, ?_, ?_⟩, q⟩
    · intro i j hi hj
      rw [grid]
      dsimp only
      rw [Nat.testBit_and, mask_bit _ _ _ _ (by omega) hj,
        decide_eq_true hi, Bool.and_true, raw_bit, q.get i j hi hj, c.diag i j hi hj,
        q.diag i j hi hj, q.down i j hi hj, q.left i j hi hj, act_step]
    · intro j hj
      rw [grid]
      dsimp only
      rw [Nat.testBit_and, mask_bit _ _ _ _ (by omega) hj,
        decide_eq_false (by omega : ¬n<n), Bool.and_false]

/-- Equality of two consecutive compressed boards is a complete moving
boundary certificate. Each succeeding board is then forced. -/
theorem grid_repeats {n T P : ℕ} (h : grid n (T+P) = grid n T) :
    ∀ t, T ≤ t → grid n (t+P) = grid n t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t ht ih =>
    rw [show t+1+P=t+P+1 by omega, grid, ih]
    rfl


theorem cycle48 : grid 48 (141+64) = grid 48 141 := by decide +kernel

def seen (t y j : ℕ) := (grid 48 t).1.testBit (idx 48 (y+j) j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem scan : ∀ t : Fin 205, 19 ≤ t.val → ∀ j : Fin 43,
    (5*t.val+1 ≤ 12*j.val ∨ 32 ≤ j.val) → ∀ y : Fin 4, 2*j.val+y.val ≤ t.val →
    seen (t.val+4) y.val (j.val+2) = seen t.val y.val j.val := by
  decide +kernel

theorem forever (t y j : ℕ) (lo : 19 ≤ t) (hy : y ≤ 3) (hj : j ≤ 42)
    (atTime : 2*j+y ≤ t) (allowed : 5*t+1 ≤ 12*j ∨ 32 ≤ j) :
    seen (t+4) y (j+2) = seen t y j := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < 205
    · exact scan ⟨t,ht⟩ lo ⟨j,by omega⟩ allowed ⟨y,by omega⟩ atTime
    have z := ih (t-64) (by omega) (by omega) (by omega) (by omega)
    unfold seen
    rw [show t+4=t-64+4+64 by omega, grid_repeats cycle48 _ (by omega),
      show grid 48 t = grid 48 (t-64) by
        have q := grid_repeats cycle48 (t-64) (by omega)
        rwa [show t-64+64=t by omega] at q]
    exact z

theorem read (s x y j : ℕ) (hy : y ≤ 3) (hj : j ≤ 44) (eq : s = x+y+2*j) :
    seen s y j = cell 782 s x y := by
  unfold seen
  rw [(grid_exact 48 (by decide) s).1.get _ _ (by omega) (by omega)]
  unfold act
  congr 1 <;> omega

theorem active (s x y : ℕ) (lo : 19 ≤ s) (hy : y ≤ 3) (hi : s ≤ x+y+84)
    (near : 6*(x+y)+1 ≤ s ∨ x+y+63 ≤ s) (e : ((s : ℤ)-x-y)%2 = 0) :
    cell 782 (s+4) x y = cell 782 s x y := by
  let j := (s-x-y)/2
  have eq : s = x+y+2*j := by unfold j; omega
  rw [← read (s+4) x y (j+2) hy (by omega) (by omega), ← read s x y j hy (by omega) eq]
  exact forever s y j lo hy (by omega) (by omega) (by omega)

theorem nearAxis (t x y : ℕ) (lo : 20 ≤ t) (hy : y ≤ 3) (hi : t ≤ x+y+84)
    (near : 6*(x+y)+2 ≤ t ∨ x+y+64 ≤ t) :
    cell 782 (t+4) x y = cell 782 t x y := by
  by_cases e : ((t : ℤ)-x-y)%2 = 0
  · exact active t x y (by omega) hy hi (by omega) e
  obtain ⟨s,rfl⟩ : ∃ s, t=s+1 := ⟨t-1,by omega⟩
  rw [show s+1+4=s+4+1 by omega,paired (s+4) _ _ (by omega),paired s _ _ (by omega)]
  exact active s x y (by omega) hy (by omega) (by omega) (by omega)

end OMA.Rule782Interior

open OMA.R_oeis_a284024_R1.Rule782 (cell_natAbs cell_swap)
open OMA.Rule782Interior (nearAxis)

theorem OMA.solution : OMA.R_oeis_a284024_R1_H2_R3.H1 := by
  intro i j hr hm
  dsimp only
  intro t lo hi u v hd
  rw [cell_natAbs (t+4) u v, cell_natAbs t u v]
  by_cases h : v.natAbs ≤ 3
  · exact nearAxis t u.natAbs v.natAbs (by omega) h (by omega) (by omega)
  rw [cell_swap (t+4),cell_swap t]
  exact nearAxis t v.natAbs u.natAbs (by omega) (by omega) (by omega) (by omega)
