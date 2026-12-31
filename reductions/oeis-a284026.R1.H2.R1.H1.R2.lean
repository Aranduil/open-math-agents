import OMAReductions.R_oeis_a284026_R1_H2_R1

-- Reduction oeis-a284026.R1.H2.R1.H1.R2
-- Credit: @qtyan0721. AI-assisted.
-- Chai Wah Wu's conjecture as formalized by @clementtrecourt.
-- Axis certificate and pairing via the imported reductions, including work
-- of @qu1r0ra, @thehalvo, @NOELOO6 and @adammcarter.
-- The simultaneous firing criterion in PR 260176 is due to @treybeathard-jpg.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/260176
-- Related exclusion on the ninth diagonal by @MacChan1203 in PR 280243.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/280243
-- The two-state test of @ipt01titus in PR 306064 motivated the use of memory.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/306064

/-!
At odd times from 27, monitor (5,4) and (6,3) until their first collision.
The two registers are driven independently by even-time observations
E=(5,5), F=(6,4), G=(7,3), R=(6,2). Neither register reads the other.
The first counts toggles since the last reset. The second remembers the
last write. H1 checks the times when a one is written, H2 the times when
a retained one could cause a collision. Each test uses only one register.

Together these conditions are equivalent to permanence of (4,3) at odd
times from 25. This is sufficient for both sibling goals. No necessity
for the original recurrence is asserted. Both tests remain open.
-/
namespace OMA.R_oeis_a284026_R1_H2_R1_H1_R2
open OMA.S_oeis_a284026 (cell)
open OMA.R_oeis_a284026_R1.Rule782

def H1 : Prop :=
  ∃ a : ℕ → Bool, a 0 = false ∧
    (∀ n : ℕ,
      let t := 28+2*n
      let e := cell 782 t 5 5
      let f := cell 782 t 6 4
      a (n+1) = if e && f then false else xor (a n) (xor e f)) ∧
    ∀ n : ℕ,
      let t := 28+2*n
      cell 782 t 6 4 ≠ cell 782 t 7 3 → cell 782 t 6 2 = false → a (n+1) = false

def H2 : Prop :=
  ∃ b : ℕ → Bool, b 0 = true ∧
    (∀ n : ℕ,
      let t := 28+2*n
      let f := cell 782 t 6 4
      let g := cell 782 t 7 3
      b (n+1) = if f = g then b n && !f else !cell 782 t 6 2) ∧
    ∀ n : ℕ,
      let t := 28+2*n
      cell 782 t 5 5 = true → cell 782 t 6 4 = false →
      cell 782 t 7 3 = false → b n = false

-- Grid packing adapted from @dchaplinsky and @drdedge.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a284024.R2.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/reductions/oeis-a284027.R3.lean#L86-L227 (via LTS Wiki)
lemma seed :
    cell 782 25 3 2 = false ∧ cell 782 25 4 1 = true ∧ cell 782 25 4 3 = true ∧
    cell 782 27 2 1 = true ∧ cell 782 27 3 2 = false ∧ cell 782 27 4 1 = true ∧
    cell 782 27 4 3 = true ∧ cell 782 27 5 2 = true ∧ cell 782 27 6 1 = true ∧
    cell 782 27 5 4 = false ∧ cell 782 27 6 3 = true := by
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
    first
    | rw [← exact_grid 34 25 _ _ (by omega) (by omega)]
    | rw [← exact_grid 34 27 _ _ (by omega) (by omega)]
    decide +kernel

lemma decision (a b e f g r : Bool) (ok : ¬(a = true ∧ b = true)) :
    let u := if e && f then false else xor a (xor e f)
    let v := if f = g then b && !f else !r
    (¬(u = true ∧ v = true)) ↔
      (f ≠ g → r = false → u = false) ∧
      (e = true → f = false → g = false → b = false) := by
  revert ok
  cases a <;> cases b <;> cases e <;> cases f <;> cases g <;> cases r <;> decide

lemma gap (t x : ℕ) (ht : 27 ≤ t) (hx : 3 ≤ x) (hx' : x ≤ 7) :
    cell 782 t x 0 = false :=
  (good safeAxis t (by omega)).2 x hx (by omega)

lemma test43 (t : ℕ) (ht : t % 2 = 1)
    (p : cell 782 t 3 2 = false) (q : cell 782 t 4 1 = true)
    (x : cell 782 t 4 3 = true) (y : cell 782 t 5 2 = true) :
    cell 782 (t+2) 4 3 = true ↔ ¬(cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true) := by
  have a : cell 782 (t+1) 3 3 = false := by
    rw [cell_succ]
    norm_num only
    rw [cell_swap t 3 2, cell_swap t 4 3, p, x]
    cases cell 782 t 3 3 <;> rfl
  have b : cell 782 (t+1) 4 2 = false := by
    rw [cell_succ]
    norm_num only
    rw [p, q, x, y]
    rfl
  rw [cell_succ (t+1), Rule782Core.paired t 4 3 (by omega), x]
  norm_num only
  rw [a, b, cell_succ t 4 4, cell_succ t 5 3]
  norm_num only
  rw [cell_swap t 4 3, cell_swap t 5 4, x, y]
  cases cell 782 t 5 4 <;> cases cell 782 t 6 3 <;>
    cases cell 782 t 4 4 <;> cases cell 782 t 5 3 <;> decide

lemma inside (t : ℕ) (lo : 27 ≤ t) (ht : t % 2 = 1)
    (s : cell 782 t 2 1 = true) (p : cell 782 t 3 2 = false)
    (q : cell 782 t 4 1 = true) (x : cell 782 t 4 3 = true)
    (y : cell 782 t 5 2 = true) :
    cell 782 (t+2) 2 1 = true ∧ cell 782 (t+2) 3 2 = false ∧
    cell 782 (t+2) 4 1 = true := by
  have a : cell 782 (t+1) 3 3 = false := by
    rw [cell_succ]
    norm_num only
    rw [cell_swap t 3 2, cell_swap t 4 3, p, x]
    cases cell 782 t 3 3 <;> rfl
  have b : cell 782 (t+1) 4 2 = false := by
    rw [cell_succ]
    norm_num only
    rw [p, q, x, y]
    rfl
  have c : cell 782 (t+1) 2 2 = false := by
    rw [cell_succ]
    norm_num only
    rw [cell_swap t 2 1, cell_swap t 3 2, p, s]
    cases cell 782 t 2 2 <;> rfl
  have d : cell 782 (t+1) 3 1 = false := by
    have z : cell 782 t 3 0 = false := gap t 3 lo (by decide) (by decide)
    rw [cell_succ]
    norm_num only
    rw [s, p, q, z]
    rfl
  have z : cell 782 (t+1) 4 0 = false := gap _ 4 (by omega) (by decide) (by decide)
  refine ⟨?_,?_,?_⟩
  · rw [cell_succ (t+1), Rule782Core.paired t 2 1 (by omega), s]
    norm_num only
    rw [c, d, (safeAxis (t+1) (by omega)).2]
    cases cell 782 (t+1) 1 1 <;> rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 3 2 (by omega), p]
    norm_num only
    rw [a, b, c, d]
    rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 4 1 (by omega), q]
    norm_num only
    rw [b, d, z]
    cases cell 782 (t+1) 5 1 <;> rfl

lemma outer (t : ℕ) (lo : 27 ≤ t) (ht : t % 2 = 1)
    (p : cell 782 t 3 2 = false) (q : cell 782 t 4 1 = true)
    (x : cell 782 t 4 3 = true) (y : cell 782 t 5 2 = true)
    (z : cell 782 t 6 1 = true)
    (ok : ¬(cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true)) :
    let e := cell 782 (t+1) 5 5
    let f := cell 782 (t+1) 6 4
    let g := cell 782 (t+1) 7 3
    let r := cell 782 (t+1) 6 2
    cell 782 (t+2) 5 2 = true ∧ cell 782 (t+2) 6 1 = true ∧
    (cell 782 (t+2) 5 4 = if e && f then false else xor (cell 782 t 5 4) (xor e f)) ∧
    (cell 782 (t+2) 6 3 = if f = g then cell 782 t 6 3 && !f else !r) := by
  have i : cell 782 (t+1) 4 2 = false := by
    rw [cell_succ]
    norm_num only
    rw [p, q, x, y]
    rfl
  have j : cell 782 (t+1) 5 1 = false := by
    have w : cell 782 t 5 0 = false := gap t 5 lo (by decide) (by decide)
    rw [cell_succ]
    norm_num only
    rw [z, q, y, w]
    rfl
  have k : cell 782 (t+1) 5 3 = false := by
    rw [cell_succ]
    norm_num only
    rw [x, y]
    revert ok
    cases cell 782 t 5 4 <;> cases cell 782 t 6 3 <;> cases cell 782 t 5 3 <;> decide
  have l : cell 782 (t+1) 4 4 = cell 782 t 5 4 := by
    rw [cell_succ]
    norm_num only
    rw [cell_swap t 4 3, cell_swap t 5 4, x]
    cases cell 782 t 5 4 <;> rfl
  have m : cell 782 (t+1) 6 2 = (cell 782 t 6 3 && cell 782 t 7 2) := by
    rw [cell_succ]
    norm_num only
    rw [z, y]
    cases cell 782 t 6 3 <;> cases cell 782 t 7 2 <;> rfl
  have n : cell 782 t 7 2 = true → cell 782 (t+1) 7 1 = false := by
    intro h
    have w : cell 782 t 7 0 = false := gap t 7 lo (by decide) (by decide)
    rw [cell_succ]
    norm_num only
    rw [z, h, w]
    cases cell 782 t 8 1 <;> rfl
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [cell_succ (t+1), Rule782Core.paired t 5 2 (by omega), y]
    norm_num only
    rw [i, j, k]
    cases cell 782 (t+1) 6 2 <;> rfl
  · have w : cell 782 (t+1) 6 0 = false := gap _ 6 (by omega) (by decide) (by decide)
    rw [cell_succ (t+1), Rule782Core.paired t 6 1 (by omega), z]
    norm_num only
    rw [j, m, w]
    revert n
    cases cell 782 t 7 2 <;> cases cell 782 t 6 3 <;> cases cell 782 (t+1) 7 1 <;> decide
  · rw [cell_succ (t+1), Rule782Core.paired t 5 4 (by omega)]
    norm_num only
    rw [k, l]
    cases cell 782 t 5 4 <;> cases cell 782 (t+1) 5 5 <;> cases cell 782 (t+1) 6 4 <;> rfl
  · rw [cell_succ (t+1), Rule782Core.paired t 6 3 (by omega)]
    norm_num only
    rw [k, m]
    cases cell 782 t 6 3 <;> cases cell 782 t 7 2 <;> cases cell 782 (t+1) 6 4 <;>
      cases cell 782 (t+1) 7 3 <;> rfl

lemma follow (a b : ℕ → Bool) (ha : a 0 = false) (hb : b 0 = true)
    (da : ∀ n : ℕ,
      let t := 28+2*n
      let e := cell 782 t 5 5
      let f := cell 782 t 6 4
      a (n+1) = if e && f then false else xor (a n) (xor e f))
    (db : ∀ n : ℕ,
      let t := 28+2*n
      let f := cell 782 t 6 4
      let g := cell 782 t 7 3
      b (n+1) = if f = g then b n && !f else !cell 782 t 6 2)
    (drive : (∀ n : ℕ, cell 782 (27+2*n) 4 3 = true) ∨
      (∀ n : ℕ, ¬(a n = true ∧ b n = true))) (n : ℕ) :
    let t := 27+2*n
    cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧
    cell 782 t 4 1 = true ∧ cell 782 t 4 3 = true ∧
    cell 782 t 5 2 = true ∧ cell 782 t 6 1 = true ∧
    cell 782 t 5 4 = a n ∧ cell 782 t 6 3 = b n := by
  induction n with
  | zero =>
    rw [ha, hb]
    exact seed.2.2.2
  | succ n ih =>
    let t := 27+2*n
    have lo : 27 ≤ t := by unfold t; omega
    have ht : t%2 = 1 := by unfold t; omega
    have step : 27+2*(n+1) = t+2 := by unfold t; omega
    obtain ⟨s,p,q,x,y,z,u,v⟩ := ih
    have test := test43 t ht p q x y
    have ok : ¬(cell 782 t 5 4 = true ∧ cell 782 t 6 3 = true) := by
      rcases drive with lit | safe
      · apply test.mp
        rw [← step]
        exact lit (n+1)
      · exact fun bad => safe n ⟨u.symm.trans bad.1,v.symm.trans bad.2⟩
    obtain ⟨S,P,Q⟩ := inside t lo ht s p q x y
    obtain ⟨Y,Z,U,V⟩ := outer t lo ht p q x y z ok
    dsimp only
    rw [step]
    refine ⟨S,P,Q,test.mpr ok,Y,Z,?_,?_⟩
    · rw [U, da n, show cell 782 t 5 4 = a n from u, show t+1=28+2*n by unfold t; omega]
    · rw [V, db n, show cell 782 t 6 3 = b n from v, show t+1=28+2*n by unfold t; omega]

lemma safeTrace (h : H1) (k : H2) (n : ℕ) :
    let t := 27+2*n
    cell 782 t 2 1 = true ∧ cell 782 t 3 2 = false ∧
    cell 782 t 4 1 = true ∧ cell 782 t 4 3 = true ∧
    cell 782 t 5 2 = true ∧ cell 782 t 6 1 = true := by
  obtain ⟨a,ha,da,x⟩ := h
  obtain ⟨b,hb,db,y⟩ := k
  have safe (m : ℕ) : ¬(a m = true ∧ b m = true) := by
    induction m with
    | zero => simp [ha]
    | succ i ih =>
      have xx := x i
      dsimp only at xx
      rw [da i] at xx
      rw [db i, da i]
      exact (decision (a i) (b i) (cell 782 (28+2*i) 5 5) (cell 782 (28+2*i) 6 4)
        (cell 782 (28+2*i) 7 3) (cell 782 (28+2*i) 6 2) ih).mpr ⟨xx,y i⟩
  obtain ⟨s,p,q,u,v,w,_⟩ := follow a b ha hb da db (.inr safe) n
  exact ⟨s,p,q,u,v,w⟩

theorem exact_test : (H1 ∧ H2) ↔
    ∀ t : ℕ, 25 ≤ t → t%2 = 1 → cell 782 t 4 3 = true := by
  constructor
  · rintro ⟨h,k⟩ t lo ht
    by_cases eq : t = 25
    · subst t; exact seed.2.2.1
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, t=27+2*n := ⟨(t-27)/2, by omega⟩
    exact (safeTrace h k n).2.2.2.1
  intro lit
  let a : ℕ → Bool := Nat.rec (motive := fun _ => Bool) false (fun n d =>
    let e := cell 782 (28+2*n) 5 5
    let f := cell 782 (28+2*n) 6 4
    if e && f then false else xor d (xor e f))
  let b : ℕ → Bool := Nat.rec (motive := fun _ => Bool) true (fun n d =>
    let f := cell 782 (28+2*n) 6 4
    let g := cell 782 (28+2*n) 7 3
    if f = g then d && !f else !cell 782 (28+2*n) 6 2)
  have safe (n : ℕ) : ¬(a n = true ∧ b n = true) := by
    obtain ⟨_,p,q,x,y,_,u,v⟩ := follow a b rfl rfl (fun _ => rfl) (fun _ => rfl)
      (.inl (fun i => lit (27+2*i) (by omega) (by omega))) n
    have ok := (test43 (27+2*n) (by omega) p q x y).mp
      (lit (27+2*n+2) (by omega) (by omega))
    exact fun bad => ok ⟨u.trans bad.1,v.trans bad.2⟩
  have tests (n : ℕ) := (decision (a n) (b n) (cell 782 (28+2*n) 5 5)
    (cell 782 (28+2*n) 6 4) (cell 782 (28+2*n) 7 3)
    (cell 782 (28+2*n) 6 2) (safe n)).mp (safe (n+1))
  exact ⟨⟨a,rfl,fun _ => rfl,fun n => (tests n).1⟩,
    ⟨b,rfl,fun _ => rfl,fun n => (tests n).2⟩⟩

theorem sibling (h : H1) (k : H2) : OMA.R_oeis_a284026_R1_H2_R1.H2 := by
  intro t lo ht
  by_cases eq : t = 25
  · subst t; exact seed.2.1
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, t=27+2*n := ⟨(t-27)/2, by omega⟩
  exact (safeTrace h k n).2.2.1

theorem main : H1 → H2 → OMA.R_oeis_a284026_R1_H2_R1.H1 := by
  intro h k t lo ht
  by_cases eq : t = 25
  · subst t; exact seed.1
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, t=27+2*n := ⟨(t-27)/2, by omega⟩
  exact (safeTrace h k n).2.1

end OMA.R_oeis_a284026_R1_H2_R1_H1_R2
