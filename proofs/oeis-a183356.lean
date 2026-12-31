import OMAStatements.S_oeis_a183356

-- Source: https://oeis.org/A183356 (R. H. Hardin, Colin Barker and Ehren Metcalfe)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26237 (@jleguina)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/66167 (@wezn)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e7e54daa468e9a06d8d26b3627efd4d5af979854/proofs/oeis-a183356.lean
-- The checkerboard factorization follows the existing proof.
-- Read the odd columns backwards so both factors use a single transfer.

namespace Hardin183356
open OMA.S_oeis_a183356 PowerSeries Finset

abbrev Row := Fin 4 → Fin 4
abbrev Pair := Fin 4 × Fin 4
abbrev E (r : Row) : Pair := (r 0,r 2)
abbrev O (r : Row) : Pair := (r 3,r 1)

private lemma splitRow (f g : Pair → ℕ) :
    ∑ r : Row, f (E r) * g (O r) = (∑ u, f u) * (∑ v, g v) := by
  let e : Pair × Pair ≃ Row :=
    ⟨fun p => ![p.1.1,p.2.2,p.1.2,p.2.1],fun r => (E r,O r),
      fun _ => rfl,fun r => by funext j; fin_cases j <;> rfl⟩
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_mul_sum]
  rfl

private def gate (b : Bool) (v : ℕ) := if b then v else 0

private lemma both (x y : Bool) (p q : ℕ) :
    gate (x && y) (q*p) = gate x p * gate y q := by
  cases x <;> cases y <;> simp [gate,mul_comm]

private def endOK (u v : Pair) : Bool :=
  decide ([u.1,v.2].Nodup ∧ [u.2,v.1,v.2].Nodup)

private def step (u v w : Pair) : Bool :=
  decide ([u.1,w.1,v.2].Nodup ∧ [u.2,w.2,v.1,v.2].Nodup)

private lemma rev3 (x y z : Fin 4) : [x,y,z].Nodup ↔ [x,z,y].Nodup := by
  revert x y z
  decide +kernel

private lemma rev4 (x y z w : Fin 4) : [x,y,z,w].Nodup ↔ [x,y,w,z].Nodup := by
  revert x y z w
  decide +kernel

private lemma inside (p c t : Row) : rowOK (some p) c (some t) =
    (step (E p) (O c) (E t) && step (O p) (E c) (O t)) := by
  rw [Bool.eq_iff_iff]
  simp only [rowOK,step,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨h 0,(rev4 _ _ _ _).mp (h 2)⟩, h 3,h 1⟩
  · rintro ⟨⟨h0,h2⟩,h3,h1⟩ j
    fin_cases j
    exacts [h0,h1,(rev4 _ _ _ _).mpr h2,h3]

private lemma edge (p c : Row) : rowOK (some p) c none =
    (endOK (E p) (O c) && endOK (O p) (E c)) := by
  rw [Bool.eq_iff_iff]
  simp only [rowOK,endOK,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨h 0,(rev3 _ _ _).mp (h 2)⟩,h 3,h 1⟩
  · rintro ⟨⟨h0,h2⟩,h3,h1⟩ j
    fin_cases j
    exacts [h0,h1,(rev3 _ _ _).mpr h2,h3]

private lemma top (p c : Row) : rowOK none c (some p) =
    (endOK (E p) (O c) && endOK (O p) (E c)) := edge p c

/-- Complete the current row by m additional whole rows. -/
def N (p : Option Row) (c : Row) (m : ℕ) : ℕ :=
  ∑ y : Fin m → Row, gate (okRows p c (List.ofFn y)) 1

private lemma splitList (m : ℕ) (f : List Row → ℕ) :
    ∑ x : Fin (m+1) → Row, f (List.ofFn x) =
      ∑ c : Row, ∑ y : Fin m → Row, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => Row).sum_comp,Fintype.sum_prod_type]
  simp [List.ofFn_succ]

private lemma Nstep (p : Option Row) (c : Row) (m : ℕ) :
    N p c (m+1) = ∑ r : Row, gate (rowOK p c (some r)) (N (some c) r m) := by
  unfold N
  rw [splitList m (fun l => gate (okRows p c l) 1)]
  refine sum_congr rfl fun r _ => ?_
  cases h : rowOK p c (some r) <;> simp [gate,okRows,h]

/-- Both checkerboard classes use the same pair count. In consecutive
rows their two entries alternate between E and O. -/
def K : ℕ → Pair → Pair → ℕ
  | 0,u,v => gate (endOK u v) 1
  | m+1,u,v => ∑ w, gate (step u v w) (K m v w)

private lemma Kstep (m : ℕ) (u v : Pair) :
    K (m+1) u v = ∑ w, gate (step u v w) (K m v w) := rfl

lemma separate (m : ℕ) (p c : Row) :
    N (some p) c m = K m (E p) (O c) * K m (O p) (E c) := by
  induction m generalizing p c with
  | zero =>
    simp only [N, Fintype.sum_unique, List.ofFn_zero, okRows, edge, K]
    exact both _ _ 1 1
  | succ m ih =>
    rw [Nstep]
    simp only [ih,inside,both]
    exact splitRow (fun w => gate (step (E p) (O c) w) (K m (O c) w))
      (fun w => gate (step (O p) (E c) w) (K m (E c) w))

def W (m : ℕ) (u : Pair) : ℕ := ∑ v, gate (endOK v u) (K m u v)
def S (m : ℕ) : ℕ := ∑ u, W m u
def cnt (n : ℕ) := (univ.filter fun x : Fin n → Row => valid (List.ofFn x) = true).card

private lemma count_next (n : ℕ) : cnt (n+1) = ∑ c : Row, N none c n := by
  rw [cnt,card_filter,splitList n (fun l => if valid l then 1 else 0)]
  rfl

lemma square (m : ℕ) : cnt (m+2) = S m ^ 2 := by
  rw [count_next, sq, S, ← splitRow]
  refine sum_congr rfl fun r _ => ?_
  rw [Nstep,mul_comm]
  simp only [top,separate,both]
  exact splitRow (fun w => gate (endOK w (O r)) (K m (O r) w))
    (fun w => gate (endOK w (E r)) (K m (E r) w))

private lemma cnt_one : cnt 1 = 144 := by
  rw [count_next]
  simp only [N,Fintype.sum_unique,List.ofFn_zero,okRows]
  decide +kernel

set_option maxHeartbeats 2500000 in
private lemma class_base : ∀ u v : Pair, K 3 u v = K 2 u v + K 1 u v := by
  decide +kernel

lemma class_rec (m : ℕ) (u v : Pair) : K (m+3) u v = K (m+2) u v + K (m+1) u v := by
  induction m generalizing u v with
  | zero => exact class_base _ _
  | succ m ih =>
    rw [Kstep (m+3), Kstep (m+2), Kstep (m+1), ← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    cases h : step u v w <;> simp [gate,ih]

private lemma Sstep (n : ℕ) : S (n+2) = S n + S (n+1) := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    unfold S W
    rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [class_rec n]
    cases h : endOK v u
    · simp [gate]
    · exact Nat.add_comm _ _

theorem cardinal (m : ℕ) : S m = 24 * Nat.fib (m+3) := by
  induction m using Nat.twoStepInduction with
  | zero | one => decide +kernel
  | more m a b =>
    rw [Sstep,a,b,show m+2+3=m+3+2 by omega,Nat.fib_add_two (n:=m+3),
      mul_add,show m+1+3=m+3+1 by omega]

lemma as_count (n : ℕ) : a n = cnt n / 4 := rfl

lemma a_one : a 1 = 36 := by
  rw [as_count,cnt_one]

theorem a_fib (n : ℕ) : a (n+2) = (12 * Nat.fib (n+3))^2 := by
  rw [as_count,square,cardinal,show (24 * Nat.fib (n+3))^2 = 4 * (12 * Nat.fib (n+3))^2 by ring]
  exact Nat.mul_div_cancel_left _ (by norm_num)

/-- a(n) = 2 a(n-1) + 2 a(n-2) - a(n-3), for n >= 5. -/
theorem a_rec (m : ℕ) : (a (m + 5) : ℤ) = 2 * a (m + 4) + 2 * a (m + 3) - a (m + 2) := by
  have h5 : a (m + 5) = (12 * Nat.fib (m + 6)) ^ 2 := a_fib (m + 3)
  have h4 : a (m + 4) = (12 * Nat.fib (m + 5)) ^ 2 := a_fib (m + 2)
  have h3 : a (m + 3) = (12 * Nat.fib (m + 4)) ^ 2 := a_fib (m + 1)
  have h2 : a (m + 2) = (12 * Nat.fib (m + 3)) ^ 2 := a_fib m
  have f6 : Nat.fib (m + 6) = Nat.fib (m + 4) + Nat.fib (m + 5) := Nat.fib_add_two
  have f5 : Nat.fib (m + 5) = Nat.fib (m + 3) + Nat.fib (m + 4) := Nat.fib_add_two
  rw [h5, h4, h3, h2, f6, f5]
  push_cast
  ring

/-- Barker's g.f., as A(x) (1 + x)(1 - 3x + x^2) = 36x(1 + 14x + 2x^2 - 3x^3) in Z[[x]]. -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else a n) * ((1 + X) * (1 - 3 * X + X ^ 2)) =
    36 * X * (1 + 14 * X + 2 * X ^ 2 - 3 * X ^ 3) := by
  have v1 : a 1 = 36 := a_one
  have v2 : a 2 = 576 := (a_fib 0).trans (by norm_num)
  have v3 : a 3 = 1296 := (a_fib 1).trans (by norm_num)
  have v4 : a 4 = 3600 := (a_fib 2).trans (by norm_num)
  ring_nf
  ext (_|_|_|_|_|m) <;>
    simp [-eq_intCast,←map_ofNat C,coeff_X,coeff_X_pow,coeff_mul_X_pow',Nat.add_assoc,v1,v2,v3,v4]
  have h := a_rec m
  omega

/-- Barker's closed form, for n > 1. -/
theorem closed (n : ℕ) (hn : 1 < n) : (a n : ℝ) = 9 / 5 * 2 ^ ((3 : ℤ) - n) *
    ((-1) ^ n * 2 ^ (2 + n) + (3 - Real.sqrt 5) ^ (1 + n) + (3 + Real.sqrt 5) ^ (1 + n)) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hZ1 : (2 : ℝ) ^ ((3 : ℤ) - n) * 2 ^ (1 + n) = 16 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (3 : ℤ) - n + ((1 + n : ℕ) : ℤ) = 4 by push_cast; ring]
    norm_num
  have hZ2 : (2 : ℝ) ^ ((3 : ℤ) - n) * 2 ^ (2 + n) = 32 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (3 : ℤ) - n + ((2 + n : ℕ) : ℤ) = 5 by push_cast; ring]
    norm_num
  have hp : (3 + Real.sqrt 5) ^ (1 + n) = 2 ^ (1 + n) * (Real.goldenRatio ^ (n + 1)) ^ 2 := by
    rw [show 3 + Real.sqrt 5 = 2 * Real.goldenRatio ^ 2 by
      rw [Real.goldenRatio_sq, Real.goldenRatio]; ring, mul_pow, ← pow_mul, ← pow_mul,
      show 2 * (1 + n) = (n + 1) * 2 by ring]
  have hq : (3 - Real.sqrt 5) ^ (1 + n) = 2 ^ (1 + n) * (Real.goldenConj ^ (n + 1)) ^ 2 := by
    rw [show 3 - Real.sqrt 5 = 2 * Real.goldenConj ^ 2 by
      rw [Real.goldenConj_sq, Real.goldenConj]; ring, mul_pow, ← pow_mul, ← pow_mul,
      show 2 * (1 + n) = (n + 1) * 2 by ring]
  have hpq : Real.goldenRatio ^ (n + 1) * Real.goldenConj ^ (n + 1) = -(-1) ^ n := by
    rw [← mul_pow, Real.goldenRatio_mul_goldenConj, pow_succ]
    ring
  have hf : (a n : ℝ) = 144 * ((Real.goldenRatio ^ (n + 1) - Real.goldenConj ^ (n + 1)) ^ 2 / 5) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [a_fib k]
    push_cast
    rw [Real.coe_fib_eq, mul_pow, div_pow, h5]
    ring
  rw [hf, hp, hq]
  linear_combination (-9 / 5 * ((Real.goldenRatio ^ (n + 1)) ^ 2 + (Real.goldenConj ^ (n + 1)) ^ 2)) * hZ1 +
    (-9 / 5 * (-1) ^ n) * hZ2 + (-288 / 5) * hpq

end Hardin183356

open Hardin183356 in
theorem OMA.solution : type_of% @OMA.S_oeis_a183356.main :=
  ⟨gf,closed,fun n hn => by
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    exact a_fib k⟩
