import OMAStatements.S_oeis_a270681_c2

/-!
Proof for oeis-a270681-c2 (two-dimensional Rule 190). Known correction: see @pankajarm, pull request #404140 (closed).

Idea: at step n the cell (x, y) is ON exactly when d = |x| + |y| satisfies d <= n and either d is odd or
d >= n - 1. This goes by induction on n; by the symmetries of the square only the cells with 0 <= x <= y need a check.
Counting by the value of d gives the closed forms.
-/

open PowerSeries
open OMA.S_oeis_a270681_c2

namespace OMA.P_oeis_a270681_c2

/-- One step of the rule. -/
def stp (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 190 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))


/-- A step commutes with the symmetries of the square. -/
lemma stp_nx (s : ℤ → ℤ → Bool) (h : ∀ x y, s (-x) y = s x y) (x y : ℤ) : stp s (-x) y = stp s x y := by
  unfold stp
  rw [h, show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring, h, h, h, h, Nat.add_comm (s (x+1) y).toNat]
lemma stp_ny (s : ℤ → ℤ → Bool) (h : ∀ x y, s x (-y) = s x y) (x y : ℤ) : stp s x (-y) = stp s x y := by
  unfold stp
  rw [h, show -y - 1 = -(y + 1) by ring, show -y + 1 = -(y - 1) by ring, h, h, h, h]
  congr 2; ring
lemma stp_sw (s : ℤ → ℤ → Bool) (h : ∀ x y, s y x = s x y) (x y : ℤ) : stp s y x = stp s x y := by
  unfold stp
  rw [h x y, h x (y - 1), h x (y + 1), h (x - 1) y, h (x + 1) y]
  congr 2; ring

/-- Two symmetric functions that agree for 0 <= x <= y agree. -/
lemma wedge (f g : ℤ → ℤ → Bool) (fx : ∀ x y, f (-x) y = f x y) (fy : ∀ x y, f x (-y) = f x y)
    (fs : ∀ x y, f y x = f x y) (gx : ∀ x y, g (-x) y = g x y) (gy : ∀ x y, g x (-y) = g x y)
    (gs : ∀ x y, g y x = g x y) (h : ∀ x y, 0 ≤ x → x ≤ y → f x y = g x y) (x y : ℤ) : f x y = g x y := by
  have q : ∀ x y, 0 ≤ x → 0 ≤ y → f x y = g x y := by
    intro x y hx hy
    rcases le_total x y with h' | h'
    · exact h x y hx h'
    · rw [← fs, ← gs]; exact h y x hy h'
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · exact q x y hx hy
  · rw [← fy, ← gy]; exact q _ _ hx (by omega)
  · rw [← fx, ← gx]; exact q _ _ (by omega) hy
  · rw [← fx, ← gx, ← fy, ← gy]; exact q _ _ (by omega) (by omega)

/-- The shape as a function of the distance d = |x| + |y|. -/
def P (n d : ℕ) : Bool := decide (d ≤ n ∧ (d % 2 = 1 ∨ n ≤ d + 1))

/-- The diamond: odd distances, and the two outermost ones. -/
def Dm (n : ℕ) (x y : ℤ) : Bool := P n (x.natAbs + y.natAbs)

lemma P_t (n d : ℕ) (h : P n d = true) : d ≤ n ∧ (d % 2 = 1 ∨ n ≤ d + 1) := of_decide_eq_true h
lemma P_f (n d : ℕ) (h : P n d = false) : ¬ (d ≤ n ∧ (d % 2 = 1 ∨ n ≤ d + 1)) := of_decide_eq_false h

lemma vA (n d : ℕ) : Nat.testBit 190 ((P n (d + 1)).toNat + 2 * ((P n d).toNat + (P n (d + 2)).toNat +
    (P n d).toNat + (P n (d + 2)).toNat)) = P (n + 1) (d + 1) := by
  generalize e0 : P n (d + 1) = b0; generalize e1 : P n d = b1; generalize e2 : P n (d + 2) = b2
  generalize e3 : P (n + 1) (d + 1) = b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
  first
  | decide
  | (exfalso
     first | replace e0 := P_f _ _ e0 | replace e0 := P_t _ _ e0
     first | replace e1 := P_f _ _ e1 | replace e1 := P_t _ _ e1
     first | replace e2 := P_f _ _ e2 | replace e2 := P_t _ _ e2
     first | replace e3 := P_f _ _ e3 | replace e3 := P_t _ _ e3
     omega)

lemma vB (n d : ℕ) : Nat.testBit 190 ((P n (d + 1)).toNat + 2 * ((P n (d + 2)).toNat + (P n (d + 2)).toNat +
    (P n d).toNat + (P n (d + 2)).toNat)) = P (n + 1) (d + 1) := by
  generalize e0 : P n (d + 1) = b0; generalize e1 : P n d = b1; generalize e2 : P n (d + 2) = b2
  generalize e3 : P (n + 1) (d + 1) = b3
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
  first
  | decide
  | (exfalso
     first | replace e0 := P_f _ _ e0 | replace e0 := P_t _ _ e0
     first | replace e1 := P_f _ _ e1 | replace e1 := P_t _ _ e1
     first | replace e2 := P_f _ _ e2 | replace e2 := P_t _ _ e2
     first | replace e3 := P_f _ _ e3 | replace e3 := P_t _ _ e3
     omega)

lemma vC (n : ℕ) : Nat.testBit 190 ((P n 0).toNat + 2 * ((P n 1).toNat + (P n 1).toNat +
    (P n 1).toNat + (P n 1).toNat)) = P (n + 1) 0 := by
  generalize e0 : P n 0 = b0; generalize e1 : P n 1 = b1; generalize e3 : P (n + 1) 0 = b3
  cases b0 <;> cases b1 <;> cases b3 <;>
  first
  | decide
  | (exfalso
     first | replace e0 := P_f _ _ e0 | replace e0 := P_t _ _ e0
     first | replace e1 := P_f _ _ e1 | replace e1 := P_t _ _ e1
     first | replace e3 := P_f _ _ e3 | replace e3 := P_t _ _ e3
     omega)

lemma Dm_nx (n : ℕ) (x y : ℤ) : Dm n (-x) y = Dm n x y := by simp only [Dm, Int.natAbs_neg]
lemma Dm_ny (n : ℕ) (x y : ℤ) : Dm n x (-y) = Dm n x y := by simp only [Dm, Int.natAbs_neg]
lemma Dm_sw (n : ℕ) (x y : ℤ) : Dm n y x = Dm n x y := by simp only [Dm, Nat.add_comm]

lemma step_D (n : ℕ) : ∀ x y, stp (Dm n) x y = Dm (n + 1) x y := by
  refine wedge _ _ (stp_nx _ (Dm_nx n)) (stp_ny _ (Dm_ny n)) (stp_sw _ (Dm_sw n)) (Dm_nx _) (Dm_ny _) (Dm_sw _) ?_
  intro x y hx hxy
  obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le hx
  obtain ⟨v, rfl⟩ := Int.eq_ofNat_of_zero_le (hx.trans hxy)
  unfold stp Dm
  rcases u with _ | u
  · rcases v with _ | v
    · exact vC n
    · have h := vB n v
      rw [show ((0 : ℕ) : ℤ).natAbs + ((v + 1 : ℕ) : ℤ).natAbs = v + 1 by omega,
        show (((0 : ℕ) : ℤ) - 1).natAbs + ((v + 1 : ℕ) : ℤ).natAbs = v + 2 by omega,
        show (((0 : ℕ) : ℤ) + 1).natAbs + ((v + 1 : ℕ) : ℤ).natAbs = v + 2 by omega,
        show ((0 : ℕ) : ℤ).natAbs + (((v + 1 : ℕ) : ℤ) - 1).natAbs = v by omega,
        show ((0 : ℕ) : ℤ).natAbs + (((v + 1 : ℕ) : ℤ) + 1).natAbs = v + 2 by omega]
      exact h
  · rcases v with _ | v
    · exfalso; omega
    · have h := vA n (u + v + 1)
      rw [show ((u + 1 : ℕ) : ℤ).natAbs + ((v + 1 : ℕ) : ℤ).natAbs = u + v + 1 + 1 by omega,
        show (((u + 1 : ℕ) : ℤ) - 1).natAbs + ((v + 1 : ℕ) : ℤ).natAbs = u + v + 1 by omega,
        show (((u + 1 : ℕ) : ℤ) + 1).natAbs + ((v + 1 : ℕ) : ℤ).natAbs = u + v + 1 + 2 by omega,
        show ((u + 1 : ℕ) : ℤ).natAbs + (((v + 1 : ℕ) : ℤ) - 1).natAbs = u + v + 1 by omega,
        show ((u + 1 : ℕ) : ℤ).natAbs + (((v + 1 : ℕ) : ℤ) + 1).natAbs = u + v + 1 + 2 by omega]
      exact h

/-- Folding a sum over -n..n of a function of the absolute value. -/
lemma fold (g : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), g (((i : ℤ) - n).natAbs) = g 0 + 2 * ∑ u ∈ Finset.range n, g (u + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ',
      Finset.sum_range_succ (fun u => g (u + 1)) n,
      Finset.sum_congr rfl (g := fun i : ℕ => g (((i : ℤ) - n).natAbs)) (fun i _ => by congr 1; omega), ih,
      show (((2 * n + 1 + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)).natAbs = n + 1 by omega,
      show (((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)).natAbs = n + 1 by omega]
    ring

/-- Summing a triangle by diagonals. -/
lemma tri (G : ℕ → ℤ) (N : ℕ) :
    ∑ u ∈ Finset.range N, ∑ v ∈ Finset.range (N - u), G (u + v) = ∑ d ∈ Finset.range N, ((d : ℤ) + 1) * G d := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ (fun d : ℕ => ((d : ℤ) + 1) * G d), ← ih,
      Finset.sum_congr rfl (g := fun u => (∑ v ∈ Finset.range (N - u), G (u + v)) + G N) (fun u hu => ?_),
      Finset.sum_add_distrib, Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_zero]
    · simp
    · have := Finset.mem_range.mp hu
      rw [show N + 1 - u = (N - u) + 1 by omega, Finset.sum_range_succ, show u + (N - u) = N by omega]

/-- Counting a function of |x| + |y| that vanishes beyond n. -/
lemma diamond (F : ℕ → ℤ) (n : ℕ) (h : ∀ d, n < d → F d = 0) :
    ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1), F (((i : ℤ) - n).natAbs + ((j : ℤ) - n).natAbs) =
      F 0 + ∑ d ∈ Finset.range n, 4 * ((d : ℤ) + 1) * F (d + 1) := by
  have e : ∀ u, ∑ j ∈ Finset.range (2 * n + 1), F (u + ((j : ℤ) - n).natAbs) =
      F u + 2 * ∑ v ∈ Finset.range n, F (u + (v + 1)) := fun u => fold (fun t => F (u + t)) n
  simp only [e]
  rw [fold (fun u => F u + 2 * ∑ v ∈ Finset.range n, F (u + (v + 1))) n]
  simp only [zero_add]
  have t := tri (fun d => F (d + 2)) (n - 1)
  have s : ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, F (u + 1 + (v + 1)) =
      ∑ u ∈ Finset.range (n - 1), ∑ v ∈ Finset.range (n - 1 - u), F (u + v + 2) := by
    symm
    refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
    · intro u hu
      simp only [Finset.mem_sdiff, Finset.mem_range] at hu
      exact Finset.sum_eq_zero fun v _ => h _ (by omega)
    · intro u hu
      have hu' := Finset.mem_range.mp hu
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) ?_ ?_
      · intro v hv
        simp only [Finset.mem_sdiff, Finset.mem_range] at hv
        exact h _ (by omega)
      · intro v _
        congr 1; ring
  have r : ∑ d ∈ Finset.range n, (d : ℤ) * F (d + 1) = ∑ d ∈ Finset.range (n - 1), ((d : ℤ) + 1) * F (d + 2) := by
    rcases n with _ | n
    · simp
    · rw [Finset.sum_range_succ']
      simp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, s, t, ← r]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, mul_one, one_mul]
  ring

/-- The number of ON cells of the diamond. -/
lemma cntD (n : ℕ) : ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
    ((Dm n ((i : ℤ) - n) ((j : ℤ) - n)).toNat : ℤ) =
      ((P n 0).toNat : ℤ) + ∑ d ∈ Finset.range n, 4 * ((d : ℤ) + 1) * ((P n (d + 1)).toNat : ℤ) := by
  refine diamond (fun d => ((P n d).toNat : ℤ)) n fun d hd => ?_
  have : P n d = false := decide_eq_false (by omega)
  simp only [this]
  rfl

lemma odd_sum (k : ℕ) : ∑ d ∈ Finset.range (2 * k + 1), 4 * ((d : ℤ) + 1) * (if (d + 1) % 2 = 1 then 1 else 0) =
    4 * ((k : ℤ) + 1) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      if_neg (by omega), if_pos (by omega)]
    push_cast; ring

lemma P_in (n d : ℕ) (h : d + 1 < n) : ((P n d).toNat : ℤ) = if d % 2 = 1 then 1 else 0 := by
  unfold P
  by_cases e : d % 2 = 1
  · rw [if_pos e, decide_eq_true (by omega)]; rfl
  · rw [if_neg e, decide_eq_false (by omega)]; rfl

lemma P_out (n d : ℕ) (h : d ≤ n) (h' : n ≤ d + 1) : ((P n d).toNat : ℤ) = 1 := by
  unfold P
  rw [decide_eq_true (by omega)]; rfl

lemma P_zero (n : ℕ) (h : 2 ≤ n) : ((P n 0).toNat : ℤ) = 0 := by
  rw [P_in n 0 (by omega)]; rfl

lemma st_succ (n : ℕ) : cell 190 (n + 1) = stp (cell 190 n) := by
  funext x y
  unfold stp
  rw [cell]
  congr 1
  ring

lemma st_all (n : ℕ) : cell 190 n = Dm n := by
  induction n with
  | zero =>
    funext x y
    simp only [cell, Dm, P]
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    rw [st_succ, ih]
    funext x y
    exact step_D n x y

/-- The number of ON cells in the square at step n. -/
def cnt (n : ℕ) : ℤ := ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
  ((cell 190 n ((i : ℤ) - n) ((j : ℤ) - n)).toNat : ℤ)

lemma cnt_D (n : ℕ) : cnt n =
    ((P n 0).toNat : ℤ) + ∑ d ∈ Finset.range n, 4 * ((d : ℤ) + 1) * ((P n (d + 1)).toNat : ℤ) := by
  unfold cnt
  rw [st_all]
  exact cntD n

lemma inner (n k : ℕ) (h : 2 * k + 2 ≤ n) :
    ∑ d ∈ Finset.range (2 * k + 1), 4 * ((d : ℤ) + 1) * ((P n (d + 1)).toNat : ℤ) = 4 * ((k : ℤ) + 1) ^ 2 := by
  rw [← odd_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := Finset.mem_range.mp hd
  by_cases e : d + 1 + 1 < n
  · rw [P_in n (d + 1) e]
  · rw [P_out n (d + 1) (by omega) (by omega), if_pos (by omega)]

lemma cE (k : ℕ) : cnt (2 * k + 2) = (4) * (k : ℤ) ^ 2 + (16) * (k : ℤ) + (12) := by
  rw [cnt_D, P_zero _ (by omega), show Finset.range (2 * k + 2) = Finset.range (2 * k + 1 + 1) by rfl, Finset.sum_range_succ,
    inner _ k (by omega), P_out _ _ (by omega) (by omega)]
  push_cast; ring

lemma cO (k : ℕ) : cnt (2 * k + 3) = (4) * (k : ℤ) ^ 2 + (24) * (k : ℤ) + (24) := by
  rw [cnt_D, P_zero _ (by omega), show Finset.range (2 * k + 3) = Finset.range (2 * k + 1 + 1 + 1) by rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, inner _ k (by omega), P_out _ _ (by omega) (by omega), P_out _ _ (by omega) (by omega)]
  push_cast; ring

lemma c0 : cnt 0 = 1 := by rw [cnt_D]; decide +kernel
lemma c1 : cnt 1 = 5 := by rw [cnt_D]; decide +kernel

lemma cnt_eq (n : ℕ) : (onCount 190 n : ℤ) = cnt n := by
  unfold onCount cnt
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases cell 190 n ((i : ℤ) - n) ((j : ℤ) - n) <;> rfl

lemma a_def (n : ℕ) : a n = cnt n := cnt_eq n

lemma a0 : a 0 = 1 := (a_def 0).trans c0
lemma a1 : a 1 = 5 := (a_def 1).trans c1

lemma aE (k : ℕ) : a (2 * k + 2) = (4) * (k : ℤ) ^ 2 + (16) * (k : ℤ) + (12) := by
  rw [a_def, cE]

lemma aO (k : ℕ) : a (2 * k + 3) = (4) * (k : ℤ) ^ 2 + (24) * (k : ℤ) + (24) := by
  rw [a_def, cO]

lemma a2 : a 2 = 12 := by
  have h : a 2 = _ := aE 0
  norm_num at h
  exact h
lemma a3 : a 3 = 24 := by
  have h : a 3 = _ := aO 0
  norm_num at h
  exact h
lemma a4 : a 4 = 32 := by
  have h : a 4 = _ := aE 1
  norm_num at h
  exact h
lemma a5 : a 5 = 52 := by
  have h : a 5 = _ := aO 1
  norm_num at h
  exact h
lemma a6 : a 6 = 60 := by
  have h : a 6 = _ := aE 2
  norm_num at h
  exact h
lemma rec_shift (t : ℕ) : a (t + 7) = a (t + 6) + 2 * a (t + 5) - 2 * a (t + 4) - a (t + 3) + a (t + 2) := by
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · have h0 := aO (k + 2)
    rw [show 2 * (k + 2) + 3 = 2 * k + 7 by ring] at h0
    have h1 := aE (k + 2)
    rw [show 2 * (k + 2) + 2 = 2 * k + 6 by ring] at h1
    have h2 := aO (k + 1)
    rw [show 2 * (k + 1) + 3 = 2 * k + 5 by ring] at h2
    have h3 := aE (k + 1)
    rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring] at h3
    have h4 := aO (k + 0)
    rw [show 2 * (k + 0) + 3 = 2 * k + 3 by ring] at h4
    have h5 := aE (k + 0)
    rw [show 2 * (k + 0) + 2 = 2 * k + 2 by ring] at h5
    push_cast at h0 h1 h2 h3 h4 h5
    linarith
  · have h0 := aE (k + 3)
    rw [show 2 * (k + 3) + 2 = 2 * k + 1 + 7 by ring] at h0
    have h1 := aO (k + 2)
    rw [show 2 * (k + 2) + 3 = 2 * k + 1 + 6 by ring] at h1
    have h2 := aE (k + 2)
    rw [show 2 * (k + 2) + 2 = 2 * k + 1 + 5 by ring] at h2
    have h3 := aO (k + 1)
    rw [show 2 * (k + 1) + 3 = 2 * k + 1 + 4 by ring] at h3
    have h4 := aE (k + 1)
    rw [show 2 * (k + 1) + 2 = 2 * k + 1 + 3 by ring] at h4
    have h5 := aO (k + 0)
    rw [show 2 * (k + 0) + 3 = 2 * k + 1 + 2 by ring] at h5
    push_cast at h0 h1 h2 h3 h4 h5
    linarith

lemma gf_expand (f : ℤ⟦X⟧) : f * ((1 - X)^3 * (1 + X)^2) = f - C (1 : ℤ) * (f * X) - C (2 : ℤ) * (f * X ^ 2) + C (2 : ℤ) * (f * X ^ 3) + C (1 : ℤ) * (f * X ^ 4) - C (1 : ℤ) * (f * X ^ 5) := by
  have h2 : (C (2 : ℤ) : ℤ⟦X⟧) = 2 := map_ofNat C 2
  simp only [h2, map_one]; ring

lemma num_eq : (1 + 4 * X + 5 * X ^ 2 + 4 * X ^ 3 - 5 * X ^ 4 - X ^ 6 : ℤ⟦X⟧) = C (1 : ℤ) + C (4 : ℤ) * X + C (5 : ℤ) * X ^ 2 + C (4 : ℤ) * X ^ 3 - C (5 : ℤ) * X ^ 4 - C (1 : ℤ) * X ^ 6 := by
  simp only [map_ofNat, map_one, one_mul]

theorem result :
    (∀ n : ℕ, 1 < n → (a n : ℚ) = 3 / 2 * (-1 + (-1) ^ n) - (-5 + (-1) ^ n) * n + n ^ 2) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = n ^ 2 + 4 * n) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = n ^ 2 + 6 * n - 3) ∧
    (∀ n : ℕ, 6 < n → a n = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)) ∧
    (PowerSeries.mk a * ((1 - X)^3 * (1 + X)^2) = 1 + 4 * X + 5 * X ^ 2 + 4 * X ^ 3 - 5 * X ^ 4 - X ^ 6) := by
  refine ⟨fun n hn => ?_, fun n hn h2 => ?_, fun n hn h2 => ?_, fun n hn => ?_, ?_⟩
  · have hc : (∃ k, n = 2 * k + 3) ∨ (∃ k, n = 2 * k + 2) := by
      rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
      · by_cases h6 : 1 ≤ q
        · exact Or.inr (⟨q - 1, by omega⟩)
        · omega
      · by_cases h6 : 1 ≤ q
        · exact Or.inl ⟨q - 1, by omega⟩
        · omega
    rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hp : (-1 : ℚ) ^ (2 * k + 3) = -1 := by rw [pow_add, pow_mul]; norm_num
      have h := congrArg (Int.cast : ℤ → ℚ) (aO k)
      push_cast at h ⊢
      rw [hp]
      linarith
    · have hp : (-1 : ℚ) ^ (2 * k + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
      have h := congrArg (Int.cast : ℤ → ℚ) (aE k)
      push_cast at h ⊢
      rw [hp]
      linarith
  · have hc : (∃ k, n = 2 * k + 3) ∨ (∃ k, n = 2 * k + 2) := by
      rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
      · by_cases h6 : 1 ≤ q
        · exact Or.inr (⟨q - 1, by omega⟩)
        · omega
      · by_cases h6 : 1 ≤ q
        · exact Or.inl ⟨q - 1, by omega⟩
        · omega
    rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · omega
    · have h := congrArg (Int.cast : ℤ → ℚ) (aE k)
      push_cast at h ⊢
      linarith
  · have hc : (∃ k, n = 2 * k + 3) ∨ (∃ k, n = 2 * k + 2) := by
      rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
      · by_cases h6 : 1 ≤ q
        · exact Or.inr (⟨q - 1, by omega⟩)
        · omega
      · by_cases h6 : 1 ≤ q
        · exact Or.inl ⟨q - 1, by omega⟩
        · omega
    rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h := congrArg (Int.cast : ℤ → ℚ) (aO k)
      push_cast at h ⊢
      linarith
    · omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 7 := ⟨n - 7, by omega⟩
    have h := rec_shift t
    simp only [show t + 7 - 1 = t + 6 by omega, show t + 7 - 2 = t + 5 by omega, show t + 7 - 3 = t + 4 by omega, show t + 7 - 4 = t + 3 by omega, show t + 7 - 5 = t + 2 by omega]
    linarith
  · rw [gf_expand, num_eq]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_mk]
    simp only [coeff_mul_X_pow', coeff_mk]
    rcases n with _ | _ | _ | _ | _ | _ | _ | t
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3, a4]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3, a4, a5]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a1, a2, a3, a4, a5, a6]
    · have h := rec_shift t
      rw [coeff_succ_mul_X, coeff_mk]
      simp only [if_pos (show 2 ≤ t + 7 by omega), show t + 7 - 2 = t + 5 by omega, if_pos (show 3 ≤ t + 7 by omega), show t + 7 - 3 = t + 4 by omega, if_pos (show 4 ≤ t + 7 by omega), show t + 7 - 4 = t + 3 by omega, if_pos (show 5 ≤ t + 7 by omega), show t + 7 - 5 = t + 2 by omega, show t + 7 - 1 = t + 6 by omega]
      simp
      linarith

theorem resultQ :
    (∀ n : ℕ, 1 < n → (a n : ℚ) = 3 / 2 * (-1 + (-1) ^ n) - (-5 + (-1) ^ n) * n + n ^ 2) ∧
    (∀ n : ℕ, 1 < n → Even n → (a n : ℚ) = n ^ 2 + 4 * n) ∧
    (∀ n : ℕ, 1 < n → Odd n → (a n : ℚ) = n ^ 2 + 6 * n - 3) ∧
    (∀ n : ℕ, 6 < n → (a n : ℚ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X)^3 * (1 + X)^2 : PowerSeries ℚ) = 1 + 4 * X + 5 * X ^ 2 + 4 * X ^ 3 - 5 * X ^ 4 - X ^ 6) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := result
  refine ⟨h1, fun n hn h => h2 n hn (Nat.even_iff.mp h), fun n hn h => h3 n hn (Nat.odd_iff.mp h),
    fun n hn => by exact_mod_cast h4 n hn, ?_⟩
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) h5
  have e : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk a) = PowerSeries.mk (fun n => (a n : ℚ)) := by
    ext n; simp
  have k4 : PowerSeries.map (Int.castRingHom ℚ) (4 : ℤ⟦X⟧) = 4 := map_ofNat _ 4
  have k5 : PowerSeries.map (Int.castRingHom ℚ) (5 : ℤ⟦X⟧) = 5 := map_ofNat _ 5
  rw [map_mul, e] at h
  simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, k4, k5] at h
  exact h

end OMA.P_oeis_a270681_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a270681_c2.main :=
  OMA.P_oeis_a270681_c2.resultQ
