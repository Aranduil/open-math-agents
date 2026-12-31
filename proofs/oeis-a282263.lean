import OMAStatements.S_oeis_a282263


/-!
A282263: the x-axis of Rule 446. The region behind the moving front repeats every 16 stages, moved by 16
(cone), and the set S of cells near the axis left behind it repeats every 2 stages, whatever happens outside it (still). Both
start from finite checks on whole grids stored as numbers, so no pattern is tabulated. The recurrence
follows by induction from its first values, and the generating function from the recurrence.

It replaces a longer proof of the same statement in this repository. Apache License 2.0.
-/

open OMA.S_oeis_a282263 PowerSeries Finset

/-- One step of the rule on a whole grid stored as one number, on every bit at once. -/
def step (c a b n s : ℕ) : ℕ :=
  (c &&& (a &&& b &&& n &&& s)) ^^^ (c ||| ((a ^^^ b ^^^ n ^^^ s) ^^^ (a &&& b ||| n &&& s ||| (a ||| b) &&& (n ||| s))))

/-- Cell (x, y) of stage t is bit x + 256 y + 32896. -/
def G : ℕ → ℕ
  | 0 => 2 ^ 32896
  | t + 1 => step (G t) (G t >>> 1) (G t <<< 1) (G t >>> 256) (G t <<< 256)

def grid (t : ℕ) (x y : ℤ) := (G t).testBit (x+256*y+32896).toNat

theorem G_eq (t : ℕ) (x y : ℤ) (h : x.natAbs + y.natAbs + t < 100) :
    cell 446 t x y = grid t x y := by
  induction t generalizing x y with
  | zero =>
    simp only [cell, grid, G, Nat.testBit_two_pow, decide_eq_decide]
    omega
  | succ t ih =>
    rw [cell]
    simp (disch := omega) only [ih,grid]
    set m := (x + 256*y + 32896).toNat
    rw [show (x+1+256*y+32896).toNat=1+m by omega, show (x-1+256*y+32896).toNat=m-1 by omega,
      show (x+256*(y+1)+32896).toNat=256+m by omega, show (x+256*(y-1)+32896).toNat=m-256 by omega]
    simp only [G,step,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and,
      Nat.testBit_shiftRight,Nat.testBit_shiftLeft,show m ≥ 1 by omega,show m ≥ 256 by omega,decide_true,Bool.true_and]
    generalize (G t).testBit m = c, (G t).testBit (1+m) = a, (G t).testBit (m-1) = b,
      (G t).testBit (256+m) = n, (G t).testBit (m-256) = s
    revert c a b n s
    decide

theorem outside (t : ℕ) (x y : ℤ) (h : t < x + y.natAbs) : cell 446 t x y = false := by
  induction t generalizing x y with
  | zero => simp [cell]; omega
  | succ t ih =>
    simp (disch := omega) only [cell,ih]
    rfl

theorem sym (t : ℕ) (x y : ℤ) : cell 446 t x y = cell 446 t y x ∧ cell 446 t (-x) y = cell 446 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell, show -x + 1 = -(x - 1) by ring, show -x - 1 = -(x + 1) by ring]
    grind

theorem quad (t : ℕ) (x y : ℤ) : cell 446 t x y = cell 446 t x.natAbs y.natAbs := by
  have f (x y : ℤ) : cell 446 t x y = cell 446 t x.natAbs y := by
    rcases x.natAbs_eq with h | h
    · rw [← h]
    · conv_lhs => rw [h, (sym _ _ _).2]
  rw [f, (sym _ _ _).1, f, (sym _ _ _).1]

theorem cone (t : ℕ) (ht : 19 ≤ t) (x y : ℤ) (h : t + y.natAbs ≤ x + 18) :
    cell 446 (t + 16) (x + 16) y = cell 446 t x y := by
  induction t, ht using Nat.le_induction generalizing x y with
  | base =>
    by_cases o : (19 : ℤ) < x + y.natAbs
    · rw [outside _ _ _ (by omega), outside _ _ _ (by omega)]
    rw [G_eq _ _ _ (by omega), G_eq _ _ _ (by omega)]
    have := (by decide +kernel : ∀ x ∈ Icc (1 : ℤ) 19, ∀ y ∈ Icc (-9 : ℤ) 9, 19 + y.natAbs ≤ x + 18 →
      grid 35 (x+16) y = grid 19 x y)
    exact this x (by simp; omega) y (by simp; omega) (by omega)
  | succ t ht ih =>
    rw [show t + 1 + 16 = t + 16 + 1 by omega]
    generalize t + 16 = u at ih ⊢
    simp only [cell, add_right_comm x 16, add_sub_right_comm x 16]
    simp (disch := omega) only [ih]

/-- The cells that keep each other still; the bounds use the symmetries of the square. -/
def S (x y : ℤ) : Prop := min x.natAbs y.natAbs = 0 ∨ min x.natAbs y.natAbs = 1 ∧ max x.natAbs y.natAbs % 8 ≠ 1 ∨ min x.natAbs y.natAbs = 2 ∧ 3 < max x.natAbs y.natAbs % 8 ∧ max x.natAbs y.natAbs % 8 < 6

instance (x y : ℤ) : Decidable (S x y) := by
  unfold S
  infer_instance

theorem foldCell (t : ℕ) (x y : ℤ) : cell 446 t x y = cell 446 t (max x.natAbs y.natAbs) (min x.natAbs y.natAbs) := by
  rw [quad]
  rcases le_total x.natAbs y.natAbs with h | h
  · rw [(sym _ _ _).1, max_eq_right (by omega), min_eq_left (by omega)]
  · rw [max_eq_left (by omega), min_eq_right (by omega)]

abbrev fence (f : ℕ → ℤ → ℤ → Bool) (t : ℕ) (x y : ℤ) :=
  ∀ e w n s : Bool, (S (x + 1) y → e = f t (x + 1) y) →
  (S (x - 1) y → w = f t (x - 1) y) →
  (S x (y + 1) → n = f t x (y + 1)) →
  (S x (y - 1) → s = f t x (y - 1)) →
      (446 : ℕ).testBit ((f t x y).toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat)) = f (t + 1) x y

/- Behind the edge the cells of S no longer change, whatever the cells outside S are. -/
set_option maxHeartbeats 850000 in
theorem still (t : ℕ) (ht : 19 ≤ t) (x y : ℤ) (h0 : 0 ≤ y) (h1 : y ≤ x) (hy : S x y) (hk : x + 11 ≤ t) :
    cell 446 (t + 2) x y = cell 446 t x y ∧ fence (cell 446) t x y := by
  induction t using Nat.strong_induction_on generalizing x y with | _ t ih
  by_cases l : t < 35
  · have := (by decide +kernel : ∀ t ∈ Ico (19 : ℕ) 35, ∀ x ∈ Icc (0 : ℤ) 23, ∀ y ∈ Icc (0 : ℤ) 2, y ≤ x → S x y → x + 11 ≤ t →
      grid (t + 2) x y = grid t x y ∧ fence grid t x y)
      t (by simp; omega) x (by simp; omega) y (by unfold S at hy; simp; omega) h1 hy hk
    unfold S at hy
    simp (disch := omega) only [fence,G_eq]
    exact this
  by_cases k : x + 14 ≤ t
  · have q (r : ℕ) (hr : r < t) (h : 19 ≤ r) (z y : ℤ) (g : S z y) (h2 : z.natAbs + 11 ≤ r) (h3 : y.natAbs + 11 ≤ r) :
        cell 446 (r + 2) z y = cell 446 r z y := by
      rw [foldCell, foldCell r]
      exact (ih r hr h _ _ (by omega) (by omega) (by unfold S at *; omega) (by omega)).1
    have hy' := hy
    unfold S at hy'
    constructor
    · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
      have q := q r (by omega) (by omega)
      rw [add_right_comm,cell]
      simp only [q x y hy (by omega) (by omega)]
      apply (ih r (by omega) (by omega) x y h0 h1 hy (by omega)).2 <;>
        intro h <;> apply q _ _ h <;> omega
    · intro e w n s i₁ i₂ i₃ i₄
      obtain ⟨r, rfl⟩ : ∃ r, t = r + 2 := ⟨t - 2, by omega⟩
      have q := q r (by omega) (by omega)
      have i := (ih r (by omega) (by omega) x y h0 h1 hy (by omega)).2
      have j (u : ℤ) (v : ℤ) (b : Bool) (a : S u v → b = cell 446 (r + 2) u v) (h2 : u.natAbs + 11 ≤ r) (h3 : v.natAbs + 11 ≤ r) (g : S u v) :
          b = cell 446 r u v := (a g).trans (q u v g h2 h3)
      conv_rhs => rw [cell]
      simp only [q x y hy (by omega) (by omega)]
      refine Eq.trans (i e w n s ?_ ?_ ?_ ?_) ?_
      · apply j _ _ _ i₁ <;> omega
      · apply j _ _ _ i₂ <;> omega
      · apply j _ _ _ i₃ <;> omega
      · apply j _ _ _ i₄ <;> omega
      · symm
        apply i <;> intro h <;> apply q _ _ h <;> omega
  · obtain ⟨r, rfl⟩ : ∃ r, t = r + 16 := ⟨t - 16, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ z, x = z + 16 := ⟨x - 16, by ring⟩
    push_cast at hk k
    unfold fence at *
    unfold S at *
    obtain ⟨i, j⟩ := ih r (by omega) (by omega) z y h0 (by omega) (by omega) (by omega)
    rw [add_right_comm r, add_right_comm r, add_right_comm z, add_sub_right_comm, cone _ (by omega) z y (by omega), cone _ (by omega) z y (by omega), cone (r + 1) (by omega) z y (by omega)]
    refine ⟨i, fun e w n s i₁ i₂ i₃ i₄ => j e w n s (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_)⟩
    · rw [i₁ (by omega), cone _ (by omega) _ _ (by omega)]
    · rw [i₂ (by omega), cone _ (by omega) _ _ (by omega)]
    · rw [i₃ (by omega), cone _ (by omega) _ _ (by omega)]
    · rw [i₄ (by omega), cone _ (by omega) _ _ (by omega)]

theorem rev (n : ℕ) : a n = ∑ k ∈ range (n + 1), if cell 446 n k 0 then (2 : ℤ) ^ k else 0 :=
  (sum_range_reflect _ _).symm.trans <| sum_congr rfl fun k hk => by
    have := mem_range.1 hk
    rw [show n - (n + 1 - 1 - k) = k by omega, show ((n + 1 - 1 - k : ℕ) : ℤ) - n = -k by omega, (sym _ _ _).2]

/-- The digit sum computed on the grid. -/
def d (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), if (G n).testBit (k + 32896) then (2 : ℤ) ^ k else 0

theorem a_eq (n : ℕ) (h : n < 50) : a n = d n := by
  rw [rev, d]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.1 hk
  rw [G_eq _ _ _ (by omega)]
  rfl

theorem tail (n : ℕ) (hn : 19 ≤ n) : a (n + 16 + 2) - a (n + 16) = 65536 * (a (n + 2) - a n) := by
  have E (n : ℕ) : a (n + 2) - a n = ∑ k ∈ range (n + 3),
      ((if cell 446 (n + 2) k 0 then 1 else 0) - if k ≤ n ∧ cell 446 n k 0 then 1 else 0) * (2 : ℤ) ^ k := by
    have z : a n = ∑ k ∈ range (n + 3), if k ≤ n ∧ cell 446 n k 0 then (2 : ℤ) ^ k else 0 := by
      rw [rev]
      exact sum_subset_zero_on_sdiff (range_mono (by omega)) (by simp; omega) fun k h => by
        simp [Nat.lt_succ_iff.1 (mem_range.1 h)]
    rw [z, rev, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [E, E, show n + 16 + 3 = 16 + (n + 3) by omega, sum_range_add, sum_eq_zero, zero_add, mul_sum]
  · refine sum_congr rfl fun k _ => ?_
    rw [pow_add, Nat.cast_add, add_comm ((16 : ℕ) : ℤ), Nat.cast_ofNat]
    by_cases h : k + 11 ≤ n
    · rw [(still (n + 16) (by omega) (k + 16) 0 le_rfl (by omega) (by simp [S]) (by push_cast; omega)).1,
        (still n hn k 0 le_rfl (by omega) (by simp [S]) (by omega)).1]
      simp [show 16 + k ≤ n + 16 by omega, show k ≤ n by omega]
    · rw [add_right_comm, cone _ (by omega) _ _ (by simp; omega), cone _ (by omega) _ _ (by simp; omega)]
      simp only [show 16 + k ≤ n + 16 ↔ k ≤ n by omega]
      ring
  · intro k hk
    have := mem_range.1 hk
    rw [(still (n + 16) (by omega) k 0 le_rfl (by omega) (by simp [S]) (by push_cast; omega)).1]
    simp [show k ≤ n + 16 by omega]

theorem rec (m : ℕ) : a (m + 18) = a (m + 16) + 256 * a (m + 10) - 256 * a (m + 8) := by
  induction m using Nat.strong_induction_on with | _ m ih
  by_cases h : m < 27
  · repeat rw [a_eq _ (by omega)]
    interval_cases m <;> decide +kernel
  · obtain ⟨l, rfl⟩ : ∃ l, m = l + 16 := ⟨m - 16, by omega⟩
    have i := ih l (by omega)
    have j := tail (l + 16) (by omega)
    have k := tail (l + 8) (by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a282263.main := by
  refine ⟨?_, ?_⟩
  · intro n h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact_mod_cast rec m
  · ring_nf
    ext n
    simp only [map_add,map_sub,← map_ofNat C,coeff_mul_C,coeff_mul_X_pow',
      coeff_X_pow,coeff_X,coeff_mk,coeff_one]
    by_cases h : n < 18
    · obtain ⟨v, hv⟩ : ∃ v, v = d := ⟨d, rfl⟩
      interval_cases n <;> norm_num [a_eq, ← hv] <;> norm_cast <;> rw [hv] <;> decide +kernel
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 h)
      have := congrArg (Int.cast : ℤ → ℚ) (rec m)
      push_cast at this
      simp [this] <;> ring
