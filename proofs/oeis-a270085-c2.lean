import OMAStatements.S_oeis_a270085_c2

/-!
Proof for oeis-a270085-c2 (two-dimensional Rule 65). Known correction: see @pankajarm, pull request #404134 (closed).

Idea: from step 6 on the ON cells are a thin cross with a 3 x 3 centre at even steps and everything except a
thick cross at odd steps. The shape is found by a finite computation up to step 6 and then by induction; by the symmetries of
the square only the cells with 0 <= x <= y need a check. Counting column by column gives the closed forms. The partial sums follow by induction.
-/

open PowerSeries
open OMA.S_oeis_a270085_c2

namespace OMA.P_oeis_a270085_c2

/-- One step of the rule. -/
def stp (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 65 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))


/-- Thick cross. -/
def Es (m x y : ℤ) : Bool := (decide (|x| ≤ 1) || decide (|y| ≤ 1)) && decide (|x| + |y| ≤ m)
/-- Thin cross. -/
def Os (m x y : ℤ) : Bool := ((decide (x = 0) || decide (y = 0)) && decide (|x| + |y| ≤ m)) || (decide (|x| ≤ 1) && decide (|y| ≤ 1))

lemma Es_iff (m x y : ℤ) : Es m x y = true ↔ ((-1 ≤ x ∧ x ≤ 1) ∨ (-1 ≤ y ∧ y ≤ 1)) ∧
    x + y ≤ m ∧ x - y ≤ m ∧ -x + y ≤ m ∧ -x - y ≤ m := by
  simp only [Es, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, abs_le]
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases y with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega
lemma Os_iff (m x y : ℤ) : Os m x y = true ↔ ((x = 0 ∨ y = 0) ∧
    x + y ≤ m ∧ x - y ≤ m ∧ -x + y ≤ m ∧ -x - y ≤ m) ∨ ((-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1)) := by
  simp only [Os, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, abs_le]
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases y with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega
lemma Es_f (m x y : ℤ) (h : Es m x y = false) : ¬ (((-1 ≤ x ∧ x ≤ 1) ∨ (-1 ≤ y ∧ y ≤ 1)) ∧
    x + y ≤ m ∧ x - y ≤ m ∧ -x + y ≤ m ∧ -x - y ≤ m) := by rw [← Es_iff, h]; decide
lemma Os_f (m x y : ℤ) (h : Os m x y = false) : ¬ (((x = 0 ∨ y = 0) ∧
    x + y ≤ m ∧ x - y ≤ m ∧ -x + y ≤ m ∧ -x - y ≤ m) ∨ ((-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1))) := by
  rw [← Os_iff, h]; decide
lemma Es_nx (m x y : ℤ) : Es m (-x) y = Es m x y := by simp [Es]
lemma Es_ny (m x y : ℤ) : Es m x (-y) = Es m x y := by simp [Es]
lemma Es_sw (m x y : ℤ) : Es m y x = Es m x y := by simp only [Es, Bool.or_comm, add_comm]
lemma Os_nx (m x y : ℤ) : Os m (-x) y = Os m x y := by simp [Os]
lemma Os_ny (m x y : ℤ) : Os m x (-y) = Os m x y := by simp [Os]
lemma Os_sw (m x y : ℤ) : Os m y x = Os m x y := by simp only [Os, Bool.or_comm, Bool.and_comm, add_comm]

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

set_option maxHeartbeats 1600000 in
/-- From an even to an odd step. -/
lemma step_even (m : ℤ) (hm : 3 ≤ m) : ∀ x y, stp (fun x y => Os m x y) x y = (!Es (m + 1) x y) := by
  refine wedge _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact stp_nx _ (fun x y => by simp only [Os_nx])
  · exact stp_ny _ (fun x y => by simp only [Os_ny])
  · exact stp_sw _ (fun x y => by simp only [Os_sw _ x y])
  · intro x y; simp only [Es_nx]
  · intro x y; simp only [Es_ny]
  · intro x y; simp only [Es_sw _ x y]
  intro x y hx hxy
  unfold stp
  beta_reduce
  have hc : x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x := by omega
  rcases hc with rfl | rfl | rfl | hc
  · generalize e0 : Os m 0 y = b0; generalize e1 : Os m (0 - 1) y = b1; generalize e2 : Os m (0 + 1) y = b2
    generalize e3 : Os m 0 (y - 1) = b3; generalize e4 : Os m 0 (y + 1) = b4; generalize e5 : Es (m + 1) 0 y = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    first
    | decide
    | (exfalso
       first | replace e0 := Os_f _ _ _ e0 | replace e0 := (Os_iff _ _ _).1 e0
       first | replace e1 := Os_f _ _ _ e1 | replace e1 := (Os_iff _ _ _).1 e1
       first | replace e2 := Os_f _ _ _ e2 | replace e2 := (Os_iff _ _ _).1 e2
       first | replace e3 := Os_f _ _ _ e3 | replace e3 := (Os_iff _ _ _).1 e3
       first | replace e4 := Os_f _ _ _ e4 | replace e4 := (Os_iff _ _ _).1 e4
       first | replace e5 := Es_f _ _ _ e5 | replace e5 := (Es_iff _ _ _).1 e5
       omega)
  · generalize e0 : Os m 1 y = b0; generalize e1 : Os m (1 - 1) y = b1; generalize e2 : Os m (1 + 1) y = b2
    generalize e3 : Os m 1 (y - 1) = b3; generalize e4 : Os m 1 (y + 1) = b4; generalize e5 : Es (m + 1) 1 y = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    first
    | decide
    | (exfalso
       first | replace e0 := Os_f _ _ _ e0 | replace e0 := (Os_iff _ _ _).1 e0
       first | replace e1 := Os_f _ _ _ e1 | replace e1 := (Os_iff _ _ _).1 e1
       first | replace e2 := Os_f _ _ _ e2 | replace e2 := (Os_iff _ _ _).1 e2
       first | replace e3 := Os_f _ _ _ e3 | replace e3 := (Os_iff _ _ _).1 e3
       first | replace e4 := Os_f _ _ _ e4 | replace e4 := (Os_iff _ _ _).1 e4
       first | replace e5 := Es_f _ _ _ e5 | replace e5 := (Es_iff _ _ _).1 e5
       omega)
  · generalize e0 : Os m 2 y = b0; generalize e1 : Os m (2 - 1) y = b1; generalize e2 : Os m (2 + 1) y = b2
    generalize e3 : Os m 2 (y - 1) = b3; generalize e4 : Os m 2 (y + 1) = b4; generalize e5 : Es (m + 1) 2 y = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    first
    | decide
    | (exfalso
       first | replace e0 := Os_f _ _ _ e0 | replace e0 := (Os_iff _ _ _).1 e0
       first | replace e1 := Os_f _ _ _ e1 | replace e1 := (Os_iff _ _ _).1 e1
       first | replace e2 := Os_f _ _ _ e2 | replace e2 := (Os_iff _ _ _).1 e2
       first | replace e3 := Os_f _ _ _ e3 | replace e3 := (Os_iff _ _ _).1 e3
       first | replace e4 := Os_f _ _ _ e4 | replace e4 := (Os_iff _ _ _).1 e4
       first | replace e5 := Es_f _ _ _ e5 | replace e5 := (Es_iff _ _ _).1 e5
       omega)
  · generalize e0 : Os m x y = b0; generalize e1 : Os m (x - 1) y = b1; generalize e2 : Os m (x + 1) y = b2
    generalize e3 : Os m x (y - 1) = b3; generalize e4 : Os m x (y + 1) = b4; generalize e5 : Es (m + 1) x y = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    first
    | decide
    | (exfalso
       first | replace e0 := Os_f _ _ _ e0 | replace e0 := (Os_iff _ _ _).1 e0
       first | replace e1 := Os_f _ _ _ e1 | replace e1 := (Os_iff _ _ _).1 e1
       first | replace e2 := Os_f _ _ _ e2 | replace e2 := (Os_iff _ _ _).1 e2
       first | replace e3 := Os_f _ _ _ e3 | replace e3 := (Os_iff _ _ _).1 e3
       first | replace e4 := Os_f _ _ _ e4 | replace e4 := (Os_iff _ _ _).1 e4
       first | replace e5 := Es_f _ _ _ e5 | replace e5 := (Es_iff _ _ _).1 e5
       omega)

set_option maxHeartbeats 1600000 in
/-- From an odd to an even step. -/
lemma step_odd (m : ℤ) (hm : 3 ≤ m) : ∀ x y, stp (fun x y => !Es (m + 1) x y) x y = (Os (m + 1) x y) := by
  refine wedge _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact stp_nx _ (fun x y => by simp only [Es_nx])
  · exact stp_ny _ (fun x y => by simp only [Es_ny])
  · exact stp_sw _ (fun x y => by simp only [Es_sw _ x y])
  · intro x y; simp only [Os_nx]
  · intro x y; simp only [Os_ny]
  · intro x y; simp only [Os_sw _ x y]
  intro x y hx hxy
  unfold stp
  beta_reduce
  have hc : x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x := by omega
  rcases hc with rfl | rfl | rfl | hc
  · generalize e0 : Es (m + 1) 0 y = b0; generalize e1 : Es (m + 1) (0 - 1) y = b1; generalize e2 : Es (m + 1) (0 + 1) y = b2
    generalize e3 : Es (m + 1) 0 (y - 1) = b3; generalize e4 : Es (m + 1) 0 (y + 1) = b4; generalize e5 : Os (m + 1) 0 y = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    first
    | decide
    | (exfalso
       first | replace e0 := Es_f _ _ _ e0 | replace e0 := (Es_iff _ _ _).1 e0
       first | replace e1 := Es_f _ _ _ e1 | replace e1 := (Es_iff _ _ _).1 e1
       first | replace e2 := Es_f _ _ _ e2 | replace e2 := (Es_iff _ _ _).1 e2
       first | replace e3 := Es_f _ _ _ e3 | replace e3 := (Es_iff _ _ _).1 e3
       first | replace e4 := Es_f _ _ _ e4 | replace e4 := (Es_iff _ _ _).1 e4
       first | replace e5 := Os_f _ _ _ e5 | replace e5 := (Os_iff _ _ _).1 e5
       omega)
  · generalize e0 : Es (m + 1) 1 y = b0; generalize e1 : Es (m + 1) (1 - 1) y = b1; generalize e2 : Es (m + 1) (1 + 1) y = b2
    generalize e3 : Es (m + 1) 1 (y - 1) = b3; generalize e4 : Es (m + 1) 1 (y + 1) = b4; generalize e5 : Os (m + 1) 1 y = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    first
    | decide
    | (exfalso
       first | replace e0 := Es_f _ _ _ e0 | replace e0 := (Es_iff _ _ _).1 e0
       first | replace e1 := Es_f _ _ _ e1 | replace e1 := (Es_iff _ _ _).1 e1
       first | replace e2 := Es_f _ _ _ e2 | replace e2 := (Es_iff _ _ _).1 e2
       first | replace e3 := Es_f _ _ _ e3 | replace e3 := (Es_iff _ _ _).1 e3
       first | replace e4 := Es_f _ _ _ e4 | replace e4 := (Es_iff _ _ _).1 e4
       first | replace e5 := Os_f _ _ _ e5 | replace e5 := (Os_iff _ _ _).1 e5
       omega)
  · generalize e0 : Es (m + 1) 2 y = b0; generalize e1 : Es (m + 1) (2 - 1) y = b1; generalize e2 : Es (m + 1) (2 + 1) y = b2
    generalize e3 : Es (m + 1) 2 (y - 1) = b3; generalize e4 : Es (m + 1) 2 (y + 1) = b4; generalize e5 : Os (m + 1) 2 y = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    first
    | decide
    | (exfalso
       first | replace e0 := Es_f _ _ _ e0 | replace e0 := (Es_iff _ _ _).1 e0
       first | replace e1 := Es_f _ _ _ e1 | replace e1 := (Es_iff _ _ _).1 e1
       first | replace e2 := Es_f _ _ _ e2 | replace e2 := (Es_iff _ _ _).1 e2
       first | replace e3 := Es_f _ _ _ e3 | replace e3 := (Es_iff _ _ _).1 e3
       first | replace e4 := Es_f _ _ _ e4 | replace e4 := (Es_iff _ _ _).1 e4
       first | replace e5 := Os_f _ _ _ e5 | replace e5 := (Os_iff _ _ _).1 e5
       omega)
  · generalize e0 : Es (m + 1) x y = b0; generalize e1 : Es (m + 1) (x - 1) y = b1; generalize e2 : Es (m + 1) (x + 1) y = b2
    generalize e3 : Es (m + 1) x (y - 1) = b3; generalize e4 : Es (m + 1) x (y + 1) = b4; generalize e5 : Os (m + 1) x y = b5
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;>
    first
    | decide
    | (exfalso
       first | replace e0 := Es_f _ _ _ e0 | replace e0 := (Es_iff _ _ _).1 e0
       first | replace e1 := Es_f _ _ _ e1 | replace e1 := (Es_iff _ _ _).1 e1
       first | replace e2 := Es_f _ _ _ e2 | replace e2 := (Es_iff _ _ _).1 e2
       first | replace e3 := Es_f _ _ _ e3 | replace e3 := (Es_iff _ _ _).1 e3
       first | replace e4 := Es_f _ _ _ e4 | replace e4 := (Es_iff _ _ _).1 e4
       first | replace e5 := Os_f _ _ _ e5 | replace e5 := (Os_iff _ _ _).1 e5
       omega)

/-- A sum over -(K+m)..K+m of a function that vanishes outside -K..K. -/
lemma shrink (f : ℤ → ℤ) (K m : ℕ) (h : ∀ x : ℤ, x < -K ∨ K < x → f x = 0) :
    ∑ i ∈ Finset.range (2 * (K + m) + 1), f ((i : ℤ) - ((K + m : ℕ) : ℤ)) =
      ∑ i ∈ Finset.range (2 * K + 1), f ((i : ℤ) - K) := by
  rw [show 2 * (K + m) + 1 = m + (2 * K + 1) + m by ring, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_eq_zero, Finset.sum_eq_zero (s := Finset.range m)]
  · rw [zero_add, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; push_cast; ring
  · intro i _
    exact h _ (Or.inr (by push_cast; omega))
  · intro i hi
    have := Finset.mem_range.mp hi
    exact h _ (Or.inl (by push_cast; omega))

lemma S_abs (n k : ℕ) (h : k ≤ n) :
    ∑ i ∈ Finset.range (2 * n + 1), (if -(k : ℤ) ≤ (i : ℤ) - n ∧ (i : ℤ) - n ≤ k then (1 : ℤ) else 0) = 2 * k + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
  rw [shrink (fun x => if -(k : ℤ) ≤ x ∧ x ≤ k then (1 : ℤ) else 0) k m (fun x hx => if_neg (by omega)),
    Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun i hi => ?_)]
  · simp
  · have := Finset.mem_range.mp hi
    exact if_pos (by omega)

lemma S_one (n : ℕ) (c : ℤ) (h1 : -(n : ℤ) ≤ c) (h2 : c ≤ n) :
    ∑ i ∈ Finset.range (2 * n + 1), (if (i : ℤ) - n = c then (1 : ℤ) else 0) = 1 := by
  rw [Finset.sum_eq_single_of_mem (c + n).toNat (Finset.mem_range.mpr (by omega)) (fun b _ hb => if_neg (by omega))]
  exact if_pos (by omega)

lemma toNat_eq (b : Bool) (p : Prop) [Decidable p] (h : b = true ↔ p) : ((b.toNat : ℕ) : ℤ) = if p then 1 else 0 := by
  by_cases hp : p
  · rw [h.2 hp, if_pos hp]; rfl
  · have : b = false := by cases b with
      | false => rfl
      | true => exact absurd (h.1 rfl) hp
    rw [this, if_neg hp]; rfl

/-- One column of the thick cross. -/
lemma colE (n m : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) (x : ℤ) :
    ∑ j ∈ Finset.range (2 * n + 1), ((Es m x ((j : ℤ) - n)).toNat : ℤ) =
      3 * (if -((m - 1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((m - 1 : ℕ) : ℤ) then 1 else 0) + (if x = m then 1 else 0) +
      (if x = -m then 1 else 0) + (2 * m - 2) * (if x = 0 then 1 else 0) +
      (2 * m - 4) * ((if x = 1 then 1 else 0) + (if x = -1 then 1 else 0)) := by
  have hc : ((m - 1 : ℕ) : ℤ) = m - 1 := by omega
  have e : ∀ k : ℕ, k ≤ n → (∀ y : ℤ, Es m x y = true ↔ (-(k : ℤ) ≤ y ∧ y ≤ k)) →
      ∑ j ∈ Finset.range (2 * n + 1), ((Es m x ((j : ℤ) - n)).toNat : ℤ) = 2 * k + 1 := by
    intro k hk h
    rw [← S_abs n k hk]
    exact Finset.sum_congr rfl fun j _ => toNat_eq _ _ (h _)
  rw [hc]
  by_cases h0 : x = 0
  · subst h0
    rw [e m hn (fun y => by rw [Es_iff]; omega), if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
      if_neg (by omega), if_neg (by omega)]
    ring
  by_cases h1 : x = 1
  · subst h1
    rw [e (m - 1) (by omega) (fun y => by rw [Es_iff]; omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos rfl, if_neg (by omega), hc]
    ring
  by_cases h2 : x = -1
  · subst h2
    rw [e (m - 1) (by omega) (fun y => by rw [Es_iff]; omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos rfl, hc]
    ring
  by_cases h3 : x = m
  · rw [e 0 (by omega) (fun y => by rw [Es_iff]; omega), if_neg (by omega), if_pos h3, if_neg (by omega),
      if_neg h0, if_neg h1, if_neg h2]
    norm_num
  by_cases h4 : x = -m
  · rw [e 0 (by omega) (fun y => by rw [Es_iff]; omega), if_neg (by omega), if_neg h3, if_pos h4,
      if_neg h0, if_neg h1, if_neg h2]
    norm_num
  by_cases h5 : -((m : ℤ) - 1) ≤ x ∧ x ≤ (m : ℤ) - 1
  · rw [e 1 (by omega) (fun y => by rw [Es_iff]; omega), if_pos h5, if_neg h3, if_neg h4, if_neg h0, if_neg h1, if_neg h2]
    norm_num
  · rw [Finset.sum_eq_zero, if_neg h5, if_neg h3, if_neg h4, if_neg h0, if_neg h1, if_neg h2]
    · norm_num
    · intro j _
      rw [toNat_eq _ _ (Es_iff _ _ _), if_neg (by omega)]

/-- One column of the thin cross. -/
lemma colO (n m : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (x : ℤ) :
    ∑ j ∈ Finset.range (2 * n + 1), ((Os m x ((j : ℤ) - n)).toNat : ℤ) =
      (if -(m : ℤ) ≤ x ∧ x ≤ m then 1 else 0) + 2 * (if -((1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((1 : ℕ) : ℤ) then 1 else 0) +
      (2 * m - 2) * (if x = 0 then 1 else 0) := by
  have e : ∀ k : ℕ, k ≤ n → (∀ y : ℤ, Os m x y = true ↔ (-(k : ℤ) ≤ y ∧ y ≤ k)) →
      ∑ j ∈ Finset.range (2 * n + 1), ((Os m x ((j : ℤ) - n)).toNat : ℤ) = 2 * k + 1 := by
    intro k hk h
    rw [← S_abs n k hk]
    exact Finset.sum_congr rfl fun j _ => toNat_eq _ _ (h _)
  by_cases h0 : x = 0
  · subst h0
    rw [e m hn (fun y => by rw [Os_iff]; omega), if_pos (by omega), if_pos (by omega), if_pos rfl]
    ring
  by_cases h1 : x = 1 ∨ x = -1
  · rw [e 1 (by omega) (fun y => by rw [Os_iff]; omega), if_pos (by omega), if_pos (by omega), if_neg h0]
    norm_num
  by_cases h2 : -(m : ℤ) ≤ x ∧ x ≤ m
  · rw [e 0 (by omega) (fun y => by rw [Os_iff]; omega), if_pos h2, if_neg (by omega), if_neg h0]
    norm_num
  · rw [Finset.sum_eq_zero, if_neg h2, if_neg (by omega), if_neg h0]
    · norm_num
    · intro j _
      rw [toNat_eq _ _ (Os_iff _ _ _), if_neg (by omega)]

lemma cntE (n m : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
      ((Es m ((i : ℤ) - n) ((j : ℤ) - n)).toNat : ℤ) = 12 * m - 11 := by
  simp only [colE n m hm hn, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [S_abs n (m - 1) (by omega), S_one n m (by omega) (by omega), S_one n (-m) (by omega) (by omega),
    S_one n 0 (by omega) (by omega), S_one n 1 (by omega) (by omega), S_one n (-1) (by omega) (by omega)]
  have hc : ((m - 1 : ℕ) : ℤ) = m - 1 := by omega
  rw [hc]; ring

lemma cntO (n m : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) :
    ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
      ((Os m ((i : ℤ) - n) ((j : ℤ) - n)).toNat : ℤ) = 4 * m + 5 := by
  simp only [colO n m hm hn, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [S_abs n m hn, S_abs n 1 (by omega), S_one n 0 (by omega) (by omega)]
  push_cast; ring

/-- The number of ON cells of a complement. -/
lemma cntN (n : ℕ) (s : ℤ → ℤ → Bool) :
    ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1), ((!s ((i : ℤ) - n) ((j : ℤ) - n)).toNat : ℤ) =
      (2 * n + 1) ^ 2 - ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
        ((s ((i : ℤ) - n) ((j : ℤ) - n)).toNat : ℤ) := by
  have h : ∀ b : Bool, (((!b).toNat : ℕ) : ℤ) = 1 - ((b.toNat : ℕ) : ℤ) := by decide
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast; ring

/-- A background with finitely many exceptions. -/
def xl (b : Bool) (L : List (ℤ × ℤ)) (x y : ℤ) : Bool := if (x, y) ∈ L then !b else b

lemma xl_far (b : Bool) (L : List (ℤ × ℤ)) (K : ℤ) (hL : ∀ p ∈ L, -K < p.1 ∧ p.1 < K ∧ -K < p.2 ∧ p.2 < K) (x y : ℤ)
    (h : K ≤ x ∨ x ≤ -K ∨ K ≤ y ∨ y ≤ -K) : xl b L x y = b := by
  unfold xl
  rw [if_neg]
  intro hm
  have := hL _ hm
  simp only at this
  omega

lemma lstep (b b' : Bool) (L L' : List (ℤ × ℤ)) (K : ℤ) (hL : ∀ p ∈ L, -K < p.1 ∧ p.1 < K ∧ -K < p.2 ∧ p.2 < K)
    (hL' : ∀ p ∈ L', -K < p.1 ∧ p.1 < K ∧ -K < p.2 ∧ p.2 < K) (hb : stp (fun _ _ => b) 0 0 = b')
    (hin : ∀ x ∈ Finset.Icc (-K) K, ∀ y ∈ Finset.Icc (-K) K, stp (xl b L) x y = xl b' L' x y) :
    stp (xl b L) = xl b' L' := by
  funext x y
  by_cases h : K < x ∨ x < -K ∨ K < y ∨ y < -K
  · rw [xl_far b' L' K hL' x y (by omega), ← hb]
    unfold stp
    rw [xl_far b L K hL _ _ (by omega), xl_far b L K hL _ _ (by omega), xl_far b L K hL _ _ (by omega),
      xl_far b L K hL _ _ (by omega), xl_far b L K hL _ _ (by omega)]
  · exact hin x (Finset.mem_Icc.mpr (by omega)) y (Finset.mem_Icc.mpr (by omega))

lemma st_succ (n : ℕ) : cell 65 (n + 1) = stp (cell 65 n) := by
  funext x y
  unfold stp
  rw [cell]
  congr 1
  ring

def L0 : List (ℤ × ℤ) := [(0, 0)]
def L1 : List (ℤ × ℤ) := [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)]
def L2 : List (ℤ × ℤ) := [(-1, 0), (0, -1), (0, 0), (0, 1), (1, 0)]
def L3 : List (ℤ × ℤ) := [(-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (2, 
  0)]
def L4 : List (ℤ × ℤ) := [(-2, 0), (-1, 0), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (1, 0), (2, 0)]
def L5 : List (ℤ × ℤ) := [(-3, 0), (-2, -1), (-2, 0), (-2, 1), (-1, -2), (-1, -1), (-1, 0), (-1, 1), (-1, 2), (0, -3), (0, -2), (0, -1), 
  (0, 0), (0, 1), (0, 2), (0, 3), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0), (2, 1), (3, 0)]
def L6 : List (ℤ × ℤ) := [(-3, 0), (-2, 0), (-1, -1), (-1, 0), (-1, 1), (0, -3), (0, -2), (0, -1), (0, 0), (0, 1), (0, 2), (0, 3), (1, 
  -1), (1, 0), (1, 1), (2, 0), (3, 0)]

lemma s0 : cell 65 0 = xl false L0 := by
  funext x y
  simp only [cell, xl, L0, List.mem_singleton, Prod.mk.injEq, Bool.not_false]
  by_cases h : x = 0 ∧ y = 0 <;> simp [h]
lemma s1 : cell 65 1 = xl true L1 := by
  rw [st_succ, s0]
  exact lstep _ _ _ _ 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s2 : cell 65 2 = xl false L2 := by
  rw [st_succ, s1]
  exact lstep _ _ _ _ 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s3 : cell 65 3 = xl true L3 := by
  rw [st_succ, s2]
  exact lstep _ _ _ _ 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s4 : cell 65 4 = xl false L4 := by
  rw [st_succ, s3]
  exact lstep _ _ _ _ 3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s5 : cell 65 5 = xl true L5 := by
  rw [st_succ, s4]
  exact lstep _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s6 : cell 65 6 = xl false L6 := by
  rw [st_succ, s5]
  exact lstep _ _ _ _ 4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s6' : cell 65 6 = fun x y => Os 3 x y := by
  rw [s6]
  funext x y
  by_cases h : 4 ≤ x ∨ x ≤ -4 ∨ 4 ≤ y ∨ y ≤ -4
  · rw [xl_far _ _ 4 (by decide +kernel) x y h]
    cases e : Os 3 x y
    · rfl
    · have := (Os_iff _ _ _).1 e
      omega
  · have q : ∀ x ∈ Finset.Icc (-4 : ℤ) 4, ∀ y ∈ Finset.Icc (-4 : ℤ) 4, xl false L6 x y = Os 3 x y := by decide +kernel
    exact q x (Finset.mem_Icc.mpr (by omega)) y (Finset.mem_Icc.mpr (by omega))

lemma st_odd_of (k : ℕ) (h : cell 65 (2 * k + 6) = fun x y => Os ((k : ℤ) + 3) x y) :
    cell 65 (2 * k + 7) = fun x y => !Es ((k : ℤ) + 3 + 1) x y := by
  rw [show 2 * k + 7 = 2 * k + 6 + 1 by ring, st_succ, h]
  funext x y
  exact step_even _ (by omega) x y

lemma st_even (k : ℕ) : cell 65 (2 * k + 6) = fun x y => Os ((k : ℤ) + 3) x y := by
  induction k with
  | zero => simpa using s6'
  | succ k ih =>
    rw [show 2 * (k + 1) + 6 = 2 * k + 7 + 1 by ring, st_succ, st_odd_of k ih]
    funext x y
    rw [step_odd _ (by omega) x y]
    push_cast
    rfl

lemma st_odd (k : ℕ) : cell 65 (2 * k + 7) = fun x y => !Es ((k : ℤ) + 3 + 1) x y := st_odd_of k (st_even k)

/-- The number of ON cells in the square at step n. -/
def cnt (n : ℕ) : ℤ := ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
  ((cell 65 n ((i : ℤ) - n) ((j : ℤ) - n)).toNat : ℤ)

lemma cE (k : ℕ) : cnt (2 * k + 6) = (4) * (k : ℤ) + (17) := by
  unfold cnt
  rw [st_even]
  have h := cntO (2 * k + 6) (k + 3) (by omega) (by omega)
  rw [show (((k + 3 : ℕ)) : ℤ) = (k : ℤ) + 3 by push_cast; ring] at h
  rw [h]; ring

lemma cO (k : ℕ) : cnt (2 * k + 7) = (16) * (k : ℤ) ^ 2 + (108) * (k : ℤ) + (188) := by
  unfold cnt
  rw [st_odd]
  have h := cntE (2 * k + 7) (k + 4) (by omega) (by omega)
  rw [show ((k + 4 : ℕ) : ℤ) = (k : ℤ) + 3 + 1 by push_cast; ring] at h
  rw [cntN (2 * k + 7) (fun x y => Es ((k : ℤ) + 3 + 1) x y), h]
  push_cast; ring

lemma c0 : cnt 0 = 1 := by
  unfold cnt
  rw [s0]
  decide +kernel
lemma c1 : cnt 1 = 4 := by
  unfold cnt
  rw [s1]
  decide +kernel
lemma c2 : cnt 2 = 5 := by
  unfold cnt
  rw [s2]
  decide +kernel
lemma c3 : cnt 3 = 36 := by
  unfold cnt
  rw [s3]
  decide +kernel
lemma c4 : cnt 4 = 9 := by
  unfold cnt
  rw [s4]
  decide +kernel
lemma c5 : cnt 5 = 96 := by
  unfold cnt
  rw [s5]
  decide +kernel

lemma cnt_eq (n : ℕ) : (onCount 65 n : ℤ) = cnt n := by
  unfold onCount cnt
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases cell 65 n ((i : ℤ) - n) ((j : ℤ) - n) <;> rfl

lemma a_def (n : ℕ) : a (n + 1) = a n + cnt (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ, cnt_eq]
lemma a_zero : a 0 = 1 := by
  unfold a
  rw [Finset.sum_range_one, cnt_eq, c0]

lemma a0 : a 0 = 1 := a_zero
lemma a1 : a 1 = 5 := by rw [a_def, a0, c1]; norm_num
lemma a2 : a 2 = 10 := by rw [a_def, a1, c2]; norm_num
lemma a3 : a 3 = 46 := by rw [a_def, a2, c3]; norm_num
lemma a4 : a 4 = 55 := by rw [a_def, a3, c4]; norm_num
lemma a5 : a 5 = 151 := by rw [a_def, a4, c5]; norm_num

lemma aO (k : ℕ) : 3 * a (2 * k + 5) = (16) * (k : ℤ) ^ 3 + (144) * (k : ℤ) ^ 2 + (455) * (k : ℤ) + (453) := by
  induction k with
  | zero => rw [show 2 * 0 + 5 = 5 by rfl, a5]; norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 5 = (2 * k + 5 + 1) + 1 by ring, a_def, a_def, show 2 * k + 5 + 1 = 2 * k + 6 by ring,
      show 2 * k + 6 + 1 = 2 * k + 7 by ring, cE, cO, mul_add, mul_add, ih]
    push_cast; ring

lemma aE (k : ℕ) : 3 * a (2 * k + 6) = (16) * (k : ℤ) ^ 3 + (144) * (k : ℤ) ^ 2 + (467) * (k : ℤ) + (504) := by
  rw [show 2 * k + 6 = 2 * k + 5 + 1 by ring, a_def, mul_add, aO, show 2 * k + 5 + 1 = 2 * k + 6 by ring, cE]; ring

lemma aEx4 (k : ℕ) : 3 * a (2 * k + 4) = (16) * (k : ℤ) ^ 3 + (96) * (k : ℤ) ^ 2 + (227) * (k : ℤ) + (165) := by
  rcases k with _ | k
  · rw [show 2 * 0 + 4 = 4 by rfl, a4]; norm_num
  · rw [show 2 * (k + 1) + 4 = 2 * k + 6 by ring, aE]; push_cast; ring

lemma a6 : a 6 = 168 := by
  have h : 3 * a 6 = _ := aEx4 1
  norm_num at h
  linarith
lemma a7 : a 7 = 356 := by
  have h : 3 * a 7 = _ := aO 1
  norm_num at h
  linarith
lemma a8 : a 8 = 377 := by
  have h : 3 * a 8 = _ := aEx4 2
  norm_num at h
  linarith
lemma a9 : a 9 = 689 := by
  have h : 3 * a 9 = _ := aO 2
  norm_num at h
  linarith
lemma a10 : a 10 = 714 := by
  have h : 3 * a 10 = _ := aEx4 3
  norm_num at h
  linarith
lemma rec_shift (t : ℕ) : a (t + 11) = a (t + 10) + 3 * a (t + 9) - 3 * a (t + 8) - 3 * a (t + 7) + 3 * a (t + 6) + a (t + 5) - a (t + 4) := by
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · have h0 := aO (k + 3)
    rw [show 2 * (k + 3) + 5 = 2 * k + 11 by ring] at h0
    have h1 := aEx4 (k + 3)
    rw [show 2 * (k + 3) + 4 = 2 * k + 10 by ring] at h1
    have h2 := aO (k + 2)
    rw [show 2 * (k + 2) + 5 = 2 * k + 9 by ring] at h2
    have h3 := aEx4 (k + 2)
    rw [show 2 * (k + 2) + 4 = 2 * k + 8 by ring] at h3
    have h4 := aO (k + 1)
    rw [show 2 * (k + 1) + 5 = 2 * k + 7 by ring] at h4
    have h5 := aEx4 (k + 1)
    rw [show 2 * (k + 1) + 4 = 2 * k + 6 by ring] at h5
    have h6 := aO (k + 0)
    rw [show 2 * (k + 0) + 5 = 2 * k + 5 by ring] at h6
    have h7 := aEx4 (k + 0)
    rw [show 2 * (k + 0) + 4 = 2 * k + 4 by ring] at h7
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    linarith
  · have h0 := aEx4 (k + 4)
    rw [show 2 * (k + 4) + 4 = 2 * k + 1 + 11 by ring] at h0
    have h1 := aO (k + 3)
    rw [show 2 * (k + 3) + 5 = 2 * k + 1 + 10 by ring] at h1
    have h2 := aEx4 (k + 3)
    rw [show 2 * (k + 3) + 4 = 2 * k + 1 + 9 by ring] at h2
    have h3 := aO (k + 2)
    rw [show 2 * (k + 2) + 5 = 2 * k + 1 + 8 by ring] at h3
    have h4 := aEx4 (k + 2)
    rw [show 2 * (k + 2) + 4 = 2 * k + 1 + 7 by ring] at h4
    have h5 := aO (k + 1)
    rw [show 2 * (k + 1) + 5 = 2 * k + 1 + 6 by ring] at h5
    have h6 := aEx4 (k + 1)
    rw [show 2 * (k + 1) + 4 = 2 * k + 1 + 5 by ring] at h6
    have h7 := aO (k + 0)
    rw [show 2 * (k + 0) + 5 = 2 * k + 1 + 4 by ring] at h7
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    linarith

lemma gf_expand (f : ℤ⟦X⟧) : f * ((1 - X)^4 * (1 + X)^3) = f - C (1 : ℤ) * (f * X) - C (3 : ℤ) * (f * X ^ 2) + C (3 : ℤ) * (f * X ^ 3) + C (3 : ℤ) * (f * X ^ 4) - C (3 : ℤ) * (f * X ^ 5) - C (1 : ℤ) * (f * X ^ 6) + C (1 : ℤ) * (f * X ^ 7) := by
  have h3 : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
  simp only [h3, map_one]; ring

lemma num_eq : (1 + 4 * X + 2 * X ^ 2 + 24 * X ^ 3 - 3 * X ^ 4 + 4 * X ^ 6 + 4 * X ^ 7 - 8 * X ^ 8 + 4 * X ^ 10 : ℤ⟦X⟧) = C (1 : ℤ) + C (4 : ℤ) * X + C (2 : ℤ) * X ^ 2 + C (24 : ℤ) * X ^ 3 - C (3 : ℤ) * X ^ 4 + C (4 : ℤ) * X ^ 6 + C (4 : ℤ) * X ^ 7 - C (8 : ℤ) * X ^ 8 + C (4 : ℤ) * X ^ 10 := by
  simp only [map_ofNat, map_one, one_mul]

theorem result :
    (∀ n : ℕ, 3 < n → (a n : ℚ) = 1 / 4 * (-45 + (-1) ^ n) + (35 * n) / 6 - (-1 + (-1) ^ n) * n ^ 2 + (2 * n ^ 3) / 3) ∧
    (∀ n : ℕ, 3 < n → n % 2 = 0 → (a n : ℚ) = (4 * n ^ 3 + 35 * n - 66) / 6) ∧
    (∀ n : ℕ, 3 < n → n % 2 = 1 → (a n : ℚ) = (4 * n ^ 3 + 12 * n ^ 2 + 35 * n - 69) / 6) ∧
    (∀ n : ℕ, 10 < n → a n = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) + a (n - 6) - a (n - 7)) ∧
    (PowerSeries.mk a * ((1 - X)^4 * (1 + X)^3) = 1 + 4 * X + 2 * X ^ 2 + 24 * X ^ 3 - 3 * X ^ 4 + 4 * X ^ 6 + 4 * X ^ 7 - 8 * X ^ 8 + 4 * X ^ 10) := by
  refine ⟨fun n hn => ?_, fun n hn h2 => ?_, fun n hn h2 => ?_, fun n hn => ?_, ?_⟩
  · have hc : (∃ k, n = 2 * k + 5) ∨ (∃ k, n = 2 * k + 4) := by
      rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
      · by_cases h6 : 2 ≤ q
        · exact Or.inr (⟨q - 2, by omega⟩)
        · omega
      · by_cases h6 : 2 ≤ q
        · exact Or.inl ⟨q - 2, by omega⟩
        · omega
    rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hp : (-1 : ℚ) ^ (2 * k + 5) = -1 := by rw [pow_add, pow_mul]; norm_num
      have h := congrArg (Int.cast : ℤ → ℚ) (aO k)
      push_cast at h ⊢
      rw [hp]
      linarith
    · have hp : (-1 : ℚ) ^ (2 * k + 4) = 1 := by rw [pow_add, pow_mul]; norm_num
      have h := congrArg (Int.cast : ℤ → ℚ) (aEx4 k)
      push_cast at h ⊢
      rw [hp]
      linarith
  · have hc : (∃ k, n = 2 * k + 5) ∨ (∃ k, n = 2 * k + 4) := by
      rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
      · by_cases h6 : 2 ≤ q
        · exact Or.inr (⟨q - 2, by omega⟩)
        · omega
      · by_cases h6 : 2 ≤ q
        · exact Or.inl ⟨q - 2, by omega⟩
        · omega
    rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · omega
    · have h := congrArg (Int.cast : ℤ → ℚ) (aEx4 k)
      push_cast at h ⊢
      linarith
  · have hc : (∃ k, n = 2 * k + 5) ∨ (∃ k, n = 2 * k + 4) := by
      rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
      · by_cases h6 : 2 ≤ q
        · exact Or.inr (⟨q - 2, by omega⟩)
        · omega
      · by_cases h6 : 2 ≤ q
        · exact Or.inl ⟨q - 2, by omega⟩
        · omega
    rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h := congrArg (Int.cast : ℤ → ℚ) (aO k)
      push_cast at h ⊢
      linarith
    · omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 11 := ⟨n - 11, by omega⟩
    have h := rec_shift t
    simp only [show t + 11 - 1 = t + 10 by omega, show t + 11 - 2 = t + 9 by omega, show t + 11 - 3 = t + 8 by omega, show t + 11 - 4 = t + 7 by omega, show t + 11 - 5 = t + 6 by omega, show t + 11 - 6 = t + 5 by omega, show t + 11 - 7 = t + 4 by omega]
    linarith
  · rw [gf_expand, num_eq]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_mk]
    simp only [coeff_mul_X_pow', coeff_mk]
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | t
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3, a4]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3, a4, a5]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3, a4, a5, a6]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3, a4, a5, a6, a7]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a1, a2, a3, a4, a5, a6, a7, a8]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a2, a3, a4, a5, a6, a7, a8, a9]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a3, a4, a5, a6, a7, a8, a9, a10]
    · have h := rec_shift t
      rw [coeff_succ_mul_X, coeff_mk]
      simp only [if_pos (show 2 ≤ t + 11 by omega), show t + 11 - 2 = t + 9 by omega, if_pos (show 3 ≤ t + 11 by omega), show t + 11 - 3 = t + 8 by omega, if_pos (show 4 ≤ t + 11 by omega), show t + 11 - 4 = t + 7 by omega, if_pos (show 5 ≤ t + 11 by omega), show t + 11 - 5 = t + 6 by omega, if_pos (show 6 ≤ t + 11 by omega), show t + 11 - 6 = t + 5 by omega, if_pos (show 7 ≤ t + 11 by omega), show t + 11 - 7 = t + 4 by omega, show t + 11 - 1 = t + 10 by omega]
      simp
      linarith

theorem resultQ :
    (∀ n : ℕ, 3 < n → (a n : ℚ) = 1 / 4 * (-45 + (-1) ^ n) + (35 * n) / 6 - (-1 + (-1) ^ n) * n ^ 2 + (2 * n ^ 3) / 3) ∧
    (∀ n : ℕ, 3 < n → Even n → (a n : ℚ) = (4 * n ^ 3 + 35 * n - 66) / 6) ∧
    (∀ n : ℕ, 3 < n → Odd n → (a n : ℚ) = (4 * n ^ 3 + 12 * n ^ 2 + 35 * n - 69) / 6) ∧
    (∀ n : ℕ, 10 < n → (a n : ℚ) = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) + a (n - 6) - a (n - 7)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X)^4 * (1 + X)^3 : PowerSeries ℚ) = 1 + 4 * X + 2 * X ^ 2 + 24 * X ^ 3 - 3 * X ^ 4 + 4 * X ^ 6 + 4 * X ^ 7 - 8 * X ^ 8 + 4 * X ^ 10) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := result
  refine ⟨h1, fun n hn h => h2 n hn (Nat.even_iff.mp h), fun n hn h => h3 n hn (Nat.odd_iff.mp h),
    fun n hn => by exact_mod_cast h4 n hn, ?_⟩
  have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) h5
  have e : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk a) = PowerSeries.mk (fun n => (a n : ℚ)) := by
    ext n; simp
  have k2 : PowerSeries.map (Int.castRingHom ℚ) (2 : ℤ⟦X⟧) = 2 := map_ofNat _ 2
  have k3 : PowerSeries.map (Int.castRingHom ℚ) (3 : ℤ⟦X⟧) = 3 := map_ofNat _ 3
  have k4 : PowerSeries.map (Int.castRingHom ℚ) (4 : ℤ⟦X⟧) = 4 := map_ofNat _ 4
  have k8 : PowerSeries.map (Int.castRingHom ℚ) (8 : ℤ⟦X⟧) = 8 := map_ofNat _ 8
  have k24 : PowerSeries.map (Int.castRingHom ℚ) (24 : ℤ⟦X⟧) = 24 := map_ofNat _ 24
  rw [map_mul, e] at h
  simp only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.map_X, k2, k3, k4, k8, k24] at h
  exact h

end OMA.P_oeis_a270085_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a270085_c2.main :=
  OMA.P_oeis_a270085_c2.resultQ
