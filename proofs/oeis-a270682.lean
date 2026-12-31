import OMAStatements.S_oeis_a270682

namespace OMA.S_oeis_a270682

open PowerSeries Finset





/-- The pattern: OFF outside the diamond, ON within distance 1 of its edge, and inside that ON
exactly at odd distances. -/
def g (t d : ℕ) : Bool := decide (d ≤ t) && (decide (t ≤ d + 1) || d % 2 == 1)

theorem g_out {t d : ℕ} (h : t < d) : g t d = false := by
  simp only [g, decide_eq_false (show ¬d ≤ t by omega), Bool.false_and]

theorem g_edge {t d : ℕ} (h1 : t ≤ d + 1) (h2 : d ≤ t) : g t d = true := by
  simp only [g, decide_eq_true h2, decide_eq_true h1, Bool.true_or, Bool.true_and]

theorem g_in {t d : ℕ} (h : d + 2 ≤ t) : g t d = (d % 2 == 1) := by
  simp only [g, decide_eq_true (show d ≤ t by omega), decide_eq_false (show ¬t ≤ d + 1 by omega),
    Bool.false_or, Bool.true_and]

-- Each axis supplies an outward neighbour and one more neighbour,
-- which is also outward exactly on the perpendicular axis.
set_option maxHeartbeats 3000000 in
theorem step (R : ℕ) (hR : R = 190 ∨ R = 254) (t : ℕ) (x y : ℤ) :
    Nat.testBit R ((g t (x.natAbs + y.natAbs)).toNat +
      2 * ((g t ((x - 1).natAbs + y.natAbs)).toNat + (g t ((x + 1).natAbs + y.natAbs)).toNat +
        (g t (x.natAbs + (y - 1).natAbs)).toNat + (g t (x.natAbs + (y + 1).natAbs)).toNat)) =
      g (t + 1) (x.natAbs + y.natAbs) := by
  let f k := (g t k).toNat
  let d := x.natAbs + y.natAbs
  have pair (u v : ℤ) (e : u.natAbs + v.natAbs = d) :
      f ((u-1).natAbs + v.natAbs) + f ((u+1).natAbs + v.natAbs) =
      f (d+1) + f (if u=0 then d+1 else d-1) := by
    let k := if u=0 then d+1 else d-1
    have h : ((u-1).natAbs + v.natAbs = d+1 ∧ (u+1).natAbs + v.natAbs = k) ∨
        ((u+1).natAbs + v.natAbs = d+1 ∧ (u-1).natAbs + v.natAbs = k) := by
      unfold k; split <;> omega
    rcases h with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
    exact add_comm _ _
  rw [add_assoc (_+_) _ _,add_comm x.natAbs (y-1).natAbs,add_comm x.natAbs (y+1).natAbs,
    pair x y rfl,pair y x (add_comm _ _)]
  have e (n k) : g n k = if k ≤ n ∧ (n ≤ k+1 ∨ k%2=1) then true else false := by
    rw [Bool.eq_iff_iff]; simp [g]
  rcases hR with rfl|rfl <;> simp only [f,d,e] <;> split_ifs <;> first | rfl | omega

theorem g_zero (x y : ℤ) : decide (x = 0 ∧ y = 0) = g 0 (x.natAbs + y.natAbs) := by
  by_cases h : x = 0 ∧ y = 0
  · rw [decide_eq_true h, show x.natAbs + y.natAbs = 0 by omega]; rfl
  · rw [decide_eq_false h, g_out (by omega : 0 < x.natAbs + y.natAbs)]

/-- Stage t of Rule 190 is the pattern `g` of the distance |x| + |y|. -/
theorem state_pattern (t : ℕ) : ∀ x y, state t x y = g t (x.natAbs + y.natAbs) := by
  induction t with
  | zero => exact g_zero
  | succ t ih =>
    intro x y
    show Nat.testBit 190 _ = _
    rw [ih, ih, ih, ih, ih]
    exact step 190 (Or.inl rfl) t x y

/-- Stage t of Rule 254 is the same pattern. -/
theorem state254_pattern (t : ℕ) : ∀ x y, state254 t x y = g t (x.natAbs + y.natAbs) := by
  induction t with
  | zero => exact g_zero
  | succ t ih =>
    intro x y
    show Nat.testBit 254 _ = _
    rw [ih, ih, ih, ih, ih]
    exact step 254 (Or.inr rfl) t x y

/-- Blomberg's first conjecture: Rule 254 gives the same counts. -/
theorem rule254 (n : ℕ) : count state254 (2 ^ n - 1) = a n := by
  have e : ∀ t x y, state254 t x y = state t x y := fun t x y => by
    rw [state254_pattern, state_pattern]
  unfold a count
  simp only [e]

/-! ### Counting cells by distance -/

/-- The number of integers with absolute value i. -/
def w (i : ℕ) : ℕ := if i = 0 then 1 else 2

/-- The number of cells at distance d = |x| + |y| from the origin. -/
def c (d : ℕ) : ℕ := if d = 0 then 1 else 4 * d

theorem sum_Icc_natAbs (n : ℕ) (h : ℕ → ℕ) :
    ∑ x ∈ Icc (-(n : ℤ)) n, h x.natAbs = ∑ i ∈ range (n + 1), w i * h i := by
  induction n with
  | zero => simp [w]
  | succ n ih =>
    have e : Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Icc (-(n : ℤ)) n)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [e, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega), ih,
      sum_range_succ _ (n + 1), Int.natAbs_neg, Int.natAbs_natCast,
      show w (n + 1) = 2 by simp [w]]
    ring

theorem sum_ww (m : ℕ) : ∑ i ∈ range (m + 1), w i * w (m - i) = c m := by
  cases m with
  | zero => simp [w,c]
  | succ k =>
    rw [sum_range_succ',sum_range_succ]
    have e : ∀ i ∈ range k, w (i + 1) * w (k + 1 - (i + 1)) = 4 := by
      intro i hi
      simp at hi
      simp [w,show k-i ≠ 0 by omega]
    rw [sum_congr rfl e]
    simp [w,c]; omega

theorem shell (n : ℕ) (h : ℕ → ℕ) :
    ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
      w i * w j * (if i + j ≤ n then h (i + j) else 0) =
    ∑ d ∈ range (n + 1), c d * h d := by
  simp_rw [← sum_ww,sum_mul]
  rw [← sum_product',sum_sigma']
  simp only [mul_ite,mul_zero]
  rw [← sum_filter]
  apply sum_nbij' (fun p => ⟨p.1+p.2,p.1⟩) (fun q => (q.2,q.1-q.2)) <;> simp <;> grind

def ON (n : ℕ) : ℕ := ∑ d ∈ range (n + 1), c d * (if g n d then 1 else 0)

theorem count_eq (n : ℕ) : count state n = ON n := by
  unfold count ON
  rw [card_filter, sum_product]
  have inner : ∀ x ∈ Icc (-(n : ℤ)) n,
      (∑ y ∈ Icc (-(n : ℤ)) n, if state n x y = true then 1 else 0) =
        ∑ j ∈ range (n + 1), w j * (if g n (x.natAbs + j) then 1 else 0) := by
    intro x _
    simp only [state_pattern]
    exact sum_Icc_natAbs n (fun j => if g n (x.natAbs + j) then 1 else 0)
  rw [sum_congr rfl inner,
    sum_Icc_natAbs n (fun i => ∑ j ∈ range (n + 1), w j * (if g n (i + j) then 1 else 0)),
    ← shell n (fun d => if g n d then 1 else 0)]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  by_cases hd : i + j ≤ n
  · rw [if_pos hd]; ring
  · rw [if_neg hd, g_out (by omega : n < i + j)]; simp

/-- Two more stages at an odd stage 2m + 1 >= 3: the distance 2m turns OFF, and 2m + 2 and
2m + 3 are new and ON. -/
theorem on_shift (m : ℕ) (hm : 1 ≤ m) : ON (2 * m + 3) + 4 * (2 * m) =
    ON (2 * m + 1) + 4 * (2 * m + 2) + 4 * (2 * m + 3) := by
  unfold ON
  simp only [sum_range_succ]
  have e : ∑ d ∈ range (2 * m), c d * (if g (2 * m + 3) d then 1 else 0) =
      ∑ d ∈ range (2 * m), c d * (if g (2 * m + 1) d then 1 else 0) := by
    refine sum_congr rfl (fun d hd => ?_)
    simp only [mem_range] at hd
    rw [g_in (by omega : d + 2 ≤ 2 * m + 3), g_in (by omega : d + 2 ≤ 2 * m + 1)]
  rw [e]
  simp (disch := omega) only [g_in, g_edge]
  simp [c, show 2 * m ≠ 0 by omega, Nat.mul_mod_right, Nat.add_mod]
  omega

/-- At the odd stages 2m + 1 >= 3 the ON distances are the odd ones and 2m. -/
theorem on_odd (m : ℕ) (hm : 1 ≤ m) : ON (2 * m + 1) = (2 * m + 2) ^ 2 + 8 * m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h := on_shift m hm
    rw [ih] at h
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
    nlinarith [h]

/-- Blomberg's closed form, for n > 1. -/
theorem closed (n : ℕ) (hn : 1 < n) : (a n : ℤ) = 4 ^ n + 4 * 2 ^ n - 8 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have ht : 2 ^ (k + 2) - 1 = 2 * (2 * 2 ^ k - 1) + 1 := by rw [pow_add]; omega
  have h1 : a (k + 2) = (2 * (2 * 2 ^ k - 1) + 2) ^ 2 + 8 * (2 * 2 ^ k - 1) := by
    unfold a
    rw [count_eq, ht, on_odd _ (by omega)]
  rw [h1]
  have hc : ((2 * 2 ^ k - 1 : ℕ) : ℤ) = 2 * 2 ^ k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_pow]; norm_num
  push_cast [hc]
  have e4 : (4 : ℤ) ^ (k + 2) = (2 ^ k) ^ 2 * 16 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (k + 2) = k * 2 + 4 by ring,
      pow_add, pow_mul]
    norm_num
  rw [e4, pow_add (2 : ℤ) k 2]
  ring

theorem a_zero : a 0 = 1 := by
  unfold a
  rw [count_eq]
  decide

theorem a_one : a 1 = 5 := by
  unfold a
  rw [count_eq]
  decide

theorem recurrence (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = 7 * a (n - 1) - 14 * a (n - 2) + 8 * a (n - 3) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+5 := ⟨n-5,by omega⟩
  simp (disch:=omega) [closed]
  ring

end OMA.S_oeis_a270682
open OMA.S_oeis_a270682 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a270682.main := by
  refine ⟨rule254,closed,recurrence,?_⟩
  have v0 := a_zero
  have v1 := a_one
  have v (n N : ℕ) (e : 1 < n) (w : 4 ^ n + 4 * (2:ℤ) ^ n - 8 = N) : a n = N := by
    exact_mod_cast (closed n e).trans w
  have v2 := v 2 24 (by decide) (by decide)
  have v3 := v 3 88 (by decide) (by decide)
  have v4 := v 4 312 (by decide) (by decide)
  have h := recurrence
  clear v
  generalize a = f at *
  ring_nf
  ext (_|_|_|_|_|n) <;>
    simp [← map_ofNat C,-eq_intCast,coeff_X,coeff_X_pow,coeff_mul_X_pow',v0,v1,v2,v3,v4] <;> try norm_num
  have e := h (n+5) (by omega)
  simp [Nat.add_assoc] at e ⊢
  omega
