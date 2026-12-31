import OMAStatements.S_oeis_a207702


/-!
A207702: 0/1 arrays with n rows and 7 columns avoiding two patterns along the rows and two down the columns.
The allowed rows are listed as numbers (L), and the arrays are built row by row: the number of ways to go on only
depends on the last two rows (G, count). That count is linear in the previous one, so the recurrence only needs
one finite check, over all pairs of last rows (rec); the claimed one and the generating function follow from it.

Adapted from the row codes proof in this repository. The two dummy rows remove the need for special initial transitions. Apache License 2.0.
-/

open OMA.S_oeis_a207702 PowerSeries Finset

/-- A row m, read in binary, followed by the positions of its zeros. -/
def code (m : ℕ) : ℕ := m + 2 ^ 7 * (2 ^ 7 - 1 - m)

/-- The codes of the rows without horizontal pattern. -/
def L : List ℕ := [13081, 12827, 12700, 12573, 12446, 12319, 9779, 9398, 9271, 9017, 8763, 8636, 8509, 8382, 8255, 6604, 6477, 6350, 6223, 4953, 4699, 4572, 4445, 4318, 4191, 3302, 3175, 2540, 2413, 2286, 2159, 1651, 1270, 1143, 889, 635, 508, 381, 254, 127]

/-- No vertical pattern in three rows, given by their codes; the code 0 stands for a row outside the array. -/
def ok (p q r : ℕ) : Prop := (p >>> 7) &&& (q >>> 7) &&& r &&& 127 = 0 ∧ p &&& q &&& (r >>> 7) &&& 127 = 0

instance (p q r : ℕ) : Decidable (ok p q r) := by
  unfold ok
  infer_instance

/-- The number of ways to add n rows below the rows p and q. -/
noncomputable def G (n : ℕ) : ℕ → ℕ → ℕ :=
  n.rec (fun _ _ => 1) fun _ f p q => (L.filter fun r => ok p q r).foldr (fun r s => f q r+s) 0

lemma rowStep (n p q : ℕ) : G (n+1) p q = (L.map fun r => (if ok p q r then 1 else 0)*G n q r).sum := by
  change (L.filter fun r => ok p q r).foldr (fun r s => G n q r+s) 0 = _
  generalize L = l
  induction l with
  | nil => rfl
  | cons r rs ih => by_cases h : ok p q r <;> simp [List.filter_cons,h,ih]

/-- The number whose binary digits are the row x. -/
def m (x : Fin 7 → Fin 2) : ℕ := Nat.ofBits fun j => x j = 1

def H (m : ℕ) : Prop := ∀ j < 5, (m.testBit j, m.testBit (j + 1), m.testBit (j + 2)) ≠ (false, false, false) ∧ (m.testBit j, m.testBit (j + 1), m.testBit (j + 2)) ≠ (false, true, false)

instance (m : ℕ) : Decidable (H m) := by
  unfold H
  infer_instance

theorem m_lt (x : Fin 7 → Fin 2) : m x < 2 ^ 7 := Nat.ofBits_lt_two_pow _

theorem bits : ∀ m < 2 ^ 7, ∀ j < 7, (code m).testBit j = m.testBit j ∧ (code m).testBit (7 + j) = !m.testBit j := by decide +kernel

theorem sum_row (g : ℕ → ℕ) : ∑ x : Fin 7 → Fin 2, (if H (m x) then g (code (m x)) else 0) = (L.map g).sum := by
  rw [← sum_filter, ← List.sum_toFinset g (by decide)]
  refine sum_bij' (fun x _ => code (m x)) (fun u _ j => if u.testBit j then 1 else 0) ?_ ?_ ?_ ?_ fun _ _ => rfl
  all_goals simp only [mem_filter,mem_univ,true_and,List.mem_toFinset]; decide +kernel

/-- The codes of p, q and the rows of x. -/
def s {n : ℕ} (p q : ℕ) (x : Fin n → Fin 7 → Fin 2) : ℕ → ℕ
  | 0 => p
  | 1 => q
  | i + 2 => if h : i < n then code (m (x ⟨i, h⟩)) else 0

abbrev V {n : ℕ} (p q : ℕ) (x : Fin n → Fin 7 → Fin 2) :=
  (∀ i, H (m (x i))) ∧ ∀ i < n, ok (s p q x i) (s p q x (i+1)) (s p q x (i+2))

theorem count (n p q : ℕ) : ((univ : Finset (Fin n → Fin 7 → Fin 2)).filter (V p q)).card = G n p q := by
  induction n generalizing p q with
  | zero => simp [V,G]
  | succ n ih =>
    rw [rowStep]
    rw [← sum_row, card_filter, ← (Fin.consEquiv fun _ => Fin 7 → Fin 2).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    have t (y : Fin n → Fin 7 → Fin 2) (i : ℕ) : s p q (Fin.cons r y : Fin (n + 1) → Fin 7 → Fin 2) (i + 1) = s q (code (m r)) y i := by
      rcases i with _ | _ | i
      · rfl
      · rfl
      · by_cases h : i < n
        · simp only [s, h, Nat.add_lt_add_right h 1, dif_pos]; rfl
        · simp only [s, h, show ¬ i + 1 < n + 1 by omega, dif_neg, not_false_eq_true]
    rw [← ih, card_filter]
    have u (y : Fin n → Fin 7 → Fin 2) :
        V p q (Fin.cons r y : Fin (n+1) → Fin 7 → Fin 2) ↔ (H (m r) ∧ ok p q (code (m r))) ∧ V q (code (m r)) y := by
      unfold V
      rw [Fin.forall_fin_succ, Nat.forall_lt_succ_left]
      simp only [t, show ∀ i, i + 1 + 2 = i + 2 + 1 from fun _ => rfl]
      exact and_and_and_comm
    refine (sum_congr rfl fun y _ => if_congr (u y) rfl rfl).trans ?_
    by_cases h : H (m r) <;> by_cases o : ok p q (code (m r)) <;> simp [h,o]

theorem and0 (a b d : ℕ) : a &&& b &&& d &&& 127 = 0 ↔ ∀ j < 7, ¬(a.testBit j ∧ b.testBit j ∧ d.testBit j) := by
  have e (j : ℕ) : (a &&& b &&& d &&& 127).testBit j = (((a.testBit j && b.testBit j) && d.testBit j) && decide (j < 7)) := by
    rw [show 127 = 2 ^ 7 - 1 by rfl, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  constructor
  · intro h j hj k
    have := e j
    simp [h, hj, k] at this
  · refine fun h => Nat.eq_of_testBit_eq fun j => ?_
    rw [e, Nat.zero_testBit]
    by_cases hj : j < 7
    · have := h j hj
      simp_all
    · simp [hj]

theorem get_eq {n : ℕ} (x : Fin n → Fin 7 → Fin 2) {i j : ℕ} (hi : i < n) (hj : j < 7) :
    get x i j = ((m (x ⟨i, hi⟩)).testBit j).toNat := by
  rw [OMA.S_oeis_a207702.get, dif_pos ⟨hi, hj⟩, m, Nat.testBit_ofBits_lt _ _ hj]
  rcases Fin.exists_fin_two.1 ⟨x ⟨i, hi⟩ ⟨j, hj⟩, rfl⟩ with h | h <;> simp [h]

theorem a_eq (n : ℕ) : a n = G n 0 0 := by
  rw [← count, a]
  refine congrArg (fun k : ℕ => (k : ℤ)) (congrArg _ (filter_congr fun x _ => ?_))
  rw [avoids, decide_eq_true_iff]
  unfold V
  refine and_congr ?_ ?_
  · rw [Fin.forall_iff]
    refine forall₂_congr fun i hi => forall₂_congr fun j hj => ?_
    simp (disch := omega) only [get_eq]
    generalize Nat.testBit _ j = a, Nat.testBit _ (j + 1) = b, Nat.testBit _ (j + 2) = c
    revert a b c
    decide
  · let P i := ok (s 0 0 x i) (s 0 0 x (i+1)) (s 0 0 x (i+2))
    have e : (∀ i < n, P i) ↔ ∀ i < n-2, P (i+2) := by
      refine ⟨fun h i hi => h _ (by omega), ?_⟩
      rintro h (_|_|i) hi
      · simp [P,ok,s]
      · simp [P,ok,s]
      · exact h _ (by omega)
    rw [e]
    refine forall₂_congr fun i hi => ?_
    simp (disch := omega) only [P,s,dif_pos,ok,and0,← forall₂_and]
    refine forall₂_congr fun j hj => ?_
    simp (disch := omega) only [get_eq,Nat.testBit_shiftRight,bits _ (m_lt _) j hj]
    generalize Nat.testBit _ _ = a, Nat.testBit (m (x ⟨i + 1, _⟩)) _ = b, Nat.testBit (m (x ⟨i + 2, _⟩)) _ = c
    revert a b c
    decide

theorem G_succ (n p q : ℕ) : (G (n + 1) p q : ℤ) = ∑ r ∈ L.toFinset, (if ok p q r then 1 else 0) * (G n q r : ℤ) := by
  rw [rowStep,List.sum_toFinset _ (by decide)]
  change (((L.map fun r => (if ok p q r then 1 else 0) * G n q r).sum : ℕ) : ℤ) = _
  rw [Nat.cast_list_sum, List.map_map]
  congr 2
  funext r
  simp

set_option maxHeartbeats 2000000 in
theorem rec (n : ℕ) : ∀ p ∈ 0 :: L, ∀ q ∈ 0 :: L, (G (n + 9) p q - 8 * G (n + 8) p q + 28 * G (n + 7) p q - 56 * G (n + 6) p q + 70 * G (n + 5) p q - 56 * G (n + 4) p q + 28 * G (n + 3) p q - 8 * G (n + 2) p q + G (n + 1) p q : ℤ) = 0 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro p _ q hq
    simp only [add_right_comm n 1, G_succ _ p q, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_eq_zero fun r hr => ?_
    linear_combination (if ok p q r then 1 else 0) * ih q hq r (List.mem_cons_of_mem _ (List.mem_toFinset.1 hr))

def v : List ℤ := [0, 40, 1600, 13230, 61254, 206910, 571350, 1369900, 2956980]

theorem v_eq : ∀ n < 9, 0 < n → (G n 0 0 : ℤ) = v[n]! := by decide +kernel

theorem a_rec (m : ℕ) : a (m + 9) = 8 * a (m + 8) - 28 * a (m + 7) + 56 * a (m + 6) - 70 * a (m + 5) + 56 * a (m + 4) - 28 * a (m + 3) + 8 * a (m + 2) - a (m + 1) := by
  have := rec m 0 (by simp) 0 (by simp)
  simp only [a_eq, Nat.add_assoc, Nat.reduceAdd] at *
  linear_combination this

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem cl (m : ℕ) : (a (m + 1) : ℚ) = ((m + 1 : ℕ) : ℚ) * (162 - 327 * ((m + 1 : ℕ) : ℚ) - 881 * ((m + 1 : ℕ) : ℚ) ^ 2 + 1296 * ((m + 1 : ℕ) : ℚ) ^ 3 + 997 * ((m + 1 : ℕ) : ℚ) ^ 4 + 183 * ((m + 1 : ℕ) : ℚ) ^ 5 + 10 * ((m + 1 : ℕ) : ℚ) ^ 6) / 36 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 8 with h | h
    · rw [a_eq, v_eq (m + 1) (by omega) (by omega)]
      interval_cases m <;> norm_num [v]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      have r := congrArg (Int.cast : ℤ → ℚ) (a_rec k)
      have i (j : ℕ) (hj : j < 8) := ih (k + j) (by omega)
      have i0 := i 0 (by norm_num)
      have i1 := i 1 (by norm_num)
      have i2 := i 2 (by norm_num)
      have i3 := i 3 (by norm_num)
      have i4 := i 4 (by norm_num)
      have i5 := i 5 (by norm_num)
      have i6 := i 6 (by norm_num)
      have i7 := i 7 (by norm_num)
      clear i ih
      push_cast [add_assoc] at *
      norm_num at *
      linear_combination r + (-1) * i0 + (8) * i1 + (-28) * i2 + (56) * i3 + (-70) * i4 + (56) * i5 + (-28) * i6 + (8) * i7

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a207702.main := by
  refine ⟨?_, ?_⟩
  · have w (j : ℕ) (h : j < 9) (l : 0 < j) : a j = v[j]! := (a_eq j).trans (v_eq j h l)
    ring_nf
    ext (_|_|_|_|_|_|_|_|_|m) <;>
      simp (disch := omega) [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, coeff_X, a_rec, w, v] <;> first | decide +kernel | ring
  · intro n h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact cl m
