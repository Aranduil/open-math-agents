import OMAStatements.S_oeis_a207700


/-!
A207700: 0/1 arrays with n rows and 5 columns avoiding two patterns along the rows and two down the columns.
The allowed rows are listed as numbers (L), and the arrays are built row by row: the number of ways to go on only
depends on the last two rows (G, count). That count is linear in the previous one, so the recurrence only needs
one finite check, over all pairs of last rows (rec); the claimed one and the generating function follow from it.

Adapted from the row codes proof in this repository. The two dummy rows remove the need for special initial transitions. Apache License 2.0.
-/

open OMA.S_oeis_a207700 PowerSeries Finset

/-- A row m, read in binary, followed by the positions of its zeros. -/
def code (m : ℕ) : ℕ := m + 2 ^ 5 * (2 ^ 5 - 1 - m)

/-- The codes of the rows without horizontal pattern. -/
def L : List ℕ := [806, 775, 620, 589, 558, 527, 403, 310, 279, 217, 155, 124, 93, 62, 31]

/-- No vertical pattern in three rows, given by their codes; the code 0 stands for a row outside the array. -/
def ok (p q r : ℕ) : Prop := (p >>> 5) &&& (q >>> 5) &&& r &&& 31 = 0 ∧ p &&& q &&& (r >>> 5) &&& 31 = 0

instance (p q r : ℕ) : Decidable (ok p q r) := by
  unfold ok
  infer_instance

/-- The number of ways to add n rows below the rows p and q. -/
noncomputable def G (n : ℕ) : ℕ → ℕ → ℕ :=
  n.rec (fun _ _ => 1) fun _ f p q => (L.map fun r => (if ok p q r then 1 else 0) * f q r).sum

/-- The number whose binary digits are the row x. -/
def m (x : Fin 5 → Fin 2) : ℕ := Nat.ofBits fun j => x j = 1

def H (m : ℕ) : Prop := ∀ j < 3, (m.testBit j, m.testBit (j + 1), m.testBit (j + 2)) ≠ (false, false, false) ∧ (m.testBit j, m.testBit (j + 1), m.testBit (j + 2)) ≠ (false, true, false)

instance (m : ℕ) : Decidable (H m) := by
  unfold H
  infer_instance

theorem m_lt (x : Fin 5 → Fin 2) : m x < 2 ^ 5 := Nat.ofBits_lt_two_pow _

theorem bits : ∀ m < 2 ^ 5, ∀ j < 5, (code m).testBit j = m.testBit j ∧ (code m).testBit (5 + j) = !m.testBit j := by decide +kernel

theorem sum_row (g : ℕ → ℕ) : ∑ x : Fin 5 → Fin 2, (if H (m x) then g (code (m x)) else 0) = (L.map g).sum := by
  have h1 : ∀ m < 2 ^ 5, H m → code m ∈ L := by decide +kernel
  have h2 : ∀ u ∈ L, code (u % 2 ^ 5) = u ∧ H (u % 2 ^ 5) := by decide +kernel
  have e (u : ℕ) : m (fun j => if u.testBit j then 1 else 0) = u % 2 ^ 5 := Nat.eq_of_testBit_eq fun j => by
    rw [m, Nat.testBit_ofBits, Nat.testBit_mod_two_pow]
    by_cases h : j < 5 <;> simp [h]
  rw [← sum_filter, ← List.sum_toFinset g (by decide)]
  refine sum_bij' (fun x _ => code (m x)) (fun u _ j => if u.testBit j then 1 else 0) ?_ ?_ ?_ ?_ fun _ _ => rfl
  · exact fun x hx => List.mem_toFinset.2 (h1 _ (m_lt x) (mem_filter.1 hx).2)
  · exact fun u hu => mem_filter.2 ⟨mem_univ _, by rw [e]; exact (h2 u (List.mem_toFinset.1 hu)).2⟩
  · refine fun x _ => funext fun j => ?_
    rw [(bits _ (m_lt x) j j.2).1, m, Nat.testBit_ofBits_lt _ _ j.2]
    rcases Fin.exists_fin_two.1 ⟨x j, rfl⟩ with h | h <;> simp [h]
  · intro u hu
    rw [e, (h2 u (List.mem_toFinset.1 hu)).1]

/-- The codes of p, q and the rows of x. -/
def s {n : ℕ} (p q : ℕ) (x : Fin n → Fin 5 → Fin 2) : ℕ → ℕ
  | 0 => p
  | 1 => q
  | i + 2 => if h : i < n then code (m (x ⟨i, h⟩)) else 0

abbrev V {n : ℕ} (p q : ℕ) (x : Fin n → Fin 5 → Fin 2) :=
  (∀ i, H (m (x i))) ∧ ∀ i < n, ok (s p q x i) (s p q x (i+1)) (s p q x (i+2))

theorem count (n p q : ℕ) : ((univ : Finset (Fin n → Fin 5 → Fin 2)).filter (V p q)).card = G n p q := by
  induction n generalizing p q with
  | zero => simp [V,G]
  | succ n ih =>
    change _ = (L.map fun r => (if ok p q r then 1 else 0) * G n q r).sum
    rw [← sum_row, card_filter, ← (Fin.consEquiv fun _ => Fin 5 → Fin 2).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    have t (y : Fin n → Fin 5 → Fin 2) (i : ℕ) : s p q (Fin.cons r y : Fin (n + 1) → Fin 5 → Fin 2) (i + 1) = s q (code (m r)) y i := by
      rcases i with _ | _ | i
      · rfl
      · rfl
      · by_cases h : i < n
        · simp only [s, h, Nat.add_lt_add_right h 1, dif_pos]; rfl
        · simp only [s, h, show ¬ i + 1 < n + 1 by omega, dif_neg, not_false_eq_true]
    rw [← ih, card_filter]
    have u (y : Fin n → Fin 5 → Fin 2) :
        V p q (Fin.cons r y : Fin (n+1) → Fin 5 → Fin 2) ↔ (H (m r) ∧ ok p q (code (m r))) ∧ V q (code (m r)) y := by
      unfold V
      rw [Fin.forall_fin_succ, Nat.forall_lt_succ_left]
      simp only [t, show ∀ i, i + 1 + 2 = i + 2 + 1 from fun _ => rfl]
      exact and_and_and_comm
    refine (sum_congr rfl fun y _ => if_congr (u y) rfl rfl).trans ?_
    by_cases h : H (m r) <;> by_cases o : ok p q (code (m r)) <;> simp [h,o]

theorem and0 (a b d : ℕ) : a &&& b &&& d &&& 31 = 0 ↔ ∀ j < 5, ¬(a.testBit j ∧ b.testBit j ∧ d.testBit j) := by
  have e (j : ℕ) : (a &&& b &&& d &&& 31).testBit j = (((a.testBit j && b.testBit j) && d.testBit j) && decide (j < 5)) := by
    rw [show 31 = 2 ^ 5 - 1 by rfl, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  constructor
  · intro h j hj k
    have := e j
    simp [h, hj, k] at this
  · refine fun h => Nat.eq_of_testBit_eq fun j => ?_
    rw [e, Nat.zero_testBit]
    by_cases hj : j < 5
    · have := h j hj
      simp_all
    · simp [hj]

theorem get_eq {n : ℕ} (x : Fin n → Fin 5 → Fin 2) {i j : ℕ} (hi : i < n) (hj : j < 5) :
    get x i j = ((m (x ⟨i, hi⟩)).testBit j).toNat := by
  rw [OMA.S_oeis_a207700.get, dif_pos ⟨hi, hj⟩, m, Nat.testBit_ofBits_lt _ _ hj]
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
  rw [List.sum_toFinset _ (by decide)]
  change (((L.map fun r => (if ok p q r then 1 else 0) * G n q r).sum : ℕ) : ℤ) = _
  rw [Nat.cast_list_sum, List.map_map]
  congr 2
  funext r
  simp

set_option maxHeartbeats 2000000 in
theorem rec (n : ℕ) : ∀ p ∈ 0 :: L, ∀ q ∈ 0 :: L, (G (n + 6) p q - 6 * G (n + 5) p q + 15 * G (n + 4) p q - 20 * G (n + 3) p q + 15 * G (n + 2) p q - 6 * G (n + 1) p q + G n p q : ℤ) = 0 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    intro p _ q hq
    simp only [add_right_comm n 1, G_succ _ p q, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_eq_zero fun r hr => ?_
    linear_combination (if ok p q r then 1 else 0) * ih q hq r (List.mem_cons_of_mem _ (List.mem_toFinset.1 hr))

def v : List ℤ := [0, 15, 225, 1071, 3321, 8151, 17225]

theorem v_eq : ∀ n < 7, 0 < n → (G n 0 0 : ℤ) = v[n]! := by decide +kernel

theorem a_rec (m : ℕ) : a (m + 7) = 6 * a (m + 6) - 15 * a (m + 5) + 20 * a (m + 4) - 15 * a (m + 3) + 6 * a (m + 2) - a (m + 1) := by
  have := rec (m + 1) 0 (by simp) 0 (by simp)
  simp only [a_eq, Nat.add_assoc, Nat.reduceAdd] at *
  linear_combination this

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem cl (m : ℕ) : (a (m + 1) : ℚ) = (3 - 10 * ((m + 1 : ℕ) : ℚ) - 15 * ((m + 1 : ℕ) : ℚ) ^ 2 + 44 * ((m + 1 : ℕ) : ℚ) ^ 3 + 21 * ((m + 1 : ℕ) : ℚ) ^ 4 + 2 * ((m + 1 : ℕ) : ℚ) ^ 5) / 3 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 6 with h | h
    · rw [a_eq, v_eq (m + 1) (by omega) (by omega)]
      interval_cases m <;> norm_num [v]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      have r := congrArg (Int.cast : ℤ → ℚ) (a_rec k)
      have i (j : ℕ) (hj : j < 6) := ih (k + j) (by omega)
      have i0 := i 0 (by norm_num)
      have i1 := i 1 (by norm_num)
      have i2 := i 2 (by norm_num)
      have i3 := i 3 (by norm_num)
      have i4 := i 4 (by norm_num)
      have i5 := i 5 (by norm_num)
      clear i ih
      push_cast [add_assoc] at *
      norm_num at *
      linear_combination r + (-1) * i0 + (6) * i1 + (-15) * i2 + (20) * i3 + (-15) * i4 + (6) * i5

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a207700.main := by
  refine ⟨?_, ?_⟩
  · have w (j : ℕ) (h : j < 7) (l : 0 < j) : a j = v[j]! := (a_eq j).trans (v_eq j h l)
    ring_nf
    ext (_|_|_|_|_|_|_|m) <;>
      simp (disch := omega) [← map_ofNat C, coeff_mul_X_pow', coeff_X_pow, coeff_X, a_rec, w, v] <;> first | decide +kernel | ring
  · intro n h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact cl m
