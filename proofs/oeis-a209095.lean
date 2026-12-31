import OMAStatements.S_oeis_a209095

open OMA.S_oeis_a209095 PowerSeries Finset

-- Adapted from the earlier row-by-row argument. Transfer the residual
-- of the recurrence through the same sum as the number of continuations.

-- A row of the array: one letter of the row by row scan.
abbrev Row := Fin 3 → Fin 3

-- Contribution of the row above (none for the top row) to the count at column j:
-- the upward and the right-upward antidiagonal neighbors.
def upInd (p : Option Row) (r : Row) (j : Fin 3) : ℕ :=
  match p with
  | none => 0
  | some q => (if q j = r j then 1 else 0) +
      (if ∃ j' : Fin 3, j'.val = j.val + 1 ∧ q j' = r j then 1 else 0)

def rowLeft (r : Row) (j : Fin 3) : Prop := ∃ j' : Fin 3, j'.val + 1 = j.val ∧ r j' = r j

instance (r : Row) (j : Fin 3) : Decidable (rowLeft r j) := by unfold rowLeft; infer_instance

-- A new row r below the row p, when the values below t have been seen already.
def rowOK (t : ℕ) (p : Option Row) (r : Row) : Prop :=
  (∀ j, ∀ v < r j, v.val < t ∨ ∃ j' < j, r j' = v) ∧
  (∀ j, (if rowLeft r j then 1 else 0) + upInd p r j ≤ 1)

instance (t : ℕ) (p : Option Row) (r : Row) : Decidable (rowOK t p r) := by
  unfold rowOK; infer_instance

-- The number of values seen after the row r.
def newT (t : ℕ) (r : Row) : ℕ := max t (univ.sup fun j => (r j).val + 1)

-- The conditions on a block of rows below the row p, the values below t being seen already.
def ExtOK (t : ℕ) (p : Option Row) {n : ℕ} (A : Fin n → Row) : Prop :=
  (∀ i j, ∀ v < A i j, v.val < t ∨ ∃ i' j', (i' < i ∨ (i' = i ∧ j' < j)) ∧ A i' j' = v) ∧
  (∀ i j, (if LeftEq A i j then 1 else 0) +
    (if i.val = 0 then upInd p (A i) j else
      (if UpEq A i j then 1 else 0) + (if UpRightEq A i j then 1 else 0)) ≤ 1)

instance (t : ℕ) (p : Option Row) {n : ℕ} (A : Fin n → Row) : Decidable (ExtOK t p A) := by
  unfold ExtOK; infer_instance

theorem valid_iff {n : ℕ} (A : Fin n → Row) : Valid A ↔ ExtOK 0 none A := by
  have h : ∀ i j, (if i.val = 0 then upInd none (A i) j else
      (if UpEq A i j then 1 else 0) + (if UpRightEq A i j then 1 else 0)) =
      (if UpEq A i j then 1 else 0) + (if UpRightEq A i j then 1 else 0) := by
    intro i j
    by_cases hi : i.val = 0
    · have h1 : ¬ UpEq A i j := by rintro ⟨i', hi', _⟩; omega
      have h2 : ¬ UpRightEq A i j := by rintro ⟨i', j', hi', _⟩; omega
      simp [hi, h1, h2, upInd]
    · simp [hi]
  simp only [Valid, ExtOK, NewValuesInOrder, numEqNeighbors, h, add_assoc]
  simp

theorem nv_cons (t : ℕ) {n : ℕ} (r : Row) (B : Fin n → Row) :
    (∀ (i : Fin (n + 1)) j, ∀ v < (Fin.cons r B : Fin (n + 1) → Row) i j, v.val < t ∨
      ∃ i' j', (i' < i ∨ (i' = i ∧ j' < j)) ∧ (Fin.cons r B : Fin (n + 1) → Row) i' j' = v) ↔
    (∀ j, ∀ v < r j, v.val < t ∨ ∃ j' < j, r j' = v) ∧
    (∀ i j, ∀ v < B i j, (v.val < t ∨ ∃ j', r j' = v) ∨
      ∃ i' j', (i' < i ∨ (i' = i ∧ j' < j)) ∧ B i' j' = v) := by
  simp only [Fin.forall_fin_succ (n := n), Fin.exists_fin_succ (n := n), Fin.cons_zero,
    Fin.cons_succ]
  simp [Fin.succ_lt_succ_iff, Fin.succ_pos, or_assoc]

theorem leftEq_cons_zero {n : ℕ} (r : Row) (B : Fin n → Row) (j : Fin 3) :
    LeftEq (Fin.cons r B : Fin (n + 1) → Row) 0 j ↔ rowLeft r j := by
  simp [LeftEq, rowLeft]

theorem leftEq_cons_succ {n : ℕ} (r : Row) (B : Fin n → Row) (i : Fin n) (j : Fin 3) :
    LeftEq (Fin.cons r B : Fin (n + 1) → Row) i.succ j ↔ LeftEq B i j := by
  simp [LeftEq]

theorem upEq_cons_succ {n : ℕ} (r : Row) (B : Fin n → Row) (i : Fin n) (j : Fin 3) :
    (if UpEq (Fin.cons r B : Fin (n + 1) → Row) i.succ j then 1 else 0) +
      (if UpRightEq (Fin.cons r B : Fin (n + 1) → Row) i.succ j then 1 else 0) =
      (if i.val = 0 then upInd (some r) (B i) j else
        (if UpEq B i j then 1 else 0) + (if UpRightEq B i j then 1 else 0)) := by
  have h : UpEq (Fin.cons r B : Fin (n + 1) → Row) i.succ j ↔
      (i.val = 0 ∧ r j = B i j) ∨ UpEq B i j := by
    simp only [UpEq, Fin.exists_fin_succ (n := n), Fin.cons_zero, Fin.cons_succ, Fin.val_zero,
      Fin.val_succ]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨i', h1, h2⟩)
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr ⟨i', by omega, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨i', h1, h2⟩)
      · exact Or.inl ⟨by omega, h2⟩
      · exact Or.inr ⟨i', by omega, h2⟩
  have h' : UpRightEq (Fin.cons r B : Fin (n + 1) → Row) i.succ j ↔
      (i.val = 0 ∧ ∃ j' : Fin 3, j'.val = j.val + 1 ∧ r j' = B i j) ∨ UpRightEq B i j := by
    simp only [UpRightEq, Fin.exists_fin_succ (n := n), Fin.cons_zero, Fin.cons_succ,
      Fin.val_zero, Fin.val_succ]
    constructor
    · rintro (⟨j', h1, h2, h3⟩ | ⟨i', j', h1, h2, h3⟩)
      · exact Or.inl ⟨by omega, j', h2, h3⟩
      · exact Or.inr ⟨i', j', by omega, h2, h3⟩
    · rintro (⟨h1, j', h2, h3⟩ | ⟨i', j', h1, h2, h3⟩)
      · exact Or.inl ⟨j', by omega, h2, h3⟩
      · exact Or.inr ⟨i', j', by omega, h2, h3⟩
  by_cases hi : i.val = 0
  · have h1 : ¬ UpEq B i j := by rintro ⟨i', hi', _⟩; omega
    have h2 : ¬ UpRightEq B i j := by rintro ⟨i', j', hi', _⟩; omega
    simp [h, h', hi, h1, h2, upInd]
  · simp [h, h', hi]

theorem nb_cons (p : Option Row) {n : ℕ} (r : Row) (B : Fin n → Row) :
    (∀ (i : Fin (n + 1)) j, (if LeftEq (Fin.cons r B : Fin (n + 1) → Row) i j then 1 else 0) +
      (if i.val = 0 then upInd p ((Fin.cons r B : Fin (n + 1) → Row) i) j
        else (if UpEq (Fin.cons r B : Fin (n + 1) → Row) i j then 1 else 0) +
          (if UpRightEq (Fin.cons r B : Fin (n + 1) → Row) i j then 1 else 0)) ≤ 1) ↔
    (∀ j, (if rowLeft r j then 1 else 0) + upInd p r j ≤ 1) ∧
    (∀ i j, (if LeftEq B i j then 1 else 0) +
      (if i.val = 0 then upInd (some r) (B i) j else
        (if UpEq B i j then 1 else 0) + (if UpRightEq B i j then 1 else 0)) ≤ 1) := by
  rw [Fin.forall_fin_succ (n := n)]
  simp only [leftEq_cons_zero, leftEq_cons_succ, Fin.cons_zero, Fin.val_zero, if_true,
    Fin.val_succ, Nat.add_one_ne_zero, if_false, upEq_cons_succ]

theorem newT_spec (t : ℕ) (r : Row) (h : ∀ j, ∀ v < r j, v.val < t ∨ ∃ j' < j, r j' = v)
    (v : Fin 3) : (v.val < t ∨ ∃ j', r j' = v) ↔ v.val < newT t r := by
  by_cases ht : 3 ≤ t
  · have : t ≤ newT t r := le_max_left _ _
    have := v.isLt
    exact ⟨fun _ => by omega, fun _ => Or.inl (by omega)⟩
  · have key : ∀ t : Fin 3, ∀ r : Row, (∀ j, ∀ v < r j, v.val < t.val ∨ ∃ j' < j, r j' = v) →
        ∀ v : Fin 3, ((v.val < t.val ∨ ∃ j', r j' = v) ↔ v.val < newT t.val r) := by
      decide +kernel
    exact key ⟨t, by omega⟩ r h v

theorem ext_cons (t : ℕ) (p : Option Row) {n : ℕ} (r : Row) (B : Fin n → Row) :
    ExtOK t p (Fin.cons r B : Fin (n + 1) → Row) ↔ rowOK t p r ∧ ExtOK (newT t r) (some r) B := by
  unfold ExtOK
  rw [nv_cons, nb_cons]
  unfold rowOK
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨h1, h3⟩, fun i j v hv => ?_, h4⟩
    rcases h2 i j v hv with h | h
    · exact Or.inl ((newT_spec t r h1 v).1 h)
    · exact Or.inr h
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    refine ⟨⟨h1, fun i j v hv => ?_⟩, h3, h4⟩
    rcases h2 i j v hv with h | h
    · exact Or.inl ((newT_spec t r h1 v).2 h)
    · exact Or.inr h

-- Reducing the next threshold before recursion keeps the finite check small.
def pick (f : ℕ → ℕ) (n : ℕ) := if n=1 then f 1 else if n=2 then f 2 else if n=3 then f 3 else f n

lemma pick_eq (f n) : pick f n = f n := by unfold pick; split_ifs <;> simp_all

def cnt : ℕ → ℕ → Option Row → ℕ
  | 0, _, _ => 1
  | n + 1, t, p => ∑ r : Row, if rowOK t p r then pick (fun v => cnt n v (some r)) (newT t r) else 0

theorem cnt_succ (n t : ℕ) (p : Option Row) :
    cnt (n + 1) t p = ∑ r : Row, if rowOK t p r then cnt n (newT t r) (some r) else 0 := by
  rw [cnt]; simp only [pick_eq]


lemma count (n : ℕ) : ∀ t p,
    (univ.filter fun x : Fin n → Row => ExtOK t p x).card = cnt n t p := by
  induction n with
  | zero => intro t p; simp [cnt,ExtOK]
  | succ n ih =>
    intro t p
    rw [card_filter,← (Fin.consEquiv _).sum_comp,Fintype.sum_prod_type,cnt_succ]
    refine sum_congr rfl fun r _ => ?_
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,ext_cons]
    by_cases h : rowOK t p r
    · rw [if_pos h,← ih,card_filter]
      exact sum_congr rfl fun x _ => by simp [h]
    · simp [h]

lemma ae (n) : a n = cnt n 0 none := by
  rw [a,← count, filter_congr fun x _ => valid_iff x]

def W (n t : ℕ) (p : Option Row) : ℤ :=
  (cnt (n + 3) t p : ℤ) - 20 * cnt (n + 2) t p + 44 * cnt (n + 1) t p - 16 * cnt n t p

set_option maxHeartbeats 1800000 in
lemma vanish (n : ℕ) : ∀ t ≤ 3, ∀ p, W (n+2) t p = 0 := by
  induction n with
  | zero =>
    have h : ∀ t < 4, ∀ p ∈ (univ : Finset (Option Row)), W 2 t p = 0 := by decide +kernel
    exact fun t ht p => h t (by omega) p (mem_univ _)
  | succ n ih =>
    intro t ht p
    change W (n+2+1) t p = 0
    simp only [W,add_right_comm (n+2) 1,cnt_succ _ t p,Nat.cast_sum,Nat.cast_ite,
      mul_sum,← sum_sub_distrib,← sum_add_distrib]
    refine sum_eq_zero fun r _ => ?_
    have e := ih (newT t r) (max_le ht (Finset.sup_le fun j _ => (r j).isLt)) (some r)
    split
    · exact e
    · norm_num

lemma recA (n : ℕ) : (a (n + 5) : ℤ) = 20 * a (n + 4) - 44 * a (n + 3) + 16 * a (n + 2) := by
  have e := vanish n 0 (by omega) none
  simp only [W,Nat.add_assoc,Nat.reduceAdd] at e
  simp only [ae]
  omega

lemma v1 : a 1 = 5 := by rw [ae]; decide +kernel
lemma v2 : a 2 = 76 := by rw [ae]; decide +kernel
lemma v3 : a 3 = 1326 := by rw [ae]; decide +kernel
lemma v4 : a 4 = 23248 := by rw [ae]; decide +kernel

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a209095.main := by
  constructor
  · rw [mul_comm]
    ring_nf
    ext (_|_|_|_|_|n) <;> simp [-eq_intCast,← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2,v3,v4] <;> try norm_num
    linarith [recA n]
  · rintro (_|_|n) h <;> try omega
    clear h
    have hs : Real.sqrt 73 ^ 2 = 73 := Real.sq_sqrt (by norm_num)
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),zpow_natCast]
    norm_num
    field_simp
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _|_|_|k
      · rw [v2]; push_cast; grind
      · rw [v3]; push_cast; grind
      · rw [v4]; push_cast; grind
      have e := congrArg (Int.cast : ℤ → ℝ) (recA k)
      push_cast at e
      have j := ih k (by omega)
      have h := ih (k+1) (by omega)
      have t := ih (k+2) (by omega)
      simp only [Nat.add_assoc,Nat.reduceAdd,pow_add] at j h t ⊢
      grind
