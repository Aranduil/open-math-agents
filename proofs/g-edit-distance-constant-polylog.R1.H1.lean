import OMAReductions.R_g_edit_distance_constant_polylog_R1

open OMA.S_g_edit_distance_constant_polylog

private lemma ED_cons_left_le (a : ℕ) (xs ys : List ℕ) :
    ED (a :: xs) ys ≤ ED xs ys + 1 := by
  cases ys with
  | nil =>
    cases xs <;> simp [ED]
  | cons b vs =>
    rw [ED.eq_3]
    exact (min_le_right _ _).trans (min_le_left _ _)

private lemma ED_cons_right_le (xs : List ℕ) (b : ℕ) (ys : List ℕ) :
    ED xs (b :: ys) ≤ ED xs ys + 1 := by
  cases xs with
  | nil =>
    simp [ED]
  | cons a us =>
    rw [ED.eq_3]
    exact (min_le_right _ _).trans (min_le_right _ _)

private lemma ED_le_cons_right_add_one (xs : List ℕ) (b : ℕ) (ys : List ℕ) :
    ED xs ys ≤ ED xs (b :: ys) + 1 := by
  induction xs generalizing ys with
  | nil =>
    simp [ED]
    omega
  | cons a us ih =>
    rw [ED.eq_3]
    have h1 : ED (a :: us) ys ≤ ED us ys + (if a = b then 0 else 1) + 1 := by
      have := ED_cons_left_le a us ys
      omega
    have h2 : ED (a :: us) ys ≤ ED us (b :: ys) + 1 + 1 := by
      have hL := ED_cons_left_le a us ys
      have hR := ih ys
      omega
    have h3 : ED (a :: us) ys ≤ ED (a :: us) ys + 1 + 1 := by omega
    omega

private lemma ED_drop_step (xs y : List ℕ) (k : ℕ) :
    ED xs (y.drop k) ≤ ED xs (y.drop (k + 1)) + 1 ∧
      ED xs (y.drop (k + 1)) ≤ ED xs (y.drop k) + 1 := by
  by_cases hk : k < y.length
  · rw [List.drop_eq_getElem_cons hk]
    exact ⟨ED_cons_right_le xs y[k] (y.drop (k + 1)),
      ED_le_cons_right_add_one xs y[k] (y.drop (k + 1))⟩
  · have h1 : y.drop k = [] := List.drop_eq_nil_of_le (by omega)
    have h2 : y.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [h1, h2]
    omega

private lemma ED_drop_shift_add (xs y : List ℕ) (k d : ℕ) :
    ED xs (y.drop k) ≤ d + ED xs (y.drop (k + d)) ∧
      ED xs (y.drop (k + d)) ≤ d + ED xs (y.drop k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hs := ED_drop_step xs y (k + d)
    rw [← Nat.add_assoc]
    omega

private lemma ED_drop_dist (xs y : List ℕ) (i j : ℕ) :
    ED xs (y.drop i) ≤ Nat.dist i j + ED xs (y.drop j) := by
  by_cases hij : i ≤ j
  · have h := (ED_drop_shift_add xs y i (j - i)).1
    rw [Nat.add_sub_cancel' hij] at h
    have hd : Nat.dist i j = j - i := by unfold Nat.dist; omega
    omega
  · have hji : j ≤ i := by omega
    have h := (ED_drop_shift_add xs y j (i - j)).2
    rw [Nat.add_sub_cancel' hji] at h
    have hd : Nat.dist i j = i - j := by unfold Nat.dist; omega
    omega

private lemma ED_cons_drop_step (a : ℕ) (xs y : List ℕ) (j : ℕ) :
    ED (a :: xs) (y.drop j) ≤
      (if y[j]? = some a then 0 else 1) + ED xs (y.drop (j + 1)) := by
  by_cases hj : j < y.length
  · rw [List.drop_eq_getElem_cons hj, List.getElem?_eq_getElem hj, ED.eq_3]
    have hmin : min (ED xs (y.drop (j + 1)) + if a = y[j] then 0 else 1)
        (min (ED xs (y[j] :: y.drop (j + 1)) + 1) (ED (a :: xs) (y.drop (j + 1)) + 1)) ≤
        ED xs (y.drop (j + 1)) + if a = y[j] then 0 else 1 := min_le_left _ _
    have hiff : (some y[j] = some a) ↔ (a = y[j]) := by
      simp [eq_comm]
    split_ifs at hmin ⊢ <;> simp_all
  · have hnone : y[j]? = none := List.getElem?_eq_none (by omega)
    have h1 : y.drop j = [] := List.drop_eq_nil_of_le (by omega)
    have h2 : y.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnone, h1, h2]
    cases xs <;> simp [ED]

theorem OMA.solution : OMA.R_g_edit_distance_constant_polylog_R1.H1 := by
  dsimp only [OMA.R_g_edit_distance_constant_polylog_R1.H1]
  intro y l
  induction l with
  | nil =>
    intro i
    simp only [List.map_nil, List.foldr_nil, ED.eq_1, List.length_drop]
    unfold Nat.dist
    omega
  | cons p rest ih =>
    intro i
    rcases p with ⟨a, j⟩
    simp only [List.map_cons, List.foldr_cons]
    have h1 := ED_drop_dist (a :: rest.map Prod.fst) y i j
    have h2 := ED_cons_drop_step a (rest.map Prod.fst) y j
    have h3 := ih (j + 1)
    omega
