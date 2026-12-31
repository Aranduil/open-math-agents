import OMAStatements.S_oeis_a322070

open Finset

abbrev q (n : ℕ) : ℚ := (1 : ℚ) / ((n : ℕ) : ℚ)

namespace A322070

def Good (n : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Set.BijOn f (Set.Icc 1 n) (Set.Icc 1 n) ∧ f 1 < f n ∧
    ∑ k ∈ Icc 1 (n - 1), (1 : ℚ) / ((f k : ℚ) + (f (k + 1) : ℚ)) = 1

lemma finish (n : ℕ) (f : ℕ → ℕ)
    (hsurj : ∀ y, 1 ≤ y → y ≤ n → ∃ k, 1 ≤ k ∧ k ≤ n ∧ f k = y)
    (hends : f 1 < f n)
    (hsum : ∑ k ∈ Ico 1 n, (1:ℚ) / ((f k : ℚ) + (f (k+1) : ℚ)) = 1) : Good n := by
  have sub : Icc 1 n ⊆ (Icc 1 n).image f := by
    intro y hy
    obtain ⟨k,a,b,rfl⟩ := hsurj y (mem_Icc.mp hy).1 (mem_Icc.mp hy).2
    exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨a,b⟩, rfl⟩
  have b := (image_eq_iff_bijOn_of_card le_rfl).mp
    (eq_of_subset_of_card_le sub card_image_le).symm
  rw [coe_Icc] at b
  refine ⟨f, b, hends, ?_⟩
  have h : Icc 1 (n - 1) = Ico 1 n := by
    ext k
    simp only [mem_Icc, mem_Ico]
    omega
  rw [h]
  exact hsum

lemma blocks (G : ℕ → ℚ) (A d Q : ℕ) (c : ℚ)
    (h : ∀ j, j < Q → ∑ i ∈ range d, G (A + d*j + i) = c) :
    ∑ k ∈ Ico A (A + d*Q), G k = (Q : ℚ) * c := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have e : A + d*(Q+1) = (A + d*Q) + d := by ring
    rw [e, ← sum_Ico_consecutive G (Nat.le_add_right A (d*Q)) (Nat.le_add_right (A + d*Q) d),
      ih (λ j hj ↦ h j (Nat.lt_succ_of_lt hj)), sum_Ico_eq_sum_range,
      Nat.add_sub_cancel_left, h Q (Nat.lt_succ_self Q)]
    push_cast
    ring

def cost (f : ℕ → ℕ) (a : ℕ) := q (f a + f (a+1))
def total (f : ℕ → ℕ) (a b : ℕ) := ∑ k ∈ Ico a b, cost f k

variable {f : ℕ → ℕ} {a b : ℕ}

lemma edge (d : ℕ) (hb : a < b) (e : f a + f (a+1) = d) :
    total f a b = q d + total f (a+1) b := by
  unfold total
  rw [← sum_Ico_consecutive (cost f) (Nat.le_add_right a 1) hb,
      sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_range_one, Nat.add_zero]
  rw [cost, e]

lemma donePath (h : b ≤ a) : total f a b = 0 := by
  rw [total, Ico_eq_empty_of_le h, sum_empty]

lemma pairRun (z n d0 d1 : ℕ) (h : a+2*n = z) (hb : z ≤ b)
    (e0 : ∀ j < n, f (a+2*j) + f (a+2*j+1) = d0)
    (e1 : ∀ j < n, f (a+2*j+1) + f (a+2*j+1+1) = d1)
    : total f a b = n * (q d0 + q d1) + total f z b := by
  subst z
  have hu : total f a (a+2*n) = n * (q d0 + q d1) := by
    refine blocks (cost f) a 2 n _ ?_
    intro j hj
    simp only [sum_range_succ, sum_range_zero, Nat.add_zero, zero_add, cost, e0 j hj, e1 j hj]
  unfold total at *
  rw [← sum_Ico_consecutive (cost f) (Nat.le_add_right a (2*n)) hb, hu]

lemma quadRun (z n d0 d1 d2 d3 : ℕ) (h : a+4*n = z) (hb : z ≤ b)
    (e0 : ∀ j < n, f (a+4*j) + f (a+4*j+1) = d0)
    (e1 : ∀ j < n, f (a+4*j+1) + f (a+4*j+1+1) = d1)
    (e2 : ∀ j < n, f (a+4*j+2) + f (a+4*j+2+1) = d2)
    (e3 : ∀ j < n, f (a+4*j+3) + f (a+4*j+3+1) = d3)
    : total f a b = n * (q d0 + q d1 + q d2 + q d3) + total f z b := by
  subst z
  have hu : total f a (a+4*n) = n * (q d0 + q d1 + q d2 + q d3) := by
    refine blocks (cost f) a 4 n _ ?_
    intro j hj
    simp only [sum_range_succ, sum_range_zero, Nat.add_zero, zero_add, cost, e0 j hj, e1 j hj, e2 j hj, e3 j hj]
  unfold total at *
  rw [← sum_Ico_consecutive (cost f) (Nat.le_add_right a (4*n)) hb, hu]

end A322070

def FA_f (t k : ℕ) : ℕ :=
    if k < 2 then 4*t+7 else
    if k < 4*t+2 then (if (k-2)%4 = 0 then 4*t+5-4*((k-2)/4) else if (k-2)%4 = 1 then 2+4*((k-2)/4) else if (k-2)%4 = 2 then 4*t+4-4*((k-2)/4) else 3+4*((k-2)/4)) else
    if k < 4*t+3 then 5 else
    if k < 4*t+4 then 4*t+2 else
    if k < 4*t+5 then 4 else
    if k < 4*t+6 then 4*t+3 else
    if k < 4*t+7 then 1 else
    if k < 4*t+8 then 4*t+6 else
    4*t+8

lemma FA_eval {P : Prop}
    (h : P := by simp (disch := omega) only [FA_f, if_pos, if_neg] <;> (first | omega | split_ifs <;> omega)) :
    P := h

lemma FA_hit {t y : ℕ} (k : ℕ)
    (h : 1 ≤ k ∧ k ≤ 4*t+8 ∧ FA_f t k = y := by
      refine ⟨by omega, by omega, ?_⟩
      exact FA_eval) :
    ∃ k, 1 ≤ k ∧ k ≤ 4*t+8 ∧ FA_f t k = y := ⟨k,h⟩

lemma FA_ends (t : ℕ) : FA_f t 1 < FA_f t (4*t+8) := FA_eval

set_option maxHeartbeats 7500000 in
lemma FA_surj (t : ℕ) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 4*t+8) :
    ∃ k, 1 ≤ k ∧ k ≤ 4*t+8 ∧ FA_f t k = y := by
  have r : y%4 = 0 ∨ y%4 = 1 ∨ y%4 = 2 ∨ y%4 = 3 := by omega
  rcases r with r | r | r | r
  · have hs : 8 ≤ y ∧ y ≤ 4*t+4 ∨ y = 4 ∨ y = 4*t+8 := by omega
    rcases hs with h | rfl | rfl
    · exact FA_hit (4+(4*t+4-y))
    · exact FA_hit (4*t+4)
    · exact FA_hit (4*t+8)
  · have hs : 9 ≤ y ∧ y ≤ 4*t+5 ∨ y = 5 ∨ y = 1 := by omega
    rcases hs with h | rfl | rfl
    · exact FA_hit (2+(4*t+5-y))
    · exact FA_hit (4*t+2)
    · exact FA_hit (4*t+6)
  · have hs : 2 ≤ y ∧ y+4 ≤ 4*t+2 ∨ y = 4*t+2 ∨ y = 4*t+6 := by omega
    rcases hs with h | rfl | rfl
    · exact FA_hit (3+(y-(2)))
    · exact FA_hit (4*t+3)
    · exact FA_hit (4*t+7)
  · have hs : 3 ≤ y ∧ y+4 ≤ 4*t+3 ∨ y = 4*t+7 ∨ y = 4*t+3 := by omega
    rcases hs with h | rfl | rfl
    · exact FA_hit (5+(y-(3)))
    · exact FA_hit (1)
    · exact FA_hit (4*t+5)

set_option maxHeartbeats 7500000 in
lemma FA_sum (t : ℕ) : ∑ k ∈ Ico 1 (4*t+8), (1:ℚ) / ((FA_f t k : ℚ) + (FA_f t (k+1) : ℚ)) = 1 := by
  simp only [← Nat.cast_add]
  change A322070.total (FA_f t) 1 (4*t+8) = 1
  open A322070 in
    rw [edge (8*t+12), quadRun (4*t+2) (t) (4*t+7) (4*t+6) (4*t+7) (4*t+4), edge (4*t+7),
      edge (4*t+6), edge (4*t+7), edge (4*t+4),
      edge (4*t+7), edge (8*t+14), donePath]
  · unfold q
    push_cast
    field_simp
    ring
  all_goals first | omega | (intro j hj; exact FA_eval) | exact FA_eval

lemma FA_main (t : ℕ) : A322070.Good (4*t+8) :=
  A322070.finish (4*t+8) (FA_f t) (FA_surj t) (FA_ends t) (FA_sum t)

def FB1_f (t k : ℕ) : ℕ :=
    if k < 2 then 5 else
    if k < 3 then 8*t+29 else
    if k < 4 then 8*t+31 else
    if k < 5 then 3 else
    if k < 6 then 8*t+27 else
    if k < 7 then 8*t+33 else
    if k < 8 then 1 else
    if k < 4*t+18 then (if (k-8)%2 = 0 then 4*t+16-2*((k-8)/2) else 4*t+18+2*((k-8)/2)) else
    if k < 4*t+19 then 6 else
    if k < 4*t+20 then 8*t+28 else
    if k < 4*t+21 then 8*t+32 else
    if k < 4*t+22 then 2 else
    if k < 4*t+23 then 8*t+30 else
    if k < 4*t+24 then 4 else
    if k < 6*t+24 then (if (k-(4*t+24))%2 = 0 then 4*t+11-4*((k-(4*t+24))/2) else 4*t+23+4*((k-(4*t+24))/2)) else
    if k < 6*t+25 then 11 else
    if k < 6*t+26 then 8*t+23 else
    if k < 6*t+27 then 7 else
    if k < 8*t+29 then (if (k-(6*t+27))%2 = 0 then 8*t+25-4*((k-(6*t+27))/2) else 9+4*((k-(6*t+27))/2)) else
    if k < 8*t+30 then 4*t+21 else
    if k < 8*t+31 then 4*t+13 else
    if k < 8*t+32 then 4*t+17 else
    if k < 8*t+33 then 4*t+15 else
    4*t+19

lemma FB1_eval {P : Prop}
    (h : P := by simp (disch := omega) only [FB1_f, if_pos, if_neg] <;> (first | omega | split_ifs <;> omega)) :
    P := h

lemma FB1_hit {t y : ℕ} (k : ℕ)
    (h : 1 ≤ k ∧ k ≤ 8*t+33 ∧ FB1_f t k = y := by
      refine ⟨by omega, by omega, ?_⟩
      exact FB1_eval) :
    ∃ k, 1 ≤ k ∧ k ≤ 8*t+33 ∧ FB1_f t k = y := ⟨k,h⟩

lemma FB1_ends (t : ℕ) : FB1_f t 1 < FB1_f t (8*t+33) := FB1_eval

set_option maxHeartbeats 7500000 in
lemma FB1_surj (t : ℕ) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 8*t+33) :
    ∃ k, 1 ≤ k ∧ k ≤ 8*t+33 ∧ FB1_f t k = y := by
  have r : y%4 = 0 ∨ y%4 = 1 ∨ y%4 = 2 ∨ y%4 = 3 := by omega
  rcases r with r | r | r | r
  · have hs : 8 ≤ y ∧ y ≤ 4*t+16 ∨ 4*t+18 ≤ y ∧ y+2 ≤ 8*t+28 ∨ y = 8*t+28 ∨ y = 8*t+32 ∨ y = 4 := by omega
    rcases hs with h | h | rfl | rfl | rfl
    · exact FB1_hit (8+(4*t+16-y))
    · exact FB1_hit (9+(y-(4*t+18)))
    · exact FB1_hit (4*t+19)
    · exact FB1_hit (4*t+20)
    · exact FB1_hit (4*t+23)
  · have hs : 4*t+25 ≤ y ∧ y ≤ 8*t+25 ∨ 9 ≤ y ∧ y+4 ≤ 4*t+13 ∨ y = 5 ∨ y = 8*t+29 ∨ y = 8*t+33 ∨ y = 1 ∨ y = 4*t+21 ∨ y = 4*t+13 ∨ y = 4*t+17 := by omega
    rcases hs with h | h | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact FB1_hit (6*t+27+2*((8*t+25-y)/4))
    · exact FB1_hit (6*t+28+2*((y-(9))/4))
    · exact FB1_hit (1)
    · exact FB1_hit (2)
    · exact FB1_hit (6)
    · exact FB1_hit (7)
    · exact FB1_hit (8*t+29)
    · exact FB1_hit (8*t+30)
    · exact FB1_hit (8*t+31)
  · have hs : 8 ≤ y ∧ y ≤ 4*t+16 ∨ 4*t+18 ≤ y ∧ y+2 ≤ 8*t+28 ∨ y = 6 ∨ y = 2 ∨ y = 8*t+30 := by omega
    rcases hs with h | h | rfl | rfl | rfl
    · exact FB1_hit (8+(4*t+16-y))
    · exact FB1_hit (9+(y-(4*t+18)))
    · exact FB1_hit (4*t+18)
    · exact FB1_hit (4*t+21)
    · exact FB1_hit (4*t+22)
  · have hs : 15 ≤ y ∧ y ≤ 4*t+11 ∨ 4*t+23 ≤ y ∧ y+4 ≤ 8*t+23 ∨ y = 8*t+31 ∨ y = 3 ∨ y = 8*t+27 ∨ y = 11 ∨ y = 8*t+23 ∨ y = 7 ∨ y = 4*t+15 ∨ y = 4*t+19 := by omega
    rcases hs with h | h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact FB1_hit (4*t+24+2*((4*t+11-y)/4))
    · exact FB1_hit (4*t+25+2*((y-(4*t+23))/4))
    · exact FB1_hit (3)
    · exact FB1_hit (4)
    · exact FB1_hit (5)
    · exact FB1_hit (6*t+24)
    · exact FB1_hit (6*t+25)
    · exact FB1_hit (6*t+26)
    · exact FB1_hit (8*t+32)
    · exact FB1_hit (8*t+33)

set_option maxHeartbeats 7500000 in
lemma FB1_sum (t : ℕ) : ∑ k ∈ Ico 1 (8*t+33), (1:ℚ) / ((FB1_f t k : ℚ) + (FB1_f t (k+1) : ℚ)) = 1 := by
  simp only [← Nat.cast_add]
  change A322070.total (FB1_f t) 1 (8*t+33) = 1
  open A322070 in
    rw [edge (8*t+34), edge (16*t+60), edge (8*t+34),
      edge (8*t+30), edge (16*t+60), edge (8*t+34),
      edge (4*t+17), pairRun (4*t+18) (2*t+5) (8*t+34) (8*t+32), edge (8*t+34),
      edge (16*t+60), edge (8*t+34), edge (8*t+32),
      edge (8*t+34), edge (4*t+15), pairRun (6*t+24) (t) (8*t+34) (8*t+30),
      edge (8*t+34), edge (8*t+30), edge (8*t+32),
      pairRun (8*t+29) (t+1) (8*t+34) (8*t+30), edge (8*t+34), edge (8*t+30),
      edge (8*t+32), edge (8*t+34), donePath]
  · unfold q
    push_cast
    field_simp
    ring
  all_goals first | omega | (intro j hj; exact FB1_eval) | exact FB1_eval

lemma FB1_main (t : ℕ) : A322070.Good (8*t+33) :=
  A322070.finish (8*t+33) (FB1_f t) (FB1_surj t) (FB1_ends t) (FB1_sum t)

def FB5_f (t k : ℕ) : ℕ :=
    if k < 2 then 5 else
    if k < 3 then 8*t+25 else
    if k < 4 then 8*t+27 else
    if k < 5 then 3 else
    if k < 6 then 8*t+23 else
    if k < 7 then 8*t+29 else
    if k < 8 then 1 else
    if k < 4*t+16 then (if (k-8)%2 = 0 then 4*t+14-2*((k-8)/2) else 4*t+16+2*((k-8)/2)) else
    if k < 4*t+17 then 6 else
    if k < 4*t+18 then 8*t+24 else
    if k < 4*t+19 then 8*t+28 else
    if k < 4*t+20 then 2 else
    if k < 4*t+21 then 8*t+26 else
    if k < 4*t+22 then 4 else
    if k < 6*t+22 then (if (k-(4*t+22))%2 = 0 then 4*t+9-4*((k-(4*t+22))/2) else 4*t+21+4*((k-(4*t+22))/2)) else
    if k < 6*t+23 then 9 else
    if k < 6*t+24 then 8*t+21 else
    if k < 6*t+25 then 7 else
    if k < 8*t+25 then (if (k-(6*t+25))%2 = 0 then 8*t+19-4*((k-(6*t+25))/2) else 11+4*((k-(6*t+25))/2)) else
    if k < 8*t+26 then 4*t+19 else
    if k < 8*t+27 then 4*t+11 else
    if k < 8*t+28 then 4*t+15 else
    if k < 8*t+29 then 4*t+13 else
    4*t+17

lemma FB5_eval {P : Prop}
    (h : P := by simp (disch := omega) only [FB5_f, if_pos, if_neg] <;> (first | omega | split_ifs <;> omega)) :
    P := h

lemma FB5_hit {t y : ℕ} (k : ℕ)
    (h : 1 ≤ k ∧ k ≤ 8*t+29 ∧ FB5_f t k = y := by
      refine ⟨by omega, by omega, ?_⟩
      exact FB5_eval) :
    ∃ k, 1 ≤ k ∧ k ≤ 8*t+29 ∧ FB5_f t k = y := ⟨k,h⟩

lemma FB5_ends (t : ℕ) : FB5_f t 1 < FB5_f t (8*t+29) := FB5_eval

set_option maxHeartbeats 7500000 in
lemma FB5_surj (t : ℕ) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 8*t+29) :
    ∃ k, 1 ≤ k ∧ k ≤ 8*t+29 ∧ FB5_f t k = y := by
  have r : y%4 = 0 ∨ y%4 = 1 ∨ y%4 = 2 ∨ y%4 = 3 := by omega
  rcases r with r | r | r | r
  · have hs : 8 ≤ y ∧ y ≤ 4*t+14 ∨ 4*t+16 ≤ y ∧ y+2 ≤ 8*t+24 ∨ y = 8*t+24 ∨ y = 8*t+28 ∨ y = 4 := by omega
    rcases hs with h | h | rfl | rfl | rfl
    · exact FB5_hit (8+(4*t+14-y))
    · exact FB5_hit (9+(y-(4*t+16)))
    · exact FB5_hit (4*t+17)
    · exact FB5_hit (4*t+18)
    · exact FB5_hit (4*t+21)
  · have hs : 13 ≤ y ∧ y ≤ 4*t+9 ∨ 4*t+21 ≤ y ∧ y+4 ≤ 8*t+21 ∨ y = 5 ∨ y = 8*t+25 ∨ y = 8*t+29 ∨ y = 1 ∨ y = 9 ∨ y = 8*t+21 ∨ y = 4*t+13 ∨ y = 4*t+17 := by omega
    rcases hs with h | h | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact FB5_hit (4*t+22+2*((4*t+9-y)/4))
    · exact FB5_hit (4*t+23+2*((y-(4*t+21))/4))
    · exact FB5_hit (1)
    · exact FB5_hit (2)
    · exact FB5_hit (6)
    · exact FB5_hit (7)
    · exact FB5_hit (6*t+22)
    · exact FB5_hit (6*t+23)
    · exact FB5_hit (8*t+28)
    · exact FB5_hit (8*t+29)
  · have hs : 8 ≤ y ∧ y ≤ 4*t+14 ∨ 4*t+16 ≤ y ∧ y+2 ≤ 8*t+24 ∨ y = 6 ∨ y = 2 ∨ y = 8*t+26 := by omega
    rcases hs with h | h | rfl | rfl | rfl
    · exact FB5_hit (8+(4*t+14-y))
    · exact FB5_hit (9+(y-(4*t+16)))
    · exact FB5_hit (4*t+16)
    · exact FB5_hit (4*t+19)
    · exact FB5_hit (4*t+20)
  · have hs : 4*t+23 ≤ y ∧ y ≤ 8*t+19 ∨ 11 ≤ y ∧ y+4 ≤ 4*t+11 ∨ y = 8*t+27 ∨ y = 3 ∨ y = 8*t+23 ∨ y = 7 ∨ y = 4*t+19 ∨ y = 4*t+11 ∨ y = 4*t+15 := by omega
    rcases hs with h | h | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact FB5_hit (6*t+25+2*((8*t+19-y)/4))
    · exact FB5_hit (6*t+26+2*((y-(11))/4))
    · exact FB5_hit (3)
    · exact FB5_hit (4)
    · exact FB5_hit (5)
    · exact FB5_hit (6*t+24)
    · exact FB5_hit (8*t+25)
    · exact FB5_hit (8*t+26)
    · exact FB5_hit (8*t+27)

set_option maxHeartbeats 7500000 in
lemma FB5_sum (t : ℕ) : ∑ k ∈ Ico 1 (8*t+29), (1:ℚ) / ((FB5_f t k : ℚ) + (FB5_f t (k+1) : ℚ)) = 1 := by
  simp only [← Nat.cast_add]
  change A322070.total (FB5_f t) 1 (8*t+29) = 1
  open A322070 in
    rw [edge (8*t+30), edge (16*t+52), edge (8*t+30),
      edge (8*t+26), edge (16*t+52), edge (8*t+30),
      edge (4*t+15), pairRun (4*t+16) (2*t+4) (8*t+30) (8*t+28), edge (8*t+30),
      edge (16*t+52), edge (8*t+30), edge (8*t+28),
      edge (8*t+30), edge (4*t+13), pairRun (6*t+22) (t) (8*t+30) (8*t+26),
      edge (8*t+30), edge (8*t+28), edge (8*t+26),
      pairRun (8*t+25) (t) (8*t+30) (8*t+26), edge (8*t+30), edge (8*t+26),
      edge (8*t+28), edge (8*t+30), donePath]
  · unfold q
    push_cast
    field_simp
    ring
  all_goals first | omega | (intro j hj; exact FB5_eval) | exact FB5_eval

lemma FB5_main (t : ℕ) : A322070.Good (8*t+29) :=
  A322070.finish (8*t+29) (FB5_f t) (FB5_surj t) (FB5_ends t) (FB5_sum t)

def FC_f (t k : ℕ) : ℕ :=
    if k < 2 then 3 else
    if k < 3 then 4*t+16 else
    if k < 4 then 4*t+22 else
    if k < 5 then 4*t+18 else
    if k < 6 then 4*t+20 else
    if k < 4*t+6 then (if (k-6)%4 = 0 then 4*t+8-4*((k-6)/4) else if (k-6)%4 = 1 then 11+4*((k-6)/4) else if (k-6)%4 = 2 then 4*t+9-4*((k-6)/4) else 10+4*((k-6)/4)) else
    if k < 4*t+7 then 8 else
    if k < 4*t+8 then 4*t+11 else
    if k < 4*t+9 then 9 else
    if k < 4*t+10 then 4*t+10 else
    if k < 4*t+11 then 4 else
    if k < 4*t+12 then 4*t+15 else
    if k < 4*t+13 then 5 else
    if k < 4*t+14 then 4*t+14 else
    if k < 4*t+15 then 6 else
    if k < 4*t+16 then 4*t+13 else
    if k < 4*t+17 then 1 else
    if k < 4*t+18 then 4*t+19 else
    if k < 4*t+19 then 4*t+21 else
    if k < 4*t+20 then 4*t+17 else
    if k < 4*t+21 then 2 else
    if k < 4*t+22 then 4*t+12 else
    7

lemma FC_eval {P : Prop}
    (h : P := by simp (disch := omega) only [FC_f, if_pos, if_neg] <;> (first | omega | split_ifs <;> omega)) :
    P := h

lemma FC_hit {t y : ℕ} (k : ℕ)
    (h : 1 ≤ k ∧ k ≤ 4*t+22 ∧ FC_f t k = y := by
      refine ⟨by omega, by omega, ?_⟩
      exact FC_eval) :
    ∃ k, 1 ≤ k ∧ k ≤ 4*t+22 ∧ FC_f t k = y := ⟨k,h⟩

lemma FC_ends (t : ℕ) : FC_f t 1 < FC_f t (4*t+22) := FC_eval

set_option maxHeartbeats 7500000 in
lemma FC_surj (t : ℕ) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 4*t+22) :
    ∃ k, 1 ≤ k ∧ k ≤ 4*t+22 ∧ FC_f t k = y := by
  have r : y%4 = 0 ∨ y%4 = 1 ∨ y%4 = 2 ∨ y%4 = 3 := by omega
  rcases r with r | r | r | r
  · have hs : 12 ≤ y ∧ y ≤ 4*t+8 ∨ y = 4*t+16 ∨ y = 4*t+20 ∨ y = 8 ∨ y = 4 ∨ y = 4*t+12 := by omega
    rcases hs with h | rfl | rfl | rfl | rfl | rfl
    · exact FC_hit (6+(4*t+8-y))
    · exact FC_hit (2)
    · exact FC_hit (5)
    · exact FC_hit (4*t+6)
    · exact FC_hit (4*t+10)
    · exact FC_hit (4*t+21)
  · have hs : 13 ≤ y ∧ y ≤ 4*t+9 ∨ y = 9 ∨ y = 5 ∨ y = 4*t+13 ∨ y = 1 ∨ y = 4*t+21 ∨ y = 4*t+17 := by omega
    rcases hs with h | rfl | rfl | rfl | rfl | rfl | rfl
    · exact FC_hit (8+(4*t+9-y))
    · exact FC_hit (4*t+8)
    · exact FC_hit (4*t+12)
    · exact FC_hit (4*t+15)
    · exact FC_hit (4*t+16)
    · exact FC_hit (4*t+18)
    · exact FC_hit (4*t+19)
  · have hs : 10 ≤ y ∧ y+4 ≤ 4*t+10 ∨ y = 4*t+22 ∨ y = 4*t+18 ∨ y = 4*t+10 ∨ y = 4*t+14 ∨ y = 6 ∨ y = 2 := by omega
    rcases hs with h | rfl | rfl | rfl | rfl | rfl | rfl
    · exact FC_hit (9+(y-(10)))
    · exact FC_hit (3)
    · exact FC_hit (4)
    · exact FC_hit (4*t+9)
    · exact FC_hit (4*t+13)
    · exact FC_hit (4*t+14)
    · exact FC_hit (4*t+20)
  · have hs : 11 ≤ y ∧ y+4 ≤ 4*t+11 ∨ y = 3 ∨ y = 4*t+11 ∨ y = 4*t+15 ∨ y = 4*t+19 ∨ y = 7 := by omega
    rcases hs with h | rfl | rfl | rfl | rfl | rfl
    · exact FC_hit (7+(y-(11)))
    · exact FC_hit (1)
    · exact FC_hit (4*t+7)
    · exact FC_hit (4*t+11)
    · exact FC_hit (4*t+17)
    · exact FC_hit (4*t+22)

set_option maxHeartbeats 7500000 in
lemma FC_sum (t : ℕ) : ∑ k ∈ Ico 1 (4*t+22), (1:ℚ) / ((FC_f t k : ℚ) + (FC_f t (k+1) : ℚ)) = 1 := by
  simp only [← Nat.cast_add]
  change A322070.total (FC_f t) 1 (4*t+22) = 1
  open A322070 in
    rw [edge (4*t+19), edge (8*t+38), edge (8*t+40),
      edge (8*t+38), edge (8*t+28), quadRun (4*t+6) (t) (4*t+19) (4*t+20) (4*t+19) (4*t+14),
      edge (4*t+19), edge (4*t+20), edge (4*t+19),
      edge (4*t+14), edge (4*t+19), edge (4*t+20),
      edge (4*t+19), edge (4*t+20), edge (4*t+19),
      edge (4*t+14), edge (4*t+20), edge (8*t+40),
      edge (8*t+38), edge (4*t+19), edge (4*t+14),
      edge (4*t+19), donePath]
  · unfold q
    push_cast
    field_simp
    ring
  all_goals first | omega | (intro j hj; exact FC_eval) | exact FC_eval

lemma FC_main (t : ℕ) : A322070.Good (4*t+22) :=
  A322070.finish (4*t+22) (FC_f t) (FC_surj t) (FC_ends t) (FC_sum t)

def FD_f (t k : ℕ) : ℕ :=
    if k < 4*t+1 then (if (k-1)%4 = 0 then 10+4*((k-1)/4) else if (k-1)%4 = 1 then 4*t+9-4*((k-1)/4) else if (k-1)%4 = 2 then 11+4*((k-1)/4) else 4*t+8-4*((k-1)/4)) else
    if k < 4*t+2 then 4*t+10 else
    if k < 4*t+3 then 9 else
    if k < 4*t+4 then 4*t+11 else
    if k < 4*t+5 then 8 else
    if k < 4*t+6 then 4*t+12 else
    if k < 4*t+7 then 7 else
    if k < 4*t+8 then 4*t+13 else
    if k < 4*t+9 then 6 else
    if k < 4*t+10 then 4*t+14 else
    if k < 4*t+11 then 5 else
    if k < 4*t+12 then 4*t+17 else
    if k < 4*t+13 then 2 else
    if k < 4*t+14 then 4*t+20 else
    if k < 4*t+15 then 4*t+18 else
    if k < 4*t+16 then 4 else
    if k < 4*t+17 then 4*t+15 else
    if k < 4*t+18 then 4*t+23 else
    if k < 4*t+19 then 4*t+21 else
    if k < 4*t+20 then 1 else
    if k < 4*t+21 then 4*t+19 else
    if k < 4*t+22 then 3 else
    if k < 4*t+23 then 4*t+16 else
    4*t+22

lemma FD_eval {P : Prop}
    (h : P := by simp (disch := omega) only [FD_f, if_pos, if_neg] <;> (first | omega | split_ifs <;> omega)) :
    P := h

lemma FD_hit {t y : ℕ} (k : ℕ)
    (h : 1 ≤ k ∧ k ≤ 4*t+23 ∧ FD_f t k = y := by
      refine ⟨by omega, by omega, ?_⟩
      exact FD_eval) :
    ∃ k, 1 ≤ k ∧ k ≤ 4*t+23 ∧ FD_f t k = y := ⟨k,h⟩

lemma FD_ends (t : ℕ) : FD_f t 1 < FD_f t (4*t+23) := FD_eval

set_option maxHeartbeats 7500000 in
lemma FD_surj (t : ℕ) (y : ℕ) (h1 : 1 ≤ y) (h2 : y ≤ 4*t+23) :
    ∃ k, 1 ≤ k ∧ k ≤ 4*t+23 ∧ FD_f t k = y := by
  have r : y%4 = 0 ∨ y%4 = 1 ∨ y%4 = 2 ∨ y%4 = 3 := by omega
  rcases r with r | r | r | r
  · have hs : 12 ≤ y ∧ y ≤ 4*t+8 ∨ y = 8 ∨ y = 4*t+12 ∨ y = 4*t+20 ∨ y = 4 ∨ y = 4*t+16 := by omega
    rcases hs with h | rfl | rfl | rfl | rfl | rfl
    · exact FD_hit (4+(4*t+8-y))
    · exact FD_hit (4*t+4)
    · exact FD_hit (4*t+5)
    · exact FD_hit (4*t+13)
    · exact FD_hit (4*t+15)
    · exact FD_hit (4*t+22)
  · have hs : 13 ≤ y ∧ y ≤ 4*t+9 ∨ y = 9 ∨ y = 4*t+13 ∨ y = 5 ∨ y = 4*t+17 ∨ y = 4*t+21 ∨ y = 1 := by omega
    rcases hs with h | rfl | rfl | rfl | rfl | rfl | rfl
    · exact FD_hit (2+(4*t+9-y))
    · exact FD_hit (4*t+2)
    · exact FD_hit (4*t+7)
    · exact FD_hit (4*t+10)
    · exact FD_hit (4*t+11)
    · exact FD_hit (4*t+18)
    · exact FD_hit (4*t+19)
  · have hs : 10 ≤ y ∧ y+4 ≤ 4*t+10 ∨ y = 4*t+10 ∨ y = 6 ∨ y = 4*t+14 ∨ y = 2 ∨ y = 4*t+18 ∨ y = 4*t+22 := by omega
    rcases hs with h | rfl | rfl | rfl | rfl | rfl | rfl
    · exact FD_hit (1+(y-(10)))
    · exact FD_hit (4*t+1)
    · exact FD_hit (4*t+8)
    · exact FD_hit (4*t+9)
    · exact FD_hit (4*t+12)
    · exact FD_hit (4*t+14)
    · exact FD_hit (4*t+23)
  · have hs : 11 ≤ y ∧ y+4 ≤ 4*t+11 ∨ y = 4*t+11 ∨ y = 7 ∨ y = 4*t+15 ∨ y = 4*t+23 ∨ y = 4*t+19 ∨ y = 3 := by omega
    rcases hs with h | rfl | rfl | rfl | rfl | rfl | rfl
    · exact FD_hit (3+(y-(11)))
    · exact FD_hit (4*t+3)
    · exact FD_hit (4*t+6)
    · exact FD_hit (4*t+16)
    · exact FD_hit (4*t+17)
    · exact FD_hit (4*t+20)
    · exact FD_hit (4*t+21)

set_option maxHeartbeats 7500000 in
lemma FD_sum (t : ℕ) : ∑ k ∈ Ico 1 (4*t+23), (1:ℚ) / ((FD_f t k : ℚ) + (FD_f t (k+1) : ℚ)) = 1 := by
  simp only [← Nat.cast_add]
  change A322070.total (FD_f t) 1 (4*t+23) = 1
  open A322070 in
    rw [quadRun (4*t+1) (t) (4*t+19) (4*t+20) (4*t+19) (4*t+22), edge (4*t+19), edge (4*t+20),
      edge (4*t+19), edge (4*t+20), edge (4*t+19),
      edge (4*t+20), edge (4*t+19), edge (4*t+20),
      edge (4*t+19), edge (4*t+22), edge (4*t+19),
      edge (4*t+22), edge (8*t+38), edge (4*t+22),
      edge (4*t+19), edge (8*t+38), edge (8*t+44),
      edge (4*t+22), edge (4*t+20), edge (4*t+22),
      edge (4*t+19), edge (8*t+38), donePath]
  · unfold q
    push_cast
    field_simp
    ring
  all_goals first | omega | (intro j hj; exact FD_eval) | exact FD_eval

lemma FD_main (t : ℕ) : A322070.Good (4*t+23) :=
  A322070.finish (4*t+23) (FD_f t) (FD_surj t) (FD_ends t) (FD_sum t)

namespace A322070

/-- The ordering given by a list: `lf L k` is the `k`-th entry (1-based). -/
def lf (L : List ℕ) (k : ℕ) : ℕ := L.getD (k - 1) 0

/-- A small case from an explicit ordering, with every hypothesis in kernel-decidable form. -/
lemma good_of_list (n : ℕ) (L : List ℕ)
    (hsurj : ∀ y < n + 1, 1 ≤ y → ∃ k < n + 1, 1 ≤ k ∧ lf L k = y := by decide +kernel)
    (hends : lf L 1 < lf L n := by decide +kernel)
    (hsum : ∑ k ∈ Ico 1 n, (1:ℚ) / ((lf L k : ℚ) + (lf L (k+1) : ℚ)) = 1 := by decide +kernel) : Good n :=
  finish n (lf L)
    (λ y h1 h2 ↦ by
      obtain ⟨k, hk, hk1, hk2⟩ := hsurj y (by omega) h1
      exact ⟨k, hk1, by omega, hk2⟩)
    hends hsum

end A322070

open A322070

theorem OMA.solution : type_of% @OMA.S_oeis_a322070.main := by
  intro n hn
  change Good n
  by_cases h : n = 7
  · subst n
    exact good_of_list 7 [4, 5, 7, 2, 1, 3, 6]
  by_cases h : n = 9
  · subst n
    exact good_of_list 9 [1, 2, 6, 4, 8, 7, 5, 3, 9]
  by_cases h : n = 10
  · subst n
    exact good_of_list 10 [6, 10, 2, 3, 5, 7, 9, 1, 4, 8]
  by_cases h : n = 11
  · subst n
    exact good_of_list 11 [10, 6, 2, 8, 4, 1, 9, 3, 7, 5, 11]
  by_cases h : n = 13
  · subst n
    exact good_of_list 13 [6, 8, 12, 2, 5, 11, 9, 1, 7, 13, 3, 4, 10]
  by_cases h : n = 14
  · subst n
    exact good_of_list 14 [8, 10, 14, 2, 7, 1, 11, 13, 5, 4, 12, 6, 3, 9]
  by_cases h : n = 15
  · subst n
    exact good_of_list 15 [5, 13, 7, 2, 10, 14, 4, 6, 3, 15, 9, 11, 1, 8, 12]
  by_cases h : n = 17
  · subst n
    exact good_of_list 17 [4, 7, 9, 13, 15, 1, 10, 6, 5, 17, 11, 3, 8, 14, 2, 12, 16]
  by_cases h : n = 18
  · subst n
    exact good_of_list 18 [3, 12, 18, 14, 16, 4, 11, 5, 10, 6, 9, 1, 15, 17, 13, 2, 8, 7]
  by_cases h : n = 19
  · subst n
    exact good_of_list 19 [3, 15, 13, 1, 12, 6, 7, 19, 17, 11, 2, 16, 10, 18, 8, 5, 9, 4, 14]
  by_cases h : n = 21
  · subst n
    exact good_of_list 21 [10, 5, 19, 11, 4, 20, 12, 18, 6, 9, 21, 3, 13, 2, 14, 1, 15, 17, 7, 8, 16]
  by_cases h : n = 25
  · subst n
    exact good_of_list 25 [5, 21, 23, 3, 19, 25, 1, 12, 14, 10, 16, 8, 18, 6, 20, 24, 2, 22, 4, 7, 17, 9, 13, 11, 15]
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, n = 4*t+8 := ⟨(n-8)/4, by omega⟩
    exact FA_main t
  · have h8 : n % 8 = 1 ∨ n % 8 = 5 := by omega
    rcases h8 with h' | h'
    · obtain ⟨t, rfl⟩ : ∃ t, n = 8*t+33 := ⟨(n-33)/8, by omega⟩
      exact FB1_main t
    · obtain ⟨t, rfl⟩ : ∃ t, n = 8*t+29 := ⟨(n-29)/8, by omega⟩
      exact FB5_main t
  · obtain ⟨t, rfl⟩ : ∃ t, n = 4*t+22 := ⟨(n-22)/4, by omega⟩
    exact FC_main t
  · obtain ⟨t, rfl⟩ : ∃ t, n = 4*t+23 := ⟨(n-23)/4, by omega⟩
    exact FD_main t
