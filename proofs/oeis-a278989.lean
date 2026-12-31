import OMAStatements.S_oeis_a278989
import Mathlib

/-!
# A278989: proof of Barker's recurrence

Credit: @ivillar (the transfer-matrix method follows the proof of the sibling entry A278988 by
the same account)

A transfer-matrix argument. The state of a word records how often each of the four letters
occurs, capped at 2; appending a letter to a word in standard order keeps it in standard order
exactly when the previous letter already occurs, and updates the state in a fixed way. This gives
linear recurrences for the numbers N(n, s) of standard words with state s (81 states). At each state, loops are exactly the allowed
letters which have already occurred twice. All non-loop transitions strictly increase the
rank defined below, ordered first by loop count and then by the number of distinct letters.
Subtracting the loop count times a sequence from its shift successively eliminates each
rank. The resulting operator is E^5 (E-1)^4 (E-2)^3 (E-3)^2 (E-4), where E is the shift.
-/

namespace OMAA278989Helpers

open OMA.S_oeis_a278989 Finset

instance decStd {n : ℕ} : DecidablePred (StdOrder (n := n)) := fun w => by
  unfold StdOrder
  infer_instance

/-- Number of occurrences of the letter `c`. -/
def cnt {n : ℕ} (w : Fin n → Fin 4) (c : Fin 4) : ℕ := #(univ.filter fun i => w i = c)

/-- The state of a word: the numbers of occurrences of the four letters, capped at 2. -/
def st {n : ℕ} (w : Fin n → Fin 4) : ℕ × ℕ × ℕ × ℕ :=
  (min (cnt w 0) 2, min (cnt w 1) 2, min (cnt w 2) 2, min (cnt w 3) 2)

/-- Number of words of length `n` in standard order with state `s`. -/
def N (n : ℕ) (s : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  #(univ.filter fun w : Fin n → Fin 4 => StdOrder w ∧ st w = s)

/-- Appending the letter `x` is allowed in a standard word of state `s`. -/
def okc (s : ℕ × ℕ × ℕ × ℕ) (x : ℕ) : Prop :=
  x = 0 ∨ (x = 1 ∧ 1 ≤ s.1) ∨ (x = 2 ∧ 1 ≤ s.2.1) ∨ (x = 3 ∧ 1 ≤ s.2.2.1)

instance : ∀ s x, Decidable (okc s x) := fun s x => by unfold okc; infer_instance

/-- The state after appending the letter `x`. -/
def step (s : ℕ × ℕ × ℕ × ℕ) (x : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (if x = 0 then min (s.1 + 1) 2 else s.1, if x = 1 then min (s.2.1 + 1) 2 else s.2.1,
    if x = 2 then min (s.2.2.1 + 1) 2 else s.2.2.1,
    if x = 3 then min (s.2.2.2 + 1) 2 else s.2.2.2)

/-- The possible states. -/
def T : Finset (ℕ × ℕ × ℕ × ℕ) := range 3 ×ˢ range 3 ×ˢ range 3 ×ˢ range 3

theorem cnt_snoc {n : ℕ} (v : Fin n → Fin 4) (x c : Fin 4) :
    cnt (Fin.snoc v x : Fin (n + 1) → Fin 4) c = cnt v c + if x = c then 1 else 0 := by
  unfold cnt
  rw [card_filter, card_filter, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem cnt_pos {n : ℕ} (v : Fin n → Fin 4) (c : Fin 4) : 0 < cnt v c ↔ ∃ j, v j = c := by
  unfold cnt
  rw [card_pos, filter_nonempty_iff]
  simp

theorem std_snoc {n : ℕ} (v : Fin n → Fin 4) (x : Fin 4) :
    StdOrder (Fin.snoc v x : Fin (n + 1) → Fin 4) ↔
      StdOrder v ∧ (x ≠ 0 → ∃ j, (v j : ℕ) + 1 = x) := by
  unfold StdOrder
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  apply and_congr
  · apply forall_congr'
    intro i
    apply imp_congr_right
    intro _
    rw [Fin.exists_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_castSucc_iff]
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact h
      · exact absurd h (not_lt.mpr (Fin.castSucc_lt_last i).le)
    · exact Or.inl
  · apply imp_congr_right
    intro _
    rw [Fin.exists_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_last, true_and,
      lt_self_iff_false, false_and, or_false]

theorem ok_iff {n : ℕ} (v : Fin n → Fin 4) (x : Fin 4) :
    (x ≠ 0 → ∃ j, (v j : ℕ) + 1 = x) ↔ okc (st v) (x : ℕ) := by
  have A : (∃ j, (v j : ℕ) + 1 = (x : ℕ)) ↔
      ((x : ℕ) = 1 ∧ 0 < cnt v 0) ∨ ((x : ℕ) = 2 ∧ 0 < cnt v 1) ∨
        ((x : ℕ) = 3 ∧ 0 < cnt v 2) := by
    rw [cnt_pos, cnt_pos, cnt_pos]
    constructor
    · rintro ⟨j, hj⟩
      have hx := x.isLt
      have hv := (v j).isLt
      rcases (show (v j : ℕ) = 0 ∨ (v j : ℕ) = 1 ∨ (v j : ℕ) = 2 by omega) with h | h | h
      · exact Or.inl ⟨by omega, j, Fin.ext (by rw [h]; rfl)⟩
      · exact Or.inr (Or.inl ⟨by omega, j, Fin.ext (by rw [h]; rfl)⟩)
      · exact Or.inr (Or.inr ⟨by omega, j, Fin.ext (by rw [h]; rfl)⟩)
    · rintro (⟨hx, j, hj⟩ | ⟨hx, j, hj⟩ | ⟨hx, j, hj⟩)
      · exact ⟨j, by rw [hj, hx]; rfl⟩
      · exact ⟨j, by rw [hj, hx]; rfl⟩
      · exact ⟨j, by rw [hj, hx]; rfl⟩
  have B : x = 0 ↔ (x : ℕ) = 0 := Fin.ext_iff
  unfold okc st
  simp only [ne_eq, A, B]
  have := x.isLt
  omega

theorem st_snoc {n : ℕ} (v : Fin n → Fin 4) (x : Fin 4) :
    st (Fin.snoc v x : Fin (n + 1) → Fin 4) = step (st v) (x : ℕ) := by
  unfold st step
  rw [cnt_snoc, cnt_snoc, cnt_snoc, cnt_snoc]
  fin_cases x <;> simp <;> omega

theorem st_mem {n : ℕ} (v : Fin n → Fin 4) : st v ∈ T := by
  unfold st T
  simp only [mem_product, mem_range]
  omega

theorem trans (n : ℕ) (s : ℕ × ℕ × ℕ × ℕ) :
    N (n + 1) s = ∑ x ∈ range 4, ∑ t ∈ T, if okc t x ∧ step t x = s then N n t else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun x => ∑ t ∈ T, if okc t x ∧ step t x = s then N n t else 0)]
  let e : Fin 4 × (Fin n → Fin 4) ≃ (Fin (n + 1) → Fin 4) :=
    { toFun := fun p => Fin.snoc p.2 p.1
      invFun := fun w => (w (Fin.last n), Fin.init w)
      left_inv := fun p => by simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun w => Fin.snoc_init_self w }
  unfold N
  rw [card_filter, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hR : ∀ t, (if okc t (x : ℕ) ∧ step t (x : ℕ) = s then
      #(univ.filter fun v : Fin n → Fin 4 => StdOrder v ∧ st v = t) else 0) =
      ∑ v : Fin n → Fin 4, if (okc t (x : ℕ) ∧ step t (x : ℕ) = s) ∧ (StdOrder v ∧ st v = t)
        then 1 else 0 := by
    intro t
    split_ifs with h
    · rw [card_filter]
      exact Finset.sum_congr rfl fun v _ => by simp [h]
    · simp [h]
  rw [Finset.sum_congr rfl fun t _ => hR t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hl : (e (x, v)) = (Fin.snoc v x : Fin (n + 1) → Fin 4) := rfl
  rw [hl, Finset.sum_eq_single (st v)]
  · simp only [std_snoc, ok_iff, st_snoc]
    by_cases h1 : StdOrder v <;> by_cases h2 : okc (st v) (x : ℕ) <;>
      by_cases h3 : step (st v) (x : ℕ) = s <;> simp [h1, h2, h3]
  · intro t _ ht
    rw [if_neg]
    rintro ⟨-, -, h⟩
    exact ht h.symm
  · intro h
    exact absurd (st_mem v) h

/-- The states with no letter occurring exactly once. -/
def good (s : ℕ × ℕ × ℕ × ℕ) : Prop := s.1 ≠ 1 ∧ s.2.1 ≠ 1 ∧ s.2.2.1 ≠ 1 ∧ s.2.2.2 ≠ 1

instance : DecidablePred good := fun s => by unfold good; infer_instance

theorem rep_iff {n : ℕ} (w : Fin n → Fin 4) : Repeated w ↔ good (st w) := by
  have h0 := cnt_pos w 0
  have h1 := cnt_pos w 1
  have h2 := cnt_pos w 2
  have h3 := cnt_pos w 3
  unfold Repeated good st
  simp only
  constructor
  · intro h
    have e0 := h 0
    have e1 := h 1
    have e2 := h 2
    have e3 := h 3
    rw [← h0] at e0
    rw [← h1] at e1
    rw [← h2] at e2
    rw [← h3] at e3
    unfold cnt at h0 h1 h2 h3
    simp only [cnt] at *
    omega
  · intro h c hc
    fin_cases c
    · have := h0.mpr hc
      unfold cnt at this h
      simp only [Fin.zero_eta, Fin.isValue] at *
      omega
    · have := h1.mpr hc
      unfold cnt at this h
      simp only [Fin.mk_one, Fin.isValue] at *
      omega
    · have := h2.mpr hc
      unfold cnt at this h
      simp only [Fin.reduceFinMk, Fin.isValue] at *
      omega
    · have := h3.mpr hc
      unfold cnt at this h
      simp only [Fin.reduceFinMk, Fin.isValue] at *
      omega

theorem a_eq (n : ℕ) : a n = ∑ t ∈ T, if good t then N n t else 0 := by
  classical
  unfold a
  rw [Fintype.card_subtype]
  have e : (univ.filter fun w : Fin n → Fin 4 => StdOrder w ∧ Repeated w) =
      univ.filter fun w : Fin n → Fin 4 => StdOrder w ∧ good (st w) :=
    filter_congr fun w _ => by rw [rep_iff]
  rw [e, card_eq_sum_card_fiberwise (f := st) (t := T) (fun w _ => st_mem w)]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [filter_filter]
  unfold N
  split_ifs with h
  · congr 1
    apply filter_congr
    intro w _
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 ▸ h⟩, h2⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro w - ⟨⟨-, h1⟩, h2⟩
    exact h (h2 ▸ h1)

abbrev State := ℕ × ℕ × ℕ × ℕ

def loops (s : State) : ℕ := #((range 4).filter fun x => okc s x ∧ step s x = s)

/-- For d loops there are between d and 4 positive counts. The five blocks therefore
have lengths 5, 4, 3, 2 and 1. -/
def rank (s : State) : ℕ :=
  (5 * loops s - loops s * (loops s + 1) / 2) +
  min 1 s.1 + min 1 s.2.1 + min 1 s.2.2.1 + min 1 s.2.2.2

def diagonal (i : ℕ) : ℕ :=
  if i < 5 then 0 else if i < 9 then 1 else if i < 12 then 2 else if i < 14 then 3 else 4

theorem triangular : ∀ s ∈ T, rank s < 15 ∧ loops s = diagonal (rank s) ∧
    ∀ x ∈ range 4, okc s x → step s x ≠ s → rank s < rank (step s x) := by
  decide +kernel

/-- After eliminating the first i ranks. -/
def D : ℕ → ℕ → State → ℤ
  | 0, n, s => N n s
  | i + 1, n, s => D i (n + 1) s - diagonal i * D i n s

theorem advance (i n : ℕ) (s : State) :
    D i (n + 1) s = ∑ x ∈ range 4, ∑ t ∈ T, if okc t x ∧ step t x = s then D i n t else 0 := by
  induction i generalizing n with
  | zero =>
    rw [D, trans]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, D]
  | succ i ih =>
    rw [D, ih, ih, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    split <;> simp [D]

theorem vanish (i n : ℕ) (s : State) (hs : s ∈ T) (hi : rank s < i) : D i n s = 0 := by
  induction i generalizing n s with
  | zero => omega
  | succ i ih =>
    have e : D i (n + 1) s = loops s * D i n s := by
      rw [advance, loops, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x hx => ?_
      refine Finset.sum_eq_single_of_mem s hs ?_
      intro t ht hne
      split
      · next h =>
          have lt := (triangular t ht).2.2 x hx h.1 (by rw [h.2]; exact hne.symm)
          rw [h.2] at lt
          exact ih n t ht (by omega)
      · rfl
    rw [D, e]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h | h
    · rw [(triangular s hs).2.1, h, sub_self]
    · rw [ih n s hs h, mul_zero, mul_zero, sub_self]

end OMAA278989Helpers

open OMAA278989Helpers OMA.S_oeis_a278989 in
theorem OMA.solution : type_of% @OMA.S_oeis_a278989.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
  simp only [a_eq, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s hs => ?_
  split
  · have h := vanish 15 m s hs (triangular s hs).1
    simp [D, diagonal, Nat.add_assoc] at h
    simp
    linear_combination h
  · norm_num
