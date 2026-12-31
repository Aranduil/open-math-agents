import OMAStatements.S_oeis_a270008_c2

/-!
Proof for oeis-a270008-c2 (two-dimensional Rule 5). Known correction: see @pankajarm, pull request #404127 (closed).

Idea: from step 2 on the plane is empty at even steps and full at odd steps. The partial sums follow by induction.
-/

open PowerSeries
open OMA.S_oeis_a270008_c2

namespace OMA.P_oeis_a270008_c2

/-- One step of the rule. -/
def stp (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 5 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))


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

lemma st_succ (n : ℕ) : state 5 (n + 1) = stp (state 5 n) := rfl

def L0 : List (ℤ × ℤ) := [(0, 0)]
def L1 : List (ℤ × ℤ) := [(0, 0)]
def L2 : List (ℤ × ℤ) := []

lemma s0 : state 5 0 = xl false L0 := by
  funext x y
  simp only [state, xl, L0, List.mem_singleton, Prod.mk.injEq, Bool.not_false]
  by_cases h : x = 0 ∧ y = 0 <;> simp [h]
lemma s1 : state 5 1 = xl true L1 := by
  rw [st_succ, s0]
  exact lstep _ _ _ _ 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma s2 : state 5 2 = xl false L2 := by
  rw [st_succ, s1]
  exact lstep _ _ _ _ 1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
lemma st_both (k : ℕ) : state 5 (2 * k + 2) = (fun _ _ => false) ∧ state 5 (2 * k + 3) = (fun _ _ => true) := by
  have o : stp (fun _ _ => false) = fun _ _ => true := by
    funext x y; unfold stp; beta_reduce; decide
  have e : stp (fun _ _ => true) = fun _ _ => false := by
    funext x y; unfold stp; beta_reduce; decide
  induction k with
  | zero =>
    have h : state 5 2 = fun _ _ => false := by
      rw [s2]; funext x y; simp [xl, L2]
    exact ⟨h, by rw [show 2 * 0 + 3 = 2 + 1 by rfl, st_succ, h, o]⟩
  | succ k ih =>
    have h : state 5 (2 * (k + 1) + 2) = fun _ _ => false := by
      rw [show 2 * (k + 1) + 2 = 2 * k + 3 + 1 by ring, st_succ, ih.2, e]
    exact ⟨h, by rw [show 2 * (k + 1) + 3 = 2 * (k + 1) + 2 + 1 by ring, st_succ, h, o]⟩

/-- The number of ON cells in the square at step n. -/
def cnt (n : ℕ) : ℤ := ∑ i ∈ Finset.range (2 * n + 1), ∑ j ∈ Finset.range (2 * n + 1),
  ((state 5 n ((i : ℤ) - n) ((j : ℤ) - n)).toNat : ℤ)

lemma cE (k : ℕ) : cnt (2 * k + 2) = 0 := by
  unfold cnt
  rw [(st_both k).1]
  simp

lemma cO (k : ℕ) : cnt (2 * k + 3) = (16) * (k : ℤ) ^ 2 + (56) * (k : ℤ) + (49) := by
  unfold cnt
  rw [(st_both k).2]
  simp only [Bool.toNat_true, Nat.cast_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast; ring

lemma c0 : cnt 0 = 1 := by
  unfold cnt
  rw [s0]
  decide +kernel
lemma c1 : cnt 1 = 8 := by
  unfold cnt
  rw [s1]
  decide +kernel

lemma cnt_eq (n : ℕ) : countOn 5 n = cnt n := rfl

lemma a_def (n : ℕ) : a (n + 1) = a n + cnt (n + 1) := by
  unfold a
  rw [Finset.sum_range_succ, cnt_eq]
lemma a_zero : a 0 = 1 := by
  unfold a
  rw [Finset.sum_range_one, cnt_eq, c0]

lemma a0 : a 0 = 1 := a_zero
lemma a1 : a 1 = 9 := by rw [a_def, a0, c1]; norm_num

lemma aO (k : ℕ) : 3 * a (2 * k + 1) = (16) * (k : ℤ) ^ 3 + (60) * (k : ℤ) ^ 2 + (71) * (k : ℤ) + (27) := by
  induction k with
  | zero => rw [show 2 * 0 + 1 = 1 by rfl, a1]; norm_num
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by ring, a_def, a_def, show 2 * k + 1 + 1 = 2 * k + 2 by ring,
      show 2 * k + 2 + 1 = 2 * k + 3 by ring, cE, cO, mul_add, mul_add, ih]
    push_cast; ring

lemma aE (k : ℕ) : 3 * a (2 * k + 2) = (16) * (k : ℤ) ^ 3 + (60) * (k : ℤ) ^ 2 + (71) * (k : ℤ) + (27) := by
  rw [show 2 * k + 2 = 2 * k + 1 + 1 by ring, a_def, mul_add, aO, show 2 * k + 1 + 1 = 2 * k + 2 by ring, cE]; ring

lemma a2 : a 2 = 9 := by
  have h : 3 * a 2 = _ := aE 0
  norm_num at h
  linarith
lemma a3 : a 3 = 58 := by
  have h : 3 * a 3 = _ := aO 1
  norm_num at h
  linarith
lemma a4 : a 4 = 58 := by
  have h : 3 * a 4 = _ := aE 1
  norm_num at h
  linarith
lemma a5 : a 5 = 179 := by
  have h : 3 * a 5 = _ := aO 2
  norm_num at h
  linarith
lemma a6 : a 6 = 179 := by
  have h : 3 * a 6 = _ := aE 2
  norm_num at h
  linarith
lemma a7 : a 7 = 404 := by
  have h : 3 * a 7 = _ := aO 3
  norm_num at h
  linarith
lemma rec_shift (t : ℕ) : a (t + 8) = a (t + 7) + 3 * a (t + 6) - 3 * a (t + 5) - 3 * a (t + 4) + 3 * a (t + 3) + a (t + 2) - a (t + 1) := by
  rcases Nat.even_or_odd' t with ⟨k, rfl | rfl⟩
  · have h0 := aE (k + 3)
    rw [show 2 * (k + 3) + 2 = 2 * k + 8 by ring] at h0
    have h1 := aO (k + 3)
    rw [show 2 * (k + 3) + 1 = 2 * k + 7 by ring] at h1
    have h2 := aE (k + 2)
    rw [show 2 * (k + 2) + 2 = 2 * k + 6 by ring] at h2
    have h3 := aO (k + 2)
    rw [show 2 * (k + 2) + 1 = 2 * k + 5 by ring] at h3
    have h4 := aE (k + 1)
    rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring] at h4
    have h5 := aO (k + 1)
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by ring] at h5
    have h6 := aE (k + 0)
    rw [show 2 * (k + 0) + 2 = 2 * k + 2 by ring] at h6
    have h7 := aO (k + 0)
    rw [show 2 * (k + 0) + 1 = 2 * k + 1 by ring] at h7
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    linarith
  · have h0 := aO (k + 4)
    rw [show 2 * (k + 4) + 1 = 2 * k + 1 + 8 by ring] at h0
    have h1 := aE (k + 3)
    rw [show 2 * (k + 3) + 2 = 2 * k + 1 + 7 by ring] at h1
    have h2 := aO (k + 3)
    rw [show 2 * (k + 3) + 1 = 2 * k + 1 + 6 by ring] at h2
    have h3 := aE (k + 2)
    rw [show 2 * (k + 2) + 2 = 2 * k + 1 + 5 by ring] at h3
    have h4 := aO (k + 2)
    rw [show 2 * (k + 2) + 1 = 2 * k + 1 + 4 by ring] at h4
    have h5 := aE (k + 1)
    rw [show 2 * (k + 1) + 2 = 2 * k + 1 + 3 by ring] at h5
    have h6 := aO (k + 1)
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring] at h6
    have h7 := aE (k + 0)
    rw [show 2 * (k + 0) + 2 = 2 * k + 1 + 1 by ring] at h7
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7
    linarith

lemma gf_expand (f : ℤ⟦X⟧) : f * ((1 - X) ^ 4 * (1 + X) ^ 3) = f - C (1 : ℤ) * (f * X) - C (3 : ℤ) * (f * X ^ 2) + C (3 : ℤ) * (f * X ^ 3) + C (3 : ℤ) * (f * X ^ 4) - C (3 : ℤ) * (f * X ^ 5) - C (1 : ℤ) * (f * X ^ 6) + C (1 : ℤ) * (f * X ^ 7) := by
  have h3 : (C (3 : ℤ) : ℤ⟦X⟧) = 3 := map_ofNat C 3
  simp only [h3, map_one]; ring

lemma num_eq : (1 + 8 * X - 3 * X ^ 2 + 25 * X ^ 3 + 3 * X ^ 4 - 2 * X ^ 5 - X ^ 6 + X ^ 7 : ℤ⟦X⟧) = C (1 : ℤ) + C (8 : ℤ) * X - C (3 : ℤ) * X ^ 2 + C (25 : ℤ) * X ^ 3 + C (3 : ℤ) * X ^ 4 - C (2 : ℤ) * X ^ 5 - C (1 : ℤ) * X ^ 6 + C (1 : ℤ) * X ^ 7 := by
  simp only [map_ofNat, map_one, one_mul]

theorem result :
    (∀ n : ℕ, 0 < n → (a n : ℚ) = (9 - 9 * (-1) ^ n + (22 - 24 * (-1) ^ n) * (n : ℚ) - 12 * (-2 + (-1) ^ n)
      * (n : ℚ) ^ 2 + 8 * (n : ℚ) ^ 3) / 12) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 0 → (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 6 * (n : ℚ) ^ 2 - (n : ℚ)) / 6) ∧
    (∀ n : ℕ, 0 < n → n % 2 = 1 → (a n : ℚ) = (4 * (n : ℚ) ^ 3 + 18 * (n : ℚ) ^ 2 + 23 * (n : ℚ) + 9) / 6) ∧
    (∀ n : ℕ, 7 < n → a n = a (n - 1) + 3 * a (n - 2) - 3 * a (n - 3) - 3 * a (n - 4) + 3 * a (n - 5) + a (n
      - 6) - a (n - 7)) ∧
    (PowerSeries.mk a * ((1 - X) ^ 4 * (1 + X) ^ 3) =
      1 + 8 * X - 3 * X ^ 2 + 25 * X ^ 3 + 3 * X ^ 4 - 2 * X ^ 5 - X ^ 6 + X ^ 7) := by
  refine ⟨fun n hn => ?_, fun n hn h2 => ?_, fun n hn h2 => ?_, fun n hn => ?_, ?_⟩
  · have hc : (∃ k, n = 2 * k + 1) ∨ (∃ k, n = 2 * k + 2) := by
      rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
      · by_cases h6 : 1 ≤ q
        · exact Or.inr (⟨q - 1, by omega⟩)
        · omega
      · by_cases h6 : 0 ≤ q
        · exact Or.inl ⟨q - 0, by omega⟩
        · omega
    rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hp : (-1 : ℚ) ^ (2 * k + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
      have h := congrArg (Int.cast : ℤ → ℚ) (aO k)
      push_cast at h ⊢
      rw [hp]
      linarith
    · have hp : (-1 : ℚ) ^ (2 * k + 2) = 1 := by rw [pow_add, pow_mul]; norm_num
      have h := congrArg (Int.cast : ℤ → ℚ) (aE k)
      push_cast at h ⊢
      rw [hp]
      linarith
  · have hc : (∃ k, n = 2 * k + 1) ∨ (∃ k, n = 2 * k + 2) := by
      rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
      · by_cases h6 : 1 ≤ q
        · exact Or.inr (⟨q - 1, by omega⟩)
        · omega
      · by_cases h6 : 0 ≤ q
        · exact Or.inl ⟨q - 0, by omega⟩
        · omega
    rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · omega
    · have h := congrArg (Int.cast : ℤ → ℚ) (aE k)
      push_cast at h ⊢
      linarith
  · have hc : (∃ k, n = 2 * k + 1) ∨ (∃ k, n = 2 * k + 2) := by
      rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
      · by_cases h6 : 1 ≤ q
        · exact Or.inr (⟨q - 1, by omega⟩)
        · omega
      · by_cases h6 : 0 ≤ q
        · exact Or.inl ⟨q - 0, by omega⟩
        · omega
    rcases hc with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h := congrArg (Int.cast : ℤ → ℚ) (aO k)
      push_cast at h ⊢
      linarith
    · omega
  · obtain ⟨t, rfl⟩ : ∃ t, n = t + 8 := ⟨n - 8, by omega⟩
    have h := rec_shift t
    simp only [show t + 8 - 1 = t + 7 by omega, show t + 8 - 2 = t + 6 by omega, show t + 8 - 3 = t + 5 by omega, show t + 8 - 4 = t + 4 by omega, show t + 8 - 5 = t + 3 by omega, show t + 8 - 6 = t + 2 by omega, show t + 8 - 7 = t + 1 by omega]
    linarith
  · rw [gf_expand, num_eq]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X, coeff_mk]
    simp only [coeff_mul_X_pow', coeff_mk]
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | t
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3, a4]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3, a4, a5]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3, a4, a5, a6]
    · simp [coeff_succ_mul_X, coeff_X, coeff_one, a0, a1, a2, a3, a4, a5, a6, a7]
    · have h := rec_shift t
      rw [coeff_succ_mul_X, coeff_mk]
      simp only [if_pos (show 2 ≤ t + 8 by omega), show t + 8 - 2 = t + 6 by omega, if_pos (show 3 ≤ t + 8 by omega), show t + 8 - 3 = t + 5 by omega, if_pos (show 4 ≤ t + 8 by omega), show t + 8 - 4 = t + 4 by omega, if_pos (show 5 ≤ t + 8 by omega), show t + 8 - 5 = t + 3 by omega, if_pos (show 6 ≤ t + 8 by omega), show t + 8 - 6 = t + 2 by omega, if_pos (show 7 ≤ t + 8 by omega), show t + 8 - 7 = t + 1 by omega, show t + 8 - 1 = t + 7 by omega]
      simp
      linarith

end OMA.P_oeis_a270008_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a270008_c2.main :=
  OMA.P_oeis_a270008_c2.result
