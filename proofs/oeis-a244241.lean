import OMAStatements.S_oeis_a244241

namespace OMA.P_oeis_a244241
open OMA.S_oeis_a244241

/-- quadruples (p1, p2, p3, p4) of the four smallest parts in increasing order; the largest part
is p5 = n - p1 - p2 - p3 - p4. For increasing parts, "p_i ≠ i for all i" is the same as
"p_i ≥ i + 1 for all i". -/
def T (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Icc 2 (n / 5) ×ˢ Finset.Icc 3 ((n - 2) / 4) ×ˢ Finset.Icc 4 ((n - 5) / 3) ×ˢ
    Finset.Icc 5 ((n - 9) / 2)).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧
      t.1 + t.2.1 + t.2.2.1 + 2 * t.2.2.2 ≤ n ∧ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 + 6 ≤ n)

lemma mem_T {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ T n ↔ 2 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ 3 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ 4 ≤ t.2.2.1 ∧
      t.2.2.1 ≤ t.2.2.2 ∧ 5 ≤ t.2.2.2 ∧ t.1 + t.2.1 + t.2.2.1 + 2 * t.2.2.2 ≤ n ∧
      t.1 + t.2.1 + t.2.2.1 + t.2.2.2 + 6 ≤ n := by
  simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor <;> intro h <;> omega

lemma sorted5 {n : ℕ} (p : n.Partition) (h : Multiset.card p.parts = 5) :
    ∃ x0 x1 x2 x3 x4, p.parts.sort (· ≤ ·) = [x0, x1, x2, x3, x4] ∧ 0 < x0 ∧ x0 ≤ x1 ∧ x1 ≤ x2 ∧
      x2 ≤ x3 ∧ x3 ≤ x4 ∧ x0 + x1 + x2 + x3 + x4 = n := by
  have hl : (p.parts.sort (· ≤ ·)).length = 5 := by rw [Multiset.length_sort]; exact h
  have hs := Multiset.pairwise_sort p.parts (· ≤ ·)
  have he := Multiset.sort_eq p.parts (· ≤ ·)
  have hsum := p.parts_sum
  have hpos : ∀ i ∈ p.parts, 0 < i := fun i hi => p.parts_pos hi
  rw [← he] at hsum hpos
  generalize p.parts.sort (· ≤ ·) = l at hl hs hsum hpos ⊢
  obtain _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, l⟩⟩⟩⟩⟩⟩ := l <;> simp at hl
  simp at hs hsum
  have h0 := hpos x0 (by simp)
  exact ⟨x0, x1, x2, x3, x4, rfl, h0, by omega, by omega, by omega, by omega, by omega⟩

lemma sort5 (x0 x1 x2 x3 x4 : ℕ) (h1 : x0 ≤ x1) (h2 : x1 ≤ x2) (h3 : x2 ≤ x3) (h4 : x3 ≤ x4) :
    (x0 ::ₘ x1 ::ₘ x2 ::ₘ x3 ::ₘ {x4} : Multiset ℕ).sort (· ≤ ·) = [x0, x1, x2, x3, x4] := by
  rw [Multiset.sort_cons, Multiset.sort_cons, Multiset.sort_cons, Multiset.sort_cons,
    Multiset.sort_singleton] <;> simp <;> omega

lemma a_eq (n : ℕ) : a n = (T n).card := by
  have hF : (T n).card = Nat.card {t // t ∈ T n} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hF]
  unfold a
  apply Nat.card_congr
  exact
    { toFun := fun p => ⟨((p.1.parts.sort (· ≤ ·)).getD 0 0, (p.1.parts.sort (· ≤ ·)).getD 1 0,
          (p.1.parts.sort (· ≤ ·)).getD 2 0, (p.1.parts.sort (· ≤ ·)).getD 3 0), by
        obtain ⟨x0, x1, x2, x3, x4, hl, h0, h1, h2, h3, h4, hs⟩ := sorted5 p.1 p.2.1
        have hc := p.2.2
        rw [hl] at hc
        rw [hl]
        have c0 := hc 0 (by simp)
        have c1 := hc 1 (by simp)
        have c2 := hc 2 (by simp)
        have c3 := hc 3 (by simp)
        have c4 := hc 4 (by simp)
        simp at c0 c1 c2 c3 c4
        show (x0, x1, x2, x3) ∈ T n
        simp only [mem_T]
        omega⟩
      invFun := fun t =>
        ⟨{ parts := t.1.1 ::ₘ t.1.2.1 ::ₘ t.1.2.2.1 ::ₘ t.1.2.2.2 ::ₘ
             {n - (t.1.1 + t.1.2.1 + t.1.2.2.1 + t.1.2.2.2)}
           parts_pos := by
             intro i hi
             have hm := mem_T.1 t.2
             simp only [Multiset.mem_cons, Multiset.mem_singleton] at hi
             omega
           parts_sum := by
             have hm := mem_T.1 t.2
             simp only [Multiset.sum_cons, Multiset.sum_singleton]
             omega }, by
          have hm := mem_T.1 t.2
          refine ⟨by simp, ?_⟩
          dsimp only
          rw [sort5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
          intro i hi
          simp at hi
          interval_cases i <;> simp <;> omega⟩
      left_inv := fun p => by
        obtain ⟨x0, x1, x2, x3, x4, hl, h0, h1, h2, h3, h4, hs⟩ := sorted5 p.1 p.2.1
        apply Subtype.ext
        apply Nat.Partition.ext
        have he := Multiset.sort_eq p.1.parts (· ≤ ·)
        rw [hl] at he
        dsimp only
        rw [hl]
        rw [← he]
        show x0 ::ₘ x1 ::ₘ x2 ::ₘ x3 ::ₘ {n - (x0 + x1 + x2 + x3)} =
          (↑[x0, x1, x2, x3, x4] : Multiset ℕ)
        rw [show n - (x0 + x1 + x2 + x3) = x4 by omega]
        rfl
      right_inv := fun t => by
        have hm := mem_T.1 t.2
        apply Subtype.ext
        dsimp only
        rw [sort5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
        rfl }

/-- the quadruples with p4 = p5 -/
def U (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (T n).filter (fun t => t.1 + t.2.1 + t.2.2.1 + 2 * t.2.2.2 = n)
/-- the quadruples with p3 = p4 = p5 -/
def V (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := (U n).filter (fun t => t.2.2.1 = t.2.2.2)
/-- the quadruples with p2 = p3 = p4 = p5 -/
def W (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := (V n).filter (fun t => t.2.1 = t.2.2.1)
/-- the quadruples with p1 = p2 = p3 = p4 = p5 -/
def Z (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := (W n).filter (fun t => t.1 = t.2.1)

/-- lowering the largest part by one, when p4 < p5 -/
lemma s1 (k : ℕ) : (T (k + 27)).filter
    (fun t => ¬ (t.1 + t.2.1 + t.2.2.1 + 2 * t.2.2.2 = k + 27)) = T (k + 26) := by
  ext ⟨x, y, z, w⟩
  simp only [Finset.mem_filter, mem_T]
  constructor <;> intro h <;> omega

lemma e1 (k : ℕ) : (T (k + 27)).card = (U (k + 27)).card + (T (k + 26)).card := by
  rw [← s1 k, U, Finset.card_filter_add_card_filter_not]

/-- lowering the two largest parts by one, when p3 < p4 = p5 -/
lemma s2 (k : ℕ) : ((U (k + 28)).filter (fun t => ¬ t.2.2.1 = t.2.2.2)).card = (U (k + 26)).card := by
  apply Finset.card_nbij' (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2 - 1))
    (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2 + 1))

  all_goals
    rintro ⟨x,y,z,w⟩ h
    simp [U,mem_T] at h ⊢ <;> omega

lemma e2 (k : ℕ) : (U (k + 28)).card = (V (k + 28)).card + (U (k + 26)).card := by
  rw [← s2 k, V, Finset.card_filter_add_card_filter_not]

/-- lowering the three largest parts by one, when p2 < p3 = p4 = p5 -/
lemma s3 (k : ℕ) : ((V (k + 29)).filter (fun t => ¬ t.2.1 = t.2.2.1)).card = (V (k + 26)).card := by
  apply Finset.card_nbij' (fun t => (t.1, t.2.1, t.2.2.1 - 1, t.2.2.2 - 1))
    (fun t => (t.1, t.2.1, t.2.2.1 + 1, t.2.2.2 + 1))

  all_goals
    rintro ⟨x,y,z,w⟩ h
    simp [V, U,mem_T] at h ⊢ <;> omega

lemma e3 (k : ℕ) : (V (k + 29)).card = (W (k + 29)).card + (V (k + 26)).card := by
  rw [← s3 k, W, Finset.card_filter_add_card_filter_not]

/-- lowering the four largest parts by one, when p1 < p2 = p3 = p4 = p5 -/
lemma s4 (k : ℕ) : ((W (k + 30)).filter (fun t => ¬ t.1 = t.2.1)).card = (W (k + 26)).card := by
  apply Finset.card_nbij' (fun t => (t.1, t.2.1 - 1, t.2.2.1 - 1, t.2.2.2 - 1))
    (fun t => (t.1, t.2.1 + 1, t.2.2.1 + 1, t.2.2.2 + 1))

  all_goals
    rintro ⟨x,y,z,w⟩ h
    simp [W, V, U,mem_T] at h ⊢ <;> omega

lemma e4 (k : ℕ) : (W (k + 30)).card = (Z (k + 30)).card + (W (k + 26)).card := by
  rw [← s4 k, Z, Finset.card_filter_add_card_filter_not]

/-- lowering all five parts by one, when they are all equal -/
lemma e5 (k : ℕ) : (Z (k + 31)).card = (Z (k + 26)).card := by
  apply Finset.card_nbij' (fun t => (t.1 - 1, t.2.1 - 1, t.2.2.1 - 1, t.2.2.2 - 1))
    (fun t => (t.1 + 1, t.2.1 + 1, t.2.2.1 + 1, t.2.2.2 + 1))

  all_goals
    rintro ⟨x,y,z,w⟩ h
    simp [Z, W, V, U,mem_T] at h ⊢ <;> omega


-- Apply the five successive backward differences to the partition counts.
lemma recurrence (n : ℕ) (hn : 41 ≤ n) :
    (a n : ℤ) = a (n-1) + a (n-2) - a (n-5) - a (n-6) - a (n-7) +
      a (n-8) + a (n-9) + a (n-10) - a (n-13) - a (n-14) + a (n-15) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a_eq, Nat.reduceSubDiff]
  have := e5 (m+10)
  have := e4 (m+11)
  have := e4 (m+6)
  have := e3 (m+12)
  have := e3 (m+8)
  have := e3 (m+7)
  have := e3 (m+3)
  have := e2 (m+13)
  have := e2 (m+10)
  have := e2 (m+9)
  have := e2 (m+8)
  have := e2 (m+6)
  have := e2 (m+5)
  have := e2 (m+4)
  have := e2 (m+1)
  have := e1 (m+14)
  have := e1 (m+12)
  have := e1 (m+11)
  have := e1 (m+10)
  have := e1 (m+8)
  have := e1 (m+7)
  have := e1 (m+6)
  have := e1 (m+4)
  have := e1 (m+3)
  have := e1 (m+2)
  have := e1 (m+0)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at *
  omega

lemma small : ∀ n, n < 41 → (T n).card =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 11, 19, 29, 39, 53, 67, 84, 103, 126, 150, 179, 210, 246, 285, 329, 376, 430, 487, 551].getD n 0 := by
  intro n hn
  interval_cases n <;> decide +kernel

end OMA.P_oeis_a244241

open OMA.S_oeis_a244241 OMA.P_oeis_a244241 PowerSeries

set_option maxHeartbeats 4200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a244241.main := by
  refine ⟨recurrence, ?_⟩
  rw [show ((X-1)^5*(X+1)^2*(X^2+1)*(X^2+X+1)*(X^4+X^3+X^2+X+1) : ℚ⟦X⟧) =
    -1+X^1+X^2-X^5-X^6-X^7+X^8+X^9+X^10-X^13-X^14+X^15 by ring]
  rw [show (X^20 * (-X^20 + 2*X^16 + 2*X^15 + 4*X^14 + X^13 - 3*X^12 -
        7*X^11 - 9*X^10 - 5*X^9 + 2*X^8 + 8*X^7 + 9*X^6 +
        8*X^5 + X^4 - 3*X^3 - 5*X^2 - 4*X - 1) : ℚ⟦X⟧) =
    -X^20 - 4*X^21 - 5*X^22 - 3*X^23 + X^24 + 8*X^25 + 9*X^26 + 8*X^27 +
    2*X^28 - 5*X^29 - 9*X^30 - 7*X^31 - 3*X^32 + X^33 + 4*X^34 +
    2*X^35 + 2*X^36 - X^40 by ring]
  ext n
  simp only [mul_add, mul_sub, mul_neg, mul_one, map_add, map_sub, map_neg,
    ← map_ofNat (C : ℚ →+* _), coeff_C, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases h : n < 41
  · interval_cases n <;> simp (disch := decide) [a_eq, small, List.getD] <;> norm_num
  · simp (disch := omega) only [if_pos, if_neg]
    have eq := recurrence n (by omega)
    qify at eq
    linarith
