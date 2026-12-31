import OMAReductions.R_oeis_a282013_R1_H2_R1_H1_R1

open OMA.S_oeis_a282013

private abbrev Witness := ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev Entry := Sum (ℕ × ℕ) (Witness × Witness)

private def tupleOf (w : Witness) : ℕ × ℕ × ℕ × ℕ :=
  let (rx, _, y, z, u) := w
  (rx * rx, y, z, u)

private def checkOne (n : ℕ) (w : Witness) : Bool :=
  let (rx, r, y, z, u) := w
  let x := rx * rx
  (49 * x + 48 * y == r * r + 48 * z) && (x * x + y * y + z * z + u * u == n)

private def isExcM (m : ℕ) : Bool :=
  m == 5 || m == 8 || m == 14 || m == 31 || m == 47 || m == 71 ||
  m == 79 || m == 143 || m == 248 || m == 463 || m == 1039

private def checkEntry (n : ℕ) : Entry → Bool
  | Sum.inl (k, m) => (n == 0) || (isExcM m && (n == 16 ^ k * m))
  | Sum.inr (w1, w2) => checkOne n w1 && checkOne n w2 && (tupleOf w1 != tupleOf w2)

private def checkList : ℕ → List Entry → Bool
  | _, [] => true
  | n, e :: es => checkEntry n e && checkList (n + 1) es

private lemma checkList_mem {start : ℕ} {L : List Entry}
    (h : checkList start L = true) (k : ℕ) (hk : k < L.length) :
    ∃ e, checkEntry (start + k) e = true := by
  induction L generalizing start k with
  | nil => simp at hk
  | cons e es ih =>
    simp only [checkList, Bool.and_eq_true] at h
    cases k with
    | zero => exact ⟨e, by simpa using h.1⟩
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
      obtain ⟨e', he'⟩ := ih h.2 k hk
      refine ⟨e', ?_⟩
      have heq : start + 1 + k = start + (k + 1) := by omega
      rwa [heq] at he'

private lemma P_of_checkOne {n : ℕ} {w : Witness}
    (h : checkOne n w = true) :
    P n (tupleOf w).1 (tupleOf w).2.1 (tupleOf w).2.2.1 (tupleOf w).2.2.2 := by
  rcases w with ⟨rx, r, y, z, u⟩
  simp only [checkOne, Bool.and_eq_true, beq_iff_eq] at h
  dsimp only [tupleOf]
  refine ⟨⟨rx, rfl⟩, ⟨(r : ℤ), ?_⟩, ?_⟩
  · have h1 : (49 * (rx * rx) + 48 * y : ℤ) = (r * r + 48 * z : ℤ) := by
      exact_mod_cast h.1
    push_cast at h1 ⊢
    linarith
  · simpa [sq] using h.2

private lemma finite_P (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  let B : Set (ℕ × ℕ × ℕ × ℕ) :=
    Set.Iic n ×ˢ Set.Iic n ×ˢ Set.Iic n ×ˢ Set.Iic n
  have hB : B.Finite :=
    (Set.finite_Iic n).prod ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n)))
  refine hB.subset ?_
  rintro ⟨x, y, z, u⟩ ⟨_, _, hsum⟩
  dsimp only at hsum
  have h1 : x ≤ x ^ 2 := by nlinarith
  have h2 : y ≤ y ^ 2 := by nlinarith
  have h3 : z ≤ z ^ 2 := by nlinarith
  have h4 : u ≤ u ^ 2 := by nlinarith
  simp only [B, Set.mem_prod, Set.mem_Iic]
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma mem_exc_of_isExcM {m : ℕ} (h : isExcM m = true) :
    m ∈ ({5, 8, 14, 31, 47, 71, 79, 143, 248, 463, 1039} : Finset ℕ) := by
  simp only [isExcM, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
    decide

private lemma goal_of_checkEntry {n : ℕ} {e : Entry}
    (he : checkEntry n e = true) (ha : a n = 1) :
    n = 0 ∨
    (∃ k m : ℕ, m ∈ ({5, 8, 14, 31, 47, 71, 79, 143, 248, 463, 1039} : Finset ℕ) ∧ n = 16 ^ k * m) := by
  cases e with
  | inl km =>
    rcases km with ⟨k, m⟩
    simp only [checkEntry, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at he
    rcases he with rfl | ⟨hm, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k, m, mem_exc_of_isExcM hm, rfl⟩
  | inr ww =>
    rcases ww with ⟨w1, w2⟩
    simp only [checkEntry, Bool.and_eq_true, bne_iff_ne] at he
    rcases he with ⟨⟨h1, h2⟩, hne⟩
    have hp1 := P_of_checkOne h1
    have hp2 := P_of_checkOne h2
    have hsub : ({tupleOf w1, tupleOf w2} : Set (ℕ × ℕ × ℕ × ℕ)) ⊆
        {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2} := by
      rintro t (rfl | rfl)
      · exact hp1
      · exact hp2
    have hcard : ({tupleOf w1, tupleOf w2} : Set (ℕ × ℕ × ℕ × ℕ)).ncard = 2 :=
      Set.ncard_pair hne
    have hle : 2 ≤ a n := by
      rw [← hcard]
      exact Set.ncard_le_ncard hsub (finite_P n)
    omega

private def t0 : List Entry := [
  Sum.inr ((1, 7, 5, 5, 10), (1, 17, 10, 5, 5)), Sum.inr ((0, 0, 2, 2, 12), (2, 22, 6, 0, 10)), Sum.inr ((0, 12, 3, 0, 12), (0, 0, 4, 4, 11)),
  Sum.inr ((1, 7, 4, 4, 11), (1, 7, 6, 6, 9)), Sum.inr ((1, 17, 8, 3, 9), (1, 1, 8, 9, 3)), Sum.inr ((2, 2, 2, 6, 10), (2, 2, 6, 10, 2)),
  Sum.inr ((2, 10, 2, 4, 11), (2, 22, 10, 4, 5)), Sum.inr ((0, 12, 10, 7, 3), (1, 1, 2, 3, 12)), Sum.inr ((1, 17, 6, 1, 11), (1, 23, 11, 1, 6)),
  Sum.inr ((0, 24, 12, 0, 4), (2, 14, 0, 0, 12)), Sum.inr ((0, 12, 4, 1, 12), (1, 25, 12, 0, 4)), Sum.inr ((0, 0, 3, 3, 12), (0, 0, 7, 7, 8)),
  Sum.inr ((0, 0, 9, 9, 1), (1, 7, 3, 3, 12)), Sum.inr ((0, 0, 8, 8, 6), (1, 7, 9, 9, 1)), Sum.inr ((0, 12, 7, 4, 10), (0, 12, 10, 7, 4)),
  Sum.inr ((0, 12, 6, 3, 11), (0, 12, 9, 6, 7)), Sum.inr ((1, 1, 6, 7, 9), (1, 7, 9, 9, 2)), Sum.inr ((2, 14, 2, 2, 12), (2, 10, 4, 6, 10)),
  Sum.inr ((0, 0, 0, 0, 13), (0, 24, 12, 0, 5)), Sum.inr ((0, 12, 8, 5, 9), (0, 24, 13, 1, 0)), Sum.inr ((0, 0, 1, 1, 13), (0, 0, 5, 5, 11)),
  Sum.inr ((0, 0, 6, 6, 10), (1, 7, 1, 1, 13)), Sum.inr ((0, 12, 5, 2, 12), (1, 7, 6, 6, 10)), Sum.inr ((0, 12, 10, 7, 5), (0, 24, 13, 1, 2)),
  Sum.inr ((1, 1, 1, 2, 13), (1, 17, 7, 2, 11))
]

private def t1 : List Entry := [
  Sum.inr ((0, 0, 4, 4, 12), (2, 2, 0, 4, 12)), Sum.inr ((0, 0, 2, 2, 13), (0, 0, 8, 8, 7)), Sum.inr ((0, 12, 3, 0, 13), (0, 0, 9, 9, 4)),
  Sum.inr ((0, 0, 7, 7, 9), (0, 24, 13, 1, 3)), Sum.inr ((0, 24, 12, 0, 6), (1, 7, 7, 7, 9)), Sum.inr ((0, 12, 9, 6, 8), (1, 25, 12, 0, 6)),
  Sum.inr ((1, 17, 6, 1, 12), (1, 1, 8, 9, 6)), Sum.inr ((1, 1, 2, 3, 13), (1, 1, 5, 6, 11)), Sum.inr ((2, 22, 8, 2, 10), (2, 10, 8, 10, 2)),
  Sum.inr ((0, 12, 10, 7, 6), (0, 12, 11, 8, 0)), Sum.inr ((0, 12, 4, 1, 13), (0, 12, 7, 4, 11)), Sum.inr ((0, 0, 3, 3, 13), (0, 0, 9, 9, 5)),
  Sum.inr ((1, 7, 3, 3, 13), (1, 7, 9, 9, 5)), Sum.inr ((0, 12, 6, 3, 12), (0, 12, 8, 5, 10)), Sum.inr ((1, 17, 10, 5, 8), (2, 10, 5, 7, 10)),
  Sum.inr ((1, 1, 9, 10, 3), (3, 3, 1, 10, 3)), Sum.inr ((0, 0, 8, 8, 8), (2, 14, 4, 4, 12)), Sum.inr ((0, 0, 6, 6, 11), (0, 24, 12, 0, 7)),
  Sum.inr ((0, 0, 5, 5, 12), (0, 12, 11, 8, 3)), Sum.inr ((0, 24, 13, 1, 5), (1, 1, 3, 4, 13)), Sum.inr ((0, 0, 0, 0, 14), (1, 25, 13, 1, 5)),
  Sum.inr ((1, 7, 0, 0, 14), (2, 10, 6, 8, 9)), Sum.inr ((0, 0, 1, 1, 14), (0, 12, 5, 2, 13)), Sum.inr ((1, 7, 1, 1, 14), (1, 7, 7, 7, 10)),
  Sum.inr ((0, 0, 10, 10, 0), (0, 24, 14, 2, 0))
]

private def t2 : List Entry := [
  Sum.inr ((0, 0, 4, 4, 13), (0, 0, 10, 10, 1)), Sum.inr ((1, 1, 1, 2, 14), (1, 7, 4, 4, 13)), Sum.inr ((1, 17, 12, 7, 3), (2, 14, 3, 3, 13)),
  Sum.inr ((0, 0, 2, 2, 14), (0, 0, 10, 10, 2)), Sum.inr ((0, 12, 3, 0, 14), (1, 7, 2, 2, 14)), Sum.inr ((0, 24, 13, 1, 6), (1, 1, 5, 6, 12)),
  Sum.inr ((1, 17, 6, 1, 13), (1, 1, 6, 7, 11)), Sum.inr ((0, 24, 12, 0, 8), (2, 14, 8, 8, 8)), Sum.inr ((0, 12, 7, 4, 12), (0, 0, 8, 8, 9)),
  Sum.inr ((0, 12, 8, 5, 11), (0, 12, 11, 8, 5)), Sum.inr ((0, 0, 9, 9, 7), (1, 1, 4, 5, 13)), Sum.inr ((1, 7, 9, 9, 7), (2, 14, 0, 0, 14)),
  Sum.inr ((0, 12, 4, 1, 14), (0, 12, 10, 7, 8)), Sum.inr ((0, 0, 3, 3, 14), (0, 12, 6, 3, 13)), Sum.inr ((1, 7, 3, 3, 14), (1, 23, 13, 3, 6)),
  Sum.inr ((0, 0, 6, 6, 12), (0, 0, 10, 10, 4)), Sum.inr ((0, 12, 9, 6, 10), (1, 7, 6, 6, 12)), Sum.inr ((1, 17, 8, 3, 12), (1, 1, 9, 10, 6)),
  Sum.inr ((0, 0, 5, 5, 13), (0, 0, 7, 7, 11)), Sum.inr ((1, 7, 5, 5, 13), (1, 7, 7, 7, 11)), Sum.inr ((0, 12, 11, 8, 6), (2, 22, 6, 0, 13)),
  Sum.inr ((1, 1, 3, 4, 14), (1, 17, 5, 0, 14)), Sum.inr ((1, 17, 7, 2, 13), (1, 1, 10, 11, 1)), Sum.inl (1, 14),
  Sum.inr ((0, 0, 0, 0, 15), (0, 12, 5, 2, 14))
]

private def t3 : List Entry := [
  Sum.inr ((0, 0, 9, 9, 8), (0, 12, 12, 9, 1)), Sum.inr ((0, 0, 1, 1, 15), (1, 1, 0, 1, 15)), Sum.inr ((0, 0, 4, 4, 14), (0, 0, 8, 8, 10)),
  Sum.inr ((0, 12, 12, 9, 2), (1, 7, 4, 4, 14)), Sum.inr ((0, 12, 10, 7, 9), (1, 1, 6, 7, 12)), Sum.inr ((1, 1, 1, 2, 15), (1, 1, 5, 6, 13)),
  Sum.inr ((2, 10, 2, 4, 14), (2, 14, 6, 6, 12)), Sum.inr ((0, 0, 2, 2, 15), (0, 12, 8, 5, 12)), Sum.inr ((0, 12, 3, 0, 15), (0, 12, 7, 4, 13)),
  Sum.inr ((0, 24, 15, 3, 1), (1, 1, 7, 8, 11)), Sum.inr ((0, 0, 10, 10, 6), (0, 24, 14, 2, 6)), Sum.inr ((1, 7, 10, 10, 6), (1, 25, 14, 2, 6)),
  Sum.inr ((0, 12, 9, 6, 11), (0, 24, 15, 3, 2)), Sum.inr ((1, 1, 2, 3, 15), (1, 17, 11, 6, 9)), Sum.inr ((2, 2, 4, 8, 12), (2, 2, 8, 12, 4)),
  Sum.inr ((0, 12, 6, 3, 14), (0, 0, 6, 6, 13)), Sum.inr ((0, 12, 4, 1, 15), (0, 0, 7, 7, 12)), Sum.inr ((0, 0, 3, 3, 15), (0, 0, 9, 9, 9)),
  Sum.inr ((0, 24, 12, 0, 10), (1, 7, 3, 3, 15)), Sum.inr ((1, 23, 10, 0, 12), (1, 25, 12, 0, 10)), Sum.inr ((0, 0, 5, 5, 14), (0, 0, 11, 11, 2)),
  Sum.inr ((1, 7, 5, 5, 14), (1, 17, 10, 5, 11)), Sum.inl (0, 248), Sum.inr ((0, 0, 8, 8, 11), (0, 12, 10, 7, 10)),
  Sum.inr ((0, 12, 12, 9, 5), (0, 24, 15, 3, 4))
]

private def t4 : List Entry := [
  Sum.inr ((0, 0, 11, 11, 3), (0, 24, 13, 1, 9)), Sum.inr ((1, 7, 11, 11, 3), (1, 25, 13, 1, 9)), Sum.inr ((2, 22, 8, 2, 13), (2, 22, 10, 4, 11)),
  Sum.inr ((0, 12, 5, 2, 15), (2, 10, 9, 11, 6)), Sum.inr ((1, 1, 6, 7, 13), (1, 23, 15, 5, 2)), Sum.inr ((0, 0, 0, 0, 16), (4, 28, 0, 0, 0)),
  Sum.inr ((0, 0, 4, 4, 15), (1, 7, 0, 0, 16)), Sum.inr ((0, 0, 1, 1, 16), (0, 12, 8, 5, 13)), Sum.inr ((0, 24, 15, 3, 5), (1, 7, 1, 1, 16)),
  Sum.inr ((1, 23, 13, 3, 9), (1, 25, 15, 3, 5)), Sum.inr ((0, 12, 7, 4, 14), (0, 12, 9, 6, 12)), Sum.inr ((0, 0, 9, 9, 10), (1, 1, 1, 2, 16)),
  Sum.inr ((1, 17, 6, 1, 15), (1, 7, 9, 9, 10)), Sum.inr ((0, 0, 2, 2, 16), (0, 0, 10, 10, 8)), Sum.inr ((0, 12, 3, 0, 16), (0, 24, 12, 0, 11)),
  Sum.inr ((0, 12, 11, 8, 9), (1, 1, 11, 12, 0)), Sum.inr ((0, 0, 7, 7, 13), (0, 0, 11, 11, 5)), Sum.inr ((0, 0, 6, 6, 14), (1, 7, 7, 7, 13)),
  Sum.inr ((0, 12, 13, 10, 0), (1, 7, 6, 6, 14)), Sum.inr ((0, 12, 6, 3, 15), (0, 12, 10, 7, 11)), Sum.inr ((1, 1, 10, 11, 7), (1, 25, 13, 1, 10)),
  Sum.inr ((0, 0, 8, 8, 12), (0, 24, 16, 4, 0)), Sum.inr ((0, 12, 4, 1, 16), (0, 12, 13, 10, 2)), Sum.inr ((0, 0, 3, 3, 16), (0, 12, 12, 9, 7)),
  Sum.inr ((0, 0, 5, 5, 15), (1, 7, 3, 3, 16))
]

private def t5 : List Entry := [
  Sum.inr ((0, 24, 16, 4, 2), (1, 7, 5, 5, 15)), Sum.inr ((1, 23, 14, 4, 8), (1, 25, 16, 4, 2)), Sum.inr ((0, 0, 11, 11, 6), (0, 12, 13, 10, 3)),
  Sum.inr ((1, 17, 7, 2, 15), (1, 17, 11, 6, 11)), Sum.inr ((2, 14, 2, 2, 16), (2, 22, 8, 2, 14)), Sum.inr ((0, 0, 10, 10, 9), (0, 24, 14, 2, 9)),
  Sum.inr ((1, 1, 3, 4, 16), (1, 17, 5, 0, 16)), Sum.inr ((0, 0, 9, 9, 11), (0, 24, 15, 3, 7)), Sum.inr ((1, 7, 9, 9, 11), (1, 25, 15, 3, 7)),
  Sum.inr ((0, 12, 5, 2, 16), (0, 12, 8, 5, 14)), Sum.inr ((0, 12, 9, 6, 13), (1, 1, 10, 11, 8)), Sum.inr ((1, 1, 5, 6, 15), (1, 17, 14, 9, 3)),
  Sum.inr ((0, 0, 4, 4, 16), (0, 24, 12, 0, 12)), Sum.inr ((0, 0, 0, 0, 17), (0, 12, 12, 9, 8)), Sum.inr ((0, 12, 7, 4, 15), (1, 7, 0, 0, 17)),
  Sum.inr ((0, 0, 1, 1, 17), (0, 0, 11, 11, 7)), Sum.inr ((0, 0, 12, 12, 2), (1, 7, 1, 1, 17)), Sum.inr ((0, 12, 10, 7, 12), (1, 23, 12, 2, 12)),
  Sum.inr ((0, 0, 7, 7, 14), (0, 12, 13, 10, 5)), Sum.inr ((1, 1, 1, 2, 17), (1, 7, 7, 7, 14)), Sum.inr ((2, 2, 6, 10, 12), (2, 10, 10, 12, 6)),
  Sum.inr ((0, 0, 2, 2, 17), (0, 0, 6, 6, 15)), Sum.inr ((0, 12, 3, 0, 17), (0, 24, 15, 3, 8)), Sum.inr ((1, 17, 8, 3, 15), (1, 25, 15, 3, 8)),
  Sum.inr ((0, 0, 10, 10, 10), (0, 24, 14, 2, 10))
]

theorem OMA.solution : OMA.R_oeis_a282013_R1_H2_R1_H1_R1.H2 := by
  have hok0 : checkList 151 t0 = true := by decide
  have hlen0 : t0.length = 25 := by decide
  have hok1 : checkList 176 t1 = true := by decide
  have hlen1 : t1.length = 25 := by decide
  have hok2 : checkList 201 t2 = true := by decide
  have hlen2 : t2.length = 25 := by decide
  have hok3 : checkList 226 t3 = true := by decide
  have hlen3 : t3.length = 25 := by decide
  have hok4 : checkList 251 t4 = true := by decide
  have hlen4 : t4.length = 25 := by decide
  have hok5 : checkList 276 t5 = true := by decide
  have hlen5 : t5.length = 25 := by decide
  intro n hlo hhi ha
  by_cases hc0 : n ≤ 175
  · obtain ⟨e, he⟩ := checkList_mem hok0 (n - 151) (by omega)
    have heq : 151 + (n - 151) = n := by omega
    rw [heq] at he
    exact goal_of_checkEntry he ha
  by_cases hc1 : n ≤ 200
  · obtain ⟨e, he⟩ := checkList_mem hok1 (n - 176) (by omega)
    have heq : 176 + (n - 176) = n := by omega
    rw [heq] at he
    exact goal_of_checkEntry he ha
  by_cases hc2 : n ≤ 225
  · obtain ⟨e, he⟩ := checkList_mem hok2 (n - 201) (by omega)
    have heq : 201 + (n - 201) = n := by omega
    rw [heq] at he
    exact goal_of_checkEntry he ha
  by_cases hc3 : n ≤ 250
  · obtain ⟨e, he⟩ := checkList_mem hok3 (n - 226) (by omega)
    have heq : 226 + (n - 226) = n := by omega
    rw [heq] at he
    exact goal_of_checkEntry he ha
  by_cases hc4 : n ≤ 275
  · obtain ⟨e, he⟩ := checkList_mem hok4 (n - 251) (by omega)
    have heq : 251 + (n - 251) = n := by omega
    rw [heq] at he
    exact goal_of_checkEntry he ha
  obtain ⟨e, he⟩ := checkList_mem hok5 (n - 276) (by omega)
  have heq : 276 + (n - 276) = n := by omega
  rw [heq] at he
  exact goal_of_checkEntry he ha
