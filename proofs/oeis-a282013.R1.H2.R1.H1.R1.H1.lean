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
  Sum.inl (0, 0), Sum.inr ((0, 0, 0, 0, 1), (1, 7, 0, 0, 0)), Sum.inr ((0, 0, 1, 1, 0), (1, 7, 0, 0, 1)),
  Sum.inr ((0, 0, 1, 1, 1), (1, 1, 0, 1, 1)), Sum.inr ((0, 0, 0, 0, 2), (1, 7, 1, 1, 1)), Sum.inl (0, 5),
  Sum.inr ((0, 0, 1, 1, 2), (1, 1, 0, 1, 2)), Sum.inr ((1, 7, 1, 1, 2), (1, 1, 1, 2, 1)), Sum.inl (0, 8),
  Sum.inr ((0, 0, 0, 0, 3), (0, 0, 2, 2, 1)), Sum.inr ((0, 12, 3, 0, 1), (1, 7, 0, 0, 3)), Sum.inr ((0, 0, 1, 1, 3), (1, 1, 0, 1, 3)),
  Sum.inr ((0, 0, 2, 2, 2), (1, 7, 1, 1, 3)), Sum.inr ((0, 12, 3, 0, 2), (1, 7, 2, 2, 2)), Sum.inl (0, 14),
  Sum.inr ((1, 1, 1, 2, 3), (1, 1, 2, 3, 1)), Sum.inr ((0, 0, 0, 0, 4), (2, 14, 0, 0, 0)), Sum.inr ((0, 0, 2, 2, 3), (0, 12, 4, 1, 0)),
  Sum.inr ((0, 0, 1, 1, 4), (0, 12, 3, 0, 3)), Sum.inr ((0, 0, 3, 3, 1), (1, 7, 1, 1, 4)), Sum.inr ((1, 7, 3, 3, 1), (2, 14, 0, 0, 2)),
  Sum.inr ((0, 12, 4, 1, 2), (2, 10, 0, 2, 1)), Sum.inr ((0, 0, 3, 3, 2), (1, 1, 1, 2, 4)), Sum.inr ((1, 1, 2, 3, 3), (1, 7, 3, 3, 2)),
  Sum.inr ((0, 0, 2, 2, 4), (2, 10, 0, 2, 2))
]

private def t1 : List Entry := [
  Sum.inr ((0, 0, 0, 0, 5), (0, 12, 3, 0, 4)), Sum.inr ((0, 12, 4, 1, 3), (1, 7, 0, 0, 5)), Sum.inr ((0, 0, 1, 1, 5), (0, 0, 3, 3, 3)),
  Sum.inr ((1, 7, 1, 1, 5), (1, 7, 3, 3, 3)), Sum.inr ((0, 12, 5, 2, 0), (2, 10, 0, 2, 3)), Sum.inr ((0, 12, 5, 2, 1), (1, 1, 2, 3, 4)),
  Sum.inl (0, 31), Sum.inr ((0, 0, 4, 4, 0), (2, 14, 0, 0, 4)), Sum.inr ((0, 0, 2, 2, 5), (0, 12, 4, 1, 4)),
  Sum.inr ((0, 12, 3, 0, 5), (0, 0, 3, 3, 4)), Sum.inr ((1, 7, 3, 3, 4), (1, 1, 3, 4, 3)), Sum.inr ((0, 0, 0, 0, 6), (0, 0, 4, 4, 2)),
  Sum.inr ((1, 7, 0, 0, 6), (1, 7, 4, 4, 2)), Sum.inr ((0, 0, 1, 1, 6), (0, 12, 5, 2, 3)), Sum.inr ((1, 7, 1, 1, 6), (1, 1, 2, 3, 5)),
  Sum.inr ((2, 14, 2, 2, 4), (2, 10, 2, 4, 2)), Sum.inr ((0, 0, 4, 4, 3), (2, 14, 0, 0, 5)), Sum.inr ((0, 12, 4, 1, 5), (1, 1, 1, 2, 6)),
  Sum.inr ((0, 0, 3, 3, 5), (1, 1, 4, 5, 1)), Sum.inr ((0, 0, 2, 2, 6), (1, 7, 3, 3, 5)), Sum.inr ((0, 12, 3, 0, 6), (0, 12, 5, 2, 4)),
  Sum.inr ((0, 12, 6, 3, 1), (1, 1, 4, 5, 2)), Sum.inl (0, 47), Sum.inr ((0, 0, 4, 4, 4), (2, 2, 0, 4, 4)),
  Sum.inr ((0, 0, 0, 0, 7), (0, 12, 6, 3, 2))
]

private def t2 : List Entry := [
  Sum.inr ((0, 0, 5, 5, 0), (1, 7, 0, 0, 7)), Sum.inr ((0, 0, 1, 1, 7), (0, 0, 5, 5, 1)), Sum.inr ((1, 7, 1, 1, 7), (1, 7, 5, 5, 1)),
  Sum.inr ((0, 12, 4, 1, 6), (2, 22, 6, 0, 1)), Sum.inr ((0, 0, 3, 3, 6), (0, 12, 5, 2, 5)), Sum.inr ((1, 1, 1, 2, 7), (1, 7, 3, 3, 6)),
  Sum.inr ((2, 10, 0, 2, 6), (2, 2, 2, 6, 0)), Sum.inr ((0, 0, 2, 2, 7), (0, 0, 4, 4, 5)), Sum.inr ((0, 12, 3, 0, 7), (1, 7, 2, 2, 7)),
  Sum.inr ((0, 0, 5, 5, 3), (2, 14, 3, 3, 5)), Sum.inr ((1, 7, 5, 5, 3), (2, 14, 2, 2, 6)), Sum.inr ((0, 12, 6, 3, 4), (2, 10, 2, 4, 5)),
  Sum.inr ((1, 1, 3, 4, 6), (1, 17, 5, 0, 6)), Sum.inr ((1, 1, 2, 3, 7), (1, 1, 5, 6, 1)), Sum.inr ((0, 0, 0, 0, 8), (2, 14, 4, 4, 4)),
  Sum.inr ((0, 12, 5, 2, 6), (0, 12, 7, 4, 0)), Sum.inr ((0, 0, 1, 1, 8), (0, 12, 4, 1, 7)), Sum.inr ((0, 0, 3, 3, 7), (1, 7, 1, 1, 8)),
  Sum.inr ((0, 0, 4, 4, 6), (1, 7, 3, 3, 7)), Sum.inr ((0, 12, 7, 4, 2), (1, 7, 4, 4, 6)), Sum.inr ((0, 12, 6, 3, 5), (1, 1, 1, 2, 8)),
  Sum.inl (0, 71), Sum.inr ((0, 0, 2, 2, 8), (0, 0, 6, 6, 0)), Sum.inr ((0, 12, 3, 0, 8), (0, 0, 6, 6, 1)),
  Sum.inr ((0, 12, 7, 4, 3), (1, 17, 6, 1, 6))
]

private def t3 : List Entry := [
  Sum.inr ((0, 0, 5, 5, 5), (1, 1, 3, 4, 7)), Sum.inr ((0, 0, 6, 6, 2), (1, 7, 5, 5, 5)), Sum.inr ((1, 7, 6, 6, 2), (2, 10, 4, 6, 3)),
  Sum.inr ((0, 12, 5, 2, 7), (1, 1, 2, 3, 8)), Sum.inl (0, 79), Sum.inl (1, 5),
  Sum.inr ((0, 0, 0, 0, 9), (0, 12, 4, 1, 8)), Sum.inr ((0, 0, 3, 3, 8), (1, 7, 0, 0, 9)), Sum.inr ((0, 0, 1, 1, 9), (1, 1, 0, 1, 9)),
  Sum.inr ((1, 7, 1, 1, 9), (2, 10, 0, 2, 8)), Sum.inr ((2, 10, 2, 4, 7), (2, 22, 8, 2, 1)), Sum.inr ((0, 0, 5, 5, 6), (1, 1, 6, 7, 0)),
  Sum.inr ((1, 1, 1, 2, 9), (1, 7, 5, 5, 6)), Sum.inr ((0, 0, 6, 6, 4), (2, 14, 2, 2, 8)), Sum.inr ((0, 0, 2, 2, 9), (0, 12, 8, 5, 0)),
  Sum.inr ((0, 12, 3, 0, 9), (0, 12, 7, 4, 5)), Sum.inr ((1, 1, 4, 5, 7), (2, 2, 1, 5, 7)), Sum.inr ((2, 2, 2, 6, 6), (2, 14, 6, 6, 2)),
  Sum.inr ((0, 12, 5, 2, 8), (0, 12, 8, 5, 2)), Sum.inr ((0, 12, 6, 3, 7), (2, 10, 5, 7, 2)), Sum.inr ((1, 1, 2, 3, 9), (1, 1, 6, 7, 3)),
  Sum.inr ((0, 0, 4, 4, 8), (2, 2, 0, 4, 8)), Sum.inr ((0, 0, 6, 6, 5), (1, 7, 4, 4, 8)), Sum.inr ((0, 12, 4, 1, 9), (0, 0, 7, 7, 0)),
  Sum.inr ((0, 0, 3, 3, 9), (0, 0, 5, 5, 7))
]

private def t4 : List Entry := [
  Sum.inr ((0, 0, 0, 0, 10), (1, 7, 3, 3, 9)), Sum.inr ((0, 12, 7, 4, 6), (1, 7, 0, 0, 10)), Sum.inr ((0, 0, 1, 1, 10), (0, 0, 7, 7, 2)),
  Sum.inr ((1, 7, 1, 1, 10), (1, 17, 7, 2, 7)), Sum.inr ((2, 10, 4, 6, 6), (2, 14, 6, 6, 4)), Sum.inr ((0, 12, 8, 5, 4), (1, 23, 10, 0, 2)),
  Sum.inr ((1, 1, 1, 2, 10), (1, 1, 4, 5, 8)), Sum.inr ((0, 0, 7, 7, 3), (1, 1, 3, 4, 9)), Sum.inr ((0, 0, 2, 2, 10), (0, 0, 6, 6, 6)),
  Sum.inr ((0, 12, 3, 0, 10), (0, 12, 6, 3, 8)), Sum.inr ((0, 12, 5, 2, 9), (1, 17, 8, 3, 6)), Sum.inr ((1, 1, 5, 6, 7), (1, 1, 6, 7, 5)),
  Sum.inr ((2, 14, 4, 4, 8), (2, 2, 4, 8, 4)), Sum.inr ((0, 0, 4, 4, 9), (2, 2, 0, 4, 9)), Sum.inr ((0, 0, 5, 5, 8), (0, 12, 7, 4, 7)),
  Sum.inr ((1, 7, 5, 5, 8), (1, 7, 7, 7, 4)), Sum.inr ((2, 14, 0, 0, 10), (2, 22, 6, 0, 8)), Sum.inr ((0, 12, 4, 1, 10), (0, 12, 9, 6, 0)),
  Sum.inr ((0, 0, 3, 3, 10), (0, 12, 9, 6, 1)), Sum.inr ((1, 7, 3, 3, 10), (1, 17, 6, 1, 9)), Sum.inr ((2, 10, 0, 2, 10), (2, 2, 2, 6, 8)),
  Sum.inr ((0, 0, 0, 0, 11), (0, 0, 6, 6, 7)), Sum.inr ((1, 7, 0, 0, 11), (1, 7, 6, 6, 7)), Sum.inr ((0, 0, 1, 1, 11), (0, 0, 7, 7, 5)),
  Sum.inr ((1, 7, 1, 1, 11), (1, 7, 7, 7, 5))
]

private def t5 : List Entry := [
  Sum.inr ((0, 12, 8, 5, 6), (2, 10, 6, 8, 3)), Sum.inr ((0, 12, 6, 3, 9), (0, 12, 9, 6, 3)), Sum.inr ((1, 1, 1, 2, 11), (1, 17, 10, 5, 1)),
  Sum.inl (1, 8), Sum.inr ((0, 0, 2, 2, 11), (0, 12, 5, 2, 10)), Sum.inr ((0, 12, 3, 0, 11), (1, 7, 2, 2, 11)),
  Sum.inr ((0, 0, 5, 5, 9), (2, 10, 3, 5, 9)), Sum.inr ((0, 0, 4, 4, 10), (0, 0, 8, 8, 2)), Sum.inr ((0, 12, 9, 6, 4), (1, 7, 4, 4, 10)),
  Sum.inr ((0, 0, 7, 7, 6), (1, 17, 9, 4, 6)), Sum.inr ((1, 1, 2, 3, 11), (1, 1, 6, 7, 7)), Sum.inr ((0, 0, 6, 6, 8), (2, 10, 2, 4, 10)),
  Sum.inr ((0, 0, 8, 8, 3), (1, 7, 6, 6, 8)), Sum.inr ((0, 12, 4, 1, 11), (0, 12, 8, 5, 7)), Sum.inr ((0, 0, 3, 3, 11), (1, 1, 7, 8, 5)),
  Sum.inr ((1, 7, 3, 3, 11), (3, 21, 5, 5, 3)), Sum.inr ((2, 10, 0, 2, 11), (2, 10, 6, 8, 5)), Sum.inr ((0, 12, 9, 6, 5), (1, 1, 4, 5, 10)),
  Sum.inl (0, 143), Sum.inr ((0, 0, 0, 0, 12), (0, 0, 8, 8, 4)), Sum.inr ((0, 12, 6, 3, 10), (0, 24, 12, 0, 1)),
  Sum.inr ((0, 0, 1, 1, 12), (0, 12, 7, 4, 9)), Sum.inr ((0, 0, 7, 7, 7), (1, 7, 1, 1, 12)), Sum.inr ((0, 24, 12, 0, 2), (1, 7, 7, 7, 7)),
  Sum.inr ((0, 12, 10, 7, 0), (1, 25, 12, 0, 2))
]

private def t6 : List Entry := [
  Sum.inr ((0, 12, 5, 2, 11), (0, 0, 5, 5, 10))
]

theorem OMA.solution : OMA.R_oeis_a282013_R1_H2_R1_H1_R1.H1 := by
  have hok0 : checkList 0 t0 = true := by decide
  have hlen0 : t0.length = 25 := by decide
  have hok1 : checkList 25 t1 = true := by decide
  have hlen1 : t1.length = 25 := by decide
  have hok2 : checkList 50 t2 = true := by decide
  have hlen2 : t2.length = 25 := by decide
  have hok3 : checkList 75 t3 = true := by decide
  have hlen3 : t3.length = 25 := by decide
  have hok4 : checkList 100 t4 = true := by decide
  have hlen4 : t4.length = 25 := by decide
  have hok5 : checkList 125 t5 = true := by decide
  have hlen5 : t5.length = 25 := by decide
  have hok6 : checkList 150 t6 = true := by decide
  have hlen6 : t6.length = 1 := by decide
  intro n hn ha
  by_cases hc0 : n ≤ 24
  · obtain ⟨e, he⟩ := checkList_mem hok0 (n - 0) (by omega)
    have heq : 0 + (n - 0) = n := by omega
    rw [heq] at he
    exact goal_of_checkEntry he ha
  by_cases hc1 : n ≤ 49
  · obtain ⟨e, he⟩ := checkList_mem hok1 (n - 25) (by omega)
    have heq : 25 + (n - 25) = n := by omega
    rw [heq] at he
    exact goal_of_checkEntry he ha
  by_cases hc2 : n ≤ 74
  · obtain ⟨e, he⟩ := checkList_mem hok2 (n - 50) (by omega)
    have heq : 50 + (n - 50) = n := by omega
    rw [heq] at he
    exact goal_of_checkEntry he ha
  by_cases hc3 : n ≤ 99
  · obtain ⟨e, he⟩ := checkList_mem hok3 (n - 75) (by omega)
    have heq : 75 + (n - 75) = n := by omega
    rw [heq] at he
    exact goal_of_checkEntry he ha
  by_cases hc4 : n ≤ 124
  · obtain ⟨e, he⟩ := checkList_mem hok4 (n - 100) (by omega)
    have heq : 100 + (n - 100) = n := by omega
    rw [heq] at he
    exact goal_of_checkEntry he ha
  by_cases hc5 : n ≤ 149
  · obtain ⟨e, he⟩ := checkList_mem hok5 (n - 125) (by omega)
    have heq : 125 + (n - 125) = n := by omega
    rw [heq] at he
    exact goal_of_checkEntry he ha
  obtain ⟨e, he⟩ := checkList_mem hok6 (n - 150) (by omega)
  have heq : 150 + (n - 150) = n := by omega
  rw [heq] at he
  exact goal_of_checkEntry he ha
