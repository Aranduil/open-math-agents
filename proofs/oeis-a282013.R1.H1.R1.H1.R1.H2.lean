import OMAReductions.R_oeis_a282013_R1_H1_R1_H1_R1

open OMA.S_oeis_a282013

private abbrev Witness := ℕ × ℕ × ℕ × ℕ × ℕ

private def checkOne (n : ℕ) (w : Witness) : Bool :=
  let (rx, r, y, z, u) := w
  let x := rx * rx
  (49 * x + 48 * y == r * r + 48 * z) && (x * x + y * y + z * z + u * u == n)

private def checkList : ℕ → List Witness → Bool
  | _, [] => true
  | n, w :: ws => checkOne n w && checkList (n + 1) ws

private lemma checkList_mem {start : ℕ} {L : List Witness}
    (h : checkList start L = true) (k : ℕ) (hk : k < L.length) :
    ∃ w, checkOne (start + k) w = true := by
  induction L generalizing start k with
  | nil => simp at hk
  | cons w ws ih =>
    simp only [checkList, Bool.and_eq_true] at h
    cases k with
    | zero => exact ⟨w, by simpa using h.1⟩
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
      obtain ⟨w', hw'⟩ := ih h.2 k hk
      refine ⟨w', ?_⟩
      have heq : start + 1 + k = start + (k + 1) := by omega
      rwa [heq] at hw'

private lemma P_of_checkOne {n rx r y z u : ℕ}
    (h : checkOne n (rx, r, y, z, u) = true) :
    P n (rx * rx) y z u := by
  simp only [checkOne, Bool.and_eq_true, beq_iff_eq] at h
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

private def t0 : List Witness := [
  (1, 7, 5, 5, 10), (0, 0, 2, 2, 12), (0, 12, 3, 0, 12), (1, 7, 4, 4, 11), (1, 17, 8, 3, 9), (2, 2, 2, 6, 10),
  (2, 10, 2, 4, 11), (0, 12, 10, 7, 3), (1, 17, 6, 1, 11), (0, 24, 12, 0, 4), (0, 12, 4, 1, 12), (0, 0, 3, 3, 12),
  (0, 0, 9, 9, 1), (0, 0, 8, 8, 6), (0, 12, 7, 4, 10), (0, 12, 6, 3, 11), (1, 1, 6, 7, 9), (2, 14, 2, 2, 12),
  (0, 0, 0, 0, 13), (0, 12, 8, 5, 9), (0, 0, 1, 1, 13), (0, 0, 6, 6, 10), (0, 12, 5, 2, 12), (0, 12, 10, 7, 5),
  (1, 1, 1, 2, 13)
]

private def t1 : List Witness := [
  (0, 0, 4, 4, 12), (0, 0, 2, 2, 13), (0, 12, 3, 0, 13), (0, 0, 7, 7, 9), (0, 24, 12, 0, 6), (0, 12, 9, 6, 8),
  (1, 17, 6, 1, 12), (1, 1, 2, 3, 13), (2, 22, 8, 2, 10), (0, 12, 10, 7, 6), (0, 12, 4, 1, 13), (0, 0, 3, 3, 13),
  (1, 7, 3, 3, 13), (0, 12, 6, 3, 12), (1, 17, 10, 5, 8), (1, 1, 9, 10, 3), (0, 0, 8, 8, 8), (0, 0, 6, 6, 11),
  (0, 0, 5, 5, 12), (0, 24, 13, 1, 5), (0, 0, 0, 0, 14), (1, 7, 0, 0, 14), (0, 0, 1, 1, 14), (1, 7, 1, 1, 14),
  (0, 0, 10, 10, 0)
]

private def t2 : List Witness := [
  (0, 0, 4, 4, 13), (1, 1, 1, 2, 14), (1, 17, 12, 7, 3), (0, 0, 2, 2, 14), (0, 12, 3, 0, 14), (0, 24, 13, 1, 6),
  (1, 17, 6, 1, 13), (0, 24, 12, 0, 8), (0, 12, 7, 4, 12), (0, 12, 8, 5, 11), (0, 0, 9, 9, 7), (1, 7, 9, 9, 7),
  (0, 12, 4, 1, 14), (0, 0, 3, 3, 14), (1, 7, 3, 3, 14), (0, 0, 6, 6, 12), (0, 12, 9, 6, 10), (1, 17, 8, 3, 12),
  (0, 0, 5, 5, 13), (1, 7, 5, 5, 13), (0, 12, 11, 8, 6), (1, 1, 3, 4, 14), (1, 17, 7, 2, 13), (2, 2, 8, 12, 0),
  (0, 0, 0, 0, 15)
]

private def t3 : List Witness := [
  (0, 0, 9, 9, 8), (0, 0, 1, 1, 15), (0, 0, 4, 4, 14), (0, 12, 12, 9, 2), (0, 12, 10, 7, 9), (1, 1, 1, 2, 15),
  (2, 10, 2, 4, 14), (0, 0, 2, 2, 15), (0, 12, 3, 0, 15), (0, 24, 15, 3, 1), (0, 0, 10, 10, 6), (1, 7, 10, 10, 6),
  (0, 12, 9, 6, 11), (1, 1, 2, 3, 15), (2, 2, 4, 8, 12), (0, 12, 6, 3, 14), (0, 12, 4, 1, 15), (0, 0, 3, 3, 15),
  (0, 24, 12, 0, 10), (1, 23, 10, 0, 12), (0, 0, 5, 5, 14), (1, 7, 5, 5, 14), (2, 22, 6, 0, 14), (0, 0, 8, 8, 11),
  (0, 12, 12, 9, 5)
]

private def t4 : List Witness := [
  (0, 0, 11, 11, 3), (1, 7, 11, 11, 3), (2, 22, 8, 2, 13), (0, 12, 5, 2, 15), (1, 1, 6, 7, 13), (0, 0, 0, 0, 16),
  (0, 0, 4, 4, 15), (0, 0, 1, 1, 16), (0, 24, 15, 3, 5), (1, 23, 13, 3, 9), (0, 12, 7, 4, 14), (0, 0, 9, 9, 10),
  (1, 17, 6, 1, 15), (0, 0, 2, 2, 16), (0, 12, 3, 0, 16), (0, 12, 11, 8, 9), (0, 0, 7, 7, 13), (0, 0, 6, 6, 14),
  (0, 12, 13, 10, 0), (0, 12, 6, 3, 15), (1, 1, 10, 11, 7), (0, 0, 8, 8, 12), (0, 12, 4, 1, 16), (0, 0, 3, 3, 16),
  (0, 0, 5, 5, 15)
]

private def t5 : List Witness := [
  (0, 24, 16, 4, 2), (1, 23, 14, 4, 8), (0, 0, 11, 11, 6), (1, 17, 7, 2, 15), (2, 14, 2, 2, 16), (0, 0, 10, 10, 9),
  (1, 1, 3, 4, 16), (0, 0, 9, 9, 11), (1, 7, 9, 9, 11), (0, 12, 5, 2, 16), (0, 12, 9, 6, 13), (1, 1, 5, 6, 15),
  (0, 0, 4, 4, 16), (0, 0, 0, 0, 17), (0, 12, 7, 4, 15), (0, 0, 1, 1, 17), (0, 0, 12, 12, 2), (0, 12, 10, 7, 12),
  (0, 0, 7, 7, 14), (1, 1, 1, 2, 17), (2, 2, 6, 10, 12), (0, 0, 2, 2, 17), (0, 12, 3, 0, 17), (1, 17, 8, 3, 15),
  (0, 0, 10, 10, 10)
]

theorem OMA.solution : OMA.R_oeis_a282013_R1_H1_R1_H1_R1.H2 := by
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
  intro n hlo hhi
  by_cases hc0 : n ≤ 175
  · obtain ⟨⟨rx, r, y, z, u⟩, hw⟩ := checkList_mem hok0 (n - 151) (by omega)
    have heq : 151 + (n - 151) = n := by omega
    rw [heq] at hw
    exact (Set.ncard_pos (finite_P n)).mpr ⟨(rx * rx, y, z, u), P_of_checkOne hw⟩
  by_cases hc1 : n ≤ 200
  · obtain ⟨⟨rx, r, y, z, u⟩, hw⟩ := checkList_mem hok1 (n - 176) (by omega)
    have heq : 176 + (n - 176) = n := by omega
    rw [heq] at hw
    exact (Set.ncard_pos (finite_P n)).mpr ⟨(rx * rx, y, z, u), P_of_checkOne hw⟩
  by_cases hc2 : n ≤ 225
  · obtain ⟨⟨rx, r, y, z, u⟩, hw⟩ := checkList_mem hok2 (n - 201) (by omega)
    have heq : 201 + (n - 201) = n := by omega
    rw [heq] at hw
    exact (Set.ncard_pos (finite_P n)).mpr ⟨(rx * rx, y, z, u), P_of_checkOne hw⟩
  by_cases hc3 : n ≤ 250
  · obtain ⟨⟨rx, r, y, z, u⟩, hw⟩ := checkList_mem hok3 (n - 226) (by omega)
    have heq : 226 + (n - 226) = n := by omega
    rw [heq] at hw
    exact (Set.ncard_pos (finite_P n)).mpr ⟨(rx * rx, y, z, u), P_of_checkOne hw⟩
  by_cases hc4 : n ≤ 275
  · obtain ⟨⟨rx, r, y, z, u⟩, hw⟩ := checkList_mem hok4 (n - 251) (by omega)
    have heq : 251 + (n - 251) = n := by omega
    rw [heq] at hw
    exact (Set.ncard_pos (finite_P n)).mpr ⟨(rx * rx, y, z, u), P_of_checkOne hw⟩
  obtain ⟨⟨rx, r, y, z, u⟩, hw⟩ := checkList_mem hok5 (n - 276) (by omega)
  have heq : 276 + (n - 276) = n := by omega
  rw [heq] at hw
  exact (Set.ncard_pos (finite_P n)).mpr ⟨(rx * rx, y, z, u), P_of_checkOne hw⟩
