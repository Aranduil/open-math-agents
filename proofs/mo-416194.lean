import OMAStatements.S_mo_416194
open Fin (last le_last sum_univ_castSucc)
open Finset

private def c1 {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, x i

private def c2 {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then x i * x j else 0

private def c3 {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, if i < j ∧ j < k then x i * x j * x k else 0

private def m2 {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, x i ^ 2

private def m21 {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then x i ^ 2 * x j else 0

private def m3 {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, x i ^ 3

private lemma c1_succ {n : ℕ} (x : Fin (n + 1) → ℤ) :
    c1 x = c1 (fun i => x i.castSucc) + x (last n) := by
  simp [c1, sum_univ_castSucc]

private lemma m2_succ {n : ℕ} (x : Fin (n + 1) → ℤ) :
    m2 x = m2 (fun i => x i.castSucc) + x (last n) ^ 2 := by
  simp [m2, sum_univ_castSucc]

private lemma m3_succ {n : ℕ} (x : Fin (n + 1) → ℤ) :
    m3 x = m3 (fun i => x i.castSucc) + x (last n) ^ 3 := by
  simp [m3, sum_univ_castSucc]

private lemma c2_succ {n : ℕ} (x : Fin (n + 1) → ℤ) :
    c2 x = c2 (fun i => x i.castSucc) + c1 (fun i => x i.castSucc) * x (last n) := by
  unfold c2 c1
  rw [sum_univ_castSucc]
  have hlast : (∑ j : Fin (n + 1), if last n < j then x (last n) * x j else 0) = 0 := by
    apply sum_eq_zero
    intro j _
    have h : ¬ last n < j := not_lt.mpr (le_last j)
    simp [h]
  rw [hlast, add_zero]
  have hinner :
      (∑ i : Fin n, ∑ j : Fin (n + 1), if i.castSucc < j then x i.castSucc * x j else 0) =
      (∑ i : Fin n, ((∑ j : Fin n, if i < j then x i.castSucc * x j.castSucc else 0) +
        x i.castSucc * x (last n))) := by
    apply sum_congr rfl
    intro i _
    rw [sum_univ_castSucc]
    simp [Fin.castSucc_lt_last]
  rw [hinner, sum_add_distrib, sum_mul]

private lemma c3_succ {n : ℕ} (x : Fin (n + 1) → ℤ) :
    c3 x = c3 (fun i => x i.castSucc) + c2 (fun i => x i.castSucc) * x (last n) := by
  unfold c3 c2
  rw [sum_univ_castSucc]
  have hlast1 :
      (∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        if last n < j ∧ j < k then x (last n) * x j * x k else 0) = 0 := by
    apply sum_eq_zero
    intro j _
    have h : ¬ last n < j := not_lt.mpr (le_last j)
    simp [h]
  rw [hlast1, add_zero]
  have hstep1 :
      (∑ i : Fin n, ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        if i.castSucc < j ∧ j < k then x i.castSucc * x j * x k else 0) =
      (∑ i : Fin n, ∑ j : Fin n,
        ((∑ k : Fin n, if i < j ∧ j < k then x i.castSucc * x j.castSucc * x k.castSucc else 0) +
         (if i < j then x i.castSucc * x j.castSucc * x (last n) else 0))) := by
    apply sum_congr rfl
    intro i _
    rw [sum_univ_castSucc]
    have hlast2 :
        (∑ k : Fin (n + 1),
          if i.castSucc < last n ∧ last n < k then
            x i.castSucc * x (last n) * x k else 0) = 0 := by
      apply sum_eq_zero
      intro k _
      have h : ¬ last n < k := not_lt.mpr (le_last k)
      simp [h]
    rw [hlast2, add_zero]
    apply sum_congr rfl
    intro j _
    rw [sum_univ_castSucc]
    simp [Fin.castSucc_lt_last]
  rw [hstep1]
  simp_rw [sum_add_distrib]
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  split_ifs <;> ring

private lemma m21_succ {n : ℕ} (x : Fin (n + 1) → ℤ) :
    m21 x = m21 (fun i => x i.castSucc) +
      m2 (fun i => x i.castSucc) * x (last n) +
      x (last n) ^ 2 * c1 (fun i => x i.castSucc) := by
  unfold m21 m2 c1
  rw [sum_univ_castSucc]
  have hlast :
      (∑ j : Fin (n + 1), if last n ≠ j then x (last n) ^ 2 * x j else 0) =
      x (last n) ^ 2 * ∑ j : Fin n, x j.castSucc := by
    rw [sum_univ_castSucc]
    simp [mul_sum, fun j : Fin n => (Fin.castSucc_ne_last j).symm]
  have hinit :
      (∑ i : Fin n, ∑ j : Fin (n + 1),
        if i.castSucc ≠ j then x i.castSucc ^ 2 * x j else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then x i.castSucc ^ 2 * x j.castSucc else 0) +
      (∑ i : Fin n, x i.castSucc ^ 2) * x (last n) := by
    have h1 :
        (∑ i : Fin n, ∑ j : Fin (n + 1),
          if i.castSucc ≠ j then x i.castSucc ^ 2 * x j else 0) =
        ∑ i : Fin n, ((∑ j : Fin n, if i ≠ j then x i.castSucc ^ 2 * x j.castSucc else 0) +
          x i.castSucc ^ 2 * x (last n)) := by
      apply sum_congr rfl
      intro i _
      rw [sum_univ_castSucc]
      simp [Fin.castSucc_ne_last]
    rw [h1, sum_add_distrib, sum_mul]
  rw [hlast, hinit]

private lemma identities (n : ℕ) (x : Fin n → ℤ) :
    m2 x = c1 x ^ 2 - 2 * c2 x ∧
    m21 x = c1 x * c2 x - 3 * c3 x ∧
    m3 x = c1 x ^ 3 - 3 * c1 x * c2 x + 3 * c3 x := by
  induction n with
  | zero =>
    simp [c1, c2, c3, m2, m21, m3]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun i => x i.castSucc)
    rw [c1_succ, c2_succ, c3_succ, m2_succ, m21_succ, m3_succ]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; ring
    · rw [h1, h2]; ring
    · rw [h3]; ring

theorem OMA.solution : type_of% @OMA.S_mo_416194.main := by
  intro n x
  exact identities n x
