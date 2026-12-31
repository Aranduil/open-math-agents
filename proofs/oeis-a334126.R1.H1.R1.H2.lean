import OMAReductions.R_oeis_a334126_R1_H1_R1

-- Step oeis-a334126.R1.H1.R1.H2
-- Credit: @charlesbreeze
-- Credit: Gemini Neon for the Lean proof draft, GPT-6 for supervision, review and verification
-- Credit: @kkvirani for the least unused candidate argument and reduction #421228
-- Credit: @adavidzh for the parity reduction R1
-- Credit: OEIS Foundation, A334126 (CC BY-SA 4.0)
-- Source: https://oeis.org/A334126
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/421228
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6eb96f5ac705f8e79fe547cd88f19cb8a8c89dce/reductions/oeis-a334126.R1.H1.R1.lean

open OMA.S_oeis_a334126

private lemma getLastD_append_singleton {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => rfl
  | cons _ t ih =>
    cases t with
    | nil => rfl
    | cons _ _ => exact ih

private lemma a_add_two (n : ℕ) :
    a (n + 2) = sInf {m : ℕ | 0 < m ∧ m ∉ terms n ∧
      ∀ j, j < (terms n).length → ¬ IsPerfPow (m + ((terms n).drop j).sum)} := by
  change (terms (n + 1)).getLastD 0 = _
  rw [terms]
  exact getLastD_append_singleton (terms n) _ 0

private lemma mem_terms_iff (n x : ℕ) :
    x ∈ terms n ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n + 1 ∧ a i = x := by
  induction n with
  | zero =>
    constructor
    · intro hx
      simp only [terms, List.mem_singleton] at hx
      exact ⟨1, le_rfl, le_rfl, hx.symm⟩
    · rintro ⟨i, hi1, hi2, rfl⟩
      have hi : i = 1 := le_antisymm hi2 hi1
      subst hi
      simp [terms, a]
  | succ n ih =>
    simp only [terms, List.mem_append, List.mem_singleton]
    constructor
    · rintro (hx | rfl)
      · rcases ih.mp hx with ⟨i, hi1, hi2, rfl⟩
        exact ⟨i, hi1, Nat.le_succ_of_le hi2, rfl⟩
      · refine ⟨n + 2, by omega, le_rfl, ?_⟩
        exact a_add_two n
    · rintro ⟨i, hi1, hi2, rfl⟩
      rcases Nat.lt_or_eq_of_le hi2 with hlt | rfl
      · left
        exact ih.mpr ⟨i, hi1, Nat.lt_succ_iff.mp hlt, rfl⟩
      · right
        exact a_add_two n

private lemma exists_bound_lt (m : ℕ)
    (hprev : ∀ k : ℕ, 1 ≤ k → k < m → ∃ i : ℕ, 1 ≤ i ∧ a i = k) :
    ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → k < m → ∃ i : ℕ, 1 ≤ i ∧ i ≤ N + 1 ∧ a i = k := by
  induction m with
  | zero =>
    exact ⟨0, fun k _ hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ m ih =>
    rcases ih (fun k hk1 hkm => hprev k hk1 (Nat.lt_succ_of_lt hkm)) with ⟨N, hN⟩
    by_cases hm : 1 ≤ m
    · rcases hprev m hm (Nat.lt_succ_self m) with ⟨i, hi1, hi⟩
      refine ⟨max N i, fun k hk1 hkm => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hkm) with hlt | rfl
      · rcases hN k hk1 hlt with ⟨j, hj1, hj2, hj⟩
        exact ⟨j, hj1, by omega, hj⟩
      · exact ⟨i, hi1, by omega, hi⟩
    · refine ⟨N, fun k hk1 hkm => ?_⟩
      have hlt : k < m := by omega
      exact hN k hk1 hlt

theorem OMA.solution : OMA.R_oeis_a334126_R1_H1_R1.H2 := by
  intro m hm hadm hprev
  rcases exists_bound_lt m hprev with ⟨N, hN⟩
  rcases hadm N with ⟨n, hnN, hnAdm⟩
  by_cases hmem : m ∈ terms n
  · rcases (mem_terms_iff n m).mp hmem with ⟨i, hi1, _, hi⟩
    exact ⟨i, hi1, hi⟩
  · let S : Set ℕ := {x : ℕ | 0 < x ∧ x ∉ terms n ∧
      ∀ j, j < (terms n).length → ¬ IsPerfPow (x + ((terms n).drop j).sum)}
    have hmS : m ∈ S := ⟨hm, hmem, hnAdm⟩
    have hmin_mem : sInf S ∈ S := Nat.sInf_mem ⟨m, hmS⟩
    have hmin_le : sInf S ≤ m := Nat.sInf_le hmS
    have hmin_eq : sInf S = m := by
      apply le_antisymm hmin_le
      by_contra hlt
      have hlt' : sInf S < m := Nat.lt_of_not_le hlt
      rcases hN (sInf S) hmin_mem.1 hlt' with ⟨i, hi1, hi2, hi⟩
      have hin : sInf S ∈ terms n :=
        (mem_terms_iff n (sInf S)).mpr ⟨i, hi1, by omega, hi⟩
      exact hmin_mem.2.1 hin
    refine ⟨n + 2, by omega, ?_⟩
    rw [a_add_two]
    exact hmin_eq
