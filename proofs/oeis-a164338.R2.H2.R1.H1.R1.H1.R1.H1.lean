import OMAReductions.R_oeis_a164338_R2_H2_R1_H1_R1_H1_R1

/-!
The RATS orbit starting at nine.

The initial segment is 9, 18, 99, 189, 117. From that point the
orbit alternates between 117 and 288. The formula below gives
every term of the periodic tail and exhibits a collision.
-/

open OMA.S_oeis_a164338

private lemma first_steps :
    rats 9 = 18 ∧ rats 18 = 99 ∧ rats 99 = 189 ∧ rats 189 = 117 ∧
    rats 117 = 288 ∧ rats 288 = 117 := by
  simp only [rats, List.mergeSort_eq_insertionSort]
  decide +kernel

private lemma orbit (k : ℕ) :
    (rats^[4 + k]) 9 = if k % 2 = 0 then 117 else 288 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := first_steps
  induction k with
  | zero =>
    change rats (rats (rats (rats 9))) = 117
    rw [h₀, h₁, h₂, h₃]
  | succ k ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply', ih]
    by_cases he : k % 2 = 0
    · rw [if_pos he, h₄, if_neg (by omega)]
    · rw [if_neg he, h₅, if_pos (by omega)]

theorem OMA.solution : OMA.R_oeis_a164338_R2_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hlo hhi _ _ hmod hinj
  have hn : n = 9 := by omega
  subst n
  have collision : (rats^[4 + 0]) 9 = (rats^[4 + 2]) 9 :=
    (orbit 0).trans (orbit 2).symm
  exact (by decide : 4 + 0 ≠ (4 + 2 : ℕ)) (hinj collision)
