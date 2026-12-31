import OMAReductions.R_oeis_a081885_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Sum the level-set estimates by descending induction on the threshold. -/

theorem OMA.solution : OMA.R_oeis_a081885_R1_H2_R1.H1 := by
  intro s f A B hB hA k
  let T (j : ℕ) := ∑ n ∈ s, (f n - j)
  have zero (j : ℕ) (hj : B ≤ j) : T j = 0 :=
    Finset.sum_eq_zero fun n hn => Nat.sub_eq_zero_of_le ((hB n hn).trans hj)
  change k * T k ≤ A + k * (B - k)
  by_cases hk : k ≤ B
  · induction hk using Nat.decreasingInduction with
    | self => simp [zero B le_rfl]
    | of_succ j hj ih =>
      let c := (s.filter fun n => j < f n).card
      have layer : T j = T (j+1) + c := by
        have count : c = ∑ n ∈ s, if j < f n then 1 else 0 := by
          simp only [Finset.sum_boole, Nat.cast_id, c]
        rw [count]
        unfold T
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n _
        split <;> omega
      have bound : j*(j+1)*c ≤ A + j*(j+1) := by
        calc
          _ ≤ j*(j+1)*(c-1+1) := Nat.mul_le_mul_left _ (by omega)
          _ = j*(j+1)*(c-1) + j*(j+1) := by ring
          _ ≤ _ := Nat.add_le_add_right (hA j) _
      apply Nat.le_of_mul_le_mul_left _ (show 0 < j + 1 by omega)
      calc
        _ = j * ((j+1) * T (j+1)) + j*(j+1)*c := by rw [layer]; ring
        _ ≤ j * (A + (j+1)*(B-(j+1))) + (A + j*(j+1)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) bound
        _ = (j+1) * (A + j*(B-j)) := by
          rw [show B - j = B - (j+1) + 1 by omega]
          ring
  · rw [zero k (by omega), Nat.mul_zero]
    exact Nat.zero_le _
