import OMAReductions.R_oeis_a269304_R4_H2_R1_H1_R1_H1_R1

-- Credit: @vavo

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open OMA.S_oeis_a269304

private def reach (x y : ℕ) : Prop := ∃ i : ℕ, step^[i] x = y

private lemma advance {x y z : ℕ} (e : step x = y) (h : reach y z) : reach x z := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by rw [Function.iterate_succ_apply, e, hi]⟩

private lemma stopAt (x : ℕ) : reach x x := ⟨0, rfl⟩

private lemma meet {x y z : ℕ} (a : reach x z) (b : reach y z) :
    ∃ i j : ℕ, step^[i] x = step^[j] y := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  exact ⟨i,j,hi.trans hj.symm⟩


private lemma pf1 : (1 : ℕ).primeFactors.sup id = 0 := by simp

private lemma factor (p q a b : ℕ) (hp : p.Prime) (hq : q ≠ 0)
    (ha : q.primeFactors.sup id = a) (hb : max p a = b) :
    (p*q).primeFactors.sup id = b := by
  rw [Nat.primeFactors_mul hp.ne_zero hq, Finset.sup_union, hp.primeFactors,
    Finset.sup_singleton, ha]
  exact hb

private lemma e1 : step 1 = 3 := by unfold step; rw [pf1]; decide
private lemma pf3 : (Nat.primeFactors 3).sup id = 3 := factor 3 1 0 3 (by norm_num) (by decide) pf1 (by decide)
private lemma e3 : step 3 = 5 := by unfold step; rw [pf3]; decide
private lemma pf5 : (Nat.primeFactors 5).sup id = 5 := factor 5 1 0 5 (by norm_num) (by decide) pf1 (by decide)
private lemma e5 : step 5 = 7 := by unfold step; rw [pf5]; decide
private lemma pf7 : (Nat.primeFactors 7).sup id = 7 := factor 7 1 0 7 (by norm_num) (by decide) pf1 (by decide)
private lemma e7 : step 7 = 9 := by unfold step; rw [pf7]; decide
private lemma pf9 : (Nat.primeFactors 9).sup id = 3 := factor 3 3 3 3 (by norm_num) (by decide) pf3 (by decide)
private lemma e9 : step 9 = 13 := by unfold step; rw [pf9]; decide
private lemma pf13 : (Nat.primeFactors 13).sup id = 13 := factor 13 1 0 13 (by norm_num) (by decide) pf1 (by decide)
private lemma e13 : step 13 = 15 := by unfold step; rw [pf13]; decide
private lemma pf15 : (Nat.primeFactors 15).sup id = 5 := factor 5 3 3 5 (by norm_num) (by decide) pf3 (by decide)
private lemma e15 : step 15 = 19 := by unfold step; rw [pf15]; decide
private lemma pf19 : (Nat.primeFactors 19).sup id = 19 := factor 19 1 0 19 (by norm_num) (by decide) pf1 (by decide)
private lemma e19 : step 19 = 21 := by unfold step; rw [pf19]; decide
private lemma pf21 : (Nat.primeFactors 21).sup id = 7 := factor 7 3 3 7 (by norm_num) (by decide) pf3 (by decide)
private lemma e21 : step 21 = 25 := by unfold step; rw [pf21]; decide
private lemma pf23 : (Nat.primeFactors 23).sup id = 23 := factor 23 1 0 23 (by norm_num) (by decide) pf1 (by decide)
private lemma e23 : step 23 = 25 := by unfold step; rw [pf23]; decide
private lemma pf25 : (Nat.primeFactors 25).sup id = 5 := factor 5 5 5 5 (by norm_num) (by decide) pf5 (by decide)
private lemma e25 : step 25 = 31 := by unfold step; rw [pf25]; decide
private lemma pf31 : (Nat.primeFactors 31).sup id = 31 := factor 31 1 0 31 (by norm_num) (by decide) pf1 (by decide)
private lemma e31 : step 31 = 33 := by unfold step; rw [pf31]; decide
private lemma pf33 : (Nat.primeFactors 33).sup id = 11 := factor 11 3 3 11 (by norm_num) (by decide) pf3 (by decide)
private lemma e33 : step 33 = 37 := by unfold step; rw [pf33]; decide
private lemma pf37 : (Nat.primeFactors 37).sup id = 37 := factor 37 1 0 37 (by norm_num) (by decide) pf1 (by decide)
private lemma e37 : step 37 = 39 := by unfold step; rw [pf37]; decide
private lemma pf39 : (Nat.primeFactors 39).sup id = 13 := factor 13 3 3 13 (by norm_num) (by decide) pf3 (by decide)
private lemma e39 : step 39 = 43 := by unfold step; rw [pf39]; decide
private lemma pf43 : (Nat.primeFactors 43).sup id = 43 := factor 43 1 0 43 (by norm_num) (by decide) pf1 (by decide)
private lemma e43 : step 43 = 45 := by unfold step; rw [pf43]; decide
private lemma pf45 : (Nat.primeFactors 45).sup id = 5 := factor 5 9 3 5 (by norm_num) (by decide) pf9 (by decide)
private lemma e45 : step 45 = 55 := by unfold step; rw [pf45]; decide
private lemma pf47 : (Nat.primeFactors 47).sup id = 47 := factor 47 1 0 47 (by norm_num) (by decide) pf1 (by decide)
private lemma e47 : step 47 = 49 := by unfold step; rw [pf47]; decide
private lemma pf49 : (Nat.primeFactors 49).sup id = 7 := factor 7 7 7 7 (by norm_num) (by decide) pf7 (by decide)
private lemma e49 : step 49 = 57 := by unfold step; rw [pf49]; decide
private lemma pf53 : (Nat.primeFactors 53).sup id = 53 := factor 53 1 0 53 (by norm_num) (by decide) pf1 (by decide)
private lemma e53 : step 53 = 55 := by unfold step; rw [pf53]; decide
private lemma pf55 : (Nat.primeFactors 55).sup id = 11 := factor 11 5 5 11 (by norm_num) (by decide) pf5 (by decide)
private lemma e55 : step 55 = 61 := by unfold step; rw [pf55]; decide
private lemma pf57 : (Nat.primeFactors 57).sup id = 19 := factor 19 3 3 19 (by norm_num) (by decide) pf3 (by decide)
private lemma e57 : step 57 = 61 := by unfold step; rw [pf57]; decide
private lemma pf61 : (Nat.primeFactors 61).sup id = 61 := factor 61 1 0 61 (by norm_num) (by decide) pf1 (by decide)
private lemma e61 : step 61 = 63 := by unfold step; rw [pf61]; decide
private lemma pf63 : (Nat.primeFactors 63).sup id = 7 := factor 7 9 3 7 (by norm_num) (by decide) pf9 (by decide)
private lemma e63 : step 63 = 73 := by unfold step; rw [pf63]; decide
private lemma pf67 : (Nat.primeFactors 67).sup id = 67 := factor 67 1 0 67 (by norm_num) (by decide) pf1 (by decide)
private lemma e67 : step 67 = 69 := by unfold step; rw [pf67]; decide
private lemma pf69 : (Nat.primeFactors 69).sup id = 23 := factor 23 3 3 23 (by norm_num) (by decide) pf3 (by decide)
private lemma e69 : step 69 = 73 := by unfold step; rw [pf69]; decide
private lemma pf73 : (Nat.primeFactors 73).sup id = 73 := factor 73 1 0 73 (by norm_num) (by decide) pf1 (by decide)
private lemma e73 : step 73 = 75 := by unfold step; rw [pf73]; decide
private lemma pf75 : (Nat.primeFactors 75).sup id = 5 := factor 5 15 5 5 (by norm_num) (by decide) pf15 (by decide)
private lemma e75 : step 75 = 91 := by unfold step; rw [pf75]; decide
private lemma pf79 : (Nat.primeFactors 79).sup id = 79 := factor 79 1 0 79 (by norm_num) (by decide) pf1 (by decide)
private lemma e79 : step 79 = 81 := by unfold step; rw [pf79]; decide
private lemma pf27 : (Nat.primeFactors 27).sup id = 3 := factor 3 9 3 3 (by norm_num) (by decide) pf9 (by decide)
private lemma pf81 : (Nat.primeFactors 81).sup id = 3 := factor 3 27 3 3 (by norm_num) (by decide) pf27 (by decide)
private lemma e81 : step 81 = 109 := by unfold step; rw [pf81]; decide
private lemma pf83 : (Nat.primeFactors 83).sup id = 83 := factor 83 1 0 83 (by norm_num) (by decide) pf1 (by decide)
private lemma e83 : step 83 = 85 := by unfold step; rw [pf83]; decide
private lemma pf85 : (Nat.primeFactors 85).sup id = 17 := factor 17 5 5 17 (by norm_num) (by decide) pf5 (by decide)
private lemma e85 : step 85 = 91 := by unfold step; rw [pf85]; decide
private lemma pf89 : (Nat.primeFactors 89).sup id = 89 := factor 89 1 0 89 (by norm_num) (by decide) pf1 (by decide)
private lemma e89 : step 89 = 91 := by unfold step; rw [pf89]; decide
private lemma pf91 : (Nat.primeFactors 91).sup id = 13 := factor 13 7 7 13 (by norm_num) (by decide) pf7 (by decide)
private lemma e91 : step 91 = 99 := by unfold step; rw [pf91]; decide
private lemma pf97 : (Nat.primeFactors 97).sup id = 97 := factor 97 1 0 97 (by norm_num) (by decide) pf1 (by decide)
private lemma e97 : step 97 = 99 := by unfold step; rw [pf97]; decide
private lemma pf99 : (Nat.primeFactors 99).sup id = 11 := factor 11 9 3 11 (by norm_num) (by decide) pf9 (by decide)
private lemma e99 : step 99 = 109 := by unfold step; rw [pf99]; decide
private lemma pf103 : (Nat.primeFactors 103).sup id = 103 := factor 103 1 0 103 (by norm_num) (by decide) pf1 (by decide)
private lemma e103 : step 103 = 105 := by unfold step; rw [pf103]; decide
private lemma pf105 : (Nat.primeFactors 105).sup id = 7 := factor 7 15 5 7 (by norm_num) (by decide) pf15 (by decide)
private lemma e105 : step 105 = 121 := by unfold step; rw [pf105]; decide
private lemma pf109 : (Nat.primeFactors 109).sup id = 109 := factor 109 1 0 109 (by norm_num) (by decide) pf1 (by decide)
private lemma e109 : step 109 = 111 := by unfold step; rw [pf109]; decide
private lemma pf111 : (Nat.primeFactors 111).sup id = 37 := factor 37 3 3 37 (by norm_num) (by decide) pf3 (by decide)
private lemma e111 : step 111 = 115 := by unfold step; rw [pf111]; decide
private lemma pf113 : (Nat.primeFactors 113).sup id = 113 := factor 113 1 0 113 (by norm_num) (by decide) pf1 (by decide)
private lemma e113 : step 113 = 115 := by unfold step; rw [pf113]; decide
private lemma pf115 : (Nat.primeFactors 115).sup id = 23 := factor 23 5 5 23 (by norm_num) (by decide) pf5 (by decide)
private lemma e115 : step 115 = 121 := by unfold step; rw [pf115]; decide
private lemma pf11 : (Nat.primeFactors 11).sup id = 11 := factor 11 1 0 11 (by norm_num) (by decide) pf1 (by decide)
private lemma pf121 : (Nat.primeFactors 121).sup id = 11 := factor 11 11 11 11 (by norm_num) (by decide) pf11 (by decide)
private lemma e121 : step 121 = 133 := by unfold step; rw [pf121]; decide
private lemma pf127 : (Nat.primeFactors 127).sup id = 127 := factor 127 1 0 127 (by norm_num) (by decide) pf1 (by decide)
private lemma e127 : step 127 = 129 := by unfold step; rw [pf127]; decide
private lemma pf129 : (Nat.primeFactors 129).sup id = 43 := factor 43 3 3 43 (by norm_num) (by decide) pf3 (by decide)
private lemma e129 : step 129 = 133 := by unfold step; rw [pf129]; decide
private lemma pf131 : (Nat.primeFactors 131).sup id = 131 := factor 131 1 0 131 (by norm_num) (by decide) pf1 (by decide)
private lemma e131 : step 131 = 133 := by unfold step; rw [pf131]; decide
private lemma pf133 : (Nat.primeFactors 133).sup id = 19 := factor 19 7 7 19 (by norm_num) (by decide) pf7 (by decide)
private lemma e133 : step 133 = 141 := by unfold step; rw [pf133]; decide
private lemma pf139 : (Nat.primeFactors 139).sup id = 139 := factor 139 1 0 139 (by norm_num) (by decide) pf1 (by decide)
private lemma e139 : step 139 = 141 := by unfold step; rw [pf139]; decide
private lemma pf141 : (Nat.primeFactors 141).sup id = 47 := factor 47 3 3 47 (by norm_num) (by decide) pf3 (by decide)
private lemma e141 : step 141 = 145 := by unfold step; rw [pf141]; decide
private lemma pf145 : (Nat.primeFactors 145).sup id = 29 := factor 29 5 5 29 (by norm_num) (by decide) pf5 (by decide)
private lemma e145 : step 145 = 151 := by unfold step; rw [pf145]; decide

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_oeis_a269304_R4_H2_R1_H1_R1_H1_R1.H1 := by
  intro p lo hi hp h
  interval_cases p
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (stopAt 7)
      (advance e1 (advance e3 (advance e5 (stopAt 7))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (stopAt 13)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (stopAt 13))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (stopAt 19)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (stopAt 19))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e23 (stopAt 25))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (stopAt 25))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (stopAt 31)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (stopAt 31)))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (stopAt 37)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (stopAt 37)))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (stopAt 43)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (stopAt 43)))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e47 (advance e49 (advance e57 (stopAt 61))))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (stopAt 61))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e53 (stopAt 55))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (stopAt 55)))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (stopAt 61)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (stopAt 61))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e67 (advance e69 (stopAt 73)))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (stopAt 73))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (stopAt 73)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (stopAt 73))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e79 (advance e81 (stopAt 109)))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (stopAt 109))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e83 (advance e85 (stopAt 91)))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (stopAt 91))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e89 (stopAt 91))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (stopAt 91))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e97 (stopAt 99))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (stopAt 99)))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (advance e103 (advance e105 (stopAt 121)))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (stopAt 121)))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (stopAt 109)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (stopAt 109))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e113 (stopAt 115))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (stopAt 115))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e127 (advance e129 (stopAt 133)))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (stopAt 133))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact meet (advance e131 (stopAt 133))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (stopAt 133))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (advance e139 (stopAt 141))
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (stopAt 141)))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact (h (by decide)).elim
  · exact absurd hp (by decide)
  · exact meet (stopAt 151)
      (advance e1 (advance e3 (advance e5 (advance e7 (advance e9 (advance e13 (advance e15 (advance e19 (advance e21 (advance e25 (advance e31 (advance e33 (advance e37 (advance e39 (advance e43 (advance e45 (advance e55 (advance e61 (advance e63 (advance e73 (advance e75 (advance e91 (advance e99 (advance e109 (advance e111 (advance e115 (advance e121 (advance e133 (advance e141 (advance e145 (stopAt 151)))))))))))))))))))))))))))))))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
