import OMAReductions.R_oeis_a100571_R1_H1_R1

-- Credit: @ordinarybob
-- Source: https://oeis.org/A100571

namespace OMA.P_oeis_a100571_R1_H1_R1_H1

private def primeList : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263]

private lemma count_prime_eq (n : ℕ) :
    Nat.count Nat.Prime n = ((List.range n).filter (fun x => decide x.Prime)).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ, List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hp : n.Prime <;> simp [hp]

private lemma primeList_ok :
    ∀ k : Fin 56,
      (primeList.getD k.val 0).Prime ∧
      ((List.range (primeList.getD k.val 0)).filter (fun x => decide x.Prime)).length = k.val := by
  decide +kernel

private lemma nth_prime_eq (k : ℕ) (hk : k < 56) :
    Nat.nth Nat.Prime k = primeList.getD k 0 := by
  obtain ⟨hp, hc⟩ := primeList_ok ⟨k, hk⟩
  have hcnt : Nat.count Nat.Prime (primeList.getD k 0) = k := by
    rw [count_prime_eq, hc]
  simpa only [hcnt] using Nat.nth_count hp

private lemma check_case (m i S : ℕ) (hm : 2 ≤ m) (hbound : i + m - 2 < 56)
    (hsum : (∑ j ∈ Finset.range (m - 1), primeList.getD (i + j) 0) = S)
    (hlt : S + primeList.getD (i + m - 2) 0 < m ^ 3)
    (hp : (m ^ 3 - S).Prime) :
    ∃ i : ℕ, let s := ∑ j ∈ Finset.range (m - 1), Nat.nth Nat.Prime (i + j)
      s + Nat.nth Nat.Prime (i + m - 2) < m ^ 3 ∧ (m ^ 3 - s).Prime := by
  refine ⟨i, ?_⟩
  have hs : (∑ j ∈ Finset.range (m - 1), Nat.nth Nat.Prime (i + j)) = S := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact nth_prime_eq (i + j) (by omega)
  dsimp only
  rw [hs, nth_prime_eq (i + m - 2) hbound]
  exact ⟨hlt, hp⟩

end OMA.P_oeis_a100571_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a100571_R1_H1_R1.H1 := by
  intro m hlo hhi heven
  have hcases : m = 26 ∨ m = 28 ∨ m = 30 ∨ m = 32 ∨ m = 34 ∨ m = 36 ∨ m = 38 ∨
      m = 40 ∨ m = 42 ∨ m = 44 ∨ m = 46 ∨ m = 48 ∨ m = 50 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_oeis_a100571_R1_H1_R1_H1.check_case 26 1 1159 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact OMA.P_oeis_a100571_R1_H1_R1_H1.check_case 28 2 1475 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact OMA.P_oeis_a100571_R1_H1_R1_H1.check_case 30 1 1591 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact OMA.P_oeis_a100571_R1_H1_R1_H1.check_case 32 4 2259 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact OMA.P_oeis_a100571_R1_H1_R1_H1.check_case 34 3 2417 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact OMA.P_oeis_a100571_R1_H1_R1_H1.check_case 36 4 2897 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact OMA.P_oeis_a100571_R1_H1_R1_H1.check_case 38 1 2745 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact OMA.P_oeis_a100571_R1_H1_R1_H1.check_case 40 6 3987 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact OMA.P_oeis_a100571_R1_H1_R1_H1.check_case 42 6 4397 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact OMA.P_oeis_a100571_R1_H1_R1_H1.check_case 44 12 6141 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact OMA.P_oeis_a100571_R1_H1_R1_H1.check_case 46 8 5753 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact OMA.P_oeis_a100571_R1_H1_R1_H1.check_case 48 5 5561 (by decide) (by decide) (by decide) (by decide) (by norm_num)
  · exact OMA.P_oeis_a100571_R1_H1_R1_H1.check_case 50 7 6543 (by decide) (by decide) (by decide) (by decide) (by norm_num)
