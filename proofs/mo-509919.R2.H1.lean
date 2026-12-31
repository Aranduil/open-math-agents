import OMAReductions.R_mo_509919_R2

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_509919 (sumSqSmallestDivisors)

theorem OMA.solution : OMA.R_mo_509919_R2.H1 := by
  intro p a k hp _ha hk _hcard
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hOne : 1 ∈ (p ^ a).divisors.sort (· ≤ ·) :=
    (Finset.mem_sort (· ≤ ·)).mpr (Nat.one_mem_divisors.mpr (pow_ne_zero _ hp.ne_zero))
  have hSorted : ((p ^ a).divisors.sort (· ≤ ·)).Pairwise (· < ·) :=
    (Finset.sortedLT_sort _).pairwise
  unfold sumSqSmallestDivisors
  cases h : (p ^ a).divisors.sort (· ≤ ·) with
  | nil => simp [h] at hOne
  | cons d ds =>
    rw [h, List.pairwise_cons] at hSorted
    have hdMem : d ∈ (p ^ a).divisors := (Finset.mem_sort (· ≤ ·)).mp (by simp [h])
    obtain ⟨i, _, hi⟩ := (Nat.mem_divisors_prime_pow hp a).mp hdMem
    have hdPos : 0 < d := hi ▸ pow_pos hp.pos i
    have hd : d = 1 := by
      rcases (show 1 = d ∨ 1 ∈ ds from by simpa [h] using hOne) with hEq | hTail
      · exact hEq.symm
      · have := hSorted.1 1 hTail
        omega
    have hTailSum : p ∣ ((ds.take j).map (fun x => x ^ 2)).sum := by
      apply List.dvd_sum
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hbTail : b ∈ ds := (List.take_sublist j ds).subset hb
      have hbGt : d < b := hSorted.1 b hbTail
      have hbDiv : b ∈ (p ^ a).divisors := (Finset.mem_sort (· ≤ ·)).mp (by simp [h, hbTail])
      obtain ⟨m, _, rfl⟩ := (Nat.mem_divisors_prime_pow hp a).mp hbDiv
      have hm : m ≠ 0 := by
        rintro rfl
        simp [hd] at hbGt
      exact dvd_pow (dvd_pow_self p hm) (by decide)
    rw [List.take_succ_cons, List.map_cons, List.sum_cons, hd, one_pow, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hTailSum, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt]
