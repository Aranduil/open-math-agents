import OMAReductions.R_oeis_a364969_R1

-- Source: https://oeis.org/A364969
-- Prefix facts retained from the previous proof, upstream blob
-- d44f27920635ecb8f4d96d4170d0193c565e0c56.
namespace OMA.A364969H1

open OMA.S_oeis_a364969

private def next (m : ℕ) : ℕ :=
  if m = 0 then 1
  else if (m + 1) % 2 = 0 then (pre m).getD ((pre m).getLastD 0 - 1) 0
  else (pre m).count ((pre m).getLastD 0)

private theorem pre_succ (m : ℕ) : pre (m + 1) = pre m ++ [next m] := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rfl
  · simp only [pre, next, if_neg hm.ne']
    split_ifs <;> rfl

private theorem pre_length (m : ℕ) : (pre m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [pre_succ, ih]

private theorem a_succ (m : ℕ) : a (m + 1) = next m := by
  unfold a
  rw [pre_succ, List.getD_append_right _ _ _ _ (by simp [pre_length])]
  simp [pre_length]

private theorem last_pre {m : ℕ} (hm : 1 ≤ m) : (pre m).getLastD 0 = a m := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  simp [pre_succ, a_succ]

private theorem odd_readout {m : ℕ} (hm : 1 ≤ m) (ho : (m + 1) % 2 ≠ 0) :
    a (m + 1) = (pre m).count (a m) := by
  rw [a_succ, next, if_neg (by omega : m ≠ 0), if_neg ho, last_pre hm]

/-- A valid even lookup selects an element of the previous prefix. -/
private theorem even_old {m : ℕ} (hm : 1 ≤ m) (he : (m + 1) % 2 = 0)
    (hbound : ∀ x ∈ pre m, x ≤ m) : next m ∈ pre m := by
  obtain ⟨i, hi⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  have hlast : (pre m).getLastD 0 ∈ pre m := by
    rw [hi, pre_succ]
    simp
  have hi' : (pre m).getLastD 0 - 1 < (pre m).length := by
    have h := hbound _ hlast
    rw [pre_length]
    omega
  simpa only [next, if_neg (by omega : m ≠ 0), if_pos he, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi', Option.getD_some] using List.getElem_mem hi'

/-- The prefix invariant only needs an upper bound on the stored values. -/
private theorem prefix_bound (m : ℕ) : ∀ x ∈ pre m, x ≤ m := by
  induction m with
  | zero => simp [pre]
  | succ m ih =>
    rw [pre_succ]
    simp only [List.mem_append, List.mem_singleton]
    rintro x (hx | rfl)
    · exact (ih x hx).trans (Nat.le_succ m)
    by_cases hm : m = 0
    · subst m
      decide
    by_cases he : (m + 1) % 2 = 0
    · exact (ih _ (even_old (by omega) he ih)).trans (Nat.le_succ m)
    · have hc := List.count_le_length (l := pre m) (a := (pre m).getLastD 0)
      simpa [next, if_neg hm, if_neg he, pre_length] using hc.trans
        (show (pre m).length ≤ m + 1 by simp [pre_length])

private theorem count_step (m x : ℕ) :
    (pre (m + 1)).count x = (pre m).count x + if a (m + 1) = x then 1 else 0 := by
  rw [pre_succ, a_succ, List.count_append]
  by_cases h : next m = x <;> simp [h]

private theorem no_odd_one {n : ℕ} (hn : 3 ≤ n) (ho : n % 2 ≠ 0) : a n ≠ 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have he : a (m + 1) ∈ pre m := by
    rw [a_succ]
    exact even_old (by omega) (by omega) (prefix_bound m)
  have hp := List.count_pos_iff.mpr he
  rw [odd_readout (m := m + 1) (by omega) ho, count_step, if_pos rfl]
  omega

-- Advance by a single occurrence, keeping the count constant in the gap.
private theorem hits (hi : Set.Infinite {n : ℕ | a n = 1}) (k : ℕ) :
    ∃ n, 0 < n ∧ a n = 1 ∧ (pre n).count 1 = k + 1 := by
  classical
  induction k with
  | zero => exact ⟨1,by decide,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨m,hm,_,old⟩ := ih
    have ex : ∃ n, m < n ∧ a n = 1 := by
      obtain ⟨i,e,p⟩ := hi.exists_gt m
      exact ⟨i,p,e⟩
    obtain ⟨lt,atOne⟩ := Nat.find_spec ex
    have gap (j : ℕ) (lo : m ≤ j) (up : j < Nat.find ex) :
        (pre j).count 1 = k+1 := by
      induction j, lo using Nat.le_induction with
      | base => exact old
      | succ j hj ih =>
        rw [count_step,if_neg (fun e => Nat.find_min ex up ⟨by omega,e⟩)]
        exact ih (by omega)
    obtain ⟨j,e⟩ : ∃ j, Nat.find ex = j+1 := ⟨Nat.find ex-1,by omega⟩
    refine ⟨Nat.find ex,by omega,atOne,?_⟩
    rw [e] at atOne ⊢
    rw [count_step,if_pos atOne,gap j (by omega) (by omega)]

end OMA.A364969H1

open OMA.S_oeis_a364969 OMA.A364969H1 in
theorem OMA.solution : OMA.R_oeis_a364969_R1.H1 := by
  intro hi k hk
  by_cases h : k = 1
  · exact ⟨1,le_rfl,h.symm⟩
  obtain ⟨n,hn,e,c⟩ := hits hi (k-1)
  have he : n % 2 = 0 := by
    by_contra ho
    have len := List.count_le_length (a := 1) (l := pre n)
    rw [pre_length] at len
    exact no_odd_one (by omega) ho e
  exact ⟨n+1,by omega,(odd_readout (by omega) (by omega)).trans (by rw [e,c];omega)⟩
