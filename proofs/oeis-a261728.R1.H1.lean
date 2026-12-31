import OMAReductions.R_oeis_a261728_R1

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A261728 (V. Shevelev and P. Bala, 2015)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/298360
-- Credit: @sknowledge1 for the prefix argument in R2.
-- We describe the prefix via the inverse position and also prove
-- Peter Bala's order-twelve recurrence with the boundary n = 0.

open OMA.S_oeis_a261728

private def loc (v : ℕ) :=
  if v%3 = 0 then 2*(v/3) else if v%3 = 2 then 2*v+1 else if v%6 = 1 then v else v-1

private def outputAt (i : ℕ) :=
  if i%2 = 0 then 3*(i/2) else if i%6 = 1 then i else if i%6 = 3 then i+1 else i/2

private theorem left_inverse (x : ℕ) : loc (outputAt x) = x := by
  unfold loc outputAt
  split_ifs <;> omega

private theorem right_inverse (x : ℕ) : outputAt (loc x) = x := by
  unfold outputAt loc
  split_ifs <;> omega

private theorem offered_iff (L : List ℕ) (v : ℕ) :
    v ∈ candidates L ↔ (∃ i ∈ L, 3*i+1 = v) ∨ 2*v ∈ L := by
  simp only [candidates, List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,h⟩
    split_ifs at h
    · simp at h
      rcases h with e|e
      · exact Or.inl ⟨i,hi,e.symm⟩
      · exact Or.inr (by rwa [show 2*v = i by omega])
    · exact Or.inl ⟨i,hi,by simpa [eq_comm] using h⟩
  · rintro (⟨i,hi,rfl⟩|hi)
    · exact ⟨i,hi,by split_ifs <;> simp⟩
    · exact ⟨2*v,hi,by simp⟩

set_option maxHeartbeats 2400000 in
private theorem next_value (n : ℕ) (ih : ∀ v, v ∈ reversedPrefix n ↔ 0 < loc v ∧ loc v ≤ n) :
    reversedPrefix (n+1) = outputAt (n+1) :: reversedPrefix n := by
  by_cases hn : n = 0
  · subst n
    rfl
  by_cases he : (n+1)%2 = 0
  · simp [reversedPrefix, hn, he, outputAt]
  let L := reversedPrefix n
  let choices := (candidates L).filter fun v => !L.contains v
  have hits : outputAt (n+1) ∈ choices := by
    suffices h : outputAt (n+1) ∈ candidates (reversedPrefix n) by
      simp [choices, L, h, ih, left_inverse]
    simp only [offered_iff, ih]
    · unfold outputAt
      simp only [if_neg he]
      split_ifs
      · refine Or.inl ⟨n/3, ?_, by omega⟩
        unfold loc
        split_ifs <;> omega
      · refine Or.inl ⟨(n+1)/3, ?_, by omega⟩
        unfold loc
        split_ifs <;> omega
      · right
        unfold loc
        split_ifs <;> omega
  have lo : ∀ v ∈ choices, outputAt (n+1) ≤ v := by
    intro v hv
    have hc : v ∈ candidates L ∧ v ∉ L := by simpa [choices] using hv
    simp only [L, offered_iff, ih] at hc
    rcases hc with ⟨(⟨i,h,rfl⟩|h),fresh⟩ <;>
      unfold loc at h fresh <;> unfold outputAt <;> split_ifs at * <;> omega
  have minval := List.min?_eq_some_iff.mpr ⟨hits,lo⟩
  simp only [reversedPrefix, if_neg hn, if_neg he]
  change choices.min?.getD 0 :: L = _
  rw [minval]
  rfl

private theorem at_index_eq (n : ℕ) : term n = outputAt n := by
  have mem (j v : ℕ) : v ∈ reversedPrefix j ↔ 0 < loc v ∧ loc v ≤ j := by
    induction j generalizing v with
    | zero => simp [reversedPrefix]; omega
    | succ j ih =>
      rw [next_value j ih, List.mem_cons, ih]
      have h : v = outputAt (j+1) ↔ loc v = j+1 := by
        constructor
        · rintro rfl
          exact left_inverse _
        · intro e
          rw [← e, right_inverse]
      rw [h]
      omega
  cases n with
  | zero => rfl
  | succ n => simp only [term, next_value n (mem n), List.headD_cons]

theorem bala_shift_twelve (n : ℕ) :
    term (n+12) + term n = 2*term (n+6) := by
  simp only [at_index_eq, outputAt]
  split_ifs <;> omega

theorem OMA.solution : OMA.R_oeis_a261728_R1.H1 := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro k <;> rw [at_index_eq] <;> unfold outputAt <;> split_ifs <;> omega
