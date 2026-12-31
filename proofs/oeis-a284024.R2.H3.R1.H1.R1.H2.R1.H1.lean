import OMAReductions.R_oeis_a284024_R2_H3_R1_H1_R1_H2_R1

-- Step oeis-a284024.R2.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a284024.R2.H3.R1.H1.R1.H2.R1
-- Credit: @neurofoo
-- Source: https://oeis.org/A284024
-- Credit: @Zihanbubu for tally, strip and the local update in #403971.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/403971
-- Packed-grid method of @dchaplinsky and @drdedge in the parent tally.
-- Reflection and pairing are due to @dchaplinsky.

/-!
The seed was checked in the reduction itself. Use it also to prove an
exact finite-horizon criterion for H2: the first simultaneous pair at an
even time is detected at the single site (10,5) one tick later.
-/

namespace OMA.A284024Corner
open OMA.S_oeis_a284024 (cell)

-- Adapted from @Zihanbubu: separate the one unconstrained site.
private def strip (t : ℕ) : Prop :=
  cell 782 t 6 0 = false ∧
  cell 782 t 7 0 = false ∧
  cell 782 t 8 0 = false ∧
  cell 782 t 9 0 = false ∧
  cell 782 t 10 0 = false ∧
  cell 782 t 6 1 = true ∧
  cell 782 t 7 1 = false ∧
  cell 782 t 8 1 = true ∧
  cell 782 t 9 1 = false ∧
  cell 782 t 10 1 = true ∧
  cell 782 t 6 2 = false ∧
  cell 782 t 7 2 = true ∧
  cell 782 t 8 2 = false ∧
  cell 782 t 9 2 = true ∧
  cell 782 t 10 2 = false ∧
  cell 782 t 6 3 = false ∧
  cell 782 t 7 3 = true ∧
  cell 782 t 8 3 = false ∧
  cell 782 t 9 3 = true ∧
  cell 782 t 10 3 = false ∧
  cell 782 t 6 4 = true ∧
  cell 782 t 7 4 = false ∧
  cell 782 t 8 4 = false ∧
  cell 782 t 9 4 = false ∧
  cell 782 t 10 4 = true ∧
  cell 782 t 6 5 = false ∧
  cell 782 t 7 5 = true ∧
  cell 782 t 8 5 = false ∧
  cell 782 t 9 5 = true ∧
  cell 782 t 10 5 = false ∧
  cell 782 t 5 5 = false

private theorem extend_strip (t : ℕ) (h : strip t) (dark : cell 782 (t+1) 10 5 = false) :
    strip (t + 1) := by
  obtain ⟨h60, h70, h80, h90, h100,
      h61, h71, h81, h91, h101,
      h62, h72, h82, h92, h102,
      h63, h73, h83, h93, h103,
      h64, h74, h84, h94, h104,
      h65, h75, h85, h95, h105,
      h55⟩ := h
  unfold strip
  repeat' apply And.intro
  · rw [cell]
    norm_num only
    rw [OMA.R_oeis_a284024_R2_H3_R1.cell_neg_j t 6 1, h60, h70, h61]
    cases cell 782 t 5 0 <;> rfl
  · rw [cell]
    norm_num only
    rw [OMA.R_oeis_a284024_R2_H3_R1.cell_neg_j t 7 1, h70, h80, h60, h71]
    rfl
  · rw [cell]
    norm_num only
    rw [OMA.R_oeis_a284024_R2_H3_R1.cell_neg_j t 8 1, h80, h90, h70, h81]
    rfl
  · rw [cell]
    norm_num only
    rw [OMA.R_oeis_a284024_R2_H3_R1.cell_neg_j t 9 1, h90, h100, h80, h91]
    rfl
  · rw [cell]
    norm_num only
    rw [OMA.R_oeis_a284024_R2_H3_R1.cell_neg_j t 10 1, h100, h90, h101]
    cases cell 782 t 11 0 <;> rfl
  · rw [cell]
    norm_num only
    rw [h61, h71, h62, h60]
    cases cell 782 t 5 1 <;> rfl
  · rw [cell]
    norm_num only
    rw [h71, h81, h61, h72, h70]
    rfl
  · rw [cell]
    norm_num only
    rw [h81, h91, h71, h82, h80]
    rfl
  · rw [cell]
    norm_num only
    rw [h91, h101, h81, h92, h90]
    rfl
  · rw [cell]
    norm_num only
    rw [h101, h91, h102, h100]
    cases cell 782 t 11 1 <;> rfl
  · rw [cell]
    norm_num only
    rw [h62, h72, h63, h61]
    cases cell 782 t 5 2 <;> rfl
  · rw [cell]
    norm_num only
    rw [h72, h82, h62, h73, h71]
    rfl
  · rw [cell]
    norm_num only
    rw [h82, h92, h72, h83, h81]
    rfl
  · rw [cell]
    norm_num only
    rw [h92, h102, h82, h93, h91]
    rfl
  · rw [cell]
    norm_num only
    rw [h102, h92, h103, h101]
    cases cell 782 t 11 2 <;> rfl
  · rw [cell]
    norm_num only
    rw [h63, h73, h64, h62]
    cases cell 782 t 5 3 <;> rfl
  · rw [cell]
    norm_num only
    rw [h73, h83, h63, h74, h72]
    rfl
  · rw [cell]
    norm_num only
    rw [h83, h93, h73, h84, h82]
    rfl
  · rw [cell]
    norm_num only
    rw [h93, h103, h83, h94, h92]
    rfl
  · rw [cell]
    norm_num only
    rw [h103, h93, h104, h102]
    cases cell 782 t 11 3 <;> rfl
  · rw [cell]
    norm_num only
    rw [h64, h74, h65, h63]
    cases cell 782 t 5 4 <;> rfl
  · rw [cell]
    norm_num only
    rw [h74, h84, h64, h75, h73]
    rfl
  · rw [cell]
    norm_num only
    rw [h84, h94, h74, h85, h83]
    rfl
  · rw [cell]
    norm_num only
    rw [h94, h104, h84, h95, h93]
    rfl
  · rw [cell]
    norm_num only
    rw [h104, h94, h105, h103]
    cases cell 782 t 11 4 <;> rfl
  · rw [cell]
    norm_num only
    rw [h65, h75, h55, h64]
    cases cell 782 t 6 6 <;> rfl
  · rw [cell]
    norm_num only
    rw [h75, h85, h65, h74]
    cases cell 782 t 7 6 <;> rfl
  · rw [cell]
    norm_num only
    rw [h85, h95, h75, h84]
    cases cell 782 t 8 6 <;> rfl
  · rw [cell]
    norm_num only
    rw [h95, h105, h85, h94]
    cases cell 782 t 9 6 <;> rfl
  · exact dark
  · rw [cell]
    norm_num only
    rw [OMA.R_oeis_a284024_R2_H3_R1.cell_swap t 5 4, OMA.R_oeis_a284024_R2_H3_R1.cell_swap t 6 5, h55, h65]
    cases cell 782 t 5 4 <;> rfl

private lemma read_corner (t : ℕ) (h : strip t) :
    cell 782 (t+1) 10 5 = false ↔
      cell 782 t 11 5 = false ∨ cell 782 t 10 6 = false := by
  obtain ⟨h60, h70, h80, h90, h100,
      h61, h71, h81, h91, h101,
      h62, h72, h82, h92, h102,
      h63, h73, h83, h93, h103,
      h64, h74, h84, h94, h104,
      h65, h75, h85, h95, h105,
      h55⟩ := h
  rw [cell]
  norm_num only
  rw [h105,h95,h104]
  cases cell 782 t 11 5 <;> cases cell 782 t 10 6 <;> decide

private lemma dark_corner (t : ℕ) (h : strip t) : cell 782 t 10 5 = false := by
  obtain ⟨h60, h70, h80, h90, h100,
      h61, h71, h81, h91, h101,
      h62, h72, h82, h92, h102,
      h63, h73, h83, h93, h103,
      h64, h74, h84, h94, h104,
      h65, h75, h85, h95, h105,
      h55⟩ := h
  exact h105

private lemma propagate (N : ℕ)
    (ok : ∀ t : ℕ, 30 ≤ t → t < N → t % 2 = 0 →
      (cell 782 t 11 5 = false ∨ cell 782 t 10 6 = false) ∨
      cell 782 (t+1) 10 5 = false)
    (n : ℕ) (hn : 29 ≤ n) (hi : n ≤ N) : strip n := by
  induction n, hn using Nat.le_induction with
  | base => exact OMA.R_oeis_a284024_R2_H3_R1_H1_R1_H2_R1.tally
  | succ t ht ih =>
    have h := ih (by omega)
    apply extend_strip t h
    by_cases odd : t % 2 = 1
    · rw [OMA.R_oeis_a284024_R2_H3_R1.paired t 10 5 (by omega)]
      exact dark_corner t h
    rcases ok t (by omega) (by omega) (by omega) with pair | dark
    · exact (read_corner t h).2 pair
    · exact dark

theorem prefix_iff (N : ℕ) :
    (∀ t : ℕ, 30 ≤ t → t < N → t % 2 = 0 →
      cell 782 t 11 5 = false ∨ cell 782 t 10 6 = false) ↔
    (∀ s : ℕ, 29 ≤ s → s ≤ N → s % 2 = 1 → cell 782 s 10 5 = false) := by
  constructor
  · intro guard s lo hi _
    exact dark_corner s (propagate N (fun t ht hn he => .inl (guard t ht hn he)) s lo hi)
  · intro quiet t lo hi heven
    have h := propagate N (fun r hr hn he =>
      .inr (quiet (r+1) (by omega) (by omega) (by omega))) t (by omega) (by omega)
    exact (read_corner t h).1 (quiet (t+1) (by omega) (by omega) (by omega))

theorem guard_iff :
    OMA.R_oeis_a284024_R2_H3_R1_H1_R1_H2_R1.H2 ↔
      ∀ s : ℕ, 29 ≤ s → s % 2 = 1 → cell 782 s 10 5 = false := by
  constructor
  · intro g s lo odd
    exact (prefix_iff s).1 (fun t ht _ he => g t ht he) s lo le_rfl odd
  · intro q t lo even
    exact (prefix_iff (t+1)).2 (fun s hs _ ho => q s hs ho) t lo (by omega) even

end OMA.A284024Corner

theorem OMA.solution : OMA.R_oeis_a284024_R2_H3_R1_H1_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a284024_R2_H3_R1_H1_R1_H2_R1.tally
