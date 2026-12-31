import OMAReductions.R_oeis_a081169_R2_H2_R1_H1_R1

-- Step oeis-a081169.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a081169.R2.H2.R1.H1.R1
-- Credit: @damred

open OMA.S_oeis_a081169

-- A closed finite set bounds every orbit starting in it.
private theorem in_loop (n : ℕ) (h : n ∈ loopEntries) :
    ∀ k : ℕ, (tmap^[k]) n ≤ 272 := by
  have closed : loopEntries.all (fun a => loopEntries.contains (tmap a)) = true := by
    decide +kernel
  have small : loopEntries.all (fun a => decide (a ≤ 272)) = true := by decide +kernel
  intro k
  have mem : (tmap^[k]) n ∈ loopEntries := by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact List.contains_iff_mem.mp (List.all_eq_true.mp closed _ ih)
  exact of_decide_eq_true (List.all_eq_true.mp small _ mem)

private def reaches : ℕ → ℕ → Bool
  | 0, _ => false
  | t+1, n => n == 1 || n == 5 || n == 17 || reaches t (tmap n)

private theorem bounded (t n : ℕ) (h : reaches t n = true) :
    ∃ B : ℕ, ∀ k : ℕ, (tmap^[k]) n ≤ B := by
  induction t generalizing n with
  | zero => contradiction
  | succ t ih =>
    rw [reaches, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.or_eq_true, beq_iff_eq] at h
      refine ⟨272, in_loop n ?_⟩
      rcases h with ((rfl | rfl) | rfl) <;> decide
    · obtain ⟨B,hB⟩ := ih _ h
      refine ⟨max n B, ?_⟩
      rintro (_ | k)
      · exact Nat.le_max_left _ _
      · rw [Function.iterate_succ_apply]
        exact Nat.le_trans (hB k) (Nat.le_max_right _ _)

private def window (a b : ℕ) := (List.range' a (b-a)).all (reaches 235)

private theorem from_window {a b n : ℕ} (h : window a b = true)
    (lo : a ≤ n) (hi : n < b) : ∃ B : ℕ, ∀ k : ℕ, (tmap^[k]) n ≤ B := by
  apply bounded 235
  apply List.all_eq_true.mp h
  exact List.mem_range'.mpr ⟨n - a, by omega, by omega⟩

set_option maxRecDepth 4096 in
private theorem range0 : window 20000 20100 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem range1 : window 20100 20200 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem range2 : window 20200 20300 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem range3 : window 20300 20400 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem range4 : window 20400 20500 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem range5 : window 20500 20600 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem range6 : window 20600 20700 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem range7 : window 20700 20800 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem range8 : window 20800 20900 = true := by decide +kernel
set_option maxRecDepth 4096 in
private theorem range9 : window 20900 21001 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a081169_R2_H2_R1_H1_R1.H1 := by
  intro n lo hi _
  by_cases h0 : n < 20100
  · exact from_window range0 (by omega) h0
  by_cases h1 : n < 20200
  · exact from_window range1 (by omega) h1
  by_cases h2 : n < 20300
  · exact from_window range2 (by omega) h2
  by_cases h3 : n < 20400
  · exact from_window range3 (by omega) h3
  by_cases h4 : n < 20500
  · exact from_window range4 (by omega) h4
  by_cases h5 : n < 20600
  · exact from_window range5 (by omega) h5
  by_cases h6 : n < 20700
  · exact from_window range6 (by omega) h6
  by_cases h7 : n < 20800
  · exact from_window range7 (by omega) h7
  by_cases h8 : n < 20900
  · exact from_window range8 (by omega) h8
  exact from_window range9 (by omega) (by omega)
