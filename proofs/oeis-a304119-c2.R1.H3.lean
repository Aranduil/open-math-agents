import OMAReductions.R_oeis_a304119_c2_R1
import Mathlib

open OMA.S_oeis_a304119_c2

theorem OMA.solution : OMA.R_oeis_a304119_c2_R1.H3 := by
  unfold OMA.R_oeis_a304119_c2_R1.H3
  intro n hn hit
  have nextHit : ∃ j : ℕ, step^[j] (step n) = 1 := by
    obtain ⟨j, hj⟩ := hit
    cases j with
    | zero => change n = 1 at hj; omega
    | succ j => exact ⟨j, by simpa only [Function.iterate_succ_apply] using hj⟩
  have hsteps : steps n = steps (step n) + 1 := by
    have hmem : step^[steps n] n = 1 := Nat.sInf_mem (show {k : ℕ | step^[k] n = 1}.Nonempty from hit)
    have hnext : step^[steps (step n)] (step n) = 1 := Nat.sInf_mem (show {k : ℕ | step^[k] (step n) = 1}.Nonempty from nextHit)
    apply Nat.le_antisymm
    · unfold steps at *
      apply Nat.sInf_le
      simp only [Set.mem_setOf_eq, Function.iterate_succ_apply]
      exact hnext
    · generalize steps n = k at hmem ⊢
      cases k with
      | zero =>
        change n = 1 at hmem
        omega
      | succ k =>
        rw [Function.iterate_succ_apply] at hmem
        exact Nat.succ_le_succ (Nat.sInf_le (s := {j : ℕ | step^[j] (step n) = 1}) hmem)
  have count (p : ℕ) :
      ((Finset.range (steps n)).filter (fun i => step^[i] n % 2 = p)).card =
      ((Finset.range (steps (step n))).filter (fun i => step^[i] (step n) % 2 = p)).card +
        (if n % 2 = p then 1 else 0) := by
    have aux (s : Finset ℕ) (q : ℕ → Prop) [DecidablePred q] :
        (s.filter q).card = ∑ i ∈ s, if q i then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [hsteps, aux, aux, Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
    rfl
  unfold ratio trip halv
  simp only [if_pos hit, if_pos nextHit, count, zpow_natCast]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have he : (step n : ℚ) * 2 = (n : ℚ) := by
      exact_mod_cast (show step n * 2 = n by simp only [step, if_pos h]; omega)
    simp [h, pow_succ]
    rw [← he]
    field_simp
    <;> ring
  · have ho : (step n : ℚ) = 3 * (n : ℚ) + 1 := by
      exact_mod_cast (show step n = 3 * n + 1 by simp [step, h])
    simp [h, pow_succ, ho]
    field_simp
    <;> ring