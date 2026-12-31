import OMAReductions.R_oeis_a399669_R2_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a399669_R2_H2_R1_H2_R1_H2_R1_H1

def pr (n : ℕ) : Bool :=
  (decide (2 ≤ n) && decide (n < 3600)) &&
    (List.range 60).all (fun i => decide (n < (i + 2) * (i + 2)) || n % (i + 2) != 0)

theorem pr_sound {n : ℕ} (h : pr n = true) : n.Prime := by
  simp only [pr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨h2, hb⟩, ha⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hs hd => ?_⟩
  have hmm : m * m ≤ n := Nat.le_sqrt.mp hs
  have h60 : m < 60 := by nlinarith
  have h3 := ha (m - 2) (by omega)
  rw [show m - 2 + 2 = m by omega] at h3
  rcases h3 with h3 | h3
  · omega
  · exact h3 (Nat.mod_eq_zero_of_dvd hd)

def leastP (n : ℕ) : ℕ :=
  if n % 5 = 0 then (if n % 7 = 0 then 11 else 7) else 5

def candidates : List ℕ := [37, 67, 97, 127, 157, 277, 79, 163, 331, 211, 1069]

def valid (n q : ℕ) : Bool :=
  decide (leastP n + 2 < q) && decide ((q - 2) % leastP n = 0) && decide (q ≤ 2 * n + 2) &&
    pr q && pr (2 * n + 2 - q)

def small (n : ℕ) : Bool :=
  (List.range (leastP n)).all (fun r =>
    decide ((2 * n) % r = 0) || [0, 1, 4, 6, 8, 9, 10].contains r)

def test (n : ℕ) : Bool :=
  pr (2 * n - 1) ||
    (decide ((2 * n) % leastP n ≠ 0) && small n && candidates.any (valid n))

set_option maxRecDepth 8000 in
theorem verified : (List.range 270).all (fun i => test (3 * i + 813)) = true := by
  decide +kernel

end OMA.P_oeis_a399669_R2_H2_R1_H2_R1_H2_R1_H1

open OMA.P_oeis_a399669_R2_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a399669_R2_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a399669_R2_H2_R1_H2_R1_H2_R1.H1
  intro n hlo hhi hd _ hcomp
  have hi : n / 3 - 271 < 270 := by omega
  have he : 3 * (n / 3 - 271) + 813 = n := by omega
  have ht := List.all_eq_true.mp verified _ (List.mem_range.mpr hi)
  rw [he] at ht
  unfold test at ht
  rw [Bool.or_eq_true] at ht
  rcases ht with ht | ht
  · exact absurd (pr_sound ht) hcomp
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ht
  obtain ⟨⟨hnd, hs⟩, q, _, hq⟩ := ht
  unfold valid at hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨⟨hlt, hdq⟩, hle⟩, hqp⟩, hp⟩ := hq
  have hl : (leastP n).Prime := by
    unfold leastP
    split_ifs <;> norm_num
  have hl11 : leastP n ≤ 11 := by
    unfold leastP
    split_ifs <;> omega
  refine ⟨leastP n, 2 * n + 2 - q, q, hl, fun h => hnd (Nat.mod_eq_zero_of_dvd h), ?_,
    pr_sound hp, pr_sound hqp, Nat.sub_add_cancel hle, hlt, Nat.dvd_of_mod_eq_zero hdq⟩
  intro r hpr hrl
  unfold small at hs
  have h1 := List.all_eq_true.mp hs r (List.mem_range.mpr hrl)
  rw [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · exact Nat.dvd_of_mod_eq_zero h1
  · simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false,
      decide_eq_true_eq] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hpr
