import OMAReductions.R_oeis_a071234_R1_H2_R1
import Mathlib

open OMA.S_oeis_a071234

private def rt (m : ℕ) : ℕ :=
  [8192, 4096, 2048, 1024, 512, 256, 128, 64, 32, 16, 8, 4, 2, 1].foldl
    (fun r b => if (r + b) * (r + b) ≤ m then r + b else r) 0

private def pr (m : ℕ) : Bool :=
  2 < m && m % 2 != 0 && m < (rt m + 3) * (rt m + 3) &&
    (List.range (rt m / 2 + 1)).all fun i => m % (2 * i + 3) != 0

private lemma ps {m : ℕ} (h : pr m = true) : m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pr, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    bne_iff_ne] at h
  obtain ⟨⟨⟨h2, ho⟩, hm⟩, h⟩ := h
  refine ⟨by omega, fun d hd hs hdvd => ?_⟩
  have := Nat.le_sqrt.1 hs
  have z := Nat.mod_eq_zero_of_dvd hdvd
  by_cases e : d % 2 = 0
  · have := Nat.mod_mod_of_dvd m (Nat.dvd_of_mod_eq_zero e)
    omega
  · have l : d < rt m + 3 := by nlinarith
    have := h ((d - 3) / 2) (by omega)
    rw [show 2 * ((d - 3) / 2) + 3 = d by omega] at this
    exact this z

private def L : List ℕ := [0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 6, 0, 0, 22, 0, 0, 6, 0, 0, 0, 0, 22, 6, 0, 0, 18, 0, 0, 18, 0, 0, 11, 0, 0, 0, 14, 0, 6, 0, 0, 6, 0, 10, 18, 0, 0, 23, 0, 0, 0, 0, 0, 18, 0, 0, 6, 6, 10, 7, 0, 0, 18, 0, 14, 0, 0, 0, 6, 18, 0, 22, 0, 0, 18, 0, 0, 6, 6, 0, 0, 0, 14, 10, 0, 0, 6, 0, 0, 10, 0, 26, 6, 0, 0, 0, 0, 0, 6, 14, 0, 10, 26, 0, 10, 0, 38, 19, 18, 0, 0, 0, 0, 18, 0, 0, 22, 0, 0, 22, 0, 22, 22, 0, 35, 0, 0, 10, 30, 0, 0, 18, 0, 0, 10, 0, 0, 22, 0, 0, 0, 6, 10, 6, 0, 0, 18, 6, 22, 7, 0, 0, 18, 0, 0, 0, 0, 14, 30, 14, 0, 10, 15, 0, 6, 0, 0, 35, 30, 38, 0, 0, 0, 10, 0, 0, 10, 0, 14, 22, 0, 0, 19, 6, 0, 0, 6, 0, 10, 0, 0, 10, 0, 14, 6, 0, 0, 6, 0, 10, 0, 30, 0, 35, 14, 0, 10, 0, 0, 18, 0, 14, 30, 0, 0, 0, 38, 0, 22, 0, 0, 22, 0, 10, 10, 0, 0, 6, 0, 0, 0, 0, 10, 6, 14, 0, 18, 0, 10, 10, 0, 0, 6, 0, 10, 0, 26, 0, 18, 0, 0, 30, 0, 10, 10, 0, 22, 10, 0, 0, 0, 30, 22, 34, 14, 0, 10, 6, 0, 22, 0, 0, 18, 14, 14, 0, 0, 14, 59, 0, 0, 19, 0, 0, 6, 0, 0, 22, 26, 10, 0, 0, 11, 18, 0, 0, 22, 0, 0, 6, 0, 0, 10, 38, 0, 0, 0, 0, 10, 6, 0, 10, 15, 0, 30, 0, 14, 22, 0, 0, 0, 0, 23, 34, 0, 0, 6, 0, 0, 6, 0, 22, 10, 6, 0, 0, 0, 10, 6, 0, 0, 18, 30, 0, 10, 0, 22, 11, 0, 14, 0, 14, 0, 10, 19, 0, 30, 0, 10, 18, 0, 0, 10, 18, 0, 0, 15, 0, 18, 0, 0, 10, 6, 0, 6, 0, 0, 10, 0, 15, 0, 18, 0, 34, 0, 0, 10, 19, 14, 6, 0, 0, 10, 7, 39, 0, 0, 11, 10, 38, 0, 6, 0, 0, 18, 0, 38, 6, 0, 0, 0, 0, 0, 22, 15, 0, 18, 0, 14, 10, 0, 10, 10, 31, 0, 0, 0, 0, 10, 0, 0, 18, 18, 27, 6, 0, 0, 23, 0, 0, 0, 0, 10, 30, 30, 0, 19, 18, 26, 6, 0, 0, 6, 0, 22, 0, 14, 0, 35, 14, 0, 10, 0, 27, 18, 0, 0, 30, 0, 26, 0, 0, 10, 30, 0, 0, 10, 7, 10, 10, 0, 0, 7, 0, 14, 0, 0, 22, 6, 0, 0, 19, 26, 0, 34, 0, 0, 7, 6]

private def P (n : ℕ) : ℕ :=
  let m := 2 * n + 1
  let c := L[n]! - 1
  if L[n]! = 0 then m else (m * 10 ^ (c % 4) + c / 4) * 10 ^ (Nat.digits 10 m).length + m

private abbrev B (p m : ℕ) : Prop :=
  (Nat.digits 10 m).reverse.IsPrefix (Nat.digits 10 p).reverse ∧
    (Nat.digits 10 m).reverse.IsSuffix (Nat.digits 10 p).reverse

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a071234_R1_H2_R1.H1 := by
  have : ∀ n < 501, 2 < n → n % 5 ≠ 2 → pr (P n) = true ∧ B (P n) (2 * n + 1) := by
    decide +kernel
  intro n a b c
  obtain ⟨x, y⟩ := this n (by omega) a b
  exact ⟨_, ps x, y⟩
