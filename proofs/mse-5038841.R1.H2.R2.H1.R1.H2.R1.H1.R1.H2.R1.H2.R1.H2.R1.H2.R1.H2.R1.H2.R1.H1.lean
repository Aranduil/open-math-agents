import OMAReductions.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
open List

/-!
# mse-5038841.R1.H2.R2.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: starts below 41943040

For each of the 157 listed residues `r` modulo `1310720` and each `16 ≤ q < 32`, the ordinary
Collatz orbit of `1310720 * q + r` is computed until it drops below its start or meets a multiple
of `5` (at most 150 steps; the longest needs 106). Both contradict the hypotheses.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

def lo : List ℕ :=
  [639, 1279, 1407, 1919, 1951, 1959, 2111, 2287, 2559, 3431, 3567, 3839, 3867, 4719, 5119, 5147,
   5151, 5659, 5759, 6351, 6471, 7167, 7359, 7407, 7679, 7727, 8127, 8191, 8319, 8359, 8511, 8639,
   8859, 9499, 9727, 9831, 9967, 10599, 10687, 10751, 10911, 11039, 11071, 11111, 11391, 11419,
   11519, 11591, 12191, 12287, 12767, 12847, 12959, 13039, 14079, 14591, 14619, 14719, 14951,
   14959, 15387, 15519, 15899, 15999, 16127, 16447, 16607, 17087, 17179, 17279, 17407, 17647,
   17791, 17887, 17967, 18431, 18927, 19227, 19327, 19559, 41119, 41599, 42587, 42779, 43247,
   43487, 43519, 43679, 44199, 44391, 44827, 45147, 45247, 46107, 46311, 46559, 46591, 46719,
   46751, 46951, 47311, 47431, 47999, 48127, 48319, 48367, 48639, 48999, 49647, 49991, 50079,
   50159, 163999, 164319, 165119, 165279, 165659, 165759, 165791, 165951, 166127, 166367, 166399,
   166719, 167271, 167551, 167631, 167679, 168159, 168991, 169007, 169199, 169599, 170191, 170311,
   171007, 171247, 171519, 171867, 171967, 172031, 172159, 172199, 172479, 172959, 173159, 173339,
   173671, 174079, 174239, 174439, 174527, 174559, 655871, 655999, 656319, 656639]

def run (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, x => decide (x < n) || decide (x % 5 = 0) ||
      run n f (if x % 2 = 0 then x / 2 else 3 * x + 1)

theorem run_sound (a : ℕ → ℕ)
    (hrec : ∀ j, a (j + 1) = if a j % 2 = 0 then a j / 2 else 3 * a j + 1) (n : ℕ) :
    ∀ f x j, a j = x → run n f x = true → ∃ i, a i < n ∨ a i % 5 = 0
  | 0, _, _, _, h => by simp [run] at h
  | f + 1, x, j, hj, h => by
    simp only [run, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    exacts [⟨j, Or.inl (hj ▸ h)⟩, ⟨j, Or.inr (hj ▸ h)⟩, run_sound a hrec n f _ (j + 1) (by rw [hrec, hj]) h]

theorem ckm1 (ν1 ν4 : _) (h : lo.all (fun r => run (1310720 * ν1 + r) 150 (1310720 * ν4 + r)) = true := by
    decide +kernel) :
    lo.all (fun r => run (1310720 * ν1 + r) 150 (1310720 * ν4 + r)) = true := h

set_option maxRecDepth 100000 in
section
private def tab16 := ckm1 16 16

private def tab17 := ckm1 17 17

private def tab18 := ckm1 18 18

private def tab19 := ckm1 19 19

private def tab20 := ckm1 20 20

private def tab21 := ckm1 21 21

private def tab22 := ckm1 22 22

private def tab23 := ckm1 23 23

private def tab24 := ckm1 24 24

private def tab25 := ckm1 25 25

private def tab26 := ckm1 26 26

private def tab27 := ckm1 27 27

private def tab28 := ckm1 28 28

private def tab29 := ckm1 29 29

private def tab30 := ckm1 30 30

private def tab31 := ckm1 31 31
end

theorem key : ∀ q, 16 ≤ q → q < 32 → ∀ r ∈ lo,
    run (1310720 * q + r) 150 (1310720 * q + r) = true := by
  intro q h1 h2
  interval_cases q
  exacts [all_eq_true.mp tab16, all_eq_true.mp tab17, all_eq_true.mp tab18, all_eq_true.mp tab19, all_eq_true.mp tab20, all_eq_true.mp tab21, all_eq_true.mp tab22, all_eq_true.mp tab23, all_eq_true.mp tab24, all_eq_true.mp tab25, all_eq_true.mp tab26, all_eq_true.mp tab27, all_eq_true.mp tab28, all_eq_true.mp tab29, all_eq_true.mp tab30, all_eq_true.mp tab31]

end OMA.P_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a h0 hX hS hmin hrec h5
  have e := key (a 0 / 1310720) (by omega) (by omega) (a 0 % 1310720) hS
  rw [Nat.div_add_mod] at e
  obtain ⟨i, hi⟩ := run_sound a hrec (a 0) 150 (a 0) 0 rfl e
  rcases hi with hi | hi
  · exact absurd (hmin i) (by omega)
  · exact h5 i hi
