import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- The second coordinate is a prefix length witnessing the even-term
   bound. This table covers the interval without the bitmask condition. -/

open CollatzConjecture

private def prefixes : List (ℕ × ℕ) :=
  [(4123, 44), (4143, 29), (4159, 21), (4167, 32), (4383, 16), (4399, 52),
    (4423, 34), (4635, 26), (4639, 39), (4671, 16), (4891, 76), (4911, 16),
    (4927, 21), (4935, 37), (5151, 60), (5167, 29), (5191, 21), (5403, 34),
    (5407, 16), (5439, 21), (5659, 34), (5679, 32), (5695, 16), (5703, 16),
    (5919, 19), (5935, 16), (5959, 21), (6171, 94), (6175, 24), (6207, 26),
    (6427, 34), (6447, 19), (6463, 37), (6471, 81), (6687, 19), (6703, 26),
    (6727, 16), (6939, 39), (6943, 88), (6975, 26), (7195, 81), (7215, 19),
    (7231, 26), (7239, 19), (7455, 16), (7471, 26), (7495, 21), (7707, 32),
    (7711, 26), (7743, 16), (7963, 117), (7983, 16), (7999, 32)]

private def residues : List ℕ := [27, 31, 47, 63, 71]

private lemma covered (n : ℕ) (h₁ : 4000 < n) (h₂ : n ≤ 8000)
    (hr : n % 256 ∈ residues) (h₃ : n % 3 ≠ 2) : n ∈ prefixes.map Prod.fst := by
  have check : (List.range 32).all (fun q => residues.all (fun r =>
      let x := r + 256*q
      decide (4000 < x → x ≤ 8000 → x % 3 ≠ 2 → x ∈ prefixes.map Prod.fst))) = true := by
    decide +kernel
  have q := List.all_eq_true.mp check (n / 256) (List.mem_range.mpr (by omega))
  have h := of_decide_eq_true (List.all_eq_true.mp q _ hr)
  rw [Nat.mod_add_div] at h
  exact h h₁ h₂ h₃

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma valid :
    prefixes.all (fun p => decide (1 ≤ p.2 ∧
      27 * p.2 ≤ 44 * ((Finset.range p.2).filter
        (fun i => collatzStep^[i] p.1 % 2 = 0)).card)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hr _ h₃
  obtain ⟨⟨x, m⟩, hp, rfl⟩ := List.mem_map.mp (covered n hlo hhi hr h₃)
  exact ⟨m, of_decide_eq_true (List.all_eq_true.mp valid _ hp)⟩
