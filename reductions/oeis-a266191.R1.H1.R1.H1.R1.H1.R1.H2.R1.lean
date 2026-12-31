import OMAReductions.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1

/-!
# A266191. Reducing excursion return time R1.H1.R1.H1.R1.H1.R1.H2 to logarithmic track-window averages

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1.H2` (merged PR #403797).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

`R1.H1.R1.H1.R1.H1.R1.H2` asks that for all sufficiently large `d`, every length-`2^d` window
along any mod-3 track inside `[1, 11^d + 3]` contains at least one term `< 16^d`.

By contrapositive logarithmic Markov counting, if every term in the window were `≥ 16^d = 2^(4*d)`,
then every binary length `Nat.log 2 (a (m + 1 + 3 * t))` would be `≥ 4 * d`, forcing the window
sum to be `≥ 4 * d * 2^d`. Thus the pointwise return-time target reduces cleanly to decoupled
geometric-mean (binary-length) window averages `< 4 * d` along the two residue-class track families
(compared to the empirical average `~ log_2(11) * d ≈ 3.459 * d`):
- `H1`: class `1 mod 4` track (`(m + 1) % 3 = 2`) length-`2^d` binary-length sum `< 4 * d * 2^d`.
- `H2`: class `3 mod 4` tracks (`(m + 1) % 3 ≠ 2`) length-`2^d` binary-length sum `< 4 * d * 2^d`.

Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a266191
open OMA.R_oeis_a266191_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1
open OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1
open Classical

/-- Logarithmic (geometric-mean) window average `< 4 * d` along the class `1 mod 4` track
(`(m + 1) % 3 = 2`) over `2^d` consecutive track steps inside `[1, 11^d + 3]`. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ m : ℕ, (m + 1) % 3 = 2 → m + 3 * 2 ^ d ≤ 11 ^ d + 3 →
    (∑ t ∈ Finset.range (2 ^ d), Nat.log 2 (a (m + 1 + 3 * t))) < 4 * d * 2 ^ d

/-- Logarithmic (geometric-mean) window average `< 4 * d` along the class `3 mod 4` tracks
(`(m + 1) % 3 ≠ 2`) over `2^d` consecutive track steps inside `[1, 11^d + 3]`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ m : ℕ, (m + 1) % 3 ≠ 2 → m + 3 * 2 ^ d ≤ 11 ^ d + 3 →
    (∑ t ∈ Finset.range (2 ^ d), Nat.log 2 (a (m + 1 + 3 * t))) < 4 * d * 2 ^ d

section Helpers

private lemma return_of_log_sum {d m : ℕ}
    (hsum : (∑ t ∈ Finset.range (2 ^ d), Nat.log 2 (a (m + 1 + 3 * t))) < 4 * d * 2 ^ d) :
    ∃ t : ℕ, t < 2 ^ d ∧ a (m + 1 + 3 * t) < 16 ^ d := by
  by_contra! hall
  have h16 : 16 ^ d = 2 ^ (4 * d) := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul]
  have hge : 4 * d * 2 ^ d ≤ ∑ t ∈ Finset.range (2 ^ d), Nat.log 2 (a (m + 1 + 3 * t)) := by
    calc 4 * d * 2 ^ d
        = ∑ _t ∈ Finset.range (2 ^ d), (4 * d) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      _ ≤ ∑ t ∈ Finset.range (2 ^ d), Nat.log 2 (a (m + 1 + 3 * t)) := by
            apply Finset.sum_le_sum
            intro t ht
            have ht' : t < 2 ^ d := Finset.mem_range.mp ht
            have hle : 2 ^ (4 * d) ≤ a (m + 1 + 3 * t) := h16 ▸ hall t ht'
            exact Nat.le_log_of_pow_le (by decide) hle
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨D1, hD1⟩
  rcases h2 with ⟨D2, hD2⟩
  refine ⟨max D1 D2, fun d hd m hm => ?_⟩
  by_cases hmod : (m + 1) % 3 = 2
  · exact return_of_log_sum (hD1 d ((le_max_left D1 D2).trans hd) m hmod hm)
  · exact return_of_log_sum (hD2 d ((le_max_right D1 D2).trans hd) m hmod hm)

end OMA.R_oeis_a266191_R1_H1_R1_H1_R1_H1_R1_H2_R1
