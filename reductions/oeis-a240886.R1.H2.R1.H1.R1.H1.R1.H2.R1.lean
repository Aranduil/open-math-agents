import OMAReductions.R_oeis_a240886_R1_H2_R1_H1_R1_H1_R1

/-!
Refine H2 at octave = 300.
-/

namespace OMA.R_oeis_a240886_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Finset OMA.S_oeis_a240886

def H1 : Prop :=
  ∀ octave part : ℕ, 150 < octave → octave ≤ 300 → octave ≤ 300 → 16 ≤ octave → octave < 1753 → part < 256 →
    (256+part)*2^octave < 3^1760 →
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave

def H2 : Prop :=
  ∀ octave part : ℕ, 300 < octave → octave ≤ 300 → 16 ≤ octave → octave < 1753 → part < 256 →
    (256+part)*2^octave < 3^1760 →
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave

theorem main : H1 → H2 → OMA.R_oeis_a240886_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 octave part hlo
  by_cases h : octave ≤ 300
  · exact h1 octave part hlo h
  · exact h2 octave part (Nat.lt_of_not_ge h)

end OMA.R_oeis_a240886_R1_H2_R1_H1_R1_H1_R1_H2_R1
