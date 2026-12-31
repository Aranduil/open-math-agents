import OMAReductions.R_oeis_a240886_R1_H2_R2_H1_R1_H1_R1

/-!
Bisect H1 at octave = 75.
-/

namespace OMA.R_oeis_a240886_R1_H2_R2_H1_R1_H1_R1_H1_R1

open Finset OMA.S_oeis_a240886

def H1 : Prop :=
  ∀ octave part : ℕ, octave ≤ 75 → 16 ≤ octave → octave < 1766 → part < 256 →
    (256+part)*2^octave < 3^1760 →
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave

def H2 : Prop :=
  ∀ octave part : ℕ, 75 < octave → octave ≤ 150 → 16 ≤ octave → octave < 1766 → part < 256 →
    (256+part)*2^octave < 3^1760 →
    digitSumPrimesBelow ((257+part)*2^octave) < (256+part)*2^octave

theorem main : H1 → H2 → OMA.R_oeis_a240886_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 octave part hhi
  by_cases h : octave ≤ 75
  · exact h1 octave part h
  · exact h2 octave part (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a240886_R1_H2_R2_H1_R1_H1_R1_H1_R1
