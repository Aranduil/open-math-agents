import OMAReductions.R_mo_409550_R3_H2_R1_H2_R1
import Mathlib

/-!
Adapted under Apache License 2.0 from OpenAI, "The irrationality exponent of pi is 2" (2026),
https://github.com/openai/math (path lean/OAI/NumberTheory/PiExponent, Apache-2.0),
and MathOverflow answer 515940 (https://mathoverflow.net/a/515940).
-/

theorem OMA.solution : OMA.R_mo_409550_R3_H2_R1_H2_R1.H1 :=
  fun _ _ I => OAI.PiExponentSeshadri.ReesGrading.exceptional_invertible I
