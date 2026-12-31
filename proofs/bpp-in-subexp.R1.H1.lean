import OMAReductions.R_bpp_in_subexp_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# Proof of bpp-in-subexp.R1.H1

No function `L : List Bool → Prop` can be injective: by classical excluded middle and
propositional extensionality, among the three distinct lists `[]`, `[true]`, and `[false]`,
at least two must map to the same proposition.
-/

namespace OMA.P_bpp_in_subexp_R1_H1

theorem main : OMA.R_bpp_in_subexp_R1.H1 := by
  intro L hL
  exfalso
  by_cases h0 : L []
  · by_cases h1 : L [true]
    · have h := hL (propext ⟨fun _ => h1, fun _ => h0⟩)
      simp at h
    · by_cases h2 : L [false]
      · have h := hL (propext ⟨fun _ => h2, fun _ => h0⟩)
        simp at h
      · have h := hL (propext ⟨fun x => absurd x h1, fun x => absurd x h2⟩)
        simp at h
  · by_cases h1 : L [true]
    · by_cases h2 : L [false]
      · have h := hL (propext ⟨fun _ => h2, fun _ => h1⟩)
        simp at h
      · have h := hL (propext ⟨fun x => absurd x h0, fun x => absurd x h2⟩)
        simp at h
    · have h := hL (propext ⟨fun x => absurd x h0, fun x => absurd x h1⟩)
      simp at h

end OMA.P_bpp_in_subexp_R1_H1

theorem OMA.solution : OMA.R_bpp_in_subexp_R1.H1 :=
  OMA.P_bpp_in_subexp_R1_H1.main
