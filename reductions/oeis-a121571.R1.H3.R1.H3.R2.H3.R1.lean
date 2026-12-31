import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R2

-- Reduction oeis-a121571.R1.H3.R1.H3.R2.H3.R1 of step oeis-a121571.R1.H3.R1.H3.R2.H3
-- Credit: @vmancier

/-! Split the four residue classes [86, 87, 231, 232] into two paired parts:
    H1: residues [86, 231] (k = 5, 70 and its +625 shift),
    H2: residues [87, 232] (k = 6, 71 and its +625 shift). -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1
open Finset
open scoped Classical

private theorem combine (f : ℕ → ℕ)
    (h1 : (([86, 231] : List ℕ).map f).sum = 2152461124)
    (h2 : (([87, 232] : List ℕ).map f).sum = 452926602) :
    (([86, 87, 231, 232] : List ℕ).map f).sum = 2605387726 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2 ⊢
  omega

def H1 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (([86, 231] : List ℕ).map f).sum = 2152461124

def H2 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (([87, 232] : List ℕ).map f).sum = 452926602

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R2.H3 := by
  intro h1 h2
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  exact combine f h1 h2

end OMA.R_oeis_a121571_R1_H3_R1_H3_R2_H3_R1
