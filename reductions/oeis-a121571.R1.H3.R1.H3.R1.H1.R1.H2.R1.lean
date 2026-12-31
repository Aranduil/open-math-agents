import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H1_R1

-- Reduction oeis-a121571.R1.H3.R1.H3.R1.H1.R1.H2.R1 of step oeis-a121571.R1.H3.R1.H3.R1.H1.R1.H2
-- Credit: @vmancier

/-! Split the two residue classes [84, 85] into two single-residue hypotheses:
    H1: residue 84 (k = 3, 68),
    H2: residue 85 (k = 4, 69). -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H1_R1_H2_R1
open Finset
open scoped Classical

private theorem combine (f : ℕ → ℕ)
    (h1 : f 84 = 1045638562)
    (h2 : f 85 = 1123960583) :
    (([84, 85] : List ℕ).map f).sum = 2169599145 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

def H1 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  f 84 = 1045638562

def H2 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  f 85 = 1123960583

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  exact combine f h1 h2

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H1_R1_H2_R1
