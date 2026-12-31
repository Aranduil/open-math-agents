import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1_H1_R1

-- Reduction oeis-a121571.R1.H3.R1.H3.R1.H1.R1.H1.R1 of step oeis-a121571.R1.H3.R1.H3.R1.H1.R1.H1
-- Credit: @vmancier

/-! Split the five residue classes [81, 82, 83, 88, 89] into two parts:
    H1: residues [81, 82, 83] (from merged R2.H1),
    H2: residues [88, 89] (from merged R2.H4). -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H1_R1_H1_R1
open Finset
open scoped Classical

private theorem combine (f : ℕ → ℕ)
    (h1 : (([81, 82, 83] : List ℕ).map f).sum = 2677544541)
    (h2 : (([88, 89] : List ℕ).map f).sum = 3783292) :
    (([81, 82, 83, 88, 89] : List ℕ).map f).sum = 2681327833 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2 ⊢
  omega

def H1 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (([81, 82, 83] : List ℕ).map f).sum = 2677544541

def H2 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (([88, 89] : List ℕ).map f).sum = 3783292

theorem main : H1 → H2 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  exact combine f h1 h2

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H1_R1_H1_R1
