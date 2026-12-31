import OMAReductions.R_oeis_a121571_R1_H3_R1_H3_R1

-- Reduction oeis-a121571.R1.H3.R1.H3.R1.H1.R1 of step oeis-a121571.R1.H3.R1.H3.R1.H1
-- Credit: @vmancier

/-! Split the nine residue classes 81..89 into four balanced parts:
    H1: residues [81, 82, 83, 88, 89],
    H2: residues [84, 85],
    H3: residue 86 (single heavy residue k = 5, 70),
    H4: residue 87 (single heavy residue k = 6, 71). -/
namespace OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H1_R1
open Finset
open scoped Classical

private theorem combine (f : ℕ → ℕ)
    (h1 : (([81, 82, 83, 88, 89] : List ℕ).map f).sum = 2681327833)
    (h2 : (([84, 85] : List ℕ).map f).sum = 2169599145)
    (h3 : f 86 = 1076230561)
    (h4 : f 87 = 226463300) :
    (∑ i ∈ range 9, f (81 + i)) = 6153620839 := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, Nat.reduceAdd]
  omega

def H1 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (([81, 82, 83, 88, 89] : List ℕ).map f).sum = 2681327833

def H2 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  (([84, 85] : List ℕ).map f).sum = 2169599145

def H3 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  f 86 = 1076230561

def H4 : Prop :=
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  f 87 = 226463300

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a121571_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4
  let f := fun r : ℕ => ((Finset.range (340250525752/240+1)).filter (fun q => 240*q+(r)≤340250525752 ∧ 0<240*q+(r) ∧ ¬ OMA.S_oeis_a121571.Rep (240*q+(r)))).card
  exact combine f h1 h2 h3 h4

end OMA.R_oeis_a121571_R1_H3_R1_H3_R1_H1_R1
