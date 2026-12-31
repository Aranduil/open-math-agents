import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

/-! Split the C00 branch by the size of the color of the block through the
residual-degree-six vertex. The final hypothesis isolates the four numerical
subcases with one quad and thirteen large blocks. -/

open Finset
open scoped Classical

open private QuadFrame QuadCore
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1

open private V B S I Assign Triples Paint Proper pd td Valid ac used remaining
  rdeg phi csz balScore nb
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1

open private SubA2Frame SubA2Frame.w0 SubA2Frame.w1 SubA2Frame.w2
  SubA2Frame.w3 SubA2Frame.w4 SubA2Frame.i0 SubA2Frame.i1 SubA2Frame.i2
  SubA2Frame.i3 SubA2Frame.Tx SubA2Frame.hTxc suba2_extract_frame uFOf
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1

private structure Circumstances where
  L : S
  M : S
  frame : QuadFrame L
  core : QuadCore L M
  high : ∃ v : V, pd M v = 9
  noSix : ¬ ∃ c6 : Paint M 6, Proper c6
  c : Paint M 7
  proper : Proper c
  balanced : ∀ c' : Paint M 7, Proper c' → balScore c ≤ balScore c'
  nonemptyColors : ∀ i : I, 1 ≤ csz c i
  residualBound : ∀ (D : Assign), Valid c D →
    (∀ F, Valid c F → phi M D ≤ phi M F) →
    ∀ v, rdeg M D v ≤ 6
  noA0 : ∀ (D : Assign), Valid c D →
    (∀ F, Valid c F → phi M D ≤ phi M F) →
    ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 0 → False
  coverage : ∀ (D : Assign), Valid c D →
    (∀ F, Valid c F → phi M D ≤ phi M F) →
    ∀ v, rdeg M D v = 6 → ac D v = 3 → td M v = 1 →
    ∀ p ∈ D, v ∈ p.1 → ∀ w ∈ p.1, w ≠ v →
    ∀ f : I, f ∉ used c D v → f ∈ used c D w
  A : Assign
  valid : Valid c A
  minimal : ∀ D, Valid c D → phi M A ≤ phi M D
  x : V
  residualSix : rdeg M A x = 6
  assignedThree : ac A x = 3
  oneLarge : td M x = 1
  labels : SubA2Frame L M c A x

private def colorSize (D : Circumstances) : Nat := csz D.c (SubA2Frame.i3 D.labels)

private def oneQuadThirteen (D : Circumstances) : Prop :=
  ((Triples D.M).filter fun T => T.card = 4).card = 1 ∧ (Triples D.M).card = 13

private def finalSubcases (D : Circumstances) : Prop :=
  let W012 : B := {(SubA2Frame.w0 D.labels), (SubA2Frame.w1 D.labels), (SubA2Frame.w2 D.labels)}
  let W34 : B := {(SubA2Frame.w3 D.labels), (SubA2Frame.w4 D.labels)}
  let Y := nb (remaining D.M D.A) D.x
  let O : Finset I := {(SubA2Frame.i0 D.labels), (SubA2Frame.i1 D.labels), (SubA2Frame.i2 D.labels)}
  let F : Finset I := univ \ insert (SubA2Frame.i3 D.labels) O
  let useC0 := fun v => (SubA2Frame.i3 D.labels) ∈ used D.c D.A v
  let wCount := (W012.filter useC0).card
  let yCount := (Y.filter useC0).card
  let nC0 := 2 + wCount + yCount
  let quadColors := ((Triples D.M).attach.filter fun T => T.1.card = 4).image D.c
  ((wCount = 1 ∧ yCount = 2) ∨ (wCount = 2 ∧ yCount = 1)) ∧
    (∀ y ∈ Y, rdeg D.M D.A y < 5) ∧
    (∀ w ∈ W012, ¬ (5 ≤ rdeg D.M D.A w ∧ 2 ≤ ac D.A w ∧
      ¬ (rdeg D.M D.A w = 6 ∧ ac D.A w = 4 ∧ td D.M w = 0) ∧
      (rdeg D.M D.A w ≠ 5 ∨ useC0 w ∨ 6 ≤ nC0))) ∧
    (∀ w ∈ W34, ¬ (5 ≤ rdeg D.M D.A w ∧ 1 ≤ ac D.A w ∧
      1 ≤ uFOf F D.c D.A w)) ∧
    (F.filter fun i => csz D.c i = 3).card = 2 ∧
    (O.filter fun i => csz D.c i = 3).card = 0 ∧
    ((∃ i ∈ F, i ∈ quadColors) ∨
      (∃ i ∈ O, i ∈ quadColors ∧ csz D.c i = 1))

def H1 : Prop := ∀ D : Circumstances, 3 ≤ colorSize D → False

def H2 : Prop := ∀ D : Circumstances, colorSize D = 2 → ¬ oneQuadThirteen D → False

def H3 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D →
  ¬ finalSubcases D → False

def H4 : Prop := ∀ D : Circumstances, colorSize D = 2 → oneQuadThirteen D →
  finalSubcases D → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 L M hL hM h9 hno6 c hc hbal hpos hr6 hnoA0 hb0 A hA hmin x hrx hac htd T0 hxT0 hsize
  obtain ⟨labels, hT⟩ := suba2_extract_frame hL hM hA hrx hac htd T0 hxT0
  let D : Circumstances :=
    ⟨L, M, hL, hM, h9, hno6, c, hc, hbal, hpos, hr6, hnoA0, hb0,
      A, hA, hmin, x, hrx, hac, htd, labels⟩
  have hD : 2 ≤ colorSize D := by
    change 2 ≤ csz c (SubA2Frame.i3 labels)
    rw [← SubA2Frame.hTxc labels, hT]
    exact hsize
  by_cases htwo : colorSize D = 2
  · by_cases hcounts : oneQuadThirteen D
    · by_cases hcases : finalSubcases D
      · exact h4 D htwo hcounts hcases
      · exact h3 D htwo hcounts hcases
    · exact h2 D htwo hcounts
  · exact h1 D (by omega)

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
