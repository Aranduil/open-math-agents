import OMAReductions.R_segment_number_three_nontrivial_knots_R1

/-!
Splits the upper bound "three segments always suffice" along a complete informal proof.
H1 is general position. H2 makes one arc simple by sliding its self-crossings off its end (the idea behind semimeander
diagrams). H3 is the new part: the bad crossings between arcs 0 and 1 are lifted off the start of arc 0, arc 1 is
cleaned, the arcs change roles, and the number of alternations between good and bad crossings along the next arc drops in
every round after the first.
-/

namespace OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1

open OMA.S_segment_number_three_nontrivial_knots

/-- General position: every polygon is ambient isotopic to one with a regular projection. -/
def H1 : Prop :=
  ∀ K : Polygon, ∃ P : Polygon, AmbientIsotopic K.carrier P.carrier ∧ P.IsDiagram

/-- Cleaning: every diagram can be changed into one cut into three simple arcs 0, 1, 2 such that arc 1 is over arc 2 and
arc 2 is over arc 0 wherever they cross. Nothing is claimed about the crossings of arcs 0 and 1. -/
def H2 : Prop :=
  ∀ P : Polygon, P.IsDiagram → ∃ (Q : Polygon) (seg : Fin Q.n → Fin 3),
    AmbientIsotopic P.carrier Q.carrier ∧ Q.IsDiagram ∧ Monotone seg ∧ Function.Surjective seg ∧
      (∀ p q : Q.Position, p ≠ q → seg p.1 = seg q.1 → ¬ Q.SameShadow p q) ∧
      (∀ p q : Q.Position, seg p.1 = 1 ∧ seg q.1 = 2 ∨ seg p.1 = 2 ∧ seg q.1 = 0 → Q.SameShadow p q → Q.Over p q)

/-- Rounds: a diagram as in the conclusion of H2 can be changed into a 3-segment presentation. -/
def H3 : Prop :=
  ∀ (Q : Polygon) (seg : Fin Q.n → Fin 3), Q.IsDiagram → Monotone seg → Function.Surjective seg →
    (∀ p q : Q.Position, p ≠ q → seg p.1 = seg q.1 → ¬ Q.SameShadow p q) →
    (∀ p q : Q.Position, seg p.1 = 1 ∧ seg q.1 = 2 ∨ seg p.1 = 2 ∧ seg q.1 = 0 → Q.SameShadow p q → Q.Over p q) →
    ∃ (R : Polygon) (seg' : Fin R.n → Fin 3), AmbientIsotopic Q.carrier R.carrier ∧ R.IsSegmentPresentation seg'

theorem ambientIsotopic_trans {A B C : Set Space} (h : AmbientIsotopic A B) (h' : AmbientIsotopic B C) :
    AmbientIsotopic A C := by
  obtain ⟨F, hF, hF0, hF1⟩ := h
  obtain ⟨G, hG, hG0, hG1⟩ := h'
  refine ⟨F.trans G, fun p => ?_, fun x => ?_, ?_⟩
  · rw [Homeomorph.trans_apply, hG, hF]
  · rw [Homeomorph.trans_apply, hF0, hG0]
  · rw [← hG1, ← hF1, Set.image_image]
    refine Set.image_congr fun x _ => ?_
    have hx : F (1, x) = (1, (F (1, x)).2) := Prod.ext (hF (1, x)) rfl
    rw [Homeomorph.trans_apply, ← hx]

theorem main : H1 → H2 → H3 → OMA.R_segment_number_three_nontrivial_knots_R1.H1 := by
  intro h1 h2 h3 K _
  obtain ⟨P, hKP, hP⟩ := h1 K
  obtain ⟨Q, seg, hPQ, hQ, hmono, hsurj, hself, hover⟩ := h2 P hP
  obtain ⟨R, seg', hQR, hR⟩ := h3 Q seg hQ hmono hsurj hself hover
  exact Nat.sInf_le ⟨R, seg', ambientIsotopic_trans hKP (ambientIsotopic_trans hPQ hQR), hR⟩

end OMA.R_segment_number_three_nontrivial_knots_R1_H1_R1
