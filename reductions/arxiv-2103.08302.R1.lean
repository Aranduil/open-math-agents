import OMAStatements.S_arxiv_2103_08302

/-!
# A square-value obstruction for a fixed family of curves

The arithmetic input asks for one polynomial whose specializations
detect halting through the existence of a fibre with no square value.
The coding input only specializes a parameter and shifts the remaining
variables. A single extra monomial turns square values into zeroes.
-/

namespace OMA.R_arxiv_2103_08302_R1

open OMA.S_arxiv_2103_08302 Encodable

/-- The open arithmetic encoding, with the first coordinate as program index. -/
def H1 : Prop :=
  ∃ P : Poly4, ∀ e : Nat.Partrec.Code, (e.eval 0).Dom ↔
    ∃ a b : ℤ, ∀ t : ℤ, ¬ IsSquare (evalPoly P ![(encode e : ℤ), a, b, t])

/-- Effective coefficient specialization for every fixed input list. -/
def H2 : Prop :=
  ∀ P : Poly4, ∃ g : Nat.Partrec.Code → Poly4, Computable g ∧
    ∀ e (a b t y : ℤ), evalPoly (g e) ![a, b, t, y] =
      evalPoly P ![(encode e : ℤ), a, b, t]

lemma squareTerm (L : Poly4) (a b t y : ℤ) :
    evalPoly ((-1, ![0, 0, 0, 2]) :: L) ![a, b, t, y] = 0 ↔
      evalPoly L ![a, b, t, y] = y * y := by
  simp [evalPoly, Fin.prod_univ_succ, sq]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2103_08302.main := by
  rintro ⟨P, hp⟩ specialize decider
  obtain ⟨g, hg, he⟩ := specialize P
  let f : Nat.Partrec.Code → Poly4 := fun e => (-1, ![0, 0, 0, 2]) :: g e
  have hf : Computable f := Computable.list_cons.comp (Computable.const _) hg
  have pull : ComputablePred (fun e => Sentence (f e)) := by
    obtain ⟨d, hd, eq⟩ := ComputablePred.computable_iff.mp decider
    exact ComputablePred.computable_iff.mpr ⟨d ∘ f, hd.comp hf, by rw [eq]; rfl⟩
  apply ComputablePred.halting_problem 0
  apply pull.not.of_eq
  intro e
  rw [hp]
  constructor
  · intro hn
    by_contra! h
    apply hn
    intro a b
    obtain ⟨t, y, hy⟩ := h a b
    exact ⟨t, y, (squareTerm _ _ _ _ _).mpr ((he e a b t y).trans hy)⟩
  · rintro ⟨a, b, obstruction⟩ hs
    obtain ⟨t, y, hy⟩ := hs a b
    exact obstruction t ⟨y, (he e a b t y).symm.trans ((squareTerm _ _ _ _ _).mp hy)⟩

end OMA.R_arxiv_2103_08302_R1
