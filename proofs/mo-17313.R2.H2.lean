import OMAReductions.R_mo_17313_R2

-- Credit: @charlesbreeze
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5) for the statement.
-- Source: https://mathoverflow.net/questions/17313
-- Credit: @thatoneguy006 for the reduction and @para1lel for the template viewpoint.
-- Source: https://lefttosolve.com/r/188749
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/53f369db116f097bc77665903eac1ab703d930af/reductions/mo-17313.R2.lean

-- Credit: @Aranduil
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-17313.R2.lean
-- Related lemma with reversed parity convention (via LTS Wiki):
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/932e1951256546b1c05704cc3af44bb9ef999914/proofs/arxiv-2605.13567.R1.H1.R1.H2.lean
-- Here we directly compare the lifted reachability sets.

open Relation

theorem OMA.solution : OMA.R_mo_17313_R2.H2 := by
  classical
  intro X E hs ho
  let L := fun p q : X × Bool => E p.1 q.1 ∧ p.2 ≠ q.2
  let C := fun (x : X) (b : Bool) => {v | ReflTransGen L (x,b) v}
  -- Each undirected edge identifies two reachable sets on opposite sheets.
  have swap (x y : X) (b d : Bool) (h : E x y) (hd : b ≠ d) : C x b = C y d := by
    ext v
    exact ⟨ReflTransGen.head ⟨hs x y h, hd.symm⟩, ReflTransGen.head ⟨h, hd⟩⟩
  have separate (x : X) : C x true ≠ C x false := by
    intro he
    have hm : (x,false) ∈ C x true := he.symm ▸ (show (x,false) ∈ C x false from .refl)
    exact ho x hm
  -- Pick the lesser of the two sets in one fixed order, including for isolated vertices.
  have orient {A : Type} (a b : A) (hab : a ≠ b) :
      decide (WellOrderingRel a b) ≠ decide (WellOrderingRel b a) := by
    let _ : LinearOrder A := linearOrderOfSTO WellOrderingRel
    simp only [ne_eq, decide_eq_decide]
    change ¬ (a < b ↔ b < a)
    rcases lt_or_gt_of_ne hab with he | he <;> simp [he, he.not_gt]
  refine ⟨fun x => decide (WellOrderingRel (C x true) (C x false)), ?_⟩
  intro y z h
  dsimp only
  rw [swap y z true false h (by decide), swap y z false true h (by decide)]
  exact orient _ _ (separate z).symm
