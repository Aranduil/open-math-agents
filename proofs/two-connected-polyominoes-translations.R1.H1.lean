import OMAReductions.R_two_connected_polyominoes_translations_R1

-- Step two-connected-polyominoes-translations.R1.H1
-- Credit: @charlesbreeze
-- Credit: @thatoneguy006 for the statement, @winsid96 for the boundary-gap reduction
-- Credit: Demaine and Langerman for the tiling problem
-- Credit: GPT-6 for the integer proof, adapting the parity decoding in @charlesbreeze's #420589
-- Source: https://arxiv.org/pdf/2612.35666#page=4
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420710
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/two-connected-polyominoes-translations.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/644daafb026e7fe04673bc3e9cdaba193ec561d6/reductions/two-connected-polyominoes-translations.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420589
-- Source: https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Logic/Denumerable.lean
-- Source: https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Computability/Primrec/Basic.lean

namespace GridCodes
open Primrec

private theorem pos : Primrec Int.toNat := by
  have code : Primrec Equiv.intEquivNat := Primrec.encode
  have even := Primrec.eq.comp (nat_mod.comp code (const 2)) (const 0)
  refine (Primrec.ite even (nat_div.comp code (const 2)) (const 0)).of_eq ?_
  intro z
  cases z with
  | ofNat k =>
    change (if (2*k)%2 = 0 then (2*k)/2 else 0) = k
    rw [if_pos (by omega)]
    omega
  | negSucc k =>
    change (if (2*k+1)%2 = 0 then (2*k+1)/2 else 0) = 0
    rw [if_neg (by omega)]

private theorem absVal : Primrec Int.natAbs := by
  have code : Primrec Equiv.intEquivNat := Primrec.encode
  refine (nat_div.comp (succ.comp code) (const 2)).of_eq ?_
  intro z
  cases z with
  | ofNat k => change (2*k+1)/2 = k; omega
  | negSucc k => change (2*k+1+1)/2 = k+1; omega

private theorem neg : Primrec (fun z : ℤ => (-z).toNat) :=
  (nat_sub.comp absVal pos).of_eq (by intro z; omega)

/-- The code of a signed difference is twice its positive part, plus
    twice its negative part less one, truncated at zero. -/
private theorem code_sub (x y : ℤ) :
    let a := x.toNat + (-y).toNat
    let b := y.toNat + (-x).toNat
    2 * (a - b) + (2 * (b - a) - 1) = Equiv.intEquivNat (x-y) := by
  dsimp only
  have posPart (u v : ℤ) :
      u.toNat + (-v).toNat - (v.toNat + (-u).toNat) = (u-v).toNat := by omega
  rw [posPart, posPart, ← neg_sub x y]
  generalize x-y = z
  cases z with
  | ofNat k => change 2*k + (2*(-(k:ℤ)).toNat - 1) = 2*k; omega
  | negSucc k =>
    change 2*0 + (2*(-(Int.negSucc k)).toNat - 1) = 2*k+1
    rw [Int.negSucc_eq]
    omega

theorem sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) := by
  apply Primrec₂.encode_iff.mp
  have a : Primrec (fun p : ℤ × ℤ => p.1.toNat + (-p.2).toNat) :=
    nat_add.comp (pos.comp fst) (neg.comp snd)
  have b : Primrec (fun p : ℤ × ℤ => p.2.toNat + (-p.1).toNat) :=
    nat_add.comp (pos.comp snd) (neg.comp fst)
  exact (nat_add.comp (nat_mul.comp (const 2) (nat_sub.comp a b))
    (nat_sub.comp (nat_mul.comp (const 2) (nat_sub.comp b a)) (const 1))).to₂.of_eq code_sub

end GridCodes

theorem OMA.solution : OMA.R_two_connected_polyominoes_translations_R1.H1 := by
  refine ⟨Primrec.encode_iff.mp ?_, GridCodes.sub, GridCodes.absVal⟩
  exact Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
