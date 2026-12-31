import OMAReductions.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
open WeierstrassCurve OMA.S_arxiv_2301_12823

theorem OMA.solution : OMA.R_arxiv_2301_12823_R1_H1_R2_H2_R1_H2_R1.H3 := by
  intro A B p _ h W
  have hd : W.Δ = discriminant A B := by
    simp [W,Δ,b₂,b₄,b₆,discriminant]
    ring
  let E := W.baseChange (ZMod p)
  have he : E.Δ ≠ 0 := by
    unfold E
    rw [WeierstrassCurve.baseChange,map_Δ,hd]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr h
  have : E.IsElliptic := ⟨he.isUnit⟩
  have card : Nat.card E.toAffine.Point =
      Nat.card {q : ZMod p × ZMod p // q.2 ^ 2 =
        q.1 ^ 3 + (A : ZMod p) * q.1 + (B : ZMod p)} + 1 := by
    rw [Nat.card_congr E.toAffine.pointEquiv]
    change Nat.card (Option {q : ZMod p × ZMod p // E.toAffine.Equation q.1 q.2}) = _
    rw [Finite.card_option]
    congr 1
    apply Nat.card_congr
    refine (Equiv.refl (ZMod p × ZMod p)).subtypeEquiv fun q => ?_
    simp [Affine.equation_iff',E,W,WeierstrassCurve.baseChange,WeierstrassCurve.map,toAffine,sub_eq_zero]
  rw [card,Nat.cast_add,Nat.cast_one,frobeniusTrace]
  ring
