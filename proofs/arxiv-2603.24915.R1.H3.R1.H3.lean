import OMAReductions.R_arxiv_2603_24915_R1_H3_R1
import Mathlib

-- Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
-- The direction needed by the obstruction is forward. The converse
-- identifies the exact local sieve condition as well.
open Matrix

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H3_R1.H3 := by
  intro ℓ hl A _ f e ie zero onto M r action det
  have : Fact ℓ.Prime := ⟨hl⟩
  rw [← ZMod.natCast_eq_zero_iff, ← det, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  constructor
  · rintro ⟨T,hT,t,eq⟩
    obtain ⟨v,rfl⟩ := (onto T).mp t
    refine ⟨v,fun z => hT (z ▸ zero),ie ?_⟩
    exact (action v).symm.trans eq
  · rintro ⟨v,hv,h⟩
    exact ⟨e v, fun z => hv (ie (z.trans zero.symm)),(onto _).mpr ⟨v,rfl⟩,
      (action v).trans (congrArg e h)⟩
