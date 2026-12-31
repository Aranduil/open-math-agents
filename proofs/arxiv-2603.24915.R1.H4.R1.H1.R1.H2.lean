import OMAReductions.R_arxiv_2603_24915_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
open Matrix
open scoped Classical
noncomputable section

theorem OMA.solution : OMA.R_arxiv_2603_24915_R1_H4_R1_H1_R1.H2 := by
  intro ℓ hp A hd
  let : Fact ℓ.Prime := ⟨hp⟩
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at h
  let f : {a : ZMod ℓ // a ≠ 0} → {w : Fin 2 → ZMod ℓ // w ≠ 0 ∧ A *ᵥ w = w} :=
    fun a => ⟨a.val • v, smul_ne_zero a.property hv, by rw [Matrix.mulVec_smul,h.symm]⟩
  have inj : Function.Injective f := fun a b e =>
    Subtype.ext (smul_left_injective (ZMod ℓ) hv (congrArg Subtype.val e))
  have H := Nat.card_le_card_of_injective f inj
  simpa [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,ZMod.card] using H
