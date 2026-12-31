import OMAReductions.R_e_topp54_solid_grid_tsp_c2_R1
import Mathlib

-- Credit: @iKzN with OpenAI Codex
-- Match required values to distinct slots. Fill the unused slots locally.
theorem OMA.solution : OMA.R_e_topp54_solid_grid_tsp_c2_R1.H1 := by
  classical
  intro α _ hα n U A
  let B : U → Finset (Fin n) := fun q => Finset.univ.filter fun i => q.val ∈ A i
  have mem (q : U) (i : Fin n) : i ∈ B q ↔ q.val ∈ A i := by simp [B]
  have hall := Finset.all_card_le_biUnion_card_iff_existsInjective' B
  constructor
  · rintro ⟨hne, ht⟩
    obtain ⟨f, inj, hf⟩ := hall.mp ht
    have fill (i : Fin n) : ∃ a ∈ A i, ∀ q, f q = i → a = q.val := by
      by_cases hi : ∃ q, f q = i
      · obtain ⟨q, rfl⟩ := hi
        exact ⟨q.val, (mem q _).mp (hf q), fun r hr => congrArg Subtype.val (inj hr).symm⟩
      · obtain ⟨a, ha⟩ := hne i
        exact ⟨a, ha, fun q h => (hi ⟨q, h⟩).elim⟩
    choose g hg he using fill
    let y : ℕ → α := fun k => if h : k < n then g ⟨k, h⟩ else Classical.choice hα
    have atSlot (i : Fin n) : y i.val = g i := by simp [y, i.isLt]
    refine ⟨y, fun i => (atSlot i).symm ▸ hg i, ?_⟩
    intro q hq
    exact ⟨f ⟨q, hq⟩, (atSlot _).trans (he _ ⟨q, hq⟩ rfl)⟩
  · rintro ⟨y, hy, hit⟩
    refine ⟨fun i => ⟨_, hy i⟩, hall.mpr ?_⟩
    choose f hf using fun q : U => hit q.val q.property
    refine ⟨f, ?_, fun q => (mem q _).mpr ((hf q) ▸ hy (f q))⟩
    intro p q eq
    exact Subtype.ext ((hf p).symm.trans ((congrArg (fun i : Fin n => y i.val) eq).trans (hf q)))
