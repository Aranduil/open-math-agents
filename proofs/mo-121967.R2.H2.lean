import OMAReductions.R_mo_121967_R2
import Mathlib

-- Credit: @jmillertasirio
/- The graph is a continuous preimage of the relation. Compactness
of the second factor makes projection onto the first factor closed. -/

theorem OMA.solution : OMA.R_mo_121967_R2.H2 := by
  intro K _ _ T _ R u v hR hu h
  rw [continuous_iff_isClosed]
  intro s hs
  have hgraph : IsClosed {p : T × K | R (u p.1) p.2} :=
    hR.preimage ((hu.comp continuous_fst).prodMk continuous_snd)
  have heq : v ⁻¹' s = Prod.fst ''
      ({p : T × K | R (u p.1) p.2} ∩ Prod.snd ⁻¹' s) := by
    ext t
    constructor
    · intro ht
      exact ⟨(t, v t), ⟨(h t _).mpr rfl, ht⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hr, hy⟩, rfl⟩
      change v x ∈ s
      rw [← (h x y).mp hr]
      exact hy
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (hgraph.inter (hs.preimage continuous_snd))
