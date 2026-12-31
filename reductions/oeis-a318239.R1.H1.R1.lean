import OMAReductions.R_oeis_a318239_R1

namespace OMA.R_oeis_a318239_R1_H1_R1

open OMA.S_oeis_a318239

/-- The value 11 occurs as a record. -/
def H1 : Prop := IsRecord 11

/-- Above 11, no prime index is a record. -/
def H2 : Prop := ∀ k : ℕ, 11 < k → k.Prime → ¬ IsRecord k

theorem main : H1 → H2 → OMA.R_oeis_a318239_R1.H1 := by
  intro hrecord hupper
  refine ⟨⟨hrecord, by decide⟩, ?_⟩
  intro k hk
  change IsRecord k ∧ k.Prime at hk
  by_contra! h
  exact hupper k h hk.2 hk.1

end OMA.R_oeis_a318239_R1_H1_R1
