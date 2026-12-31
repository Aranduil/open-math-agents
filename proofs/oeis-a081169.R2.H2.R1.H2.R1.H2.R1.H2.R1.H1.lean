import OMAReductions.R_oeis_a081169_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Adapted from the sibling proof for the band 300..600.
Every point in the band reaches the known cycles within 114 steps (band 600..1200).
The cycles are forward invariant. A periodic point is its own
arbitrarily late iterate, so no period bound is required.
-/
open OMA.S_oeis_a081169 (tmap loopEntries)

private theorem closed {x : ℕ} (h : x ∈ loopEntries) : tmap x ∈ loopEntries := by
  simp only [loopEntries,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst x <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem land : ∀ x : Fin 1201, 600 < x.val → tmap^[114] x.val ∈ loopEntries := by
  decide +kernel

private theorem later (x l : ℕ) (h : tmap^[114] x ∈ loopEntries) :
    tmap^[l+114] x ∈ loopEntries := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply']
    exact closed ih

theorem OMA.solution : OMA.R_oeis_a081169_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x p lo hi _ hp h
  have rep (k : ℕ) : tmap^[p*k] x = x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, h, ih]
  have bound : 114 ≤ p*114 := by omega
  have hm := later x (p*114-114) (land ⟨x,by omega⟩ lo)
  rw [Nat.sub_add_cancel bound,rep] at hm
  exact hm
