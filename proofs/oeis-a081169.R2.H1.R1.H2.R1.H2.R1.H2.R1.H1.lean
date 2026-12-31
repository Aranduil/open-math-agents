import OMAReductions.R_oeis_a081169_R2_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a081169

theorem OMA.solution : OMA.R_oeis_a081169_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a081169_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1
  intro m p hlo hhi _ hp hper
  have key : ∀ i : Fin 600, tmap^[114] (601 + i.val) ∈ loopEntries := by decide +kernel
  have inv : ∀ x ∈ loopEntries, tmap x ∈ loopEntries := by decide
  have inv' : ∀ j x, x ∈ loopEntries → tmap^[j] x ∈ loopEntries := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih => intro x hx; rw [Function.iterate_succ_apply]; exact ih _ (inv x hx)
  have h114 : tmap^[114] m ∈ loopEntries := by
    have := key ⟨m - 601, by omega⟩
    simpa [show 601 + (m - 601) = m by omega] using this
  have hP : Function.IsPeriodicPt tmap p m := hper
  have e1 : tmap^[p * 114] m = m := (hP.mul_const 114).eq
  have e2 : tmap^[p * 114] m = tmap^[p * 114 - 114] (tmap^[114] m) := by
    rw [← Function.iterate_add_apply]; congr 1
    have : 1 ≤ p := hp
    have : 114 ≤ p * 114 := by nlinarith
    omega
  rw [← e1, e2]
  exact inv' _ _ h114
