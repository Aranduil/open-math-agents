import FormalConjectures.Wikipedia.BusyBeaver

open Turing BusyBeaver Machine

theorem OMA.solution : type_of% @BusyBeaver.BB_1 := by
  let M : Machine Bool Unit := fun _ _ => some (none, ⟨default, .right⟩)
  refine IsGreatest.csSup_eq ⟨⟨⟨_, _, _, rfl, _, _, rfl, _, M,
    (isHalting_iff_exists_haltsAt _).2 ⟨1, rfl⟩⟩, haltingNumber_def _ 1 ⟨_, rfl⟩ rfl⟩, ?_⟩
  rintro N ⟨A, h⟩
  rw [← ENat.natCast_le_natCast, ← h]
  refine sInf_le ⟨1, ?_, rfl⟩
  rcases hr : A.M default default with _ | ⟨_ | q, a, d⟩
  iterate 2 simp [HaltsAfter, init, Tape.mk₁, Tape.mk₂, step, hr]
  cases Fintype.card_le_one_iff.1 A.Λ_card.le q default
  have r : ∀ n, ∃ L R, A.M.multiStep (init []) n =
      some ⟨some default, default, L, R⟩ ∧ (if d = .left then L else R) = .mk [] := by
    intro n
    cases d <;> induction n with
    | zero => exact ⟨_, _, rfl, rfl⟩
    | succ _ ih =>
      obtain ⟨L, R, e, hb⟩ := ih
      simp_all [step, Tape.move]
  obtain ⟨k, hk⟩ := (isHalting_iff_exists_haltsAt _).1 A.M_isHalting
  obtain ⟨_, _, e, -⟩ := r (k + 1)
  cases e.symm.trans hk
