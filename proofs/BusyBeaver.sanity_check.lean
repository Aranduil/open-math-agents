import FormalConjectures.Wikipedia.BusyBeaver

/-
SPDX-License-Identifier: Apache-2.0
Original proof: Ian Qvist (@Genbox).
Previous shorter proofs: @MMexicann and @thatoneguy006.
Further simplification: @bamlokiAT, using an injective finite instruction encoding.
Builds on #185408. Split on the original instruction before simplification.
-/

open Turing Turing.BusyBeaver
open Machine

theorem OMA.solution : type_of% @BusyBeaver.sanity_check := by
  intro n _
  let S := {k : ℕ | ∃ C : BusyBeaver.Candidate n, C.M.haltingNumber = ↑k}
  let T := {t | ∃ (M : Machine (Fin 2) (Fin n)) (_ : M.IsHalting), M.haltingNumber = t}
  have H : T = Nat.cast '' S := by
    ext t; constructor
    · rintro ⟨M, h, rfl⟩
      obtain ⟨k, u⟩ := (isHalting_iff_exists_haltsAt M).1 h
      obtain ⟨l, v, _⟩ := ENat.le_natCast_iff.1
        (sInf_le ⟨k, u, rfl⟩ : M.haltingNumber ≤ ↑k)
      exact ⟨l, ⟨⟨Fin 2, Fin n, inferInstance, by simp, inferInstance, inferInstance,
        by simp, inferInstance, M, h⟩, v⟩, v.symm⟩
    · rintro ⟨k, ⟨C, i⟩, rfl⟩
      have p {α : Type} [Fintype α] [Inhabited α] {m : ℕ} [NeZero m]
          (h : Fintype.card α = m) : ∃ e : α ≃ Fin m, e default = default := by
        let e := Fintype.equivFinOfCardEq h
        exact ⟨e.trans (Equiv.swap (e default) default), by simp⟩
      obtain ⟨g, G⟩ := p C.Γ_card
      obtain ⟨l, L⟩ := p C.Λ_card
      let N : Machine (Fin 2) (Fin n) := fun q a => (C.M (l.symm q) (g.symm a)).map
        fun (Q, s) => (Q.map l, ⟨g s.symbol, s.dir⟩)
      let c : Cfg C.Γ C.Λ → Cfg (Fin 2) (Fin n) := fun c => ⟨c.q.map l, c.tape.map ⟨g, G⟩⟩
      have j : Function.Semiconj (Option.map c) (·.bind C.M.step) (·.bind N.step) := by
        rintro (_ | ⟨_ | q, u⟩) <;> try rfl
        rcases h : C.M q u.head with _ | ⟨Q, ⟨s, d⟩⟩ <;>
          simp [c, step, N, Tape.map_fst, h, Tape.map_move, Tape.map_write]
      have f (m : ℕ) : N.HaltsAfter (init []) m ↔
          C.M.HaltsAfter (init []) m := by
        simpa [HaltsAfter, multiStep, c, init, L, Tape.map_mk₁] using
          (congrArg (· = none) (j.iterate_right (m + 1) (some (init [])))).symm
      exact ⟨N, by simpa [isHalting_iff_exists_haltsAt, f] using C.M_isHalting,
        by simpa [haltingNumber, f] using i⟩
  have : Finite (Stmt (Fin 2)) := Finite.of_injective
    (fun s => (s.symbol, decide (s.dir = .left))) (by
      rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ <;> simp)
  have : Finite (Machine (Fin 2) (Fin n)) := by unfold Machine; infer_instance
  have w : T.Finite :=
    (Set.finite_range _).subset fun _ ⟨M, _, h⟩ => ⟨M, h⟩
  rw [H] at w
  have B := (w.of_finite_image (by aesop)).bddAbove
  change ↑(sSup S) = sSup T
  rw [H, ENat.natCast_sSup B, sSup_image]
