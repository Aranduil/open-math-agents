import OMAStatements.S_bb25_overflow_counter
import Mathlib

-- Reduction bb25-overflow-counter.R1
-- Credit: @Pampasgras
-- Builds on @SirMacke's note of 24 Dec 2026: A halts only on a 1, which it reaches by running left over 3s.
-- Left of the head the tape is 1 w with w over 2 and 3, a binary counter (2 = zero, 3 = one), followed by cells
-- 0 and 3. A turns left only after a 1 is written in front of it, and it writes a 1 only on a 0. So a halt needs a
-- moment at which B reads a 2, steps right onto a 0, and no 2 stands between the head and the nearest 1 on the left.
-- H1 is that moment at the right end of the tape, H2 is that moment in front of a written 0. The two exclude each
-- other. `main` proves the rest: how a 1 comes about, what stands behind it, and what the right side can hold.
-- Tested by computer, not proved: in the first 7 * 10^9 steps B reads a 2 at the right end 9 times and in front
-- of a written 0 once, and each time a 2 stands on the left. On 77,933 random tapes 1 w (0 3)^m both events occur,
-- and each of them led to a halt; so neither follows from the last few cells alone.

namespace OMA.R_bb25_overflow_counter_R1
open OMA.S_bb25_overflow_counter
open State Symbol

/-- Overflow at the right end: when B reads a 2 in the last written cell, the cells between the head
and the nearest 1 on its left are not all 0 or 3. -/
def H1 : Prop := ∀ (n : ℕ) (u l : List Symbol), (∀ x ∈ u, x = s0 ∨ x = s3) →
  run n ≠ some ⟨B, u ++ s1 :: l, s2, []⟩

/-- Overflow at an inner cell: when B reads a 2 with a written 0 on its right, the cells between the
head and the nearest 1 on its left are not all 0 or 3. -/
def H2 : Prop := ∀ (n : ℕ) (u l r : List Symbol), (∀ x ∈ u, x = s0 ∨ x = s3) →
  run n ≠ some ⟨B, u ++ s1 :: l, s2, s0 :: r⟩

theorem main : H1 → H2 → type_of% @OMA.S_bb25_overflow_counter.main := by
  intro end_ok inner_ok
  -- `full l`: going left through `l`, only 0s and 3s come before the first 1.
  let full (l : List Symbol) : Prop :=
    ∃ u t : List Symbol, (∀ x ∈ u, x = s0 ∨ x = s3) ∧ l = u ++ s1 :: t
  -- `held l`: behind every 1 in `l` the rest is not full.
  let held (l : List Symbol) : Prop := ∀ u t : List Symbol, l = u ++ s1 :: t → ¬ full t
  have full_one (l : List Symbol) : full (s1 :: l) := ⟨[], l, by simp, rfl⟩
  have full_cons {a : Symbol} {l : List Symbol} (ha : a = s0 ∨ a = s3) (h : full l) :
      full (a :: l) := by
    obtain ⟨u, t, hu, rfl⟩ := h
    refine ⟨a :: u, t, ?_, rfl⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hu x hx
  have full_tail {a : Symbol} {l : List Symbol} (ha : a ≠ s1) (h : full (a :: l)) :
      full l ∧ (a = s0 ∨ a = s3) := by
    obtain ⟨u, t, hu, e⟩ := h
    cases u with
    | nil => exact (ha (List.cons.inj e).1).elim
    | cons b u =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ⟨⟨u, t, fun x hx => hu x (List.mem_cons_of_mem _ hx), rfl⟩, hu a List.mem_cons_self⟩
  have full_nil : ¬ full [] := by
    rintro ⟨u, t, _, e⟩
    cases u <;> simp at e
  have held_cons {a : Symbol} {l : List Symbol} (h : held l) (ha : a = s1 → ¬ full l) :
      held (a :: l) := by
    intro u t e
    cases u with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj e
      exact ha rfl
    | cons b u => exact h u t (List.cons.inj e).2
  have held_tail {l : List Symbol} (h : held l) : held l.tail := by
    intro u t e
    cases l with
    | nil => cases u <;> simp at e
    | cons a l => exact h (a :: u) t (congrArg (List.cons a) e)
  have held_head {l : List Symbol} (h : held l) (e : l.headD s0 = s1) : ¬ full l.tail := by
    cases l with
    | nil => simp at e
    | cons a l =>
      change a = s1 at e
      subst e
      exact h [] l rfl
  -- What A finds one cell further left.
  have left_ok {l : List Symbol} (h : ¬ full l) :
      l.headD s0 ≠ s1 ∧ (l.headD s0 = s0 ∨ l.headD s0 = s3 → ¬ full l.tail) := by
    cases l with
    | nil => exact ⟨by simp, fun _ => full_nil⟩
    | cons a l =>
      refine ⟨?_, fun ha f => h (full_cons ha f)⟩
      intro e
      change a = s1 at e
      subst e
      exact h (full_one l)
  -- The right side holds only 0, 2 and 4; behind every 1 the left side is not full; and when A
  -- reads 0 or 3 the left side is not full, so A never meets a 1.
  have inv (n : ℕ) : ∀ q l h r, run n = some ⟨q, l, h, r⟩ →
      s1 ∉ r ∧ s3 ∉ r ∧ held l ∧ (h = s1 → ¬ full l) ∧
        (q = A → h ≠ s1 ∧ (h = s0 ∨ h = s3 → ¬ full l)) := by
    induction n with
    | zero =>
      intro q l h r e
      simp only [run, Option.some.injEq, Cfg.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      refine ⟨by simp, by simp, ?_, by simp, fun _ => ⟨by simp, fun _ => full_nil⟩⟩
      intro u t e
      cases u <;> simp at e
    | succ n ih =>
      intro q' l' h' r' now
      rw [run] at now
      obtain ⟨⟨q, l, h, r⟩, old, st⟩ := Option.bind_eq_some_iff.mp now
      clear now
      obtain ⟨r1, r3, hl, hh, hA⟩ := ih q l h r old
      have t1 : s1 ∉ r.tail := fun a => r1 (List.mem_of_mem_tail a)
      have t3 : s3 ∉ r.tail := fun a => r3 (List.mem_of_mem_tail a)
      have d1 : r.headD s0 ≠ s1 := by
        cases r with
        | nil => simp
        | cons a r => exact fun e => r1 (List.mem_cons.mpr (Or.inl e.symm))
      have d3 : r.headD s0 ≠ s3 := by
        cases r with
        | nil => simp
        | cons a r => exact fun e => r3 (List.mem_cons.mpr (Or.inl e.symm))
      cases q with
      | A =>
        obtain ⟨n1, hf⟩ := hA rfl
        cases h <;> simp only [step, table, Option.some.injEq, Cfg.mk.injEq, reduceCtorEq] at st <;>
          obtain ⟨rfl, rfl, rfl, rfl⟩ := st
        · exact ⟨t1, t3, held_cons hl fun _ => hf (Or.inl rfl), fun e => (d1 e).elim, by simp⟩
        · exact ⟨t1, t3, held_cons hl (by simp), fun e => (d1 e).elim, by simp⟩
        · exact ⟨by simp [r1], by simp [r3], held_tail hl, held_head hl,
            fun _ => left_ok (hf (Or.inr rfl))⟩
        · refine ⟨t1, t3, held_cons hl (by simp), fun e => (d1 e).elim, fun _ => ⟨d1, fun _ f => ?_⟩⟩
          have := (full_tail (by simp) f).2
          simp at this
      | B =>
        cases h <;> simp only [step, table, Option.some.injEq, Cfg.mk.injEq] at st <;>
          obtain ⟨rfl, rfl, rfl, rfl⟩ := st
        · exact ⟨by simp [r1], by simp [r3], held_tail hl, held_head hl, by simp⟩
        · exact ⟨by simp [r1], by simp [r3], held_tail hl, held_head hl, fun _ => left_ok (hh rfl)⟩
        · refine ⟨t1, t3, held_cons hl (by simp), fun e => (d1 e).elim, fun _ => ⟨d1, fun zero f => ?_⟩⟩
          obtain ⟨u, t, hu, rfl⟩ := (full_tail (by simp) f).1
          rcases zero with zero | three
          · cases r with
            | nil => exact end_ok n u t hu old
            | cons a r =>
              change a = s0 at zero
              subst zero
              exact inner_ok n u t r hu old
          · exact d3 three
        · exact ⟨by simp [r1], by simp [r3], held_tail hl, held_head hl, by simp⟩
        · exact ⟨by simp [r1], by simp [r3], held_tail hl, held_head hl, by simp⟩
  intro n
  induction n with
  | zero => simp [run]
  | succ n ih =>
    obtain ⟨⟨q, l, h, r⟩, e⟩ := Option.ne_none_iff_exists'.mp ih
    have i := inv n q l h r e
    rw [run, e]
    cases q with
    | A =>
      have n1 := (i.2.2.2.2 rfl).1
      cases h <;> first | exact (n1 rfl).elim | simp [step, table]
    | B => cases h <;> simp [step, table]

end OMA.R_bb25_overflow_counter_R1
