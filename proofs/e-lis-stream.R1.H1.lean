import OMAReductions.R_e_lis_stream_R1
import Mathlib

-- Proof of e-lis-stream.R1.H1
-- Credit: @iKzN with OpenAI Codex
-- Method: Arora, Hazan and Kale, Theory of Computing 8 (2012), 121–164.
-- Integer updates keep all distributions within the finite box in H1.
-- The strict estimate for 54 rounds offsets a factor of two in |X|.
open Finset
open scoped Classical

theorem OMA.solution : OMA.R_e_lis_stream_R1.H1 := by
  classical
  intro X Y _ d good hd size avg
  have build (t : ℕ) (ht : t ≤ 54*d) :
      ∃ (a : Fin t → Y) (w : X → ℕ),
        (∀ x, 1 ≤ w x ∧ w x ≤ 3^t) ∧
        (∀ x, let c := (univ.filter fun i => good x (a i)).card
              w x = 2^c * 3^(t-c)) ∧
        27^t * (∑ x, w x) ≤ 61^t * Fintype.card X := by
    induction t with
    | zero => exact ⟨Fin.elim0, fun _ => 1, by simp, by simp, by simp⟩
    | succ t ih =>
      obtain ⟨a, w, hw, formula, mass⟩ := ih (by omega)
      obtain ⟨y, hy⟩ := avg w fun x =>
        ⟨(hw x).1, (hw x).2.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
      let u := fun x => (if good x y then 2 else 3) * w x
      refine ⟨Fin.cons (α := fun _ => Y) y a, u, ?_, ?_, ?_⟩
      · intro x
        have bot := (hw x).1
        have top := (hw x).2
        unfold u
        rw [pow_succ]
        split <;> omega
      · intro x
        let c := (univ.filter fun i => good x (a i)).card
        have hc : c ≤ t := (card_filter_le _ _).trans_eq (by simp)
        have eq : (univ.filter fun i => good x (Fin.cons (α := fun _ => Y) y a i)).card =
            (if good x y then 1 else 0) + c := by
          unfold c
          have h := Fin.sum_univ_succ (fun i : Fin (t+1) =>
            if good x (Fin.cons (α := fun _ => Y) y a i) then (1:ℕ) else 0)
          simpa only [Fin.cons_zero, Fin.cons_succ, sum_boole, Nat.cast_id] using h
        have fx : w x = 2^c * 3^(t-c) := formula x
        simp only [eq, u, fx]
        by_cases h : good x y
        · rw [if_pos h, if_pos h, show t + 1 - (1+c) = t-c by omega, pow_add]
          ring
        · rw [if_neg h, if_neg h, zero_add, show t + 1 - c = t-c+1 by omega, pow_succ]
          ring
      · have id : (∑ x, u x) + (∑ x, if good x y then w x else 0) = 3 * ∑ x, w x := by
          rw [← sum_add_distrib, mul_sum]
          refine sum_congr rfl fun x _ => ?_
          unfold u
          split <;> omega
        have step : 27 * (∑ x, u x) ≤ 61 * ∑ x, w x := by omega
        rw [pow_succ, pow_succ, mul_assoc]
        calc
          _ ≤ 27^t * (61 * ∑ x, w x) := Nat.mul_le_mul_left _ step
          _ = 61 * (27^t * ∑ x, w x) := by ring
          _ ≤ 61 * (61^t * Fintype.card X) := Nat.mul_le_mul_left _ mass
          _ = _ := by ring
  obtain ⟨a, w, _, formula, mass⟩ := build (54*d) le_rfl
  refine ⟨a, fun x => ?_⟩
  let c := (univ.filter fun i => good x (a i)).card
  change 2 * (54*d) ≤ 3 * c
  by_contra fail
  have low : 2^(36*d) * 3^(18*d) ≤ w x := by
    have fx : w x = 2^c * 3^(54*d-c) := formula x
    calc
      _ = 2^c * (2^(36*d-c) * 3^(18*d)) := by
        rw [← mul_assoc, ← pow_add, show c + (36*d-c) = 36*d by omega]
      _ ≤ 2^c * (3^(36*d-c) * 3^(18*d)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _))
      _ = w x := by rw [← pow_add, show 36*d-c+18*d = 54*d-c by omega, fx]
  have upper := mass.trans (Nat.mul_le_mul_left _ size)
  have lower := Nat.mul_le_mul_left (27^(54*d))
    (low.trans (single_le_sum (f := w) (fun i _ => Nat.zero_le _) (mem_univ x)))
  have strict : 61^(54*d) * 2^d < 27^(54*d) * (2^(36*d) * 3^(18*d)) := by
    rw [pow_mul, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
    exact Nat.pow_lt_pow_left (by norm_num) hd.ne'
  exact strict.not_ge (lower.trans upper)
