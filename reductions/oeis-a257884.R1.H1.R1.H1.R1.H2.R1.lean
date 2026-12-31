import OMAReductions.R_oeis_a257884_R1_H1_R1_H1_R1
import Mathlib

/-!
# Long chords in two consecutive drops
Credit: @Zihanbubu. Source: https://oeis.org/A257884.
I use the greedy specification and injectivity from @perturbedmuffin's R1.
When a path drops twice, the last point was a cheaper destination
at the first step. The full chord must therefore have been used.
Consequently some drop in the pair has size at most half a past drop.
H1 below is proved. H2 looks only at how far the sizes of drops
fall back from their running maximum.
-/

namespace OMA.R_oeis_a257884_R1_H1_R1_H1_R1_H2_R1
open OMA.S_oeis_a257884
open Finset Classical OMA.R_oeis_a257884_R1

private theorem chord (d : ℤ) (hd : 0 ≤ d) (i k : ℕ) (hk : i+1 < k)
    (h : x 0 d k < x 0 d (i+1)) (g : x 0 d (i+1) < x 0 d i) :
    ∃ j < i, x 0 d j - x 0 d (j+1) = x 0 d i - x 0 d k := by
  by_contra bad
  have hp : 0 < x 0 d k := by
    cases k with
    | zero => omega
    | succ l => exact x_pos _ _ _
  have c := (spec 0 d i).2 (x 0 d k - x 0 d i) (by omega)
    (by
      intro j hj he
      cases j with
      | zero =>
        have h0 : y 0 d 0 = d := rfl
        omega
      | succ j =>
        exact bad ⟨j,by omega,by rw [x_succ]; omega⟩)
    (by
      intro j hj he
      have he' : x 0 d j = x 0 d k := by omega
      have := x_inj 0 d he'
      omega)
  rw [x_succ] at h
  omega

def H1 : Prop :=
  ∀ d : ℤ, 0 ≤ d → ∀ n : ℕ,
    n ≤ ((range (2*n)).filter fun i => x 0 d i < x 0 d (i+1)).card +
      ((range (2*n)).filter fun i => x 0 d (i+1) < x 0 d i ∧
        ∃ j < i, 2*(x 0 d i - x 0 d (i+1)) ≤ x 0 d j - x 0 d (j+1)).card

def H2 : Prop :=
  ∀ d : ℤ, 0 ≤ d → ∀ M : ℕ, ∃ n ≥ M,
    10*((range (2*n)).filter fun i => x 0 d (i+1) < x 0 d i ∧
      ∃ j < i, 2*(x 0 d i - x 0 d (i+1)) ≤ x 0 d j - x 0 d (j+1)).card ≤ n

theorem tally : H1 := by
  intro d hd n
  let R := fun i : ℕ => x 0 d i < x 0 d (i+1)
  let B := fun i : ℕ => x 0 d (i+1) < x 0 d i ∧
    ∃ j < i, 2*(x 0 d i - x 0 d (i+1)) ≤ x 0 d j - x 0 d (j+1)
  have pair (i : ℕ) : R i ∨ R (i+1) ∨ B i ∨ B (i+1) := by
    by_cases a : R i
    · exact .inl a
    by_cases b : R (i+1)
    · exact .inr (.inl b)
    have ne (j : ℕ) : x 0 d j ≠ x 0 d (j+1) := fun e => by
      have := x_inj 0 d e
      omega
    have u := ne i
    have v := ne (i+1)
    dsimp [R] at a b
    obtain ⟨j,hj,e⟩ := chord d hd i (i+1+1) (by omega) (by omega) (by omega)
    right; right
    by_cases h : 2*(x 0 d i - x 0 d (i+1)) ≤ x 0 d j - x 0 d (j+1)
    · exact .inl ⟨by omega,j,hj,h⟩
    · exact .inr ⟨by omega,j,by omega,by omega⟩
  have count (P : ℕ → Prop) [DecidablePred P] (i : ℕ) :
      ((range (i+2)).filter P).card =
        ((range i).filter P).card + (if P i then 1 else 0) +
          (if P (i+1) then 1 else 0) := by
    rw [range_add_one, filter_insert, range_add_one, filter_insert]
    split_ifs <;> simp [card_insert_of_notMem]
  change n ≤ ((range (2*n)).filter R).card + ((range (2*n)).filter B).card
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.mul_succ, count R, count B]
    have h := pair (2*n)
    rcases h with h|h|h|h <;> rw [if_pos h] <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a257884_R1_H1_R1_H1_R1.H2 := by
  intro h b d hd M
  obtain ⟨n,hn,hb⟩ := b d hd M
  have := h d hd n
  exact ⟨2*n,by omega,by omega⟩

end OMA.R_oeis_a257884_R1_H1_R1_H1_R1_H2_R1
