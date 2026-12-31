import OMAStatements.S_e_lis_stream
import Mathlib

-- Reduction e-lis-stream.R1
-- Credit: @iKzN with OpenAI Codex
-- Source: https://lefttosolve.com/p/e-lis-stream
/-
A finite distributional version of one-pass LIS. Instead of producing one
randomized algorithm for every input, H2 may choose a deterministic machine
after seeing integer frequencies of the possible streams. Frequencies need
only range from 1 to 3^(54d), with d = n (floor(log2 n) + 1).
The success level 20/27 is that of a majority of three trials at 2/3.
H1 converts distributional success to worst-case success with just 54d
uniform public outcomes. One update multiplies successful weights by 2
and failures by 3. Its mass growth is at most 61/27, whereas a stream
failing one third of the trials grows by 12 every three trials.
-/
namespace OMA.R_e_lis_stream_R1
open OMA.S_e_lis_stream Finset
open scoped Classical

def H1 : Prop :=
  ∀ (X Y : Type) [Fintype X] (d : ℕ) (good : X → Y → Prop),
    0 < d → Fintype.card X ≤ 2 ^ d →
    (∀ w : X → ℕ, (∀ x, 1 ≤ w x ∧ w x ≤ 3 ^ (54*d)) →
      ∃ y : Y, 20 * (∑ x, w x) ≤ 27 * ∑ x, if good x y then w x else 0) →
    ∃ a : Fin (54*d) → Y, ∀ x, 2 * (54*d) ≤ 3 * (univ.filter fun i => good x (a i)).card

def H2 : Prop :=
  ∃ s : ℕ → ℕ, Polylog s ∧ ∀ n : ℕ, 1 ≤ n →
    let d := n * (Nat.log 2 n + 1)
    ∀ w : (Fin n → Fin n) → ℕ, (∀ x, 1 ≤ w x ∧ w x ≤ 3 ^ (54*d)) →
    ∃ A : OnePass n (s n),
      20 * (∑ x, w x) ≤ 27 * ∑ x,
        if lis (List.ofFn x) ≤ 2 * A.run (List.ofFn x) ∧ A.run (List.ofFn x) ≤ lis (List.ofFn x)
        then w x else 0

theorem main : H1 → H2 → type_of% @OMA.S_e_lis_stream.main := by
  rintro h ⟨s, hs, avg⟩
  refine ⟨s, hs, fun n hn => ?_⟩
  let d := n * (Nat.log 2 n + 1)
  have hd : 0 < d := Nat.mul_pos hn (Nat.succ_pos _)
  have size : Fintype.card (Fin n → Fin n) ≤ 2 ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin]
    dsimp [d]
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le _
  let good := fun (x : Fin n → Fin n) (A : OnePass n (s n)) =>
    lis (List.ofFn x) ≤ 2 * A.run (List.ofFn x) ∧ A.run (List.ofFn x) ≤ lis (List.ofFn x)
  obtain ⟨a, ha⟩ := h _ _ d good hd size (by
    intro w hw
    obtain ⟨A, hA⟩ := avg n hn w hw
    refine ⟨A, hA.trans (Nat.mul_le_mul_left _ (sum_le_sum fun x _ => ?_))⟩
    by_cases h : good x A
    · simp [good] at h
      simp [good, h]
    · have h' : ¬ (lis (List.ofFn x) ≤ 2 * A.run (List.ofFn x) ∧ A.run (List.ofFn x) ≤ lis (List.ofFn x)) := h
      rw [if_neg h', if_neg h])
  refine ⟨54*d, by positivity, a, ?_⟩
  intro l hl
  obtain ⟨x, rfl⟩ : ∃ x : Fin n → Fin n, List.ofFn x = l := by
    have e : ∀ (m : ℕ) (f : Fin m → Fin n), m = n → ∃ x : Fin n → Fin n,
        List.ofFn x = List.ofFn f := by
      intro m f hmn
      subst m
      exact ⟨f, rfl⟩
    simpa using e l.length l.get hl
  exact (ha x).trans (Nat.mul_le_mul_left _ (card_le_card fun i hi => by
    simp only [goodOutcomes, mem_filter] at hi ⊢
    exact hi))

end OMA.R_e_lis_stream_R1
