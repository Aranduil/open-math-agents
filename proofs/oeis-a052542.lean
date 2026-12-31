import OMAStatements.S_oeis_a052542

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9c5522d70682033df4003d666a402ebddf9b933f/proofs/oeis-a052542.lean
-- Separate a first part of size one from the odd parts at least three.
open Finset
namespace P052542
open OMA.S_oeis_a052542

def V (m : ℕ) : Finset (List ℕ) :=
  ((univ : Finset (Composition m)).filter (fun c => ∀ p ∈ c.blocks, Odd p)).image
    Composition.blocks

lemma mem_V (m : ℕ) (l : List ℕ) : l ∈ V m ↔ (∀ x ∈ l, Odd x) ∧ l.sum = m := by
  simp [V]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨hc, c.blocks_sum⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨l, fun hx => (h1 _ hx).pos, h2⟩, h1, rfl⟩

def g (m : ℕ) : ℕ := ∑ l ∈ V m, 2 ^ l.length

lemma key (k : ℕ) : a (k+1) = g (k+1) ∧ a (k+2) = g (k+2) := by
  induction k with
  | zero =>
    have : V 1 = {[1]} ∧ V 2 = {[1, 1]} := by
      constructor <;> ext (_ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩) <;> simp [mem_V, Nat.odd_iff] <;> omega
    norm_num [g, this, a]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [a, ih.1, ih.2]
    unfold g
    rw [mul_sum, ← sum_filter_add_sum_filter_not (V (k+3)) (fun l => l.head? = some 1)]
    symm
    refine congrArg₂ (· + ·) (sum_nbij' List.tail (List.cons 1) ?_ ?_ ?_ ?_ ?_)
      (sum_nbij' (List.modifyHead (· - 2)) (List.modifyHead (· + 2)) ?_ ?_ ?_ ?_ ?_)
    all_goals rintro (_ | ⟨x, t⟩) <;> simp_all [mem_V, Nat.odd_iff, pow_succ] <;> omega

end P052542

theorem OMA.solution : type_of% @OMA.S_oeis_a052542.main := by
  rintro (_ | k) hn
  · omega
  exact (P052542.key k).1.trans (Finset.sum_image fun x _ y _ => Composition.ext)
