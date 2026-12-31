import OMAStatements.S_oeis_a059455

-- Credit: @vika527
/-!
Sieve the three forms q, 2q+1, 4q+3 together at N^(2/5).
H1 asks for a square-root lower bound along an unbounded sequence of intervals.
H2 bounds each marginal count of survivors with a factor up to the square root
of that form. It does not require independence of the three exceptional sets.
At most nine tenths of the survivors can be lost in their union.
-/

namespace OMA.R_oeis_a059455_R1

open Finset OMA.S_oeis_a059455

def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, B < N ∧
    N ≤ ((Ico N (2*N)).filter fun q =>
      N^2 < q.minFac^5 ∧ N^2 < (2*q+1).minFac^5 ∧ N^2 < (4*q+3).minFac^5).card ^ 2

def H2 : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, B < N →
    let A := (Ico N (2*N)).filter fun q =>
      N^2 < q.minFac^5 ∧ N^2 < (2*q+1).minFac^5 ∧ N^2 < (4*q+3).minFac^5
    ∀ a ∈ ({1, 2, 4} : Finset ℕ),
      10 * (A.filter fun q => (a*q+(a-1)).minFac^2 ≤ a*q+(a-1)).card ≤ 3 * A.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a059455.main := by
  rintro lower ⟨B, upper⟩
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨N, hN, hsize⟩ := lower (max B b)
  let A := (Ico N (2*N)).filter fun q =>
    N^2 < q.minFac^5 ∧ N^2 < (2*q+1).minFac^5 ∧ N^2 < (4*q+3).minFac^5
  let bad := fun a : ℕ => A.filter fun q => (a*q+(a-1)).minFac^2 ≤ a*q+(a-1)
  have bound : ∀ a ∈ ({1, 2, 4} : Finset ℕ), 10 * (bad a).card ≤ 3 * A.card :=
    upper N (by omega)
  have pos : 0 < A.card := by
    change N ≤ A.card ^ 2 at hsize
    by_contra! hz
    rw [show A.card = 0 by omega] at hsize
    norm_num at hsize
    omega
  have small : (bad 1 ∪ bad 2 ∪ bad 4).card < A.card := by
    have h₁ := bound 1 (by decide)
    have h₂ := bound 2 (by decide)
    have h₄ := bound 4 (by decide)
    have h₁₂ := card_union_le (bad 1) (bad 2)
    have h := card_union_le (bad 1 ∪ bad 2) (bad 4)
    omega
  obtain ⟨q, hq, hout⟩ := exists_mem_notMem_of_card_lt_card small
  have hnq := (mem_Ico.mp (mem_filter.mp hq).1).1
  simp only [mem_union, not_or] at hout
  have prime (a : ℕ) (ha : 0 < a) (h : q ∉ bad a) : Nat.Prime (a*q+(a-1)) := by
    by_contra hc
    have hq0 : 0 < q := by omega
    exact h (mem_filter.mpr ⟨hq, Nat.minFac_sq_le_self (by positivity) hc⟩)
  have hq' : q.Prime := by simpa using prime 1 (by decide) hout.1.1
  have hp : (2*q+1).Prime := prime 2 (by decide) hout.1.2
  have hr : (4*q+3).Prime := prime 4 (by decide) hout.2
  refine ⟨2*q+1, ⟨hp, by omega, ?_, ?_⟩, by omega⟩
  · rwa [show (2*q+1-1)/2 = q by omega]
  · rwa [show 2*(2*q+1)+1 = 4*q+3 by omega]

end OMA.R_oeis_a059455_R1
