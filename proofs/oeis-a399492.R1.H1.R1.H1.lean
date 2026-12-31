import OMAReductions.R_oeis_a399492_R1_H1_R1

-- Step oeis-a399492.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a399492.R1.H1.R1
-- Credit: @Falcury
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/404205
-- H1 := ∀ i j : ℕ, i < j → a (i + 1) - a i = a (j + 1) - a j →     a (i + 2) - a (i + 1) < a (j + 2) - a (j + 1)

-- Source: https://oeis.org/A399492 (Paul Agyemang)
-- Credit: @masmt555 for the recurrence and strict-increase argument in R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/124713
-- Credit: @inho6019-star for the named lemmas through step, adapted from R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a399492.R2.H1.R1.H1.R1.H1.lean#L19-L84 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f6dd925d16d1a7d6e39d0c0ba2eb6a6df733616f/proofs/oeis-a399492.R2.H1.R1.H1.R1.H1.lean#L85-L97 (via LTS Wiki)
open Finset OMA.S_oeis_a399492
namespace EchoIncrement

lemma size_prefix (n : ℕ) : (termsThrough n).size=n+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · rfl
    · rfl
    · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

lemma old_value (n i : ℕ) (hi : i≤n) :
    (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
  cases n with
  | zero => have : i=0 := by omega
            subst i; rfl
  | succ n =>
    have in0 : i<(termsThrough (n+1)).size := by rw [size_prefix]; omega
    have in1 : i<(termsThrough (n+2)).size := by rw [size_prefix]; omega
    rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
    simp only [termsThrough,Array.getElem_push_lt in0]

lemma prefix_eq (n i : ℕ) (hi : i≤n) : (termsThrough n)[i]! = a i := by
  induction n with
  | zero =>
    obtain rfl : i=0 := by omega
    rfl
  | succ n ih =>
    by_cases lt : i≤n
    · exact (old_value n i lt).trans (ih lt)
    · obtain rfl : i=n+1 := by omega
      rfl

def gap (i : ℕ) : ℕ := a (i+1)-a i

def pairs (n D : ℕ) : Finset (ℕ×ℕ) :=
  ((range (n+1)) ×ˢ (range (n+1))).filter fun z => z.1<z.2 ∧ a z.2-a z.1=D

lemma next_eq (n : ℕ) : a (n+2)=a (n+1)+1+(pairs (n+1) (gap n)).card := by
  let A := termsThrough (n+1)
  let x := A[n+1]!
  let D := x-A[n]!
  let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1<z.2 ∧ A[z.2]!-A[z.1]! = D
  have heq : source=pairs (n+1) (gap n) := by
    ext z
    simp only [source,pairs,mem_filter,mem_product,mem_range]
    apply and_congr_right
    rintro ⟨h1,h2⟩
    simp only [A,x,D,gap,prefix_eq (n+1) _ (by omega : z.1≤n+1),
      prefix_eq (n+1) _ (by omega : z.2≤n+1),
      prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
  have hs : A.size=n+2 := size_prefix _
  change (A.push (x+1+source.card))[n+2]! = _
  have hn : n+2<(A.push (x+1+source.card)).size := by simp [hs]
  rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
  simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
  rfl

lemma step (n : ℕ) : gap (n+1)=1+(pairs (n+1) (gap n)).card := by
  simp only [gap,next_eq n]
  omega


end EchoIncrement

open EchoIncrement in
theorem OMA.solution : OMA.R_oeis_a399492_R1_H1_R1.H1 := by
  intro i j hij same
  change gap (i + 1) < gap (j + 1)
  change gap i = gap j at same
  rw [step i, step j, ← same]
  apply Nat.add_lt_add_left
  apply Finset.card_lt_card
  have subset : pairs (i + 1) (gap i) ⊆ pairs (j + 1) (gap i) :=
    filter_subset_filter _ (product_subset_product (range_mono (by omega)) (range_mono (by omega)))
  -- The later adjacent pair lies outside the earlier index square.
  apply (Finset.ssubset_iff_of_subset subset).mpr
  refine ⟨(j, j + 1), ?_, ?_⟩
  · exact mem_filter.mpr ⟨by simp, Nat.lt_succ_self j, same.symm⟩
  · simp [pairs]
    omega
