import OMAReductions.R_oeis_a399492_R1_H1_R1

-- Step oeis-a399492.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a399492.R1.H1.R1
-- Credit: @Falcury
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


/-- Every intervening occurrence contributes a distinct new adjacent pair.
Other new witnesses may span several gaps. -/
lemma increment {i j : ℕ} (h : i ≤ j) (same : gap i = gap j) :
    gap (i+1) + ((Ioc i j).filter fun r => gap r = gap j).card ≤ gap (j+1) := by
  let S := (Ioc i j).filter fun r => gap r = gap j
  let f := fun r : ℕ => (r,r+1)
  have old : pairs (i+1) (gap j) ⊆ pairs (j+1) (gap j) := by
    apply filter_subset_filter
    exact product_subset_product (range_mono (by omega)) (range_mono (by omega))
  have fresh : S.image f ⊆ pairs (j+1) (gap j) := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hz
    obtain ⟨hr, e⟩ := mem_filter.mp hr
    have := (mem_Ioc.mp hr).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp [f]; omega),
      mem_range.mpr (by dsimp [f]; omega)⟩, Nat.lt_succ_self r, e⟩
  have dis : Disjoint (pairs (i+1) (gap j)) (S.image f) := by
    refine disjoint_left.mpr ?_
    intro z hz he
    obtain ⟨r, hr, rfl⟩ := mem_image.mp he
    have hri := (mem_Ioc.mp (mem_filter.mp hr).1).1
    have hlt : r+1 < i+1+1 := mem_range.mp (mem_product.mp (mem_filter.mp hz).1).2
    omega
  have hc := card_le_card (union_subset old fresh)
  have hf : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  rw [card_union_of_disjoint dis, card_image_of_injective S hf] at hc
  change gap (i+1) + S.card ≤ gap (j+1)
  rw [step i, step j, same, add_assoc]
  exact Nat.add_le_add_left hc 1

end EchoIncrement

open EchoIncrement in
theorem OMA.solution : OMA.R_oeis_a399492_R1_H1_R1.H1 := by
  intro i j h e
  have p : 0 < ((Ioc i j).filter fun r => gap r = gap j).card :=
    card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Ioc.mpr ⟨h, le_rfl⟩, rfl⟩⟩
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right p) (increment h.le e)
