import OMAReductions.R_oeis_a354717_R1_H1_R2

/-!
# A354717: value loss and interval covers

Credit: @Zihanbubu. Source: https://oeis.org/A354717.
Use the nonzero residues modulo four as the stream, as in PR #301262.
Two separate statistics suffice. At length 120m, count the overshoots
and the isolated positions occupied by a multiple of 2 or 3. Independently
of any size cutoff, cover the stream terms divisible by 2 or 3 by intervals
monochromatic for divisibility by one of these primes. The intervals may
overlap. In particular a multiple of six can serve either colour.

H1 (proved) bounds the cost of ignoring the two rough residue classes.
H2 concerns leakage of values. H3 concerns the segmentation of a word
over four symbols and can be tested without knowing the sizes of the terms.
Both H2 and H3 are open here. At most one link is lost per interval.
-/

namespace OMA.R_oeis_a354717_R1_H1_R2_H2_R1
open Finset OMA.S_oeis_a354717

def H1 : Prop :=
  ∀ a : ℕ → ℕ, Function.Injective a → ∀ m : ℕ,
    ((range (120*m)).filter fun i =>
      a i ≤ 120*m ∧ ¬ 2 ∣ a i ∧ ¬ 3 ∣ a i).card ≤ 40*m

def H2 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∀ B : ℕ, ∃ m ≥ B,
    ((range (120*m)).filter fun j => 120*m < a j).card +
    ((range (120*m)).filter fun j => j%4 = 0 ∧ (2 ∣ a j ∨ 3 ∣ a j)).card ≤ 2*m

def H3 : Prop :=
  ∀ a : ℕ → ℕ, LexLeast a → ∃ B : ℕ, ∀ m ≥ B,
    ∃ C : Finset (ℕ × ℕ), C.card ≤ 15*m ∧
      (∀ j : ℕ, 4 ≤ j → j < 120*m → j%4 ≠ 0 → (2 ∣ a j ∨ 3 ∣ a j) →
        ∃ z ∈ C, z.1 ≤ j ∧ j ≤ z.2) ∧
      ∀ z ∈ C, z.1%4 ≠ 0 ∧ ∃ p : ℕ, (p = 2 ∨ p = 3) ∧
        ∀ t : ℕ, z.1 ≤ t → t ≤ z.2 → t%4 ≠ 0 → p ∣ a t

private lemma residues (v : ℕ) (h : ¬ 2 ∣ v) (g : ¬ 3 ∣ v) :
    v = 6*(v/6)+1 ∨ v = 6*(v/6)+5 := by
  have e : v%6 < 6 := Nat.mod_lt _ (by decide)
  have s := Nat.mod_add_div v 6
  interval_cases w : v % 6 <;> omega

theorem rough : H1 := by
  intro a inj m
  rw [← card_range (40*m)]
  apply card_le_card_of_injOn fun i => 2*(a i/6) + a i%6/4
  · intro i hi
    obtain ⟨_, hv, he, ht⟩ := mem_filter.mp hi
    apply mem_range.mpr
    change 2*(a i/6) + a i%6/4 < 40*m
    have := residues (a i) he ht
    omega
  · intro i hi j hj eq
    obtain ⟨_, _, hi2, hi3⟩ := mem_filter.mp hi
    obtain ⟨_, _, hj2, hj3⟩ := mem_filter.mp hj
    change 2*(a i/6) + a i%6/4 = 2*(a j/6) + a j%6/4 at eq
    have vi := residues (a i) hi2 hi3
    have vj := residues (a j) hj2 hj3
    apply inj
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a354717_R1_H1_R2.H2 := by
  classical
  intro roughBound loss cover a ha D
  obtain ⟨B, blocks⟩ := cover a ha
  obtain ⟨m, hm, budget⟩ := loss a ha (B+D+3)
  obtain ⟨C, hc, covers, mono⟩ := blocks m (by omega)
  let N := 120*m
  let U := range N
  let A := U.filter fun j => N < a j
  let I := U.filter fun j => j%4 = 0 ∧ (2 ∣ a j ∨ 3 ∣ a j)
  let Q := U.filter fun j => a j ≤ N ∧ ¬ 2 ∣ a j ∧ ¬ 3 ∣ a j
  let L := C.image Prod.fst
  let bad := ((A ∪ I) ∪ Q) ∪ (L ∪ range 4)
  have hb : bad.card ≤ 57*m+4 := by
    have hq : Q.card ≤ 40*m := roughBound a ha.1.1 m
    have hl : L.card ≤ C.card := card_image_le
    change A.card + I.card ≤ 2*m at budget
    unfold bad
    have := card_union_le A I
    have := card_union_le (A ∪ I) Q
    have := card_union_le L (range 4)
    have := card_union_le ((A ∪ I) ∪ Q) (L ∪ range 4)
    have := card_range 4
    omega
  refine ⟨N, U \ bad, ?_, ?_⟩
  · have k := le_card_sdiff bad U
    have hu : U.card = 120*m := card_range _
    dsimp only [N]
    omega
  intro j hj
  obtain ⟨hu, no⟩ := mem_sdiff.mp hj
  have hlt : j < N := mem_range.mp hu
  simp only [bad, mem_union, mem_range, not_or] at no
  have hval : a j ≤ N := le_of_not_gt fun e => no.1.1.1 (mem_filter.mpr ⟨hu,e⟩)
  have hfac : 2 ∣ a j ∨ 3 ∣ a j := by
    by_contra! hn
    exact no.1.2 (mem_filter.mpr ⟨hu,hval,hn⟩)
  have hmod : j%4 ≠ 0 := fun e => no.1.1.2 (mem_filter.mpr ⟨hu,e,hfac⟩)
  have h4 : 4 ≤ j := le_of_not_gt no.2.2
  obtain ⟨z, hz, lo, up⟩ := covers j h4 hlt hmod hfac
  have lt : z.1 < j := lt_of_le_of_ne lo fun e =>
    no.2.1 (mem_image.mpr ⟨z,hz,e⟩)
  obtain ⟨hstart,p,hp,div⟩ := mono z hz
  let i := if j%4 = 1 then j-2 else j-1
  have left : p ∣ a i := by
    apply div
    all_goals unfold i; split <;> omega
  have right := div j lo up hmod
  refine ⟨h4,hlt,hmod,hval,?_⟩
  rcases hp with rfl | rfl
  · exact Or.inl ⟨left,right⟩
  · exact Or.inr ⟨left,right⟩

end OMA.R_oeis_a354717_R1_H1_R2_H2_R1
