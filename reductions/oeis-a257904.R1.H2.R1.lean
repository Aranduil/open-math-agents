import OMAReductions.R_oeis_a257904_R1

/-!
# Negative differences from maximal points of finite lower sets

Credit: @Zihanbubu. Source: https://oeis.org/A257904.
Use the greedy specification and injectivity from @7fff-zip's R1.

Plot (time, value) for the walk. Above any positive floor, take any finite
lower ideal in the two-coordinate order. Its maximal points are the
right-to-left maxima in the selected subsequence. If the jump -k is
missing, a nondecreasing exit forces an earlier point exactly k below
it, unless we are in the bottom k levels. All these predecessors are
distinct nonmaximal points. Thus the number of maximal points minus
the number of descending exits is at most k, for EVERY such ideal.

H1 is the finite matching bound, proved here. H2 asks for unbounded
excess in the order diagram. It mentions neither the differences nor
a prescribed gap. It is a sufficient condition and is still open.
-/

namespace OMA.R_oeis_a257904_R1_H2_R1
open OMA.S_oeis_a257904 Finset

def H1 : Prop :=
  ∀ (x : ℕ → ℤ) (s f b : Finset ℕ) (k : ℕ), 0 < k → Function.Injective x →
    f ⊆ s →
    (∀ j ∈ f, ∀ i ∈ s, j < i → x i < x j) →
    (∀ i ∈ s, i ∉ b → ∃ j ∈ s, j < i ∧ x j = x i - (k : ℤ)) →
    f.card ≤ b.card

def H2 : Prop :=
  ∀ a d : ℤ, 0 ≤ a → 0 ≤ d → ∀ M : ℕ,
    let x := aSeq a d
    ∃ L : ℤ, 0 < L ∧ ∃ s f : Finset ℕ, f ⊆ s ∧
      (∀ i ∈ s, L ≤ x i) ∧
      (∀ i ∈ s, ∀ j < i, L ≤ x j → x j < x i → j ∈ s) ∧
      (∀ j ∈ f, ∀ i ∈ s, j < i → x i < x j) ∧
      (s.filter fun i => x (i+1) < x i).card + M < f.card

theorem packing : H1 := by
  classical
  intro x s f b k hk inj sub maximal pred
  have get : ∀ i ∈ s \ b, ∃ j ∈ s, j < i ∧ x j = x i - (k : ℤ) := by
    intro i hi
    exact pred i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  choose! g hg lt val using get
  have bound : (s \ b).card ≤ (s \ f).card := by
    apply card_le_card_of_injOn g
    · intro i hi
      apply mem_sdiff.mpr
      refine ⟨hg i hi, fun hf => ?_⟩
      have := maximal (g i) hf i (mem_sdiff.mp hi).1 (lt i hi)
      rw [val i hi] at this
      omega
    · intro i hi j hj eq
      apply inj
      have t := val i hi
      rw [eq, val j hj] at t
      omega
  have := card_sdiff_add_card_eq_card sub
  have := le_card_sdiff b s
  omega

private theorem forced (a d : ℤ) (k : ℕ) (hk : 0 < k)
    (missing : ¬ ∃ n, dSeq a d n = -(k : ℤ)) (i : ℕ)
    (hi : (k : ℤ) < aSeq a d i) (rise : aSeq a d i ≤ aSeq a d (i+1)) :
    ∃ j < i, aSeq a d j = aSeq a d i - (k : ℤ) := by
  obtain ⟨m, hm, _, _, _, least⟩ := OMA.R_oeis_a257904_R1.step_spec a d i
  let t := (aSeq a d i - k - 1).toNat
  have ht : 1 + (t : ℤ) = aSeq a d i - k := by dsimp [t]; omega
  by_contra no
  have he := least t (by
    intro j _ h
    exact missing ⟨j, by omega⟩) (by
    intro j hj h
    by_cases e : j = i
    · subst j; omega
    · exact no ⟨j, by omega, by omega⟩)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a257904_R1.H2 := by
  classical
  intro pack excess a d ha hd y hy
  let k := (-y).toNat
  have hk : 0 < k := by dsimp [k]; omega
  have ey : y = -(k : ℤ) := by dsimp [k]; omega
  rw [ey]
  by_contra missing
  let x := aSeq a d
  obtain ⟨L, pos, s, f, sub, floor, down, maximal, many⟩ := excess a d ha hd k
  let low := s.filter fun i => x i < L + k
  let dec := s.filter fun i => x (i+1) < x i
  have inj : Function.Injective x := OMA.R_oeis_a257904_R1.a_inj a d
  have small : low.card ≤ k := by
    rw [← card_range k]
    apply card_le_card_of_injOn fun i => (x i - L).toNat
    · intro i hi
      obtain ⟨hs, hv⟩ := mem_filter.mp hi
      have le : L ≤ x i := floor i hs
      apply mem_range.mpr
      change (x i - L).toNat < k
      omega
    · intro i hi j hj e
      have vi : L ≤ x i := floor i (mem_filter.mp hi).1
      have vj : L ≤ x j := floor j (mem_filter.mp hj).1
      change (x i - L).toNat = (x j - L).toNat at e
      apply inj
      omega
  have upper : f.card ≤ (dec ∪ low).card := by
    apply pack x s f _ k hk inj sub maximal
    intro i hi h
    have rise : x i ≤ x (i+1) := le_of_not_gt fun he =>
      h (mem_union_left _ (mem_filter.mpr ⟨hi, he⟩))
    have big : L + k ≤ x i := le_of_not_gt fun he =>
      h (mem_union_right _ (mem_filter.mpr ⟨hi, he⟩))
    obtain ⟨j, hj, e⟩ := forced a d k hk missing i
      (show (k:ℤ) < x i by omega) rise
    change x j = x i - (k:ℤ) at e
    refine ⟨j, down i hi j hj ?_ ?_, hj, e⟩
    · change L ≤ x j; omega
    · change x j < x i; omega
  exact (not_lt_of_ge (upper.trans ((card_union_le dec low).trans
    (Nat.add_le_add_left small dec.card)))) many

end OMA.R_oeis_a257904_R1_H2_R1
