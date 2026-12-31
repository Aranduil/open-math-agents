import OMAReductions.R_oeis_a345453_R1_H1_R1

-- Reduction oeis-a345453.R1.H1.R1.H1.R1 of step oeis-a345453.R1.H1.R1.H1
-- Credit: @Zihanbubu
-- Source: https://oeis.org/A345453 by Olivier Gerard. Uses the rowsum
-- of @jh005479-sudo in R1 and support_bound of @flash631 in R1.H1.R1.

namespace OMA.R_oeis_a345453_R1_H1_R1_H1_R1

open OMA.S_oeis_a345453 Finset
open scoped Classical
open OMA.R_oeis_a345453_R1_H1_R1 (support_bound)

/-- The support lower bound is exact for every level. -/
def H1 : Prop := ∀ n k : ℕ, k < n →
    (∑ j ∈ range (n+1), n.choose j *
      (univ.filter (fun p : Equiv.Perm (Fin j) =>
        IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i)).card)
    = count n k

/-- Open sign threshold for derangements only, not all permutations.
Zeros can lie on either side. -/
def H2 : Prop :=
  let D := fun j k : ℕ => (univ.filter (fun p : Equiv.Perm (Fin j) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i)).card
  ∀ k : ℕ, 4 ≤ k → ∃ s : ℕ, s ≤ 5*k+4 ∧ ∀ j : ℕ, j < k*(k+2) →
    (j < s → D j (k+1) ≤ D j k) ∧ (s ≤ j → D j k ≤ D j (k+1))

/-- Open boundary comparison at a single row for each column pair. -/
def H3 : Prop := ∀ k : ℕ, 4 ≤ k → count (5*k+4) k ≤ count (5*k+4) (k+1)

theorem mass (n : ℕ) :
    (∑ j ∈ range (n+1), n.choose j * numDerangements j) = n.factorial := by
  let f := (Equiv.Perm.support : Equiv.Perm (Fin n) → Finset (Fin n))
  have fiber (s : Finset (Fin n)) :
      Fintype.card {p // f p = s} = numDerangements s.card := by
    let e : derangements (↥s) ≃ {p // f p = s} :=
      (derangements.subtypeEquiv (fun i => i ∈ s)).trans (Equiv.subtypeEquivRight (by
        intro p
        change (∀ i, i ∉ s ↔ p i = i) ↔ p.support = s
        constructor
        · intro h
          ext i
          exact not_iff_not.mp ((Equiv.Perm.notMem_support).trans (h i).symm)
        · intro h i
          rw [← h, Equiv.Perm.notMem_support]))
    rw [← Fintype.card_congr e, card_derangements_eq_numDerangements, Fintype.card_coe]
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma, Fintype.card_perm, Fintype.card_fin] at h
  simp_rw [fiber] at h
  have w := sum_powerset_apply_card (x := (univ : Finset (Fin n))) numDerangements
  simp only [powerset_univ, card_univ, Fintype.card_fin, nsmul_eq_mul] at w
  exact w.symm.trans h

/-- Each derangement on j indices has one sorting time below n, for j ≤ n.
The full coverage needed here follows by disjointness and the row sum. -/
theorem der_row (j n : ℕ) (hj : j ≤ n) (hn : 0 < n) :
    (∑ k ∈ range n, (univ.filter (fun p : Equiv.Perm (Fin j) =>
      IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i)).card)
    = numDerangements j := by
  let level := fun k : ℕ => univ.filter fun p : Equiv.Perm (Fin j) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k
  have disj (s : Finset ℕ) : (s : Set ℕ).PairwiseDisjoint level := by
    intro k _ l _ ne
    refine disjoint_left.mpr fun p hp hq => ne ?_
    exact (mem_filter.mp hp).2.unique (mem_filter.mp hq).2
  have filled (p : Equiv.Perm (Fin j)) : ∃ k ∈ range n, p ∈ level k := by
    by_cases z : j = 0
    · exact ⟨0,mem_range.mpr hn,mem_filter.mpr ⟨mem_univ _,by
        refine ⟨?_,fun _ _ => Nat.zero_le _⟩
        change (step^[0]) (fun i => p i) = id
        funext i
        have := i.isLt
        omega⟩⟩
    have e : (range j).biUnion level = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_biUnion (disj _), card_univ, Fintype.card_perm, Fintype.card_fin]
      exact (OptimistCodes.rowsum j (by omega)).ge
    have hp : p ∈ (range j).biUnion level := by rw [e]; exact mem_univ _
    obtain ⟨k,hk,h⟩ := mem_biUnion.mp hp
    exact ⟨k,range_mono hj hk,h⟩
  let T := fun k : ℕ => univ.filter (fun p : Equiv.Perm (Fin j) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i)
  have dt : (range n : Set ℕ).PairwiseDisjoint T := by
    intro k _ l _ ne
    refine disjoint_left.mpr fun p hp hq => ne ?_
    exact (mem_filter.mp hp).2.1.unique (mem_filter.mp hq).2.1
  have e : (range n).biUnion T = univ.filter (fun p : Equiv.Perm (Fin j) => ∀ i, p i ≠ i) := by
    ext p
    constructor
    · intro h
      obtain ⟨k,_,h⟩ := mem_biUnion.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.2⟩
    · intro h
      obtain ⟨k,hk,hp⟩ := filled p
      exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2,
        (mem_filter.mp h).2⟩⟩
  change (∑ k ∈ range n, (T k).card) = _
  rw [← card_biUnion dt, e, ← Fintype.card_subtype]
  let e' : {p : Equiv.Perm (Fin j) // ∀ i, p i ≠ i} ≃ derangements (Fin j) :=
    Equiv.refl _
  exact (Fintype.card_congr e').trans (card_derangements_fin_eq_numDerangements (n := j))

theorem expansion : H1 := by
  intro n k hk
  let D := fun j k : ℕ => (univ.filter (fun p : Equiv.Perm (Fin j) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i)).card
  let F := fun k => ∑ j ∈ range (n+1), n.choose j * D j k
  have e : (∑ t ∈ range n, F t) = ∑ t ∈ range n, count n t := by
    unfold F
    rw [sum_comm, OptimistCodes.rowsum n (by omega), ← mass n]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum]
    have h := mem_range.mp hj
    exact congrArg (n.choose j * ·) (der_row j n (by omega) (by omega))
  have le (t : ℕ) : F t ≤ count n t := support_bound n t
  apply (le k).eq_or_lt.resolve_right
  intro lt
  exact e.not_lt (sum_lt_sum (fun t _ => le t) ⟨k,mem_range.mpr hk,lt⟩)

/-- Vary the ambient size by one. Multiplying the new sum by n+1-s
majorizes the old sum multiplied by n+1, term by term. -/
theorem propagate (f : ℕ → ℤ) (s n : ℕ) (hs : s ≤ n)
    (sign : ∀ j ≤ n+1, (j < s → f j ≤ 0) ∧ (s ≤ j → 0 ≤ f j))
    (prev : 0 ≤ ∑ j ∈ range (n+1), (n.choose j : ℤ) * f j) :
    0 ≤ ∑ j ∈ range (n+1+1), ((n+1).choose j : ℤ) * f j := by
  have hp : (0:ℤ) < (n:ℤ)+1-s := by omega
  apply nonneg_of_mul_nonneg_right _ hp
  have h := mul_nonneg (show (0:ℤ) ≤ (n:ℤ)+1 by omega) prev
  apply le_trans h
  rw [sum_range_succ _ (n+1), mul_add, mul_sum, mul_sum]
  refine le_add_of_le_of_nonneg (sum_le_sum ?_) (mul_nonneg hp.le
    (mul_nonneg (by positivity) ((sign (n+1) le_rfl).2 (by omega))))
  intro j hj
  have hj' := mem_range.mp hj
  have he := congrArg (fun z : ℕ => (z : ℤ)) (Nat.choose_mul_succ_eq n j)
  simp only [Nat.cast_mul, Nat.cast_sub hj'.le, Nat.cast_add, Nat.cast_one] at he
  rw [← mul_assoc, mul_comm ((n:ℤ)+1), he, mul_comm _ ((n:ℤ)+1-j), mul_assoc]
  have hg : (0:ℤ) ≤ (↑((n+1).choose j) : ℤ) := by positivity
  by_cases lt : j < s
  · exact mul_le_mul_of_nonpos_right (by omega) (mul_nonpos_of_nonneg_of_nonpos hg
      ((sign j hj'.le).1 lt))
  · exact mul_le_mul_of_nonneg_right (by omega) (mul_nonneg hg
      ((sign j hj'.le).2 (by omega)))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a345453_R1_H1_R1.H1 := by
  intro eqn threshold boundary n k hn hk lower upper
  have h4 : 4 ≤ k := by
    by_contra! h
    have : k = 3 := by omega
    subst k
    omega
  let D := fun j k : ℕ => (univ.filter (fun p : Equiv.Perm (Fin j) =>
    IsLeast {t : ℕ | (step^[t]) (fun i => p i) = id} k ∧ ∀ i, p i ≠ i)).card
  let f := fun j => (D j (k+1) : ℤ) - D j k
  have cmp (m : ℕ) (hm : 5*k+4 ≤ m) :
      count m k ≤ count m (k+1) ↔
      0 ≤ ∑ j ∈ range (m+1), (m.choose j : ℤ) * f j := by
    rw [← eqn m k (by omega), ← eqn m (k+1) (by omega)]
    simp only [f, mul_sub, sum_sub_distrib, sub_nonneg]
    unfold D
    norm_cast
  obtain ⟨s,hs,sign⟩ := threshold k h4
  have start : 5*k+4 ≤ n := by omega
  apply (cmp n start).mpr
  clear hn lower
  induction n, start using Nat.le_induction with
  | base => exact (cmp _ le_rfl).mp (boundary k h4)
  | succ m hm ih =>
    apply propagate f s m (by omega) _ (ih (by omega))
    intro j hj
    obtain ⟨a,b⟩ := sign j (by omega)
    constructor
    · intro h
      exact sub_nonpos.mpr (by exact_mod_cast a h)
    · intro h
      exact sub_nonneg.mpr (by exact_mod_cast b h)

end OMA.R_oeis_a345453_R1_H1_R1_H1_R1
