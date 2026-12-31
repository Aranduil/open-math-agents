import OMAReductions.R_valiant_rigid_matrices_R1
import Mathlib

open Finset

namespace OMA.P_valiant_rigid_matrices_R1_H1

lemma regularize (N k : ℕ) (D : Fin N → Fin N → ℕ)
    (hr : ∀ i, ∑ j, D i j ≤ k) (hc : ∀ j, ∑ i, D i j ≤ k) :
    ∃ A : Fin N → Fin N → ℕ, (∀ i j, D i j ≤ A i j) ∧
      (∀ i, ∑ j, A i j = k) ∧ (∀ j, ∑ i, A i j = k) := by
  induction hn : N * k - ∑ i, ∑ j, D i j using Nat.strong_induction_on generalizing D with
  | h n ih =>
    have bound : (∑ i, ∑ j, D i j) ≤ N * k := by
      simpa using sum_le_sum (s := univ) (fun i _ => hr i)
    by_cases he : (∑ i, ∑ j, D i j) = N * k
    · refine ⟨D, fun i j => le_rfl, ?_, ?_⟩
      · intro i
        by_contra hi
        have hlt := sum_lt_sum (s := univ) (fun r _ => hr r)
          ⟨i, mem_univ i, lt_of_le_of_ne (hr i) hi⟩
        simp [he] at hlt
      · intro j
        by_contra hj
        have hlt := sum_lt_sum (s := univ) (fun c _ => hc c)
          ⟨j, mem_univ j, lt_of_le_of_ne (hc j) hj⟩
        rw [sum_comm] at he
        simp [he] at hlt
    have er : ∃ i, (∑ j, D i j) < k := by
      by_contra! h
      exact he (le_antisymm bound (by simpa using sum_le_sum (s := univ) (fun i _ => h i)))
    have ec : ∃ j, (∑ i, D i j) < k := by
      by_contra! h
      apply he
      apply le_antisymm bound
      rw [sum_comm]
      simpa using sum_le_sum (s := univ) (fun j _ => h j)
    obtain ⟨r, hrow⟩ := er
    obtain ⟨c, hcol⟩ := ec
    let B := fun i j => D i j + if i = r then (if j = c then 1 else 0) else 0
    have br (i) : ∑ j, B i j = (∑ j, D i j) + if i = r then 1 else 0 := by
      by_cases hi : i = r <;> simp [B, hi, sum_add_distrib]
    have bc (j) : ∑ i, B i j = (∑ i, D i j) + if j = c then 1 else 0 := by
      simp [B, sum_add_distrib]
    have hr' (i) : ∑ j, B i j ≤ k := by
      rw [br]
      split
      · subst i; omega
      · simpa using hr i
    have hc' (j) : ∑ i, B i j ≤ k := by
      rw [bc]
      split
      · subst j; omega
      · simpa using hc j
    have ht : (∑ i, ∑ j, B i j) = (∑ i, ∑ j, D i j) + 1 := by
      simp_rw [br]
      simp [sum_add_distrib]
    obtain ⟨A, hA, hAr, hAc⟩ := ih (N * k - ∑ i, ∑ j, B i j) (by omega) B hr' hc' rfl
    exact ⟨A, fun i j => (Nat.le_add_right _ _).trans (hA i j), hAr, hAc⟩

lemma matching (N k : ℕ) (A : Fin N → Fin N → ℕ)
    (hr : ∀ i, ∑ j, A i j = k + 1) (hc : ∀ j, ∑ i, A i j = k + 1) :
    ∃ e : Equiv.Perm (Fin N), ∀ i, A i (e i) ≠ 0 := by
  let t : Fin N → Finset (Fin N) := fun i => univ.filter (fun j => A i j ≠ 0)
  have hall (s : Finset (Fin N)) : s.card ≤ (s.biUnion t).card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    calc
      s.card * (k + 1) = ∑ i ∈ s, ∑ j, A i j := by simp [hr]
      _ = ∑ i ∈ s, ∑ j ∈ s.biUnion t, A i j := by
        apply sum_congr rfl
        intro i hi
        symm
        apply sum_subset (subset_univ _)
        intro j _ hj
        by_contra h
        exact hj (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
      _ = ∑ j ∈ s.biUnion t, ∑ i ∈ s, A i j := sum_comm
      _ ≤ ∑ j ∈ s.biUnion t, ∑ i, A i j := by
        apply sum_le_sum
        intro j _
        exact sum_le_sum_of_subset (subset_univ _)
      _ = (s.biUnion t).card * (k + 1) := by simp [hc]
  obtain ⟨f, hf, ht⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  intro i
  exact (mem_filter.mp (ht i)).2

lemma decompose (N k : ℕ) (A : Fin N → Fin N → ℕ)
    (hr : ∀ i, ∑ j, A i j = k) (hc : ∀ j, ∑ i, A i j = k) :
    ∃ σ : Fin k → Equiv.Perm (Fin N), ∀ i j, A i j ≠ 0 → ∃ t, σ t i = j := by
  induction k generalizing A with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    intro i j hij
    have h : A i j ≤ ∑ l, A i l := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [hr] at h
    exact (hij (Nat.eq_zero_of_le_zero h)).elim
  | succ k ih =>
    obtain ⟨e, he⟩ := matching N k A hr hc
    let B := fun i j => A i j - if e i = j then 1 else 0
    have hB (i j) : B i j + (if e i = j then 1 else 0) = A i j := by
      unfold B
      apply Nat.sub_add_cancel
      split
      · next h => rw [← h]; exact Nat.one_le_iff_ne_zero.mpr (he i)
      · exact Nat.zero_le _
    have br (i) : ∑ j, B i j = k := by
      have hh : (∑ j, (B i j + if e i = j then 1 else 0)) = ∑ j, A i j := by
        exact sum_congr rfl (fun j _ => hB i j)
      rw [sum_add_distrib, hr i] at hh
      simpa using hh
    have bc (j) : ∑ i, B i j = k := by
      have hh : (∑ i, (B i j + if e i = j then 1 else 0)) = ∑ i, A i j := by
        exact sum_congr rfl (fun i _ => hB i j)
      rw [sum_add_distrib, hc j] at hh
      simpa [Equiv.apply_eq_iff_eq_symm_apply] using hh
    obtain ⟨σ, hσ⟩ := ih B br bc
    refine ⟨Fin.cons e σ, ?_⟩
    intro i j hij
    by_cases h : e i = j
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨t, ht⟩ := hσ i j (by simpa [B, h] using hij)
      exact ⟨t.succ, by simpa using ht⟩

end OMA.P_valiant_rigid_matrices_R1_H1

open OMA.P_valiant_rigid_matrices_R1_H1 in
theorem OMA.solution : OMA.R_valiant_rigid_matrices_R1.H1 := by
  unfold OMA.R_valiant_rigid_matrices_R1.H1
  intro N k D hr hc
  obtain ⟨A, hA, hAr, hAc⟩ := regularize N k D hr hc
  obtain ⟨σ, hσ⟩ := decompose N k A hAr hAc
  refine ⟨σ, ?_⟩
  intro i j hij
  apply hσ i j
  have h := hA i j
  omega