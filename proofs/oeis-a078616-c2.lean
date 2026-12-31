import OMAStatements.S_oeis_a078616_c2
import Mathlib

namespace OMA.OEISA078616C2

open OMA.S_oeis_a078616_c2

open OMA.S_oeis_a078616_c2

open Polynomial

theorem prod_expand (S : Finset ℕ) :
    ∏ j ∈ S, (1 - (X : ℤ[X]) ^ j)
      = ∑ u ∈ S.powerset, C ((-1 : ℤ) ^ u.card) * X ^ (∑ j ∈ u, j) := by
  have h : ∀ j ∈ S, (1 - (X : ℤ[X]) ^ j) = -(X : ℤ[X]) ^ j + 1 := by
    intro j _
    ring
  rw [Finset.prod_congr rfl h, Finset.prod_add]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_pow_eq_pow_sum, map_pow,
    map_neg, map_one]

theorem coeff_prod (S : Finset ℕ) (k : ℕ) :
    (∏ j ∈ S, (1 - (X : ℤ[X]) ^ j)).coeff k
      = ∑ u ∈ S.powerset, if ∑ j ∈ u, j = k then (-1 : ℤ) ^ u.card else 0 := by
  rw [prod_expand, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro u _
  rw [coeff_C_mul_X_pow]
  by_cases h : ∑ j ∈ u, j = k
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

theorem coeff_stable (k : ℕ) : ∀ N, k ≤ N →
    (∏ m ∈ Finset.range N, (1 - (X : ℤ[X]) ^ (m + 1))).coeff k = A010815 k := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [Finset.prod_range_succ, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow',
      if_neg (show ¬ N + 1 ≤ k by omega), sub_zero]
    exact ih

theorem telescope (R : ℤ[X]) :
    ∀ K, ∑ k ∈ Finset.range (K + 1), ((1 - X) * R).coeff k = R.coeff K := by
  intro K
  induction K with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, sub_mul, one_mul, coeff_sub,
      coeff_X_mul_zero, sub_zero]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, sub_mul, one_mul, coeff_sub, coeff_X_mul]
    ring

theorem a_eq (K : ℕ) :
    a K = (∏ j ∈ Finset.Ico 2 (K + 2), (1 - (X : ℤ[X]) ^ j)).coeff K := by
  have h1 : a K = ∑ k ∈ Finset.range (K + 1),
      (∏ m ∈ Finset.range (K + 1), (1 - (X : ℤ[X]) ^ (m + 1))).coeff k := by
    unfold a
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < K + 1 := Finset.mem_range.mp hk
    exact (coeff_stable k (K + 1) (by omega)).symm
  have h2 : ∏ m ∈ Finset.range (K + 1), (1 - (X : ℤ[X]) ^ (m + 1))
      = (1 - X) * ∏ m ∈ Finset.range K, (1 - (X : ℤ[X]) ^ (m + 1 + 1)) := by
    rw [Finset.prod_range_succ',
      mul_comm (∏ m ∈ Finset.range K, (1 - (X : ℤ[X]) ^ (m + 1 + 1))) _, zero_add, pow_one]
  have h3 : ∏ j ∈ Finset.Ico 2 (K + 2), (1 - (X : ℤ[X]) ^ j)
      = ∏ m ∈ Finset.range K, (1 - (X : ℤ[X]) ^ (m + 1 + 1)) := by
    rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    apply Finset.prod_congr rfl
    intro m _
    rw [show 2 + m = m + 1 + 1 by omega]
  rw [h1, h2, telescope, h3]

theorem parts_sum_toFinset {n : ℕ} (p : Nat.Partition n) (hp : p.parts.Nodup) :
    ∑ j ∈ p.parts.toFinset, j = n := by
  rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hp.dedup, Multiset.map_id']
  exact p.parts_sum

theorem bij (n : ℕ) (F : Finset ℕ → ℤ) :
    ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n => p.parts.Nodup), F p.parts.toFinset
      = ∑ t ∈ (Finset.Ico 1 (n + 1)).powerset.filter (fun t => ∑ j ∈ t, j = n), F t := by
  apply Finset.sum_bij (fun p _ => p.parts.toFinset)
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, parts_sum_toFinset p hp'⟩
    intro j hj
    have hj' := Multiset.mem_toFinset.mp hj
    have h1 := p.parts_pos hj'
    have h2 := Multiset.le_sum_of_mem hj'
    rw [p.parts_sum] at h2
    rw [Finset.mem_Ico]
    omega
  · intro p hp q hq h
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have h0 : p.parts.toFinset = q.parts.toFinset := h
    have h' := congrArg Finset.val h0
    rw [Multiset.toFinset_val, Multiset.toFinset_val, hp'.dedup, hq'.dedup] at h'
    exact Nat.Partition.ext h'
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_powerset] at ht
    refine ⟨⟨t.val, ?_, ?_⟩, ?_, ?_⟩
    · intro i hi
      have h := ht.1 (Finset.mem_def.mpr hi)
      rw [Finset.mem_Ico] at h
      omega
    · have h := ht.2
      rw [Finset.sum_eq_multiset_sum, Multiset.map_id'] at h
      exact h
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, t.nodup⟩
    · exact Finset.val_toFinset t
  · intro p _
    rfl

def Fs (t : Finset ℕ) : ℤ := if 1 ∈ t then -((-1 : ℤ) ^ t.card) else 0

theorem ones_eq (n : ℕ) :
    (onesOdd n : ℤ) - onesEven n
      = ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition n => p.parts.Nodup),
          Fs p.parts.toFinset := by
  unfold onesOdd onesEven
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hN : p.parts.Nodup
  · have hc : p.parts.toFinset.card = Multiset.card p.parts :=
      Multiset.toFinset_card_of_nodup hN
    rw [if_pos hN]
    by_cases h1 : 1 ∈ p.parts
    · have hcount : Multiset.count 1 p.parts = 1 := Multiset.count_eq_one_of_mem hN h1
      have hF : Fs p.parts.toFinset = -((-1 : ℤ) ^ Multiset.card p.parts) := by
        unfold Fs
        rw [if_pos (Multiset.mem_toFinset.mpr h1), hc]
      rw [hF, hcount]
      rcases Nat.even_or_odd (Multiset.card p.parts) with he | ho
      · rw [if_neg (show ¬ (p.parts.Nodup ∧ Odd (Multiset.card p.parts)) from
            fun h => (Nat.not_odd_iff_even.mpr he) h.2),
          if_pos (show p.parts.Nodup ∧ Even (Multiset.card p.parts) from ⟨hN, he⟩),
          he.neg_one_pow]
        first | done | norm_num
      · rw [if_pos (show p.parts.Nodup ∧ Odd (Multiset.card p.parts) from ⟨hN, ho⟩),
          if_neg (show ¬ (p.parts.Nodup ∧ Even (Multiset.card p.parts)) from
            fun h => (Nat.not_even_iff_odd.mpr ho) h.2),
          ho.neg_one_pow]
        first | done | norm_num
    · have hcount : Multiset.count 1 p.parts = 0 := Multiset.count_eq_zero_of_notMem h1
      have hF : Fs p.parts.toFinset = 0 := by
        unfold Fs
        rw [if_neg (fun h => h1 (Multiset.mem_toFinset.mp h))]
      rw [hF, hcount]
      simp
  · rw [if_neg hN,
      if_neg (show ¬ (p.parts.Nodup ∧ Odd (Multiset.card p.parts)) from fun h => hN h.1),
      if_neg (show ¬ (p.parts.Nodup ∧ Even (Multiset.card p.parts)) from fun h => hN h.1)]
    first | done | norm_num

theorem main' : 
    ∀ n : ℕ, 1 ≤ n → a (n - 1) = (onesOdd n : ℤ) - onesEven n
    := by
  intro n hn
  obtain ⟨K, rfl⟩ : ∃ K, n = K + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, ones_eq, bij (K + 1) Fs, a_eq K, coeff_prod]
  have hI : Finset.Ico 1 (K + 1 + 1) = insert 1 (Finset.Ico 2 (K + 2)) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have h1 : (1 : ℕ) ∉ Finset.Ico 2 (K + 2) := by
    intro h
    rw [Finset.mem_Ico] at h
    omega
  rw [hI, Finset.sum_filter, Finset.sum_powerset_insert h1]
  have z : ∑ u ∈ (Finset.Ico 2 (K + 2)).powerset,
      (if ∑ j ∈ u, j = K + 1 then Fs u else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    have hu1 : 1 ∉ u := fun h => h1 (Finset.mem_powerset.mp hu h)
    have hF : Fs u = 0 := by
      unfold Fs
      rw [if_neg hu1]
    rw [hF]
    exact ite_self 0
  rw [z, zero_add]
  apply Finset.sum_congr rfl
  intro u hu
  have hu1 : 1 ∉ u := fun h => h1 (Finset.mem_powerset.mp hu h)
  have hF : Fs (insert 1 u) = (-1 : ℤ) ^ u.card := by
    unfold Fs
    rw [if_pos (Finset.mem_insert_self 1 u), Finset.card_insert_of_notMem hu1, pow_succ]
    ring
  rw [Finset.sum_insert hu1, hF]
  by_cases h : ∑ j ∈ u, j = K
  · rw [if_pos h, if_pos (show 1 + ∑ j ∈ u, j = K + 1 by omega)]
  · rw [if_neg h, if_neg (show ¬ (1 + ∑ j ∈ u, j = K + 1) by omega)]

end OMA.OEISA078616C2

theorem OMA.solution : type_of% @OMA.S_oeis_a078616_c2.main := by
  exact OMA.OEISA078616C2.main'
