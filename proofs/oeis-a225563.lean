import OMAStatements.S_oeis_a225563
import Mathlib

open Finset Nat OMA.S_oeis_a225563

private def Tn (n N : ℕ) : Finset ℕ := (range N).image fun i => totient^[i] n

private lemma tsub (n N : ℕ) : Tn n (N + 1) ⊆ insert n (Tn (totient n) N) := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  rcases i with _ | j
  · simp
  · exact mem_insert_of_mem (mem_image.mpr ⟨j, mem_range.mpr (by have := mem_range.mp hi; omega), by rw [Function.iterate_succ_apply]⟩)

private lemma ins_le (n : ℕ) (s : Finset ℕ) : ∑ x ∈ insert n s, x ≤ n + ∑ x ∈ s, x := by
  by_cases h : n ∈ s
  · rw [insert_eq_of_mem h]; omega
  · rw [sum_insert h]

private lemma bnd : ∀ n, 1 ≤ n → (n = 1 ∨ 2 ∣ n) → ∀ N, ∑ x ∈ Tn n N, x ≤ 2 * n := fun n => by
  have htot : ∀ m, 2 * totient (2 * m) ≤ 2 * m := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
      by_cases h2 : 2 ∣ m
      · obtain ⟨k, rfl⟩ := h2
        have := ih k (by omega); have := totient_le (2 * k)
        rw [totient_mul_of_prime_of_dvd prime_two (by simp)]; omega
      · rw [totient_mul ((Nat.Prime.coprime_iff_not_dvd prime_two).2 h2)]; have := totient_le m; simp [totient_two]; omega
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hev N
    rcases N with _ | N; · simp [Tn]
    rcases hev with rfl | ⟨m, rfl⟩
    · have : Tn 1 (N + 1) ⊆ {1} := fun x hx => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx; simp [Function.iterate_fixed (by simp : totient 1 = 1) i]
      exact (sum_le_sum_of_subset this).trans (by simp)
    · have hev' : totient (2 * m) = 1 ∨ 2 ∣ totient (2 * m) := by
        by_cases h : 2 < 2 * m
        · exact Or.inr (totient_even h).two_dvd
        · left
          obtain rfl : m = 1 := by omega
          simp
      have := htot m; have := ih _ (totient_lt _ (by omega)) (totient_pos.2 (by omega)) hev' N
      have := (sum_le_sum_of_subset (tsub (2 * m) N)).trans (ins_le _ _); omega

theorem OMA.solution : type_of% @OMA.S_oeis_a225563.main := by
  intro m hm k _ hk3 ⟨c, hc⟩
  have hb : ∑ x ∈ trajectory m, x < 3 * m := by
    show ∑ x ∈ Tn m (m + 1), x < 3 * m
    by_cases hev : m = 1 ∨ 2 ∣ m
    · have := bnd m hm hev (m + 1); omega
    · have hm2 : 2 < m := by by_contra h; interval_cases m <;> simp_all
      have := bnd _ (totient_pos.2 (by omega)) (Or.inr (totient_even hm2).two_dvd) m
      have := totient_lt m (by omega)
      have := (sum_le_sum_of_subset (tsub m m)).trans (ins_le _ _); omega
  set S := ∑ x ∈ (trajectory m).filter (fun x => c x = c m), x
  have hSm : m ≤ S := single_le_sum (f := fun x => x) (fun _ _ => zero_le _)
    (mem_filter.mpr ⟨mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩, rfl⟩)
  have htot : ∑ x ∈ trajectory m, x = ∑ j : Fin k, ∑ x ∈ (trajectory m).filter (fun x => c x = j), x := by
    rw [sum_fiberwise_of_maps_to (g := c) (s := trajectory m) (t := univ) (fun _ _ => mem_univ _)]
  rw [htot, sum_congr rfl fun j _ => hc j (c m)] at hb
  simp only [sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hb
  change k * S < 3 * m at hb; nlinarith
