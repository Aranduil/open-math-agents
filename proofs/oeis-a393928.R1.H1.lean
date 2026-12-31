import OMAReductions.R_oeis_a393928_R1
import Mathlib

-- Credit: @jmillertasirio
/- The starting primes come from the table in the reduction. Count primes
   only in the short window from q, leaving the global index symbolic. -/

private theorem window (p q w : ℕ) (L : List ℕ) (hq : q.Prime)
    (he : ∀ t < w, (q + t).Prime ↔ t ∈ L)
    (cert : let s := (Finset.range w).filter (fun t => t ∈ L)
            s.card = p - 1 ∧ s.image (fun t => (q + t) % p) = Finset.Icc 1 (p - 1)) :
    ∃ q : ℕ, q.Prime ∧ ∃ k : ℕ, Nat.nth Nat.Prime k = q ∧
      (Finset.range (p - 1)).image (fun i => Nat.nth Nat.Prime (k + i) % p) =
        Finset.Icc 1 (p - 1) := by
  have hw : ((Finset.range w).filter fun t => t ∈ L) =
      (Finset.range w).filter fun t => (q + t).Prime := by
    apply Finset.filter_congr
    intro t ht
    exact (he t (Finset.mem_range.mp ht)).symm
  dsimp only at cert
  rw [hw] at cert
  obtain ⟨hc, hs⟩ := cert
  rw [← Nat.count_eq_card_filter_range (fun t => (q + t).Prime)] at hc
  refine ⟨q, hq, Nat.count Nat.Prime q, Nat.nth_count hq, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [← hs] at hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨htw, hp⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_image.mpr ⟨Nat.count (fun t => (q + t).Prime) t, ?_, ?_⟩
    · rw [Finset.mem_range, ← hc]
      exact Nat.count_strict_mono hp (Finset.mem_range.mp htw)
    · rw [← Nat.count_add, Nat.nth_count hp]
  · exact Finset.card_image_le.trans (by simp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 24000000 in
theorem OMA.solution : OMA.R_oeis_a393928_R1.H1 := by
  intro p hp hle
  have h := hp.two_le
  interval_cases p <;> first | exfalso; revert hp; decide | skip
  · exact window 2 3 1
      [0] (by norm_num)
      (by intro t ht; interval_cases t <;> norm_num) (by decide +kernel)
  · exact window 3 5 3
      [0, 2] (by norm_num)
      (by intro t ht; interval_cases t <;> norm_num) (by decide +kernel)
  · exact window 5 11 9
      [0, 2, 6, 8] (by norm_num)
      (by intro t ht; interval_cases t <;> norm_num) (by decide +kernel)
  · exact window 7 11 19
      [0, 2, 6, 8, 12, 18] (by norm_num)
      (by intro t ht; interval_cases t <;> norm_num) (by decide +kernel)
  · exact window 11 41 39
      [0, 2, 6, 12, 18, 20, 26, 30, 32, 38] (by norm_num)
      (by intro t ht; interval_cases t <;> norm_num) (by decide +kernel)
  · exact window 13 10267 77
      [0, 4, 6, 22, 34, 36, 46, 54, 64, 66, 70, 76] (by norm_num)
      (by intro t ht; interval_cases t <;> norm_num) (by decide +kernel)
  · exact window 17 832361 139
      [0, 6, 8, 12, 18, 38, 50, 60, 66, 90, 96, 116, 122, 126, 132, 138] (by norm_num)
      (by intro t ht; interval_cases t <;> norm_num) (by decide +kernel)
  · exact window 19 1565437 223
      [0, 4, 34, 52, 54, 82, 84, 102, 112, 124, 126, 132,
       142, 154, 172, 174, 214, 222] (by norm_num)
      (by intro t ht; interval_cases t <;> norm_num) (by decide +kernel)
  · exact window 23 52112257 383
      [0, 4, 10, 22, 42, 54, 82, 124, 130, 136, 150, 162,
       186, 190, 204, 256, 264, 270, 294, 304, 352, 382] (by norm_num)
      (by intro t ht; interval_cases t <;> norm_num) (by decide +kernel)
