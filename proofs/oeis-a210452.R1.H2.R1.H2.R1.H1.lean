import OMAReductions.R_oeis_a210452_R1_H2_R1_H2_R1
open Finset

-- Credit: @vavo

open OMA.S_oeis_a210452

private def full (s : Finset ℕ) (b : ℕ) : Prop :=
  (∑ d ∈ s, d) = b ∧ ∀ k ≤ b, ∃ t ⊆ s, ∑ d ∈ t, d = k

private lemma extend {s : Finset ℕ} {b : ℕ} (h : full s b) (d : ℕ)
    (hd : d ∉ s := by decide) (hle : d ≤ b + 1 := by decide) : full (insert d s) (d+b) := by
  refine ⟨by rw [sum_insert hd, h.1], ?_⟩
  intro k hk
  by_cases small : k ≤ b
  · obtain ⟨t, ht, he⟩ := h.2 k small
    exact ⟨t, ht.trans (subset_insert _ _), he⟩
  · obtain ⟨t, ht, he⟩ := h.2 (k-d) (by omega)
    refine ⟨insert d t, insert_subset_insert d ht, ?_⟩
    have hn : d ∉ t := fun a => hd (ht a)
    rw [sum_insert hn, he]
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem cover : full (Nat.divisors 660) 2016 := by
  have h0 : full ∅ 0 := by
    refine ⟨by simp, fun k hk => ⟨∅, by simp, by simp [show k = 0 by omega]⟩⟩
  have h1 := extend h0 1
  have h2 := extend h1 2
  have h3 := extend h2 3
  have h4 := extend h3 4
  have h5 := extend h4 5
  have h6 := extend h5 6
  have h7 := extend h6 10
  have h8 := extend h7 11
  have h9 := extend h8 12
  have h10 := extend h9 15
  have h11 := extend h10 20
  have h12 := extend h11 22
  have h13 := extend h12 30
  have h14 := extend h13 33
  have h15 := extend h14 44
  have h16 := extend h15 55
  have h17 := extend h16 60
  have h18 := extend h17 66
  have h19 := extend h18 110
  have h20 := extend h19 132
  have h21 := extend h20 165
  have h22 := extend h21 220
  have h23 := extend h22 330
  have h24 := extend h23 660
  have e : Nat.divisors 660 = ({660, 330, 220, 165, 132, 110, 66, 60, 55, 44, 33, 30, 22, 20, 15, 12, 11, 10, 6, 5, 4, 3, 2, 1} : Finset ℕ) := by decide
  rw [e]
  exact h24

theorem OMA.solution : OMA.R_oeis_a210452_R1_H2_R1_H2_R1.H1 := by
  intro p _ lo hi
  refine ⟨660, by omega, by norm_num, by norm_num, ⟨by decide, ?_⟩, ?_⟩
  · rw [cover.1]
    exact cover.2
  · rw [cover.1]
    omega
