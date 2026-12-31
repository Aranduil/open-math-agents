import OMAReductions.R_oeis_a174161_R1

/-!
Focus on the first crossing of each threshold, not all later records.
A threshold hit on the nose needs no further work. A skipped one only
needs to be recovered once. The finite certificate handles through nine,
including the fact that seven occurs before six (noted by @vavo).
-/
namespace OMA.R_oeis_a174161_R1_H2_R2
open OMA.S_oeis_a174161

/-- Replay a prefix, and give explicit indices for every small threshold. -/
def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → n < 770 → k n ≤ 9) ∧
  (∀ j : ℕ, 1 ≤ j → j ≤ 9 → ∃ m : ℕ, 2 ≤ m ∧ m ≤ 557 ∧ k m = j)

/-- Only a strict jump at the first crossing can open a gap at j. -/
def H2 : Prop :=
  ∀ n j : ℕ, 770 ≤ n → 10 ≤ j → j < k n →
    (∀ i : ℕ, 2 ≤ i → i < n → k i < j) → ∃ m : ℕ, n < m ∧ k m = j

theorem main : H1 → H2 → OMA.R_oeis_a174161_R1.H2 := by
  intro small jumps n j hn hj h
  by_cases low : j ≤ 9
  · obtain ⟨m,hm,_,he⟩ := small.2 j hj low
    exact ⟨m,hm,he⟩
  let S := {i : ℕ | 2 ≤ i ∧ j ≤ k i}
  have hex : S.Nonempty := ⟨n,hn,h⟩
  let t := sInf S
  have hmin : 2 ≤ t ∧ j ≤ k t := Nat.sInf_mem hex
  have hlarge : 770 ≤ t := by
    by_contra! hl
    have := small.1 t hmin.1 hl
    omega
  rcases Nat.eq_or_lt_of_le hmin.2 with he|hlt
  · exact ⟨t,hmin.1,he.symm⟩
  have prev (i : ℕ) (hi : 2 ≤ i) (hit : i < t) : k i < j := by
    by_contra! hh
    exact hit.not_ge (Nat.sInf_le (show i ∈ S from ⟨hi,hh⟩))
  obtain ⟨m,hm,he⟩ := jumps t j hlarge (by omega) hlt prev
  exact ⟨m,by omega,he⟩

end OMA.R_oeis_a174161_R1_H2_R2
