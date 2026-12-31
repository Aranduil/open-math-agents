import OMAReductions.R_oeis_a397826_R1

-- Credit: @realleinzi
namespace OMA.R_oeis_a397826_R1_H1_R1

open OMA.S_oeis_a397826

/-- Arbitrarily late cells avoid every prime up to a fixed bound on
all of their already occupied neighbours. -/
def H1 : Prop := ∀ bound cutoff : ℕ, ∃ i ≥ cutoff, ∀ j < i,
  Adj (pos j) (pos i) → ∀ p : ℕ, p.Prime → p ≤ bound → ¬ p ∣ b j

/-- The greedy spiral never reuses a label. -/
def H2 : Prop := Function.Injective b

-- The two prefix facts also occur in the project's proof of sibling H2 by @DTitovAI.
lemma prefix_length (n : ℕ) : (tab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tab, ih]

lemma prefix_value (j n : ℕ) (hj : j < n) : (tab n).getD j 0 = b j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j < n
    · rw [tab, List.getD_append _ _ _ _ (by simpa only [prefix_length] using h)]
      exact ih h
    · obtain rfl : j = n := by omega
      rfl

theorem main : H1 → H2 → OMA.R_oeis_a397826_R1.H1 := by
  intro clear distinct k
  let m := (k + 3).factorial
  have large : k + 3 ≤ m := Nat.self_le_factorial _
  have grows := Function.Injective.nat_tendsto_atTop distinct
  obtain ⟨cutoff, hcutoff⟩ := Filter.tendsto_atTop_atTop.mp grows (m + 1)
  obtain ⟨i, hi, neighbours⟩ := clear (k + 3) (cutoff + 1)
  have hm : m < b i := by have := hcutoff i (by omega); omega
  have used : m ∈ tab i := by
    by_contra unused
    let eligible : Set ℕ := {v | 2 < v ∧ v ∉ tab i ∧
      ∀ j < i, Adj (pos j) (pos i) → Nat.Coprime v ((tab i).getD j 0)}
    have admissible : m ∈ eligible := by
      refine ⟨by omega, unused, ?_⟩
      intro j hj hadj
      rw [prefix_value j i hj]
      by_contra conflict
      obtain ⟨p, hp, hpm, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp conflict
      exact neighbours j hj hadj p hp (hp.dvd_factorial.mp hpm) hpj
    have chosen : b i = sInf eligible := by
      unfold b
      rw [tab, if_neg (by omega : i ≠ 0),
        List.getD_append_right _ _ _ _ (by rw [prefix_length])]
      simp [prefix_length, eligible]
    exact (Nat.not_le.mpr hm) (chosen ▸ Nat.sInf_le admissible)
  obtain ⟨j, hj, hv⟩ := List.mem_iff_getElem.mp used
  have hj' : j < i := hj.trans_eq (prefix_length i)
  have value : b j = m := by
    rw [← prefix_value j i hj', List.getD_eq_getElem _ _ hj]
    exact hv
  refine ⟨j, value ▸ (by omega : k ≤ m), ?_⟩
  intro p hp hpk
  rw [value]
  exact Nat.dvd_factorial hp.pos (by omega)

end OMA.R_oeis_a397826_R1_H1_R1
