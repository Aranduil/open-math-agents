import OMAStatements.S_oeis_a126193

-- Reduction oeis-a126193.R1 of A126193: Lesser of twin primes (A001359) of the form p = k^2+s such that q = k^4+s is also a lesser of twin primes, q > p and s >= 0.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target says that for every n > 0 the (n-1)-st number satisfying `IsA126193Term` is itself such a
-- number, i.e. that the sequence is infinite.  Here the first nine indices are proved outright by
-- exhibiting the nine smallest terms 5, 17, 29, 41, 59, 71, 107, 137, 179 with their (k, s) witnesses;
-- the residual is split into the even and the odd indices from 9 on.

namespace OMA.R_oeis_a126193_R1

open OMA.S_oeis_a126193

def H1 : Prop := ∀ k : ℕ, 9 ≤ 2 * k → IsA126193Term (Nat.nth IsA126193Term (2 * k))

def H2 : Prop := ∀ k : ℕ, 9 ≤ 2 * k + 1 → IsA126193Term (Nat.nth IsA126193Term (2 * k + 1))

private lemma term_5 : IsA126193Term 5 := ⟨2, 1, by norm_num [IsLesserTwinPrime]⟩
private lemma term_17 : IsA126193Term 17 := ⟨2, 13, by norm_num [IsLesserTwinPrime]⟩
private lemma term_29 : IsA126193Term 29 := ⟨2, 25, by norm_num [IsLesserTwinPrime]⟩
private lemma term_41 : IsA126193Term 41 := ⟨4, 25, by norm_num [IsLesserTwinPrime]⟩
private lemma term_59 : IsA126193Term 59 := ⟨2, 55, by norm_num [IsLesserTwinPrime]⟩
private lemma term_71 : IsA126193Term 71 := ⟨4, 55, by norm_num [IsLesserTwinPrime]⟩
private lemma term_107 : IsA126193Term 107 := ⟨3, 98, by norm_num [IsLesserTwinPrime]⟩
private lemma term_137 : IsA126193Term 137 := ⟨2, 133, by norm_num [IsLesserTwinPrime]⟩
private lemma term_179 : IsA126193Term 179 := ⟨2, 175, by norm_num [IsLesserTwinPrime]⟩

private lemma nth_mem_of_witnesses {m : ℕ} (W : Finset ℕ) (hm : W.card = m)
    (hW : ∀ x ∈ W, IsA126193Term x) {k : ℕ} (hk : k < m) :
    IsA126193Term (Nat.nth IsA126193Term k) := by
  refine Nat.nth_mem k ?_
  intro hf
  have hsub : W ⊆ hf.toFinset := by
    intro x hx
    exact (Set.Finite.mem_toFinset hf).mpr (hW x hx)
  have hle : W.card ≤ hf.toFinset.card := Finset.card_le_card hsub
  omega

private lemma first_nine : ∀ k : ℕ, k < 9 → IsA126193Term (Nat.nth IsA126193Term k) := by
  intro k hk
  refine nth_mem_of_witnesses (m := 9) {5, 17, 29, 41, 59, 71, 107, 137, 179} (by decide) ?_ hk
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact term_5
  · exact term_17
  · exact term_29
  · exact term_41
  · exact term_59
  · exact term_71
  · exact term_107
  · exact term_137
  · exact term_179

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a126193.main := by
  intro h1 h2 n hn
  by_cases hsmall : n - 1 < 9
  · exact first_nine (n - 1) hsmall
  · have hge : 9 ≤ n - 1 := by omega
    have hlt : (n - 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rcases Nat.lt_or_ge ((n - 1) % 2) 1 with h0 | h1'
    · have hm0 : (n - 1) % 2 = 0 := by omega
      have he : n - 1 = 2 * ((n - 1) / 2) := by omega
      rw [he]
      exact h1 ((n - 1) / 2) (by omega)
    · have hm1 : (n - 1) % 2 = 1 := by omega
      have ho : n - 1 = 2 * ((n - 1) / 2) + 1 := by omega
      rw [ho]
      exact h2 ((n - 1) / 2) (by omega)

end OMA.R_oeis_a126193_R1
