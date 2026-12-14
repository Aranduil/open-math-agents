import OMAStatements.S_arxiv_2206_02940

/-!
# Reduction for arXiv:2206.02940

We unconditionally prove that for `n ≤ 3`, no 4-element subset of `Fin n` exists, so
`step H = H` and `runTime H = 0 ≤ C * n ^ 2`. Remaining orders `4 ≤ n` are split by parity
into even (`H1`) and odd (`H2`).
-/

namespace OMA.R_arxiv_2206_02940_R2

private lemma step_eq_self_of_le_three {n : ℕ} (hn : n ≤ 3) (H : Finset (Finset (Fin n))) :
    OMA.S_arxiv_2206_02940.step H = H := by
  unfold OMA.S_arxiv_2206_02940.step
  ext e
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, or_iff_left_iff_imp]
  rintro ⟨_, S, hScard, _, _⟩
  have hle : S.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  omega

private lemma runTime_zero_of_le_three {n : ℕ} (hn : n ≤ 3) (H : Finset (Finset (Fin n))) :
    OMA.S_arxiv_2206_02940.runTime H = 0 := by
  unfold OMA.S_arxiv_2206_02940.runTime
  apply Nat.sInf_eq_zero.mpr
  left
  simp [step_eq_self_of_le_three hn H]

def H1 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ), 4 ≤ n → Even n → ∀ (H : Finset (Finset (Fin n))),
    (∀ e ∈ H, e.card = 3) → OMA.S_arxiv_2206_02940.runTime H ≤ C * n ^ 2

def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ), 4 ≤ n → Odd n → ∀ (H : Finset (Finset (Fin n))),
    (∀ e ∈ H, e.card = 3) → OMA.S_arxiv_2206_02940.runTime H ≤ C * n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2206_02940.main := by
  rintro ⟨C1, h1⟩ ⟨C2, h2⟩
  refine ⟨max C1 C2, fun n H hH => ?_⟩
  by_cases hn : n ≤ 3
  · rw [runTime_zero_of_le_three hn H]
    exact Nat.zero_le _
  · have hn4 : 4 ≤ n := by omega
    rcases Nat.even_or_odd n with hev | hodd
    · exact le_trans (h1 n hn4 hev H hH) (Nat.mul_le_mul_right _ (le_max_left C1 C2))
    · exact le_trans (h2 n hn4 hodd H hH) (Nat.mul_le_mul_right _ (le_max_right C1 C2))

end OMA.R_arxiv_2206_02940_R2
