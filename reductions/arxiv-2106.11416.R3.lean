import OMAStatements.S_arxiv_2106_11416

/-!
# Reduction for arXiv:2106.11416

We split the linear upper bound `|(equilibria n z m)| ≤ C * n` on planar gravitational
equilibria by the parity of the number of masses `n`:
* `H1`: even `n ≥ 2`,
* `H2`: odd `n ≥ 1`.
-/

namespace OMA.R_arxiv_2106_11416_R3

def H1 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → Even n →
    ∀ (z : Fin n → EuclideanSpace ℝ (Fin 2)) (m : Fin n → ℝ),
      (∀ i, 0 < m i) → (OMA.S_arxiv_2106_11416.equilibria n z m).Finite →
        ((OMA.S_arxiv_2106_11416.equilibria n z m).ncard : ℝ) ≤ C * n

def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → Odd n →
    ∀ (z : Fin n → EuclideanSpace ℝ (Fin 2)) (m : Fin n → ℝ),
      (∀ i, 0 < m i) → (OMA.S_arxiv_2106_11416.equilibria n z m).Finite →
        ((OMA.S_arxiv_2106_11416.equilibria n z m).ncard : ℝ) ≤ C * n

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2106_11416.main := by
  rintro ⟨C1, h1⟩ ⟨C2, h2⟩
  refine ⟨max C1 C2, fun n hn z m hm hfin => ?_⟩
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rcases Nat.even_or_odd n with hev | hodd
  · exact le_trans (h1 n hn hev z m hm hfin) (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hn_nn)
  · exact le_trans (h2 n hn hodd z m hm hfin) (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hn_nn)

end OMA.R_arxiv_2106_11416_R3
