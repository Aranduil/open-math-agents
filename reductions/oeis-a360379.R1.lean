import OMAStatements.S_oeis_a360379

-- Reduction oeis-a360379.R1 of A360379: a(n) = number of the antidiagonal of the Wythoff array (A035513) that includes prime(n).
-- Credit: @perturbedmuffin
-- The same split (prime in every large antidiagonal + Wythoff injectivity) was first described by
-- @hafidh561 in desk note #876078 (kernel-accepted there, never filed because of GitHub 502s).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a360379_R1

open OMA.S_oeis_a360379

/-- Every antidiagonal `d ≥ 95` of the Wythoff array contains a prime. Computationally, the
antidiagonals below `10^5` without a prime entry are exactly `1, 5, 72, 94`. -/
def H1 : Prop :=
  ∀ d : ℕ, 95 ≤ d → ∃ k ∈ Finset.Icc 1 d, (W (d - k + 1) k).Prime

/-- Wythoff's theorem, injectivity part: different positions of the Wythoff array (rows and
columns indexed from `1`) carry different values. -/
def H2 : Prop :=
  ∀ n k n' k' : ℕ, 1 ≤ n → 1 ≤ k → 1 ≤ n' → 1 ≤ k' → W n k = W n' k' → n = n' ∧ k = k'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a360379.main := by
  intro h1 h2
  refine (Set.finite_Iic 94).subset ?_
  rintro m ⟨-, hmiss⟩
  rw [Set.mem_Iic]
  by_contra hlt
  obtain ⟨k, hk, hp⟩ := h1 m (by omega)
  have hn : Nat.nth Nat.Prime (Nat.count Nat.Prime (W (m - k + 1) k)) = W (m - k + 1) k :=
    Nat.nth_count hp
  apply hmiss (Nat.count Nat.Prime (W (m - k + 1) k) + 1) (by omega)
  have hset : {d : ℕ | ∃ k' ∈ Finset.Icc 1 d,
      W (d - k' + 1) k' = Nat.nth Nat.Prime (Nat.count Nat.Prime (W (m - k + 1) k) + 1 - 1)} =
      {m} := by
    ext d
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, Nat.add_sub_cancel, hn]
    constructor
    · rintro ⟨k', hk', heq⟩
      rw [Finset.mem_Icc] at hk' hk
      have h := h2 (d - k' + 1) k' (m - k + 1) k (by omega) hk'.1 (by omega) hk.1 heq
      omega
    · rintro rfl
      exact ⟨k, hk, rfl⟩
  unfold a
  rw [hset, csInf_singleton]

end OMA.R_oeis_a360379_R1
