import OMAStatements.S_oeis_a005384
import Mathlib

/-!
# Reduction oeis-a005384.R2

Split on the shape of the polynomial. `H1` is the constant case `m = n` with `n ≤ 10`: the sum is
the single term `a n`, which is prime because the first ten Sophie Germain primes
`2, 3, 5, 11, 23, 29, 41, 53, 83, 89` exist; so every `b > a n` works. It is proved below as
`H1_holds`. `H2` is the remaining open part (`m < n`, or `10 < n`).
-/

namespace OMA.R_oeis_a005384_R2

open OMA.S_oeis_a005384

/-- The constant case `m = n` for `n ≤ 10`. -/
def H1 : Prop := ∀ m n : ℕ, 0 < m → m ≤ n → m = n → n ≤ 10 →
  {b : ℕ | a n < b ∧ (∑ k ∈ Finset.Icc m n, a k * b ^ (n - k)).Prime}.Infinite

/-- The open remainder: a non-constant polynomial, or an index beyond the first ten. -/
def H2 : Prop := ∀ m n : ℕ, 0 < m → m ≤ n → (m < n ∨ 10 < n) →
  {b : ℕ | a n < b ∧ (∑ k ∈ Finset.Icc m n, a k * b ^ (n - k)).Prime}.Infinite

theorem sg_mem (n : ℕ) (h1 : 1 ≤ n) (h10 : n ≤ 10) : IsSophieGermain (a n) := by
  unfold a
  apply Nat.nth_mem
  intro hf
  have hsub : ({2, 3, 5, 11, 23, 29, 41, 53, 83, 89} : Finset ℕ) ⊆ hf.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by norm_num, by norm_num⟩
  have hc : ({2, 3, 5, 11, 23, 29, 41, 53, 83, 89} : Finset ℕ).card = 10 := by rfl
  have := Finset.card_le_card hsub
  omega

theorem H1_holds : H1 := by
  intro m n _ _ hmn h10
  subst hmn
  have hp : (a m).Prime := (sg_mem m (by omega) h10).1
  have hset : {b : ℕ | a m < b ∧ (∑ k ∈ Finset.Icc m m, a k * b ^ (m - k)).Prime} =
      Set.Ioi (a m) := by
    ext b
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, pow_zero, mul_one,
      Set.mem_ofPred_eq, Set.mem_Ioi]
    exact ⟨fun h => h.1, fun h => ⟨h, hp⟩⟩
  rw [hset]
  exact Set.Ioi_infinite _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005384.main := by
  intro h1 h2 m n hm hmn
  by_cases h : m = n ∧ n ≤ 10
  · exact h1 m n hm hmn h.1 h.2
  · exact h2 m n hm hmn (by omega)

end OMA.R_oeis_a005384_R2
