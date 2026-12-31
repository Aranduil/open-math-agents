import OMAReductions.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1
import Mathlib
-- Credit: @iKzN with OpenAI Codex
-- Three-terminal inequalities for the integer ATSP instance from #402469.
-- Background: Frieze, Galbiati and Maffioli's cycle-cover approach.

namespace OMA.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1

open Finset

private theorem positive_pair {n b : ℕ} (hn : 2 ≤ n) (c : Fin n → Fin n → ℕ)
    (diag : ∀ i, c i i = 0) (tri : ∀ i j k, c i k ≤ c i j + c j k)
    (tour : ∀ p : Equiv.Perm (Fin n), b ≤ ∑ i : Fin n,
        c (p i) (p ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (pair : ∀ i j, 2 * (c i j + c j i) < b) :
    ∃ i j, 0 < c i j ∧ 0 < c j i := by
  by_contra! h
  let score (i : Fin n) := ∑ k, c i k
  have zero {i j : Fin n} (le : score i ≤ score j) : c i j = 0 := by
    by_contra! pos
    have rev : c j i = 0 := by have := h i j (by omega); omega
    apply (not_lt.mpr le)
    apply Finset.sum_lt_sum
    · intro k _
      have := tri j i k
      omega
    · exact ⟨j, Finset.mem_univ _, by rw [diag]; omega⟩
  let p := Tuple.sort score
  have ht := tour p
  let last : Fin n := ⟨n-1,by omega⟩
  rw [Finset.sum_eq_single_of_mem last (Finset.mem_univ last)] at ht
  · have := pair (p last) (p ⟨(last.val + 1) % n, Nat.mod_lt _ (by omega)⟩)
    omega
  · intro j _ hj
    have jlt : j.val + 1 < n := by
      have ne : j.val ≠ n-1 := fun e => hj (Fin.ext e)
      omega
    apply zero
    apply Tuple.monotone_sort score
    change j.val ≤ (j.val + 1) % n
    rw [Nat.mod_eq_of_lt jlt]
    omega

private theorem size_six {n b : ℕ} (hn : 2 ≤ n) (c : Fin n → Fin n → ℕ)
    (tri : ∀ i j k, c i k ≤ c i j + c j k)
    (tour : ∀ p : Equiv.Perm (Fin n), b ≤ ∑ i : Fin n,
        c (p i) (p ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩))
    (pair : ∀ i j, 2 * (c i j + c j i) < b)
    (cheap : ∀ a y z, 2 * min (c a y + c y z + c z a) (c a z + c z y + c y a) < b) : 6 ≤ n := by
  by_contra! h
  interval_cases n
  · have t0 : b ≤ c 0 1 + c 1 0 := by
      have ht := tour (Equiv.refl _)
      rw [Fin.sum_univ_two] at ht
      exact ht
    have := pair 0 1
    omega
  · have t0 : b ≤ c 0 1 + c 1 2 + c 2 0 := by
      have ht := tour (Equiv.refl _)
      rw [Fin.sum_univ_three] at ht
      exact ht
    have t1 : b ≤ c 0 2 + c 2 1 + c 1 0 := by
      have ht := tour (Equiv.swap 1 2)
      rw [Fin.sum_univ_three] at ht
      exact ht
    have := cheap 0 1 2
    omega
  · have t0 : b ≤ c 0 1 + c 1 2 + c 2 3 + c 3 0 := by
      have ht := tour (Equiv.refl _)
      rw [Fin.sum_univ_four] at ht
      exact ht
    have t1 : b ≤ c 0 2 + c 2 1 + c 1 3 + c 3 0 := by
      have ht := tour (Equiv.swap 1 2)
      rw [Fin.sum_univ_four] at ht
      exact ht
    have := cheap 0 1 2
    have := pair 0 3
    have := tri 1 0 3
    have := tri 2 0 3
    omega
  · have t0 : b ≤ c 0 1 + c 1 2 + c 2 3 + c 3 4 + c 4 0 := by
      have ht := tour (Equiv.refl _)
      rw [Fin.sum_univ_five] at ht
      exact ht
    have t1 : b ≤ c 0 2 + c 2 1 + c 1 3 + c 3 4 + c 4 0 := by
      have ht := tour (Equiv.swap 1 2)
      rw [Fin.sum_univ_five] at ht
      exact ht
    have t2 : b ≤ c 0 1 + c 1 2 + c 2 4 + c 4 3 + c 3 0 := by
      have ht := tour (Equiv.swap 3 4)
      rw [Fin.sum_univ_five] at ht
      exact ht
    have t3 : b ≤ c 0 2 + c 2 1 + c 1 4 + c 4 3 + c 3 0 := by
      have ht := tour (Equiv.swap 1 2 * Equiv.swap 3 4)
      rw [Fin.sum_univ_five] at ht
      exact ht
    have := cheap 0 1 2
    have := cheap 0 3 4
    have := tri 1 0 3
    have := tri 2 0 3
    have := tri 1 0 4
    have := tri 2 0 4
    omega

-- The lower bound only needs balance, the cut lower bounds and a directed metric.
def H1 : Prop :=
  ∀ (n d : ℕ) (x c : Fin n → Fin n → ℕ),
    (∀ u, (∑ v, x u v) = d) → (∀ v, (∑ u, x u v) = d) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        d ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, x u v) →
    (∀ u, c u u = 0) → (∀ u v w, c u w ≤ c u v + c v w) →
    ∀ a b z, d * min (c a b + c b z + c z a) (c a z + c z b + c b a)
      ≤ ∑ u, ∑ v, c u v * x u v

-- Residual instances have cheap triangles everywhere, n ≥ 6 and b ≥ 5.
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 6 ≤ n) (d b : ℕ),
    3 ≤ d → d ≤ (max n (n*n/4)) ^ (n*n) → 5 ≤ b → b ≤ (max 3 n) ^ (n*n) →
    ∀ x c : Fin n → Fin n → ℕ,
      let separated := fun (L k : ℕ) (a : Fin n → Fin n → ℕ) =>
        ∀ q : ℕ, 0 < q → q < k → ∃ i j, ∀ t : ℕ, t ≤ q →
          (k : ℤ) ≤ L * |(k : ℤ) * t - (q : ℤ) * a i j|
      separated (max n (n*n/4)) d x → separated (max 3 n) b c →
      (∀ u v, x u v < d) → (∃ u v, 2 * x u v ≠ d ∧ 0 < x u v) →
      (∀ u, x u u = 0) →
      (∀ u, (∑ v, x u v) = d) → (∀ v, (∑ u, x u v) = d) →
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        d ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, x u v) →
      (∃ i j, 0 < c i j ∧ 0 < c j i) →
      (∀ a y z, 2 * min (c a y + c y z + c z a) (c a z + c z y + c y a) < b) → (∀ u, c u u = 0) →
      (∀ u v w, c u w ≤ c u v + c v w) →
      (∀ p : Equiv.Perm (Fin n), b ≤ ∑ i : Fin n,
        c (p i) (p ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) →
      d * b ≤ 2 * ∑ u, ∑ v, c u v * x u v

theorem main : H1 → H2 → OMA.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1.H2 := by
  intro projection residual n hn d b hd hd' _hb hb' x c
  dsimp only
  intro sx sc small frac diag out inc cut _upper zero tri tour
  by_contra! fail
  have cheap : ∀ a y z, 2 * min (c a y + c y z + c z a) (c a z + c z y + c y a) < b := by
    intro a y z
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    rw [mul_left_comm]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (projection n d x c out inc cut zero tri a y z)) fail
  have pair (i j : Fin n) : 2 * (c i j + c j i) < b := by
    have := cheap i j i
    rw [zero i] at this
    omega
  have pos := positive_pair hn c zero tri tour pair
  have five : 5 ≤ b := by
    obtain ⟨i,j,hij,hji⟩ := pos
    have := pair i j
    omega
  have six := size_six hn c tri tour pair cheap
  exact fail.not_ge (residual n six d b hd hd' five hb' x c sx sc small frac diag out inc cut pos
    cheap zero tri tour)

end OMA.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1
