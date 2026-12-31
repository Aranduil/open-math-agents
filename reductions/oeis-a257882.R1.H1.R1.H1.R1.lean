import OMAReductions.R_oeis_a257882_R1_H1_R1

/-!
# A quantitative covering criterion for Kimberling's Rule 1
Credit: @Zihanbubu. Source: https://oeis.org/A257882.
We use choices and basics from @Brean0's first reduction.
For a missing v, each ascent from above v has a distinct earlier
negative blocker. Its absolute value pays for the excess height.
-/

namespace OMA.R_oeis_a257882_R1_H1_R1_H1_R1
open OMA.S_oeis_a257882 Finset

/-- A finite-prefix moment bound, allowing arbitrary starting height.
The initial difference is included in the downward variation. -/
def H1 : Prop := ∀ a d v : ℤ, 0 ≤ a → 0 < v → ∀ N : ℕ,
    (∀ t < N, x a d t ≠ v) →
    (∑ t ∈ (range N).filter (fun t => 0 < y a d (t+1)), x a d t) ≤
      N*v + ∑ j ∈ range N, max 0 (-y a d j)

/-- Ascent origins carry a large first moment along a subsequence. -/
def H2 : Prop := ∀ d : ℤ, ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
    3*(N:ℤ)^2 ≤ 16 * ∑ t ∈ (range N).filter (fun t => 0 < y 0 d (t+1)), x 0 d t

/-- An eventual bound on total downward variation. -/
def H3 : Prop := ∀ d : ℤ, ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    32 * (∑ j ∈ range N, max 0 (-y 0 d j)) ≤ 5*(N:ℤ)^2

theorem pay : H1 := by
  intro a d v ha hv N miss
  let S := (range N).filter (fun t => 0 < y a d (t+1))
  let T := S.filter (fun t => v < x a d t)
  let w := fun j => max 0 (-y a d j)
  have block : ∀ t ∈ T, ∃ j ∈ range N, y a d j = v - x a d t := by
    intro t ht
    obtain ⟨hs,lt⟩ := mem_filter.mp ht
    obtain ⟨hn,up⟩ := mem_filter.mp hs
    have bound := mem_range.mp hn
    have h : ∃ j ≤ t, y a d j = v - x a d t := by
      by_contra bad
      rcases Kimberling.choices a d t with h|h
      · exact (not_lt_of_ge up.le) h.2.1
      · apply h.2.2.2.1 (v-x a d t) (by omega) (by omega) bad
        rintro ⟨j,hj,he⟩
        exact miss j (by omega) (by omega)
    obtain ⟨j,hj,he⟩ := h
    exact ⟨j,mem_range.mpr (by omega),he⟩
  choose! g hg eq using block
  have inj : Set.InjOn g ↑T := by
    intro s hs t ht e
    have h := eq s hs
    rw [e,eq t ht] at h
    exact (Kimberling.basics a d ha).1 (by omega)
  have sub : T.image g ⊆ range N := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    exact hg t ht
  calc
    _ ≤ ∑ t ∈ S, (v + if v < x a d t then x a d t - v else 0) := by
      apply sum_le_sum
      intro t _
      split <;> omega
    _ = (S.card:ℤ)*v + ∑ t ∈ T, (x a d t - v) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      simp only [T, sum_filter]
    _ ≤ N*v + ∑ t ∈ T, w (g t) := by
      apply add_le_add
      · have c : S.card ≤ N := (card_filter_le _ _).trans (card_range N).le
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) hv.le
      · apply sum_le_sum
        intro t ht
        dsimp only [w]
        rw [eq t ht]
        omega
    _ ≤ _ := by
      rw [← sum_image (f := w) inj]
      exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => le_max_left _ _))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a257882_R1_H1_R1.H1 := by
  intro moment heights variation a d ha e v hv
  subst a
  by_contra! miss
  obtain ⟨M,hm⟩ := variation d
  obtain ⟨N,hn,up⟩ := heights d (M+32*v.toNat+1)
  have lo := hm N (by omega)
  have mid := moment 0 d v ha hv N (fun t _ => miss t)
  have gap : 0 < (N:ℤ) * (N - 32*v) := mul_pos (by omega) (by omega)
  nlinarith only [up,lo,mid,gap]

end OMA.R_oeis_a257882_R1_H1_R1_H1_R1
