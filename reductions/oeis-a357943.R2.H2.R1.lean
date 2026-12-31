import OMAReductions.R_oeis_a357943_R2

-- Reduction oeis-a357943.R2.H2.R1 of step oeis-a357943.R2.H2
-- Credit: @Zihanbubu
-- Parent block and counting convention: @xterLeVrai, A357943.R2.

namespace OMA.R_oeis_a357943_R2_H2_R1

open Finset OMA.S_oeis_a357943

/-- Transfer from a clipped first moment around ANY integer center.
No assumption that the center is the mean, or even inside the data range. -/
def H1 : Prop := ∀ (S : Finset ℕ) (c : ℕ → ℤ) (K t : ℤ), 0 ≤ t →
    (∀ v ∈ S, |c v - K| ≤ 3*t) →
    (S.card : ℤ) * (∑ v ∈ S, (c v)^2) - (∑ v ∈ S, c v)^2 ≤
      (S.card : ℤ) * t * (∑ v ∈ S, (|c v - K| + 2 * max 0 (|c v - K| - t) + 2 * max 0 (|c v - K| - 2*t)))

/-- Open. A uniform band of radius 3t about some K, with a linear
excess budget at radii 0,t,2t. No pair counts enter the budget. -/
def H2 : Prop := ∀ b : ℕ, 1 ≤ b →
  let S := Ico (b^2) ((b+1)^2)
  let c : ℕ → ℤ := fun v =>
    ((range (8*(b+2)^4 - 2)).filter (fun k => OMA.S_oeis_a357943.next (terms k) = v)).card
  ∃ K t : ℤ, 0 ≤ t ∧ (∀ v ∈ S, |c v - K| ≤ 3*t) ∧
    4 * (S.card : ℤ)^2 * t * (∑ v ∈ S, (|c v - K| + 2 * max 0 (|c v - K| - t) + 2 * max 0 (|c v - K| - 2*t))) ≤ (∑ v ∈ S, c v)^2

private theorem chords (t x : ℤ) (h : 0 ≤ x) (h' : x ≤ 3*t) :
    x^2 ≤ t * (x + 2 * max 0 (x-t) + 2 * max 0 (x-2*t)) := by
  by_cases a : x ≤ t
  · rw [max_eq_left (by omega : x-t ≤ 0), max_eq_left (by omega : x-2*t ≤ 0)]
    nlinarith [mul_nonneg h (sub_nonneg.mpr a)]
  rw [max_eq_right (by omega : 0 ≤ x-t)]
  by_cases b : x ≤ 2*t
  · rw [max_eq_left (by omega : x-2*t ≤ 0)]
    nlinarith [mul_nonneg (by omega : 0 ≤ x-t) (by omega : 0 ≤ 2*t-x)]
  rw [max_eq_right (by omega : 0 ≤ x-2*t)]
  nlinarith [mul_nonneg (by omega : 0 ≤ x-2*t) (by omega : 0 ≤ 3*t-x)]

theorem transfer : H1 := by
  intro S c K t _ h
  have hsq : (∑ v ∈ S, (c v - K)^2) ≤ t * (∑ v ∈ S, (|c v - K| + 2 * max 0 (|c v - K| - t) + 2 * max 0 (|c v - K| - 2*t))) := by
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    simpa only [sq_abs] using chords t _ (abs_nonneg _) (h v hv)
  have cent : (∑ v ∈ S, (c v - K)^2) =
      (∑ v ∈ S, (c v)^2) - 2*K*(∑ v ∈ S, c v) + (S.card : ℤ)*K^2 := by
    calc
      _ = ∑ v ∈ S, ((c v)^2 - 2*K*c v + K^2) := by
        apply sum_congr rfl
        intro v _
        ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [cent] at hsq
  have z := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℤ) S.card)
  nlinarith only [z, sq_nonneg ((∑ v ∈ S, c v) - S.card * K)]

theorem main : H1 → H2 → OMA.R_oeis_a357943_R2.H2 := by
  intro bridge band b hb
  let S := Ico (b^2) ((b+1)^2)
  let c : ℕ → ℤ := fun v =>
    ((range (8*(b+2)^4 - 2)).filter (fun k => OMA.S_oeis_a357943.next (terms k) = v)).card
  obtain ⟨K,t,ht,h,hcost⟩ := band b hb
  have z := mul_le_mul_of_nonneg_left (bridge S c K t ht h)
    (show (0 : ℤ) ≤ 4 * S.card by positivity)
  change 4 * (S.card : ℤ)^2 * t * (∑ v ∈ S, (|c v - K| + 2 * max 0 (|c v - K| - t) + 2 * max 0 (|c v - K| - 2*t))) ≤
    (∑ v ∈ S, c v)^2 at hcost
  change 4 * (S.card : ℤ)^2 * (∑ v ∈ S, (c v)^2) ≤
    (4 * (S.card : ℤ) + 1) * (∑ v ∈ S, c v)^2
  nlinarith only [z,hcost]

end OMA.R_oeis_a357943_R2_H2_R1
