import OMAReductions.R_Erdos422_erdos_422_R3_H2_R1

-- Reduction Erdos422.erdos_422.R3.H2.R1.H2.R1 of Erdős Problem 422 (step R3.H2.R1.H2)
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R3.H2.R1.H2 (centered Poisson(lambda_k) higher
factorial-moment bound of degrees 2..5) by separating the even-order non-underdispersion
terms (degrees 2 and 4) from the odd-order higher-collision tail terms (degrees 3 and 5).

On the dyadic shell V_k = [2^k, 2^(k+1)) at horizon 2^(k+3) with empirical mean
lambda_k = M_1(V_k) / 2^k, the centered degree 2..5 functional splits identically as

  ∑_{V_k} (90(c^(2) - lam^2) - 30(c^(3) - lam^3) + 7(c^(4) - lam^4) - (c^(5) - lam^5))
    = ∑_{V_k} (90(c^(2) - lam^2) + 7(c^(4) - lam^4))
    - ∑_{V_k} (30(c^(3) - lam^3) + (c^(5) - lam^5)).

H1 (Even-order non-underdispersion floor >= -4 * 2^k eventually): rules out severe
sub-Poisson underdispersion in factorial moments of orders 2 and 4. Empirically on
classical Q, this quantity is strictly POSITIVE on every shell k in [10, 20]
(down to +2.11 * 2^k at k = 20, well above -4 * 2^k).

H2 (Odd-order collision ceiling < 12 * 2^k infinitely often): bounds extreme 3-tuple
and 5-tuple collision spikes relative to Poisson(lambda_k). Empirically on classical Q,
this quantity lies below 12 * 2^k on shells k = 14, 16, 17, 18, 19, 20 (shrinking to
+2.26 * 2^k at k = 20, more than 5x below the threshold 12).

Both hypotheses are independent (deterministic c_m = 2 satisfies H2 with -272 * V < 12 * V
while failing H1 and the target; extreme M_5 spikes satisfy H1 while failing H2 and the
target). Together H1 and H2 imply OMA.R_Erdos422_erdos_422_R3_H2_R1.H2 unconditionally.
-/

namespace OMA.R_Erdos422_erdos_422_R3_H2_R1_H2_R1

/-- Eventual even-order non-underdispersion floor (factorial moments of orders 2 and 4)
centered at the empirical shell mean `lambda_k`. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      (let V : ℝ := (2 ^ k : ℝ);
       let lam : ℝ := (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
         (((Finset.range (2 ^ (k + 3))).filter
           (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card : ℝ)) / V;
       -4 * V ≤ ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
         (let c : ℝ := (((Finset.range (2 ^ (k + 3))).filter
           (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card : ℝ);
          90 * (c * (c - 1) - lam ^ 2)
            + 7 * (c * (c - 1) * (c - 2) * (c - 3) - lam ^ 4)))

/-- Odd-order higher-collision ceiling (factorial moments of orders 3 and 5) centered at
the empirical shell mean `lambda_k`, holding for arbitrarily large `k`. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      (let V : ℝ := (2 ^ k : ℝ);
       let lam : ℝ := (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
         (((Finset.range (2 ^ (k + 3))).filter
           (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card : ℝ)) / V;
       ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
         (let c : ℝ := (((Finset.range (2 ^ (k + 3))).filter
           (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card : ℝ);
          30 * (c * (c - 1) * (c - 2) - lam ^ 3)
            + (c * (c - 1) * (c - 2) * (c - 3) * (c - 4) - lam ^ 5)) < 12 * V)

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R3_H2_R1.H2 := by
  intro h1 h2 f hf K
  obtain ⟨K₀, hK₀⟩ := h1 f hf
  obtain ⟨k, hk, hodd⟩ := h2 f hf (max K K₀)
  refine ⟨k, le_trans (le_max_left K K₀) hk, ?_⟩
  have heven := hK₀ k (le_trans (le_max_right K K₀) hk)
  let S : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))
  let cnt : ℕ → ℕ := fun m =>
    ((Finset.range (2 ^ (k + 3))).filter
      (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card
  let V : ℝ := (2 ^ k : ℝ)
  let lam : ℝ := (∑ m ∈ S, (cnt m : ℝ)) / V
  have hsplit :
      (∑ m ∈ S,
        (90 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) - lam ^ 2)
          - 30 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) - lam ^ 3)
          + 7 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) - lam ^ 4)
          - ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) * ((cnt m : ℝ) - 4) - lam ^ 5))) =
      (∑ m ∈ S,
        (90 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) - lam ^ 2)
          + 7 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) - lam ^ 4))) -
      (∑ m ∈ S,
        (30 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) - lam ^ 3)
          + ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) * ((cnt m : ℝ) - 4) - lam ^ 5))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro m _
    ring
  have heven' : -4 * V ≤ ∑ m ∈ S,
      (90 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) - lam ^ 2)
        + 7 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) - lam ^ 4)) :=
    heven
  have hodd' : ∑ m ∈ S,
      (30 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) - lam ^ 3)
        + ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) * ((cnt m : ℝ) - 4) - lam ^ 5)) < 12 * V :=
    hodd
  change -16 * V < ∑ m ∈ S,
    (90 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) - lam ^ 2)
      - 30 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) - lam ^ 3)
      + 7 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) - lam ^ 4)
      - ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) * ((cnt m : ℝ) - 4) - lam ^ 5))
  linarith [hsplit, heven', hodd']

end OMA.R_Erdos422_erdos_422_R3_H2_R1_H2_R1
