import OMAReductions.R_Erdos422_erdos_422_R3

-- Reduction Erdos422.erdos_422.R3.H2.R1 of Erdős Problem 422 (step R3.H2)
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R3.H2 via the exact falling-factorial
decomposition and uniform Poisson(lambda) positivity of the degree-5 integer
certificate R_5(c) = -(c - 1)(c - 2)(c - 3)(c - 5)(c - 6).

For every c,
  R_5(c) = 180 - 180 c + 90 c(c-1) - 30 c(c-1)(c-2)
           + 7 c(c-1)(c-2)(c-3) - c(c-1)(c-2)(c-3)(c-4),
whose Poisson(lambda) expectation polynomial is
  E_5(lambda) = 180 - 180 lambda + 90 lambda^2 - 30 lambda^3 + 7 lambda^4 - lambda^5.
Algebraically (setting u = 21/10 - lambda), E_5(lambda) >= 16 uniformly on [0, 21/10].

H1 is the eventual dyadic-shell mean-multiplicity upper bound lambda_k <= 21/10
(i.e. 10 * M_1(V_k) <= 21 * 2^k, strictly weaker than Q(n) ~ n/2 and empirically
<= 2.002 * 2^k for all k >= 8 up to horizon 2^23).

H2 is the centered Poisson(lambda_k) higher factorial-moment bound of degrees 2..5
on dyadic shells V_k = [2^k, 2^(k+1)) at horizon 2^(k+3) (margin -16 * 2^k; on
classical Q this deviation lies in [-6.97, +0.79] * 2^k for all k in [11, 20],
shrinking to [-0.36, +0.01] * 2^k on k = 18..20).

Together H1 and H2 imply OMA.R_Erdos422_erdos_422_R3.H2 unconditionally.
-/

namespace OMA.R_Erdos422_erdos_422_R3_H2_R1

/-- Eventual dyadic-shell mean-multiplicity upper bound: at horizon 2^(k+3), the total number
of hits in the dyadic shell [2^k, 2^(k+1)) is at most (21/10) * 2^k. -/
def H1 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      10 * (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        ((Finset.range (2 ^ (k + 3))).filter
          (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card) ≤ 21 * 2 ^ k

/-- Centered Poisson(lambda_k) higher factorial-moment bound (degrees 2..5) on dyadic shells
[2^k, 2^(k+1)) at horizon 2^(k+3), where lambda_k is the empirical mean multiplicity on the
shell. -/
def H2 : Prop :=
  ∀ f : ℕ+ → ℕ+, Erdos422.IsHofstadterQ f →
    ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      (let V : ℝ := (2 ^ k : ℝ);
       let lam : ℝ := (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
         (((Finset.range (2 ^ (k + 3))).filter
           (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card : ℝ)) / V;
       -16 * V < ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
         (let c : ℝ := (((Finset.range (2 ^ (k + 3))).filter
           (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card : ℝ);
          90 * (c * (c - 1) - lam ^ 2)
            - 30 * (c * (c - 1) * (c - 2) - lam ^ 3)
            + 7 * (c * (c - 1) * (c - 2) * (c - 3) - lam ^ 4)
            - (c * (c - 1) * (c - 2) * (c - 3) * (c - 4) - lam ^ 5)))

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R3.H2 := by
  intro h1 h2 f hf K
  obtain ⟨K₀, hK₀⟩ := h1 f hf
  obtain ⟨k, hk, hmom⟩ := h2 f hf (max K K₀)
  refine ⟨k, le_trans (le_max_left K K₀) hk, ?_⟩
  let S : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))
  let cnt : ℕ → ℕ := fun m =>
    ((Finset.range (2 ^ (k + 3))).filter
      (fun x : ℕ => (f ⟨x + 1, Nat.succ_pos x⟩ : ℕ) = m)).card
  let V : ℝ := (2 ^ k : ℝ)
  let lam : ℝ := (∑ m ∈ S, (cnt m : ℝ)) / V
  have hcard : (S.card : ℝ) = V := by
    have hc : S.card = 2 ^ k := by
      change (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k
      rw [Nat.card_Ico, pow_succ]
      omega
    dsimp [V]
    rw [hc, Nat.cast_pow, Nat.cast_ofNat]
  have hV_pos : (0 : ℝ) < V :=
    pow_pos (by norm_num : (0 : ℝ) < 2) k
  have hM1_cast : ((∑ m ∈ S, cnt m : ℕ) : ℝ) = ∑ m ∈ S, (cnt m : ℝ) :=
    Nat.cast_sum S cnt
  have hlam_nonneg : (0 : ℝ) ≤ lam := by
    dsimp [lam]
    rw [← hM1_cast]
    exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hV_pos)
  have hM1_le : 10 * (∑ m ∈ S, cnt m) ≤ 21 * 2 ^ k :=
    hK₀ k (le_trans (le_max_right K K₀) hk)
  have hM1_le_real : (10 : ℝ) * (∑ m ∈ S, (cnt m : ℝ)) ≤ 21 * V := by
    rw [← hM1_cast]
    have h : ((10 * (∑ m ∈ S, cnt m) : ℕ) : ℝ) ≤ ((21 * 2 ^ k : ℕ) : ℝ) :=
      Nat.cast_le.mpr hM1_le
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
        Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have hlam_le : lam ≤ (21 : ℝ) / 10 := by
    dsimp [lam]
    rw [div_le_iff₀ hV_pos]
    linarith [hM1_le_real]
  have hsum_c : (∑ m ∈ S, (cnt m : ℝ)) = lam * V := by
    dsimp [lam]
    exact (div_mul_cancel₀ _ (ne_of_gt hV_pos)).symm
  have hE5_ge :
      (16 : ℝ) ≤ 180 - 180 * lam + 90 * lam ^ 2 - 30 * lam ^ 3 + 7 * lam ^ 4 - lam ^ 5 := by
    set u : ℝ := (21 : ℝ) / 10 - lam with hu_def
    have hu0 : (0 : ℝ) ≤ u := by linarith [hlam_le, hu_def]
    have hu1 : u ≤ (21 : ℝ) / 10 := by linarith [hlam_nonneg, hu_def]
    have hid :
        180 - 180 * lam + 90 * lam ^ 2 - 30 * lam ^ 3 + 7 * lam ^ 4 - lam ^ 5 - 16 =
          (36569 : ℝ) / 100000
          + u * ((14733 : ℝ) / 400 - (639 : ℝ) / 100 * u)
          + u ^ 3 * ((u - (7 : ℝ) / 4) ^ 2 + (979 : ℝ) / 80) := by
      have hlam_eq : lam = (21 : ℝ) / 10 - u := by linarith [hu_def]
      rw [hlam_eq]
      ring
    have ht1 : (0 : ℝ) ≤ u * ((14733 : ℝ) / 400 - (639 : ℝ) / 100 * u) :=
      mul_nonneg hu0 (by linarith [hu1])
    have ht2 : (0 : ℝ) ≤ u ^ 3 * ((u - (7 : ℝ) / 4) ^ 2 + (979 : ℝ) / 80) :=
      mul_nonneg (pow_nonneg hu0 3) (add_nonneg (sq_nonneg _) (by norm_num))
    linarith [hid, ht1, ht2]
  have hpt : ∀ m ∈ S,
      -(((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) *
          ((cnt m : ℝ) - 5) * ((cnt m : ℝ) - 6)) =
        ((180 + 90 * lam ^ 2 - 30 * lam ^ 3 + 7 * lam ^ 4 - lam ^ 5) - 180 * (cnt m : ℝ))
        + (90 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) - lam ^ 2)
           - 30 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) - lam ^ 3)
           + 7 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) - lam ^ 4)
           - ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) * ((cnt m : ℝ) - 4) - lam ^ 5)) := by
    intro m _
    ring
  have hsum_eq :
      (∑ m ∈ S, -(((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) *
          ((cnt m : ℝ) - 5) * ((cnt m : ℝ) - 6))) =
        (180 - 180 * lam + 90 * lam ^ 2 - 30 * lam ^ 3 + 7 * lam ^ 4 - lam ^ 5) * V
        + ∑ m ∈ S,
            (90 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) - lam ^ 2)
             - 30 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) - lam ^ 3)
             + 7 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) - lam ^ 4)
             - ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) * ((cnt m : ℝ) - 4) - lam ^ 5)) := by
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard, hsum_c]
    ring
  have hE5_mul : (16 : ℝ) * V ≤
      (180 - 180 * lam + 90 * lam ^ 2 - 30 * lam ^ 3 + 7 * lam ^ 4 - lam ^ 5) * V :=
    mul_le_mul_of_nonneg_right hE5_ge (le_of_lt hV_pos)
  have hmom' : -16 * V < ∑ m ∈ S,
      (90 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) - lam ^ 2)
       - 30 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) - lam ^ 3)
       + 7 * ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) - lam ^ 4)
       - ((cnt m : ℝ) * ((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) * ((cnt m : ℝ) - 4) - lam ^ 5)) :=
    hmom
  have hreal_pos :
      (0 : ℝ) < ∑ m ∈ S, -(((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) *
        ((cnt m : ℝ) - 5) * ((cnt m : ℝ) - 6)) := by
    linarith [hsum_eq, hE5_mul, hmom']
  have hcast :
      ((∑ m ∈ S, (let c : ℤ := (cnt m : ℤ);
        -((c - 1) * (c - 2) * (c - 3) * (c - 5) * (c - 6))) : ℤ) : ℝ) =
      ∑ m ∈ S, -(((cnt m : ℝ) - 1) * ((cnt m : ℝ) - 2) * ((cnt m : ℝ) - 3) *
        ((cnt m : ℝ) - 5) * ((cnt m : ℝ) - 6)) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    push_cast
    rfl
  have hreal_pos' :
      (0 : ℝ) < ((∑ m ∈ S, (let c : ℤ := (cnt m : ℤ);
        -((c - 1) * (c - 2) * (c - 3) * (c - 5) * (c - 6))) : ℤ) : ℝ) := by
    rw [hcast]
    exact hreal_pos
  exact Int.cast_pos.mp hreal_pos'

end OMA.R_Erdos422_erdos_422_R3_H2_R1
