import OMAReductions.R_Erdos422_erdos_422_R1_H2_R2

-- Reduction Erdos422.erdos_422.R1.H2.R2.H2.R1 of Erdős Problem 422 (step R1.H2.R2.H2)
-- Credit: @granaria

/-
Reduction R1 of Erdos422.erdos_422.R1.H2.R2.H2 (dyadic collision-excess lower bound
107 * 2^k <= 100 * ∑_{V_k} (c_m - 1)_+) via the exact pointwise degree-5 certificate
inequality for every c : ℕ:

  180 * (c - 1) + R_5(c) <= 180 * (c - 1)_+,

where R_5(c) = -(c - 1)(c - 2)(c - 3)(c - 5)(c - 6). Indeed, at c = 0 both sides
equal 0 (since R_5(0) = +180), while for every c >= 1 we have (c - 1)_+ = c - 1
and R_5(c) <= 0.

Summing over the dyadic shell V_k = [2^k, 2^(k+1)) at horizon 2^(k+3) yields

  180 * (M_1(V_k) - 2^k) + ∑_{V_k} R_5(c_m) <= 180 * ∑_{V_k} (c_m - 1)_+.

H1 (Eventual dyadic-shell arrival mass lower bound M_1(V_k) >= 1.99 * 2^k):
conjectured ~ 2.00 * 2^k; empirically holds on classical Q for all k in [11, 20]
(with M_1(V_k) / 2^k in [1.996, 2.002]).

H2 (Degree-5 dyadic-shell moment lower bound ∑_{V_k} R_5(c_m) >= 15 * 2^k infinitely
often): under Poisson(2) the expectation is +20 * 2^k, and on classical Q it lies
in [17.67, 20.73] * 2^k on every shell k in [13, 20].

Together H1 and H2 give 18000 * (M_1 - 2^k) + 100 * ∑ R_5 >= 19320 * 2^k > 19260 * 2^k
= 180 * 107 * 2^k, hence 107 * 2^k <= 100 * ∑_{V_k} (c_m - 1)_+.
-/

namespace OMA.R_Erdos422_erdos_422_R1_H2_R2_H2_R1

/-- Eventual dyadic-shell arrival mass lower bound `M_1(V_k) >= (199/100) * 2^k` at
horizon `2^(k+3)`. -/
def H1 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      199 * 2 ^ k ≤ 100 * ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        ((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x : ℕ => g x = m)).card

/-- Degree-5 integer moment certificate lower bound `∑_{V_k} R_5(c_m) >= 15 * 2^k` for
arbitrarily large `k`. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ, g 0 = 0 → g 1 = 1 → g 2 = 1 →
    (∀ n : ℕ, 1 ≤ n → 1 ≤ g n) →
    (∀ n : ℕ, 3 ≤ n → g (n - 1) < n ∧ g (n - 2) < n ∧
      g n = g (n - g (n - 1)) + g (n - g (n - 2))) →
    ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
      15 * (2 ^ k : ℤ) ≤ ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        (let c : ℤ := (((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x : ℕ => g x = m)).card : ℤ);
         -((c - 1) * (c - 2) * (c - 3) * (c - 5) * (c - 6)))

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_R1_H2_R2.H2 := by
  intro h1 h2 g hg0 hg1 hg2 hgpos hgrec K
  have hpt : ∀ c : ℕ,
      180 * ((c : ℤ) - 1) +
        -(((c : ℤ) - 1) * ((c : ℤ) - 2) * ((c : ℤ) - 3) * ((c : ℤ) - 5) * ((c : ℤ) - 6)) ≤
      180 * (((c - 1 : ℕ) : ℤ)) := by
    intro c
    by_cases h6 : c ≤ 6
    · interval_cases c <;> norm_num
    · have hsub : (((c - 1 : ℕ) : ℤ)) = (c : ℤ) - 1 := by omega
      rw [hsub]
      have h1' : (0 : ℤ) ≤ (c : ℤ) - 1 := by omega
      have h2' : (0 : ℤ) ≤ (c : ℤ) - 2 := by omega
      have h3' : (0 : ℤ) ≤ (c : ℤ) - 3 := by omega
      have h5' : (0 : ℤ) ≤ (c : ℤ) - 5 := by omega
      have h6' : (0 : ℤ) ≤ (c : ℤ) - 6 := by omega
      have hp : (0 : ℤ) ≤
          ((c : ℤ) - 1) * ((c : ℤ) - 2) * ((c : ℤ) - 3) * ((c : ℤ) - 5) * ((c : ℤ) - 6) := by
        positivity
      linarith
  obtain ⟨K₀, hK₀⟩ := h1 g hg0 hg1 hg2 hgpos hgrec
  obtain ⟨k, hk, hR5⟩ := h2 g hg0 hg1 hg2 hgpos hgrec (max K K₀)
  refine ⟨k, le_trans (le_max_left K K₀) hk, ?_⟩
  let S : Finset ℕ := Finset.Ico (2 ^ k) (2 ^ (k + 1))
  let cnt : ℕ → ℕ := fun m => ((Finset.Icc 1 (2 ^ (k + 3))).filter (fun x : ℕ => g x = m)).card
  have hcard : S.card = 2 ^ k := by
    change (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card = 2 ^ k
    rw [Nat.card_Ico, pow_succ]
    omega
  have hM1_nat : 199 * 2 ^ k ≤ 100 * ∑ m ∈ S, cnt m :=
    hK₀ k (le_trans (le_max_right K K₀) hk)
  have hM1_int : 199 * (2 ^ k : ℤ) ≤ 100 * ∑ m ∈ S, (cnt m : ℤ) := by
    have h := (Nat.cast_le (α := ℤ)).mpr hM1_nat
    push_cast at h
    exact h
  have hsum_le :
      ∑ m ∈ S, (180 * ((cnt m : ℤ) - 1) +
          -(((cnt m : ℤ) - 1) * ((cnt m : ℤ) - 2) * ((cnt m : ℤ) - 3) *
            ((cnt m : ℤ) - 5) * ((cnt m : ℤ) - 6))) ≤
      ∑ m ∈ S, 180 * (((cnt m - 1 : ℕ) : ℤ)) :=
    Finset.sum_le_sum (fun m _ => hpt (cnt m))
  have hlin :
      ∑ m ∈ S, (180 * ((cnt m : ℤ) - 1)) = 180 * (∑ m ∈ S, (cnt m : ℤ)) - 180 * (2 ^ k : ℤ) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hrhs :
      ∑ m ∈ S, 180 * (((cnt m - 1 : ℕ) : ℤ)) =
        180 * (((∑ m ∈ S, (cnt m - 1) : ℕ) : ℤ)) := by
    rw [← Finset.mul_sum, Nat.cast_sum]
  rw [Finset.sum_add_distrib, hlin, hrhs] at hsum_le
  have hR5' : 15 * (2 ^ k : ℤ) ≤ ∑ m ∈ S,
      -(((cnt m : ℤ) - 1) * ((cnt m : ℤ) - 2) * ((cnt m : ℤ) - 3) *
        ((cnt m : ℤ) - 5) * ((cnt m : ℤ) - 6)) := hR5
  have hint_bound : (107 * 2 ^ k : ℤ) ≤ 100 * (((∑ m ∈ S, (cnt m - 1) : ℕ) : ℤ)) := by
    linarith [hsum_le, hM1_int, hR5']
  have hcast : ((107 * 2 ^ k : ℕ) : ℤ) ≤ ((100 * ∑ m ∈ S, (cnt m - 1) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat]
    exact hint_bound
  exact Nat.cast_le.mp hcast

end OMA.R_Erdos422_erdos_422_R1_H2_R2_H2_R1
