import FormalConjectures.ErdosProblems.«323»

/-!
Unconditionally discharges `k = 1` (where `f 1 1 x = x + 1`) and all exponents `1 ≤ ε`
(where `x ^ (1 - ε) ≤ 1 ≤ f k k x`), splitting the remaining open regime `2 ≤ k` and
`0 < ε < 1` across even and odd powers `k`.
-/

namespace OMA.R_Erdos323_erdos_323_parts_i_R3

open Filter Erdos323
open scoped Asymptotics

/-- Even powers `2 ≤ k` with `0 < ε < 1`. -/
def H1 : Prop :=
  ∀ k ≥ 2, Even k → ∀ ε : ℝ, 0 < ε → ε < 1 →
    (fun (x : ℕ) ↦ (x : ℝ) ^ (1 - ε)) =O[atTop] (fun (x : ℕ) ↦ (f k k x : ℝ))

/-- Odd powers `3 ≤ k` with `0 < ε < 1`. -/
def H2 : Prop :=
  ∀ k ≥ 3, Odd k → ∀ ε : ℝ, 0 < ε → ε < 1 →
    (fun (x : ℕ) ↦ (x : ℝ) ^ (1 - ε)) =O[atTop] (fun (x : ℕ) ↦ (f k k x : ℝ))

theorem main : H1 → H2 → type_of% @Erdos323.erdos_323.parts.i := by
  intro h1 h2 k hk ε hε
  by_cases hge1 : 1 ≤ ε
  · refine Asymptotics.IsBigO.of_bound 1 ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩
    have hfin : ({ n : ℕ | n ≤ x ∧ ∃ (v : Fin k → ℕ), n = ∑ i, v i ^ k }).Finite :=
      (Set.finite_Iic x).subset fun _ hn => hn.1
    have h0mem : 0 ∈ { n : ℕ | n ≤ x ∧ ∃ (v : Fin k → ℕ), n = ∑ i, v i ^ k } := by
      refine ⟨Nat.zero_le x, fun _ => 0, ?_⟩
      have hk0 : 0 < k := by omega
      simp [Nat.zero_pow hk0]
    have hfpos : 1 ≤ f k k x := by
      have : 0 < f k k x := (Set.ncard_pos hfin).mpr ⟨0, h0mem⟩
      omega
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hpow : (x : ℝ) ^ (1 - ε) ≤ 1 := by
      calc (x : ℝ) ^ (1 - ε) ≤ (x : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hpow_nn : 0 ≤ (x : ℝ) ^ (1 - ε) := Real.rpow_nonneg (Nat.cast_nonneg x) _
    rw [one_mul, Real.norm_of_nonneg hpow_nn, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact le_trans hpow (by exact_mod_cast hfpos)
  · have hlt1 : ε < 1 := lt_of_not_ge hge1
    by_cases hk1 : k = 1
    · subst hk1
      refine Asymptotics.IsBigO.of_bound 1 ?_
      refine Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩
      have hset : { n : ℕ | n ≤ x ∧ ∃ (v : Fin 1 → ℕ), n = ∑ i, v i ^ 1 } =
          ((Finset.range (x + 1) : Finset ℕ) : Set ℕ) := by
        ext n
        simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
        constructor
        · exact fun hn => hn.1
        · intro hle
          exact ⟨hle, fun _ => n, by simp⟩
      have hf1 : f 1 1 x = x + 1 := by
        unfold f
        rw [hset, Set.ncard_coe_finset, Finset.card_range]
      have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      have hpow : (x : ℝ) ^ (1 - ε) ≤ (x : ℝ) := by
        calc (x : ℝ) ^ (1 - ε) ≤ (x : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          _ = (x : ℝ) := Real.rpow_one _
      have hpow_nn : 0 ≤ (x : ℝ) ^ (1 - ε) := Real.rpow_nonneg (Nat.cast_nonneg x) _
      rw [one_mul, Real.norm_of_nonneg hpow_nn, Real.norm_of_nonneg (Nat.cast_nonneg _), hf1]
      push_cast
      linarith
    · rcases Nat.even_or_odd k with hev | hodd
      · have ⟨_m_eo, _hm_eo⟩ := hev
        exact h1 k (by omega) hev ε hε hlt1
      · have ⟨_m_eo, _hm_eo⟩ := hodd
        exact h2 k (by omega) hodd ε hε hlt1

end OMA.R_Erdos323_erdos_323_parts_i_R3
