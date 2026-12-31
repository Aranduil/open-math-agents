import OMAReductions.R_oeis_a355885_R2

-- Proof of oeis-a355885.R2.H1
-- Credit: @GusEllerm

namespace OeisA355885R2H1

private lemma exists_crt_odd (P : Finset ℕ) (r : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ Odd p) :
    ∃ k : ℕ, Odd k ∧ ∀ p ∈ P, (k : ZMod p) = (r p : ZMod p) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    exact ⟨1, odd_one, fun p hp => (Finset.notMem_empty p hp).elim⟩
  | @insert p s hp ih =>
    have hs : ∀ q ∈ s, q.Prime ∧ Odd q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hp_all := hP p (Finset.mem_insert_self p s)
    obtain ⟨k₁, hk₁_odd, hk₁_mod⟩ := ih hs
    let Q : ℕ := 2 * ∏ q ∈ s, q
    have hcop2 : Nat.Coprime p 2 := by
      rw [Nat.coprime_comm]
      exact hp_all.2.coprime_two_left
    have hcop_prod : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hp (heq ▸ hq)
      exact (Nat.coprime_primes hp_all.1 (hs q hq).1).mpr hne
    have hcop : Nat.Coprime p Q := hcop2.mul_right hcop_prod
    let res := Nat.chineseRemainder hcop (r p) k₁
    refine ⟨res.val, ?_, ?_⟩
    · have h2 : res.val % 2 = k₁ % 2 :=
        res.property.2.of_dvd (dvd_mul_right 2 _)
      rw [Nat.odd_iff] at hk₁_odd ⊢
      exact h2.trans hk₁_odd
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr res.property.1
      · have hdvd : q ∣ Q := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqs) 2
        have hqmod : res.val ≡ k₁ [MOD q] := res.property.2.of_dvd hdvd
        rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hqmod]
        exact hk₁_mod q hqs

private lemma two_pow_lt_imp_lt {a b : ℕ} (h : 2 ^ a < 2 ^ b) : a < b :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h

end OeisA355885R2H1

open OeisA355885R2H1 in
theorem OMA.solution : OMA.R_oeis_a355885_R2.H1 := by
  intro P r hP
  obtain ⟨k₀, hk₀_odd, hk₀_mod⟩ := exists_crt_odd P r hP
  let M : ℕ := ∏ p ∈ P, p
  have hM_pos : 0 < M :=
    Finset.prod_pos fun p hp => (hP p hp).1.pos
  let B : ℕ := P.sup id
  have hB : ∀ p ∈ P, p ≤ B := fun p hp => Finset.le_sup (f := id) hp
  let E : ℕ := 2 * M + B + k₀ + 2
  have hE_lt : 2 * M + B + k₀ < 2 ^ E :=
    lt_trans (by omega) (Nat.lt_two_pow_self (n := E))
  have h1 : 2 ^ (E + 1) = 2 * 2 ^ E := by ring
  have h2 : 2 ^ (E + 2) = 4 * 2 ^ E := by ring
  have h3 : 2 ^ (E + 3) = 8 * 2 ^ E := by ring
  have h4 : 2 ^ (E + 4) = 16 * 2 ^ E := by ring
  let T : ℕ := 2 ^ (E + 3) + 2 ^ (E + 1)
  have hT_eq : T = 10 * 2 ^ E := by
    dsimp only [T]
    omega
  have hT_ge : k₀ ≤ T := by omega
  let qC : ℕ := (T - k₀) / (2 * M)
  let rC : ℕ := (T - k₀) % (2 * M)
  have hdiv : 2 * M * qC + rC = T - k₀ := Nat.div_add_mod (T - k₀) (2 * M)
  have hmod : rC < 2 * M := Nat.mod_lt (T - k₀) (by omega)
  let C : ℕ := qC + 1
  let k : ℕ := k₀ + 2 * M * C
  have hMC : 2 * M * C = 2 * M * qC + 2 * M := by
    dsimp only [C]
    ring
  have hk_lo : 10 * 2 ^ E < k := by
    dsimp only [k]
    omega
  have hk_hi : k ≤ 10 * 2 ^ E + 2 * M := by
    dsimp only [k]
    omega
  have hk_odd : Odd k := by
    rcases hk₀_odd with ⟨u, hu⟩
    refine ⟨u + M * C, ?_⟩
    dsimp only [k]
    linarith
  have hk_mod : ∀ p ∈ P, (k : ZMod p) = (r p : ZMod p) := by
    intro p hp
    have hdvd : p ∣ 2 * M * C :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) 2) C
    have hzero : ((2 * M * C : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    change ((k₀ + 2 * M * C : ℕ) : ZMod p) = (r p : ZMod p)
    rw [Nat.cast_add, hzero, add_zero]
    exact hk₀_mod p hp
  refine ⟨k, hk_odd, hk_mod, ?_⟩
  intro m j t hEq p hp
  by_contra hle
  have ht_le : t ≤ B := le_trans (Nat.le_of_not_lt hle) (hB p hp)
  have hB_lt : B < 2 ^ E := by omega
  have h2M_lt : 2 * M < 2 ^ E := by omega
  have hj_gt : 2 ^ (E + 3) < 2 ^ j := by
    have h0m : 0 ≤ 2 ^ m := Nat.zero_le _
    linarith
  have hj_ge : E + 4 ≤ j := two_pow_lt_imp_lt hj_gt
  rcases eq_or_lt_of_le hj_ge with rfl | hj_gt4
  · have hm_gt : 2 ^ (E + 2) < 2 ^ m := by
      have h0t : 0 ≤ t := Nat.zero_le _
      linarith
    have hm_ge : E + 3 ≤ m := two_pow_lt_imp_lt hm_gt
    have h2m_ge : 2 ^ (E + 3) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm_ge
    linarith
  · have hj5 : E + 5 ≤ j := hj_gt4
    have hjm1 : 2 ^ (E + 4) ≤ 2 ^ (j - 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h2j : 2 ^ j = 2 * 2 ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm]
    have hm_gt : 2 ^ (j - 1) < 2 ^ m := by
      have h0t : 0 ≤ t := Nat.zero_le _
      linarith
    have hm_ge : j ≤ m := by
      have := two_pow_lt_imp_lt hm_gt
      omega
    have h2m_ge : 2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm_ge
    linarith
