import OMAReductions.R_oeis_a054723_R1_H2_R1

-- Credit: @kumagi
-- Source: https://oeis.org/A054723
/-!
Two weighted estimates for the shifted primes, using Selberg's identity.
The estimates are conjectural. On the progression used here there is no
loss from higher prime powers in the difference of the two sums.
-/
namespace OMA.R_oeis_a054723_R1_H2_R1_H1_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction

/-- A lower estimate on the generalized von Mangoldt weight of order two. -/
def H1 : Prop := ∀ N : ℕ, ∃ X ≥ N,
    let L : ArithmeticFunction ℝ := ⟨fun m => (Real.log m)^2, by simp⟩
    11 * (X : ℝ) ≤ 10 * ∑ p ∈ (Ioo X (2*X)).filter (fun p => p.Prime ∧ p%4 = 3),
      ((moebius : ArithmeticFunction ℝ) * L) (2*p+1)

/-- An upper estimate for pairs of nontrivial prime powers. -/
def H2 : Prop := ∃ N : ℕ, ∀ X ≥ N,
    (∑ p ∈ (Ioo X (2*X)).filter (fun p => p.Prime ∧ p%4 = 3),
      (Λ * Λ) (2*p+1)) ≤ (X : ℝ)

lemma selberg (n : ℕ) :
    let L : ArithmeticFunction ℝ := ⟨fun m => (Real.log m)^2, by simp⟩
    ((moebius : ArithmeticFunction ℝ) * L) n =
      (Λ * Λ) n + Real.log n * Λ n := by
  intro L
  let D : ArithmeticFunction ℝ → ArithmeticFunction ℝ := fun f : ArithmeticFunction ℝ =>
    (⟨fun m => Real.log m * f m, by simp⟩ : ArithmeticFunction ℝ)
  have deriv (f g : ArithmeticFunction ℝ) :
      D (f*g) = D f * g + f * D g := by
    ext m
    change Real.log m * (f*g) m = (D f*g) m + (f*D g) m
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply,
      ArithmeticFunction.mul_apply, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun z hz => ?_
    obtain ⟨he, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hz
    have hn' : z.1 ≠ 0 ∧ z.2 ≠ 0 := mul_ne_zero_iff.mp (he.symm ▸ hn : z.1 * z.2 ≠ 0)
    rw [← he, Nat.cast_mul, Real.log_mul (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2)]
    simp only [D, ArithmeticFunction.coe_mk]
    ring
  have dz : D (zeta : ArithmeticFunction ℝ) = ArithmeticFunction.log := by
    ext m
    by_cases hm : m = 0 <;> simp [D, hm, ArithmeticFunction.log_apply]
  have dl : L = D ArithmeticFunction.log := by
    ext m
    simp [L, D, sq]
  have hr : L = ArithmeticFunction.log * Λ + (zeta : ArithmeticFunction ℝ) * D Λ := by
    simpa only [zeta_mul_vonMangoldt, dz, ← dl] using deriv (zeta : ArithmeticFunction ℝ) Λ
  have h : (moebius : ArithmeticFunction ℝ) * L = Λ * Λ + D Λ := by
    rw [hr, mul_add, ← mul_assoc, moebius_mul_log_eq_vonMangoldt, ← mul_assoc,
      coe_moebius_mul_coe_zeta, one_mul]
  rw [h]
  rfl

lemma no_powers {p : ℕ} (hp : p.Prime) (hr : p % 4 = 3)
    (h : IsPrimePow (2*p+1)) : (2*p+1).Prime := by
  obtain ⟨q, k, hq, hk, he⟩ := (isPrimePow_nat_iff _).mp h
  have hd : q ∣ 2*p+1 := he ▸ dvd_pow_self q hk.ne'
  have hodd : q ≠ 2 := by rintro rfl; omega
  obtain ⟨a, ha⟩ := hq.odd_of_ne_two hodd
  have hs := Nat.sub_one_dvd_pow_sub_one q k
  rw [he, Nat.add_sub_cancel, show q-1 = 2*a by omega] at hs
  have had : a ∣ p := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hs
  rcases hp.eq_one_or_self_of_dvd _ had with h₁ | h₁
  · have h3 : q = 3 := by omega
    rw [h3] at he
    have aux (i : ℕ) : 3^i % 8 = 1 ∨ 3^i % 8 = 3 := by
      induction i with
      | zero => decide
      | succ i ih =>
        rw [pow_succ, Nat.mul_mod]
        rcases ih with hh|hh <;> rw [hh] <;> decide
    have := aux k
    rw [he] at this
    omega
  · rw [show 2*p+1 = q by omega]
    exact hq

lemma residues {p : ℕ} (h5 : 5 < p) (hp : p.Prime) (h4 : p%4 = 3)
    (hq : (2*p+1).Prime) : p%60 = 11 ∨ p%60 = 23 ∨ p%60 = 59 := by
  have h3 : ¬ 3 ∣ p := fun hd => (by decide : 3 ≠ 1)
    ((Nat.prime_def_lt.mp hp).2 _ (by omega) hd)
  have h₅ : ¬ 5 ∣ p := fun hd => (by decide : 5 ≠ 1)
    ((Nat.prime_def_lt.mp hp).2 _ (by omega) hd)
  have hq3 : ¬ 3 ∣ 2*p+1 := fun hd => (by decide : 3 ≠ 1)
    ((Nat.prime_def_lt.mp hq).2 _ (by omega) hd)
  have hq5 : ¬ 5 ∣ 2*p+1 := fun hd => (by decide : 5 ≠ 1)
    ((Nat.prime_def_lt.mp hq).2 _ (by omega) hd)
  have table : ∀ z : Fin 60, z.val%4 = 3 → ¬ 3 ∣ z.val → ¬ 5 ∣ z.val →
      ¬ 3 ∣ 2*z.val+1 → ¬ 5 ∣ 2*z.val+1 → z.val = 11 ∨ z.val = 23 ∨ z.val = 59 := by
    decide
  have he : p%60 ≡ p [MOD 60] := by simp [Nat.ModEq]
  have hf := (he.mul_left 2).add_right 1
  exact table ⟨p%60, Nat.mod_lt _ (by decide)⟩
    ((he.of_dvd (by decide : 4 ∣ 60)).trans (show p ≡ 3 [MOD 4] from h4))
    (mt (he.dvd_iff (by decide : 3 ∣ 60)).mp h3) (mt (he.dvd_iff (by decide : 5 ∣ 60)).mp h₅)
    (mt (hf.dvd_iff (by decide : 3 ∣ 60)).mp hq3) (mt (hf.dvd_iff (by decide : 5 ∣ 60)).mp hq5)

lemma log_bound {X p : ℕ} (hp : p < 2*X) :
    (Real.log (↑(2*p+1 : ℕ)))^2 ≤ 9 * ((X.log2 : ℝ)+1)^2 := by
  have hb : 2*p+1 ≤ 2^(X.log2+3) := by
    rw [show X.log2+3 = X.log2+1+2 by omega, pow_add, Nat.log2_eq_log_two]
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
    omega
  have hl : 0 ≤ Real.log (↑(2*p+1 : ℕ)) := Real.log_nonneg (by exact_mod_cast
    (show 1 ≤ 2*p+1 by omega))
  have hu : Real.log (↑(2*p+1 : ℕ)) ≤ 3 * ((X.log2 : ℝ)+1) := by
    calc
      _ ≤ Real.log ((2:ℝ)^(X.log2+3)) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hb)
      _ = ((X.log2:ℝ)+3) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ ((X.log2:ℝ)+3) * 1 := mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]) (by positivity)
      _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) X.log2]
  exact (pow_le_pow_left₀ hl hu 2).trans (by ring_nf; exact le_rfl)

lemma extraction (h₁ : H1) (h₂ : H2) (N : ℕ) :
    ∃ X ≥ N, 5 ≤ X ∧
      X < 100*(X.log2+1)^2 * ((Ioo X (2*X)).filter
        (fun p => (p.Prime ∧ p%4 = 3) ∧ (2*p+1).Prime)).card := by
  obtain ⟨M, hm⟩ := h₂
  obtain ⟨X, hx, h⟩ := h₁ (max 5 (max M N))
  have h5 : 5 ≤ X := by omega
  refine ⟨X, by omega, h5, ?_⟩
  let P := (Ioo X (2*X)).filter (fun p => p.Prime ∧ p%4 = 3)
  let T := P.filter (fun p => (2*p+1).Prime)
  let L : ArithmeticFunction ℝ := ⟨fun m => (Real.log m)^2, by simp⟩
  have hl : 11 * (X:ℝ) ≤ 10 * ∑ p ∈ P, ((moebius : ArithmeticFunction ℝ) * L) (2*p+1) := h
  have hu : (∑ p ∈ P, (Λ * Λ) (2*p+1)) ≤ (X:ℝ) := hm X (by omega)
  have ident : ∑ p ∈ P, ((moebius : ArithmeticFunction ℝ) * L) (2*p+1) =
      (∑ p ∈ P, (Λ * Λ) (2*p+1)) + ∑ p ∈ T, (Real.log ↑(2*p+1 : ℕ))^2 := by
    unfold T
    conv_rhs => rhs; rw [sum_filter]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hP => ?_
    have hs := (mem_filter.mp hP).2
    refine (selberg _).trans ?_
    split
    · next hq => rw [vonMangoldt_apply_prime hq, sq]
    · next hq =>
      rw [vonMangoldt_eq_zero_iff.mpr (mt (no_powers hs.1 hs.2) hq), mul_zero]
  have bound : ∑ p ∈ T, (Real.log ↑(2*p+1 : ℕ))^2 ≤
      (T.card : ℝ) * (9 * ((X.log2 : ℝ)+1)^2) := by
    calc
      _ ≤ ∑ _p ∈ T, 9 * ((X.log2 : ℝ)+1)^2 := by
        refine sum_le_sum fun p hp => log_bound ?_
        exact (mem_Ioo.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hh : (X:ℝ) ≤ 90 * ((X.log2 : ℝ)+1)^2 * T.card := by
    linarith only [hl, hu, ident, bound]
  have ht : X ≤ 90 * (X.log2+1)^2 * T.card := by exact_mod_cast hh
  have pos : 0 < (X.log2+1)^2 * T.card := by
    rw [mul_assoc] at ht
    omega
  rw [show ((Ioo X (2*X)).filter
        (fun p => (p.Prime ∧ p%4 = 3) ∧ (2*p+1).Prime)) = T from
        (filter_filter _ _ _).symm]
  rw [mul_assoc] at ht ⊢
  omega

/-- The same two estimates suffice for the ancestor infinitude step,
without a further assumption on the number of losses. -/
theorem infinitely_many (h₁ : H1) (h₂ : H2) : OMA.R_oeis_a054723_R1.H2 := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨X, hx, _, hc⟩ := extraction h₁ h₂ B
  obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hc))
  obtain ⟨hi, ⟨hP, h4⟩, hQ⟩ := mem_filter.mp hp
  exact ⟨p, ⟨hP, h4, hQ⟩, hx.trans_lt (mem_Ioo.mp hi).1⟩

theorem main : H1 → H2 → OMA.R_oeis_a054723_R1_H2_R1.H1 := by
  intro h₁ h₂
  refine ⟨100, by decide, ?_⟩
  intro N
  obtain ⟨X, hx, h5, hc⟩ := extraction h₁ h₂ N
  refine ⟨X, hx, ?_⟩
  change X / (100 * (X.log2+1)^2) <
    ((Ico X (2*X)).filter fun p =>
      (p%60=11 ∨ p%60=23 ∨ p%60=59) ∧ X<p.minFac ∧ X.sqrt<(2*p+1).minFac).card
  apply lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul (by positivity :
    0 < 100 * (X.log2+1)^2)).mpr (by rw [mul_comm]; exact hc))
  refine card_le_card ?_
  intro p hp
  obtain ⟨hi, ⟨hP, h4⟩, hQ⟩ := mem_filter.mp hp
  obtain ⟨hl, hu⟩ := mem_Ioo.mp hi
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hl.le,hu⟩, residues (by omega) hP h4 hQ, ?_, ?_⟩
  · rwa [hP.minFac_eq]
  · rw [hQ.minFac_eq]
    exact (Nat.sqrt_le_self X).trans_lt (by omega)

end OMA.R_oeis_a054723_R1_H2_R1_H1_R1
