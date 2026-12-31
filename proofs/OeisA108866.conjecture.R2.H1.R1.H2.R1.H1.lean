import OMAReductions.R_OeisA108866_conjecture_R2_H1_R1_H2_R1

/-!
# Prime-power witnesses for the weighted harmonic sum

For every prime with 300 < p ≤ 600, we take c = 3. A factorial recurrence
checks the prime layer, and the paired binomial expansion transfers the
nonvanishing modulo p⁴ to the next two layers.
-/

-- Step OeisA108866.conjecture.R2.H1.R1.H2.R1.H1
-- Credit: @BAIPIAOKER (factorial scan, its soundness and the interval proof)
-- Source: proofs/OeisA108866.conjecture.R2.H1.R1.H1.lean (sections 1–4 below)
-- Credit: @seionwon
-- The pairing identity also appears in reductions/OeisA108866.conjecture.R2.lean
-- by @julianibarz, adapted there from @marcusbuffett.

namespace PrimePowerInterval

open Finset Polynomial OeisA108866

/- ## 1. p-adic valuation helpers -/

private lemma val_num_iff {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) {r : ℕ} (hr : 0 < r) :
    p ^ r ∣ x.num.natAbs ↔ (r : ℤ) ≤ padicValRat p x := by
  have hp : p.Prime := Fact.out
  have hnum : x.num.natAbs ≠ 0 := by simpa using (Rat.num_ne_zero.mpr hx)
  rw [Nat.pow_dvd_iff_le_padicValNat hp.ne_one hnum, padicValRat_def, padicValInt]
  by_cases hden : p ∣ x.den
  · have hu : ¬ p ∣ x.num.natAbs := fun d => hp.not_dvd_one
      ((Nat.dvd_gcd d hden).trans (by simp [x.reduced.gcd_eq_one]))
    rw [padicValNat.eq_zero_of_not_dvd hu]
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hden]
    omega

private lemma dvd_num_iff {p : ℕ} [Fact p.Prime] {r : ℕ} (hr : 0 < r) (x : ℚ) :
    p ^ r ∣ x.num.natAbs ↔ x = 0 ∨ (r : ℤ) ≤ padicValRat p x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [val_num_iff hx hr, or_iff_right hx]

private lemma dvd_num_add {p r : ℕ} [Fact p.Prime] (hr : 0 < r) {x y : ℚ}
    (hx : p ^ r ∣ x.num.natAbs) (hy : p ^ r ∣ y.num.natAbs) :
    p ^ r ∣ (x + y).num.natAbs := by
  rw [dvd_num_iff hr] at hx hy ⊢
  rcases hx with rfl | hx
  · simpa using hy
  rcases hy with rfl | hy
  · simpa using Or.inr hx
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  exact Or.inr ((le_min hx hy).trans (padicValRat.min_le_padicValRat_add hxy))

private lemma dvd_num_neg {p r : ℕ} [Fact p.Prime] {x : ℚ} (hx : p ^ r ∣ x.num.natAbs) :
    p ^ r ∣ (-x).num.natAbs := by
  simpa [Rat.neg_num] using hx

private lemma dvd_num_sum {p r : ℕ} [Fact p.Prime] (hr : 0 < r) {ι : Type*} (s : Finset ι)
    (g : ι → ℚ) (h : ∀ i ∈ s, p ^ r ∣ (g i).num.natAbs) :
    p ^ r ∣ (∑ i ∈ s, g i).num.natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact dvd_num_add hr (h a (mem_insert_self a s)) (ih (fun i hi => h i (mem_insert_of_mem hi)))

private lemma dvd_num_of_mul_two {p r : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hr : 0 < r) {x : ℚ}
    (h : p ^ r ∣ (2 * x).num.natAbs) : p ^ r ∣ x.num.natAbs := by
  rw [dvd_num_iff hr] at h ⊢
  rcases h with h0 | hv
  · left; linarith
  · by_cases hx : x = 0
    · exact Or.inl hx
    right
    rw [padicValRat.mul (by norm_num) hx] at hv
    have h2 : padicValRat p 2 = 0 := by
      change padicValRat p ((2 : ℕ) : ℚ) = 0
      rw [padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by omega) hp2)]
      rfl
    omega

private lemma not_dvd_num_of_diff {p r : ℕ} [Fact p.Prime] (hr : 0 < r) {x y : ℚ}
    (hd : p ^ r ∣ (x - y).num.natAbs) (hy : ¬ p ^ r ∣ y.num.natAbs) :
    ¬ p ^ r ∣ x.num.natAbs := by
  intro hx
  apply hy
  have h1 : y = x + (-(x - y)) := by ring
  rw [h1]
  exact dvd_num_add hr hx (dvd_num_neg hd)

private lemma not_dvd_num_mono {p r1 r2 : ℕ} (hle : r1 ≤ r2) {x : ℚ}
    (h : ¬ p ^ r1 ∣ x.num.natAbs) : ¬ p ^ r2 ∣ x.num.natAbs :=
  fun hd => h ((pow_dvd_pow p hle).trans hd)

/- ## 2. Pairing identity for `ratExpression` -/

private lemma binomialIdentity (n : ℕ) :
    ∑ k ∈ range n, (2 : ℚ) ^ (k + 1) / (k + 1 : ℚ) =
      ∑ k ∈ range n, (1 + (n.choose (k + 1) : ℚ)) / (k + 1 : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have diff (k : ℕ) :
        (1 + ((n + 1).choose (k + 1) : ℚ)) / (k + 1 : ℚ) =
          (1 + (n.choose (k + 1) : ℚ)) / (k + 1 : ℚ) +
          ((n + 1).choose (k + 1) : ℚ) / (n + 1 : ℚ) := by
      have h : (n + 1 : ℚ) * (n.choose k : ℚ) =
          ((n + 1).choose (k + 1) : ℚ) * (k + 1 : ℚ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n k
      rw [Nat.choose_succ_succ']
      push_cast
      rw [Nat.choose_succ_succ'] at h
      push_cast at h
      field_simp
      linarith
    have hsum : (∑ k ∈ range n, ((n + 1).choose (k + 1) : ℚ)) + 2 = 2 ^ (n + 1) := by
      have h := Nat.sum_range_choose (n + 1)
      rw [sum_range_succ', sum_range_succ] at h
      simp at h
      exact_mod_cast (by omega : (∑ k ∈ range n, (n + 1).choose (k + 1)) + 2 = 2 ^ (n + 1))
    rw [sum_range_succ, ih, sum_range_succ]
    simp_rw [diff]
    rw [sum_add_distrib, ← sum_div]
    simp [Nat.choose_self]
    field_simp
    linarith

private lemma unpaired {n : ℕ} (hn : 0 < n) :
    ratExpression n = ∑ k ∈ range (n - 1), (1 + (n.choose (k + 1) : ℚ)) / (k + 1 : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change (if m + 1 > 0 then (-2 : ℚ) / (m + 1 : ℕ) +
      ∑ i ∈ range (m + 1), (2 : ℚ) ^ (i + 1) / (i + 1 : ℚ) else 0) = _
  rw [if_pos (by omega), binomialIdentity (m + 1), sum_range_succ]
  simp [Nat.choose_self]
  ring

private lemma pairing_Ico {n : ℕ} (hn : 0 < n) :
    2 * ((n : ℚ) * ratExpression n) =
      (n : ℚ) ^ 2 * ∑ k ∈ Ico 1 n, (1 + (n.choose k : ℚ)) / ((k : ℚ) * ((n - k : ℕ) : ℚ)) := by
  have h1 : 2 * ratExpression n =
      (n : ℚ) * ∑ j ∈ range (n - 1),
        (1 + (n.choose (j + 1) : ℚ)) / (((j + 1 : ℕ) : ℚ) * ((n - (j + 1) : ℕ) : ℚ)) := by
    rw [two_mul, unpaired hn]
    conv_lhs => rhs; rw [← sum_range_reflect]
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have sk : n - 1 - 1 - j + 1 = n - (j + 1) := by omega
    have hden : ((n - 1 - 1 - j : ℕ) : ℚ) + 1 = ((n - (j + 1) : ℕ) : ℚ) := by
      exact_mod_cast sk
    rw [sk, hden, Nat.choose_symm (by omega : j + 1 ≤ n)]
    have e : ((n - (j + 1) : ℕ) : ℚ) = (n : ℚ) - (j + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hne : ((n - (j + 1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n - (j + 1) ≠ 0)
    have hjne : (j : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hne, hjne]
    rw [e]
    ring
  have hsum : ∑ j ∈ range (n - 1),
        (1 + (n.choose (j + 1) : ℚ)) / (((j + 1 : ℕ) : ℚ) * ((n - (j + 1) : ℕ) : ℚ)) =
      ∑ k ∈ Ico 1 n, (1 + (n.choose k : ℚ)) / ((k : ℚ) * ((n - k : ℕ) : ℚ)) := by
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_range] at hj; simp only [mem_Ico]; omega
    · intro a _ b _ h; omega
    · intro k hk; simp only [mem_Ico] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
    · intro j _; rfl
  rw [← hsum]
  calc 2 * ((n : ℚ) * ratExpression n)
      = (n : ℚ) * (2 * ratExpression n) := by ring
    _ = (n : ℚ) * ((n : ℚ) * _) := by rw [h1]
    _ = (n : ℚ) ^ 2 * _ := by ring

/- ## 3. Polynomial congruences for `C(p*N, p*K) - C(N, K)` -/

private def MulP {R : Type*} [Semiring R] (p : ℕ) (P : R[X]) : Prop :=
  ∀ n : ℕ, ¬ p ∣ n → P.coeff n = 0

private def NoMulP {R : Type*} [Semiring R] (p : ℕ) (P : R[X]) : Prop :=
  ∀ n : ℕ, p ∣ n → P.coeff n = 0

private lemma mulP_zero {R : Type*} [Semiring R] (p : ℕ) : MulP p (0 : R[X]) := by
  intro n _; simp

private lemma mulP_one {R : Type*} [Semiring R] (p : ℕ) : MulP p (1 : R[X]) := by
  intro n hn
  rw [coeff_one]
  split_ifs with h
  · subst h; exact (hn (dvd_zero p)).elim
  · rfl

private lemma mulP_X_pow {R : Type*} [Semiring R] (p : ℕ) : MulP p ((X : R[X]) ^ p) := by
  intro n hn
  rw [coeff_X_pow]
  split_ifs with h
  · rw [← h] at hn; exact (hn (dvd_refl n)).elim
  · rfl

private lemma mulP_add {R : Type*} [Semiring R] {p : ℕ} {P Q : R[X]}
    (hP : MulP p P) (hQ : MulP p Q) : MulP p (P + Q) := by
  intro n hn
  rw [coeff_add, hP n hn, hQ n hn, add_zero]

private lemma mulP_mul {R : Type*} [Semiring R] {p : ℕ} {P Q : R[X]}
    (hP : MulP p P) (hQ : MulP p Q) : MulP p (P * Q) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero ?_
  intro x hx
  simp at hx
  by_cases h1 : p ∣ x.1
  · have h2 : ¬ p ∣ x.2 := fun h2 => hn (hx ▸ dvd_add h1 h2)
    rw [hQ x.2 h2, mul_zero]
  · rw [hP x.1 h1, zero_mul]

private lemma mulP_pow {R : Type*} [Semiring R] {p : ℕ} {P : R[X]} (hP : MulP p P) (n : ℕ) :
    MulP p (P ^ n) := by
  induction n with
  | zero => simpa using mulP_one p
  | succ n ih => rw [pow_succ]; exact mulP_mul ih hP

private lemma noMulP_mul_mulP {R : Type*} [Semiring R] {p : ℕ} {P Q : R[X]}
    (hP : NoMulP p P) (hQ : MulP p Q) : NoMulP p (P * Q) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero ?_
  intro x hx
  simp at hx
  by_cases h1 : p ∣ x.1
  · rw [hP x.1 h1, zero_mul]
  · have h2 : ¬ p ∣ x.2 := by
      intro h2
      have h1' : p ∣ x.1 := by
        have : x.1 = n - x.2 := by omega
        rw [this]
        exact Nat.dvd_sub hn h2
      exact h1 h1'
    rw [hQ x.2 h2, mul_zero]

private lemma coeff_one_add_X_pow_p_pow {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (N K : ℕ) :
    ((1 + (X : R[X]) ^ p) ^ N).coeff (p * K) = (N.choose K : R) := by
  rw [add_comm (1 : R[X]) (X ^ p), add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff, ← C_eq_natCast, coeff_mul_C, ← pow_mul, coeff_X_pow]
  rw [Finset.sum_eq_single K]
  · simp
  · intro j _ hj
    split_ifs with h
    · exfalso; exact hj (Nat.eq_of_mul_eq_mul_left hp h.symm)
    · simp
  · intro hK
    simp only [mem_range] at hK
    have : N < K := by omega
    simp [Nat.choose_eq_zero_of_lt this]

private lemma coeff_one_add_X_pow {R : Type*} [CommRing R] (n k : ℕ) :
    ((1 + (X : R[X])) ^ n).coeff k = (n.choose k : R) := by
  rw [add_comm (1 : R[X]) X, add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff, ← C_eq_natCast, coeff_mul_C, coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    split_ifs with h
    · exfalso; exact hj h.symm
    · simp
  · intro hk
    simp only [mem_range] at hk
    have : n < k := by omega
    simp [Nat.choose_eq_zero_of_lt this]

private lemma babbage_sq {p : ℕ} (hp : p.Prime) (N K : ℕ) :
    ((p : ℤ) ^ 2) ∣ (((p * N).choose (p * K) : ℤ) - (N.choose K : ℤ)) := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  let R := ZMod (p ^ 2)
  let A : R[X] := 1 + X ^ p
  let g : R[X] := ∑ i ∈ Ico 1 p, C ((p.choose i / p : ℕ) : R) * X ^ i
  let B : R[X] := C (p : R) * g
  have h1X : (1 + (X : R[X])) ^ p = A + B := by
    rw [add_comm (1 : R[X]) X, add_pow]
    have hsplit : range (p + 1) = insert 0 (insert p (Ico 1 p)) := by
      ext i
      simp only [mem_range, mem_insert, mem_Ico]
      have := hp.pos
      omega
    have h0not : 0 ∉ insert p (Ico 1 p) := by
      simp only [mem_insert, mem_Ico]; have := hp.pos; omega
    have hpnot : p ∉ Ico 1 p := by simp
    rw [hsplit, sum_insert h0not, sum_insert hpnot]
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_self,
      Nat.cast_one]
    have hmid : ∑ i ∈ Ico 1 p, (X : R[X]) ^ i * (p.choose i : R[X]) = B := by
      simp only [B, g, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      simp only [mem_Ico] at hi
      have hd : p ∣ p.choose i := hp.dvd_choose_self (by omega) hi.2
      have hmul : p * (p.choose i / p) = p.choose i := Nat.mul_div_cancel' hd
      have hC : (p.choose i : R[X]) = C (p : R) * C ((p.choose i / p : ℕ) : R) := by
        rw [← map_mul, ← Nat.cast_mul, hmul, map_natCast]
      rw [hC]
      ring
    rw [hmid]
    dsimp only [A]
    ring
  have hB2 : B ^ 2 = 0 := by
    have hp2 : (p : R) ^ 2 = 0 := by
      rw [← Nat.cast_pow]
      exact ZMod.natCast_self (p ^ 2)
    dsimp only [B]
    rw [mul_pow, ← map_pow, hp2, map_zero, zero_mul]
  have hA : MulP p A := mulP_add (mulP_one p) (mulP_X_pow p)
  have hBno : NoMulP p B := by
    intro n hn
    dsimp only [B, g]
    rw [coeff_C_mul, finsetSum_coeff]
    have : ∑ i ∈ Ico 1 p, (C ((p.choose i / p : ℕ) : R) * X ^ i).coeff n = 0 := by
      refine Finset.sum_eq_zero ?_
      intro i hi
      simp only [mem_Ico] at hi
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs with heq
      · subst heq
        exact (Nat.not_dvd_of_pos_of_lt hi.1 hi.2 hn).elim
      · simp
    rw [this, mul_zero]
  have hexp : ∀ n : ℕ, ∃ Q : R[X], MulP p Q ∧ (A + B) ^ n = A ^ n + B * Q := by
    intro n
    induction n with
    | zero => exact ⟨0, mulP_zero p, by simp⟩
    | succ n ih =>
      obtain ⟨Q, hQ, heq⟩ := ih
      refine ⟨A ^ n + A * Q, mulP_add (mulP_pow hA n) (mulP_mul hA hQ), ?_⟩
      calc (A + B) ^ (n + 1) = (A + B) * (A + B) ^ n := pow_succ' _ n
        _ = (A + B) * (A ^ n + B * Q) := by rw [heq]
        _ = A ^ (n + 1) + B * (A ^ n + A * Q) + B ^ 2 * Q := by ring
        _ = A ^ (n + 1) + B * (A ^ n + A * Q) := by rw [hB2, zero_mul, add_zero]
  obtain ⟨Q, hQ, hAB⟩ := hexp N
  have hmain : ((1 + (X : R[X])) ^ (p * N)).coeff (p * K) = (A ^ N).coeff (p * K) := by
    rw [pow_mul, h1X, hAB, coeff_add, noMulP_mul_mulP hBno hQ (p * K) (dvd_mul_right p K), add_zero]
  rw [coeff_one_add_X_pow, coeff_one_add_X_pow_p_pow hp.pos] at hmain
  exact hmain

/- ## 4. p-adic descent for `f p e = p^e * ratExpression (p^e)` -/

private lemma padicValNat_pow_sub {p e j : ℕ} [Fact p.Prime] (hj0 : 0 < j) (hje : j < p ^ e) :
    padicValNat p (p ^ e - j) = padicValNat p j ∧ padicValNat p j < e := by
  have hp : p.Prime := Fact.out
  set a := padicValNat p j
  have ha_lt : a < e := by
    by_contra hge
    push Not at hge
    have hd : p ^ a ∣ j := pow_padicValNat_dvd
    have hpe : p ^ e ∣ j := (pow_dvd_pow p hge).trans hd
    have := Nat.le_of_dvd hj0 hpe
    omega
  refine ⟨?_, ha_lt⟩
  have hsub0 : p ^ e - j ≠ 0 := by omega
  have hd_j : p ^ a ∣ j := pow_padicValNat_dvd
  have hd_pe : p ^ a ∣ p ^ e := pow_dvd_pow p ha_lt.le
  have hd_sub : p ^ a ∣ p ^ e - j := Nat.dvd_sub hd_pe hd_j
  have hle : a ≤ padicValNat p (p ^ e - j) :=
    (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hsub0).mp hd_sub
  have hnot : ¬ p ^ (a + 1) ∣ p ^ e - j := by
    intro h1
    have h2 : p ^ (a + 1) ∣ p ^ e := pow_dvd_pow p ha_lt
    have h3 : p ^ (a + 1) ∣ j := by
      have : j = p ^ e - (p ^ e - j) := by omega
      rw [this]
      exact Nat.dvd_sub h2 h1
    have hle' := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hj0.ne').mp h3
    omega
  have hlt : padicValNat p (p ^ e - j) < a + 1 := by
    by_contra hge
    push Not at hge
    exact hnot ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one hsub0).mpr hge)
  omega

private lemma f_step_general {p e r d : ℕ} [Fact p.Prime] (hp2 : 2 < p) (he : 1 ≤ e) (hr : 0 < r)
    (hr_non : r ≤ 2 * e + 2) (hr_mul : r ≤ d + 2)
    (hbab : ∀ j : ℕ, ((p : ℤ) ^ d) ∣ (((p * p ^ e).choose (p * j) : ℤ) - ((p ^ e).choose j : ℤ))) :
    p ^ r ∣ ((p : ℚ) ^ (e + 1) * ratExpression (p ^ (e + 1)) -
      (p : ℚ) ^ e * ratExpression (p ^ e)).num.natAbs := by
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  apply dvd_num_of_mul_two hp2 hr
  have h2eq : 2 * ((p : ℚ) ^ (e + 1) * ratExpression (p ^ (e + 1)) -
        (p : ℚ) ^ e * ratExpression (p ^ e)) =
      2 * (((p ^ (e + 1) : ℕ) : ℚ) * ratExpression (p ^ (e + 1))) -
      2 * (((p ^ e : ℕ) : ℚ) * ratExpression (p ^ e)) := by
    push_cast; ring
  rw [h2eq, pairing_Ico (pow_pos hp0 (e + 1)), pairing_Ico (pow_pos hp0 e)]
  -- Split Ico 1 (p^(e+1)) into multiples and non-multiples of p
  have hpart : Ico 1 (p ^ (e + 1)) =
      (Ico 1 (p ^ (e + 1))).filter (fun k => ¬ p ∣ k) ∪
      (Ico 1 (p ^ e)).image (fun j => p * j) := by
    ext k
    simp only [mem_Ico, mem_union, mem_filter, mem_image]
    constructor
    · intro hk
      by_cases hd : p ∣ k
      · right
        obtain ⟨j, rfl⟩ := hd
        refine ⟨j, ⟨?_, ?_⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos j with rfl | hj
          · simp at hk
          · exact hj
        · rw [pow_succ'] at hk; exact Nat.lt_of_mul_lt_mul_left hk.2
      · left; exact ⟨hk, hd⟩
    · rintro (⟨hk, _⟩ | ⟨j, hj, rfl⟩)
      · exact hk
      · refine ⟨?_, ?_⟩
        · exact Nat.mul_pos hp0 hj.1
        · rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left hj.2 hp0
  have hdisj : Disjoint ((Ico 1 (p ^ (e + 1))).filter (fun k => ¬ p ∣ k))
      ((Ico 1 (p ^ e)).image (fun j => p * j)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [mem_filter] at hk1
    simp only [mem_image] at hk2
    obtain ⟨j, _, rfl⟩ := hk2
    exact hk1.2 (dvd_mul_right p j)
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]
  have hrearr :
      ((p ^ (e + 1) : ℕ) : ℚ) ^ 2 *
        ((∑ k ∈ (Ico 1 (p ^ (e + 1))).filter (fun k => ¬ p ∣ k),
            (1 + ((p ^ (e + 1)).choose k : ℚ)) / ((k : ℚ) * ((p ^ (e + 1) - k : ℕ) : ℚ))) +
          ∑ j ∈ Ico 1 (p ^ e),
            (1 + ((p ^ (e + 1)).choose (p * j) : ℚ)) / (((p * j : ℕ) : ℚ) * ((p ^ (e + 1) - p * j : ℕ) : ℚ))) -
      ((p ^ e : ℕ) : ℚ) ^ 2 *
        ∑ j ∈ Ico 1 (p ^ e), (1 + ((p ^ e).choose j : ℚ)) / ((j : ℚ) * ((p ^ e - j : ℕ) : ℚ)) =
      (∑ k ∈ (Ico 1 (p ^ (e + 1))).filter (fun k => ¬ p ∣ k),
          (p : ℚ) ^ (2 * e + 2) * ((1 + ((p ^ (e + 1)).choose k : ℚ)) / ((k : ℚ) * ((p ^ (e + 1) - k : ℕ) : ℚ)))) +
      (∑ j ∈ Ico 1 (p ^ e),
          (p : ℚ) ^ (2 * e) * ((((p ^ (e + 1)).choose (p * j) : ℤ) - ((p ^ e).choose j : ℤ) : ℚ) /
            ((j : ℚ) * ((p ^ e - j : ℕ) : ℚ)))) := by
    rw [mul_add, add_sub_assoc]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; rw [← pow_mul, show (e + 1) * 2 = 2 * e + 2 by ring]
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [mem_Ico] at hj
      have hpe : p ^ (e + 1) - p * j = p * (p ^ e - j) := by
        rw [pow_succ', Nat.mul_sub_left_distrib]
      rw [hpe]
      have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hsubq : ((p ^ e - j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ^ e - j ≠ 0)
      push_cast
      field_simp [hpq, hjq, hsubq]
      ring
  rw [hrearr]
  apply dvd_num_add hr
  · apply dvd_num_sum hr
    intro k hk
    simp only [mem_filter, mem_Ico] at hk
    have hnum_pos : (0 : ℚ) < 1 + ((p ^ (e + 1)).choose k : ℚ) := by positivity
    have hden_pos : (0 : ℚ) < (k : ℚ) * ((p ^ (e + 1) - k : ℕ) : ℚ) :=
      mul_pos (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast (by omega : 0 < p ^ (e + 1) - k))
    have hnot_sub : ¬ p ∣ p ^ (e + 1) - k := by
      intro hd
      have hpe : p ∣ p ^ (e + 1) := dvd_pow_self p (by omega)
      have : k = p ^ (e + 1) - (p ^ (e + 1) - k) := by omega
      exact hk.2 (this ▸ Nat.dvd_sub hpe hd)
    rw [dvd_num_iff hr]
    right
    rw [padicValRat.mul (pow_ne_zero _ hpq) (div_ne_zero hnum_pos.ne' hden_pos.ne'),
      padicValRat.pow, padicValRat.self hp.one_lt,
      padicValRat.div hnum_pos.ne' hden_pos.ne',
      show (1 + ((p ^ (e + 1)).choose k : ℚ)) = ((1 + (p ^ (e + 1)).choose k : ℕ) : ℚ) by push_cast; rfl,
      show (k : ℚ) * ((p ^ (e + 1) - k : ℕ) : ℚ) = ((k * (p ^ (e + 1) - k) : ℕ) : ℚ) by push_cast; rfl,
      padicValRat.of_nat, padicValRat.of_nat,
      padicValNat.eq_zero_of_not_dvd (hp.dvd_mul.not.mpr (not_or_intro hk.2 hnot_sub))]
    omega
  · apply dvd_num_sum hr
    intro j hj
    simp only [mem_Ico] at hj
    set z : ℤ := ((p ^ (e + 1)).choose (p * j) : ℤ) - ((p ^ e).choose j : ℤ)
    have hzeq : ((((p ^ (e + 1)).choose (p * j) : ℤ) - ((p ^ e).choose j : ℤ) : ℚ)) = (z : ℚ) := by
      simp [z]
    rw [hzeq, dvd_num_iff hr]
    by_cases hz : z = 0
    · left; simp [hz]
    right
    have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hz
    have hden_pos : (0 : ℚ) < (j : ℚ) * ((p ^ e - j : ℕ) : ℚ) :=
      mul_pos (by exact_mod_cast (by omega : 0 < j)) (by exact_mod_cast (by omega : 0 < p ^ e - j))
    have hbab_j : ((p : ℤ) ^ d) ∣ z := by
      simpa only [z, pow_succ'] using hbab j
    have hvz : (d : ℤ) ≤ padicValRat p (z : ℚ) := by
      by_cases hd0 : d = 0
      · subst hd0
        simp only [Nat.cast_zero, padicValRat.of_int]
        exact Nat.cast_nonneg _
      have hdvd : p ^ d ∣ (z : ℚ).num.natAbs := by
        rw [Rat.num_intCast, ← Int.natCast_dvd, Nat.cast_pow]
        exact hbab_j
      exact (val_num_iff hzq (by omega)).mp hdvd
    obtain ⟨hv_sub, hv_lt⟩ := padicValNat_pow_sub (p := p) hj.1 hj.2
    rw [padicValRat.mul (pow_ne_zero _ hpq) (div_ne_zero hzq hden_pos.ne'),
      padicValRat.pow, padicValRat.self hp.one_lt,
      padicValRat.div hzq hden_pos.ne',
      show (j : ℚ) * ((p ^ e - j : ℕ) : ℚ) = ((j * (p ^ e - j) : ℕ) : ℚ) by push_cast; rfl,
      padicValRat.of_nat,
      padicValNat.mul (by omega : j ≠ 0) (by omega : p ^ e - j ≠ 0), hv_sub]
    rw [Nat.cast_add]
    omega

/- ## 5. Simultaneous integer certificate

After n steps the first two entries are n! and n! times the weighted sum.
For each prime p in the interval, the second entry at p minus twice the
first entry at p-1 is (p-1)! times p times ratExpression p. We only need
the forward implication from divisibility of the reduced numerator, so
there is no need to compute any inverses. -/

private noncomputable def harmonicSum (n : ℕ) : ℚ :=
  ∑ k ∈ range n, (2 : ℚ) ^ (k+1) / ((k : ℚ)+1)

private def row (p d b : ℕ) : Bool :=
  decide (p ≤ 300) || (p.gcd (Nat.factorial 24) != 1) ||
    ((2 * d) % (p ^ 4) != b % (p ^ 4))

private def scan : ℕ → ℕ × ℕ × Bool :=
  Nat.rec (motive := fun _ => ℕ × ℕ × Bool) (1, 0, true) fun n s =>
    let b := (n+1) * s.2.1 + s.1 * 2^(n+1)
    ((n+1) * s.1, b, s.2.2 && row (n+1) s.1 b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private lemma scanned : (scan 600).2.2 = true := by decide +kernel

private lemma scan_correct (n : ℕ) :
    (scan n).1 = n.factorial ∧
    ((scan n).2.1 : ℚ) = (n.factorial : ℚ) * harmonicSum n := by
  induction n with
  | zero => simp [scan, harmonicSum]
  | succ n ih =>
    change (n+1) * (scan n).1 = _ ∧
      (((n+1) * (scan n).2.1 + (scan n).1 * 2^(n+1) : ℕ) : ℚ) = _
    rw [ih.1, Nat.factorial_succ]
    refine ⟨rfl, ?_⟩
    push_cast
    rw [ih.2]
    unfold harmonicSum
    rw [sum_range_succ]
    field_simp

private lemma scan_at {n p : ℕ} (hp : p.Prime) (hlo : 300 < p) (hle : p ≤ n)
    (h : (scan n).2.2 = true) :
    ¬ (2 * (p-1).factorial) ≡ (scan p).2.1 [MOD p ^ 4] := by
  induction n with
  | zero => omega
  | succ n ih =>
    change ((scan n).2.2 && row (n+1) (scan n).1 (scan (n+1)).2.1) = true at h
    obtain ⟨prev, cur⟩ := Bool.and_eq_true_iff.mp h
    rcases eq_or_lt_of_le hle with rfl | hlt
    · have hcop : (n+1).gcd (Nat.factorial 24) = 1 :=
        (hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)).gcd_eq_one
      have hlarge : ¬ n+1 ≤ 300 := by omega
      simp [row, hlarge, hcop, (scan_correct n).1] at cur
      exact cur
    · exact ih (by omega) prev

private lemma clear_denominator {p : ℕ} [Fact p.Prime] {x : ℚ} {d : ℕ} {a b : ℕ}
    (he : x * (d : ℚ) = (b : ℚ) - a)
    (hd : p ^ 4 ∣ x.num.natAbs) : a ≡ b [MOD p ^ 4] := by
  have hm : p ^ 4 ∣ (x * (d : ℚ)).num.natAbs := by
    rw [dvd_num_iff (by decide)] at hd ⊢
    rcases hd with hx | hx
    · exact Or.inl (by rw [hx, zero_mul])
    by_cases hz : x * (d : ℚ) = 0
    · exact Or.inl hz
    obtain ⟨hx0, hd0⟩ := mul_ne_zero_iff.mp hz
    right
    rw [padicValRat.mul hx0 hd0, padicValRat.of_nat]
    omega
  have he' : x * (d : ℚ) = (((b : ℤ) - a : ℤ) : ℚ) := by push_cast; exact he
  rw [he', Rat.num_intCast] at hm
  exact Nat.modEq_iff_dvd.mpr (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hm))

private lemma prime_layer {p : ℕ} [Fact p.Prime] (hlo : 300 < p) (hle : p ≤ 600) :
    ¬ p ^ 4 ∣ ((p : ℚ) ^ 1 * ratExpression (p ^ 1)).num.natAbs := by
  have hp : p.Prime := Fact.out
  rw [pow_one, pow_one]
  intro hd
  apply scan_at hp hlo hle scanned
  refine clear_denominator (d := (p-1).factorial) ?_ hd
  rw [(scan_correct p).2, ratExpression, if_pos hp.pos]
  have hf : p.factorial = p * (p-1).factorial := by
    simpa [Nat.sub_add_cancel hp.pos] using Nat.factorial_succ (p-1)
  rw [hf]
  unfold harmonicSum
  push_cast
  have h0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  field_simp
  ring

private lemma propagate {p e : ℕ} [Fact p.Prime] (h3 : 3 < p) (he : 1 ≤ e)
    (h : ¬ p ^ 4 ∣ ((p : ℚ) ^ e * ratExpression (p ^ e)).num.natAbs) :
    ¬ p ^ 4 ∣ ((p : ℚ) ^ (e+1) * ratExpression (p ^ (e+1))).num.natAbs := by
  have hp : p.Prime := Fact.out
  have step := f_step_general (p := p) (e := e) (r := 4) (d := 2)
    (by omega) he (by decide) (by omega) (by decide) (fun j => babbage_sq hp (p ^ e) j)
  exact not_dvd_num_of_diff (by decide) step h

end PrimePowerInterval

open PrimePowerInterval in
theorem OMA.solution : OMA.R_OeisA108866_conjecture_R2_H1_R1_H2_R1.H1 := by
  intro p hlo hle hp h3
  let : Fact p.Prime := ⟨hp⟩
  have h2 := propagate (p := p) (e := 1) h3 (by decide) (prime_layer hlo hle)
  have hc := propagate (p := p) (e := 2) h3 (by decide) h2
  refine ⟨3, by decide, ?_, hc⟩
  intro e he he'
  have : e = 2 := by omega
  subst e
  exact not_dvd_num_mono (by decide : 4 ≤ 3 * 2) h2
