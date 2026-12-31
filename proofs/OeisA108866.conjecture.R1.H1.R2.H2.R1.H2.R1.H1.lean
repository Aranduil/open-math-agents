import OMAReductions.R_OeisA108866_conjecture_R1_H1_R2_H2_R1_H2_R1

-- Step OeisA108866.conjecture.R1.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA108866.conjecture.R1.H1.R2.H2.R1.H2.R1
-- Credit: @huurou
-- Source: proofs/OeisA108866.conjecture.R2.H1.R1.H1.lean (commit 30380e0dd86a6c936e84e3e18d49b35bc87eed35)
-- Credit: @seionwon

namespace OMA_OeisA108866_R1_H1_R2_H2_R1_H2_R1_H1

open Finset Polynomial OeisA108866

/-! ## 1. p-adic valuation helpers -/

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

/-! ## 2. Pairing identity for `ratExpression` -/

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

/-! ## 3. Polynomial congruences for `C(p*N, p*K) - C(N, K)` -/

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
    simp only [pow_zero, one_pow, mul_one, one_mul, Nat.choose_zero_right, Nat.choose_self,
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
    rw [coeff_C_mul, finset_sum_coeff]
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

/-! ## 4. p-adic descent for `f p e = p^e * ratExpression (p^e)` -/

private lemma padicValNat_pow_sub {p e j : ℕ} [Fact p.Prime] (hj0 : 0 < j) (hje : j < p ^ e) :
    padicValNat p (p ^ e - j) = padicValNat p j ∧ padicValNat p j < e := by
  have hp : p.Prime := Fact.out
  set a := padicValNat p j
  have ha_lt : a < e := by
    by_contra hge
    push_neg at hge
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
    push_neg at hge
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

/-! ## 5. Exact modular rational evaluation (`ResM`) and kernel checkers -/

private def ResM (M : ℕ) (x : ℚ) (z : ZMod M) : Prop :=
  Nat.Coprime x.den M ∧ (x.num : ZMod M) = z * (x.den : ZMod M)

private lemma resM_not_dvd {p r : ℕ} {x : ℚ} {z : ZMod (p ^ r)}
    (h : ResM (p ^ r) x z) (hz : z ≠ 0) : ¬ p ^ r ∣ x.num.natAbs := by
  intro hdvd
  have hnum0 : (x.num : ZMod (p ^ r)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast (Int.natCast_dvd.mpr hdvd)
  have hmul : z * (x.den : ZMod (p ^ r)) = 0 := by rw [← h.2, hnum0]
  have hunit : IsUnit (x.den : ZMod (p ^ r)) := by
    have : ((ZMod.unitOfCoprime x.den h.1 : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) = (x.den : ZMod (p ^ r)) :=
      ZMod.coe_unitOfCoprime x.den h.1
    rw [← this]
    exact Units.isUnit _
  exact hz (hunit.mul_left_eq_zero.mp hmul)

private lemma resM_nat {M : ℕ} (n : ℕ) : ResM M (n : ℚ) (n : ZMod M) := by
  refine ⟨by simp, by simp⟩

private lemma resM_add {M : ℕ} {x y : ℚ} {a b : ZMod M}
    (hx : ResM M x a) (hy : ResM M y b) : ResM M (x + y) (a + b) := by
  have hcop_prod : (x.den * y.den).Coprime M := hx.1.mul_left hy.1
  have hcop_sum : (x + y).den.Coprime M :=
    Nat.Coprime.coprime_dvd_left (Rat.add_den_dvd x y) hcop_prod
  refine ⟨hcop_sum, ?_⟩
  have hrat : (x + y : ℚ) = ((x.num * y.den + y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    have hx' : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    have hy' : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    have hxd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have hyd : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
    conv_lhs => rw [hx', hy']
    push_cast
    field_simp [hxd, hyd]
  have hcross : (x + y).num * (x.den * y.den : ℤ) =
      (x.num * y.den + y.num * x.den) * ((x + y).den : ℤ) := by
    have hxy : (x + y : ℚ) = ((x + y).num : ℚ) / ((x + y).den : ℚ) := (Rat.num_div_den (x + y)).symm
    have h1 : ((x + y).num : ℚ) / ((x + y).den : ℚ) =
        ((x.num * y.den + y.num * x.den : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
      rw [← hxy, hrat]
    have hd1 : ((x + y).den : ℚ) ≠ 0 := by exact_mod_cast (x + y).den_nz
    have hd2 : ((x.den * y.den : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_ne_zero x.den_nz y.den_nz)
    have h2 : ((x + y).num : ℚ) * ((x.den * y.den : ℕ) : ℚ) =
        ((x.num * y.den + y.num * x.den : ℤ) : ℚ) * ((x + y).den : ℚ) := by
      field_simp [hd1, hd2] at h1
      linarith
    exact_mod_cast h2
  have hz := congrArg (Int.cast (R := ZMod M)) hcross
  push_cast at hz
  rw [hx.2, hy.2] at hz
  have hEq : ((x + y).num : ZMod M) * ((x.den * y.den : ℕ) : ZMod M) =
      ((a + b) * ((x + y).den : ZMod M)) * ((x.den * y.den : ℕ) : ZMod M) := by
    push_cast
    linear_combination hz
  have hunit : IsUnit ((x.den * y.den : ℕ) : ZMod M) := by
    rw [← ZMod.coe_unitOfCoprime (x.den * y.den) hcop_prod]
    exact Units.isUnit _
  exact hunit.mul_right_cancel hEq

/-! ## 6. Fast kernel computation for `300 < p ≤ 600` -/

private def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | d + 1, base, e =>
    if e = 0 then 1 % m
    else
      let h := powMod m d base (e / 2)
      let sq := (h * h) % m
      if e % 2 = 1 then (sq * base) % m else sq

private lemma powMod_eq (m d base e : ℕ) (he : e < 2 ^ d) :
    powMod m d base e = base ^ e % m := by
  induction d generalizing e with
  | zero =>
    have : e = 0 := by omega
    subst this; simp [powMod]
  | succ d ih =>
    unfold powMod
    by_cases h0 : e = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ d := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      rw [ih (e / 2) hdiv]
      have hsq : base ^ (e / 2) % m * (base ^ (e / 2) % m) % m = base ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [Nat.mod_mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]
      · simp only [hodd, ↓reduceIte]
        rw [show 2 * (e / 2) = e by omega]

private def invP3 (p k : ℕ) : ℕ :=
  let p2 := p * p
  let p3 := p2 * p
  let x0 := powMod p 10 k (p - 2)
  let x1 := (x0 * (2 + p2 - (k * x0) % p2)) % p2
  (x1 * (2 + p3 - (k * x1) % p3)) % p3

/-- Returns `(ok, sum mod p^3)` for `k ∈ [lo, lo + 2^d) ∩ [1, p)`. -/
private def sumTerms (p : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, k =>
    if 1 ≤ k ∧ k < p then
      let p3 := p * p * p
      let u := invP3 p k
      if (k * u) % p3 = 1 then (true, (powMod p3 10 2 k * u) % p3)
      else (false, 0)
    else (true, 0)
  | d + 1, lo =>
    let r1 := sumTerms p d lo
    if !r1.1 then (false, 0)
    else
      let r2 := sumTerms p d (lo + 2 ^ d)
      if !r2.1 then (false, 0)
      else (true, (r1.2 + r2.2) % (p * p * p))

private lemma sumTerms_sound (p : ℕ) (hp : p.Prime) (hp600 : p ≤ 600) (d lo : ℕ) :
    let res := sumTerms p d lo
    res.1 = true →
    ResM (p ^ 4)
      ((p : ℚ) * ∑ k ∈ (Ico lo (lo + 2 ^ d)).filter (fun k => 1 ≤ k ∧ k < p), (2 : ℚ) ^ k / (k : ℚ))
      ((p * res.2 : ℕ) : ZMod (p ^ 4)) := by
  induction d generalizing lo with
  | zero =>
    dsimp only [sumTerms]
    intro hok
    have hp3eq : p * p * p = p ^ 3 := by ring
    have hp4eq : p ^ 4 = p * p ^ 3 := by ring
    simp only [pow_zero, Nat.Ico_succ_singleton, Finset.filter_singleton]
    by_cases hk : 1 ≤ lo ∧ lo < p
    · simp only [hk, and_self, ↓reduceIte, Finset.sum_singleton] at hok ⊢
      by_cases hinv : (lo * invP3 p lo) % (p * p * p) = 1
      · simp only [hinv, ↓reduceIte] at hok ⊢
        set u := invP3 p lo
        have hcop4 : lo.Coprime (p ^ 4) :=
          ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk.1 hk.2)).symm).pow_right 4
        have hu1 : (lo * u) % p ^ 3 = 1 := by rwa [← hp3eq]
        have hdiv : ResM (p ^ 4) ((p : ℚ) * ((2 : ℚ) ^ lo / (lo : ℚ)))
            ((p * ((powMod (p * p * p) 10 2 lo * u) % (p * p * p)) : ℕ) : ZMod (p ^ 4)) := by
          have hrew : (p : ℚ) * ((2 : ℚ) ^ lo / (lo : ℚ)) = ((p * 2 ^ lo : ℕ) : ℚ) / (lo : ℚ) := by
            push_cast; ring
          rw [hrew]
          have hdvd : ((((p * 2 ^ lo : ℕ) : ℚ) / (lo : ℚ)).den : ℤ) ∣ (lo : ℤ) := by
            simpa [Rat.divInt_eq_div] using Rat.den_dvd ((p * 2 ^ lo : ℕ) : ℤ) (lo : ℤ)
          refine ⟨Nat.Coprime.coprime_dvd_left (by exact_mod_cast hdvd) hcop4, ?_⟩
          have hcross : (((p * 2 ^ lo : ℕ) : ℚ) / (lo : ℚ)).num * (lo : ℤ) =
              ((p * 2 ^ lo : ℕ) : ℤ) * ((((p * 2 ^ lo : ℕ) : ℚ) / (lo : ℚ)).den : ℤ) := by
            have h1 := Rat.num_div_den (((p * 2 ^ lo : ℕ) : ℚ) / (lo : ℚ))
            have hd1 : ((((p * 2 ^ lo : ℕ) : ℚ) / (lo : ℚ)).den : ℚ) ≠ 0 := by
              exact_mod_cast (((p * 2 ^ lo : ℕ) : ℚ) / (lo : ℚ)).den_nz
            have hd2 : (lo : ℚ) ≠ 0 := by exact_mod_cast (by omega : lo ≠ 0)
            have h2 : ((((p * 2 ^ lo : ℕ) : ℚ) / (lo : ℚ)).num : ℚ) * (lo : ℚ) =
                ((p * 2 ^ lo : ℕ) : ℚ) * ((((p * 2 ^ lo : ℕ) : ℚ) / (lo : ℚ)).den : ℚ) := by
              field_simp [hd1, hd2] at h1
              linarith
            exact_mod_cast h2
          have hz := congrArg (Int.cast (R := ZMod (p ^ 4))) hcross
          simp only [Int.cast_mul, Int.cast_natCast] at hz
          have hpm : ((p * ((powMod (p * p * p) 10 2 lo * u) % (p * p * p)) : ℕ) : ZMod (p ^ 4)) * (lo : ZMod (p ^ 4)) =
              ((p * 2 ^ lo : ℕ) : ZMod (p ^ 4)) := by
            rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
            have hpow : powMod (p * p * p) 10 2 lo = 2 ^ lo % (p ^ 3) := by
              rw [hp3eq]; exact powMod_eq (p ^ 3) 10 2 lo (by omega)
            rw [hpow, hp3eq, hp4eq]
            have hmod3 : ((2 ^ lo % p ^ 3 * u) % p ^ 3 * lo) % p ^ 3 = 2 ^ lo % p ^ 3 := by
              rw [Nat.mod_mul_mod, mul_assoc, Nat.mul_mod, mul_comm u lo, hu1, mul_one,
                Nat.mod_mod, Nat.mod_mod]
            rw [mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod3]
          have hEq : ((((p * 2 ^ lo : ℕ) : ℚ) / (lo : ℚ)).num : ZMod (p ^ 4)) * (lo : ZMod (p ^ 4)) =
              (((p * ((powMod (p * p * p) 10 2 lo * u) % (p * p * p)) : ℕ) : ZMod (p ^ 4)) *
                ((((p * 2 ^ lo : ℕ) : ℚ) / (lo : ℚ)).den : ZMod (p ^ 4))) * (lo : ZMod (p ^ 4)) := by
            rw [hz, ← hpm]
            ring
          have hunit : IsUnit (lo : ZMod (p ^ 4)) := by
            rw [← ZMod.coe_unitOfCoprime lo hcop4]
            exact Units.isUnit _
          exact hunit.mul_right_cancel hEq
        exact hdiv
      · simp [hinv] at hok
    · simp only [hk, ↓reduceIte, Finset.sum_empty, mul_zero]
      simpa only [Nat.cast_zero, mul_zero] using resM_nat (M := p ^ 4) 0
  | succ d ih =>
    dsimp only [sumTerms]
    intro hok
    set r1 := sumTerms p d lo
    by_cases h1 : r1.1 = true
    · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      set r2 := sumTerms p d (lo + 2 ^ d)
      by_cases h2 : r2.1 = true
      · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        have ih1 := ih lo h1
        have ih2 := ih (lo + 2 ^ d) h2
        have hsplit : Ico lo (lo + 2 ^ (d + 1)) =
            Ico lo (lo + 2 ^ d) ∪ Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) := by
          ext x; simp only [mem_Ico, mem_union]
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega
        have hdisj : Disjoint (Ico lo (lo + 2 ^ d)) (Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Ico] at hx1 hx2; omega
        rw [hsplit, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj), mul_add]
        have hadd := resM_add ih1 ih2
        have hzeq : ((p * r1.2 : ℕ) : ZMod (p ^ 4)) + ((p * r2.2 : ℕ) : ZMod (p ^ 4)) =
            ((p * ((r1.2 + r2.2) % (p * p * p)) : ℕ) : ZMod (p ^ 4)) := by
          rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
          rw [show p * r1.2 + p * r2.2 = p * (r1.2 + r2.2) by ring,
            show p * p * p = p ^ 3 by ring, show p ^ 4 = p * p ^ 3 by ring,
            Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
        rwa [hzeq] at hadd
      · simp [h2] at hok
    · simp [h1] at hok

private def checkPrimeP (p : ℕ) : Bool :=
  let res := sumTerms p 10 0
  if !res.1 then false
  else
    let p4 := p * p * p * p
    let val := (powMod p4 10 2 p + p4 - 2 + p * res.2) % p4
    decide (val ≠ 0)

private lemma checkPrimeP_sound (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (hp600 : p ≤ 600)
    (hc : checkPrimeP p = true) :
    ¬ p ^ 4 ∣ ((p : ℚ) ^ 1 * ratExpression (p ^ 1)).num.natAbs := by
  unfold checkPrimeP at hc
  dsimp only at hc
  set res := sumTerms p 10 0
  by_cases hok : res.1 = true
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hc
    have hsum := sumTerms_sound p hp hp600 10 0 hok
    have hfilt : (Ico 0 (0 + 2 ^ 10)).filter (fun k => 1 ≤ k ∧ k < p) = Ico 1 p := by
      ext k; simp only [mem_filter, mem_Ico]; omega
    rw [hfilt] at hsum
    have hfeq : (p : ℚ) ^ 1 * ratExpression (p ^ 1) =
        (((2 ^ p - 2 : ℕ) : ℚ)) + (p : ℚ) * ∑ k ∈ Ico 1 p, (2 : ℚ) ^ k / (k : ℚ) := by
      simp only [pow_one, ratExpression, if_pos hp.pos]
      have hsplit : ∑ i ∈ range p, (2 : ℚ) ^ (i + 1) / ((i : ℚ) + 1) =
          (∑ k ∈ Ico 1 p, (2 : ℚ) ^ k / (k : ℚ)) + (2 : ℚ) ^ p / (p : ℚ) := by
        have hpm : p = (p - 1) + 1 := by omega
        conv_lhs => rw [hpm, sum_range_succ]
        have hlast : ((p - 1 : ℕ) : ℚ) + 1 = (p : ℚ) := by
          rw [Nat.cast_sub hp.pos]; push_cast; ring
        rw [← hpm, hlast]
        congr 1
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_range] at hi; simp only [mem_Ico]; omega
        · intro a _ b _ h; omega
        · intro k hk; simp only [mem_Ico] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
        · intro i _; simp only [Nat.cast_add, Nat.cast_one]
      have h2le : 2 ≤ 2 ^ p := Nat.le_self_pow hp.ne_zero 2
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [hsplit, Nat.cast_sub h2le]
      push_cast
      field_simp [hpq]
      ring
    rw [hfeq]
    have hres := resM_add (resM_nat (M := p ^ 4) (2 ^ p - 2)) hsum
    apply resM_not_dvd hres
    intro hz0
    apply hc
    have hp4eq : p * p * p * p = p ^ 4 := by ring
    rw [hp4eq]
    have hpow : powMod (p ^ 4) 10 2 p = 2 ^ p % p ^ 4 := powMod_eq (p ^ 4) 10 2 p (by omega)
    rw [hpow]
    have h2le : 2 ≤ 2 ^ p := Nat.le_self_pow hp.ne_zero 2
    have h2le4 : 2 ≤ p ^ 4 := by
      have : 2 ≤ p := hp.two_le
      have : p ≤ p ^ 4 := Nat.le_self_pow (by omega) p
      omega
    have hmod0 : ((2 ^ p - 2) + p * res.2) % p ^ 4 = 0 := by
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at hz0
      exact Nat.mod_eq_zero_of_dvd hz0
    have hsame : (2 ^ p % p ^ 4 + p ^ 4 - 2 + p * res.2) % p ^ 4 =
        ((2 ^ p - 2) + p * res.2) % p ^ 4 := by
      rw [← ZMod.natCast_eq_natCast_iff']
      have h1 : ((2 ^ p % p ^ 4 + p ^ 4 - 2 : ℕ) : ZMod (p ^ 4)) =
          ((2 ^ p - 2 : ℕ) : ZMod (p ^ 4)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_self, add_zero,
          Nat.cast_sub h2le]
      push_cast
      rw [h1]
    rw [hsame, hmod0]
  · simp [hok] at hc

private def hasDivUpto (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, d =>
    if d ≥ n then false
    else if n % d = 0 then true
    else hasDivUpto n k (d + 1)

private lemma hasDivUpto_sound (n k d : ℕ) (hd : 2 ≤ d) (h : hasDivUpto n k d = true) :
    ¬ n.Prime := by
  induction k generalizing d with
  | zero => simp [hasDivUpto] at h
  | succ k ih =>
    unfold hasDivUpto at h
    by_cases h1 : d ≥ n
    · simp [h1] at h
    simp only [h1, ↓reduceIte] at h
    by_cases h2 : n % d = 0
    · intro hp
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h2) with rfl | rfl <;> omega
    · simp only [h2, ↓reduceIte] at h
      exact ih (d + 1) (by omega) h

private def checkN (n : ℕ) : Bool :=
  if n ≤ 300 ∨ 600 < n then true
  else if hasDivUpto n 24 2 then true
  else checkPrimeP n

private def allRange : ℕ → ℕ → Bool
  | 0, n => checkN n
  | d + 1, lo => allRange d lo && allRange d (lo + 2 ^ d)

private lemma allRange_sound (d lo : ℕ) (h : allRange d lo = true) :
    ∀ n, lo ≤ n → n < lo + 2 ^ d → checkN n = true := by
  induction d generalizing lo with
  | zero =>
    intro n h1 h2; simp only [pow_zero] at h2
    have : n = lo := by omega
    subst this; exact h
  | succ d ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro n h1 h2
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hmid : n < lo + 2 ^ d
    · exact ih lo h.1 n h1 hmid
    · exact ih (lo + 2 ^ d) h.2 n (by omega) (by omega)

private lemma range_ok_0 : allRange 4 301 = true := by rfl
private lemma range_ok_1 : allRange 4 317 = true := by rfl
private lemma range_ok_2 : allRange 4 333 = true := by rfl
private lemma range_ok_3 : allRange 4 349 = true := by rfl
private lemma range_ok_4 : allRange 4 365 = true := by rfl
private lemma range_ok_5 : allRange 4 381 = true := by rfl
private lemma range_ok_6 : allRange 4 397 = true := by rfl
private lemma range_ok_7 : allRange 4 413 = true := by rfl
private lemma range_ok_8 : allRange 4 429 = true := by rfl
private lemma range_ok_9 : allRange 4 445 = true := by rfl
private lemma range_ok_10 : allRange 4 461 = true := by rfl
private lemma range_ok_11 : allRange 4 477 = true := by rfl
private lemma range_ok_12 : allRange 4 493 = true := by rfl
private lemma range_ok_13 : allRange 4 509 = true := by rfl
private lemma range_ok_14 : allRange 4 525 = true := by rfl
private lemma range_ok_15 : allRange 4 541 = true := by rfl
private lemma range_ok_16 : allRange 4 557 = true := by rfl
private lemma range_ok_17 : allRange 4 573 = true := by rfl
private lemma range_ok_18 : allRange 4 589 = true := by rfl

private lemma checkN_all (n : ℕ) (hlo : 300 < n) (hhi : n ≤ 600) : checkN n = true := by
  by_cases h0 : n < 317
  · exact allRange_sound 4 301 range_ok_0 n (by omega) (by omega)
  · by_cases h1 : n < 333
    · exact allRange_sound 4 317 range_ok_1 n (by omega) (by omega)
    · by_cases h2 : n < 349
      · exact allRange_sound 4 333 range_ok_2 n (by omega) (by omega)
      · by_cases h3 : n < 365
        · exact allRange_sound 4 349 range_ok_3 n (by omega) (by omega)
        · by_cases h4 : n < 381
          · exact allRange_sound 4 365 range_ok_4 n (by omega) (by omega)
          · by_cases h5 : n < 397
            · exact allRange_sound 4 381 range_ok_5 n (by omega) (by omega)
            · by_cases h6 : n < 413
              · exact allRange_sound 4 397 range_ok_6 n (by omega) (by omega)
              · by_cases h7 : n < 429
                · exact allRange_sound 4 413 range_ok_7 n (by omega) (by omega)
                · by_cases h8 : n < 445
                  · exact allRange_sound 4 429 range_ok_8 n (by omega) (by omega)
                  · by_cases h9 : n < 461
                    · exact allRange_sound 4 445 range_ok_9 n (by omega) (by omega)
                    · by_cases h10 : n < 477
                      · exact allRange_sound 4 461 range_ok_10 n (by omega) (by omega)
                      · by_cases h11 : n < 493
                        · exact allRange_sound 4 477 range_ok_11 n (by omega) (by omega)
                        · by_cases h12 : n < 509
                          · exact allRange_sound 4 493 range_ok_12 n (by omega) (by omega)
                          · by_cases h13 : n < 525
                            · exact allRange_sound 4 509 range_ok_13 n (by omega) (by omega)
                            · by_cases h14 : n < 541
                              · exact allRange_sound 4 525 range_ok_14 n (by omega) (by omega)
                              · by_cases h15 : n < 557
                                · exact allRange_sound 4 541 range_ok_15 n (by omega) (by omega)
                                · by_cases h16 : n < 573
                                  · exact allRange_sound 4 557 range_ok_16 n (by omega) (by omega)
                                  · by_cases h17 : n < 589
                                    · exact allRange_sound 4 573 range_ok_17 n (by omega) (by omega)
                                    · exact allRange_sound 4 589 range_ok_18 n (by omega) (by omega)

end OMA_OeisA108866_R1_H1_R2_H2_R1_H2_R1_H1

open OeisA108866 OMA_OeisA108866_R1_H1_R2_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_OeisA108866_conjecture_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro p e hp300 hp600 hp _ _ hv2 _
  have : Fact p.Prime := ⟨hp⟩
  have hcn := checkN_all p hp300 hp600
  unfold checkN at hcn
  have hnot1 : ¬ (p ≤ 300 ∨ 600 < p) := by omega
  simp only [hnot1, ↓reduceIte] at hcn
  have hnotdiv : hasDivUpto p 24 2 = false := by
    by_contra h
    have ht : hasDivUpto p 24 2 = true := by cases h' : hasDivUpto p 24 2 <;> simp_all
    exact hasDivUpto_sound p 24 2 (by omega) ht hp
  simp only [hnotdiv, Bool.false_eq_true, ↓reduceIte] at hcn
  have h1 := checkPrimeP_sound p hp (by omega) hp600 hcn
  have hstep1 := f_step_general (p := p) (e := 1) (r := 4) (d := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (fun j => babbage_sq hp (p ^ 1) j)
  have h2 := not_dvd_num_of_diff (by omega) hstep1 h1
  have hne : ratExpression (p ^ 2) ≠ 0 := by
    intro h0
    rw [h0] at hv2
    simp at hv2
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hprod_ne : (p : ℚ) ^ 2 * ratExpression (p ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hpq) hne
  have hval : (4 : ℤ) ≤ padicValRat p ((p : ℚ) ^ 2 * ratExpression (p ^ 2)) := by
    rw [padicValRat.mul (pow_ne_zero 2 hpq) hne, padicValRat.pow, padicValRat.self hp.one_lt]
    simp only [Nat.cast_ofNat, mul_one]
    omega
  exact False.elim (h2 ((val_num_iff hprod_ne (by omega : 0 < 4)).mpr hval))
