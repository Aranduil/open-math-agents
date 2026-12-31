import OMAReductions.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Step OeisA245211.conjecture.R3.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2. For a fixed point with least prime `p = n.minFac > 433` and
`τ(n) ≤ 2(p - 1)`, every exponent is below `(3ω + 4)^(2ω)`, `ω = ω(n)` (`exp_bound`, uniform in `ω`).

Write `F(x) = ∑_{d ∣ x} d τ(d)` (multiplicative); a fixed point has `F(n) = (τ + 1) n`. For any set `I`
of primes of `n` and `A ⊆ I`, `gen_nat` bounds either the least prime outside `I` or some nonempty
part of the prime powers in `I \ A`, in terms of `τ`, `∏_I p^2` and `∏_A p^e`. With `τ ≤ P^2`,
`3ω + 1 ≤ P^2` and `2^(|I|+1) ≤ P^2` (all from `2^ω ≤ τ ≤ 2(P - 1)`), each step multiplies the
current degree `D` (everything bounded so far is `< P^D`) into at most `4 + 3ωD`; after `2ω` steps
every prime power `p^e < P^D` with `D ≤ (3ω + 4)^(2ω)`, and `e < D` since `p ≥ P`.

The two children keep the leaf's hypotheses, add this bound, and split on the exponent of the least
prime modulo 4 (it is `0` or `2` here, as every exponent is even). With the leaf's `p ≤ ω(τ + 1)` the bound makes `n` at most an
explicit function of `ω`. -/

namespace OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open OeisA245211

theorem moment_eq {x : ℕ} (hx : x ≠ 0) :
    (∑ d ∈ x.divisors, d * d.divisors.card) = a x + x * x.divisors.card := by
  conv_lhs => rw [← Nat.insert_self_properDivisors hx, sum_insert Nat.self_notMem_properDivisors]
  simp [a, add_comm]

theorem full_mul {m n : ℕ} (h : m.Coprime n) :
    (∑ d ∈ (m * n).divisors, d * d.divisors.card) =
    (∑ d ∈ m.divisors, d * d.divisors.card) * ∑ d ∈ n.divisors, d * d.divisors.card := by
  rw [h.divisors_mul, sum_map]
  change (∑ x ∈ (m.divisors ×ˢ n.divisors).attach,
    x.val.1 * x.val.2 * (x.val.1 * x.val.2).divisors.card) = _
  rw [sum_attach (f := fun x : ℕ × ℕ => x.1 * x.2 * (x.1 * x.2).divisors.card)]
  rw [sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

theorem card_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

theorem full_prime_pow {r e : ℕ} (hr : r.Prime) :
    (∑ d ∈ (r ^ e).divisors, d * d.divisors.card) =
    ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j := by
  rw [Nat.divisors_prime_pow hr, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro j _
  simp [card_pow hr j, mul_comm]

theorem sum_closed (r e : ℕ) :
    ((r : ℤ) - 1) ^ 2 * (((∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j : ℕ)) : ℤ) =
      (r : ℤ) ^ e * (((e : ℤ) + 1) * ((r : ℤ) - 1) ^ 2 + (e : ℤ) * ((r : ℤ) - 1) - 1) + 1 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    rw [mul_add, ih]
    ring

/-- `F(r^e) ≡ 1 (mod r)`. -/
theorem sum_mod (r e : ℕ) : ∃ M, ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j = r * M + 1 := by
  refine ⟨∑ j ∈ Finset.range e, (j + 2) * r ^ j, ?_⟩
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, zero_add, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring


/-- `(p-1) F(p^e) < p^e ((e+1)(p-1) + e)` from the closed form, for `p^e ≥ 2`. -/
theorem f_upper (p e U Fp : ℤ) (hp : 2 ≤ p) (hU : 2 ≤ U)
    (h1 : (p - 1) ^ 2 * Fp = U * ((e + 1) * (p - 1) ^ 2 + e * (p - 1) - 1) + 1) :
    (p - 1) * Fp < U * ((e + 1) * (p - 1) + e) := by
  have hP : 0 < p - 1 := by linarith
  have h2 : (p - 1) * ((p - 1) * Fp) < (p - 1) * (U * ((e + 1) * (p - 1) + e)) := by
    have : (p - 1) * ((p - 1) * Fp) = (p - 1) * (U * ((e + 1) * (p - 1) + e)) - U + 1 := by
      linear_combination h1
    linarith
  exact lt_of_mul_lt_mul_left h2 hP.le


/-- `(M - |s|) ∏ (A i + 1) ≤ M ∏ A i` when every `A i ≥ M ≥ 0`. -/
theorem key_prod (s : Finset ℕ) (A : ℕ → ℤ) (M : ℤ) (hM : 0 ≤ M) (hA : ∀ i ∈ s, M ≤ A i) :
    (M - s.card) * ∏ i ∈ s, (A i + 1) ≤ M * ∏ i ∈ s, A i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hAj := hA j (Finset.mem_insert_self j s)
    have ih' := ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (A i + 1) := Finset.prod_nonneg (fun i hi => by
      have := hA i (Finset.mem_insert_of_mem hi); linarith)
    have hAj0 : 0 ≤ A j := le_trans hM hAj
    have hk : (0 : ℤ) ≤ s.card := Nat.cast_nonneg _
    have h1 : (M - ((s.card + 1 : ℕ) : ℤ)) * (A j + 1) ≤ (M - s.card) * A j := by
      push_cast; nlinarith only [hAj, hk]
    calc (M - ((s.card + 1 : ℕ) : ℤ)) * ((A j + 1) * ∏ i ∈ s, (A i + 1))
        = ((M - ((s.card + 1 : ℕ) : ℤ)) * (A j + 1)) * ∏ i ∈ s, (A i + 1) := by ring
      _ ≤ ((M - s.card) * A j) * ∏ i ∈ s, (A i + 1) := mul_le_mul_of_nonneg_right h1 hP
      _ = A j * ((M - s.card) * ∏ i ∈ s, (A i + 1)) := by ring
      _ ≤ A j * (M * ∏ i ∈ s, A i) := mul_le_mul_of_nonneg_left ih' hAj0
      _ = M * (A j * ∏ i ∈ s, A i) := by ring

/-- `F` of a product of prime powers over distinct primes is the product of the `F`s. -/
theorem full_prod (s : Finset ℕ) (f : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ d ∈ (∏ p ∈ s, p ^ f p).divisors, d * d.divisors.card) =
      ∏ p ∈ s, ∑ d ∈ (p ^ f p).divisors, d * d.divisors.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hjp : j.Prime := hs j (Finset.mem_insert_self j s)
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hcop : (j ^ f j).Coprime (∏ p ∈ s, p ^ f p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact Nat.coprime_pow_primes _ _ hjp (hs' p hp) (fun h => hj (h ▸ hp))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, full_mul hcop, ih hs']

theorem sum_lower (p k : ℕ) :
    (k + 2) * (p ^ k * p) + (k + 1) * p ^ k ≤ ∑ j ∈ Finset.range (k + 2), (j + 1) * p ^ j := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
  have := Nat.zero_le (∑ j ∈ Finset.range k, (j + 1) * p ^ j)
  linarith

/-- From `F(X) F(R) = T X R`, `F(R) ≥ t R + 1`, `F(R) Q' < t R Q` and the product bound
`(q - 1 - m) Q ≤ (q - 1) Q'`: `N = T X - t F(X) ≥ 1` and `N (q - 1 - m) < m t F(X)`. -/
theorem combine (FX FR T X R t Q Q' q m : ℤ) (hR : 0 < R) (hFX : 0 < FX) (hQ : 0 < Q)
    (hq : 2 ≤ q) (ht : 1 ≤ t) (h1 : FX * FR = T * X * R) (h2 : t * R + 1 ≤ FR)
    (h3 : FR * Q' < t * R * Q) (h4 : (q - 1 - m) * Q ≤ (q - 1) * Q') :
    1 ≤ T * X - t * FX ∧ (T * X - t * FX) * (q - 1 - m) < m * t * FX := by
  obtain ⟨N, hN⟩ : ∃ N, N = T * X - t * FX := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by
    have : FX * (t * R + 1) ≤ FX * FR := mul_le_mul_of_nonneg_left h2 hFX.le
    have e : R * N = FX * FR - FX * (t * R + 1) + FX := by rw [hN, h1]; ring
    have : 0 < R * N := by linarith
    by_contra h; push Not at h
    have : R * N ≤ 0 := by nlinarith only [h, hR]
    linarith
  refine ⟨hN ▸ hN1, ?_⟩
  rw [← hN]
  have h5 : N * Q' < t * FX * (Q - Q') := by
    have : FX * (FR * Q') < FX * (t * R * Q) := mul_lt_mul_of_pos_left h3 hFX
    have e : R * (N * Q' - t * FX * (Q - Q')) = FX * (FR * Q') - FX * (t * R * Q) := by
      rw [hN]; linear_combination (-Q') * h1
    have : R * (N * Q' - t * FX * (Q - Q')) < 0 := by linarith
    by_contra h; push Not at h
    have : 0 ≤ R * (N * Q' - t * FX * (Q - Q')) := by nlinarith only [h, hR]
    linarith
  have hq1 : 0 < q - 1 := by linarith
  have h6 : N * ((q - 1) * Q') < t * FX * ((q - 1) * (Q - Q')) := by
    have := mul_lt_mul_of_pos_left h5 hq1
    linarith [this]
  have h7 : (q - 1) * (Q - Q') ≤ m * Q := by linarith
  have htF : 0 ≤ t * FX := by nlinarith only [ht, hFX]
  have h8 : N * ((q - 1 - m) * Q) ≤ N * ((q - 1) * Q') :=
    mul_le_mul_of_nonneg_left h4 (by linarith)
  have h9 : N * (q - 1 - m) * Q < m * t * FX * Q := by
    have : t * FX * ((q - 1) * (Q - Q')) ≤ t * FX * (m * Q) := mul_le_mul_of_nonneg_left h7 htF
    have e1 : N * (q - 1 - m) * Q = N * ((q - 1 - m) * Q) := by ring
    have e2 : m * t * FX * Q = t * FX * (m * Q) := by ring
    linarith
  exact lt_of_mul_lt_mul_right h9 hQ.le

/-- `∏ C ≥ ∏ B + 1` for a nonempty set when every `B i ≥ 1` and `C i ≥ B i + 1`. -/
theorem prod_ge (s : Finset ℕ) (B C : ℕ → ℤ) (hs : s.Nonempty) (hB : ∀ i ∈ s, 1 ≤ B i)
    (hC : ∀ i ∈ s, B i + 1 ≤ C i) : (∏ i ∈ s, B i) + 1 ≤ ∏ i ∈ s, C i := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hBj := hB j (Finset.mem_insert_self j s)
    have hCj := hC j (Finset.mem_insert_self j s)
    have hPB : 1 ≤ ∏ i ∈ s, B i := by
      have : ∀ i ∈ s, (1 : ℤ) ≤ B i := fun i hi => hB i (Finset.mem_insert_of_mem hi)
      exact Finset.one_le_prod this
    have hBC : ∏ i ∈ s, B i ≤ ∏ i ∈ s, C i := by
      apply Finset.prod_le_prod
      · intro i hi; have := hB i (Finset.mem_insert_of_mem hi); linarith
      · intro i hi; have := hC i (Finset.mem_insert_of_mem hi); linarith
    nlinarith only [hBj, hCj, hPB, hBC]
theorem prod_geι {ι : Type*} [DecidableEq ι] (s : Finset ι) (B C : ι → ℤ) (hs : s.Nonempty) (hB : ∀ i ∈ s, 1 ≤ B i)
    (hC : ∀ i ∈ s, B i + 1 ≤ C i) : (∏ i ∈ s, B i) + 1 ≤ ∏ i ∈ s, C i := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hBj := hB j (Finset.mem_insert_self j s)
    have hCj := hC j (Finset.mem_insert_self j s)
    have hPB : 1 ≤ ∏ i ∈ s, B i := by
      have : ∀ i ∈ s, (1 : ℤ) ≤ B i := fun i hi => hB i (Finset.mem_insert_of_mem hi)
      exact Finset.one_le_prod this
    have hBC : ∏ i ∈ s, B i ≤ ∏ i ∈ s, C i := by
      apply Finset.prod_le_prod
      · intro i hi; have := hB i (Finset.mem_insert_of_mem hi); linarith
      · intro i hi; have := hC i (Finset.mem_insert_of_mem hi); linarith
    nlinarith only [hBj, hCj, hPB, hBC]


theorem pigeon {κ : Type*} (W : Finset κ) (w : κ → ℤ) (K : ℤ) (N : ℕ) (hK : 0 ≤ K)
    (hW : W.card ≤ N) (hs : K < ∑ x ∈ W, w x) : ∃ x ∈ W, K < (N : ℤ) * w x := by
  by_contra h
  push Not at h
  have hle : ∑ x ∈ W, (N : ℤ) * w x ≤ W.card • K := Finset.sum_le_card_nsmul _ _ _ h
  rw [← Finset.mul_sum, nsmul_eq_mul] at hle
  have hne : W.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    rw [h0, Finset.sum_empty] at hs; linarith
  have hc : (1 : ℤ) ≤ W.card := by exact_mod_cast hne.card_pos
  have hN : (W.card : ℤ) ≤ N := by exact_mod_cast hW
  have h1 : (W.card : ℤ) * K ≤ N * K := mul_le_mul_of_nonneg_right hN hK
  have h2 : (N : ℤ) * (∑ x ∈ W, w x) ≤ N * K := le_trans hle h1
  have hNpos : (0 : ℤ) < N := by linarith
  have := le_of_mul_le_mul_left h2 hNpos
  linarith

/-- **General step (algebraic core).** Blocks `i ∈ I` with `U_i F_i = X_i G_i + 1`; `A ⊆ I` the
blocks already controlled, `B = I \ A`. If `N = T ∏ X - c ∏ F ≥ 0` (and `N (q-1-m) < m c ∏ F`
when `N ≥ 1`), then either the next prime is bounded or some nonempty part `B \ T'` of `B` is
bounded by the blocks in `A` and the `G`'s. -/
theorem gen_core {ι : Type*} [DecidableEq ι] (I A : Finset ι) (hA : A ⊆ I)
    (X G U F : ι → ℤ) (T c N m q : ℤ)
    (hX : ∀ i ∈ I, 1 ≤ X i) (hG : ∀ i ∈ I, 1 ≤ G i) (hU : ∀ i ∈ I, 1 ≤ U i)
    (hUF : ∀ i ∈ I, U i * F i = X i * G i + 1) (hc : 1 ≤ c)
    (hN : N = T * ∏ i ∈ I, X i - c * ∏ i ∈ I, F i) (hN0 : 0 ≤ N)
    (hNq : 1 ≤ N → 1 ≤ m ∧ N * (q - 1 - m) < m * c * ∏ i ∈ I, F i)
    (hne : (I \ A).Nonempty ∨ 1 ≤ N) :
    (1 ≤ N ∧ (q - 1 - m) * ∏ i ∈ I \ A, X i < 2 * m * c * ∏ i ∈ I, (X i * G i + 1)) ∨
    ∃ SA ⊆ A, ∃ T' ⊆ I \ A, T' ≠ I \ A ∧
      ∏ i ∈ (I \ A) \ T', X i < 2 ^ (I.card + 1) * c * (∏ i ∈ SA, (X i * G i)) *
        ∏ i ∈ T', G i := by
  obtain ⟨B, hBd⟩ : ∃ B, B = I \ A := ⟨_, rfl⟩
  rw [← hBd]
  have hBI : B ⊆ I := hBd ▸ Finset.sdiff_subset
  have hsplit : ∀ g : ι → ℤ, ∏ i ∈ I, g i = (∏ i ∈ B, g i) * ∏ i ∈ A, g i := fun g => by
    rw [hBd, Finset.prod_sdiff hA]
  have hf1 : ∀ i ∈ I, 1 ≤ X i * G i := fun i hi => by
    nlinarith only [hX i hi, hG i hi]
  have hUFp : (∏ i ∈ I, U i) * ∏ i ∈ I, F i = ∏ i ∈ I, (X i * G i + 1) := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl hUF
  have hUpos : 0 < ∏ i ∈ I, U i := Finset.prod_pos (fun i hi => by linarith [hU i hi])
  have hXB : 0 < ∏ i ∈ B, X i := Finset.prod_pos (fun i hi => by linarith [hX i (hBI hi)])
  have hPA : 1 ≤ ∏ i ∈ A, (X i * G i + 1) :=
    Finset.one_le_prod (fun i hi => by linarith [hf1 i (hA hi)])
  have hfB : ∏ i ∈ B, (X i * G i) = (∏ i ∈ B, X i) * ∏ i ∈ B, G i := Finset.prod_mul_distrib
  -- the integer N_A
  have hid : (∏ i ∈ I, U i) * N + c * (∏ i ∈ A, (X i * G i + 1)) *
      ((∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i)) =
      (∏ i ∈ B, X i) * ((∏ i ∈ A, X i) * T * (∏ i ∈ I, U i) -
        c * (∏ i ∈ B, G i) * ∏ i ∈ A, (X i * G i + 1)) := by
    rw [hN, hsplit X]
    have e1 := hsplit (fun i => X i * G i + 1)
    linear_combination (-c) * hUFp - c * e1 - c * (∏ i ∈ A, (X i * G i + 1)) * hfB
  have hDB0 : 0 ≤ (∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i) := by
    have : ∏ i ∈ B, (X i * G i) ≤ ∏ i ∈ B, (X i * G i + 1) :=
      Finset.prod_le_prod (fun i hi => by linarith [hf1 i (hBI hi)])
        (fun i hi => by linarith)
    linarith
  have hM0 : 0 ≤ (∏ i ∈ I, U i) * N := mul_nonneg hUpos.le hN0
  have hLpos : 0 < (∏ i ∈ I, U i) * N + c * (∏ i ∈ A, (X i * G i + 1)) *
      ((∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i)) := by
    rcases hne with hB | hN1
    · rw [← hBd] at hB
      have := prod_geι B (fun i => X i * G i) (fun i => X i * G i + 1) hB
        (fun i hi => hf1 i (hBI hi)) (fun i hi => le_refl _)
      have : 1 ≤ c * (∏ i ∈ A, (X i * G i + 1)) *
          ((∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i)) := by
        have h1 : 1 ≤ c * ∏ i ∈ A, (X i * G i + 1) := by nlinarith only [hc, hPA]
        have h2 : 1 ≤ (∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i) := by linarith
        nlinarith only [h1, h2]
      linarith
    · have : 1 ≤ (∏ i ∈ I, U i) * N := by nlinarith only [hUpos, hN1]
      have : 0 ≤ c * (∏ i ∈ A, (X i * G i + 1)) *
          ((∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i)) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hDB0
      linarith
  have hge : ∏ i ∈ B, X i ≤ (∏ i ∈ I, U i) * N + c * (∏ i ∈ A, (X i * G i + 1)) *
      ((∏ i ∈ B, (X i * G i + 1)) - ∏ i ∈ B, (X i * G i)) := by
    rw [hid] at hLpos ⊢
    have hNA : 0 < (∏ i ∈ A, X i) * T * (∏ i ∈ I, U i) -
        c * (∏ i ∈ B, G i) * ∏ i ∈ A, (X i * G i + 1) := pos_of_mul_pos_right hLpos hXB.le
    nlinarith only [hNA, hXB]
  by_cases hreg : ∏ i ∈ B, X i ≤ 2 * ((∏ i ∈ I, U i) * N)
  · left
    have hN1 : 1 ≤ N := by
      by_contra h
      have : N = 0 := by omega
      rw [this, mul_zero, mul_zero] at hreg; linarith
    obtain ⟨hm1, hNq'⟩ := hNq hN1
    refine ⟨hN1, ?_⟩
    have hRHS : 0 < 2 * m * c * ∏ i ∈ I, (X i * G i + 1) := by
      have : 1 ≤ ∏ i ∈ I, (X i * G i + 1) :=
        Finset.one_le_prod (fun i hi => by linarith [hf1 i hi])
      have h1 : 1 ≤ m * c := by nlinarith only [hm1, hc]
      nlinarith only [h1, this]
    by_cases hs : q - 1 - m ≤ 0
    · nlinarith only [hs, hXB, hRHS]
    · push Not at hs
      have k1 : (q - 1 - m) * ∏ i ∈ B, X i ≤ (q - 1 - m) * (2 * ((∏ i ∈ I, U i) * N)) :=
        mul_le_mul_of_nonneg_left hreg hs.le
      have k2 : (∏ i ∈ I, U i) * (N * (q - 1 - m)) <
          (∏ i ∈ I, U i) * (m * c * ∏ i ∈ I, F i) := mul_lt_mul_of_pos_left hNq' hUpos
      have k3 : (∏ i ∈ I, U i) * (m * c * ∏ i ∈ I, F i) =
          m * c * ∏ i ∈ I, (X i * G i + 1) := by rw [← hUFp]; ring
      have k4 : (q - 1 - m) * (2 * ((∏ i ∈ I, U i) * N)) =
          2 * ((∏ i ∈ I, U i) * (N * (q - 1 - m))) := by ring
      linarith
  · right
    push Not at hreg
    have hbig : ∏ i ∈ B, X i < ∑ x ∈ A.powerset ×ˢ (B.powerset.erase B),
        2 * c * ((∏ i ∈ x.1, (X i * G i)) * ∏ i ∈ x.2, (X i * G i)) := by
      have eA := Finset.prod_add_one (f := fun i => X i * G i) A
      have eB := Finset.prod_add_one (f := fun i => X i * G i) B
      have eE := Finset.sum_erase_eq_sub (f := fun t => ∏ i ∈ t, (X i * G i))
        (Finset.mem_powerset_self B)
      have eP : (∑ x ∈ A.powerset ×ˢ (B.powerset.erase B),
          2 * c * ((∏ i ∈ x.1, (X i * G i)) * ∏ i ∈ x.2, (X i * G i))) =
          2 * c * ((∑ S ∈ A.powerset, ∏ i ∈ S, (X i * G i)) *
            ∑ S ∈ B.powerset.erase B, ∏ i ∈ S, (X i * G i)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum]
      rw [eP, eE, ← eA, ← eB]
      linarith
    have hcard : (A.powerset ×ˢ (B.powerset.erase B)).card ≤ 2 ^ I.card := by
      rw [Finset.card_product, Finset.card_powerset]
      have h1 := Finset.card_erase_le (s := B.powerset) (a := B)
      rw [Finset.card_powerset] at h1
      have h2 : B.card + A.card = I.card := by
        rw [hBd]; exact Finset.card_sdiff_add_card_eq_card hA
      calc 2 ^ A.card * (B.powerset.erase B).card ≤ 2 ^ A.card * 2 ^ B.card :=
            Nat.mul_le_mul_left _ h1
        _ = 2 ^ I.card := by rw [← pow_add, ← h2, add_comm]
    obtain ⟨x, hx, hxlt⟩ := pigeon _ _ _ _ hXB.le hcard hbig
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_erase, Finset.mem_powerset] at hx
    obtain ⟨hSA, hTne, hTB⟩ := hx
    refine ⟨x.1, hSA, x.2, hTB, hTne, ?_⟩
    have hT : ∏ i ∈ x.2, (X i * G i) = (∏ i ∈ x.2, X i) * ∏ i ∈ x.2, G i :=
      Finset.prod_mul_distrib
    have hTpos : 0 < ∏ i ∈ x.2, X i :=
      Finset.prod_pos (fun i hi => by linarith [hX i (hBI (hTB hi))])
    have hsd : ∏ i ∈ B, X i = (∏ i ∈ B \ x.2, X i) * ∏ i ∈ x.2, X i :=
      (Finset.prod_sdiff hTB).symm
    rw [hsd, hT] at hxlt
    have : (∏ i ∈ B \ x.2, X i) * ∏ i ∈ x.2, X i <
        (2 ^ (I.card + 1) * c * (∏ i ∈ x.1, (X i * G i)) * ∏ i ∈ x.2, G i) *
          ∏ i ∈ x.2, X i := by
      have e : ((2 ^ I.card : ℕ) : ℤ) * (2 * c * ((∏ i ∈ x.1, (X i * G i)) *
          ((∏ i ∈ x.2, X i) * ∏ i ∈ x.2, G i))) =
          (2 ^ (I.card + 1) * c * (∏ i ∈ x.1, (X i * G i)) * ∏ i ∈ x.2, G i) *
          ∏ i ∈ x.2, X i := by push_cast; ring
      linarith
    exact lt_of_mul_lt_mul_right this hTpos.le

/-- **General step, any `n`.** For a fixed point, any set `I` of its primes and any `A ⊆ I`
(`B = I \ A`, `J` = the other primes, `c = τ(∏_J p^e)`, `X_i = i^(e_i)`,
`G_i = (e_i+1)(i-1)² + e_i(i-1) - 1`): either the least prime `q` of `J` satisfies
`(q - 1 - |J|) ∏_B X < 2 |J| c ∏_I (X G + 1)`, or some nonempty part `B \ T'` of `B` satisfies
`∏_{B \ T'} X < 2^(|I|+1) c ∏_{SA} X G ∏_{T'} G` for some `SA ⊆ A`. -/
theorem gen_step {n : ℕ} (hn : 1 < n) (hfix : a n = n) (I A : Finset ℕ)
    (hI : I ⊆ n.primeFactors) (hA : A ⊆ I)
    (hne : (I \ A).Nonempty ∨ (n.primeFactors \ I).Nonempty) :
    (∃ q ∈ n.primeFactors \ I, (∀ y ∈ n.primeFactors \ I, q ≤ y) ∧
      ((q : ℤ) - 1 - (n.primeFactors \ I).card) * ∏ i ∈ I \ A, (i : ℤ) ^ n.factorization i <
        2 * (n.primeFactors \ I).card *
          (∏ i ∈ n.primeFactors \ I, ((n.factorization i : ℤ) + 1)) *
          ∏ i ∈ I, ((i : ℤ) ^ n.factorization i *
            (((n.factorization i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 +
              (n.factorization i : ℤ) * ((i : ℤ) - 1) - 1) + 1)) ∨
    ∃ SA ⊆ A, ∃ T' ⊆ I \ A, T' ≠ I \ A ∧
      ∏ i ∈ (I \ A) \ T', (i : ℤ) ^ n.factorization i <
        2 ^ (I.card + 1) * (∏ i ∈ n.primeFactors \ I, ((n.factorization i : ℤ) + 1)) *
          (∏ i ∈ SA, ((i : ℤ) ^ n.factorization i *
            (((n.factorization i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 +
              (n.factorization i : ℤ) * ((i : ℤ) - 1) - 1))) *
          ∏ i ∈ T', (((n.factorization i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 +
              (n.factorization i : ℤ) * ((i : ℤ) - 1) - 1) := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨s, hs⟩ : ∃ s, s = n.primeFactors := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = n.factorization := ⟨_, rfl⟩
  rw [← hs] at hI hne ⊢
  rw [← hv]
  have hsP : ∀ x ∈ s, x.Prime := fun x hx => Nat.prime_of_mem_primeFactors (hs ▸ hx)
  have hsd : ∀ x ∈ s, x ∣ n := fun x hx => Nat.dvd_of_mem_primeFactors (hs ▸ hx)
  have hrep : n = ∏ x ∈ s, x ^ v x := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, hs, hv]
  have hτc : n.divisors.card = ∏ x ∈ s, (v x + 1) := by
    rw [Nat.card_divisors hn0, hs, hv]
  have hm := moment_eq hn0
  rw [hfix] at hm
  have hGf : (∑ d ∈ n.divisors, d * d.divisors.card) =
      ∏ x ∈ s, ∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j := by
    conv_lhs => rw [hrep]
    rw [full_prod s v hsP]
    exact Finset.prod_congr rfl (fun x hx => full_prime_pow (hsP x hx))
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = n.divisors.card := ⟨_, rfl⟩
  have hidN : (∏ x ∈ s, ∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j) = (τ + 1) * n := by
    rw [← hGf, hm, ← hτd]; ring
  have hvpos : ∀ x ∈ s, 1 ≤ v x := by
    intro x hx; rw [hv]; exact (hsP x hx).factorization_pos_of_dvd hn0 (hsd x hx)
  obtain ⟨J, hJd⟩ : ∃ J, J = s \ I := ⟨_, rfl⟩
  rw [← hJd] at hne ⊢
  have hsplit : ∀ g : ℕ → ℤ, ∏ x ∈ s, g x = (∏ x ∈ J, g x) * ∏ x ∈ I, g x := fun g => by
    rw [hJd, Finset.prod_sdiff hI]
  have hJs : ∀ x ∈ J, x ∈ s := fun x hx => (Finset.mem_sdiff.mp (hJd ▸ hx)).1
  have hSP : ∀ x ∈ J, x.Prime := fun x hx => hsP x (hJs x hx)
  have hvposJ : ∀ x ∈ J, 1 ≤ v x := fun x hx => hvpos x (hJs x hx)
  have hIP : ∀ x ∈ I, x.Prime := fun x hx => hsP x (hI hx)
  obtain ⟨FR, hFRd⟩ : ∃ F : ℤ,
      F = ∏ x ∈ J, ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨FI, hFId⟩ : ∃ F : ℤ,
      F = ∏ x ∈ I, ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R : ℤ, R = ∏ x ∈ J, (x : ℤ) ^ v x := ⟨_, rfl⟩
  obtain ⟨XI, hXId⟩ : ∃ R : ℤ, R = ∏ x ∈ I, (x : ℤ) ^ v x := ⟨_, rfl⟩
  obtain ⟨t, htd⟩ : ∃ t : ℤ, t = ∏ x ∈ J, ((v x : ℤ) + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = ∏ x ∈ J, (x : ℤ) := ⟨_, rfl⟩
  obtain ⟨Q', hQ'd⟩ : ∃ Q : ℤ, Q = ∏ x ∈ J, ((x : ℤ) - 1) := ⟨_, rfl⟩
  rw [← htd]
  have h1 : FI * FR = ((τ : ℤ) + 1) * XI * R := by
    have := congrArg (fun z : ℕ => (z : ℤ)) hidN
    simp only [Nat.cast_prod, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
    rw [hsplit] at this
    have hnZ : (n : ℤ) = R * XI := by
      conv_lhs => rw [hrep]
      push_cast; rw [hsplit, hRd, hXId]
    rw [hnZ] at this
    rw [hFId, hFRd]; linear_combination this

  have hXg : ∀ i ∈ I, (1 : ℤ) ≤ (i : ℤ) ^ v i := fun i hi =>
    one_le_pow₀ (by exact_mod_cast (hIP i hi).one_lt.le)
  have hGg : ∀ i ∈ I, (1 : ℤ) ≤ ((v i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 + (v i : ℤ) * ((i : ℤ) - 1) - 1 := by
    intro i hi
    have hp2 : (2 : ℤ) ≤ i := by exact_mod_cast (hIP i hi).two_le
    have he : (1 : ℤ) ≤ v i := by exact_mod_cast hvpos i (hI hi)
    have h1' : (1 : ℤ) ≤ ((i : ℤ) - 1) ^ 2 := by nlinarith only [hp2]
    nlinarith only [h1', he, hp2]
  have hUg : ∀ i ∈ I, (1 : ℤ) ≤ ((i : ℤ) - 1) ^ 2 := by
    intro i hi
    have hp2 : (2 : ℤ) ≤ i := by exact_mod_cast (hIP i hi).two_le
    nlinarith only [hp2]
  have hUFg : ∀ i ∈ I, ((i : ℤ) - 1) ^ 2 *
      ((∑ j ∈ Finset.range (v i + 1), (j + 1) * i ^ j : ℕ) : ℤ) =
      (i : ℤ) ^ v i * (((v i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 + (v i : ℤ) * ((i : ℤ) - 1) - 1) + 1 :=
    fun i _ => sum_closed i (v i)
  by_cases hJne : J.Nonempty
  · obtain ⟨q, hqd⟩ : ∃ q, q = J.min' hJne := ⟨_, rfl⟩
    have hqJ : q ∈ J := hqd ▸ J.min'_mem hJne
    have hqle : ∀ x ∈ J, q ≤ x := fun x hx => hqd ▸ J.min'_le x hx
    have hRpos : 0 < R := by
      rw [hRd]; exact Finset.prod_pos (fun x hx => by
        have : (0 : ℤ) < x := by exact_mod_cast (hSP x hx).pos
        positivity)
    have hQpos : 0 < Q := by
      rw [hQd]; exact Finset.prod_pos (fun x hx => by exact_mod_cast (hSP x hx).pos)
    have hFpos : ∀ (x e : ℕ), (1 : ℤ) ≤ ((∑ j ∈ Finset.range (e + 1), (j + 1) * x ^ j : ℕ) : ℤ) := by
      intro x e
      have : 1 ≤ ∑ j ∈ Finset.range (e + 1), (j + 1) * x ^ j := by
        rw [Finset.sum_range_succ']; simp
      exact_mod_cast this
    have ht1 : 1 ≤ t := by
      rw [htd]; exact Finset.one_le_prod (fun x hx => by
        have : (0 : ℤ) ≤ v x := Nat.cast_nonneg _
        linarith)
    have h2' : t * R + 1 ≤ FR := by
      have hpg := prod_ge J (fun x => ((v x : ℤ) + 1) * (x : ℤ) ^ v x)
        (fun x => ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ)) hJne
        (fun x hx => by
          have : (1 : ℤ) ≤ (x : ℤ) ^ v x := one_le_pow₀ (by exact_mod_cast (hSP x hx).one_lt.le)
          have : (0 : ℤ) ≤ v x := Nat.cast_nonneg _
          nlinarith only [this, ‹(1 : ℤ) ≤ (x : ℤ) ^ v x›])
        (fun x hx => by
          have hv1 := hvposJ x hx
          obtain ⟨k, hk⟩ : ∃ k, v x = k + 1 := ⟨v x - 1, by omega⟩
          have hl := sum_lower x k
          rw [hk, show k + 1 + 1 = k + 2 from rfl]
          have hx1 : 1 ≤ x ^ k := Nat.one_le_pow _ _ (hSP x hx).pos
          have : (k + 2) * x ^ (k + 1) + 1 ≤ ∑ j ∈ Finset.range (k + 2), (j + 1) * x ^ j := by
            rw [pow_succ]
            have : 1 ≤ (k + 1) * x ^ k := by nlinarith only [hx1]
            omega
          have := (Nat.cast_le (α := ℤ)).mpr this
          push_cast at this ⊢
          linarith)
      rw [Finset.prod_mul_distrib, ← htd, ← hRd, ← hFRd] at hpg
      exact hpg
    have h3 : FR * Q' < t * R * Q := by
      have hu : ∀ x ∈ J, ((x : ℤ) - 1) * ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) <
          (x : ℤ) ^ v x * (((v x : ℤ) + 1) * x) := by
        intro x hx
        have hp2 : (2 : ℤ) ≤ x := by exact_mod_cast (hSP x hx).two_le
        have hU : (2 : ℤ) ≤ (x : ℤ) ^ v x := by
          have : (x : ℤ) ≤ (x : ℤ) ^ v x := by
            calc (x : ℤ) = (x : ℤ) ^ 1 := (pow_one _).symm
              _ ≤ (x : ℤ) ^ v x := pow_le_pow_right₀ (by linarith) (hvposJ x hx)
          linarith
        have h := f_upper (x : ℤ) (v x) ((x : ℤ) ^ v x) _ hp2 hU (sum_closed x (v x))
        have hU0 : (0 : ℤ) ≤ (x : ℤ) ^ v x := by positivity
        have : (x : ℤ) ^ v x * (((v x : ℤ) + 1) * ((x : ℤ) - 1) + v x) ≤
            (x : ℤ) ^ v x * (((v x : ℤ) + 1) * x) :=
          mul_le_mul_of_nonneg_left (by linarith) hU0
        linarith
      have hpos : ∀ x ∈ J, 0 < ((x : ℤ) - 1) *
          ((∑ j ∈ Finset.range (v x + 1), (j + 1) * x ^ j : ℕ) : ℤ) := by
        intro x hx
        have hp2 : (2 : ℤ) ≤ x := by exact_mod_cast (hSP x hx).two_le
        have hF := hFpos x (v x)
        exact mul_pos (by linarith) (by linarith)
      have hlt := Finset.prod_lt_prod_of_nonempty hpos hu hJne
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        ← hQ'd, ← hFRd, ← hRd, ← htd, ← hQd] at hlt
      linarith [hlt, show Q' * FR = FR * Q' by ring, show R * (t * Q) = t * R * Q by ring]
    have h4 : ((q : ℤ) - 1 - J.card) * Q ≤ ((q : ℤ) - 1) * Q' := by
      have hk := key_prod J (fun x => (x : ℤ) - 1) ((q : ℤ) - 1)
        (by have : (2 : ℤ) ≤ q := by exact_mod_cast (hSP q hqJ).two_le
            linarith)
        (fun x hx => by have : (q : ℤ) ≤ x := by exact_mod_cast hqle x hx
                        linarith)
      simp only [sub_add_cancel] at hk
      rw [← hQd, ← hQ'd] at hk
      exact hk
    have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast (hSP q hqJ).two_le
    have hFIpos : 0 < FI := by
      rw [hFId]; exact Finset.prod_pos (fun x _ => by linarith [hFpos x (v x)])
    obtain ⟨hN1, hNq⟩ := combine FI FR ((τ : ℤ) + 1) XI R t Q Q' q J.card hRpos hFIpos hQpos
      hq2 ht1 h1 h2' h3 h4
    have hm1 : (1 : ℤ) ≤ J.card := by exact_mod_cast hJne.card_pos
    have hc := gen_core I A hA (fun i => (i : ℤ) ^ v i)
      (fun i => ((v i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 + (v i : ℤ) * ((i : ℤ) - 1) - 1)
      (fun i => ((i : ℤ) - 1) ^ 2)
      (fun i => ((∑ j ∈ Finset.range (v i + 1), (j + 1) * i ^ j : ℕ) : ℤ))
      ((τ : ℤ) + 1) t (((τ : ℤ) + 1) * XI - t * FI) (J.card : ℤ) (q : ℤ)
      hXg hGg hUg hUFg ht1 (by rw [hXId, hFId]) (by linarith)
      (fun _ => ⟨hm1, by simpa only [hFId] using hNq⟩) (Or.inr hN1)
    rcases hc with ⟨_, hc⟩ | hc
    · exact Or.inl ⟨q, hqJ, hqle, hc⟩
    · exact Or.inr hc
  · have hJe : J = ∅ := Finset.not_nonempty_iff_eq_empty.mp hJne
    have ht1 : (1 : ℤ) ≤ t := by rw [htd, hJe, Finset.prod_empty]
    have hN0 : ((τ : ℤ) + 1) * XI - t * FI = 0 := by
      have e1 : FR = 1 := by rw [hFRd, hJe, Finset.prod_empty]
      have e2 : R = 1 := by rw [hRd, hJe, Finset.prod_empty]
      have e3 : t = 1 := by rw [htd, hJe, Finset.prod_empty]
      rw [e1, e2] at h1; rw [e3]; linarith
    have hBne : (I \ A).Nonempty := by
      rcases hne with h | h
      · exact h
      · exact absurd h hJne
    have hc := gen_core I A hA (fun i => (i : ℤ) ^ v i)
      (fun i => ((v i : ℤ) + 1) * ((i : ℤ) - 1) ^ 2 + (v i : ℤ) * ((i : ℤ) - 1) - 1)
      (fun i => ((i : ℤ) - 1) ^ 2)
      (fun i => ((∑ j ∈ Finset.range (v i + 1), (j + 1) * i ^ j : ℕ) : ℤ))
      ((τ : ℤ) + 1) t (((τ : ℤ) + 1) * XI - t * FI) (J.card : ℤ) 0
      hXg hGg hUg hUFg ht1 (by rw [hXId, hFId]) (le_of_eq hN0.symm)
      (fun h => absurd h (by rw [hN0]; norm_num)) (Or.inl hBne)
    rcases hc with ⟨h, _⟩ | hc
    · rw [hN0] at h; norm_num at h
    · exact Or.inr hc

theorem prod_sub_le (s t : Finset ℕ) (f : ℕ → ℤ) (hst : s ⊆ t) (h1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have ha : 1 ≤ ∏ i ∈ t \ s, f i := Finset.one_le_prod (fun i hi => h1 i (Finset.sdiff_subset hi))
  have hb : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => by linarith [h1 i (hst hi)])
  nlinarith only [ha, hb]

/-- **General step, plain form.** For a fixed point, any set `I` of its primes and any `A ⊆ I`
(`J` = the other primes): either the least prime `q` of `J` has
`q < |J| + 1 + 2 |J| τ(n) ∏_I i² ∏_A i^(e_i)`, or some nonempty part `(I \ A) \ T` of `I \ A`
has `∏ i^(e_i) < 2^(|I|+1) τ(n) ∏_A i^(e_i) ∏_{A ∪ T} i²`. -/
theorem gen_nat {n : ℕ} (hn : 1 < n) (hfix : a n = n) (I A : Finset ℕ)
    (hI : I ⊆ n.primeFactors) (hA : A ⊆ I)
    (hne : (I \ A).Nonempty ∨ (n.primeFactors \ I).Nonempty) :
    (∃ q ∈ n.primeFactors \ I, (∀ y ∈ n.primeFactors \ I, q ≤ y) ∧
      q < (n.primeFactors \ I).card + 1 + 2 * (n.primeFactors \ I).card * n.divisors.card *
        (∏ i ∈ I, i ^ 2) * ∏ i ∈ A, i ^ n.factorization i) ∨
    ∃ T ⊆ I \ A, T ≠ I \ A ∧ ∏ i ∈ (I \ A) \ T, i ^ n.factorization i <
      2 ^ (I.card + 1) * n.divisors.card * (∏ i ∈ A, i ^ n.factorization i) *
        ∏ i ∈ A ∪ T, i ^ 2 := by
  have hn0 : n ≠ 0 := by omega
  have hg := gen_step hn hfix I A hI hA hne
  obtain ⟨s, hs⟩ : ∃ s, s = n.primeFactors := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = n.factorization := ⟨_, rfl⟩
  rw [← hs, ← hv] at hg ⊢
  rw [← hs] at hI
  have hτc : n.divisors.card = ∏ x ∈ s, (v x + 1) := by rw [Nat.card_divisors hn0, hs, hv]
  rw [hτc]
  have hIP : ∀ x ∈ I, x.Prime := fun x hx => Nat.prime_of_mem_primeFactors (hs ▸ hI hx)
  have hτZ : ((∏ x ∈ s, (v x + 1) : ℕ) : ℤ) =
      (∏ x ∈ s \ I, ((v x : ℤ) + 1)) * ∏ x ∈ I, ((v x : ℤ) + 1) := by
    push_cast; rw [Finset.prod_sdiff hI]
  have hc1 : (1 : ℤ) ≤ ∏ x ∈ s \ I, ((v x : ℤ) + 1) :=
    Finset.one_le_prod (fun x _ => by have : (0 : ℤ) ≤ v x := Nat.cast_nonneg _; linarith)
  have he1 : ∀ x ∈ I, (1 : ℤ) ≤ (v x : ℤ) + 1 := fun x _ => by
    have : (0 : ℤ) ≤ v x := Nat.cast_nonneg _; linarith
  have hX1 : ∀ x ∈ I, (1 : ℤ) ≤ (x : ℤ) ^ v x := fun x hx =>
    one_le_pow₀ (by exact_mod_cast (hIP x hx).one_lt.le)
  have hsq1 : ∀ x ∈ I, (1 : ℤ) ≤ (x : ℤ) ^ 2 := fun x hx => by
    have : (2 : ℤ) ≤ x := by exact_mod_cast (hIP x hx).two_le
    nlinarith only [this]
  -- per-prime bounds
  have hGe : ∀ x ∈ I, ((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 + (v x : ℤ) * ((x : ℤ) - 1) - 1 =
      ((v x : ℤ) + 1) * (x : ℤ) ^ 2 - ((v x : ℤ) + 2) * x := fun x _ => by ring
  have hGle : ∀ x ∈ I, ((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 + (v x : ℤ) * ((x : ℤ) - 1) - 1 ≤
      ((v x : ℤ) + 1) * (x : ℤ) ^ 2 := fun x hx => by
    rw [hGe x hx]
    have : (0 : ℤ) ≤ ((v x : ℤ) + 2) * x := by positivity
    linarith
  have hG0 : ∀ x ∈ I, 0 ≤ ((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 + (v x : ℤ) * ((x : ℤ) - 1) - 1 :=
    fun x hx => by
    have hp2 : (2 : ℤ) ≤ x := by exact_mod_cast (hIP x hx).two_le
    have h0 : (0 : ℤ) ≤ v x := Nat.cast_nonneg _
    have h1' : (1 : ℤ) ≤ ((x : ℤ) - 1) ^ 2 := by nlinarith only [hp2]
    nlinarith only [h1', h0, hp2]
  have hXGle : ∀ x ∈ I, (x : ℤ) ^ v x * (((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 +
      (v x : ℤ) * ((x : ℤ) - 1) - 1) + 1 ≤ ((v x : ℤ) + 1) * (x : ℤ) ^ 2 * (x : ℤ) ^ v x :=
    fun x hx => by
    rw [hGe x hx]
    have hp2 : (2 : ℤ) ≤ x := by exact_mod_cast (hIP x hx).two_le
    have h0 : (0 : ℤ) ≤ v x := Nat.cast_nonneg _
    have hX := hX1 x hx
    have : (1 : ℤ) ≤ ((v x : ℤ) + 2) * x * (x : ℤ) ^ v x := by
      have : (2 : ℤ) ≤ ((v x : ℤ) + 2) * x := by nlinarith only [hp2, h0]
      nlinarith only [this, hX]
    nlinarith only [this]
  rcases hg with ⟨q, hqJ, hqle, hq⟩ | ⟨SA, hSA, T, hT, hTne, hlt⟩
  · left
    refine ⟨q, hqJ, hqle, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ((s \ I).card : ℤ) := ⟨_, rfl⟩
    obtain ⟨c, hcd⟩ : ∃ c : ℤ, c = ∏ x ∈ s \ I, ((v x : ℤ) + 1) := ⟨_, rfl⟩
    rw [← hm, ← hcd] at hq
    rw [← hcd] at hτZ hc1
    have hm0 : (0 : ℤ) ≤ m := by rw [hm]; exact Nat.cast_nonneg _
    have hP : ∏ x ∈ I, ((x : ℤ) ^ v x * (((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 +
        (v x : ℤ) * ((x : ℤ) - 1) - 1) + 1) ≤
        (∏ x ∈ I, ((v x : ℤ) + 1)) * (∏ x ∈ I, (x : ℤ) ^ 2) *
          ((∏ x ∈ I \ A, (x : ℤ) ^ v x) * ∏ x ∈ A, (x : ℤ) ^ v x) := by
      rw [Finset.prod_sdiff hA, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      · intro x hx; have := hX1 x hx; have := hG0 x hx; positivity
      · exact hXGle
    have hBpos : 0 < ∏ x ∈ I \ A, (x : ℤ) ^ v x :=
      Finset.prod_pos (fun x hx => by linarith [hX1 x (Finset.sdiff_subset hx)])
    have hk : ((q : ℤ) - 1 - m) * ∏ x ∈ I \ A, (x : ℤ) ^ v x <
        (2 * m * ((c * ∏ x ∈ I, ((v x : ℤ) + 1)) * (∏ x ∈ I, (x : ℤ) ^ 2) *
          ∏ x ∈ A, (x : ℤ) ^ v x)) * ∏ x ∈ I \ A, (x : ℤ) ^ v x := by
      have h2m : 0 ≤ 2 * m * c := by positivity
      have := mul_le_mul_of_nonneg_left hP h2m
      calc ((q : ℤ) - 1 - m) * ∏ x ∈ I \ A, (x : ℤ) ^ v x < _ := hq
        _ ≤ _ := this
        _ = _ := by ring
    have hk2 := lt_of_mul_lt_mul_right hk hBpos.le
    have hτZ' : ∏ x ∈ s, ((v x : ℤ) + 1) = c * ∏ x ∈ I, ((v x : ℤ) + 1) := by
      push_cast at hτZ; exact hτZ
    have e : 2 * m * ((c * ∏ x ∈ I, ((v x : ℤ) + 1)) * (∏ x ∈ I, (x : ℤ) ^ 2) *
        ∏ x ∈ A, (x : ℤ) ^ v x) = 2 * m * (c * ∏ x ∈ I, ((v x : ℤ) + 1)) *
        (∏ x ∈ I, (x : ℤ) ^ 2) * ∏ x ∈ A, (x : ℤ) ^ v x := by ring
    have : (q : ℤ) < (((s \ I).card + 1 + 2 * (s \ I).card * (∏ x ∈ s, (v x + 1)) *
        (∏ i ∈ I, i ^ 2) * ∏ i ∈ A, i ^ v i : ℕ) : ℤ) := by
      push_cast; rw [← hm, hτZ']; linarith [hk2, e]
    exact_mod_cast this
  · right
    refine ⟨T, hT, hTne, ?_⟩
    obtain ⟨c, hcd⟩ : ∃ c : ℤ, c = ∏ x ∈ s \ I, ((v x : ℤ) + 1) := ⟨_, rfl⟩
    rw [← hcd] at hlt hτZ hc1
    have hτZ' : ∏ x ∈ s, ((v x : ℤ) + 1) = c * ∏ x ∈ I, ((v x : ℤ) + 1) := by
      push_cast at hτZ; exact hτZ
    have hTI : T ⊆ I := hT.trans Finset.sdiff_subset
    have hdis : Disjoint SA T :=
      Finset.disjoint_of_subset_left hSA (Finset.disjoint_of_subset_right hT Finset.disjoint_sdiff)
    have hUI : SA ∪ T ⊆ I := Finset.union_subset (hSA.trans hA) hTI
    have hUA : SA ∪ T ⊆ A ∪ T := Finset.union_subset_union hSA (subset_refl T)
    have hATI : A ∪ T ⊆ I := Finset.union_subset hA hTI
    have b1 : ∏ x ∈ SA, ((x : ℤ) ^ v x * (((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 +
        (v x : ℤ) * ((x : ℤ) - 1) - 1)) ≤
        (∏ x ∈ SA, ((v x : ℤ) + 1)) * (∏ x ∈ SA, (x : ℤ) ^ 2) * ∏ x ∈ SA, (x : ℤ) ^ v x := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      · intro x hx
        have := hX1 x (hA (hSA hx)); have := hG0 x (hA (hSA hx)); positivity
      · intro x hx; have := hXGle x (hA (hSA hx)); linarith
    have b2 : ∏ x ∈ T, (((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 + (v x : ℤ) * ((x : ℤ) - 1) - 1) ≤
        (∏ x ∈ T, ((v x : ℤ) + 1)) * ∏ x ∈ T, (x : ℤ) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun x hx => hG0 x (hTI hx)) (fun x hx => hGle x (hTI hx))
    have hGT0 : 0 ≤ ∏ x ∈ T, (((v x : ℤ) + 1) * ((x : ℤ) - 1) ^ 2 +
        (v x : ℤ) * ((x : ℤ) - 1) - 1) := Finset.prod_nonneg (fun x hx => hG0 x (hTI hx))
    have hK : (0 : ℤ) < 2 ^ (I.card + 1) := by positivity
    have hc0 : (0 : ℤ) ≤ c := by linarith
    have p1 : 0 ≤ ∏ x ∈ SA, ((v x : ℤ) + 1) := Finset.prod_nonneg (fun x hx => by linarith [he1 x (hA (hSA hx))])
    have p2 : 0 ≤ ∏ x ∈ SA, (x : ℤ) ^ 2 := Finset.prod_nonneg (fun x _ => by positivity)
    have p3 : 0 ≤ ∏ x ∈ SA, (x : ℤ) ^ v x := Finset.prod_nonneg (fun x _ => by positivity)
    have p4 : 0 ≤ ∏ x ∈ T, ((v x : ℤ) + 1) := Finset.prod_nonneg (fun x hx => by linarith [he1 x (hTI hx)])
    have p5 : 0 ≤ ∏ x ∈ T, (x : ℤ) ^ 2 := Finset.prod_nonneg (fun x _ => by positivity)
    have p6 : 0 ≤ ∏ x ∈ SA ∪ T, (x : ℤ) ^ 2 := Finset.prod_nonneg (fun x _ => by positivity)
    have p7 : 0 ≤ ∏ x ∈ SA ∪ T, ((v x : ℤ) + 1) := Finset.prod_nonneg (fun x hx => by linarith [he1 x (hUI hx)])
    have b3 : c * ∏ x ∈ SA ∪ T, ((v x : ℤ) + 1) ≤ c * ∏ x ∈ I, ((v x : ℤ) + 1) :=
      mul_le_mul_of_nonneg_left (prod_sub_le _ _ _ hUI he1) hc0
    have b4 : ∏ x ∈ SA, (x : ℤ) ^ v x ≤ ∏ x ∈ A, (x : ℤ) ^ v x :=
      prod_sub_le _ _ _ hSA (fun x hx => hX1 x (hA hx))
    have b5 : ∏ x ∈ SA ∪ T, (x : ℤ) ^ 2 ≤ ∏ x ∈ A ∪ T, (x : ℤ) ^ 2 :=
      prod_sub_le _ _ _ hUA (fun x hx => hsq1 x (hATI hx))
    have fin : ∏ x ∈ (I \ A) \ T, (x : ℤ) ^ v x <
        2 ^ (I.card + 1) * (c * ∏ x ∈ I, ((v x : ℤ) + 1)) * (∏ x ∈ A, (x : ℤ) ^ v x) *
          ∏ x ∈ A ∪ T, (x : ℤ) ^ 2 := by
      calc ∏ x ∈ (I \ A) \ T, (x : ℤ) ^ v x < _ := hlt
        _ ≤ 2 ^ (I.card + 1) * c * ((∏ x ∈ SA, ((v x : ℤ) + 1)) * (∏ x ∈ SA, (x : ℤ) ^ 2) *
              ∏ x ∈ SA, (x : ℤ) ^ v x) * ((∏ x ∈ T, ((v x : ℤ) + 1)) * ∏ x ∈ T, (x : ℤ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left b1 (by positivity)) b2 hGT0 (by positivity)
        _ = 2 ^ (I.card + 1) * (c * ∏ x ∈ SA ∪ T, ((v x : ℤ) + 1)) *
              (∏ x ∈ SA ∪ T, (x : ℤ) ^ 2) * ∏ x ∈ SA, (x : ℤ) ^ v x := by
            rw [Finset.prod_union hdis, Finset.prod_union hdis]; ring
        _ ≤ 2 ^ (I.card + 1) * (c * ∏ x ∈ I, ((v x : ℤ) + 1)) *
              (∏ x ∈ A ∪ T, (x : ℤ) ^ 2) * ∏ x ∈ A, (x : ℤ) ^ v x := by
            apply mul_le_mul _ b4 p3 (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left b3 hK.le) b5 p6 (by positivity)
        _ = _ := by ring
    have : ((∏ i ∈ (I \ A) \ T, i ^ v i : ℕ) : ℤ) < ((2 ^ (I.card + 1) * (∏ x ∈ s, (v x + 1)) *
        (∏ i ∈ A, i ^ v i) * ∏ i ∈ A ∪ T, i ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [hτZ']; exact fin
    exact_mod_cast this

theorem two_pow_card_le {n : ℕ} (hn0 : n ≠ 0) : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn0]
  calc 2 ^ n.primeFactors.card = ∏ x ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ x ∈ n.primeFactors, (n.factorization x + 1) := Finset.prod_le_prod' (fun x hx => by
        have := (Nat.prime_of_mem_primeFactors hx).factorization_pos_of_dvd hn0
          (Nat.dvd_of_mem_primeFactors hx)
        omega)

theorem pow_prod_bound (S : Finset ℕ) (f : ℕ → ℕ) (P D w : ℕ) (hP : 1 ≤ P) (hw : S.card ≤ w)
    (h : ∀ x ∈ S, f x ≤ P ^ D) : ∏ x ∈ S, f x ≤ P ^ (D * w) := by
  calc ∏ x ∈ S, f x ≤ (P ^ D) ^ S.card := Finset.prod_le_pow_card _ _ _ h
    _ = P ^ (D * S.card) := by rw [pow_mul]
    _ ≤ P ^ (D * w) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hw)

/-- **Iterating the general step.** After `k` steps, a set `I` of primes and a set `A ⊆ I` of
blocks are bounded by `p₀^D`, with `D ≤ (3ω + 4)^k` and `|I| + |A| ≥ k` (or `A` = all primes). -/
theorem gen_iter {n : ℕ} (hn : 1 < n) (hfix : a n = n) (hmin : 433 < n.minFac)
    (hτn : n.divisors.card ≤ 2 * (n.minFac - 1)) (k : ℕ) :
    ∃ I A : Finset ℕ, I ⊆ n.primeFactors ∧ A ⊆ I ∧
      (k ≤ I.card + A.card ∨ A = n.primeFactors) ∧ ∃ D : ℕ, 1 ≤ D ∧
      D ≤ (3 * n.primeFactors.card + 4) ^ k ∧ (∀ x ∈ I, x < n.minFac ^ D) ∧
      (∀ x ∈ A, x ^ n.factorization x < n.minFac ^ D) := by
  have hn0 : n ≠ 0 := by omega
  have h2ω := two_pow_card_le hn0
  have hgn := fun I A hI hA hne => gen_nat hn hfix I A hI hA hne
  obtain ⟨P, hP⟩ : ∃ P, P = n.minFac := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = n.primeFactors := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = n.divisors.card := ⟨_, rfl⟩
  rw [← hP] at hmin hτn ⊢
  rw [← hs]
  rw [← hτ] at hτn h2ω hgn
  rw [← hs] at h2ω hgn
  have hsP : ∀ x ∈ s, x.Prime := fun x hx => Nat.prime_of_mem_primeFactors (hs ▸ hx)
  have hPle : ∀ x ∈ s, P ≤ x := fun x hx => hP ▸ Nat.minFac_le_of_dvd (hsP x hx).two_le
    (Nat.dvd_of_mem_primeFactors (hs ▸ hx))
  have hPP : 4 * P ≤ P ^ 2 := by nlinarith only [hmin]
  have hτ2P : τ ≤ 2 * P := by omega
  have hτP : τ ≤ P ^ 2 := by omega
  have hωlt : s.card < 2 ^ s.card := Nat.lt_two_pow_self
  have hωτ : s.card < τ := lt_of_lt_of_le hωlt h2ω
  have h3ω : 3 * s.card + 1 ≤ P ^ 2 := by
    have : 3 * s.card + 1 ≤ 6 * P := by omega
    have : 6 * P ≤ P ^ 2 := by nlinarith only [hmin]
    omega
  have h2I : ∀ m, m ≤ s.card → 2 ^ (m + 1) ≤ P ^ 2 := fun m hm => by
    have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) hm
    obtain ⟨y, hy⟩ : ∃ y, y = 2 ^ m := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ s.card := ⟨_, rfl⟩
    rw [pow_succ, ← hy]
    rw [← hy, ← hz] at h1
    rw [← hz] at h2ω
    omega
  have hs1 : 1 ≤ s.card := by
    rw [hs]; exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hn)
  have hP1 : 1 ≤ P := by omega
  induction k with
  | zero =>
    exact ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Or.inl (by simp), 1, le_rfl,
      by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨I, A, hI, hA, hk, D, hD1, hDk, hIb, hAb⟩ := ih
    by_cases hAs : A = s
    · exact ⟨I, A, hI, hA, Or.inr hAs, D, hD1,
        le_trans hDk (Nat.pow_le_pow_right (by omega) (by omega)), hIb, hAb⟩
    have hk' : k ≤ I.card + A.card := hk.resolve_right hAs
    have hne : (I \ A).Nonempty ∨ (s \ I).Nonempty := by
      by_contra h
      push Not at h
      simp only [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact hAs (Finset.Subset.antisymm (hA.trans hI) (h.2.trans h.1))
    have hg := hgn I A hI hA hne
    obtain ⟨D', hD'd⟩ : ∃ D', D' = 4 + 3 * s.card * D := ⟨_, rfl⟩
    have hsD : D ≤ s.card * D := Nat.le_mul_of_pos_left D hs1
    have hDD : D ≤ D' := by
      have : 3 * s.card * D = 3 * (s.card * D) := by ring
      rw [hD'd]; omega
    have hD'k : D' ≤ (3 * s.card + 4) ^ (k + 1) := by
      rw [hD'd]
      calc 4 + 3 * s.card * D ≤ (3 * s.card + 4) * D := by
            have : 3 * s.card * D = 3 * (s.card * D) := by ring
            have : (3 * s.card + 4) * D = 3 * (s.card * D) + 4 * D := by ring
            omega
        _ ≤ (3 * s.card + 4) * (3 * s.card + 4) ^ k := Nat.mul_le_mul_left _ hDk
        _ = (3 * s.card + 4) ^ (k + 1) := by ring
    have hPD : P ^ D ≤ P ^ D' := Nat.pow_le_pow_right (by omega) hDD
    have hPeq : P ^ D' = P ^ 2 * (P ^ 2 * (P ^ (D * s.card) * P ^ ((2 * D) * s.card))) := by
      rw [hD'd]; ring
    have hIc : I.card ≤ s.card := Finset.card_le_card hI
    have hAc : A.card ≤ s.card := Finset.card_le_card (hA.trans hI)
    have hPA : ∏ x ∈ A, x ^ n.factorization x ≤ P ^ (D * s.card) :=
      pow_prod_bound A _ P D s.card hP1 hAc (fun x hx => (hAb x hx).le)
    have hsq : ∀ S ⊆ I, ∏ x ∈ S, x ^ 2 ≤ P ^ ((2 * D) * s.card) := fun S hS =>
      pow_prod_bound S _ P (2 * D) s.card hP1 ((Finset.card_le_card hS).trans hIc)
        (fun x hx => by
          rw [pow_mul']; exact Nat.pow_le_pow_left (hIb x (hS hx)).le 2)
    have hpos : ∀ S ⊆ s, 1 ≤ ∏ x ∈ S, x ^ 2 := fun S hS =>
      Finset.one_le_prod' (fun x hx => Nat.one_le_pow _ _ (hsP x (hS hx)).pos)
    have hposA : 1 ≤ ∏ x ∈ A, x ^ n.factorization x :=
      Finset.one_le_prod' (fun x hx => Nat.one_le_pow _ _ (hsP x (hI (hA hx))).pos)
    have hτ1 : 1 ≤ τ := le_trans (Nat.one_le_two_pow) h2ω
    rcases hg with ⟨q, hqJ, hqle, hq⟩ | ⟨T, hT, hTne, hlt⟩
    · -- a new prime
      have hqs : q ∈ s := (Finset.mem_sdiff.mp hqJ).1
      have hqI : q ∉ I := (Finset.mem_sdiff.mp hqJ).2
      have hJc : (s \ I).card ≤ s.card := Finset.card_le_card Finset.sdiff_subset
      obtain ⟨W, hW⟩ : ∃ W, W = τ * (∏ i ∈ I, i ^ 2) * ∏ i ∈ A, i ^ n.factorization i := ⟨_, rfl⟩
      have hW1 : 1 ≤ W := by
        rw [hW]
        have := hpos I hI
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hWle : W ≤ P ^ 2 * (P ^ (D * s.card) * P ^ ((2 * D) * s.card)) := by
        rw [hW]
        calc τ * (∏ i ∈ I, i ^ 2) * ∏ i ∈ A, i ^ n.factorization i
            ≤ P ^ 2 * P ^ ((2 * D) * s.card) * P ^ (D * s.card) :=
              Nat.mul_le_mul (Nat.mul_le_mul hτP (hsq I le_rfl)) hPA
          _ = _ := by ring
      have hqW : q < (3 * s.card + 1) * W := by
        have e : (s \ I).card + 1 + 2 * (s \ I).card * τ * (∏ i ∈ I, i ^ 2) *
            ∏ i ∈ A, i ^ n.factorization i = (s \ I).card + 1 + 2 * (s \ I).card * W := by
          rw [hW]; ring
        rw [e] at hq
        nlinarith only [hq, hW1, hJc]
      have hqb : q < P ^ D' := by
        rw [hPeq]
        calc q < (3 * s.card + 1) * W := hqW
          _ ≤ P ^ 2 * (P ^ 2 * (P ^ (D * s.card) * P ^ ((2 * D) * s.card))) :=
            Nat.mul_le_mul h3ω hWle
      refine ⟨insert q I, A, Finset.insert_subset hqs hI,
        hA.trans (Finset.subset_insert q I), Or.inl ?_, D', by omega, hD'k, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hqI]; omega
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hqb
        · exact lt_of_lt_of_le (hIb x hx) hPD
      · intro x hx; exact lt_of_lt_of_le (hAb x hx) hPD
    · -- new blocks
      obtain ⟨R, hRd⟩ : ∃ R, R = (I \ A) \ T := ⟨_, rfl⟩
      rw [← hRd] at hlt
      have hRne : R.Nonempty := by
        rw [hRd, Finset.sdiff_nonempty]
        exact fun h => hTne (Finset.Subset.antisymm hT h)
      have hRI : R ⊆ I := fun x hx => by
        rw [hRd] at hx; exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
      have hRA : Disjoint A R := by
        rw [hRd]
        exact Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.disjoint_sdiff
      have hATI : A ∪ T ⊆ I := Finset.union_subset hA (hT.trans Finset.sdiff_subset)
      have hRb : ∏ x ∈ R, x ^ n.factorization x < P ^ D' := by
        rw [hPeq]
        calc ∏ x ∈ R, x ^ n.factorization x < _ := hlt
          _ ≤ P ^ 2 * P ^ 2 * P ^ (D * s.card) * P ^ ((2 * D) * s.card) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (h2I I.card hIc) hτP) hPA)
              (hsq (A ∪ T) hATI)
          _ = _ := by ring
      refine ⟨I, A ∪ R, hI, Finset.union_subset hA hRI, Or.inl ?_, D', by omega, hD'k, ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hRA]
        have := hRne.card_pos
        omega
      · intro x hx; exact lt_of_lt_of_le (hIb x hx) hPD
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact lt_of_lt_of_le (hAb x hx) hPD
        · refine lt_of_le_of_lt ?_ hRb
          exact Finset.single_le_prod' (f := fun x => x ^ n.factorization x)
            (fun i hi => Nat.one_le_pow _ _ (hsP i (hI (hRI hi))).pos) hx

/-- **Uniform exponent bound.** Every exponent of a fixed point with least prime `p₀ > 433` and
`τ(n) ≤ 2(p₀ - 1)` is `< (3 ω(n) + 4)^(2 ω(n))`. -/
theorem exp_bound {n : ℕ} (hn : 1 < n) (hfix : a n = n) (hmin : 433 < n.minFac)
    (hτn : n.divisors.card ≤ 2 * (n.minFac - 1)) :
    ∀ x ∈ n.primeFactors,
      n.factorization x < (3 * n.primeFactors.card + 4) ^ (2 * n.primeFactors.card) := by
  obtain ⟨I, A, hI, hA, hk, D, hD1, hDk, hIb, hAb⟩ :=
    gen_iter hn hfix hmin hτn (2 * n.primeFactors.card)
  have hAs : A = n.primeFactors := by
    rcases hk with hk | hk
    · have h1 := Finset.card_le_card hI
      have h2 := Finset.card_le_card hA
      exact Finset.eq_of_subset_of_card_le (hA.trans hI) (by omega)
    · exact hk
  intro x hx
  have hxA : x ∈ A := hAs ▸ hx
  have hxP : x.Prime := Nat.prime_of_mem_primeFactors hx
  have hPx : n.minFac ≤ x := Nat.minFac_le_of_dvd hxP.two_le (Nat.dvd_of_mem_primeFactors hx)
  have h := lt_of_le_of_lt (Nat.pow_le_pow_left hPx (n.factorization x)) (hAb x hxA)
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < n.minFac)).mp h
  omega


/-- The leaf's hypotheses, every exponent below `(3ω + 4)^(2ω)`, and least-prime exponent `≡ 0 (mod 4)`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  4 ≤ n.primeFactors.card → n.minFac ≤ n.divisors.card →
  (∀ p ∈ n.primeFactors, n.factorization p * n.divisors.card < (n.factorization p + 1) * p) →
  n.divisors.card % 2 = 1 → (∀ p ∈ n.primeFactors, n.factorization p % 2 = 0) →
  (∃ p ∈ n.primeFactors, n.factorization p % 4 = 2) →
  (∑ p ∈ n.primeFactors, padicValNat 2 (n.factorization p / 2 + 1)) =
    padicValNat 2 (n.divisors.card + 1) →
  3 ≤ (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card → (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card % 2 = 1 →
  (∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, n.minFac < q ∧ q < r ∧
    (∀ x ∈ n.primeFactors, n.minFac < x → q ≤ x) ∧ (∀ x ∈ n.primeFactors, q < x → r ≤ x) ∧
    q < 4 * n.primeFactors.card * n.divisors.card * n.minFac ^ 2 ∧
    (r < 3 * n.primeFactors.card * n.divisors.card * (n.minFac ^ 2 * q ^ 2) ∨
      q ^ n.factorization q < 6 * n.divisors.card * n.minFac ^ 2 ∨
      n.minFac ^ n.factorization n.minFac < 6 * n.divisors.card * q ^ 2)) →
  (∀ I A : Finset ℕ, I ⊆ n.primeFactors → A ⊆ I →
    ((I \ A).Nonempty ∨ (n.primeFactors \ I).Nonempty) →
    (∃ q ∈ n.primeFactors \ I, (∀ y ∈ n.primeFactors \ I, q ≤ y) ∧
      q < (n.primeFactors \ I).card + 1 + 2 * (n.primeFactors \ I).card * n.divisors.card *
        (∏ i ∈ I, i ^ 2) * ∏ i ∈ A, i ^ n.factorization i) ∨
    ∃ T ⊆ I \ A, T ≠ I \ A ∧ ∏ i ∈ (I \ A) \ T, i ^ n.factorization i <
      2 ^ (I.card + 1) * n.divisors.card * (∏ i ∈ A, i ^ n.factorization i) *
        ∏ i ∈ A ∪ T, i ^ 2) →
  5 ≤ n.primeFactors.card →
  (∀ x ∈ n.primeFactors,
    n.factorization x < (3 * n.primeFactors.card + 4) ^ (2 * n.primeFactors.card)) →
  n.factorization n.minFac % 4 = 0 →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

/-- The leaf's hypotheses, every exponent below `(3ω + 4)^(2ω)`, and least-prime exponent `≡ 2 (mod 4)`. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → 433 < n.minFac →
  n.divisors.card ≤ 2 * (n.minFac - 1) → n ≤ n.minFac ^ (n.divisors.card - 1) →
  4 ≤ n.primeFactors.card → n.minFac ≤ n.divisors.card →
  (∀ p ∈ n.primeFactors, n.factorization p * n.divisors.card < (n.factorization p + 1) * p) →
  n.divisors.card % 2 = 1 → (∀ p ∈ n.primeFactors, n.factorization p % 2 = 0) →
  (∃ p ∈ n.primeFactors, n.factorization p % 4 = 2) →
  (∑ p ∈ n.primeFactors, padicValNat 2 (n.factorization p / 2 + 1)) =
    padicValNat 2 (n.divisors.card + 1) →
  3 ≤ (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card → (n.primeFactors.filter (fun p => n.factorization p % 4 = 2)).card % 2 = 1 →
  (∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, n.minFac < q ∧ q < r ∧
    (∀ x ∈ n.primeFactors, n.minFac < x → q ≤ x) ∧ (∀ x ∈ n.primeFactors, q < x → r ≤ x) ∧
    q < 4 * n.primeFactors.card * n.divisors.card * n.minFac ^ 2 ∧
    (r < 3 * n.primeFactors.card * n.divisors.card * (n.minFac ^ 2 * q ^ 2) ∨
      q ^ n.factorization q < 6 * n.divisors.card * n.minFac ^ 2 ∨
      n.minFac ^ n.factorization n.minFac < 6 * n.divisors.card * q ^ 2)) →
  (∀ I A : Finset ℕ, I ⊆ n.primeFactors → A ⊆ I →
    ((I \ A).Nonempty ∨ (n.primeFactors \ I).Nonempty) →
    (∃ q ∈ n.primeFactors \ I, (∀ y ∈ n.primeFactors \ I, q ≤ y) ∧
      q < (n.primeFactors \ I).card + 1 + 2 * (n.primeFactors \ I).card * n.divisors.card *
        (∏ i ∈ I, i ^ 2) * ∏ i ∈ A, i ^ n.factorization i) ∨
    ∃ T ⊆ I \ A, T ≠ I \ A ∧ ∏ i ∈ (I \ A) \ T, i ^ n.factorization i <
      2 ^ (I.card + 1) * n.divisors.card * (∏ i ∈ A, i ^ n.factorization i) *
        ∏ i ∈ A ∪ T, i ^ 2) →
  5 ≤ n.primeFactors.card →
  (∀ x ∈ n.primeFactors,
    n.factorization x < (3 * n.primeFactors.card + 4) ^ (2 * n.primeFactors.card)) →
  n.factorization n.minFac % 4 = 2 →
  (a n ≠ n ∨ ¬ (∀ x y : ℕ, 1 < x → 1 < y → x.Coprime y → x*y = n →
    x.divisors.card < Nat.gcd y (∑ d ∈ x.divisors, d * d.divisors.card)))

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hmin hd x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
  by_cases hfix : a n = n
  · have he := exp_bound hn hfix hmin hd
    have hmem : n.minFac ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n, by omega⟩
    have h4 := x9 _ hmem
    rcases (by omega : n.factorization n.minFac % 4 = 0 ∨ n.factorization n.minFac % 4 = 2)
      with h0 | h1'
    · exact h1 n hn hmin hd x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 he h0
    · exact h2 n hn hmin hd x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 he h1'
  · exact Or.inl hfix

end OMA.R_OeisA245211_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
