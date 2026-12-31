import OMAReductions.R_Erdos413_erdos_413_variants_bigOmega_R3
import Mathlib

-- Reduction Erdos413.erdos_413.variants.bigOmega.R3.H1.R1
-- of step Erdos413.erdos_413.variants.bigOmega.R3.H1
-- Credit: @granaria

/-
Reduction R1 of Erdos413.erdos_413.variants.bigOmega.R3.H1 (wheel candidates in the dyadic block
`[2^k, 2^(k+1)]` passing the barrier test `Ω (n - j) ≤ j` at all short lags `1 ≤ j ≤ 4 L`,
`L = log₂ k + 1`), for wheel multiples `n = M * r`,
`M = 2^(log₂(k+1)+1) * 3^(log₃(k+1)+1)`.

1. Lags `1 ≤ j ≤ 4` (`four_of_wheel`): `12 ∣ M`, so `n - 2 = 2 (M/2 r - 1)`,
   `n - 3 = 3 (M/3 r - 1)`, `n - 4 = 2^2 (M/4 r - 1)`; the linear forms
   `M r - 1`, `M/2 r - 1` prime and `Ω (M/3 r - 1) ≤ 2`, `Ω (M/4 r - 1) ≤ 2` give `Ω (n - j) ≤ j`.
2. Lags `5 ≤ j ≤ 5 L / 2` are part of the candidate set `A` (H1).
3. Lags `5 L / 2 < j ≤ 4 L` (`val23_split`, `rough_le`): since `4 L ≤ k + 1` for `k ≥ 20`, the
   `(2,3)`-adic valuations of `n - j` are those of `j`, `Ω (n - j) = v₂(j) + v₃(j) + Ω w`. With
   `B = 2^((k+1)/(L/4+1)+1)` one has `2^(k+1) < B^(L/4+1)`, so `w ≤ 2^(k+1)` has at most `L/4`
   prime factors `> B` (with multiplicity), and `Ω w ≤ L/4 + #{prime factors ≤ B}`. The set `bad`
   of candidates where this bound exceeds `j` at some such lag is at most half of `A` (H2).
-/

open ArithmeticFunction
open scoped Omega

namespace OMA.R_Erdos413_erdos_413_variants_bigOmega_R3_H1_R1

/-- **Cofinal wheel candidates.** For arbitrarily large `k` there is `r` with `M r` in the dyadic
block such that `M r - 1`, `M/2 r - 1` are prime, `M/3 r - 1`, `M/4 r - 1` have at most two prime
factors, and `Ω (M r - j) ≤ j` for the lags `5 ≤ j ≤ 5 L / 2`. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ k ≥ K,
    let L := Nat.log 2 k + 1
    let M := 2 ^ (Nat.log 2 (k + 1) + 1) * 3 ^ (Nat.log 3 (k + 1) + 1)
    let A := (Finset.Icc ((2 ^ k + M - 1) / M) (2 ^ (k + 1) / M)).filter fun r : ℕ =>
      (M * r - 1).Prime ∧ (M / 2 * r - 1).Prime ∧ Ω (M / 3 * r - 1) ≤ 2 ∧
        Ω (M / 4 * r - 1) ≤ 2 ∧ ∀ j ≤ 5 * L / 2, 5 ≤ j → Ω (M * r - j) ≤ j
    0 < A.card

/-- **Half-loss bound for the upper short lags.** For all large `k`, at most half of the
candidates `r ∈ A` have a lag `5 L / 2 < j ≤ 4 L` at which the `(2,3)`-free cofactor of `M r - j`
has too many prime factors `≤ B` (with multiplicity). (Vacuous when `A` is empty, so it does not
imply `H1`.) -/
def H2 : Prop :=
  ∃ K₀ : ℕ, ∀ k ≥ K₀,
    let L := Nat.log 2 k + 1
    let M := 2 ^ (Nat.log 2 (k + 1) + 1) * 3 ^ (Nat.log 3 (k + 1) + 1)
    let B := 2 ^ ((k + 1) / (L / 4 + 1) + 1)
    let A := (Finset.Icc ((2 ^ k + M - 1) / M) (2 ^ (k + 1) / M)).filter fun r : ℕ =>
      (M * r - 1).Prime ∧ (M / 2 * r - 1).Prime ∧ Ω (M / 3 * r - 1) ≤ 2 ∧
        Ω (M / 4 * r - 1) ≤ 2 ∧ ∀ j ≤ 5 * L / 2, 5 ≤ j → Ω (M * r - j) ≤ j
    let bad := A.filter fun r : ℕ => ∃ j ≤ 4 * L, 5 * L / 2 < j ∧
      j < j.factorization 2 + j.factorization 3 + L / 4 +
        (((M * r - j) / (2 ^ j.factorization 2 * 3 ^ j.factorization 3)).primeFactorsList.filter
          fun p => decide (p ≤ B)).length
    2 * bad.card ≤ A.card

section

private theorem omega_prime_mul (p w : ℕ) (hp : p.Prime) (hw : w ≠ 0) :
    Ω (p * w) = Ω w + 1 := by
  rw [cardFactors_mul hp.ne_zero hw, cardFactors_apply_prime hp]
  omega

private theorem four_of_wheel (M m r : ℕ) (hM : M = 12 * m) (hx : 1 ≤ m * r)
    (h1 : (M * r - 1).Prime) (h2 : (M / 2 * r - 1).Prime)
    (h3 : Ω (M / 3 * r - 1) ≤ 2) (h4 : Ω (M / 4 * r - 1) ≤ 2) :
    ∀ j, 1 ≤ j → j ≤ 4 → Ω (M * r - j) ≤ j := by
  subst hM
  have e2 : 12 * m / 2 = 6 * m := by omega
  have e3 : 12 * m / 3 = 4 * m := by omega
  have e4 : 12 * m / 4 = 3 * m := by omega
  rw [e2, mul_assoc] at h2
  rw [e3, mul_assoc] at h3
  rw [e4, mul_assoc] at h4
  rw [mul_assoc] at h1
  intro j hj1 hj4
  rw [mul_assoc]
  generalize m * r = x at *
  interval_cases j
  · rw [cardFactors_apply_prime h1]
  · have e : 12 * x - 2 = 2 * (6 * x - 1) := by omega
    rw [e, omega_prime_mul 2 _ Nat.prime_two (by omega), cardFactors_apply_prime h2]
  · have e : 12 * x - 3 = 3 * (4 * x - 1) := by omega
    rw [e, omega_prime_mul 3 _ Nat.prime_three (by omega)]
    omega
  · have e : 12 * x - 4 = 2 * (2 * (3 * x - 1)) := by omega
    rw [e, omega_prime_mul 2 _ Nat.prime_two (by omega),
      omega_prime_mul 2 _ Nat.prime_two (by omega)]
    omega

private theorem omega_split (N a b : ℕ) (hN : N ≠ 0) (hg : 2 ^ a * 3 ^ b ∣ N) :
    Ω N = a + b + Ω (N / (2 ^ a * 3 ^ b)) := by
  obtain ⟨w, rfl⟩ := hg
  have hg0 : 2 ^ a * 3 ^ b ≠ 0 := by positivity
  have hw0 : w ≠ 0 := fun h => hN (by simp [h])
  rw [Nat.mul_div_cancel_left w (Nat.pos_of_ne_zero hg0), cardFactors_mul hg0 hw0,
    cardFactors_mul (by positivity) (by positivity),
    cardFactors_apply_prime_pow Nat.prime_two, cardFactors_apply_prime_pow Nat.prime_three]

private theorem val23_split (k n j : ℕ)
    (hM : 2 ^ (Nat.log 2 (k + 1) + 1) * 3 ^ (Nat.log 3 (k + 1) + 1) ∣ n)
    (hj1 : 1 ≤ j) (hjk : j ≤ k + 1) (hjn : j < n) :
    2 ^ j.factorization 2 * 3 ^ j.factorization 3 ∣ n - j ∧
      Ω (n - j) = j.factorization 2 + j.factorization 3 +
        Ω ((n - j) / (2 ^ j.factorization 2 * 3 ^ j.factorization 3)) := by
  have ha : 2 ^ j.factorization 2 ∣ j := Nat.ordProj_dvd j 2
  have hb : 3 ^ j.factorization 3 ∣ j := Nat.ordProj_dvd j 3
  have hcop : Nat.Coprime (2 ^ j.factorization 2) (3 ^ j.factorization 3) :=
    Nat.Coprime.pow _ _ (by norm_num)
  have hgj : 2 ^ j.factorization 2 * 3 ^ j.factorization 3 ∣ j :=
    hcop.mul_dvd_of_dvd_of_dvd ha hb
  have hale : j.factorization 2 ≤ Nat.log 2 (k + 1) :=
    Nat.le_log_of_pow_le (by norm_num) ((Nat.le_of_dvd (by omega) ha).trans hjk)
  have hble : j.factorization 3 ≤ Nat.log 3 (k + 1) :=
    Nat.le_log_of_pow_le (by norm_num) ((Nat.le_of_dvd (by omega) hb).trans hjk)
  have h2n : 2 ^ j.factorization 2 ∣ n :=
    ((pow_dvd_pow 2 (by omega)).trans (Dvd.intro _ rfl)).trans hM
  have h3n : 3 ^ j.factorization 3 ∣ n :=
    ((pow_dvd_pow 3 (by omega)).trans (Dvd.intro_left _ rfl)).trans hM
  have hgn : 2 ^ j.factorization 2 * 3 ^ j.factorization 3 ∣ n :=
    hcop.mul_dvd_of_dvd_of_dvd h2n h3n
  have hg : 2 ^ j.factorization 2 * 3 ^ j.factorization 3 ∣ n - j := Nat.dvd_sub hgn hgj
  exact ⟨hg, omega_split (n - j) _ _ (by omega) hg⟩

private theorem filter_length_add (l : List ℕ) (f : ℕ → Bool) :
    l.length = (l.filter f).length + (l.filter fun x => !f x).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases h : f a
    · rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h]),
        List.length_cons, List.length_cons]
      omega
    · rw [List.filter_cons_of_pos (by simp [h]), List.filter_cons_of_neg (by simp [h]),
        List.length_cons, List.length_cons]
      omega

private theorem filter_prod_le (B : ℕ) (l : List ℕ) (h : ∀ x ∈ l, B ≤ x) :
    B ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, List.prod_cons, pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem rough_le (B t N w : ℕ) (hB : 1 < B) (hN : N < B ^ (t + 1)) (hw1 : 1 ≤ w)
    (hwN : w ≤ N) :
    Ω w ≤ t + (w.primeFactorsList.filter fun p => decide (p ≤ B)).length := by
  have hlen := filter_length_add w.primeFactorsList fun p => decide (p ≤ B)
  have hpow : B ^ (w.primeFactorsList.filter fun p => !decide (p ≤ B)).length ≤
      (w.primeFactorsList.filter fun p => !decide (p ≤ B)).prod := by
    refine filter_prod_le B _ fun x hx => ?_
    have := (List.mem_filter.mp hx).2
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_le] at this
    omega
  have hdvd : (w.primeFactorsList.filter fun p => !decide (p ≤ B)).prod ∣ w := by
    have h := (List.filter_sublist (l := w.primeFactorsList)
      (p := fun p => !decide (p ≤ B))).prod_dvd_prod
    rwa [Nat.prod_primeFactorsList (by omega)] at h
  have hle := Nat.le_of_dvd (by omega) hdvd
  have hlt : B ^ (w.primeFactorsList.filter fun p => !decide (p ≤ B)).length < B ^ (t + 1) := by
    omega
  have := (Nat.pow_lt_pow_iff_right hB).mp hlt
  rw [cardFactors_apply]
  omega

private theorem four_L_le (k : ℕ) (hk : 20 ≤ k) : 4 * (Nat.log 2 k + 1) ≤ k + 1 := by
  have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h2 : ∀ l, 5 ≤ l → 4 * l + 3 ≤ 2 ^ l := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => norm_num
    | succ l hl ih =>
      rw [pow_succ]
      omega
  by_cases h : Nat.log 2 k ≤ 4
  · omega
  · have := h2 (Nat.log 2 k) (by omega)
    omega

private theorem block_bounds (M X Y r : ℕ) (hM : 0 < M) (hlo : (X + M - 1) / M ≤ r)
    (hhi : r ≤ Y / M) : X ≤ M * r ∧ M * r ≤ Y := by
  have h1 : r * M ≤ Y := (Nat.le_div_iff_mul_le hM).mp hhi
  have h2 : X + M - 1 < (r + 1) * M := (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_of_le hlo)
  have e1 : (r + 1) * M = M * r + M := by ring
  have e2 : r * M = M * r := Nat.mul_comm _ _
  omega

private theorem exists_good (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] (hA : 0 < A.card)
    (h : 2 * (A.filter P).card ≤ A.card) : ∃ r ∈ A, ¬ P r := by
  by_contra hne
  simp only [not_exists, not_and, not_not] at hne
  have : A.filter P = A := Finset.filter_true_of_mem hne
  rw [this] at h
  omega

private theorem lag_ok (k L M B r : ℕ) (hk : 20 ≤ k) (hL : L = Nat.log 2 k + 1)
    (hM : M = 2 ^ (Nat.log 2 (k + 1) + 1) * 3 ^ (Nat.log 3 (k + 1) + 1))
    (hB : B = 2 ^ ((k + 1) / (L / 4 + 1) + 1))
    (hlo : 2 ^ k ≤ M * r) (hhi : M * r ≤ 2 ^ (k + 1))
    (h1 : (M * r - 1).Prime) (h2 : (M / 2 * r - 1).Prime)
    (h3 : Ω (M / 3 * r - 1) ≤ 2) (h4 : Ω (M / 4 * r - 1) ≤ 2)
    (h5 : ∀ j ≤ 5 * L / 2, 5 ≤ j → Ω (M * r - j) ≤ j)
    (hbad : ¬ ∃ j ≤ 4 * L, 5 * L / 2 < j ∧
      j < j.factorization 2 + j.factorization 3 + L / 4 +
        (((M * r - j) / (2 ^ j.factorization 2 * 3 ^ j.factorization 3)).primeFactorsList.filter
          fun p => decide (p ≤ B)).length) :
    ∀ j, 1 ≤ j → j ≤ 4 * L → Ω (M * r - j) ≤ j := by
  intro j hj1 hj4L
  have h4L := four_L_le k hk
  rw [← hL] at h4L
  have hpk : k + 2 ≤ 2 ^ k := by
    have h := Nat.lt_two_pow_self (n := k - 1)
    have e : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    omega
  by_cases hj : j ≤ 4
  · obtain ⟨a', ha'⟩ : ∃ a', Nat.log 2 (k + 1) = a' + 1 :=
      ⟨Nat.log 2 (k + 1) - 1, by
        have := Nat.log_pos (b := 2) (n := k + 1) (by norm_num) (by omega)
        omega⟩
    have hM12 : M = 12 * (2 ^ a' * 3 ^ Nat.log 3 (k + 1)) := by
      rw [hM, ha']
      ring
    refine four_of_wheel M _ r hM12 ?_ h1 h2 h3 h4 j hj1 hj
    rcases Nat.eq_zero_or_pos (2 ^ a' * 3 ^ Nat.log 3 (k + 1) * r) with h0 | h0
    · rw [hM12, mul_assoc, h0] at hlo
      omega
    · exact h0
  · by_cases hmid : j ≤ 5 * L / 2
    · exact h5 j hmid (by omega)
    · have hnb : ¬ j < j.factorization 2 + j.factorization 3 + L / 4 +
          (((M * r - j) / (2 ^ j.factorization 2 * 3 ^ j.factorization 3)).primeFactorsList.filter
            fun p => decide (p ≤ B)).length := fun h => hbad ⟨j, hj4L, by omega, h⟩
      obtain ⟨hg, hΩ⟩ := val23_split k (M * r) j (hM ▸ Dvd.intro _ rfl) hj1 (by omega) (by omega)
      have hB1 : 1 < B := by
        rw [hB]
        exact Nat.one_lt_two_pow (Nat.succ_ne_zero _)
      have hBpow : 2 ^ (k + 1) < B ^ (L / 4 + 1) := by
        rw [hB, ← pow_mul]
        refine Nat.pow_lt_pow_right (by norm_num) ?_
        rw [Nat.mul_comm]
        exact Nat.lt_mul_div_succ (k + 1) (by omega)
      have hw1 : 1 ≤ (M * r - j) / (2 ^ j.factorization 2 * 3 ^ j.factorization 3) :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hg) (by positivity)
      have hwN : (M * r - j) / (2 ^ j.factorization 2 * 3 ^ j.factorization 3) ≤ 2 ^ (k + 1) :=
        (Nat.div_le_self _ _).trans (by omega)
      have hr := rough_le B (L / 4) (2 ^ (k + 1)) _ hB1 hBpow hw1 hwN
      have hnb' := Nat.not_lt.mp hnb
      rw [hΩ]
      refine le_trans ?_ hnb'
      rw [Nat.add_assoc (j.factorization 2 + j.factorization 3)]
      exact Nat.add_le_add_left hr _

end

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_variants_bigOmega_R3.H1 := by
  intro h1 h2 K
  obtain ⟨K₀, hK⟩ := h2
  obtain ⟨k, hk, hpos⟩ := h1 (max K (max K₀ 20))
  have hk1 : K ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : K₀ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hk3 : 20 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  have hb := hK k hk2
  dsimp only at hpos hb
  obtain ⟨r, hrA, hrb⟩ := exists_good _ _ hpos hb
  rw [Finset.mem_filter, Finset.mem_Icc] at hrA
  obtain ⟨⟨hlo, hhi⟩, hp1, hp2, h3, h4, h5⟩ := hrA
  obtain ⟨hlo', hhi'⟩ := block_bounds _ _ _ r (by positivity) hlo hhi
  have key := lag_ok k _ _ _ r hk3 rfl rfl rfl hlo' hhi' hp1 hp2 h3 h4 h5 hrb
  refine ⟨k, hk1, Finset.card_pos.mpr
    ⟨2 ^ (Nat.log 2 (k + 1) + 1) * 3 ^ (Nat.log 3 (k + 1) + 1) * r, ?_⟩⟩
  rw [Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨hlo', hhi'⟩, Dvd.intro _ rfl, Finset.filter_eq_empty_iff.mpr ?_⟩
  intro j hj
  rw [Finset.mem_Icc] at hj
  have := key j hj.1 hj.2
  omega

end OMA.R_Erdos413_erdos_413_variants_bigOmega_R3_H1_R1
