import OMAReductions.R_oeis_a301743_R1_H2_R2_H2_R2
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# A301743. Finite-queue prefix growth windows from quadratic significant-part and linear trailing-zero moments

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The growth-window target `OMA.R_oeis_a301743_R1_H2_R2_H2_R2.H1` was merged in PR #404081.

Reduces `OMA.R_oeis_a301743_R1_H2_R2_H2_R2.H1` directly to two scale-free, mutually independent
cumulative moment bounds on any sequence satisfying the A301743 seed and finite queue law:

* `H1` (Quadratic significant-part moment):
  `∃ C N, ∀ M ≥ N, ∑ i ∈ Finset.range M, sigPart (a i) ≤ C * M ^ 2`.
* `H2` (Linear trailing-zero moment):
  `∃ C N, ∀ M ≥ N, ∑ i ∈ Finset.range M, v10 (a i) ≤ C * M`.

Proof outline:
1. From the 12-term seed and finite queue law, `a` is positive-valued and injective.
2. From `H1` and `H2`, a two-stage Markov truncation at `T = 4 * C2` and `M = ⌊b ^ k / (4 * C1 * 10 ^ T)⌋`
   yields power-scale full growth of `Set.range a` (`∀ b > 1, ∃ k, ∀ S, (∀ i, a i < b ^ k → a i ∈ S) → (b - 1) ^ k < S.card`).
3. If the growth-window inequality `2 * (10 ^ k * (A n).card) < 2 * (A (n + k)).card + (A n).card`
   failed for all `n ≥ N`, binomial contraction at base `b = 10 ^ w` would cap `(A n).card + 12`
   exponentially below `(b - 1) ^ j`, contradicting full growth.
-/

namespace OMA.R_oeis_a301743_R1_H2_R2_H2_R2_H1_R1

open OMA.S_oeis_a301743
open scoped Classical

private theorem pow_ten_v10_dvd (x : ℕ) :
    10 ^ min (x.factorization 2) (x.factorization 5) ∣ x := by
  let t := min (x.factorization 2) (x.factorization 5)
  have h2 : 2 ^ t ∣ x :=
    (Nat.pow_dvd_pow 2 (min_le_left _ _)).trans (Nat.ordProj_dvd x 2)
  have h5 : 5 ^ t ∣ x :=
    (Nat.pow_dvd_pow 5 (min_le_right _ _)).trans (Nat.ordProj_dvd x 5)
  have hcop : Nat.Coprime (2 ^ t) (5 ^ t) := Nat.Coprime.pow t t (by decide)
  have hmul : 2 ^ t * 5 ^ t ∣ x := hcop.mul_dvd_of_dvd_of_dvd h2 h5
  rw [← mul_pow] at hmul
  simpa using hmul

private theorem eq_pow_ten_mul_sigPart (x : ℕ) :
    10 ^ min (x.factorization 2) (x.factorization 5) *
      (x / 10 ^ min (x.factorization 2) (x.factorization 5)) = x :=
  Nat.mul_div_cancel' (pow_ten_v10_dvd x)

private theorem binom_lower (A k : ℕ) (hA : 1 ≤ A) :
    A ^ k ≤ (A - 1) ^ k + k * A ^ (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp; omega
    | succ m =>
      have h1 : A * A ^ (m + 1) ≤ A * ((A - 1) ^ (m + 1) + (m + 1) * A ^ m) :=
        Nat.mul_le_mul_left A (by simpa using ih)
      have hAeq : A = (A - 1) + 1 := by omega
      have h2 : A * (A - 1) ^ (m + 1) = (A - 1) ^ (m + 2) + (A - 1) ^ (m + 1) := by
        conv_lhs => arg 1; rw [hAeq]
        rw [Nat.add_mul, one_mul, ← pow_succ']
      have h3 : (A - 1) ^ (m + 1) ≤ A ^ (m + 1) := Nat.pow_le_pow_left (Nat.sub_le A 1) _
      have h4 : A * ((m + 1) * A ^ m) = (m + 1) * A ^ (m + 1) := by
        rw [pow_succ']; ring
      have h5 : A ^ (m + 2) = A * A ^ (m + 1) := pow_succ' A (m + 1)
      have h6 : (m + 2) * A ^ (m + 1) = A ^ (m + 1) + (m + 1) * A ^ (m + 1) := by ring
      rw [Nat.mul_add, h2, h4] at h1
      change A ^ (m + 2) ≤ (A - 1) ^ (m + 2) + (m + 2) * A ^ (m + 1)
      omega

private theorem add_one_pow_ge (a n : ℕ) :
    a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have h1 : (a + 1) * (a ^ (m + 1) + (m + 1) * a ^ m) ≤ (a + 1) * (a + 1) ^ (m + 1) :=
        Nat.mul_le_mul_left (a + 1) (by simpa using ih)
      have h2 : (a + 1) ^ (m + 2) = (a + 1) * (a + 1) ^ (m + 1) := pow_succ' _ _
      have h3 : (a + 1) * (a ^ (m + 1) + (m + 1) * a ^ m) =
          a ^ (m + 2) + (m + 2) * a ^ (m + 1) + (m + 1) * a ^ m := by
        rw [pow_succ' a (m + 1), pow_succ' a m]; ring
      change a ^ (m + 2) + (m + 2) * a ^ (m + 1) ≤ (a + 1) ^ (m + 2)
      omega

private theorem two_pow_ge_mul (a : ℕ) (ha : 1 ≤ a) : 2 * a ^ a ≤ (a + 1) ^ a := by
  have h := add_one_pow_ge a a
  have hpow : a * a ^ (a - 1) = a ^ a := by
    rw [← pow_succ', Nat.sub_add_cancel ha]
  rw [hpow] at h
  omega

private theorem pow_two_ge_succ (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ']; omega

private theorem seed_pos :
    ∀ i : Fin 12, 0 < [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i.1]?.getD 0 := by
  decide

private theorem seed_inj :
    ∀ i j : Fin 12, i ≠ j →
      [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i.1]?.getD 0 ≠
      [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][j.1]?.getD 0 := by
  decide

private theorem pos_and_inj_of_seed_law {a : ℕ → ℕ}
    (seed : ∀ i ≤ 11, a i = [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0)
    (law : ∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i + 1)) n = digitStr a (n + 1) ++ (Nat.digits 10 r).reverse ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧
        ∃ u, (Nat.digits 10 r).reverse = (Nat.digits 10 (a (n + 1))).reverse ++ u ∧
          ∀ v, u ≠ 0 :: v) ∧
      ∀ x, 0 < x →
        (∃ u, (Nat.digits 10 r).reverse = (Nat.digits 10 x).reverse ++ u ∧ ∀ v, u ≠ 0 :: v) →
        (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) :
    (∀ i, 0 < a i) ∧ Function.Injective a := by
  have hpos : ∀ i, 0 < a i := by
    intro i
    by_cases hi : i ≤ 11
    · rw [seed i hi]
      exact seed_pos ⟨i, by omega⟩
    · obtain ⟨r, _, _, ⟨hp, _, _⟩, _⟩ := law (i - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hp
  have hinj : Function.Injective a := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exfalso
      by_cases hj : j ≤ 11
      · rw [seed i (by omega), seed j hj] at hij
        exact seed_inj ⟨i, by omega⟩ ⟨j, by omega⟩ (by intro h; simp at h; omega) hij
      · obtain ⟨r, _, _, ⟨_, hne, _⟩, _⟩ := law (j - 1) (by omega)
        have hne' := hne i (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hne'
        exact hne' hij
    · rfl
    · exfalso
      by_cases hi : i ≤ 11
      · rw [seed i hi, seed j (by omega)] at hij
        exact seed_inj ⟨i, by omega⟩ ⟨j, by omega⟩ (by intro h; simp at h; omega) hij
      · obtain ⟨r, _, _, ⟨_, hne, _⟩, _⟩ := law (i - 1) (by omega)
        have hne' := hne j (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hne'
        exact hne' hij.symm
  exact ⟨hpos, hinj⟩

private theorem full_growth_of_moments {a : ℕ → ℕ} (hinj : Function.Injective a)
    (hSig : ∃ C N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M,
      (a i / 10 ^ min ((a i).factorization 2) ((a i).factorization 5)) ≤ C * M ^ 2)
    (hV10 : ∃ C N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M,
      min ((a i).factorization 2) ((a i).factorization 5) ≤ C * M) :
    ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ i, a i < b ^ k → a i ∈ S) → (b - 1) ^ k < S.card := by
  let v10 := fun x : ℕ => min (x.factorization 2) (x.factorization 5)
  let sigPart := fun x : ℕ => x / 10 ^ v10 x
  intro b hb
  obtain ⟨C1raw, N1, hC1raw⟩ := hSig
  obtain ⟨C2raw, N2, hC2raw⟩ := hV10
  let C1 := C1raw + 1
  let C2 := C2raw + 1
  have hC1 : ∀ M ≥ N1, ∑ i ∈ Finset.range M, sigPart (a i) ≤ C1 * M ^ 2 := fun M hM =>
    (hC1raw M hM).trans (Nat.mul_le_mul_right _ (Nat.le_succ C1raw))
  have hC2 : ∀ M ≥ N2, ∑ i ∈ Finset.range M, v10 (a i) ≤ C2 * M := fun M hM =>
    (hC2raw M hM).trans (Nat.mul_le_mul_right _ (Nat.le_succ C2raw))
  let T := 4 * C2
  let B := 4 * C1 * 10 ^ T
  have hB_pos : 0 < B := by dsimp only [B, C1]; positivity
  let u := b - 1
  have hu_pos : 0 < u := by dsimp only [u]; omega
  have hu1 : u + 1 = b := by dsimp only [u]; omega
  let m := 3 * B + B * max N1 N2 + 4
  let k := u * m
  have hstep : 2 * u ^ u ≤ b ^ u := by
    simpa [hu1] using two_pow_ge_mul u hu_pos
  have hpow_m : 2 ^ m * u ^ k ≤ b ^ k := by
    have h1 := Nat.pow_le_pow_left hstep m
    rw [mul_pow, ← pow_mul u u m, ← pow_mul b u m] at h1
    exact h1
  have hm_lt : m < 2 ^ m := Nat.lt_pow_self (by decide : 1 < 2)
  have hu_pow_pos : 1 ≤ u ^ k := Nat.one_le_pow k u hu_pos
  have hbk_big : B * max N1 N2 ≤ b ^ k := by
    calc
      B * max N1 N2 ≤ m := by dsimp only [m]; omega
      _ ≤ 2 ^ m := hm_lt.le
      _ ≤ 2 ^ m * u ^ k := Nat.le_mul_of_pos_right _ hu_pow_pos
      _ ≤ b ^ k := hpow_m
  have hbk_dom : 2 * B * u ^ k + B < b ^ k := by
    have h1 : 3 * B + 1 ≤ 2 ^ m := (show 3 * B + 1 ≤ m by dsimp only [m]; omega).trans hm_lt.le
    have h2 : (3 * B + 1) * u ^ k ≤ 2 ^ m * u ^ k := Nat.mul_le_mul_right _ h1
    have h3 : 2 * B * u ^ k + B < (3 * B + 1) * u ^ k := by
      have : B ≤ B * u ^ k := Nat.le_mul_of_pos_right B hu_pow_pos
      nlinarith
    exact h3.trans_le (h2.trans hpow_m)
  refine ⟨k, fun S hS => ?_⟩
  let M := b ^ k / B
  have hM_ge : max N1 N2 ≤ M :=
    (Nat.le_div_iff_mul_le hB_pos).mpr (by rw [Nat.mul_comm]; exact hbk_big)
  have hBM_le : B * M ≤ b ^ k := Nat.mul_div_le (b ^ k) B
  have hM_low : 2 * u ^ k < M := by
    have hgt : b ^ k < B * (M + 1) := by
      have hdm : B * M + b ^ k % B = b ^ k := Nat.div_add_mod (b ^ k) B
      have hmod := Nat.mod_lt (b ^ k) hB_pos
      nlinarith
    nlinarith
  let U := Finset.range M
  let BadV := U.filter (fun i => T ≤ v10 (a i))
  let BadS := U.filter (fun i => b ^ k ≤ sigPart (a i) * 10 ^ T)
  let Good := U.filter (fun i => v10 (a i) < T ∧ sigPart (a i) * 10 ^ T < b ^ k)
  have hBadV : 4 * BadV.card ≤ M := by
    have hsum : T * BadV.card ≤ C2 * M := by
      calc
        T * BadV.card = ∑ _i ∈ BadV, T := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ BadV, v10 (a i) :=
          Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
        _ ≤ ∑ i ∈ U, v10 (a i) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ C2 * M := hC2 M ((le_max_right N1 N2).trans hM_ge)
    have hmul : C2 * (4 * BadV.card) ≤ C2 * M := by dsimp only [T] at hsum; linarith
    exact Nat.le_of_mul_le_mul_left hmul (by dsimp only [C2]; positivity)
  have hBadS : 4 * BadS.card ≤ M := by
    have hsum : b ^ k * BadS.card ≤ (C1 * 10 ^ T * M) * M := by
      calc
        b ^ k * BadS.card = ∑ _i ∈ BadS, b ^ k := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ BadS, sigPart (a i) * 10 ^ T :=
          Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
        _ ≤ ∑ i ∈ U, sigPart (a i) * 10 ^ T :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = (∑ i ∈ U, sigPart (a i)) * 10 ^ T := (Finset.sum_mul U _ (10 ^ T)).symm
        _ ≤ (C1 * M ^ 2) * 10 ^ T :=
          Nat.mul_le_mul_right _ (hC1 M ((le_max_left N1 N2).trans hM_ge))
        _ = (C1 * 10 ^ T * M) * M := by ring
    have h4sum := Nat.mul_le_mul_left 4 hsum
    have h4rhs : 4 * ((C1 * 10 ^ T * M) * M) = (B * M) * M := by dsimp only [B]; ring
    rw [h4rhs] at h4sum
    have hle : b ^ k * (4 * BadS.card) ≤ b ^ k * M := by
      calc
        b ^ k * (4 * BadS.card) = 4 * (b ^ k * BadS.card) := by ring
        _ ≤ (B * M) * M := h4sum
        _ ≤ b ^ k * M := Nat.mul_le_mul_right M hBM_le
    exact Nat.le_of_mul_le_mul_left hle (Nat.pow_pos (by omega : 0 < b))
  have hcover : U ⊆ Good ∪ (BadV ∪ BadS) := by
    intro i hi
    by_cases hv1 : T ≤ v10 (a i)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hv1⟩))
    · by_cases hs1 : b ^ k ≤ sigPart (a i) * 10 ^ T
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, hs1⟩))
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, by omega, by omega⟩)
  have hGood_card : M ≤ 2 * Good.card := by
    have hU : M = U.card := (Finset.card_range M).symm
    have hle := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    omega
  have himg_sub : Good.image a ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, hv_lt, hs_lt⟩ := Finset.mem_filter.mp hi
    apply hS i
    have hpow : 10 ^ v10 (a i) ≤ 10 ^ T := Nat.pow_le_pow_right (by decide) hv_lt.le
    calc
      a i = 10 ^ v10 (a i) * sigPart (a i) := (eq_pow_ten_mul_sigPart (a i)).symm
      _ ≤ 10 ^ T * sigPart (a i) := Nat.mul_le_mul_right _ hpow
      _ = sigPart (a i) * 10 ^ T := Nat.mul_comm _ _
      _ < b ^ k := hs_lt
  have hGood_le_S : Good.card ≤ S.card := by
    have hinj' : (Good.image a).card = Good.card :=
      Finset.card_image_of_injective Good hinj
    rw [← hinj']
    exact Finset.card_le_card himg_sub
  change u ^ k < S.card
  omega

/-- Quadratic cumulative bound on `sigPart (a i)` for the finite queue stream. -/
def H1 : Prop :=
  let v10 := fun x : ℕ => min (x.factorization 2) (x.factorization 5)
  let sigPart := fun x : ℕ => x / 10 ^ v10 x
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0 :: v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i + 1)) n = digitStr a (n + 1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧ C r (a (n + 1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) →
    ∃ K N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, sigPart (a i) ≤ K * M ^ 2

/-- Linear cumulative bound on `v10 (a i)` for the finite queue stream. -/
def H2 : Prop :=
  let v10 := fun x : ℕ => min (x.factorization 2) (x.factorization 5)
  let D := fun x : ℕ => (Nat.digits 10 x).reverse
  let C := fun r x : ℕ => ∃ u, D r = D x ++ u ∧ ∀ v, u ≠ 0 :: v
  ∀ a : ℕ → ℕ, (∀ i ≤ 11, a i = [1, 109, 878, 8, 6, 14, 20, 3, 4, 2, 37, 63][i]?.getD 0) →
    (∀ n ≥ 11, ∃ r,
      digitStr (fun i => a i + a (i + 1)) n = digitStr a (n + 1) ++ D r ∧
      (∀ i ≤ n, a i < r) ∧
      (0 < a (n + 1) ∧ (∀ i ≤ n, a i ≠ a (n + 1)) ∧ C r (a (n + 1))) ∧
      ∀ x, 0 < x → C r x → (∀ i ≤ n, a i ≠ x) → a (n + 1) ≤ x) →
    ∃ K N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, v10 (a i) ≤ K * M

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R2_H2_R2.H1 := by
  intro hSig hV10 a seed law
  let v10 := fun x : ℕ => min (x.factorization 2) (x.factorization 5)
  let sigPart := fun x : ℕ => x / 10 ^ v10 x
  dsimp only
  intro k hk N
  obtain ⟨hpos, hinj⟩ := pos_and_inj_of_seed_law seed law
  have hfull := full_growth_of_moments hinj (hSig a seed law) (hV10 a seed law)
  let P := fun x : ℕ => ∃ j ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a j)).reverse
  let A := fun t : ℕ => (Finset.range (10 ^ t)).filter P
  by_contra! h
  let M := 2 * k * 10 ^ k
  have hM : 0 < M := by unfold M; positivity
  let P0 := 10 * M - 1
  have hP0 : 1 ≤ P0 := by unfold P0; omega
  have hratio : (2 * 10 ^ k - 1) * M ^ k ≤ 2 * P0 ^ k := by
    have hbl := binom_lower (10 * M) k (by omega)
    have h1 := Nat.mul_le_mul_left 2 hbl
    have hpow : (10 * M) ^ k = 10 ^ k * M ^ k := mul_pow 10 M k
    have hterm : 2 * k * (10 * M) ^ (k - 1) ≤ M ^ k := by
      calc
        2 * k * (10 * M) ^ (k - 1) = (2 * k * 10 ^ (k - 1)) * M ^ (k - 1) := by
          rw [mul_pow]; ring
        _ ≤ M * M ^ (k - 1) := Nat.mul_le_mul_right _ (by
          have : 10 ^ (k - 1) ≤ 10 ^ k := Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1)
          unfold M; nlinarith)
        _ = M ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
    have heq : (2 * 10 ^ k - 1) * M ^ k + M ^ k = 2 * (10 * M) ^ k := by
      rw [hpow]
      calc
        (2 * 10 ^ k - 1) * M ^ k + M ^ k = ((2 * 10 ^ k - 1) + 1) * M ^ k := by ring
        _ = 2 * (10 ^ k * M ^ k) := by rw [show 2 * 10 ^ k - 1 + 1 = 2 * 10 ^ k by omega]; ring
    have heq2 : 2 * (k * (10 * M) ^ (k - 1)) = 2 * k * (10 * M) ^ (k - 1) := by ring
    rw [Nat.mul_add, heq2] at h1
    change (2 * 10 ^ k - 1) * M ^ k ≤ 2 * (10 * M - 1) ^ k
    omega
  have hmono_A : Monotone (fun t => (A t).card) := by
    intro t1 t2 hle
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hr, hpx⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hr).trans_le (Nat.pow_le_pow_right (by decide) hle)), hpx⟩
  let q := fun t => (A t).card + 12
  have hmono_q : Monotone q := fun _ _ hle => Nat.add_le_add_right (hmono_A hle) 12
  have hstep (n : ℕ) (hn : N ≤ n) : 2 * q (n + k) ≤ (2 * 10 ^ k - 1) * q n := by
    have hn' : 2 * (A (n + k)).card + (A n).card ≤ 2 * (10 ^ k * (A n).card) := h n hn
    have h10k : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
    have hA : 2 * (A (n + k)).card ≤ (2 * 10 ^ k - 1) * (A n).card := by
      have : (2 * 10 ^ k - 1) * (A n).card + (A n).card = 2 * (10 ^ k * (A n).card) := by
        calc
          (2 * 10 ^ k - 1) * (A n).card + (A n).card = ((2 * 10 ^ k - 1) + 1) * (A n).card := by ring
          _ = 2 * (10 ^ k * (A n).card) := by rw [show 2 * 10 ^ k - 1 + 1 = 2 * 10 ^ k by omega]; ring
      omega
    have h12 : 2 * 12 ≤ (2 * 10 ^ k - 1) * 12 := Nat.mul_le_mul_right 12 (by
      have : 10 ≤ 10 ^ k := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hk
      omega)
    dsimp only [q]; rw [Nat.mul_add, Nat.mul_add]; omega
  let K := M ^ (N + k) * q (N + k)
  have hK : 0 < K := Nat.mul_pos (Nat.pow_pos hM) (by dsimp only [q]; omega)
  have hbound (n : ℕ) : M ^ n * q n ≤ K * P0 ^ n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hlt : n < N + k
      · calc
          M ^ n * q n ≤ M ^ (N + k) * q (N + k) :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hM hlt.le) (hmono_q hlt.le)
          _ = K * 1 := by simp [K]
          _ ≤ K * P0 ^ n := Nat.mul_le_mul_left K (Nat.one_le_pow _ _ hP0)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
        rw [Nat.add_comm]
        apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
        calc
          2 * (M ^ (m + k) * q (m + k)) = M ^ k * (M ^ m * (2 * q (m + k))) := by rw [pow_add]; ring
          _ ≤ M ^ k * (M ^ m * ((2 * 10 ^ k - 1) * q m)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hstep m (by omega)))
          _ = ((2 * 10 ^ k - 1) * M ^ k) * (M ^ m * q m) := by ring
          _ ≤ (2 * P0 ^ k) * (K * P0 ^ m) := Nat.mul_le_mul hratio (ih m (by omega))
          _ = 2 * (K * P0 ^ (m + k)) := by rw [pow_add]; ring
  let w := P0 * (K + 1)
  have hw_pos : 1 ≤ w := by unfold w; exact Nat.mul_pos hP0 (by omega)
  let b := 10 ^ w
  have hb : 1 < b := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨j, hj⟩ := hfull b hb
  have hj_pos : 1 ≤ j := by
    by_contra! hz
    have hj0 : j = 0 := by omega
    subst hj0
    have hcontra := hj ∅ (fun i hi => by
      have := hpos i; simp at hi; omega)
    simp at hcontra
  let S := (Finset.range (10 ^ (w * j))).filter (fun x => ∃ i, a i = x)
  have hS_big : (b - 1) ^ j < S.card := by
    apply hj S
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, i, rfl⟩
    simpa [b, pow_mul] using hi
  have hS_le_q : S.card ≤ q (w * j) := by
    have sub : S ⊆ A (w * j) ∪ (Finset.range 12).image a := by
      intro x hx
      obtain ⟨hr, i, rfl⟩ := Finset.mem_filter.mp hx
      by_cases h12 : i < 12
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h12, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hr, i, by omega, ⟨[], by simp⟩⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _))
  have hstep_w : (K + 1) * P0 ^ w ≤ M ^ w * (b - 1) := by
    have h1 : 2 ^ (K + 1) * P0 ^ w ≤ (P0 + 1) ^ w := by
      have hbase := two_pow_ge_mul P0 hP0
      have hpow := Nat.pow_le_pow_left hbase (K + 1)
      rw [mul_pow, ← pow_mul P0 P0 (K + 1), ← pow_mul (P0 + 1) P0 (K + 1)] at hpow
      exact hpow
    have hP0_succ : P0 + 1 = 10 * M := by unfold P0; omega
    rw [hP0_succ, mul_pow] at h1
    have h2K : 2 * (K + 1) ≤ 2 ^ (K + 1) := by
      have h := pow_two_ge_succ K
      rw [pow_succ']
      omega
    have h2 : 2 * ((K + 1) * P0 ^ w) ≤ b * M ^ w := by
      calc
        2 * ((K + 1) * P0 ^ w) = (2 * (K + 1)) * P0 ^ w := by ring
        _ ≤ 2 ^ (K + 1) * P0 ^ w := Nat.mul_le_mul_right _ h2K
        _ ≤ 10 ^ w * M ^ w := h1
        _ = b * M ^ w := rfl
    have hb2 : b ≤ 2 * (b - 1) := by omega
    have h3 : b * M ^ w ≤ 2 * (M ^ w * (b - 1)) := by
      calc
        b * M ^ w ≤ (2 * (b - 1)) * M ^ w := Nat.mul_le_mul_right _ hb2
        _ = 2 * (M ^ w * (b - 1)) := by ring
    omega
  have hpow_j : (K + 1) ^ j * P0 ^ (w * j) ≤ M ^ (w * j) * (b - 1) ^ j := by
    have h1 := Nat.pow_le_pow_left hstep_w j
    rw [mul_pow, mul_pow, ← pow_mul P0 w j, ← pow_mul M w j] at h1
    exact h1
  have hK_le : K + 1 ≤ (K + 1) ^ j := by
    calc
      K + 1 = (K + 1) ^ 1 := (pow_one _).symm
      _ ≤ (K + 1) ^ j := Nat.pow_le_pow_right (by omega) hj_pos
  have hstrict : K * P0 ^ (w * j) < M ^ (w * j) * (b - 1) ^ j := by
    have hposP : 0 < P0 ^ (w * j) := Nat.pow_pos hP0
    have hlt1 : K * P0 ^ (w * j) < (K + 1) * P0 ^ (w * j) :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self K) hposP
    exact hlt1.trans_le ((Nat.mul_le_mul_right _ hK_le).trans hpow_j)
  have hup := hbound (w * j)
  have hlow : M ^ (w * j) * (b - 1) ^ j < M ^ (w * j) * q (w * j) :=
    Nat.mul_lt_mul_of_pos_left (hS_big.trans_le hS_le_q) (Nat.pow_pos hM)
  omega

end OMA.R_oeis_a301743_R1_H2_R2_H2_R2_H1_R1
