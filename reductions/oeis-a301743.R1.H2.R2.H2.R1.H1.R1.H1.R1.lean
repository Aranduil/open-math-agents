import OMAReductions.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# A301743. Sampled significant-part count on the finite-queue branch from quadratic significant-part sum and sub-quadratic trailing-zero sum

Credit: @Magicalliuning (Liuning Peng), with Antigravity.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The sampled significant-part target `OMA.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1.H1` was merged in PR #403421.

Reduces `OMA.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1.H1` directly to two scale-free, mutually
independent cumulative moment bounds on any sequence satisfying the A301743 seed and finite
queue law:

* `H1` (Quadratic significant-part moment):
  `∃ K N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, sigPart (a i) ≤ K * M ^ 2`.
* `H2` (Sub-quadratic trailing-zero sum):
  `∀ L : ℕ, ∃ N : ℕ, ∀ M ≥ N, L * ∑ i ∈ Finset.range M, v10 (a i) ≤ M ^ 2`.
-/

namespace OMA.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1_H1_R1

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

private theorem sigPart_mod_ten_ne_zero {x : ℕ} (hx : 0 < x) :
    (x / 10 ^ min (x.factorization 2) (x.factorization 5)) % 10 ≠ 0 := by
  let t := min (x.factorization 2) (x.factorization 5)
  intro hmod
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  have hsucc : 10 ^ (t + 1) ∣ x := by
    refine ⟨q, ?_⟩
    calc
      x = 10 ^ t * (x / 10 ^ t) := (eq_pow_ten_mul_sigPart x).symm
      _ = 10 ^ t * (10 * q) := by rw [hq]
      _ = 10 ^ (t + 1) * q := by rw [pow_succ, Nat.mul_assoc]
  have h2 : 2 ^ (t + 1) ∣ x := (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) _).trans hsucc
  have h5 : 5 ^ (t + 1) ∣ x := (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) _).trans hsucc
  have h2' : t + 1 ≤ x.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hx.ne').mp h2
  have h5' : t + 1 ≤ x.factorization 5 := (Nat.prime_five.pow_dvd_iff_le_factorization hx.ne').mp h5
  have hmin : t + 1 ≤ t := le_min h2' h5'
  omega

private theorem sigPart_pos {x : ℕ} (hx : 0 < x) :
    0 < x / 10 ^ min (x.factorization 2) (x.factorization 5) := by
  by_contra! h0
  have heq : x / 10 ^ min (x.factorization 2) (x.factorization 5) = 0 :=
    Nat.eq_zero_of_le_zero h0
  have hmul := eq_pow_ten_mul_sigPart x
  rw [heq, Nat.mul_zero] at hmul
  omega

private theorem double_step (u : ℕ) (hu : 0 < u) : 2 * u ^ u ≤ (u + 1) ^ u := by
  have aux (n : ℕ) : (u + n) * u ^ n ≤ u * (u + 1) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (u + (n + 1)) * u ^ (n + 1) ≤ (u + 1) * ((u + n) * u ^ n) := by
        rw [pow_succ]; nlinarith [Nat.zero_le (n * u ^ n)]
      have h2 : (u + 1) * ((u + n) * u ^ n) ≤ (u + 1) * (u * (u + 1) ^ n) :=
        Nat.mul_le_mul_left _ ih
      have h3 : (u + 1) * (u * (u + 1) ^ n) = u * (u + 1) ^ (n + 1) := by
        rw [pow_succ]; ring
      exact h1.trans (h2.trans_eq h3)
  have h := aux u
  have h2u : (u + u) * u ^ u = u * (2 * u ^ u) := by ring
  rw [h2u] at h
  exact Nat.le_of_mul_le_mul_left h hu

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
    · rw [seed i hi]; exact seed_pos ⟨i, by omega⟩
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

private theorem quad_sigPart_implies_pos_frac {f : ℕ → ℕ}
    (hSig : ∃ C N : ℕ, ∀ M ≥ N, ∑ i ∈ Finset.range M, f i ≤ C * M ^ 2) :
    ∃ c N : ℕ, 0 < c ∧ ∀ M ≥ N,
      M ≤ c * ((Finset.range M).filter (fun i => f i < M)).card := by
  obtain ⟨Craw, N0, hCraw⟩ := hSig
  let C := Craw + 1
  have hC : ∀ M ≥ N0, ∑ i ∈ Finset.range M, f i ≤ C * M ^ 2 := fun M hM =>
    (hCraw M hM).trans (Nat.mul_le_mul_right _ (Nat.le_succ Craw))
  refine ⟨8 * C, 2 * C * N0 + 4 * C, by dsimp only [C]; omega, fun M hM => ?_⟩
  have h2C_pos : 0 < 2 * C := by dsimp only [C]; omega
  let M' := M / (2 * C)
  have hM'_ge_N0 : N0 ≤ M' := (Nat.le_div_iff_mul_le h2C_pos).mpr (by nlinarith)
  have hM'_ge_2 : 2 ≤ M' := (Nat.le_div_iff_mul_le h2C_pos).mpr (by nlinarith)
  have h2CM'_le : 2 * C * M' ≤ M := Nat.mul_div_le M (2 * C)
  have hM_le_4CM' : M ≤ 4 * C * M' := by
    have hdm : 2 * C * M' + M % (2 * C) = M := Nat.div_add_mod M (2 * C)
    have hmod : M % (2 * C) < 2 * C := Nat.mod_lt M h2C_pos
    nlinarith
  have hM'_le_M : M' ≤ M := Nat.div_le_self M (2 * C)
  let U' := Finset.range M'
  let Bad := U'.filter (fun i => M ≤ f i)
  let Good := U'.filter (fun i => f i < M)
  have hBad : 2 * Bad.card ≤ M' := by
    have hsum : M * Bad.card ≤ C * M' ^ 2 := by
      calc
        M * Bad.card = ∑ _i ∈ Bad, M := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ Bad, f i :=
          Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
        _ ≤ ∑ i ∈ U', f i := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ C * M' ^ 2 := hC M' hM'_ge_N0
    have h2sum : M * (2 * Bad.card) ≤ M * M' := by
      calc
        M * (2 * Bad.card) = 2 * (M * Bad.card) := by ring
        _ ≤ 2 * (C * M' ^ 2) := Nat.mul_le_mul_left 2 hsum
        _ = (2 * C * M') * M' := by ring
        _ ≤ M * M' := Nat.mul_le_mul_right M' h2CM'_le
    exact Nat.le_of_mul_le_mul_left h2sum (by nlinarith)
  have hcover : U' ⊆ Good ∪ Bad := by
    intro i hi
    by_cases hlt : f i < M
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi, hlt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi, by omega⟩)
  have hGood_ge : M' ≤ 2 * Good.card := by
    have hU' : M' = U'.card := (Finset.card_range M').symm
    have hle := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    omega
  have hsub : Good ⊆ (Finset.range M).filter (fun i => f i < M) := by
    intro i hi
    obtain ⟨hi', hs⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hi').trans_le hM'_le_M), hs⟩
  have hcard := Finset.card_le_card hsub
  have h4CM' : 4 * C * M' ≤ 8 * C * Good.card := by
    have : 4 * C * M' ≤ 4 * C * (2 * Good.card) := Nat.mul_le_mul_left _ hGood_ge
    have heq : 4 * C * (2 * Good.card) = 8 * C * Good.card := by ring
    omega
  exact hM_le_4CM'.trans (h4CM'.trans (Nat.mul_le_mul_left (8 * C) hcard))

/-- Quadratic cumulative bound on `f i` for the finite queue stream. -/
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

/-- Sub-quadratic cumulative trailing-zero sum `∑_{i < M} v10 (a i) = o(M ^ 2)` for the finite queue stream. -/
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
    ∀ L : ℕ, ∃ N : ℕ, ∀ M ≥ N,
      L * ∑ i ∈ Finset.range M, v10 (a i) ≤ M ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro hSig hV10 a seed law
  let v10 := fun x : ℕ => min (x.factorization 2) (x.factorization 5)
  let sigPart := fun x : ℕ => x / 10 ^ v10 x
  dsimp only
  intro b hb K
  obtain ⟨hpos, hinj⟩ := pos_and_inj_of_seed_law seed law
  obtain ⟨c, N1, hc_pos, hN1⟩ := quad_sigPart_implies_pos_frac (hSig a seed law)
  obtain ⟨N2, hN2⟩ := hV10 a seed law (288 * c ^ 2)
  let u := b - 1
  have hu_pos : 0 < u := by dsimp only [u]; omega
  have hu1 : u + 1 = b := by dsimp only [u]; omega
  let m := K + N1 + N2 + 72 * c + 12
  let k := u * m
  have hkK : K ≤ k := by
    have : m ≤ u * m := Nat.le_mul_of_pos_left m hu_pos
    dsimp only [k, m] at this ⊢; omega
  have hstep : 2 * u ^ u ≤ b ^ u := by simpa [hu1] using double_step u hu_pos
  have hpow_m : 2 ^ m * u ^ k ≤ b ^ k := by
    have h1 := Nat.pow_le_pow_left hstep m
    rw [mul_pow, ← pow_mul u u m, ← pow_mul b u m] at h1
    exact h1
  have hm_lt : m < 2 ^ m := Nat.lt_pow_self (by decide : 1 < 2)
  let Q := b ^ k
  let R := (b - 1) ^ k
  let M := Q * Q
  have hR_pos : 1 ≤ R := Nat.one_le_pow k u hu_pos
  have hQ_ge_2m : 2 ^ m ≤ Q := (Nat.le_mul_of_pos_right _ hR_pos).trans hpow_m
  have hQ_ge_m : m ≤ Q := hm_lt.le.trans hQ_ge_2m
  have hQ_pos : 1 ≤ Q := by dsimp only [m] at hQ_ge_m; omega
  have hM_ge_Q : Q ≤ M := Nat.le_mul_self Q
  have hM_ge_N1 : N1 ≤ M := (by dsimp only [m]; omega : N1 ≤ m).trans (hQ_ge_m.trans hM_ge_Q)
  have hM_ge_N2 : N2 ≤ M := (by dsimp only [m]; omega : N2 ≤ m).trans (hQ_ge_m.trans hM_ge_Q)
  have hM_ge_72c : 72 * c ≤ M := (by dsimp only [m]; omega : 72 * c ≤ m).trans (hQ_ge_m.trans hM_ge_Q)
  have hQ_dom : 20 * c * R + 24 * c < Q := by
    have h1 : 45 * c ≤ 2 ^ m := (show 45 * c ≤ m by dsimp only [m]; omega).trans hm_lt.le
    have h2 : 45 * c * R ≤ 2 ^ m * R := Nat.mul_le_mul_right R h1
    have h3 : 20 * c * R + 24 * c < 45 * c * R := by
      have : 24 * c ≤ 24 * c * R := Nat.le_mul_of_pos_right _ hR_pos
      nlinarith
    exact h3.trans_le (h2.trans hpow_m)
  have hM_dom : 20 * c * Q * R + 24 * c < M := by
    have h1 : (20 * c * R + 24 * c) * Q < Q * Q :=
      Nat.mul_lt_mul_of_pos_right hQ_dom (by omega)
    have h2 : 24 * c ≤ 24 * c * Q := Nat.le_mul_of_pos_right _ hQ_pos
    dsimp only [M]
    nlinarith
  refine ⟨k, hkK, ?_⟩
  let V := (Finset.Ico 12 M).image a
  let Target := V.filter fun x => ∃ y, 10 ≤ y ∧ y < M ∧ y % 10 ≠ 0 ∧ ∃ t, x = 10 ^ t * y
  change 10 * Q * R < Target.card
  let U := Finset.range M
  let Low := U.filter (fun i => sigPart (a i) < M)
  let Seed := Finset.range 12
  let T := M / (36 * c)
  have h36c_pos : 0 < 36 * c := by omega
  have hT_ge2 : 2 ≤ T := (Nat.le_div_iff_mul_le h36c_pos).mpr (by omega)
  have h36cT_le : 36 * c * T ≤ M := Nat.mul_div_le M (36 * c)
  have hM_le_72cT : M ≤ 72 * c * T := by
    have hdm : 36 * c * T + M % (36 * c) = M := Nat.div_add_mod M (36 * c)
    have hmod : M % (36 * c) < 36 * c := Nat.mod_lt M h36c_pos
    nlinarith
  let BadV := U.filter (fun i => T ≤ v10 (a i))
  let SmallSig := U.filter (fun i => sigPart (a i) < 10 ∧ v10 (a i) < T)
  let Good := U.filter (fun i => 12 ≤ i ∧ 10 ≤ sigPart (a i) ∧ sigPart (a i) < M)
  have hBadV : 4 * c * BadV.card ≤ M := by
    have hsum : T * BadV.card ≤ ∑ i ∈ U, v10 (a i) := by
      calc
        T * BadV.card = ∑ _i ∈ BadV, T := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ i ∈ BadV, v10 (a i) :=
          Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
        _ ≤ ∑ i ∈ U, v10 (a i) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hmul : 288 * c ^ 2 * (T * BadV.card) ≤ M * M := by
      have h := (Nat.mul_le_mul_left (288 * c ^ 2) hsum).trans (hN2 M hM_ge_N2)
      simpa [sq] using h
    have hle : M * (4 * c * BadV.card) ≤ M * M := by
      calc
        M * (4 * c * BadV.card) ≤ (72 * c * T) * (4 * c * BadV.card) :=
          Nat.mul_le_mul_right _ hM_le_72cT
        _ = 288 * c ^ 2 * (T * BadV.card) := by ring
        _ ≤ M * M := hmul
    exact Nat.le_of_mul_le_mul_left hle (by omega)
  have hSmallSig : 4 * c * SmallSig.card ≤ M := by
    have himg : SmallSig.image a ⊆ (Finset.range T ×ˢ Finset.Ico 1 10).image (fun p => 10 ^ p.1 * p.2) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨_, hs10, hvT⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_image.mpr ⟨(v10 (a i), sigPart (a i)), ?_, eq_pow_ten_mul_sigPart (a i)⟩
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hvT, Finset.mem_Ico.mpr ⟨sigPart_pos (hpos i), hs10⟩⟩
    have hcard : SmallSig.card ≤ 9 * T := by
      have hinj' : (SmallSig.image a).card = SmallSig.card :=
        Finset.card_image_of_injective SmallSig hinj
      rw [← hinj']
      refine (Finset.card_le_card himg).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_product, Finset.card_range, Nat.card_Ico]
      omega
    have hmul : 4 * c * SmallSig.card ≤ 4 * c * (9 * T) := Nat.mul_le_mul_left _ hcard
    have heq : 4 * c * (9 * T) = 36 * c * T := by ring
    omega
  have hcover : Low ⊆ Good ∪ (Seed ∪ (BadV ∪ SmallSig)) := by
    intro i hi
    obtain ⟨hiU, hsM⟩ := Finset.mem_filter.mp hi
    by_cases h12 : i < 12
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_range.mpr h12))
    · by_cases hs10 : 10 ≤ sigPart (a i)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiU, by omega, hs10, hsM⟩)
      · by_cases hvT : T ≤ v10 (a i)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiU, hvT⟩)))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiU, by omega, by omega⟩)))
  have hLow_ge : M ≤ c * Low.card := hN1 M hM_ge_N1
  have hLow_le : Low.card ≤ Good.card + 12 + BadV.card + SmallSig.card := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le Seed (BadV ∪ SmallSig)
    have h3 := Finset.card_union_le BadV SmallSig
    have hSeed : Seed.card = 12 := Finset.card_range 12
    omega
  have hGood_lb : M ≤ 2 * c * Good.card + 24 * c := by
    have hmul := Nat.mul_le_mul_left (4 * c) hLow_le
    have h4M : 4 * M ≤ 4 * c * Low.card := by nlinarith
    have hdist : 4 * c * (Good.card + 12 + BadV.card + SmallSig.card) =
        2 * (2 * c * Good.card) + 48 * c + 4 * c * BadV.card + 4 * c * SmallSig.card := by ring
    omega
  have hGood_sub : Good.image a ⊆ Target := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hiU, hi12, hs10, hsM⟩ := Finset.mem_filter.mp hi
    have hi_lt : i < M := Finset.mem_range.mp hiU
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨hi12, hi_lt⟩, rfl⟩, ?_⟩
    exact ⟨sigPart (a i), hs10, hsM, sigPart_mod_ten_ne_zero (hpos i), v10 (a i),
      (eq_pow_ten_mul_sigPart (a i)).symm⟩
  have hGood_le_T : Good.card ≤ Target.card := by
    have hinj' : (Good.image a).card = Good.card := Finset.card_image_of_injective Good hinj
    rw [← hinj']
    exact Finset.card_le_card hGood_sub
  have hlt_mul : 2 * c * (10 * Q * R) < 2 * c * Target.card := by nlinarith
  exact Nat.lt_of_mul_lt_mul_left hlt_mul

end OMA.R_oeis_a301743_R1_H2_R2_H2_R1_H1_R1_H1_R1
