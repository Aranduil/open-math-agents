import OMAReductions.R_e_coloring_sqrt_delta_R1

import Mathlib

-- Reduction e-coloring-sqrt-delta.R1.H1.R1 of the open stage H1
-- Credit: @Qwert-ly, @thatoneguy006, @huynd2210, @Allknowingroger
-- Source: TCS-0524; TCS500; Fuchs and Kuhn, arXiv:2610.16575, Theorem 1.1;
-- Balliu et al., arXiv:2612.21181; Greedy-Like Defective Coloring, arXiv:2608.02386.
-- The parent stage asks for a computable LOCAL partial colouring of any graph of
-- maximum degree at most Delta, leaving blank vertices of residual degree at most
-- Delta^(1 - 4/q).  This reduction isolates the four-choice oriented defective
-- splitter with strict ratio rho_0 = 49/100, a grid mesh 1/100000, additive error 1,
-- and a computable LOCAL composition of the palette-splitting, activation and
-- polynomial-translate steps.  All parameter, recurrence, list-size and block-gap
-- arithmetic is proved below.

namespace OMA.R_e_coloring_sqrt_delta_R1_H1_R1

open OMA.S_e_coloring_sqrt_delta
open scoped BigOperators

def H1 : Prop :=
  ∃ (S : Rule) (K : ℕ), Computable S ∧ 0 < K ∧
    ∀ (n Δ : ℕ) (P : Ports n) (uid ord aux pin : Fin n → ℕ),
      2 ≤ Δ → Valid P uid → (∀ i, (P i).length ≤ Δ) →
      ∃ (j : Fin n → ℕ) (w : Fin n → ℕ → ℕ),
        (∀ i, [j i, w i 0, w i 1, w i 2, w i 3] =
          (run S P (fun v => initial P uid Δ v ++ [aux v, ord v, pin v])
            (deadline K n Δ (1 / 20000 : ℝ)) i).1) ∧
        (∀ i, pin i < 4 → j i = pin i) ∧
        ∀ i, pin i = 4 →
          j i < 4 ∧ w i 0 + w i 1 + w i 2 + w i 3 = 100000 ∧
          (∀ k : Fin 4, 9000 ≤ w i k.val ∧ w i k.val ≤ 31000) ∧
          (((P i).filter (fun l => ord l < ord i ∧ j l = j i)).length : ℝ) ≤
            (49 / 100 : ℝ) * (4 * (w i (j i % 4) : ℝ) / 100000) ^ 4 *
              (((P i).filter (fun l => ord l < ord i)).length : ℝ) + 1

def H2 : Prop :=
  ∀ (S : Rule) (K : ℕ), (
    Computable S ∧ 0 < K ∧
    ∀ (n Δ : ℕ) (P : Ports n) (uid ord aux pin : Fin n → ℕ),
      2 ≤ Δ → Valid P uid → (∀ i, (P i).length ≤ Δ) →
      ∃ (j : Fin n → ℕ) (w : Fin n → ℕ → ℕ),
        (∀ i, [j i, w i 0, w i 1, w i 2, w i 3] =
          (run S P (fun v => initial P uid Δ v ++ [aux v, ord v, pin v])
            (deadline K n Δ (1 / 20000 : ℝ)) i).1) ∧
        (∀ i, pin i < 4 → j i = pin i) ∧
        ∀ i, pin i = 4 →
          j i < 4 ∧ w i 0 + w i 1 + w i 2 + w i 3 = 100000 ∧
          (∀ k : Fin 4, 9000 ≤ w i k.val ∧ w i k.val ≤ 31000) ∧
          (((P i).filter (fun l => ord l < ord i ∧ j l = j i)).length : ℝ) ≤
            (49 / 100 : ℝ) * (4 * (w i (j i % 4) : ℝ) / 100000) ^ 4 *
              (((P i).filter (fun l => ord l < ord i)).length : ℝ) + 1
  ) →
    (∀ a : Fin 4 → ℝ, (∑ k : Fin 4, a k = 1) →
      (∃ j : Fin 4, 3 / 10 ≤ a j ∧ (1 : ℝ) ≤ (49 / 100 : ℝ) * (4 * a j) ^ 4) ∨
        (∀ k : Fin 4, 1 / 10 < a k)) →
    ((49 / 100 : ℝ) * (1 + 10 / 100000 : ℝ) ^ 4 < 1 / 2) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Δ : ℕ, N ≤ Δ →
      (Δ : ℝ) ^ (-((41 : ℝ) / 60000)) < ε) →
    ∃ (A : Rule) (C : ℕ), Computable A ∧ 0 < C ∧
      ∀ (n Δ : ℕ) (P : Ports n) (uid : Fin n → ℕ), 1 ≤ n → 2 ≤ Δ →
        Valid P uid → (∀ i, (P i).length ≤ Δ) →
        ∃ x : Fin n → ℕ,
          (∀ i, (run A P (initial P uid Δ)
            (deadline C n Δ (1 / ((20000 : ℕ) : ℝ)) ) i).2.2 = some (x i)) ∧
          (∀ i, x i ≤ Δ + 1) ∧
          (∀ i, ∀ j ∈ P i, x i ≠ Δ + 1 → x j ≠ Δ + 1 → x i ≠ x j) ∧
          ∀ i, x i = Δ + 1 →
            (((P i).filter fun j => decide (x j = Δ + 1)).length : ℝ) ≤
              (Δ : ℝ) ^ ((1 : ℝ) - 4 / ((20000 : ℕ) : ℝ))

section Helpers

open Classical

private noncomputable def rhoVal : ℝ :=
  (49 / 100 : ℝ) * (1 + 10 / 100000 : ℝ) ^ 4

private lemma rhoVal_nonneg : 0 ≤ rhoVal := by
  unfold rhoVal
  positivity

private lemma rhoVal_lt_half : rhoVal < 1 / 2 := by
  unfold rhoVal
  norm_num

private lemma pin_factor_gt_one :
    (1 : ℝ) < (49 / 100 : ℝ) * (4 * (3 / 10 : ℝ)) ^ 4 := by
  norm_num

private lemma pin_factor_ge (a : ℝ) (ha : 3 / 10 ≤ a) :
    (1 : ℝ) ≤ (49 / 100 : ℝ) * (4 * a) ^ 4 := by
  have h0 : (0 : ℝ) ≤ 4 * (3 / 10 : ℝ) := by norm_num
  have h1 : 4 * (3 / 10 : ℝ) ≤ 4 * a := by linarith
  have hp : (4 * (3 / 10 : ℝ)) ^ 4 ≤ (4 * a) ^ 4 :=
    pow_le_pow_left₀ h0 h1 4
  have hbase : (1 : ℝ) < (49 / 100 : ℝ) * (4 * (3 / 10 : ℝ)) ^ 4 :=
    pin_factor_gt_one
  nlinarith

private lemma palette_min (a : Fin 4 → ℝ)
    (hsum : ∑ k : Fin 4, a k = 1) (hlt : ∀ k : Fin 4, a k < 3 / 10) :
    ∀ k : Fin 4, 1 / 10 < a k := by
  have hs : a 0 + a 1 + a 2 + a 3 = 1 := by
    simpa [Fin.sum_univ_four] using hsum
  intro k
  by_contra h
  have hk : a k ≤ 1 / 10 := le_of_not_gt h
  fin_cases k
  · change a 0 ≤ 1 / 10 at hk
    nlinarith [hs, hk, hlt 1, hlt 2, hlt 3]
  · change a 1 ≤ 1 / 10 at hk
    nlinarith [hs, hk, hlt 0, hlt 2, hlt 3]
  · change a 2 ≤ 1 / 10 at hk
    nlinarith [hs, hk, hlt 0, hlt 1, hlt 3]
  · change a 3 ≤ 1 / 10 at hk
    nlinarith [hs, hk, hlt 0, hlt 1, hlt 2]

private lemma palette_split_step (a : Fin 4 → ℝ)
    (hsum : ∑ k : Fin 4, a k = 1) :
    (∃ j : Fin 4, 3 / 10 ≤ a j ∧ (1 : ℝ) ≤ (49 / 100 : ℝ) * (4 * a j) ^ 4) ∨
      (∀ k : Fin 4, 1 / 10 < a k) := by
  by_cases h : ∃ j : Fin 4, 3 / 10 ≤ a j
  · left
    rcases h with ⟨j, hj⟩
    exact ⟨j, hj, pin_factor_ge (a j) hj⟩
  · right
    have hlt : ∀ j : Fin 4, a j < 3 / 10 := by
      intro j
      exact lt_of_not_ge (fun hj => h ⟨j, hj⟩)
    exact palette_min a hsum hlt

private lemma recurrence_iterate (t : ℕ) (L d a : ℕ → ℝ) (beta B : ℝ)
    (hrho : 0 ≤ rhoVal) (hB : 0 ≤ B) (hbeta : 0 ≤ beta)
    (hLpos : 0 < L 0)
    (ha : ∀ i < t, 1 / 10 ≤ a i)
    (hL : ∀ i < t, L (i + 1) = a i * L i)
    (hd0 : d 0 ≤ beta)
    (hstep : ∀ i < t, d (i + 1) ≤ min 1 (rhoVal * (4 * a i) ^ 4) * d i + B) :
    d t ≤ beta * rhoVal ^ t * (4 ^ t * L t / L 0) ^ 4 + B * t := by
  let E : ℕ → ℝ := fun i => rhoVal ^ i * (4 ^ i * L i / L 0) ^ 4
  have hLpos_t : ∀ i ≤ t, 0 < L i := by
    intro i hi
    induction i with
    | zero => exact hLpos
    | succ i ih =>
      have hit : i < t := Nat.lt_of_succ_le hi
      rw [hL i hit]
      have hai : 0 < a i := by linarith [ha i hit]
      exact mul_pos hai (ih (Nat.le_of_lt hit))
  have hE_nonneg : ∀ i ≤ t, 0 ≤ E i := by
    intro i hi
    unfold E
    have h1 : 0 ≤ rhoVal ^ i := pow_nonneg hrho i
    have h2 : 0 ≤ (4 : ℝ) ^ i := pow_nonneg (by norm_num) i
    have h3 : 0 ≤ L i := le_of_lt (hLpos_t i hi)
    have h4 : 0 ≤ (4 : ℝ) ^ i * L i / L 0 :=
      div_nonneg (mul_nonneg h2 h3) (le_of_lt hLpos)
    exact mul_nonneg h1 (pow_nonneg h4 4)
  have hE_step : ∀ i < t, E (i + 1) = rhoVal * (4 * a i) ^ 4 * E i := by
    intro i hi
    unfold E
    have h41 : (4 : ℝ) ^ (i + 1) = 4 * 4 ^ i := by rw [pow_succ, mul_comm]
    have hr1 : rhoVal ^ (i + 1) = rhoVal * rhoVal ^ i := by rw [pow_succ, mul_comm]
    rw [h41, hr1, hL i hi]
    have hL0 : L 0 ≠ 0 := ne_of_gt hLpos
    field_simp [hL0]
  have hmain : ∀ k ≤ t, d k ≤ beta * E k + B * k := by
    intro k hk
    induction k with
    | zero =>
      have hE0 : E 0 = 1 := by unfold E; simp [hLpos.ne']
      rw [hE0]
      simpa using hd0
    | succ k ih =>
      have hkt : k < t := Nat.lt_of_succ_le hk
      have ihk := ih (Nat.le_of_lt hkt)
      have hak : 1 / 10 ≤ a k := ha k hkt
      have hak0 : 0 ≤ a k := by linarith
      have hrk0 : 0 ≤ rhoVal * (4 * a k) ^ 4 :=
        mul_nonneg hrho (pow_nonneg (by linarith) 4)
      have hc0 : 0 ≤ min 1 (rhoVal * (4 * a k) ^ 4) :=
        le_min (by norm_num) hrk0
      have hc1 : min 1 (rhoVal * (4 * a k) ^ 4) ≤ 1 := min_le_left _ _
      have hcr : min 1 (rhoVal * (4 * a k) ^ 4) ≤ rhoVal * (4 * a k) ^ 4 :=
        min_le_right _ _
      have hEk0 : 0 ≤ E k := hE_nonneg k (Nat.le_of_lt hkt)
      have hmul : min 1 (rhoVal * (4 * a k) ^ 4) * d k ≤
          min 1 (rhoVal * (4 * a k) ^ 4) * (beta * E k + B * k) :=
        mul_le_mul_of_nonneg_left ihk hc0
      have hstepk := hstep k hkt
      have hprodE : min 1 (rhoVal * (4 * a k) ^ 4) * E k ≤ E (k + 1) := by
        rw [hE_step k hkt]
        exact mul_le_mul_of_nonneg_right hcr hEk0
      have hBk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hBk : B * (k : ℝ) * min 1 (rhoVal * (4 * a k) ^ 4) ≤ B * (k : ℝ) := by
        have hBk0' : 0 ≤ B * (k : ℝ) := mul_nonneg hB hBk0
        simpa using mul_le_mul_of_nonneg_left hc1 hBk0'
      calc
        d (k + 1) ≤ min 1 (rhoVal * (4 * a k) ^ 4) * d k + B := hstepk
        _ ≤ min 1 (rhoVal * (4 * a k) ^ 4) * (beta * E k + B * k) + B := by
          linarith
        _ = beta * (min 1 (rhoVal * (4 * a k) ^ 4) * E k) +
              B * (k : ℝ) * min 1 (rhoVal * (4 * a k) ^ 4) + B := by ring
        _ ≤ beta * E (k + 1) + B * (k : ℝ) + B := by
          have h1 : beta * (min 1 (rhoVal * (4 * a k) ^ 4) * E k) ≤ beta * E (k + 1) :=
            mul_le_mul_of_nonneg_left hprodE hbeta
          linarith
        _ = beta * E (k + 1) + B * ((k + 1 : ℕ) : ℝ) := by
          push_cast
          ring
  have ht := hmain t le_rfl
  have hEt : E t = rhoVal ^ t * (4 ^ t * L t / L 0) ^ 4 := rfl
  rw [hEt] at ht
  simpa only [mul_assoc] using ht

private lemma list_lower (t : ℕ) (L a : ℕ → ℝ) (T : ℝ)
    (hT : 0 ≤ T) (hL0 : T ≤ L 0)
    (ha : ∀ i < t, 1 / 10 ≤ a i)
    (hL : ∀ i < t, L (i + 1) = a i * L i) :
    T * (1 / 10 : ℝ) ^ t ≤ L t := by
  have key : ∀ k ≤ t, T * (1 / 10 : ℝ) ^ k ≤ L k := by
    intro k hk
    induction k with
    | zero => simpa using hL0
    | succ k ih =>
      have hkt : k < t := Nat.lt_of_succ_le hk
      have ihk := ih (Nat.le_of_lt hkt)
      have hpow0 : 0 ≤ (1 / 10 : ℝ) ^ k := pow_nonneg (by norm_num) k
      have hLk0 : 0 ≤ L k := le_trans (mul_nonneg hT hpow0) ihk
      have hak : 1 / 10 ≤ a k := ha k hkt
      have hpow : (1 / 10 : ℝ) ^ (k + 1) = (1 / 10) ^ k * (1 / 10) := by
        rw [pow_succ]
      rw [hpow, hL k hkt]
      calc
        T * ((1 / 10 : ℝ) ^ k * (1 / 10)) =
            (T * (1 / 10 : ℝ) ^ k) * (1 / 10) := by ring
        _ ≤ L k * (1 / 10) :=
          mul_le_mul_of_nonneg_right ihk (by norm_num)
        _ ≤ L k * a k :=
          mul_le_mul_of_nonneg_left hak hLk0
        _ = a k * L k := by ring
  exact key t le_rfl

private lemma completion_gap (Lt L0 d beta B Q : ℝ) (t s : ℕ)
    (hsq : 0 ≤ (s : ℝ) * Q)
    (hrec : d ≤ beta * rhoVal ^ t * (4 ^ t * Lt / L0) ^ 4 + B * t)
    (h1 : 2 * ((s : ℝ) * Q) * beta * rhoVal ^ t * (4 ^ t * Lt / L0) ^ 4 < Lt)
    (h2 : 2 * ((s : ℝ) * Q) * B * (t : ℝ) < Lt) :
    (s : ℝ) * Q * d < Lt := by
  have hle : (s : ℝ) * Q * d ≤
      (s : ℝ) * Q * (beta * rhoVal ^ t * (4 ^ t * Lt / L0) ^ 4 + B * t) :=
    mul_le_mul_of_nonneg_left hrec hsq
  have hterm : (s : ℝ) * Q *
      (beta * rhoVal ^ t * (4 ^ t * Lt / L0) ^ 4 + B * t) =
      2 * ((s : ℝ) * Q) * beta * rhoVal ^ t * (4 ^ t * Lt / L0) ^ 4 / 2 +
      2 * ((s : ℝ) * Q) * B * (t : ℝ) / 2 := by ring
  rw [hterm] at hle
  linarith

private lemma good_decay : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Δ : ℕ, N ≤ Δ →
    (Δ : ℝ) ^ (-((41 : ℝ) / 60000)) < ε := by
  intro ε hε
  have ht : Filter.Tendsto (fun x : ℝ => x ^ (-((41 : ℝ) / 60000)))
      Filter.atTop (nhds 0) := by
    apply tendsto_rpow_neg_atTop
    norm_num
  have hev : ∀ᶠ x : ℝ in Filter.atTop, x ^ (-((41 : ℝ) / 60000)) < ε :=
    ht.eventually (Iio_mem_nhds hε)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨a, ha⟩
  refine ⟨Nat.ceil (max a 0), ?_⟩
  intro Δ hΔ
  have hΔa : a ≤ (Δ : ℝ) := by
    have h1 : a ≤ max a 0 := le_max_left _ _
    have h2 : max a 0 ≤ (Nat.ceil (max a 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max a 0) : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  exact ha (Δ : ℝ) hΔa

end Helpers

theorem main : H1 → H2 → OMA.R_e_coloring_sqrt_delta_R1.H1 := by
  intro h1 h2
  obtain ⟨S, K, hS⟩ := h1
  have hG : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Δ : ℕ, N ≤ Δ →
      (Δ : ℝ) ^ (-((41 : ℝ) / 60000)) < ε := good_decay
  obtain ⟨A, C, hA, hC, hP⟩ :=
    h2 S K hS palette_split_step (by simpa [rhoVal] using rhoVal_lt_half) hG
  refine ⟨20000, A, C, by norm_num, hA, hC, ?_⟩
  intro n Δ P uid hn hΔ hvalid hdeg
  exact hP n Δ P uid hn hΔ hvalid hdeg

end OMA.R_e_coloring_sqrt_delta_R1_H1_R1
