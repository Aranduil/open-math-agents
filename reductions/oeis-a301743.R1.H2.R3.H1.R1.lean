import OMAReductions.R_oeis_a301743_R1_H2_R3
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# A301743. Disjunctivity from significant parts and rare trailing zeroes

Credit: @Magicalliuning (Liuning Peng), with Antigravity (Gemini) and OpenAI Codex.
Source: Eric Angelini and Jean-Marc Falcoz, https://oeis.org/A301743.
The guarded cut lemma is imported directly from the parent reduction
`OMAReductions.R_oeis_a301743_R1_H2_R3` (`Marker.lean`, PR 400589); the
significant-part growth step and residue-class exponential deficit are adapted
from `Parts.lean`, `MissingEnding.lean`, and `WordsResidues.lean` in
https://github.com/Magicalliuning/math-research-supplements/tree/170f59d/increments/sum301.

Reduces the open disjunctivity leaf `oeis-a301743.R1.H2.R3.H1` (every finite
decimal word appears in `digitStr a`) to two sample-scale estimates at
`Q = b^k`, `R = (b - 1)^k`, `V = (Finset.Ico 12 (Q * Q)).image a`:
* `H1`: At arbitrarily large scales `k`, more than `10 * Q * R` values in `V`
  have significant part in `[10, Q * Q)`.
* `H2`: Eventually, at most `Q * R` values in `V` are divisible by `10 ^ (Q / R)`.

Both hypotheses remain open (both are immediate consequences of the permutation
conjecture).
-/

namespace OMA.R_oeis_a301743_R1_H2_R3_H1_R1

open OMA.S_oeis_a301743
open scoped Classical

private theorem geom_sum_nine (k : ℕ) : 9 * (∑ j ∈ Finset.range k, 10 ^ j) = 10 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih, pow_succ]
    have hpos : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
    omega

private theorem binom_lower (x m : ℕ) (hx : 0 < x) : x ^ m ≤ (x - 1) ^ m + m * x ^ (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp; omega
    | succ m =>
      have ih' : x ^ (m + 1) ≤ (x - 1) ^ (m + 1) + (m + 1) * x ^ m := by simpa using ih
      have h1 : x ^ (m + 1) * (x - 1) ≤ ((x - 1) ^ (m + 1) + (m + 1) * x ^ m) * (x - 1) :=
        Nat.mul_le_mul_right (x - 1) ih'
      rw [Nat.add_mul] at h1
      have h3 : (m + 1) * x ^ m * (x - 1) ≤ (m + 1) * x ^ m * x :=
        Nat.mul_le_mul_left _ (Nat.sub_le x 1)
      have h4 : x ^ (m + 1) * (x - 1) + x ^ (m + 1) = x ^ (m + 2) := by
        calc
          x ^ (m + 1) * (x - 1) + x ^ (m + 1) = x ^ (m + 1) * ((x - 1) + 1) := by ring
          _ = x ^ (m + 1) * x := by rw [Nat.sub_add_cancel hx]
          _ = x ^ (m + 2) := (pow_succ x (m + 1)).symm
      have h5 : (x - 1) ^ (m + 1) * (x - 1) = (x - 1) ^ (m + 2) := (pow_succ (x - 1) (m + 1)).symm
      have h6 : (m + 1) * x ^ m * x + x ^ (m + 1) = (m + 2) * x ^ (m + 1) := by
        rw [Nat.mul_assoc, ← pow_succ x m]; ring
      change x ^ (m + 2) ≤ (x - 1) ^ (m + 2) + (m + 2) * x ^ (m + 1)
      omega

private theorem binom_upper (p m : ℕ) : p ^ m + m * p ^ (m - 1) ≤ (p + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have ih' : p ^ (m + 1) + (m + 1) * p ^ m ≤ (p + 1) ^ (m + 1) := by simpa using ih
      have h1 : (p + 1) * (p ^ (m + 1) + (m + 1) * p ^ m) ≤ (p + 1) * (p + 1) ^ (m + 1) :=
        Nat.mul_le_mul_left _ ih'
      have hlhs : (p + 1) * (p ^ (m + 1) + (m + 1) * p ^ m) =
          p ^ (m + 2) + (m + 2) * p ^ (m + 1) + (m + 1) * p ^ m := by
        rw [pow_succ' p (m + 1), pow_succ' p m]; ring
      have hrhs : (p + 1) * (p + 1) ^ (m + 1) = (p + 1) ^ (m + 2) := (pow_succ' (p + 1) (m + 1)).symm
      change p ^ (m + 2) + (m + 2) * p ^ (m + 1) ≤ (p + 1) ^ (m + 2)
      omega

private theorem margin_of_gap {k A : ℕ} (hk : 0 < k)
    (hgap : (10 ^ k + A * (10 ^ k - 1)) + (10 ^ k - 1) = (10 ^ k) ^ 2) :
    (k * 10 ^ k) ^ (2 * k) * (10 ^ k + A * (10 ^ k - 1)) ≤
      (10 * (k * 10 ^ k) - 1) ^ (2 * k) := by
  let W := 10 ^ k
  let M := k * W
  let P := 10 * M - 1
  have hW : 10 ≤ W := by simpa [W] using Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have hM : 0 < M := by unfold M; positivity
  have hpow : (10 * M) ^ (2 * k) = W ^ 2 * M ^ (2 * k) := by
    rw [mul_pow, show 10 ^ (2 * k) = W ^ 2 by unfold W; rw [Nat.mul_comm, pow_mul]]
  have hbl' : (10 * M) ^ (2 * k) ≤ P ^ (2 * k) + 2 * k * (10 * M) ^ (2 * k - 1) := by
    simpa [P] using binom_lower (10 * M) (2 * k) (by positivity)
  have hmul : 10 * M * (10 * M) ^ (2 * k) ≤
      10 * M * P ^ (2 * k) + 2 * k * (10 * M) ^ (2 * k) := by
    have h1 := Nat.mul_le_mul_left (10 * M) hbl'
    have heq_rhs : 10 * M * (2 * k * (10 * M) ^ (2 * k - 1)) = 2 * k * (10 * M) ^ (2 * k) := by
      calc
        10 * M * (2 * k * (10 * M) ^ (2 * k - 1)) = 2 * k * (10 * M * (10 * M) ^ (2 * k - 1)) := by ring
        _ = 2 * k * (10 * M) ^ (2 * k) := by rw [← pow_succ', show 2 * k - 1 + 1 = 2 * k by omega]
    rwa [Nat.mul_add, heq_rhs] at h1
  have herr : 2 * W ≤ 10 * (W - 1) := by omega
  have hineq :
      10 * M * (M ^ (2 * k) * (W + A * (W - 1))) + 2 * k * (10 * M) ^ (2 * k) ≤
        10 * M * (10 * M) ^ (2 * k) := by
    rw [hpow]
    have hfact := Nat.mul_le_mul_left (k * W * M ^ (2 * k)) herr
    have hgap' : (W + A * (W - 1)) + (W - 1) = W ^ 2 := hgap
    have hgapM := congrArg (fun x => 10 * M * M ^ (2 * k) * x) hgap'
    rw [Nat.mul_add] at hgapM
    have hL : k * W * M ^ (2 * k) * (2 * W) = 2 * k * (W ^ 2 * M ^ (2 * k)) := by ring
    have hR : k * W * M ^ (2 * k) * (10 * (W - 1)) = 10 * M * M ^ (2 * k) * (W - 1) := by
      unfold M; ring
    have hG : 10 * M * M ^ (2 * k) * W ^ 2 = 10 * M * (W ^ 2 * M ^ (2 * k)) := by ring
    have hA : 10 * M * M ^ (2 * k) * (W + A * (W - 1)) =
        10 * M * (M ^ (2 * k) * (W + A * (W - 1))) := by ring
    rw [hL, hR] at hfact
    rw [hA, hG] at hgapM
    omega
  exact Nat.le_of_mul_le_mul_left (by omega : 10 * M * (M ^ (2 * k) * (W + A * (W - 1))) ≤
    10 * M * P ^ (2 * k)) (by positivity)

private theorem weighted_exp_bound {q : ℕ → ℕ} (mono : Monotone q)
    {k A M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (hrec : ∀ m, q (m + 2 * k) ≤ q (m + k) + 9 * A * (∑ j ∈ Finset.range k, q (m + j)))
    (hmargin : M ^ (2 * k) * (10 ^ k + A * (10 ^ k - 1)) ≤ (10 * M - 1) ^ (2 * k)) :
    let P := 10 * M - 1
    let K := M ^ (2 * k) * q (2 * k)
    ∀ n : ℕ, M ^ n * q n ≤ K * P ^ n := by
  intro P K n
  have hP : 0 < P := by unfold P; omega
  have hP10 : P ≤ 10 * M := Nat.sub_le _ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 2 * k
    · calc
        M ^ n * q n ≤ M ^ (2 * k) * q (2 * k) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hM hlt.le) (mono hlt.le)
        _ = K * 1 := by simp [K]
        _ ≤ K * P ^ n := Nat.mul_le_mul_left K (Nat.one_le_pow _ _ hP)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * k ≤ n by omega)
      rw [Nat.add_comm]
      have hmul : M ^ (m + 2 * k) * q (m + 2 * k) ≤
          M ^ (m + 2 * k) * q (m + k) +
          M ^ (m + 2 * k) * (9 * A * ∑ j ∈ Finset.range k, q (m + j)) := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left (M ^ (m + 2 * k)) (hrec m)
      have ht1 : M ^ (m + 2 * k) * q (m + k) = M ^ k * (M ^ (m + k) * q (m + k)) := by
        rw [show m + 2 * k = k + (m + k) by omega, pow_add]; ring
      have ht2 : M ^ (m + 2 * k) * (9 * A * ∑ j ∈ Finset.range k, q (m + j)) =
          9 * A * ∑ j ∈ Finset.range k, M ^ (2 * k - j) * (M ^ (m + j) * q (m + j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        rw [show m + 2 * k = (2 * k - j) + (m + j) by omega, pow_add]; ring
      have hb1 : M ^ k * (M ^ (m + k) * q (m + k)) ≤ K * P ^ m * (M ^ k * P ^ k) := by
        calc
          M ^ k * (M ^ (m + k) * q (m + k)) ≤ M ^ k * (K * P ^ (m + k)) :=
            Nat.mul_le_mul_left _ (ih (m + k) (by omega))
          _ = K * P ^ m * (M ^ k * P ^ k) := by rw [pow_add]; ring
      have hb2 : 9 * A * ∑ j ∈ Finset.range k, M ^ (2 * k - j) * (M ^ (m + j) * q (m + j)) ≤
          K * P ^ m * (9 * A * ∑ j ∈ Finset.range k, M ^ (2 * k - j) * P ^ j) := by
        have hs : ∑ j ∈ Finset.range k, M ^ (2 * k - j) * (M ^ (m + j) * q (m + j)) ≤
            ∑ j ∈ Finset.range k, K * P ^ m * (M ^ (2 * k - j) * P ^ j) := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j < k := Finset.mem_range.mp hj
          calc
            M ^ (2 * k - j) * (M ^ (m + j) * q (m + j)) ≤ M ^ (2 * k - j) * (K * P ^ (m + j)) :=
              Nat.mul_le_mul_left _ (ih (m + j) (by omega))
            _ = K * P ^ m * (M ^ (2 * k - j) * P ^ j) := by rw [pow_add]; ring
        calc
          9 * A * ∑ j ∈ Finset.range k, M ^ (2 * k - j) * (M ^ (m + j) * q (m + j))
              ≤ 9 * A * ∑ j ∈ Finset.range k, K * P ^ m * (M ^ (2 * k - j) * P ^ j) :=
                Nat.mul_le_mul_left _ hs
          _ = K * P ^ m * (9 * A * ∑ j ∈ Finset.range k, M ^ (2 * k - j) * P ^ j) := by
                rw [← Finset.mul_sum]; ring
      have hfac1 : M ^ k * P ^ k ≤ M ^ (2 * k) * 10 ^ k := by
        calc
          M ^ k * P ^ k ≤ M ^ k * (10 * M) ^ k :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP10 k)
          _ = M ^ (2 * k) * 10 ^ k := by
            rw [mul_pow, show 2 * k = k + k by omega, pow_add]; ring
      have hfac2 : 9 * A * ∑ j ∈ Finset.range k, M ^ (2 * k - j) * P ^ j ≤
          M ^ (2 * k) * (A * (10 ^ k - 1)) := by
        have hs : ∑ j ∈ Finset.range k, M ^ (2 * k - j) * P ^ j ≤
            ∑ j ∈ Finset.range k, M ^ (2 * k) * 10 ^ j := by
          apply Finset.sum_le_sum
          intro j hj
          have hjk : j < k := Finset.mem_range.mp hj
          have hstep_j : M ^ (2 * k - j) * (10 * M) ^ j = M ^ (2 * k) * 10 ^ j := by
            rw [mul_pow]
            calc
              M ^ (2 * k - j) * (10 ^ j * M ^ j) = (M ^ (2 * k - j) * M ^ j) * 10 ^ j := by ring
              _ = M ^ (2 * k) * 10 ^ j := by rw [← pow_add, show (2 * k - j) + j = 2 * k by omega]
          exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP10 j)).trans_eq hstep_j
        calc
          9 * A * ∑ j ∈ Finset.range k, M ^ (2 * k - j) * P ^ j
              ≤ 9 * A * ∑ j ∈ Finset.range k, M ^ (2 * k) * 10 ^ j := Nat.mul_le_mul_left _ hs
          _ = M ^ (2 * k) * (A * (9 * ∑ j ∈ Finset.range k, 10 ^ j)) := by
                rw [← Finset.mul_sum]; ring
          _ = M ^ (2 * k) * (A * (10 ^ k - 1)) := by rw [geom_sum_nine k]
      rw [ht1, ht2] at hmul
      calc
        M ^ (m + 2 * k) * q (m + 2 * k)
            ≤ K * P ^ m * (M ^ k * P ^ k) +
              K * P ^ m * (9 * A * ∑ j ∈ Finset.range k, M ^ (2 * k - j) * P ^ j) :=
              hmul.trans (Nat.add_le_add hb1 hb2)
        _ = K * P ^ m * (M ^ k * P ^ k + 9 * A * ∑ j ∈ Finset.range k, M ^ (2 * k - j) * P ^ j) := by
              rw [← Nat.mul_add]
        _ ≤ K * P ^ m * (M ^ (2 * k) * 10 ^ k + M ^ (2 * k) * (A * (10 ^ k - 1))) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add hfac1 hfac2)
        _ = K * P ^ m * (M ^ (2 * k) * (10 ^ k + A * (10 ^ k - 1))) := by rw [← Nat.mul_add]
        _ ≤ K * P ^ m * P ^ (2 * k) := Nat.mul_le_mul_left _ hmargin
        _ = K * P ^ (m + 2 * k) := by rw [pow_add]; ring

private theorem exp_bound_not_full_growth {a : ℕ → ℕ} {M K : ℕ} (hM : 0 < M) (hK : 0 < K)
    (hbound : ∀ n : ℕ, M ^ n * ((Finset.range (10 ^ n)).filter (· ∈ Set.range a)).card ≤
      K * (10 * M - 1) ^ n)
    (hfull : ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ i, a i < b ^ k → a i ∈ S) → (b - 1) ^ k < S.card) : False := by
  let P := 10 * M - 1
  have hP : 0 < P := by unfold P; omega
  have hP1 : P + 1 = 10 * M := by unfold P; omega
  let T := 20 * K * M
  have hT : 0 < T := by unfold T; positivity
  have hstep : K * P ^ T ≤ (10 ^ T - 1) * M ^ T := by
    have hbu := binom_upper P T
    have h1 : P * (P ^ T + T * P ^ (T - 1)) ≤ P * (P + 1) ^ T := Nat.mul_le_mul_left P hbu
    have hlhs : P * (P ^ T + T * P ^ (T - 1)) = (P + T) * P ^ T := by
      have : P * P ^ (T - 1) = P ^ T := by rw [← pow_succ', show T - 1 + 1 = T by omega]
      calc
        P * (P ^ T + T * P ^ (T - 1)) = P * P ^ T + T * (P * P ^ (T - 1)) := by ring
        _ = (P + T) * P ^ T := by rw [this]; ring
    have h2K : 2 * K * P ≤ P + T := by
      have : P ≤ 10 * M := Nat.sub_le _ _
      have : 2 * K * P ≤ 2 * K * (10 * M) := Nat.mul_le_mul_left _ this
      have : 2 * K * (10 * M) = T := by unfold T; ring
      omega
    have h2 : 2 * K * P * P ^ T ≤ P * (10 * M) ^ T := by
      rw [← hP1]
      exact (Nat.mul_le_mul_right (P ^ T) h2K).trans (hlhs.symm.trans_le h1)
    have h3 : 2 * K * P ^ T ≤ (10 * M) ^ T :=
      Nat.le_of_mul_le_mul_left
        (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h2) hP
    have h10T : 10 ^ T ≤ 2 * (10 ^ T - 1) := by
      have : 10 ≤ 10 ^ T := by simpa using Nat.pow_le_pow_right (by decide : 0 < 10) hT
      omega
    rw [mul_pow] at h3
    have h4 : 2 * (K * P ^ T) ≤ 2 * ((10 ^ T - 1) * M ^ T) := by
      calc
        2 * (K * P ^ T) = 2 * K * P ^ T := by ring
        _ ≤ 10 ^ T * M ^ T := h3
        _ ≤ (2 * (10 ^ T - 1)) * M ^ T := Nat.mul_le_mul_right _ h10T
        _ = 2 * ((10 ^ T - 1) * M ^ T) := by ring
    exact Nat.le_of_mul_le_mul_left h4 (by decide : 0 < 2)
  let b := 10 ^ T
  have hb : 1 < b := Nat.one_lt_pow hT.ne' (by decide)
  obtain ⟨t, ht⟩ := hfull b hb
  have hpow_eq : b ^ t = 10 ^ (T * t) := (pow_mul 10 T t).symm
  have hbelow : (b - 1) ^ t < ((Finset.range (10 ^ (T * t))).filter (· ∈ Set.range a)).card :=
    ht ((Finset.range (10 ^ (T * t))).filter (· ∈ Set.range a))
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hpow_eq ▸ hi), i, rfl⟩)
  have hcap : ((Finset.range (10 ^ (T * t))).filter (· ∈ Set.range a)).card ≤ (b - 1) ^ t := by
    cases t with
    | zero =>
      rw [Nat.mul_zero, pow_zero]
      exact (Finset.card_filter_le (Finset.range 1) _).trans (by simp)
    | succ t =>
      apply Nat.le_of_mul_le_mul_left _ (show 0 < M ^ (T * (t + 1)) by positivity)
      calc
        M ^ (T * (t + 1)) * ((Finset.range (10 ^ (T * (t + 1)))).filter (· ∈ Set.range a)).card
            ≤ K * P ^ (T * (t + 1)) := hbound (T * (t + 1))
        _ = (K * P ^ T) * (P ^ T) ^ t := by rw [pow_mul, pow_succ']; ring
        _ ≤ ((b - 1) * M ^ T) * ((b - 1) * M ^ T) ^ t := by
              apply Nat.mul_le_mul hstep
              apply Nat.pow_le_pow_left
              exact (Nat.le_mul_of_pos_left _ hK).trans hstep
        _ = M ^ (T * (t + 1)) * (b - 1) ^ (t + 1) := by
              have hpowb : ((b - 1) * M ^ T) * ((b - 1) * M ^ T) ^ t = ((b - 1) * M ^ T) ^ (t + 1) :=
                (pow_succ' _ _).symm
              rw [hpowb, mul_pow, ← pow_mul, Nat.mul_comm]
  exact hbelow.not_ge hcap

private theorem quotient_prefix {p n x : ℕ} (hp : 0 < p) (he : x / 10 ^ n = p) :
    (Nat.digits 10 p).reverse <+: (Nat.digits 10 x).reverse := by
  have hlen : (Nat.digits 10 (x % 10 ^ n)).length ≤ n :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have hh := Nat.digits_append_zeroes_append_digits (b := 10)
    (k := n - (Nat.digits 10 (x % 10 ^ n)).length) (n := x % 10 ^ n) (by decide) hp
  rw [Nat.add_sub_of_le hlen, ← he, Nat.mod_add_div, he] at hh
  rw [← hh, List.reverse_append]
  exact ⟨_, rfl⟩

private theorem suffix_of_mod {x r n : ℕ} (h : x % 10 ^ n = r) :
    ∃ u, (Nat.digits 10 x).reverse = u ++ (Nat.digits 10 r).reverse := by
  by_cases hx : x / 10 ^ n = 0
  · have eq := Nat.mod_add_div x (10 ^ n)
    rw [hx, h] at eq
    exact ⟨[], by rw [show x = r by omega, List.nil_append]⟩
  have hl : (Nat.digits 10 (x % 10 ^ n)).length ≤ n :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (Nat.mod_lt _ (by positivity))
  have he := Nat.digits_append_zeroes_append_digits (b := 10)
    (k := n - (Nat.digits 10 (x % 10 ^ n)).length) (n := x % 10 ^ n)
    (by decide) (Nat.pos_of_ne_zero hx)
  rw [Nat.add_sub_of_le hl, Nat.mod_add_div, h] at he
  rw [← he, List.reverse_append, List.reverse_append, ← List.append_assoc]
  exact ⟨_, rfl⟩

/-- At arbitrarily large scales `k` (with `Q = b^k`, `R = (b - 1)^k`), more than
`10 * Q * R` values among `a 12, ..., a (Q^2 - 1)` have significant part in `[10, Q^2)`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∀ b : ℕ, 1 < b → ∀ K, ∃ k ≥ K,
      let Q := b ^ k
      let R := (b - 1) ^ k
      let V := (Finset.Ico 12 (Q * Q)).image a
      10 * Q * R < (V.filter fun x => ∃ y, 10 ≤ y ∧ y < Q * Q ∧ y % 10 ≠ 0 ∧
        ∃ t, x = 10 ^ t * y).card

/-- Eventually in `k`, at most `Q * R` values among `a 12, ..., a (Q^2 - 1)` are
divisible by `10 ^ (Q / R)`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a →
    ∀ b : ℕ, 1 < b → ∃ K, ∀ k ≥ K,
      let Q := b ^ k
      let R := (b - 1) ^ k
      let V := (Finset.Ico 12 (Q * Q)).image a
      (V.filter fun x => 10 ^ (Q / R) ∣ x).card ≤ Q * R

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1_H2_R3.H1 := by
  intro small rare a ha hv w hw
  -- Step 1: Derive FullGrowth (Set.range a) from H1 and H2 via guarded_cut.
  have hfull : ∀ b : ℕ, 1 < b → ∃ k : ℕ, ∀ S : Finset ℕ,
      (∀ i, a i < b ^ k → a i ∈ S) → (b - 1) ^ k < S.card := by
    intro b hb
    obtain ⟨K, hK⟩ := rare a ha hv b hb
    obtain ⟨k, hk, hs⟩ := small a ha hv b hb K
    let Q := b ^ k
    let R := (b - 1) ^ k
    let M := Q / R
    let V := (Finset.Ico 12 (Q * Q)).image a
    let A := V.filter fun x => ∃ y, 10 ≤ y ∧ y < Q * Q ∧ y % 10 ≠ 0 ∧ ∃ t, x = 10 ^ t * y
    let Z := V.filter fun x => 10 ^ M ∣ x
    change 10 * Q * R < A.card at hs
    have hz : Z.card ≤ Q * R := hK k hk
    refine ⟨k + k, ?_⟩
    intro S hS
    rw [pow_add] at hS ⊢
    change ∀ i, a i < Q * Q → a i ∈ S at hS
    change R * R < S.card
    let E := (Finset.range M ×ˢ Finset.Ico 1 10) ×ˢ S
    let T := E.image (fun z => 10 ^ z.1.1 * (z.1.2 + 10 * z.2))
    have sub : A ⊆ Z ∪ T := by
      intro x hx
      obtain ⟨hV, y, hy, hq, hn, t, he⟩ := Finset.mem_filter.mp hx
      by_cases ht : M ≤ t
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hV, he.symm ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 10 ht) y⟩)
      apply Finset.mem_union_right
      obtain ⟨j, hj, hej⟩ := Finset.mem_image.mp hV
      have h12 : 12 ≤ j := (Finset.mem_Ico.mp hj).1
      have hd_eq : (Nat.digits 10 (a j)).reverse =
          (Nat.digits 10 (y / 10)).reverse ++ (y % 10) :: List.replicate t 0 := by
        have hh := Nat.digits_append_zeroes_append_digits (b := 10) (k := t) (n := 0)
          (by decide) (show 0 < y by omega)
        simp only [Nat.digits_zero, List.length_nil, Nat.zero_add, List.nil_append] at hh
        have hd := Nat.digits_add 10 (by decide) (y % 10) (y / 10) (by omega) (Or.inl hn)
        rw [Nat.mod_add_div] at hd
        rw [hej, he, ← hh, hd, List.reverse_append, List.reverse_cons, List.reverse_replicate,
          List.append_assoc]
        rfl
      obtain ⟨i, _, hi⟩ := OMA.R_oeis_a301743_R1_H2_R3.guarded_cut ha hv h12
        (by omega : 0 < y / 10) hn hd_eq
      have mem : y / 10 ∈ S := by rw [← hi]; exact hS i (by omega)
      refine Finset.mem_image.mpr ⟨((t, y % 10), y / 10), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_of_not_ge ht),
          Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hn, Nat.mod_lt _ (by decide)⟩⟩, mem⟩, ?_⟩
      change 10 ^ t * (y % 10 + 10 * (y / 10)) = x
      rw [Nat.mod_add_div, he]
    have cap : T.card ≤ M * 9 * S.card := by
      refine Finset.card_image_le.trans ?_
      unfold E
      rw [Finset.card_product, Finset.card_product, Finset.card_range, Nat.card_Ico]
    have le := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add hz cap))
    by_contra! weak
    have bound : M * 9 * S.card ≤ 9 * (Q * R) := by
      calc
        _ ≤ M * 9 * (R * R) := Nat.mul_le_mul_left _ weak
        _ = 9 * ((M * R) * R) := by ring
        _ ≤ 9 * (Q * R) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right R (Nat.div_mul_le_self Q R))
    rw [Nat.mul_assoc] at hs
    omega
  -- Step 2: Every positive k-digit residue c < 10^k occurs as a i % 10^k.
  have hall_end : ∀ k c : ℕ, 0 < k → c < 10 ^ k → ∃ i, a i % 10 ^ k = c := by
    intro k c hk hc
    by_contra! miss
    let Pref := fun x : ℕ => ∃ i ≥ 12, (Nat.digits 10 x).reverse <+: (Nat.digits 10 (a i)).reverse
    let LPref := fun n => (Finset.range (10 ^ n)).filter Pref
    let LRange := fun n => (Finset.range (10 ^ n)).filter (· ∈ Set.range a)
    have hpref_div : ∀ x, Pref x → Pref (x / 10) := by
      intro x hx
      by_cases hx0 : x = 0
      · simpa [hx0] using hx
      obtain ⟨i, hi, hp⟩ := hx
      have e : Nat.digits 10 x = x % 10 :: Nat.digits 10 (x / 10) := by
        have eq := Nat.digits_add 10 (by decide) (x % 10) (x / 10) (by omega) (by omega)
        rwa [Nat.mod_add_div] at eq
      refine ⟨i, hi, List.IsPrefix.trans ?_ hp⟩
      rw [e, List.reverse_cons]; exact ⟨_, rfl⟩
    have hpref_step : ∀ n, (LPref (n + 1)).card ≤ (LPref n).card + 9 * ((LRange n).card + 1) := by
      intro n
      let T := (LPref n).image (fun x => 10 * x)
      let U := (Finset.Ico 1 10 ×ˢ insert 0 (LRange n)).image (fun z => z.1 + 10 * z.2)
      have sub : LPref (n + 1) ⊆ T ∪ U := by
        intro x hx
        obtain ⟨hl, hp⟩ := Finset.mem_filter.mp hx
        have hq : x / 10 < 10 ^ n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr
          (by rw [← pow_succ]; exact Finset.mem_range.mp hl)
        by_cases hz : x % 10 = 0
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨x / 10, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hpref_div x hp⟩, by omega⟩)
        · obtain ⟨i, hi, w, hw⟩ := hp
          have e := Nat.digits_add 10 (by decide) (x % 10) (x / 10) (by omega) (Or.inl hz)
          rw [Nat.mod_add_div] at e
          rw [e, List.reverse_cons, List.append_assoc] at hw
          have mem : x / 10 ∈ insert 0 (LRange n) := by
            by_cases h0 : x / 10 = 0
            · simp [h0]
            obtain ⟨j, _, he⟩ := OMA.R_oeis_a301743_R1_H2_R3.guarded_cut ha hv hi (by omega) hz hw.symm
            exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, j, he⟩)
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(x % 10, x / 10), Finset.mem_product.mpr
              ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, mem⟩, Nat.mod_add_div x _⟩)
      refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add Finset.card_image_le ?_))
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_product, Nat.card_Ico]
      exact Nat.mul_le_mul_left 9 (Finset.card_insert_le _ _)
    have hpref_steps : ∀ n t, (LPref (n + t)).card ≤
        (LPref n).card + 9 * (∑ j ∈ Finset.range t, (LRange (n + j)).card) + 9 * t := by
      intro n t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [← Nat.add_assoc, Finset.sum_range_succ, Nat.mul_add, Nat.mul_succ]
        have := hpref_step (n + t); omega
    have hlevel : ∀ m, (LRange (m + k)).card ≤ (10 ^ k - 1) * (LPref m).card + 12 := by
      intro m
      let W := 10 ^ k
      have hw' : 0 < W := by unfold W; positivity
      let R := (Finset.range W).erase c
      let T := (LPref m ×ˢ R).image (fun z => W * z.1 + z.2)
      let U := (Finset.range 12).image a
      have sub : LRange (m + k) ⊆ T ∪ U := by
        intro x hx
        obtain ⟨hl, i, hi⟩ := Finset.mem_filter.mp hx
        by_cases early : i < 12
        · exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr early, hi⟩)
        apply Finset.mem_union_left
        have hq_lt : x / W < 10 ^ m := (Nat.div_lt_iff_lt_mul hw').mpr
          (by unfold W; rw [← pow_add]; exact Finset.mem_range.mp hl)
        have hmod : x % W ≠ c := by rw [← hi]; exact miss i
        have hpref_q : Pref (x / W) := by
          refine ⟨i, by omega, ?_⟩
          rcases Nat.eq_zero_or_pos (x / W) with hz | hp
          · simp [hz]
          · rw [hi]; exact quotient_prefix hp rfl
        refine Finset.mem_image.mpr ⟨(x / W, x % W), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq_lt, hpref_q⟩,
           Finset.mem_erase.mpr ⟨hmod, Finset.mem_range.mpr (Nat.mod_lt x hw')⟩⟩, ?_⟩
        rw [Nat.add_comm, Nat.mod_add_div]
      have hR : R.card = W - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hc), Finset.card_range]
      have hT : T.card ≤ (W - 1) * (LPref m).card :=
        Finset.card_image_le.trans (by rw [Finset.card_product, hR, Nat.mul_comm])
      have hU : U.card ≤ 12 := Finset.card_image_le.trans (Finset.card_range _).le
      exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hT hU))
    let W := 10 ^ k
    have hW : 10 ≤ W := by simpa [W] using Nat.pow_le_pow_right (by decide : 0 < 10) hk
    let E := 9 * k * 13 + 12
    let q := fun n => (LPref n).card + E
    have hrec : ∀ m, q (m + 2 * k) ≤ q (m + k) + 9 * (W - 1) * (∑ j ∈ Finset.range k, q (m + j)) := by
      intro m
      have hs := hpref_steps (m + k) k
      have hsum : ∑ j ∈ Finset.range k, (LRange (m + k + j)).card ≤
          (W - 1) * (∑ j ∈ Finset.range k, (LPref (m + j)).card) + k * 12 := by
        calc
          ∑ j ∈ Finset.range k, (LRange (m + k + j)).card
              ≤ ∑ j ∈ Finset.range k, ((W - 1) * (LPref (m + j)).card + 12) := by
                apply Finset.sum_le_sum; intro j _
                rw [show m + k + j = (m + j) + k by omega]; exact hlevel (m + j)
          _ = (W - 1) * (∑ j ∈ Finset.range k, (LPref (m + j)).card) + k * 12 := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
                  smul_eq_mul]
      have hqsum : ∑ j ∈ Finset.range k, q (m + j) =
          (∑ j ∈ Finset.range k, (LPref (m + j)).card) + k * E := by
        simp only [q, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hE_le : 9 * k * 13 ≤ 9 * (W - 1) * (k * E) := by
        calc
          9 * k * 13 ≤ E := by unfold E; omega
          _ ≤ k * E := Nat.le_mul_of_pos_left E hk
          _ ≤ 9 * (W - 1) * (k * E) := Nat.le_mul_of_pos_left _ (by omega)
      rw [show m + 2 * k = (m + k) + k by omega]
      dsimp only [q]
      rw [hqsum, Nat.mul_add]
      have h9 := Nat.mul_le_mul_left 9 hsum
      rw [Nat.mul_add, ← Nat.mul_assoc] at h9
      have hmul9 : 9 * (k * 12) + 9 * k = 9 * k * 13 := by ring
      omega
    have hgap : (W + (W - 1) * (W - 1)) + (W - 1) = W ^ 2 := by
      have h1 : ((W - 1 : ℕ) : ℤ) = (W : ℤ) - 1 := by omega
      have hz : ((W + (W - 1) * (W - 1) + (W - 1) : ℕ) : ℤ) = ((W ^ 2 : ℕ) : ℤ) := by
        push_cast; rw [h1]; ring
      exact_mod_cast hz
    have hmargin := margin_of_gap (k := k) (A := W - 1) hk hgap
    have hmono : Monotone q := by
      intro i j hij
      apply Nat.add_le_add_right
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hl, hp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hl).trans_le
        (Nat.pow_le_pow_right (by decide) hij)), hp⟩
    let M := k * W
    have hM : 0 < M := by unfold M; positivity
    have hqbound := weighted_exp_bound hmono hk hM hrec hmargin
    have hKpos : 0 < M ^ (2 * k) * q (2 * k) := Nat.mul_pos (Nat.pow_pos hM) (by dsimp [q, E]; omega)
    apply exp_bound_not_full_growth hM hKpos _ hfull
    intro n
    have hcov : (LRange n).card ≤ q n := by
      have sub : LRange n ⊆ LPref n ∪ (Finset.range 12).image a := by
        intro x hx
        obtain ⟨hl, i, hi⟩ := Finset.mem_filter.mp hx
        by_cases h12 : i < 12
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr h12, hi⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hl, i, by omega, ⟨[], by simp [hi]⟩⟩)
      have hcard := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_range _).le) _))
      dsimp only [q, E]; omega
    exact (Nat.mul_le_mul_left (M ^ n) hcov).trans (hqbound n)
  -- Step 3: Realize `1 :: w` as the decimal suffix of some `a i`.
  let y := Nat.ofDigits 10 (1 :: w).reverse
  have hY : (Nat.digits 10 y).reverse = 1 :: w := by
    unfold y
    rw [Nat.digits_ofDigits 10 (by decide) _ (by
      intro d hd
      rcases List.mem_cons.mp (List.mem_reverse.mp hd) with rfl | hmem
      · decide
      · exact hw d hmem) ?_, List.reverse_reverse]
    intro hne
    rw [List.getLast_eq_head_reverse hne]
    simp
  let k := (Nat.digits 10 y).length
  have hk : 0 < k := by
    have : k = (1 :: w).length := by
      simpa only [k, List.length_reverse] using congrArg List.length hY
    simp at this; omega
  have hy_lt : y < 10 ^ k := (Nat.digits_length_le_iff (by decide : 1 < 10) y).mp le_rfl
  obtain ⟨i, hi⟩ := hall_end k y hk hy_lt
  obtain ⟨u, hu⟩ := suffix_of_mod hi
  refine ⟨i + 1, digitStr a i ++ u ++ [1], [], ?_⟩
  have hstep : digitStr a (i + 1) = digitStr a i ++ (Nat.digits 10 (a i)).reverse := by
    simp [digitStr, List.range_succ]
  rw [hstep, hu, hY]
  simp

end OMA.R_oeis_a301743_R1_H2_R3_H1_R1
