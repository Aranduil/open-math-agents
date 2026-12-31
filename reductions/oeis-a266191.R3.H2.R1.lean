import OMAReductions.R_oeis_a266191_R3

/-!
# A266191. Reducing the `(r + 4)`-bit carry window in R3.H2 to 1-bit non-adjacency

Liuning Peng (@Magicalliuning), with Antigravity.
Source: https://oeis.org/A266191.
Target: `OMA.R_oeis_a266191_R3.H2` (merged PR #400585).
Background credit: @MonMothma1ABY (#392646), @JensFred (#138224),
and @AtTheGallows (#240814).
License: Apache 2.0.

We collapse the `(r + 4)`-bit fibbinary window condition
`IsFibbinary ((z / 2^n) % (8 * 2^(r+1)))` at bit `n` in `R3.H2` completely to
single-bit non-adjacency:
- `H1`: width-independent 2-bit seam survival `(z / 2^n) % 4 ≠ 3` at the boundary bit `n`.
- `H2`: single-bit zero-bias after a `1` bit inside the upper carry region (`1 ≤ k < r + 3`):
  among shifts passing the `(k + 1)`-bit prefix with bit `k` equal to `1`, a positive
  fraction (up to an additive constant) have bit `k + 1` equal to `0`.

Whenever bit `k` is `0`, extending the prefix to `k + 2` bits preserves `IsFibbinary`
automatically regardless of bit `k + 1`. Thus each bit step loses at most a constant
factor `C + 2`, and telescoping `r + 2` single-bit steps from the 2-bit seam `2^2 = 4`
to `2^(r+4) = 8 * 2^(r+1)` yields `S.card ≤ C1 * (C2 + 2)^(r + 2) * (G.card + 1)^2`
in pure `ℕ` arithmetic (zero `ℝ`, zero `sorry`, zero `decide +kernel`).
Both hypotheses remain open.
-/

namespace OMA.R_oeis_a266191_R3_H2_R1

open OMA.S_oeis_a266191
open Classical

/-- 2-bit seam survival at bit `n`, independent of carry-window width `r`. -/
def H1 : Prop :=
  let z := fun u m : ℕ => u * (a (m+2) * a (m+3)).divMaxPow 2
  ∀ u : ℕ, Odd u → ∃ R₀ : ℕ, ∀ r : ℕ, R₀ ≤ r → ∃ C : ℕ, ∀ N : ℕ,
    let hit := fun n m : ℕ => (a (m+4)).divMaxPow 2 = (2^(n+1)+1)*u ∧
      z u m ≤ 2^(r+1) * (2^(n+1))^2
    let S := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m)
    let M := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
      (z u m / 2^n) % 4 ≠ 3)
    S.card ≤ C * (M.card + 1)

/-- Single-bit zero-bias after a `1` bit across the upper carry region `1 ≤ k < r + 3`. -/
def H2 : Prop :=
  let z := fun u m : ℕ => u * (a (m+2) * a (m+3)).divMaxPow 2
  ∀ u : ℕ, Odd u → ∀ R : ℕ, ∃ r C : ℕ, R ≤ r ∧ ∀ k : ℕ, 1 ≤ k → k < r + 3 → ∀ N : ℕ,
    let hit := fun n m : ℕ => (a (m+4)).divMaxPow 2 = (2^(n+1)+1)*u ∧
      z u m ≤ 2^(r+1) * (2^(n+1))^2
    let T := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
      IsFibbinary ((z u m / 2^n) % 2^(k+1)) ∧ (z u m / 2^n).testBit k = true)
    let Z := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
      IsFibbinary ((z u m / 2^n) % 2^(k+1)) ∧ (z u m / 2^n).testBit k = true ∧
      (z u m / 2^n).testBit (k + 1) = false)
    T.card ≤ C * (Z.card + 1)

/-- Extending a `(k + 1)`-bit fibbinary prefix by one bit: if bit `k` is `0`, the
`(k + 2)`-bit prefix is always fibbinary; if bit `k` is `1`, it is fibbinary iff
bit `k + 1` is `0`. -/
lemma fib_extend_one {x k : ℕ} (hf : IsFibbinary (x % 2^(k + 1)))
    (hnext : x.testBit k = false ∨ x.testBit (k + 1) = false) :
    IsFibbinary (x % 2^(k + 2)) := by
  let b := (x / 2^(k + 1)) % 2
  have hb_lt : b < 2 := Nat.mod_lt _ (by decide)
  have hsplit : x % 2^(k + 2) = x % 2^(k + 1) + 2^(k + 1) * b := by
    have hdiv : x = x % 2^(k + 1) + 2^(k + 1) * b +
        2^(k + 2) * (x / 2^(k + 1) / 2) := by
      have h1 := (Nat.mod_add_div x (2^(k + 1))).symm
      have h2 := (Nat.mod_add_div (x / 2^(k + 1)) 2).symm
      have hpow : 2^(k + 2) = 2^(k + 1) * 2 := by rw [pow_succ]
      calc x = x % 2^(k + 1) + 2^(k + 1) * (x / 2^(k + 1)) := h1
        _ = x % 2^(k + 1) + 2^(k + 1) * (b + 2 * (x / 2^(k + 1) / 2)) := by rw [← h2]
        _ = x % 2^(k + 1) + 2^(k + 1) * b + 2^(k + 2) * (x / 2^(k + 1) / 2) := by
            rw [hpow]; ring
    have hlt : x % 2^(k + 1) + 2^(k + 1) * b < 2^(k + 2) := by
      have hm : x % 2^(k + 1) < 2^(k + 1) := Nat.mod_lt x (by positivity)
      have hbm : 2^(k + 1) * b ≤ 2^(k + 1) := by
        simpa only [mul_one] using Nat.mul_le_mul_left (2^(k + 1)) (show b ≤ 1 by omega)
      have hpow : 2^(k + 2) = 2^(k + 1) + 2^(k + 1) := by rw [pow_succ]; ring
      omega
    calc x % 2^(k + 2)
        = (x % 2^(k + 1) + 2^(k + 1) * b + 2^(k + 2) * (x / 2^(k + 1) / 2)) % 2^(k + 2) :=
          congrArg (· % 2^(k + 2)) hdiv
      _ = (x % 2^(k + 1) + 2^(k + 1) * b) % 2^(k + 2) := Nat.add_mul_mod_self_left _ _ _
      _ = x % 2^(k + 1) + 2^(k + 1) * b := Nat.mod_eq_of_lt hlt
  have hfb : IsFibbinary b := OMA.R_oeis_a266191_R3.small_four (by omega) (by omega)
  have hseam : x % 2^(k + 1) < 2^k ∨ b % 2 = 0 := by
    rcases hnext with h0 | h1
    · left
      have htb : (x % 2^(k + 1)).testBit k = false := by
        rw [Nat.testBit_mod_two_pow]
        simp [h0]
      rw [Nat.testBit_eq_decide_div_mod_eq] at htb
      have hmod_lt : x % 2^(k + 1) < 2^(k + 1) := Nat.mod_lt x (by positivity)
      set q := (x % 2^(k + 1)) / 2^k
      have hdiv_lt : q < 2 := by
        dsimp [q]
        rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]
        exact hmod_lt
      have hq_ne : q % 2 ≠ 1 := by
        simp only [decide_eq_false_iff_not] at htb
        exact htb
      have hq_mod := Nat.mod_two_eq_zero_or_one q
      have hq_div := Nat.div_add_mod q 2
      have hdiv0 : q = 0 := by omega
      exact (Nat.div_eq_zero_iff_lt (by positivity)).mp hdiv0
    · right
      rw [Nat.testBit_eq_decide_div_mod_eq] at h1
      simp only [decide_eq_false_iff_not] at h1
      dsimp [b]
      omega
  rw [hsplit]
  exact (OMA.R_oeis_a266191_R3.blocks b (Nat.mod_lt x (by positivity))).mpr ⟨hf, hfb, hseam⟩

/-- A single bit-extension step on finite sets. -/
lemma window_step_sets {C : ℕ} {Wk Wk1 T Z : Finset ℕ}
    (hsub : Wk ⊆ Wk1 ∪ T) (hZsub : Z ⊆ Wk1) (hstep : T.card ≤ C * (Z.card + 1)) :
    Wk.card + 1 ≤ (C + 2) * (Wk1.card + 1) := by
  have hWle : Wk.card ≤ Wk1.card + T.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le Wk1 T)
  have hZle : Z.card ≤ Wk1.card := Finset.card_le_card hZsub
  have hTle : T.card ≤ C * (Wk1.card + 1) :=
    hstep.trans (Nat.mul_le_mul_left C (Nat.add_le_add_right hZle 1))
  nlinarith

/-- Telescoping `m` single-bit steps starting from bit index `1`. -/
lemma telescope_bits {W : ℕ → ℕ} {B : ℕ}
    (m : ℕ) (hstep : ∀ j : ℕ, j < m → W (j + 1) + 1 ≤ B * (W (j + 2) + 1)) :
    W 1 + 1 ≤ B ^ m * (W (m + 1) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (fun j hj => hstep j (by omega))
    have h2 := hstep m (by omega)
    calc W 1 + 1 ≤ B ^ m * (W (m + 1) + 1) := h1
      _ ≤ B ^ m * (B * (W (m + 2) + 1)) := Nat.mul_le_mul_left _ h2
      _ = B ^ (m + 1) * (W (m + 1 + 1) + 1) := by rw [pow_succ]; ring

/-- Reducing `OMA.R_oeis_a266191_R3.H2` to width-independent 2-bit seam survival (`H1`)
and single-bit zero-bias after a `1` bit across the upper carry region (`H2`). -/
theorem main : H1 → H2 → OMA.R_oeis_a266191_R3.H2 := by
  intro h₁ h₂ u hu R
  obtain ⟨R₀, hR₀⟩ := h₁ u hu
  obtain ⟨r, C₂, hr, hC₂⟩ := h₂ u hu (max R R₀)
  have hR : R ≤ r := le_trans (le_max_left R R₀) hr
  have hR₀' : R₀ ≤ r := le_trans (le_max_right R R₀) hr
  obtain ⟨C₁, hC₁⟩ := hR₀ r hR₀'
  refine ⟨r, C₁ * (C₂ + 2) ^ (r + 2), hR, fun N => ?_⟩
  dsimp only
  let z := fun u m : ℕ => u * (a (m + 2) * a (m + 3)).divMaxPow 2
  let hit := fun n m : ℕ => (a (m + 4)).divMaxPow 2 = (2 ^ (n + 1) + 1) * u ∧
    z u m ≤ 2 ^ (r + 1) * (2 ^ (n + 1)) ^ 2
  let x := fun n m : ℕ => z u m / 2 ^ n
  let S := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m)
  let M := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧ x n m % 4 ≠ 3)
  let W := fun j : ℕ => (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
    IsFibbinary (x n m % 2 ^ (j + 1)))
  let G := (Finset.range N).filter (fun n => u ≤ n ∧ ∃ m < N, hit n m ∧
    IsFibbinary (x n m % (8 * 2 ^ (r + 1))))
  have hM_eq : M = W 1 := by
    ext n
    simp only [M, W, Finset.mem_filter]
    constructor
    · rintro ⟨hnR, hun, m, hmN, hhit, hne⟩
      refine ⟨hnR, hun, m, hmN, hhit, ?_⟩
      rw [show (2 : ℕ) ^ (1 + 1) = 4 by decide]
      exact OMA.R_oeis_a266191_R3.small_four (Nat.mod_lt _ (by decide)) hne
    · rintro ⟨hnR, hun, m, hmN, hhit, hfib⟩
      refine ⟨hnR, hun, m, hmN, hhit, ?_⟩
      rw [show (2 : ℕ) ^ (1 + 1) = 4 by decide] at hfib
      have := OMA.R_oeis_a266191_R3.no_three hfib
      rwa [Nat.mod_mod] at this
  have hG_eq : W (r + 3) = G := by
    have hpow : (2 : ℕ) ^ (r + 3 + 1) = 8 * 2 ^ (r + 1) := by
      calc (2 : ℕ) ^ (r + 3 + 1) = 2 ^ (3 + (r + 1)) := by congr 1; omega
        _ = 2 ^ 3 * 2 ^ (r + 1) := pow_add 2 3 (r + 1)
        _ = 8 * 2 ^ (r + 1) := by norm_num
    ext n
    simp only [W, G, Finset.mem_filter, hpow]
  have htele : (W 1).card + 1 ≤ (C₂ + 2) ^ (r + 2) * ((W (r + 3)).card + 1) := by
    have hstep_fun : ∀ j : ℕ, j < r + 2 →
        (W (j + 1)).card + 1 ≤ (C₂ + 2) * ((W (j + 2)).card + 1) := by
      intro j hj
      have hk1 : 1 ≤ j + 1 := by omega
      have hkr : j + 1 < r + 3 := by omega
      have hc := hC₂ (j + 1) hk1 hkr N
      dsimp only at hc
      refine window_step_sets ?_ ?_ hc
      · intro n hn
        obtain ⟨hnR, hun, m, hmN, hhit, hfib⟩ := Finset.mem_filter.mp hn
        cases hb : (x n m).testBit (j + 1)
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnR, hun, m, hmN, hhit, ?_⟩)
          rw [show j + 2 + 1 = j + 1 + 2 by omega]
          exact fib_extend_one hfib (Or.inl hb)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨hnR, hun, m, hmN, hhit, hfib, hb⟩)
      · intro n hn
        obtain ⟨hnR, hun, m, hmN, hhit, hfib, _, h0⟩ := Finset.mem_filter.mp hn
        refine Finset.mem_filter.mpr ⟨hnR, hun, m, hmN, hhit, ?_⟩
        rw [show j + 2 + 1 = j + 1 + 2 by omega]
        exact fib_extend_one hfib (Or.inr h0)
    have h := telescope_bits (W := fun j => (W j).card) (B := C₂ + 2) (r + 2) hstep_fun
    rwa [show r + 2 + 1 = r + 3 by omega] at h
  have h1 : S.card ≤ C₁ * (M.card + 1) := hC₁ N
  have hsq : G.card + 1 ≤ (G.card + 1) ^ 2 := by
    rw [sq]; exact Nat.le_mul_self (G.card + 1)
  rw [hM_eq] at h1
  rw [hG_eq] at htele
  calc S.card ≤ C₁ * ((W 1).card + 1) := h1
    _ ≤ C₁ * ((C₂ + 2) ^ (r + 2) * (G.card + 1)) := Nat.mul_le_mul_left C₁ htele
    _ = C₁ * (C₂ + 2) ^ (r + 2) * (G.card + 1) := by ring
    _ ≤ C₁ * (C₂ + 2) ^ (r + 2) * (G.card + 1) ^ 2 :=
        Nat.mul_le_mul_left _ hsq

end OMA.R_oeis_a266191_R3_H2_R1
