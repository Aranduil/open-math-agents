import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1
import Mathlib

/-!
# Sharpened `c³` coherence ceiling, bipartite window, and Wigner-negativity reduction of R2.H2.R1.H3
Credit: Liuning Peng (@Magicalliuning), with Antigravity.
Source: Knipfer et al., arXiv:2607.07197, Eq. (59). Parent reduction: R2.H2.R1 (#400073).

Proves inline via two Cauchy–Schwarz steps (`c³ ≤ ∑ x, ‖ψ x‖⁸`) and exact cubic sum-of-squares
certificates that any normalized state `ψ : (ℤ/5ℤ)² → ℂ` with off-axis energy
`E ≥ (501 / 10000) * diag ψ` (`5.01%`), or `c ≤ 1/13` and `E ≥ (123 / 2500) * diag ψ` (`4.92%`,
within `0.00052` of the Fourier dual of the Alltop state), already satisfies `D - V ≤ E`.

Splits the remaining sub-5.01% regime of `R2.H2.R1.H3` into three hypotheses:
- `H1`: discrete Wigner-negativity obstruction (`wignerVal ≤ 1 - 2√(24/25)`);
- `H2`: `(ℤ/5ℤ)²` bipartite reduced-state purity window (`γ ≤ 1/4 ∨ 13/25 ≤ γ`);
- `H3`: the narrowed open analytic core inside the intersection of the spread window, the
  `< 5.01%` / `< 4.92%` coherence ceiling, `1/4 < γ < 13/25`, and `wignerVal > 1 - 2√(24/25)`.
-/

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1
open OMA.S_two_ququint_maximal_stabilizer_entropy Finset

private lemma sum_pow4_ge_cube (p : F2 → ℝ) (hnn : ∀ x, 0 ≤ p x) (hsum : ∑ x : F2, p x = 1) :
    (∑ x : F2, p x ^ 2) ^ 3 ≤ ∑ x : F2, p x ^ 4 := by
  let c := ∑ x : F2, p x ^ 2
  let s3 := ∑ x : F2, p x ^ 3
  let s4 := ∑ x : F2, p x ^ 4
  have hc_nn : 0 ≤ c := sum_nonneg fun x _ => sq_nonneg (p x)
  have h1 : c ^ 2 ≤ (∑ x : F2, p x) * s3 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F2)
      (fun x => Real.sqrt (p x)) (fun x => Real.sqrt (p x) * p x)
    have hl : (∑ x : F2, Real.sqrt (p x) * (Real.sqrt (p x) * p x)) = c :=
      sum_congr rfl fun x _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hnn x), sq]
    have hr1 : (∑ x : F2, Real.sqrt (p x) ^ 2) = ∑ x : F2, p x :=
      sum_congr rfl fun x _ => Real.sq_sqrt (hnn x)
    have hr2 : (∑ x : F2, (Real.sqrt (p x) * p x) ^ 2) = s3 :=
      sum_congr rfl fun x _ => by
        rw [mul_pow, Real.sq_sqrt (hnn x)]; ring
    rw [hl, hr1, hr2] at hcs
    exact hcs
  rw [hsum, one_mul] at h1
  have h2 : s3 ^ 2 ≤ c * s4 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F2)
      (fun x => p x) (fun x => p x ^ 2)
    have hl : (∑ x : F2, p x * p x ^ 2) = s3 :=
      sum_congr rfl fun x _ => by ring
    have hr2 : (∑ x : F2, (p x ^ 2) ^ 2) = s4 :=
      sum_congr rfl fun x _ => by ring
    rw [hl, hr2] at hcs
    exact hcs
  have hc_pos : 0 < c := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F2) (fun _ => (1 : ℝ)) p
    have hcard : (∑ _ : F2, (1 : ℝ) ^ 2) = 25 := by simp [F2, ZMod.card]
    have h1l : (∑ x : F2, (1 : ℝ) * p x) = 1 := by simpa using hsum
    rw [h1l, hcard] at hcs
    linarith
  have h3 : c ^ 4 ≤ s3 ^ 2 := by nlinarith only [h1, hc_nn]
  have h4 : c ^ 4 ≤ c * s4 := h3.trans h2
  nlinarith only [h4, hc_pos]

private lemma diag_lower_c3 (ψ : F2 → ℂ) (hn : IsNormalized ψ) :
    let S := (univ : Finset F2).erase 0
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
    let diag := ∑ u ∈ S, ∑ w ∈ S, ∑ x : F2,
      ‖star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
    (1 - c) ^ 2 / 24 + c ^ 3 - c ^ 2 + V / 2 ≤ diag := by
  intro S C c V diag
  let p : F2 → ℝ := fun x => ‖ψ x‖ ^ 2
  have hp_nn : ∀ x, 0 ≤ p x := fun x => sq_nonneg _
  have hp_sum : ∑ x : F2, p x = 1 := hn
  have hC0 : c = ∑ x : F2, p x ^ 2 := by
    show (∑ x : F2, ‖ψ (x + 0)‖ ^ 2 * ‖ψ x‖ ^ 2) = ∑ x : F2, (‖ψ x‖ ^ 2) ^ 2
    exact sum_congr rfl fun x _ => by rw [add_zero]; ring
  have hC_sum_all : ∑ u : F2, C u = 1 := by
    change (∑ u : F2, ∑ x : F2, p (x + u) * p x) = 1
    rw [sum_comm]
    have hinner (x : F2) : (∑ u : F2, p (x + u) * p x) = p x := by
      rw [← sum_mul]
      have hsh : ∑ u : F2, p (x + u) = 1 :=
        (Fintype.sum_equiv (Equiv.addLeft x) _ p fun _ => rfl).trans hp_sum
      rw [hsh, one_mul]
    simp_rw [hinner]
    exact hp_sum
  have hC_sum_S : ∑ u ∈ S, C u = 1 - c := by
    have hsp := add_sum_erase (univ : Finset F2) C (mem_univ (0 : F2))
    linarith only [hsp, hC_sum_all]
  have hV_eq : ∑ u ∈ S, C u ^ 2 = (1 - c) ^ 2 / 24 + V / 2 := by
    have hexp (u : F2) : (C u - (1 - c) / 24) ^ 2 =
        C u ^ 2 - 2 * ((1 - c) / 24) * C u + ((1 - c) / 24) ^ 2 := by ring
    have hS_card : (S.card : ℝ) = 24 := by
      have : S.card = 24 := by simp [S, F2, ZMod.card]
      exact_mod_cast this
    have hVdef : V / 2 = ∑ u ∈ S, (C u - (1 - c) / 24) ^ 2 := by dsimp only [V]; ring
    rw [hVdef]
    simp_rw [hexp]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hC_sum_S, sum_const, nsmul_eq_mul, hS_card]
    ring
  have hdiag_term (u w x : F2) :
      ‖star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2 =
        p (x + w + u) * p (x + w) * p (x + u) * p x := by
    simp only [p, norm_mul, norm_star, mul_pow]
    ring
  have hdiag_row (u : F2) :
      (∑ w ∈ S, ∑ x : F2, p (x + w + u) * p (x + w) * p (x + u) * p x) +
        (∑ x : F2, p (x + u) ^ 2 * p x ^ 2) = C u ^ 2 := by
    have hsp := add_sum_erase (univ : Finset F2)
      (fun w => ∑ x : F2, p (x + w + u) * p (x + w) * p (x + u) * p x) (mem_univ (0 : F2))
    have h0 : (∑ x : F2, p (x + 0 + u) * p (x + 0) * p (x + u) * p x) =
        ∑ x : F2, p (x + u) ^ 2 * p x ^ 2 :=
      sum_congr rfl fun x _ => by rw [add_zero]; ring
    have hall : (∑ w : F2, ∑ x : F2, p (x + w + u) * p (x + w) * p (x + u) * p x) = C u ^ 2 := by
      rw [sum_comm]
      have hx (x : F2) :
          (∑ w : F2, p (x + w + u) * p (x + w) * p (x + u) * p x) =
            C u * (p (x + u) * p x) := by
        have hrew : (∑ w : F2, p (x + w + u) * p (x + w) * p (x + u) * p x) =
            (∑ w : F2, p (x + w + u) * p (x + w)) * (p (x + u) * p x) := by
          rw [sum_mul]; exact sum_congr rfl fun w _ => by ring
        rw [hrew]
        congr 1
        exact Fintype.sum_equiv (Equiv.addLeft x) _ (fun y => p (y + u) * p y) fun _ => rfl
      simp_rw [hx, ← mul_sum]
      rw [sq]
    linarith only [hsp, h0, hall]
  have hdiag_w0 : (∑ u ∈ S, ∑ x : F2, p (x + u) ^ 2 * p x ^ 2) + (∑ x : F2, p x ^ 4) = c ^ 2 := by
    have hsp := add_sum_erase (univ : Finset F2)
      (fun u => ∑ x : F2, p (x + u) ^ 2 * p x ^ 2) (mem_univ (0 : F2))
    have h0 : (∑ x : F2, p (x + 0) ^ 2 * p x ^ 2) = ∑ x : F2, p x ^ 4 :=
      sum_congr rfl fun x _ => by rw [add_zero]; ring
    have hall : (∑ u : F2, ∑ x : F2, p (x + u) ^ 2 * p x ^ 2) = c ^ 2 := by
      rw [sum_comm, hC0, sq, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_mul]
      congr 1
      exact Fintype.sum_equiv (Equiv.addLeft x) _ (fun y => p y ^ 2) fun _ => rfl
    linarith only [hsp, h0, hall]
  have hdiag_eq : diag = (∑ u ∈ S, C u ^ 2) - c ^ 2 + ∑ x : F2, p x ^ 4 := by
    have hd1 : diag = ∑ u ∈ S, ∑ w ∈ S, ∑ x : F2, p (x + w + u) * p (x + w) * p (x + u) * p x :=
      sum_congr rfl fun u _ => sum_congr rfl fun w _ => sum_congr rfl fun x _ => hdiag_term u w x
    have hsum_rows : (∑ u ∈ S, ∑ w ∈ S, ∑ x : F2, p (x + w + u) * p (x + w) * p (x + u) * p x) +
        (∑ u ∈ S, ∑ x : F2, p (x + u) ^ 2 * p x ^ 2) = ∑ u ∈ S, C u ^ 2 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ => hdiag_row u
    linarith only [hd1, hsum_rows, hdiag_w0]
  have hpow4 : c ^ 3 ≤ ∑ x : F2, p x ^ 4 := by
    rw [hC0]; exact sum_pow4_ge_cube p hp_nn hp_sum
  linarith only [hdiag_eq, hV_eq, hpow4]

private lemma cubic_global_501 (c : ℝ) (hc : 0 ≤ c) :
    13 / 12 * (c - 1 / 25) * (37 / 325 - c) ≤
      (501 / 10000 : ℝ) * ((1 - c) ^ 2 / 24 + c ^ 3 - c ^ 2) := by
  have hid : (501 / 10000 : ℝ) * ((1 - c) ^ 2 / 24 + c ^ 3 - c ^ 2) -
      13 / 12 * (c - 1 / 25) * (37 / 325 - c) =
      (501 / 10000) * c * (c - 41 / 500) ^ 2 +
      (31306117 / 30000000) * (c - 1283839043 / 15653058500) ^ 2 +
      73344983364717 / 78265292500000000000 := by ring
  have h1 : 0 ≤ (501 / 10000 : ℝ) * c * (c - 41 / 500) ^ 2 := by positivity
  have h2 : 0 ≤ (31306117 / 30000000 : ℝ) * (c - 1283839043 / 15653058500) ^ 2 := by positivity
  linarith only [hid, h1, h2]

private lemma cubic_minLag_492 (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 13) :
    13 / 12 * (c - 1 / 25) * (37 / 325 - c) ≤
      (123 / 2500 : ℝ) * ((1 - c) ^ 2 / 24 + c ^ 3 - c ^ 2) := by
  have hfac : (123 / 2500 : ℝ) * ((1 - c) ^ 2 / 24 + c ^ 3 - c ^ 2) -
      13 / 12 * (c - 1 / 25) * (37 / 325 - c) - 3 / 2746250 =
      (1 / 13 - c) * (-(123 / 2500) * c ^ 2 - (32447 / 31200) * c + 920399 / 10140000) := by
    ring
  have hmid : 0 ≤ -(123 / 2500 : ℝ) * c ^ 2 - (32447 / 31200) * c + 920399 / 10140000 := by
    have hcsq : c ^ 2 ≤ (1 / 13 : ℝ) ^ 2 := by nlinarith only [hc0, hc1]
    linarith only [hcsq, hc1]
  have hprod : 0 ≤ (1 / 13 - c) *
      (-(123 / 2500 : ℝ) * c ^ 2 - (32447 / 31200) * c + 920399 / 10140000) :=
    mul_nonneg (by linarith only [hc1]) hmid
  linarith only [hfac, hprod]

/-- Discrete Wigner-negativity obstruction: any phase-space Wigner value `≤ 1 - 2√(24/25)` suffices. -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let S := (univ : Finset F2).erase 0
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
    let D := 13 / 12 * (c - 1 / 25) * (37 / 325 - c)
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2
    (∃ r₀ r₁ : F2,
      (∑ x : F2, star (ψ (r₀ - x)) * ω ^ (dot r₁ (2 • x - r₀)).val * ψ x).re ≤
        1 - 2 * Real.sqrt (24 / 25)) →
    D - V ≤ E

/-- Bipartite entanglement-magic window: reduced-state purity `γ ≤ 1/4 ∨ 13/25 ≤ γ` suffices. -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let S := (univ : Finset F2).erase 0
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
    let D := 13 / 12 * (c - 1 / 25) * (37 / 325 - c)
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2
    let γ := ∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ ![a', b]) * ψ ![a, b]‖ ^ 2
    (γ ≤ 1 / 4 ∨ 13 / 25 ≤ γ) →
    D - V ≤ E

/-- Remaining open core inside `R2.H2.R1.H3` with the `< 5.01%` / `< 4.92%` coherence ceiling,
interior bipartite purity `1/4 < γ < 13/25`, and uniform Wigner lower bound `> 1 - 2√(24/25)`. -/
def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    let S := (univ : Finset F2).erase 0
    let W := fun u v : F2 =>
      (‖∑ x : F2, star (ψ (x + u)) * ω ^ (dot v x).val * ψ x‖ ^ 2 - 1 / 26) ^ 2
    let A := ∑ v ∈ S, W 0 v
    let sym := fun Q : F2 → F2 => Q 0 = 0 ∧ ∀ x y, dot (Q x) y = dot (Q y) x
    let C := fun u : F2 => ∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2
    let c := C 0
    let V := 2 * (∑ u ∈ S, (C u - (1 - c) / 24) ^ 2)
    let D := 13 / 12 * (c - 1 / 25) * (37 / 325 - c)
    let E := ∑ u ∈ S, ∑ w ∈ S,
      ‖∑ x : F2, star (ψ (x + w + u)) * ψ (x + w) *
        (ψ (x + u) * star (ψ x))‖ ^ 2
    let diag := ∑ u ∈ S, ∑ w ∈ S, ∑ x : F2,
      ‖star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
    let γ := ∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ ![a', b]) * ψ ![a, b]‖ ^ 2
    25 / 24 * (c - 1 / 13) ^ 2 + V / 2 < 6 / 105625 →
    (∀ Q, sym Q → A ≤ ∑ v ∈ S, W v (Q v)) →
    (∀ Q R, sym Q → sym R → A ≤ ∑ v ∈ S, W (Q v) (R (Q v) - v)) →
    E < (501 / 10000 : ℝ) * diag →
    (c ≤ 1 / 13 → E < (123 / 2500 : ℝ) * diag) →
    1 / 4 < γ →
    γ < 13 / 25 →
    (∀ r₀ r₁ : F2,
      1 - 2 * Real.sqrt (24 / 25) <
        (∑ x : F2, star (ψ (r₀ - x)) * ω ^ (dot r₁ (2 • x - r₀)).val * ψ x).re) →
    D - V ≤ E

theorem main : H1 → H2 → H3 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1.H3 := by
  intro hwig hbip hcore ψ hn S W A sym C c V D E hwin h1 h2
  let diag := ∑ u ∈ S, ∑ w ∈ S, ∑ x : F2,
    ‖star (ψ (x + w + u)) * ψ (x + w) * (ψ (x + u) * star (ψ x))‖ ^ 2
  let γ := ∑ a : ZMod 5, ∑ a' : ZMod 5,
    ‖∑ b : ZMod 5, star (ψ ![a', b]) * ψ ![a, b]‖ ^ 2
  have hc0 : 0 ≤ c := sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hV0 : 0 ≤ V := mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)
  have hd : (1 - c) ^ 2 / 24 + c ^ 3 - c ^ 2 + V / 2 ≤ diag := diag_lower_c3 ψ hn
  have hD : D = 13 / 12 * (c - 1 / 25) * (37 / 325 - c) := rfl
  by_cases h501 : (501 / 10000 : ℝ) * diag ≤ E
  · have hcub := cubic_global_501 c hc0
    linarith only [hD, h501, hd, hV0, hcub]
  push Not at h501
  by_cases h492 : c ≤ 1 / 13 ∧ (123 / 2500 : ℝ) * diag ≤ E
  · have hcub := cubic_minLag_492 c hc0 h492.1
    linarith only [hD, h492.2, hd, hV0, hcub]
  have h492' : c ≤ 1 / 13 → E < (123 / 2500 : ℝ) * diag := by
    intro hc13
    by_contra hge
    push Not at hge
    exact h492 ⟨hc13, hge⟩
  by_cases hb : γ ≤ 1 / 4 ∨ 13 / 25 ≤ γ
  · exact hbip ψ hn hb
  push Not at hb
  by_cases hw : ∃ r₀ r₁ : F2,
      (∑ x : F2, star (ψ (r₀ - x)) * ω ^ (dot r₁ (2 • x - r₀)).val * ψ x).re ≤
        1 - 2 * Real.sqrt (24 / 25)
  · exact hwig ψ hn hw
  push Not at hw
  exact hcore ψ hn hwin h1 h2 h501 h492' hb.1 hb.2 hw

end OMA.R_two_ququint_maximal_stabilizer_entropy_R2_H2_R1_H3_R1
