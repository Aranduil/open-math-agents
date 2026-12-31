import OMAReductions.R_oeis_a402155_R1
import Mathlib

/-!
# Pure discrete-geometry integer capacity slope reduction for OEIS A402155

Credit: @Magicalliuning (Liuning Peng), with Antigravity (Gemini).
Source: Alper Ferudun, https://oeis.org/A402155/a402155.txt, especially §3.7.
Uses Ho2ru's variational principles (parent board notes 2743439, 2743559, 2744316)
and @kamn's dipole transfer (PR 188176).
Lean proofs of the discrete Green / Hardy `O(log n)` bound, `D(n) = Θ(n)`, `O(1)` Cesàro
discrepancy, integer capacity Legendre duality, parity `2 ∣ Φ(k)`, curvature `2 ≤ Δ²Φ(k) ≤ 8`,
and binary-layer steps:
https://github.com/Magicalliuning/math-research-supplements/tree/01a5444a4d92cb8b8c17ce0fc693c5b29a0323de/increments/rotor

Define the pure discrete-geometry integer Dirichlet capacity of `(0, 1)` in the upper half-plane:

    Φ(k) = min { ∑_e (∇u(e))² : u : ℤ × ℤ → ℤ compactly supported in y ≥ 1, u(0, 1) = k }.

This definition involves no walkers, rotors, arrows, currents, divergence constraints, or edge
bias terms.
- `H1` is the all-target dipole transfer on the actual all-south rotor walk.
- `H2` is the exact discrete Legendre duality bracket linking `c(n, 0)` to consecutive slopes of `Φ`.
- `H3` is the remaining open problem: showing that the 1-variable discrete-convex capacity slope
  `Φ(k + 1) - Φ(k)` stays within `O(1)` of `(2k + 1) / q(0)` (unconditionally `2 ∣ Φ(k)`,
  `2 ≤ Φ(k + 1) - 2 Φ(k) + Φ(k - 1) ≤ 8`, and `|Φ(k + 1) - Φ(k) - (2k + 1) / q(0)| = O(log k)`).
-/

namespace OMA.R_oeis_a402155_R1_H4_R4
open OMA.S_oeis_a402155

def H1 : Prop :=
  ∀ m : ℤ, ∃ C : ℝ, ∀ n : ℕ,
    |(c n m : ℝ) - (n : ℝ) * q m| ≤ |(c n 0 : ℝ) - (n : ℝ) * q 0| + C

def H2 : Prop :=
  let Φ (k : ℤ) : ℕ :=
    sInf {d : ℕ | ∃ u : ℤ × ℤ → ℤ,
      (∃ S : Finset (ℤ × ℤ), ∀ p, u p ≠ 0 → p ∈ S ∧ 1 ≤ p.2) ∧
      u (0, 1) = k ∧
      (∑ᶠ p : ℤ × ℤ,
        ((u (p.1 + 1, p.2) - u p) ^ 2 + (u (p.1, p.2 + 1) - u p) ^ 2 : ℤ)) = (d : ℤ)}
  ∀ n : ℕ, ∃ k : ℕ,
    |(c n 0 : ℤ) - (k : ℤ)| ≤ 1 ∧
    (Φ (k : ℤ) : ℤ) - (Φ ((k : ℤ) - 1) : ℤ) ≤ 2 * (n : ℤ) ∧
    2 * (n : ℤ) ≤ (Φ ((k : ℤ) + 1) : ℤ) - (Φ (k : ℤ) : ℤ)

def H3 : Prop :=
  let Φ (k : ℤ) : ℕ :=
    sInf {d : ℕ | ∃ u : ℤ × ℤ → ℤ,
      (∃ S : Finset (ℤ × ℤ), ∀ p, u p ≠ 0 → p ∈ S ∧ 1 ≤ p.2) ∧
      u (0, 1) = k ∧
      (∑ᶠ p : ℤ × ℤ,
        ((u (p.1 + 1, p.2) - u p) ^ 2 + (u (p.1, p.2 + 1) - u p) ^ 2 : ℤ)) = (d : ℤ)}
  ∃ B : ℝ, ∀ k : ℕ,
    |((Φ ((k : ℤ) + 1) : ℝ) - (Φ (k : ℤ) : ℝ)) - (2 * (k : ℝ) + 1) / q 0| ≤ B

theorem main : H1 → H2 → H3 → OMA.R_oeis_a402155_R1.H4 := by
  intro h1 h2 h3
  let Φ (k : ℤ) : ℕ :=
    sInf {d : ℕ | ∃ u : ℤ × ℤ → ℤ,
      (∃ S : Finset (ℤ × ℤ), ∀ p, u p ≠ 0 → p ∈ S ∧ 1 ≤ p.2) ∧
      u (0, 1) = k ∧
      (∑ᶠ p : ℤ × ℤ,
        ((u (p.1 + 1, p.2) - u p) ^ 2 + (u (p.1, p.2 + 1) - u p) ^ 2 : ℤ)) = (d : ℤ)}
  have hq0 : 0 < q 0 := by
    unfold q
    apply mul_pos (by positivity)
    have hpos : ∀ t : ℝ, 0 < (2 - Real.cos t - Real.sqrt ((2 - Real.cos t) ^ 2 - 1)) * Real.cos (((0 : ℤ) : ℝ) * t) := by
      intro t
      simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
      have hc1 : Real.cos t ≤ 1 := Real.cos_le_one t
      have hc2 : -1 ≤ Real.cos t := Real.neg_one_le_cos t
      set u : ℝ := 2 - Real.cos t
      have hu : 1 ≤ u := by linarith
      have hrad : 0 ≤ u ^ 2 - 1 := by nlinarith
      have hprod : (u - Real.sqrt (u ^ 2 - 1)) * (u + Real.sqrt (u ^ 2 - 1)) = 1 := by
        nlinarith [Real.sq_sqrt hrad]
      have hsum : 0 < u + Real.sqrt (u ^ 2 - 1) := by linarith [Real.sqrt_nonneg (u ^ 2 - 1)]
      nlinarith
    have hcont : Continuous (fun t : ℝ =>
        (2 - Real.cos t - Real.sqrt ((2 - Real.cos t) ^ 2 - 1)) * Real.cos (((0 : ℤ) : ℝ) * t)) := by
      fun_prop
    exact intervalIntegral.integral_pos Real.pi_pos hcont.continuousOn
      (fun t _ => (hpos t).le) ⟨0, Set.left_mem_Icc.mpr Real.pi_pos.le, hpos 0⟩
  have h2' : ∀ n : ℕ, ∃ k : ℕ,
      |(c n 0 : ℤ) - (k : ℤ)| ≤ 1 ∧
      (Φ (k : ℤ) : ℤ) - (Φ ((k : ℤ) - 1) : ℤ) ≤ 2 * (n : ℤ) ∧
      2 * (n : ℤ) ≤ (Φ ((k : ℤ) + 1) : ℤ) - (Φ (k : ℤ) : ℤ) := h2
  have h3' : ∃ B : ℝ, ∀ k : ℕ,
      |((Φ ((k : ℤ) + 1) : ℝ) - (Φ (k : ℤ) : ℝ)) - (2 * (k : ℝ) + 1) / q 0| ≤ B := h3
  obtain ⟨B, hB⟩ := h3'
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  intro m
  obtain ⟨C, hC⟩ := h1 m
  refine ⟨1 + (1 + B * q 0) / 2 + C, fun n => ?_⟩
  obtain ⟨k, hck, hlo, hhi⟩ := h2' n
  have hckR : |(c n 0 : ℝ) - (k : ℝ)| ≤ 1 := by exact_mod_cast hck
  have hhiR : 2 * (n : ℝ) ≤ (Φ ((k : ℤ) + 1) : ℝ) - (Φ (k : ℤ) : ℝ) := by exact_mod_cast hhi
  have hBk := abs_le.mp (hB k)
  have hupper : (n : ℝ) * q 0 - (k : ℝ) ≤ (1 + B * q 0) / 2 := by
    have ha : 2 * (n : ℝ) ≤ (2 * (k : ℝ) + 1) / q 0 + B := by linarith
    have hb : 2 * (n : ℝ) * q 0 ≤ ((2 * (k : ℝ) + 1) / q 0 + B) * q 0 :=
      mul_le_mul_of_nonneg_right ha hq0.le
    have hc : ((2 * (k : ℝ) + 1) / q 0 + B) * q 0 = 2 * (k : ℝ) + 1 + B * q 0 := by
      field_simp [hq0.ne']
    linarith
  have hlower : (k : ℝ) - (n : ℝ) * q 0 ≤ (1 + B * q 0) / 2 := by
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_sub]
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    | succ j =>
      have hj1 : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      have hj0 : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
      have hloR : (Φ ((j : ℤ) + 1) : ℝ) - (Φ (j : ℤ) : ℝ) ≤ 2 * (n : ℝ) := by
        rw [hj1]; rw [hj0] at hlo; exact_mod_cast hlo
      have hBj := abs_le.mp (hB j)
      have ha : (2 * (j : ℝ) + 1) / q 0 - B ≤ 2 * (n : ℝ) := by linarith
      have hb : ((2 * (j : ℝ) + 1) / q 0 - B) * q 0 ≤ 2 * (n : ℝ) * q 0 :=
        mul_le_mul_of_nonneg_right ha hq0.le
      have hc : ((2 * (j : ℝ) + 1) / q 0 - B) * q 0 = 2 * (j : ℝ) + 1 - B * q 0 := by
        field_simp [hq0.ne']
      push_cast; linarith
  have hkn : |(k : ℝ) - (n : ℝ) * q 0| ≤ (1 + B * q 0) / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have h0 : |(c n 0 : ℝ) - (n : ℝ) * q 0| ≤ 1 + (1 + B * q 0) / 2 := by
    have hid : (c n 0 : ℝ) - (n : ℝ) * q 0 = ((c n 0 : ℝ) - (k : ℝ)) + ((k : ℝ) - (n : ℝ) * q 0) := by ring
    rw [hid]
    exact (abs_add_le _ _).trans (by linarith)
  exact (hC n).trans (by linarith)

end OMA.R_oeis_a402155_R1_H4_R4
