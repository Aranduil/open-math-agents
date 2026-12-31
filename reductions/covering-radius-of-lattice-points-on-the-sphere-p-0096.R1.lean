import OMAStatements.S_covering_radius_of_lattice_points_on_the_sphere_p_0096
import Mathlib

/-!
Structural reduction of `covering-radius-of-lattice-points-on-the-sphere-p-0096`
(arXiv:1204.0134).

We prove nonnegativity of the covering radius `M n` and reduce the two-sided
asymptotic exponent conjecture to:
* `H1`: the sharp universal geometric lower bound `(|E n|)^(-1/2) <= M n`
  for every `n > 0` with `1 <= (E n).ncard` (independent of `ε`, `n₀`, and `n mod 8`);
* `H2`: the equidistribution upper bound `M n <= (|E n|)^(-1/2 + ε)` along
  admissible levels `n mod 8 not in {0, 4, 7}`.
-/

namespace OMA.R_covering_radius_of_lattice_points_on_the_sphere_p_0096_R1

open OMA.S_covering_radius_of_lattice_points_on_the_sphere_p_0096

lemma M_nonneg (n : ℕ) : 0 ≤ M n := by
  unfold M
  exact Real.sInf_nonneg fun r hr => hr.1

lemma lower_of_ncard_eq_zero {n : ℕ} {ε : ℝ} (hε : 0 < ε) (h0 : (E n).ncard = 0) :
    ((E n).ncard : ℝ) ^ (-(1 / 2 : ℝ) - ε) ≤ M n := by
  rw [h0, Nat.cast_zero, Real.zero_rpow (by linarith)]
  exact M_nonneg n

lemma lower_of_sharp {n : ℕ} {ε : ℝ} (hε : 0 < ε) (h1 : 1 ≤ (E n).ncard)
    (hsharp : ((E n).ncard : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M n) :
    ((E n).ncard : ℝ) ^ (-(1 / 2 : ℝ) - ε) ≤ M n := by
  have hge1 : (1 : ℝ) ≤ ((E n).ncard : ℝ) := by exact_mod_cast h1
  have hmono : ((E n).ncard : ℝ) ^ (-(1 / 2 : ℝ) - ε) ≤
      ((E n).ncard : ℝ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
  exact hmono.trans hsharp

/-- Sharp universal volumetric lower bound on the covering radius of `E_n` on `S^2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 1 ≤ (E n).ncard →
    ((E n).ncard : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M n

/-- Asymptotic equidistribution upper bound on the covering radius of `E_n` on `S^2`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 0 < n →
    n % 8 ≠ 0 → n % 8 ≠ 4 → n % 8 ≠ 7 →
      M n ≤ ((E n).ncard : ℝ) ^ (-(1 / 2 : ℝ) + ε)

theorem main : H1 → H2 →
    type_of% @OMA.S_covering_radius_of_lattice_points_on_the_sphere_p_0096.main := by
  intro h1 h2 ε hε
  obtain ⟨n₀, hn₀⟩ := h2 ε hε
  refine ⟨n₀, fun n hn hpos h0 h4 h7 => ⟨?_, hn₀ n hn hpos h0 h4 h7⟩⟩
  rcases Nat.eq_zero_or_pos (E n).ncard with hz | hcard
  · exact lower_of_ncard_eq_zero hε hz
  · exact lower_of_sharp hε hcard (h1 n hpos hcard)

end OMA.R_covering_radius_of_lattice_points_on_the_sphere_p_0096_R1
