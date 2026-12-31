-- corrects: arxiv-2609.27761
import Mathlib

/-!
# Uniform fourth-order accuracy for a compact two-stage two-derivative IMEX method (Huo)

Source: https://arxiv.org/abs/2609.27761 (Zhixin Huo, Slow-Fast Response Correction for a Compact
Fourth-Order IMEX Two-Derivative Method), Proposition 3.3, Theorem 4.3, Lemmas 5.2 to 5.4,
Corollaries 5.5 and 5.9, Theorems 5.7 and 6.3.

The problem asks whether uniform fourth-order accuracy can be recovered, including when the
relaxation time ε is comparable with the time step h, without redesigning the two-stage core with
its two implicit solves. What counts as a solution is "a modification that keeps the core and has a
proven uniform O(Δt⁴) global error, at least for linear relaxation systems".

Earlier work. The correction and the theorems are those of the paper; only this Lean statement and
its proof are claimed here. The parent statement arxiv-2609.27761 (merged proof by
@DanielZagaynov, pull request 202674) is the auxiliary Lemma 6.2, a rectangular map that intertwines
the split also intertwines the step; the review of the parent (issue 197909, @CydeWeys) notes that
this is not the accuracy question. This edition states the accuracy theorems.

The method. `IsStep` is the compact method (3)-(4) for a linear split U' = A U + B U with A explicit
and B implicit, `step` is its one-step matrix (7), and `corrected` is the slow-fast response
correction (14): with the slow spectral projector Q, the slow part Q U is advanced by the unchanged
step and projected back, the fast part (1 - Q) U is advanced by its exact semigroup. So no stage
coefficient changes and no implicit solve is added; the exact projector and the exact fast
semigroup are used, as in the paper.

The system. The paper treats the Jin-Xin system in one space variable (25) and its analogue in two
space variables (64). Here the number m of space variables is arbitrary:
u_t + ∑ ∂_j v_j = 0 and ∂_t v_j + a_j² ∂_j u = (c_j u - v_j)/ε. One Fourier mode has the wave
vector κ, d_j = i κ_j; m = 1 is (26) and m = 2 is (64). `zeta`, `slow` and `proj` are the explicit
formulas of the paper for ζ, the slow eigenvalue and the slow projector. The condition
γ ≤ ‖zeta‖ is the non-coalescence condition (30), (71): the slow and the fast eigenvalue stay
apart. It is required only at the ε and κ that are used.

What is stated.
* `Core`: the core has classical order four for every pair of matrices, also when they do not
  commute, and the correction changes it by O(h⁵) for fixed matrices (Proposition 3.3; the order of
  the core is quoted in the paper from an earlier work and is proved here). For the relaxation
  system the stage equations have exactly one solution for all h, ε > 0. On a purely fast problem the
  corrected step is the exact semigroup (Proposition 3.5).
* `Splitting`: `proj` is the slow spectral projector, and it and the slow eigenvalue are bounded
  uniformly in ε (Lemmas 5.2 and 6.1).
* `Mechanism`: Theorem 4.3 for every family of split linear systems.
* `Uniform`: Corollary 5.5 and Theorems 5.7 and 6.3. For given a, c, bounds K on the wave numbers, ε₀,
  γ and T there is one constant C with error at most C h⁴ ‖U⁰‖ for all 0 < ε ≤ ε₀, all h > 0, all
  n with n h ≤ T and all initial data, whether prepared or not. The same on a fixed Fourier grid
  in the mean square norm (Corollary 5.9).
* `CoreFails`: added here, to show that the correction is needed. For a simple mode the one-step
  error of the uncorrected method is unbounded as ε → 0 at every fixed h, for some data.

The norm of a mode is the maximum of its entries. As in the paper, nothing is claimed that is
uniform in the Fourier cutoff or for nonlinear relaxation. Not stated: the strict limit (63), the
stability function of the fast part (which is the exponential), and the numerical experiments.
-/

namespace OMA.S_arxiv_2609_27761_c2

open Matrix

section core

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- One step of the compact two-stage method (3)-(4) for the linear split `U' = A U + B U`, from
`U` over the midpoint stage `Us` to `V`.  Here `F = A U`, `G = B U`, and the second derivatives are
`A (A + B) U` and `B (A + B) U`; `A` is explicit and `B` is implicit. -/
def IsStep (h : ℂ) (A B : Matrix ι ι ℂ) (U Us V : ι → ℂ) : Prop :=
  Us = U + (h / 2) • (A *ᵥ U) + (h ^ 2 / 8) • ((A * (A + B)) *ᵥ U) +
      (h / 2) • (B *ᵥ Us) - (h ^ 2 / 8) • ((B * (A + B)) *ᵥ Us) ∧
  V = U + h • (A *ᵥ U) + (h ^ 2 / 6) • ((A * (A + B)) *ᵥ U + 2 • ((A * (A + B)) *ᵥ Us)) +
      h • (B *ᵥ V) - (h ^ 2 / 6) • ((B * (A + B)) *ᵥ V + 2 • ((B * (A + B)) *ᵥ Us))

/-- The matrix (6) of the midpoint stage. -/
noncomputable def stage (h : ℂ) (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 - (h / 2) • B + (h ^ 2 / 8) • (B * (A + B)))⁻¹ *
    (1 + (h / 2) • A + (h ^ 2 / 8) • (A * (A + B)))

/-- The one-step matrix (7) of the compact method. -/
noncomputable def step (h : ℂ) (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (1 - h • B + (h ^ 2 / 6) • (B * (A + B)))⁻¹ *
    (1 + h • A + (h ^ 2 / 6) • (A * (A + B)) + (h ^ 2 / 3) • ((A - B) * (A + B) * stage h A B))

/-- The slow-fast response correction (14) with the slow projector `Q`: the slow part is advanced by
the unchanged step and projected back, the fast part is advanced by its exact semigroup. -/
noncomputable def corrected (h : ℂ) (A B Q : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Q * step h A B * Q + NormedSpace.exp (h • (A + B)) * (1 - Q)

end core

/-! The linear relaxation system `u_t + ∑ j, ∂_j v_j = 0`, `∂_t v_j + a_j² ∂_j u = (c_j u - v_j) / ε`
in `m` space variables, for one Fourier mode with wave vector `κ`; the entry `none` is `u` and the
entry `some j` is `v_j`. -/

section model

variable {m : ℕ}

/-- The explicit (transport) part. -/
noncomputable def A (a κ : Fin m → ℝ) : Matrix (Option (Fin m)) (Option (Fin m)) ℂ :=
  Matrix.of fun
    | none, none => 0
    | none, some j => -(Complex.I * κ j)
    | some i, none => -((a i : ℂ) ^ 2 * (Complex.I * κ i))
    | some _, some _ => 0

/-- The implicit (relaxation) part. -/
noncomputable def B (c : Fin m → ℝ) (ε : ℝ) : Matrix (Option (Fin m)) (Option (Fin m)) ℂ :=
  Matrix.of fun
    | none, _ => 0
    | some i, none => (c i : ℂ) / ε
    | some i, some j => if i = j then -(1 / (ε : ℂ)) else 0

/-- `s = ∑ c_j d_j` with `d_j = i κ_j`. -/
noncomputable def s (c κ : Fin m → ℝ) : ℂ := ∑ j, (c j : ℂ) * (Complex.I * κ j)

/-- `r = ∑ a_j² d_j²` with `d_j = i κ_j`. -/
noncomputable def r (a κ : Fin m → ℝ) : ℂ := ∑ j, (a j : ℂ) ^ 2 * (Complex.I * κ j) ^ 2

/-- `ζ`, the square root (28), (69) with nonnegative real part. -/
noncomputable def zeta (a c κ : Fin m → ℝ) (ε : ℝ) : ℂ :=
  (1 - 4 * ε * s c κ + 4 * ε ^ 2 * r a κ) ^ (1 / 2 : ℂ)

/-- The slow eigenvalue (29), (70). -/
noncomputable def slow (a c κ : Fin m → ℝ) (ε : ℝ) : ℂ :=
  2 * (ε * r a κ - s c κ) / (1 + zeta a c κ ε)

/-- The slow spectral projector (31), (72). -/
noncomputable def proj (a c κ : Fin m → ℝ) (ε : ℝ) : Matrix (Option (Fin m)) (Option (Fin m)) ℂ :=
  let θ := 1 + ε * slow a c κ ε
  (θ / zeta a c κ ε) • Matrix.vecMulVec
    (fun | none => 1 | some j => (c j - ε * (a j : ℂ) ^ 2 * (Complex.I * κ j)) / θ)
    (fun | none => 1 | some j => -(ε * (Complex.I * κ j)) / θ)

/-- One step of the corrected method for the mode `κ`. -/
noncomputable def sfrc (a c κ : Fin m → ℝ) (ε h : ℝ) :
    Matrix (Option (Fin m)) (Option (Fin m)) ℂ :=
  corrected h (A a κ) (B c ε) (proj a c κ ε)

/-- The exact solution operator of the mode `κ` over a time `t`. -/
noncomputable def exact (a c κ : Fin m → ℝ) (ε t : ℝ) :
    Matrix (Option (Fin m)) (Option (Fin m)) ℂ :=
  NormedSpace.exp ((t : ℂ) • (A a κ + B c ε))

end model

/-- The core method: it has classical order four for all pairs of matrices, and the correction does
not change its expansion through order four (Proposition 3.3).  For the relaxation system the two
implicit solves have exactly one solution, for all positive `h` and `ε`.  On a purely fast problem
(`A = 0` and no slow part) the corrected step is the exact semigroup (Proposition 3.5). -/
def Core : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B Q : Matrix ι ι ℂ), Q * Q = Q →
    Q * (A + B) = (A + B) * Q → ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (h : ℝ) (U : ι → ℂ), 0 < h → h ≤ h₀ →
      ‖step h A B *ᵥ U - NormedSpace.exp ((h : ℂ) • (A + B)) *ᵥ U‖ ≤ C * h ^ 5 * ‖U‖ ∧
      ‖corrected h A B Q *ᵥ U - step h A B *ᵥ U‖ ≤ C * h ^ 5 * ‖U‖) ∧
  (∀ (m : ℕ) (a c κ : Fin m → ℝ) (ε h : ℝ), 0 < ε → 0 < h → ∀ U Us V : Option (Fin m) → ℂ,
    IsStep h (A a κ) (B c ε) U Us V ↔
      Us = stage h (A a κ) (B c ε) *ᵥ U ∧ V = step h (A a κ) (B c ε) *ᵥ U) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (h : ℂ) (B : Matrix ι ι ℂ),
    corrected h 0 B 0 = NormedSpace.exp (h • B))

/-- The projector really is the slow spectral projector: it commutes with the generator, which acts
on its range by the slow eigenvalue, and every eigenvalue on the complement is one of the two fast
ones.  The slow eigenvalue and the projector are bounded uniformly in `ε`. -/
def Splitting : Prop :=
  (∀ (m : ℕ) (a c κ : Fin m → ℝ) (ε : ℝ), 0 < ε → zeta a c κ ε ≠ 0 →
    let L := A a κ + B c ε
    let Q := proj a c κ ε
    let l := slow a c κ ε
    Q ≠ 0 ∧ Q * Q = Q ∧ L * Q = l • Q ∧ Q * L = l • Q ∧ ε * l ^ 2 + l + s c κ - ε * r a κ = 0 ∧
      ∀ (z : ℂ) (U : Option (Fin m) → ℂ), U ≠ 0 → Q *ᵥ U = 0 → L *ᵥ U = z • U →
        z = -(1 / (ε : ℂ)) ∨ z = -(1 / (ε : ℂ)) - l) ∧
  (∀ (m : ℕ) (a c : Fin m → ℝ) (K ε₀ γ : ℝ), 0 < γ → ∃ M : ℝ, ∀ (κ : Fin m → ℝ) (ε : ℝ),
    (∀ j, |κ j| ≤ K) → 0 < ε → ε ≤ ε₀ → γ ≤ ‖zeta a c κ ε‖ →
      ‖slow a c κ ε‖ ≤ M ∧ ∀ U, ‖proj a c κ ε *ᵥ U‖ ≤ M * ‖U‖)

/-- The general mechanism (Theorem 4.3): for any family of split linear systems with uniformly bounded
slow projectors and slow generators, a uniform fifth-order defect of the core on the slow subspace
gives a uniform fourth-order global error of the corrected method, for all initial data. -/
def Mechanism : Prop :=
  ∀ (P M D h₀ T : ℝ), ∃ C : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B Q : Matrix ι ι ℂ),
    Q * Q = Q → Q * (A + B) = (A + B) * Q → (∀ U, ‖Q *ᵥ U‖ ≤ P * ‖U‖) →
    (∀ U, ‖(A + B) *ᵥ (Q *ᵥ U)‖ ≤ M * ‖Q *ᵥ U‖) →
    (∀ (h : ℝ) (U : ι → ℂ), 0 < h → h ≤ h₀ →
      ‖(Q * step h A B * Q) *ᵥ U - (NormedSpace.exp ((h : ℂ) • (A + B)) * Q) *ᵥ U‖ ≤
        D * h ^ 5 * ‖U‖) →
    ∀ (h : ℝ) (n : ℕ) (U : ι → ℂ), 0 < h → h ≤ h₀ → n * h ≤ T →
      ‖corrected h A B Q ^ n *ᵥ U - NormedSpace.exp (((n * h : ℝ) : ℂ) • (A + B)) *ᵥ U‖ ≤
        C * h ^ 4 * ‖U‖

/-- Uniform accuracy for the relaxation system.  The constants do not depend on `ε`, on the step `h`
or on their quotient, and not on the wave vector within the resolved range. -/
def Uniform : Prop :=
  /- the unchanged core has a uniform fifth-order defect on the slow subspace (Corollary 5.5) -/
  (∀ (m : ℕ) (a c : Fin m → ℝ) (K ε₀ γ h₀ : ℝ), 0 < γ → ∃ C : ℝ, ∀ (κ : Fin m → ℝ) (ε h : ℝ),
    (∀ j, |κ j| ≤ K) → 0 < ε → ε ≤ ε₀ → γ ≤ ‖zeta a c κ ε‖ → 0 < h → h ≤ h₀ →
      ∀ U, ‖(proj a c κ ε * step h (A a κ) (B c ε) * proj a c κ ε) *ᵥ U -
        (exact a c κ ε h * proj a c κ ε) *ᵥ U‖ ≤ C * h ^ 5 * ‖U‖) ∧
  /- the corrected method has a uniform fourth-order global error (Theorems 5.7 and 6.3) -/
  (∀ (m : ℕ) (a c : Fin m → ℝ) (K ε₀ γ T : ℝ), 0 < γ → ∃ C : ℝ, ∀ (κ : Fin m → ℝ) (ε h : ℝ) (n : ℕ),
    (∀ j, |κ j| ≤ K) → 0 < ε → ε ≤ ε₀ → γ ≤ ‖zeta a c κ ε‖ → 0 < h → n * h ≤ T →
      ∀ U, ‖sfrc a c κ ε h ^ n *ᵥ U - exact a c κ ε (n * h) *ᵥ U‖ ≤ C * h ^ 4 * ‖U‖) ∧
  /- on a fixed Fourier grid, in the mean square norm over the modes (Corollary 5.9) -/
  (∀ (m : ℕ) (a c : Fin m → ℝ) (grid : Finset (Fin m → ℝ)) (ε₀ γ T : ℝ), 0 < γ → ∃ C : ℝ,
    ∀ (ε h : ℝ) (n : ℕ), 0 < ε → ε ≤ ε₀ → (∀ κ ∈ grid, γ ≤ ‖zeta a c κ ε‖) → 0 < h → n * h ≤ T →
      ∀ U : (Fin m → ℝ) → Option (Fin m) → ℂ,
        √(∑ κ ∈ grid, ∑ i, ‖(sfrc a c κ ε h ^ n *ᵥ U κ - exact a c κ ε (n * h) *ᵥ U κ) i‖ ^ 2) ≤
          C * h ^ 4 * √(∑ κ ∈ grid, ∑ i, ‖U κ i‖ ^ 2))

/-- The correction is needed: already for one space variable, `a = 1`, `c = 0` and the wave number 1,
the one-step error of the uncorrected method is unbounded as `ε → 0`, for every fixed step. -/
def CoreFails : Prop :=
  ∀ h C : ℝ, 0 < h → ∃ (ε : ℝ) (U : Option (Fin 1) → ℂ), 0 < ε ∧ ε ≤ 1 / 4 ∧ ‖U‖ = 1 ∧
    1 / 2 ≤ ‖zeta (fun _ : Fin 1 => 1) (fun _ => 0) (fun _ => 1) ε‖ ∧
    C < ‖step h (A (fun _ => 1) (fun _ => 1)) (B (fun _ => 0) ε) *ᵥ U -
      exact (fun _ => 1) (fun _ => 0) (fun _ => 1) ε h *ᵥ U‖

theorem main : Core ∧ Splitting ∧ Mechanism ∧ Uniform ∧ CoreFails := by
  sorry

end OMA.S_arxiv_2609_27761_c2
