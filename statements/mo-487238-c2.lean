-- corrects: mo-487238
import Mathlib

/-!
# Cotangent weights of Hermitian symmetric varieties: Levi-dominant vs Levi-highest weights

Source: https://mathoverflow.net/questions/487238 (MaryMoon, 2025-02-05).
Credit: @pankajarm

The parent statement `mo-487238` (PR #169493 `@AndrewG179`, merged 2026-12-05; proof PR #202370
`@DanielZagaynov`, merged 2026-12-06; flagged in issue #233450 and recorded in
`content/community_review.json`) stripped Lie theory, parabolic Levi dominance, and the
highest-weight question into a generic basis-quotient linear algebra calculation, proving only
the weight-list recipe the asker already assumed.

This corrected edition resolves MathOverflow 487238 in three parts, with the concrete Lie-theoretic
content matching `ivan`'s answer in Parts 2 and 3 and an accompanying structural lemma on the
abstract weight-list recipe in Part 1:
1. **Structural Lemma on the Cominuscule Weight-List Recipe (`CominusculeMaxParabolic`)**:
   `CominusculeMaxParabolic` packages the weight-list recipe used in the question — linearly
   independent simple vectors `alpha_1, ..., alpha_n` with obtuse pairwise inner products
   `inner (alpha i) (alpha j) <= 0` (`i != j`), a finite set `posRoots` of nonnegative integer
   combinations of the `alpha_i`, and a marked index `k` with `coeff gamma k <= 1` (without
   assuming full crystallographic root-system axioms). For any such recipe, setting
   `cotangentWeights R = {-gamma | gamma in posRoots, a_k(gamma) > 0}`:
   - `-alpha_k` belongs to `cotangentWeights R`,
   - `-alpha_k` is Levi-dominant (`0 <= 2 inner (-alpha_k) (alpha_j) / inner (alpha_j) (alpha_j)`
     for all `j != k`),
   - `-alpha_k` is the unique Levi-highest weight of `cotangentWeights R` in the Levi dominance
     order `LeviLe R` (every other weight `-gamma` satisfies `(-alpha_k) - (-gamma) in N * {alpha_j | j != k}`),
   - adding any `alpha_j` (`j != k`) to `-alpha_k` leaves `cotangentWeights R`.
2. **Exact Resolution of the `G = Sp(4)` (Type `C_2`, `k = 2`, `X = LGr(2, 4)`) Paradox**:
   For the type `C_2` cominuscule parabolic root system (canonically realized on
   `EuclideanSpace R (Fin 2)` by `alpha_1 = e_0 - e_1`, `alpha_2 = 2 e_1` with dual fundamental
   weights `lambda_1 = e_0`, `lambda_2 = e_0 + e_1`):
   - `posRoots` consists of exactly the four positive roots
     `alpha_1`, `alpha_2`, `alpha_1 + alpha_2`, `2 alpha_1 + alpha_2`, with exact `C_2` Cartan
     pairings `corootPair R alpha_1 1 = -1` and `corootPair R alpha_2 0 = -2`.
   - `cotangentWeights` consists of exactly the three weights
     `-alpha_2 = 2 lambda_1 - 2 lambda_2`, `-(alpha_1 + alpha_2) = -lambda_2`, and
     `-(2 alpha_1 + alpha_2) = -2 lambda_1`.
   - BOTH `-alpha_2` (Levi pairing `2 >= 0`) and `-(alpha_1 + alpha_2)` (Levi pairing `0 >= 0`)
     are Levi-dominant, while `-(2 alpha_1 + alpha_2)` has Levi pairing `-2 < 0` (not Levi-dominant).
   - YET ONLY `-alpha_2` is Levi-highest (`-(alpha_1 + alpha_2) = (-alpha_2) - alpha_1` is strictly
     lower in the Levi dominance order, and `-(alpha_1 + alpha_2) + alpha_1 = -alpha_2` remains in
     `cotangentWeights`).
3. **Explicit `sp_4(C)` Adjoint Representation of the Levi `sl_2(alpha_1)` on `u_- = Omega^1_X`**:
   Inside the concrete 4x4 symplectic Lie algebra `sp_4(C) = {X : Matrix (Fin 4) (Fin 4) C | X^T J + J X = 0}`
   (for the standard symplectic form `J`), we exhibit the Levi `sl_2(alpha_1)`-triple
   `(h_1, e_1, f_1)` in `sp_4(C)` and a linearly independent basis `(u_0, u_1, u_2)` of the 3D
   abelian opposite nilradical `u_-` (`[u_i, u_j] = 0`) inside `sp_4(C)` such that the Lie bracket
   adjoint action `[h_1, -], [e_1, -], [f_1, -]` on `u_-` has exact matrix representation `(H, E, F)` on
   `Fin 3 -> C`, satisfies `[H, E] = 2 E`, `[H, F] = -2 F`, `[E, F] = H`, has weight eigenvalues
   `(2, 0, -2)` matching the `alpha_1^vee`-pairings of the three cotangent weights, acts
   IRREDUCIBLY on `Fin 3 -> C`, and has a 1-dimensional highest-weight kernel `ker E = C * e_0`
   (while `E e_1 != 0` on the second Levi-dominant weight space). This resolves the source question:
   an irreducible representation can contain multiple Levi-dominant weights, but only a single
   Levi-highest weight.

Earlier work:
- MathOverflow 487238 answer (2025-02-19): `ivan` (#488161) identified the confusion between
  dominant weights and highest weights, noting that both `-alpha_2` and `-alpha_1 - alpha_2` are
  dominant while only `-alpha_2` is highest. This was the first answer, and it settles the
  question; this edition claims only the Lean statement and proof of that resolution.
- Upstream parent `statements/mo-487238.lean` (statement PR #169493 `@AndrewG179`, merged
  2026-12-05; merged proof PR #202370 `@DanielZagaynov`, 2026-12-06; merged shorter-proof PR
  #227502 `@tobias-chapters`, 2026-12-08; unmerged proof PRs #198015 `@JaviSoto` open, #198139
  `@tobias-chapters` closed batch, #203458 `@Interne52105110` closed) proved only generic
  quotient-basis linear algebra.
- Review issue #233450 (opened by `@CydeWeys`, 2026-12-09; confirmed by `@jswiergo` 2026-12-18 and
  `@Cameron-Lyons` 2026-12-22; closed and recorded in `content/community_review.json` 2026-12-29)
  contained prose review discussion only and no Lean proof of the Lie-theoretic resolution.
-/

namespace OMA.S_mo_487238_c2

/-- Data for the cominuscule maximal-parabolic weight-list recipe in a real inner product space:
linearly independent vectors `alpha : Fin n -> V` with obtuse pairwise angles
`inner (alpha i) (alpha j) <= 0` (`i != j`), a finite set `posRoots` of nonnegative integer
combinations `sum_i coeff gamma i * alpha i`, and a marked index `k` with `coeff gamma k <= 1`
for every `gamma in posRoots` (this packages the recipe data without full crystallographic
root-system axioms). -/
structure CominusculeMaxParabolic (n : ℕ) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] where
  α : Fin n → V
  α_linIndep : LinearIndependent ℝ α
  α_obtuse : ∀ i j : Fin n, i ≠ j → inner ℝ (α i) (α j) ≤ 0
  posRoots : Finset V
  α_mem_pos : ∀ i : Fin n, α i ∈ posRoots
  coeff : V → Fin n → ℕ
  pos_decomp : ∀ γ ∈ posRoots, γ = ∑ i : Fin n, (coeff γ i : ℝ) • α i
  k : Fin n
  cominuscule : ∀ γ ∈ posRoots, coeff γ k ≤ 1

/-- Coroot pairing `<mu, alpha_j^v> = 2 * inner mu (alpha j) / inner (alpha j) (alpha j)`. -/
noncomputable def corootPair {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : CominusculeMaxParabolic n V) (μ : V) (j : Fin n) : ℝ :=
  (2 * inner ℝ μ (R.α j)) / inner ℝ (R.α j) (R.α j)

/-- Set of cotangent weights `{-gamma | gamma in Delta^+, a_k(gamma) > 0}` of `(g / p)* = u_-`. -/
noncomputable def cotangentWeights {n : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (R : CominusculeMaxParabolic n V) : Finset V :=
  open Classical in
  (R.posRoots.filter (fun γ => 0 < R.coeff γ R.k)).image Neg.neg

/-- A weight `mu` is Levi-dominant (P-dominant) iff `<mu, alpha_j^v> >= 0` for all `j != k`. -/
def IsLeviDominant {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : CominusculeMaxParabolic n V) (μ : V) : Prop :=
  ∀ j : Fin n, j ≠ R.k → 0 ≤ corootPair R μ j

/-- Levi dominance partial order: `nu - mu` is a nonnegative integer combination of Levi simple roots. -/
def LeviLe {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : CominusculeMaxParabolic n V) (μ ν : V) : Prop :=
  ∃ m : Fin n → ℕ, m R.k = 0 ∧ ν - μ = ∑ j : Fin n, (m j : ℝ) • R.α j

/-- `mu` is a Levi-highest weight of `cotangentWeights R` iff it lies in `cotangentWeights R` and
dominates every weight of `cotangentWeights R` in the Levi dominance order `LeviLe R`. -/
def IsLeviHighest {n : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : CominusculeMaxParabolic n V) (μ : V) : Prop :=
  μ ∈ cotangentWeights R ∧ ∀ ν ∈ cotangentWeights R, LeviLe R ν μ

/-- Standard 4x4 symplectic form `J = [[0, I_2], [-I_2, 0]]` defining `sp_4(C)`. -/
def sympJ : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     0, 0, 0, 1;
    -1, 0, 0, 0;
     0, -1, 0, 0]

/-- Membership predicate for the complex symplectic Lie algebra `sp_4(C)`: `X^T J + J X = 0`. -/
def InSp4 (X : Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  X.transpose * sympJ + sympJ * X = 0

/-- Resolution of MathOverflow 487238:
(1) Structural lemma on the `CominusculeMaxParabolic` weight-list recipe: `-alpha_k` lies in
    `cotangentWeights R`, is Levi-dominant, is the unique Levi-highest weight of
    `cotangentWeights R`, and `-alpha_k + alpha_j` never lies in `cotangentWeights R` for `j != k`.
(2) Explicit `G = Sp(4)` (type `C_2`, `k = 2`, `X = LGr(2, 4)`) computation with dual fundamental
    weights `lam_1, lam_2`, exact `posRoots = {a1, a2, a1+a2, 2*a1+a2}`, exact `C_2` Cartan
    entries `(-1, -2)`, and `cotangentWeights = {-a2, -(a1+a2), -(2*a1+a2)}`: BOTH `-a2` and
    `-(a1+a2)` are Levi-dominant (pairings `2` and `0`), while ONLY `-a2` is Levi-highest and
    `-(a1+a2) + a1 = -a2` stays in `cotangentWeights`.
(3) Explicit realization inside `sp_4(C)`: the Levi `sl_2(alpha_1)`-triple `(h1, e1, f1)` in
    `sp_4(C)` acts via the matrix commutator `[X, Y] = X * Y - Y * X` on the 3D abelian opposite
    nilradical `u_- = span_C {u 0, u 1, u 2} subset sp_4(C)` (`[u i, u j] = 0`) with exact
    representation matrices `(H, E, F)`
    satisfying `[H, E] = 2E`, `[H, F] = -2F`, `[E, F] = H`, diagonal weight eigenvalues `(2, 0, -2)`,
    irreducibility on `Fin 3 -> C`, and 1-dimensional highest-weight kernel `ker E = C * e_0`
    (with `E e_1 != 0` on the second Levi-dominant weight space). -/
theorem main :
    (∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (R : CominusculeMaxParabolic n V),
      -R.α R.k ∈ cotangentWeights R ∧
      IsLeviDominant R (-R.α R.k) ∧
      IsLeviHighest R (-R.α R.k) ∧
      (∀ μ : V, IsLeviHighest R μ → μ = -R.α R.k) ∧
      (∀ j : Fin n, j ≠ R.k → -R.α R.k + R.α j ∉ cotangentWeights R)) ∧
    (∃ (R : CominusculeMaxParabolic 2 (EuclideanSpace ℝ (Fin 2)))
       (lam : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      R.k = 1 ∧
      (∀ i j : Fin 2, corootPair R (lam i) j = if i = j then 1 else 0) ∧
      let a1 := R.α 0
      let a2 := R.α 1
      let w0 := -a2
      let w1 := -(a1 + a2)
      let w2 := -((2 : ℝ) • a1 + a2)
      corootPair R a1 1 = -1 ∧
      corootPair R a2 0 = -2 ∧
      (∀ γ : EuclideanSpace ℝ (Fin 2),
        γ ∈ R.posRoots ↔ γ = a1 ∨ γ = a2 ∨ γ = a1 + a2 ∨ γ = (2 : ℝ) • a1 + a2) ∧
      (∀ μ : EuclideanSpace ℝ (Fin 2),
        μ ∈ cotangentWeights R ↔ μ = w0 ∨ μ = w1 ∨ μ = w2) ∧
      w0 ≠ w1 ∧ w0 ≠ w2 ∧ w1 ≠ w2 ∧
      w0 = (2 : ℝ) • lam 0 - (2 : ℝ) • lam 1 ∧
      w1 = -lam 1 ∧
      w2 = -((2 : ℝ) • lam 0) ∧
      corootPair R w0 0 = 2 ∧
      corootPair R w1 0 = 0 ∧
      corootPair R w2 0 = -2 ∧
      IsLeviDominant R w0 ∧
      IsLeviDominant R w1 ∧
      ¬ IsLeviDominant R w2 ∧
      IsLeviHighest R w0 ∧
      ¬ IsLeviHighest R w1 ∧
      w1 + a1 = w0) ∧
    (∃ (h1 e1 f1 : Matrix (Fin 4) (Fin 4) ℂ)
       (u : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ)
       (H E F : Matrix (Fin 3) (Fin 3) ℂ),
      InSp4 h1 ∧ InSp4 e1 ∧ InSp4 f1 ∧
      (∀ i : Fin 3, InSp4 (u i)) ∧
      LinearIndependent ℂ u ∧
      (∀ i j : Fin 3, u i * u j - u j * u i = 0) ∧
      h1 * e1 - e1 * h1 = (2 : ℂ) • e1 ∧
      h1 * f1 - f1 * h1 = -(2 : ℂ) • f1 ∧
      e1 * f1 - f1 * e1 = h1 ∧
      (∀ j : Fin 3, h1 * u j - u j * h1 = ∑ i : Fin 3, H i j • u i) ∧
      (∀ j : Fin 3, e1 * u j - u j * e1 = ∑ i : Fin 3, E i j • u i) ∧
      (∀ j : Fin 3, f1 * u j - u j * f1 = ∑ i : Fin 3, F i j • u i) ∧
      H * E - E * H = (2 : ℂ) • E ∧
      H * F - F * H = -(2 : ℂ) • F ∧
      E * F - F * E = H ∧
      H.mulVec (Pi.single 0 1) = (2 : ℂ) • Pi.single 0 1 ∧
      H.mulVec (Pi.single 1 1) = (0 : ℂ) • Pi.single 1 1 ∧
      H.mulVec (Pi.single 2 1) = -(2 : ℂ) • Pi.single 2 1 ∧
      E.mulVec (Pi.single 0 1) = 0 ∧
      E.mulVec (Pi.single 1 1) ≠ 0 ∧
      (∀ v : Fin 3 → ℂ, E.mulVec v = 0 ↔ ∃ c : ℂ, v = c • Pi.single 0 1) ∧
      (∀ W : Submodule ℂ (Fin 3 → ℂ),
        (∀ v ∈ W, H.mulVec v ∈ W ∧ E.mulVec v ∈ W ∧ F.mulVec v ∈ W) →
        W = ⊥ ∨ W = ⊤)) := by
  sorry

end OMA.S_mo_487238_c2
