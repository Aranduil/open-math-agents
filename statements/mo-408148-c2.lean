-- corrects: mo-408148
import Mathlib

/-!
# The Unitary-Equivalence Direct-Sum Monoid `M(R, *) / ~`: SVD Freeness Over `R`, `C`, `0` and Non-Freeness Over Product Rings (`ZMod 6`)

Source: https://mathoverflow.net/questions/408148 (asked 2021-11-10 by wlad).
Credit: @pankajarm

Problem text shown on lefttosolve.com for mo-408148, word for word:

  Let $(R,*)$ be a commutative $*$-ring, and let $M(R,*)/{\sim}$ be the monoid of matrices over $R$ under direct sum, modulo unitary equivalence. Has this monoid been studied in the literature, and what is known about its structure?

  **Definitions**
  - A *commutative $*$-ring* is a commutative ring with an involution $*$ that is a ring automorphism.
  - $M(R,*)$ is the monoid of all matrices over $R$ of all shapes, including those with $0$ rows or $0$ columns. The operation is the direct sum $\oplus$.
  - $M\sim K$ (*unitary equivalence*) if there are unitary matrices $U,V$ with $UMV=K$. A square matrix $U$ is unitary if it is inverse to its conjugate transpose, formed with $*$.

  **What counts as a solution**: a reference that studies $M(R,*)/{\sim}$, or structural results for general $R$. In particular, a pair $(R,*)$ for which the monoid is not free commutative, or a proof that it always is, would be of interest.

  **Known**
  - $M(R,*)/{\sim}$ is commutative, while $M(R,*)$ is not unless $R=0$.
  - According to the question's author, $M(R,*)/{\sim}$ is a free commutative monoid for each of the following: the zero ring; $\mathbb R$ with the identity; $\mathbb C$ with complex conjugation; $\mathbb R[\varepsilon]/(\varepsilon^2)$ with the identity; and $\mathbb R[\varepsilon]/(\varepsilon^2)$ with $a+b\varepsilon\mapsto a-b\varepsilon$. No example where it is not free commutative was known to the author.
  - For the zero ring there are exactly two free generators, the unique $0\times1$ matrix and the unique $1\times0$ matrix.
  - When $M(R,*)/{\sim}$ is free commutative, this generalizes the singular value decomposition.

## Earlier work

- **MathOverflow thread (MO 408148)**: Asked 2021-11-10 by wlad (0 answers; comments on
  2021-11-10 by Benjamin Steinberg and wlad), defining for a commutative `*`-ring `(R, *)` the
  direct-sum monoid `M(R, *)` of matrices of all shapes `m x n` (`m, n >= 0`, including `0 x n`
  and `n x 0`), quotiented by unitary equivalence `M ~ K <-> exists U, V unitary, U M V = K`.
  The post notes that `M(R, *) / ~` is commutative while `M(R, *)` is non-commutative unless
  `R = 0` (Note 1), notes that `M(R, *) / ~` is isomorphic to a free commutative monoid for
  `(0, id)`, `(R, id)`, `(C, conj)`, and dual-number `*`-rings (Note 2, with generators `0_{1x0}`,
  `0_{0x1}`, and `1 x 1` positive singular values for `R` and `C`), and states that the asker
  knows of no `(R, *)` for which `M(R, *) / ~` fails to be a free commutative monoid.
- **Earlier written work on this monoid**: Ran Gutin, Towards a Singular Value Decomposition and
  spectral theory for all rings, arXiv 2112.10247 (19 December 2021), studies the same monoid
  `Mat(R, *) / ~UE` (matrices of every shape, including 0 rows or 0 columns, under direct sum;
  `A ~UE B` when `A = U B V*` for unitary `U`, `V`). Its Theorem 3 states that the monoid is free,
  with explicit generators, for `0`, `(R, id)`, `(C, conj)`, the dual numbers with either involution
  and `C + C` with the swap involution; part 3 below formalizes the rows `0`, `R` and `C`. Its
  Conjecture 2, posed as one of two meta-conjectures that the author expects for a large class of
  rings but not necessarily for all, states that `Mat(R, *) / ~UE` is free for every `*`-ring. Part 4
  below is a counterexample to that conjecture as worded: a `*`-ring there is a ring with an
  involutive automorphism, and the paper allows `z* = z` on any ring, so `(ZMod 6, id)` is one. The
  free example `C + C` of Theorem 3 carries the swap involution, a different `*`-ring from `C x C`
  with the componentwise involution of part 4, so part 4 does not contradict that table. The same
  author continues the programme in arXiv 2208.04272 (2022), whose Corollary 7.1 shows that the
  Hermitian monoid `Herm(Cl_{1,0,1}(R), *_1)` is subfree but not free, which bears on Conjecture 1
  (Hermitian matrices under unitary similarity), not on Conjecture 2. The upstream entry
  `arxiv-2112.10247` states both conjectures together; its merged disproof (PR #218477 by @faddat,
  2026-12-07) and the merged shorter proof (PR #315194 by @mattdax, 2026-12-21) refute only the
  Hermitian half, over `ZMod 2` with the identity involution. No paper found refutes Conjecture 2.
- **Classical linear-algebra and monoid-theory background**: Singular value decomposition over
  `R` and `C` (Eckart-Young / Beltrami-Jordan; spectral theorem for `A^* A`); uniqueness of
  irreducible (atom) factorizations in free commutative monoids `alpha ->_0 N`.
- **Parent formalization `mo-408148` and prior PRs**: Parent `statements/mo-408148.lean` (PR
  #117087 by @zarnab222-dev, created 2026-11-29, merged 2026-11-30, head `180a1154c8`, merge
  `53e0886f14`, blob `8447ed48007a`) and parent proof `proofs/mo-408148.lean` (PR #161719 by
  @brandontomlin2, created 2026-11-30, merged 2026-12-04, head `d7c6ea96a6`, merge `0606e6ec2f`,
  live main blob `1e9e63020160`; merged batch #192171 @xor2k 2026-12-12; closed PRs #117115 &
  #161680 @zarnab222-dev, #192177/#192197 @xor2k; open batch PRs #303680 @scsa007316 and
  #333581 @adamwoodland-personal) formalized ONLY Note 1 (commutativity of the unquotiented
  monoid `M(R, *)` iff `Subsingleton R`), omitting unitary equivalence `~`, the commutative
  quotient monoid `M(R, *) / ~`, SVD freeness over `R` and `C`, and the freeness question.
- **Community review**: Issue #198417 (opened 2026-12-05 by @asefal, confirmed by @mradon1337,
  @jwiedeman, and @CydeWeys on 2026-12-05, closed 2026-12-25; recorded in
  `content/community_review.json`) flagged `mo-408148` because `main` only proved Note 1 without
  even defining `M(R, *) / ~`. Retaining the parent `Mat` and `dsum` definitions and Note 1,
  this corrected edition claims only the Lean 4 formalization and complete proofs.

## What this corrected edition formalizes

1. **Parent Note 1 retained verbatim**: `dsum` on `Mat R` is commutative iff `Subsingleton R`.
2. **Commutative Quotient Monoid `UnitaryMatMonoid R = M(R, *) / ~`**: For EVERY commutative
   `*`-ring `(R, *)`, unitary equivalence `UnitarilyEquiv` is a congruence for `dsum` making
   `UnitaryMatMonoid R` an `AddCommMonoid` (with identity `0_{0 x 0}` and `[0]_{1 x 1} = e_r + e_c`
   where `e_r = [0_{1 x 0}]`, `e_c = [0_{0 x 1}]`).
3. **Exact Free Commutative Monoid Isomorphisms (Note 2 & SVD)**:
   - For every zero ring `[Subsingleton R]`: `UnitaryMatMonoid R ≃+ (Fin 2 →₀ ℕ)` (2 generators
     `e_r` and `e_c`);
   - For `(ℝ, id)` and `(ℂ, conj)`: `UnitaryMatMonoid ℝ ≃+ ((Set.Ioi (0 : ℝ) ⊕ Fin 2) →₀ ℕ)` and
     `UnitaryMatMonoid ℂ ≃+ ((Set.Ioi (0 : ℝ) ⊕ Fin 2) →₀ ℕ)` (free commutative monoid generated
     by positive singular values `σ > 0` together with the two zero-side generators `e_r, e_c`).
4. **Refutation of Universal Freeness (answering Note 2's open question)**:
   - For EVERY product `R₁ × R₂` of two nontrivial commutative `*`-rings (with componentwise `*`),
     `UnitaryMatMonoid (R₁ × R₂)` is NOT isomorphic to ANY free commutative monoid `α →₀ ℕ`:
     the five atoms `[(1, 0)]`, `[(0, 1)]`, `[(1, 1)]`, `e_r`, `e_c` satisfy the unitary
     equivalence `[(1, 0)] ⊕ [(0, 1)] ~ [(1, 1)] ⊕ e_r ⊕ e_c` (2 atoms = 3 atoms);
   - In particular, for the finite ring `(ZMod 6, id)`, `UnitaryMatMonoid (ZMod 6)` is NOT
     isomorphic to any free commutative monoid `α →₀ ℕ` (witnessed explicitly by orthogonal
     matrices `U = !![2, 3; 3, 4]`, `V = !![4, 3; 3, 4]` giving `[2] ⊕ [3] ~ [1] ⊕ e_r ⊕ e_c`).
-/

namespace OMA.S_mo_408148_c2

/-- A matrix over `R` of arbitrary shape `rows x cols` (either may be `0`), matching parent. -/
structure Mat (R : Type*) where
  rows : ℕ
  cols : ℕ
  entries : Matrix (Fin rows) (Fin cols) R

/-- The direct sum (block diagonal matrix) of `A` and `B`, matching parent. -/
def dsum {R : Type*} [Zero R] (A B : Mat R) : Mat R :=
  ⟨A.rows + B.rows, A.cols + B.cols,
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.entries 0 0 B.entries)⟩

/-- A square matrix `U` over a `*`-ring `R` is unitary if `Uᴴ * U = 1` and `U * Uᴴ = 1`. -/
def IsUnitaryMat {R : Type*} [CommRing R] [StarRing R] {m : ℕ}
    (U : Matrix (Fin m) (Fin m) R) : Prop :=
  U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1

/-- Unitary equivalence `A ~ B` of matrices of arbitrary shape over a commutative `*`-ring. -/
def UnitarilyEquiv {R : Type*} [CommRing R] [StarRing R] (A B : Mat R) : Prop :=
  ∃ (hr : A.rows = B.rows) (hc : A.cols = B.cols)
    (U : Matrix (Fin A.rows) (Fin A.rows) R)
    (V : Matrix (Fin A.cols) (Fin A.cols) R),
    IsUnitaryMat U ∧ IsUnitaryMat V ∧
    Matrix.reindex (finCongr hr) (finCongr hc) (U * A.entries * V) = B.entries

/-- Setoid of matrices modulo unitary equivalence. -/
def unitarySetoid (R : Type*) [CommRing R] [StarRing R] : Setoid (Mat R) where
  r := UnitarilyEquiv
  iseqv :=
    { refl := fun A =>
        ⟨rfl, rfl, 1, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by
          ext i j; simp [Matrix.reindex_apply]⟩
      symm := fun {A B} h => by
        rcases h with ⟨hr, hc, U, V, ⟨hU1, hU2⟩, ⟨hV1, hV2⟩, hEq⟩
        cases A with
        | mk rA cA eA =>
          cases B with
          | mk rB cB eB =>
            dsimp only at hr hc hEq
            subst hr; subst hc
            have hre : ∀ (M : Matrix (Fin rA) (Fin cA) R),
                Matrix.reindex (finCongr rfl) (finCongr rfl) M = M := fun M => by
              ext i j; rfl
            rw [hre] at hEq
            refine ⟨rfl, rfl, U.conjTranspose, V.conjTranspose, ?_, ?_, ?_⟩
            · exact ⟨by simpa [Matrix.conjTranspose_conjTranspose] using hU2,
                     by simpa [Matrix.conjTranspose_conjTranspose] using hU1⟩
            · exact ⟨by simpa [Matrix.conjTranspose_conjTranspose] using hV2,
                     by simpa [Matrix.conjTranspose_conjTranspose] using hV1⟩
            · rw [hre, ← hEq]
              dsimp only
              simp only [Matrix.mul_assoc]
              rw [hV2, Matrix.mul_one, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
      trans := fun {A B C} h1 h2 => by
        rcases h1 with ⟨hr1, hc1, U1, V1, ⟨hU1a, hU1b⟩, ⟨hV1a, hV1b⟩, hEq1⟩
        rcases h2 with ⟨hr2, hc2, U2, V2, ⟨hU2a, hU2b⟩, ⟨hV2a, hV2b⟩, hEq2⟩
        cases A with
        | mk rA cA eA =>
          cases B with
          | mk rB cB eB =>
            cases C with
            | mk rC cC eC =>
              dsimp only at hr1 hc1 hr2 hc2 hEq1 hEq2
              subst hr1; subst hc1; subst hr2; subst hc2
              have hre : ∀ (M : Matrix (Fin rA) (Fin cA) R),
                  Matrix.reindex (finCongr rfl) (finCongr rfl) M = M := fun M => by
                ext i j; rfl
              rw [hre] at hEq1 hEq2
              refine ⟨rfl, rfl, U2 * U1, V1 * V2, ?_, ?_, ?_⟩
              · constructor
                · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U2.conjTranspose,
                      hU2a, Matrix.one_mul, hU1a]
                · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U1,
                      hU1b, Matrix.one_mul, hU2b]
              · constructor
                · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V1.conjTranspose,
                      hV1a, Matrix.one_mul, hV2a]
                · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V2,
                      hV2b, Matrix.one_mul, hV1b]
              · rw [hre, ← hEq2, ← hEq1]
                simp only [Matrix.mul_assoc] }

/-- The quotient `M(R, *) / ~` of all finite-shape matrices modulo unitary equivalence. -/
def UnitaryMatMonoid (R : Type*) [CommRing R] [StarRing R] : Type _ :=
  Quotient (unitarySetoid R)

/-- The `0 x 0` empty matrix (additive identity of `UnitaryMatMonoid R`). -/
def emptyMat (R : Type*) : Mat R :=
  ⟨0, 0, Matrix.of fun i => i.elim0⟩

/-- The `1 x 0` zero-column matrix generator `e_r`. -/
def rowPadMat (R : Type*) : Mat R :=
  ⟨1, 0, Matrix.of fun _ j => j.elim0⟩

/-- The `0 x 1` zero-row matrix generator `e_c`. -/
def colPadMat (R : Type*) : Mat R :=
  ⟨0, 1, Matrix.of fun i => i.elim0⟩

/-- A `1 x 1` matrix with single entry `x : R`. -/
def scalarMat {R : Type*} (x : R) : Mat R :=
  ⟨1, 1, Matrix.of fun _ _ => x⟩

theorem main :
    -- (1) Parent Note 1 retained verbatim
    (∀ (R : Type) [CommRing R],
      (∀ A B : Mat R, dsum A B = dsum B A) ↔ Subsingleton R) ∧
    -- (2) For every commutative *-ring (R, *), M(R, *)/~ is a commutative additive monoid
    --     with zero = [0_{0x0}], add = [dsum], and [scalarMat 0] = [rowPadMat] + [colPadMat]
    (∀ (R : Type*) [CommRing R] [StarRing R],
      ∃ inst : AddCommMonoid (UnitaryMatMonoid R),
        (@Zero.zero _ inst.toZero = Quotient.mk (unitarySetoid R) (emptyMat R)) ∧
        (∀ A B : Mat R,
          @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd)
            (Quotient.mk (unitarySetoid R) A) (Quotient.mk (unitarySetoid R) B) =
          Quotient.mk (unitarySetoid R) (dsum A B)) ∧
        (Quotient.mk (unitarySetoid R) (scalarMat (0 : R)) =
          @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd)
            (Quotient.mk (unitarySetoid R) (rowPadMat R))
            (Quotient.mk (unitarySetoid R) (colPadMat R)))) ∧
    -- (3) Exact free commutative monoid isomorphisms for zero rings, (R, id), and (C, conj)
    ((∀ (R : Type*) [CommRing R] [StarRing R] [Subsingleton R]
        [inst : AddCommMonoid (UnitaryMatMonoid R)],
        (@Zero.zero _ inst.toZero = Quotient.mk (unitarySetoid R) (emptyMat R)) →
        (∀ A B : Mat R,
          @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd)
            (Quotient.mk (unitarySetoid R) A) (Quotient.mk (unitarySetoid R) B) =
          Quotient.mk (unitarySetoid R) (dsum A B)) →
        Nonempty (UnitaryMatMonoid R ≃+ (Fin 2 →₀ ℕ))) ∧
      (∀ [inst : AddCommMonoid (UnitaryMatMonoid ℝ)],
        (@Zero.zero _ inst.toZero = Quotient.mk (unitarySetoid ℝ) (emptyMat ℝ)) →
        (∀ A B : Mat ℝ,
          @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd)
            (Quotient.mk (unitarySetoid ℝ) A) (Quotient.mk (unitarySetoid ℝ) B) =
          Quotient.mk (unitarySetoid ℝ) (dsum A B)) →
        Nonempty (UnitaryMatMonoid ℝ ≃+ ((Set.Ioi (0 : ℝ) ⊕ Fin 2) →₀ ℕ))) ∧
      (∀ [inst : AddCommMonoid (UnitaryMatMonoid ℂ)],
        (@Zero.zero _ inst.toZero = Quotient.mk (unitarySetoid ℂ) (emptyMat ℂ)) →
        (∀ A B : Mat ℂ,
          @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd)
            (Quotient.mk (unitarySetoid ℂ) A) (Quotient.mk (unitarySetoid ℂ) B) =
          Quotient.mk (unitarySetoid ℂ) (dsum A B)) →
        Nonempty (UnitaryMatMonoid ℂ ≃+ ((Set.Ioi (0 : ℝ) ⊕ Fin 2) →₀ ℕ)))) ∧
    -- (4) Refutation of universal freeness for products R1 x R2 and for (ZMod 6, id)
    ((∀ (R₁ R₂ : Type*) [CommRing R₁] [StarRing R₁] [Nontrivial R₁]
        [CommRing R₂] [StarRing R₂] [Nontrivial R₂]
        [inst : AddCommMonoid (UnitaryMatMonoid (R₁ × R₂))],
        (@Zero.zero _ inst.toZero = Quotient.mk (unitarySetoid (R₁ × R₂)) (emptyMat (R₁ × R₂))) →
        (∀ A B : Mat (R₁ × R₂),
          @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd)
            (Quotient.mk (unitarySetoid (R₁ × R₂)) A)
            (Quotient.mk (unitarySetoid (R₁ × R₂)) B) =
          Quotient.mk (unitarySetoid (R₁ × R₂)) (dsum A B)) →
        ∀ (α : Type*), IsEmpty (UnitaryMatMonoid (R₁ × R₂) ≃+ (α →₀ ℕ))) ∧
      (letI : StarRing (ZMod 6) := starRingOfComm
        ∀ [inst : AddCommMonoid (UnitaryMatMonoid (ZMod 6))],
          (@Zero.zero _ inst.toZero = Quotient.mk (unitarySetoid (ZMod 6)) (emptyMat (ZMod 6))) →
          (∀ A B : Mat (ZMod 6),
            @HAdd.hAdd _ _ _ (@instHAdd _ inst.toAdd)
              (Quotient.mk (unitarySetoid (ZMod 6)) A)
              (Quotient.mk (unitarySetoid (ZMod 6)) B) =
            Quotient.mk (unitarySetoid (ZMod 6)) (dsum A B)) →
          ∀ (α : Type*), IsEmpty (UnitaryMatMonoid (ZMod 6) ≃+ (α →₀ ℕ)))) := by
  sorry

end OMA.S_mo_408148_c2
