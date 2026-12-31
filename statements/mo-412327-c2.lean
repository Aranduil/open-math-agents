-- corrects: mo-412327
import Mathlib

/-!
# Predictive power of sequential quantum measurements

Source: https://mathoverflow.net/questions/412327 (Mehmet Coen, 22 December 2021)

The site's problem text, quoted:

> Setting (finite-dimensional quantum probability on $V\cong\mathbb C^n$): a state is a positive
> semidefinite matrix $S$ with $\operatorname{tr}S=1$; an observable is a self-adjoint matrix. For an
> observable $X$ and eigenvalue $\lambda$, let $P^X_\lambda$ be the orthogonal projection onto the
> eigenspace $E_{X,\lambda}$.
> - Born's rule: $\Pr(X=\lambda)=\operatorname{tr}(P^X_\lambda S)$.
> - Conditional rule: $\Pr(Y=\lambda'\mid X=\lambda)=\operatorname{tr}(P^X_\lambda P^Y_{\lambda'}P^X_\lambda S)/\operatorname{tr}(P^X_\lambda S)$.
>
> Questions:
> 1. Suppose all $\Pr(X=\lambda)$ and all conditional probabilities $\Pr(Y=\lambda'\mid X=\lambda)$
>    are known, but $S$ is not. Do they determine the unconditional distribution
>    $\Pr(Y=\lambda')=\operatorname{tr}(P^Y_{\lambda'}S)$?
> 2. If so, do they also determine the reverse conditionals
>    $\Pr(X=\lambda\mid Y=\lambda')=\operatorname{tr}(P^Y_{\lambda'}P^X_\lambda P^Y_{\lambda'}S)/\operatorname{tr}(P^Y_{\lambda'}S)$?
> 3. (Open-ended) Is there a formulation of non-commutative (conditional) probability that
>    abstracts away the linear algebra, with the possible values built into the notion of
>    observable? Exactly how is it more restrictive than "for each outcome $\lambda$ of $X$, any
>    conditional distribution for $Y$ may be chosen", and can that restriction be stated without
>    linear algebra?
> 4. Why is $\operatorname{tr}(P^X_\lambda P^Y_{\lambda'}P^X_\lambda S)/\operatorname{tr}(P^X_\lambda S)$
>    the right definition of the conditional probability rather than
>    $\operatorname{tr}(P^Y_{\lambda'}P^X_\lambda S)/\operatorname{tr}(P^X_\lambda S)$ (they agree
>    in the commutative case)? What property distinguishes them?
>
> **Notes**: when all matrices are diagonal this is classical probability on $n$ points and both
> rules reduce to the usual ones.

The merged statement `mo-412327` states only the introductory Born-rule identities (the
projection pieces of `S` add up to `S` and their traces to 1) and none of the questions
(community review issue 199092).

## What is stated

An observable is given here by its spectral family: nonzero self-adjoint projections `P i`,
pairwise orthogonal, adding up to the identity, one for each distinct eigenvalue. Every
observable gives such a family (its eigenprojections), and every such family is the family of
`∑ i, λ i • P i` for any distinct real labels `λ i`; probabilities depend only on the family.
Traces are complex numbers, so that a value that is not real can be seen.

* Question 1: for fixed families `P` (of `X`) and `Q` (of `Y`), the `X` marginal and all
  `Y`-given-`X` conditionals determine the `Y` marginal, among states with every `X`
  probability nonzero (so that every conditional is defined), exactly when every `P i`
  commutes with every `Q j`. In particular the answer is no in general; the second part of
  `main` is an explicit pair of binary observables on `ℂ²` (computational and plus/minus
  bases) and two states with the same `X` marginal and conditionals but different `Y`
  marginals.
* Question 2: when they determine it, they also determine every reverse conditional with a
  nonzero denominator.
* Question 4: for every state the sandwiched rule gives, for each outcome of `X` with nonzero
  probability, real numbers in `[0, 1]` (complex order) adding up to 1, and Born's rule gives
  a probability distribution; the unsandwiched expression `naiveCond` can be a number that is not
  real (second part of `main`), so it is not a probability rule.

## Not stated

Question 3 asks for a reformulation without linear algebra and for an informal description
of a restriction; it has no definite mathematical content to state and is left out.

## Credit and earlier work

* JP McCarthy's answer 412378 (23 December 2021) gives the sandwiched sequential rule and
  says the answer to question 1 is no, with a two-state example; as printed, its matrix `X`
  has two equal nonreal off-diagonal entries and is not self-adjoint, so the example is not
  used. His comment on that answer says that without both projections one can get
  probabilities that are not positive, which the last conjunct makes precise.
  მამუკა ჯიბლაძე's comment on the question (22 December 2021) asks whether the conditional
  probability depends on whether `X` and `Y` commute.
* Review issue 199092 (CydeWeys, 5 December 2026) records that the merged statement omits the
  questions; jswiergo confirmed it, and mradon1337's comment (7 December 2026) proposed the
  example with the computational and plus/minus bases used here.
* The parent: its statement is by bry789123-star (pull request 171152, merged 5 December 2026)
  and its merged proof by faddat (pull request 204280, merged 6 December 2026). Pull request
  198315 (bry789123-star) is still open, pull request 195201 (Interne52105110) was closed
  unmerged, and the batch pull requests 195359 (xor2k) and 197729 (rongou) were merged without
  this file. They treat only the Born-rule identities.
* The commutation criterion with its reflection argument and the nonreal example are written
  for this edition; the commuting case is the standard classical reduction.
-/

namespace OMA.S_mo_412327_c2

open Matrix
open scoped ComplexOrder

/-- `n × n` complex matrices. -/
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- A spectral family: nonzero self-adjoint projections, pairwise orthogonal, adding up to 1. -/
def spectral {n m : ℕ} (P : Fin m → M n) : Prop :=
  (∀ i, P i ≠ 0 ∧ (P i)ᴴ = P i ∧ P i * P i = P i) ∧
  (∀ i j, i ≠ j → P i * P j = 0) ∧ (∑ i, P i) = 1

/-- A state: positive semidefinite with trace one. -/
def state {n : ℕ} (S : M n) : Prop := S.PosSemidef ∧ S.trace = 1

/-- Born's rule: the probability of the outcome with projection `P` in state `S`. -/
def prob {n : ℕ} (P S : M n) : ℂ := (P * S).trace

/-- The sandwiched conditional rule: probability of `Q` after `P`. -/
noncomputable def condProb {n : ℕ} (P Q S : M n) : ℂ := (P * Q * P * S).trace / prob P S

/-- The unsandwiched expression `tr(Q P S) / tr(P S)` of question 4. -/
noncomputable def naiveCond {n : ℕ} (P Q S : M n) : ℂ := (Q * P * S).trace / prob P S

/-- A state in which every outcome of `P` has nonzero probability. -/
def admissible {n m : ℕ} (P : Fin m → M n) (S : M n) : Prop :=
  state S ∧ ∀ i, prob (P i) S ≠ 0

/-- `S` and `T` give the same `X` marginal and the same `Y`-given-`X` conditionals. -/
def agrees {n m k : ℕ} (P : Fin m → M n) (Q : Fin k → M n) (S T : M n) : Prop :=
  (∀ i, prob (P i) S = prob (P i) T) ∧
  (∀ i j, condProb (P i) (Q j) S = condProb (P i) (Q j) T)

/-- The `X` marginal and the conditionals determine the `Y` marginal. -/
def determines {n m k : ℕ} (P : Fin m → M n) (Q : Fin k → M n) : Prop :=
  ∀ S T, admissible P S → admissible P T → agrees P Q S T →
    ∀ j, prob (Q j) S = prob (Q j) T

theorem main :
    (∀ (n m k : ℕ) (P : Fin m → M n) (Q : Fin k → M n), spectral P → spectral Q →
      ((determines P Q ↔ ∀ i j, P i * Q j = Q j * P i) ∧
        (determines P Q → ∀ S T, admissible P S → admissible P T → agrees P Q S T →
          ∀ i j, prob (Q j) S ≠ 0 → condProb (Q j) (P i) S = condProb (Q j) (P i) T) ∧
        (∀ S, state S → (∀ i, 0 ≤ prob (P i) S) ∧ ∑ i, prob (P i) S = 1) ∧
        (∀ S i, state S → prob (P i) S ≠ 0 →
          (∀ j, 0 ≤ condProb (P i) (Q j) S ∧ condProb (P i) (Q j) S ≤ 1) ∧
            ∑ j, condProb (P i) (Q j) S = 1))) ∧
    (∃ P Q : Fin 2 → M 2, spectral P ∧ spectral Q ∧
      (∃ S T : M 2, admissible P S ∧ admissible P T ∧ admissible Q S ∧ admissible Q T ∧
        agrees P Q S T ∧ prob (Q 0) S ≠ prob (Q 0) T) ∧
      (∃ R : M 2, admissible P R ∧ (naiveCond (P 0) (Q 0) R).im ≠ 0)) := by
  sorry

end OMA.S_mo_412327_c2
