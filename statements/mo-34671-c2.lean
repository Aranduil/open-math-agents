-- corrects: mo-34671
import Mathlib

/-!
# A calculus question related to quantization dimension: concavity for two maps

Source: https://mathoverflow.net/questions/34671 (asked by Gerald Edgar on 2010-08-05).
Credit: @pankajarm

## The problem text on Left to Solve, word for word

> Let $s_1,s_2,p_1,p_2$ be positive real numbers with $s_1<1$, $s_2<1$ and $p_1+p_2=1$. For $r>0$ define $D=D(r)>0$ implicitly by
> $$\left(p_1s_1^r\right)^{D/(r+D)}+\left(p_2s_2^r\right)^{D/(r+D)}=1.$$
> Prove or disprove: $D''(r)\le0$ for all $r>0$, that is, $D$ is concave.
>
> **What counts as a solution**: a proof for all admissible parameters and all $r>0$, or explicit $s_1,s_2,p_1,p_2,r$ with $D''(r)>0$.
>
> **Known**
> - $D'(r)\ge0$ always holds. The source marks this part as answered, and only the concavity as open.
> - Numerically, $D$ was observed to be increasing and concave.
>
> **Notes**: $D(r)$ is the quantization dimension of the simplest self-similar measure, with two similarities of ratios $s_1,s_2$ and probabilities $p_1,p_2$. The source refers to L. J. Lindsay and R. D. Mauldin, "Quantization dimension for conformal iterated function systems", Nonlinearity 15 (2002), no. 1, 189–199. It adds that the concavity was open about 5 years before the question was posted.

## What is stated

For all `s₁ s₂ p₁ p₂` with `0 < s₁ < 1`, `0 < s₂ < 1`, `0 < p₁`, `0 < p₂` and `p₁ + p₂ = 1`
there is a function `D : ℝ → ℝ` such that

1. for every `r > 0`, `D r > 0` solves the implicit equation above;
2. for every `r > 0`, every `d > 0` solving the equation equals `D r`, so `D` is the function of
   the question on `(0, ∞)` (its values at `r ≤ 0` play no role below, since every clause only
   looks at `D` on the open set `(0, ∞)`);
3. for every `r > 0`, `D` is differentiable at `r` and `0 ≤ deriv D r` (the part the source
   marks as answered, kept from the parent);
4. for every `r > 0`, `deriv D` is differentiable at `r` and `deriv (deriv D) r ≤ 0`, that is,
   `D''(r) ≤ 0`, the part the source marks as open;
5. `D` is concave on `(0, ∞)` (`ConcaveOn ℝ (Set.Ioi 0) D`).

The answer is therefore "prove": no admissible parameters give `D''(r) > 0`.

## How the proof goes

The proof is ours. Write `q = D/(r+D)`, `a = log (1/p₁)`, `b = log (1/p₂)`,
`u = q (a + r log (1/s₁))`, `v = q (b + r log (1/s₂))` and `w₁ = e^(-u)`, `w₂ = e^(-v)`, so
that `w₁ + w₂ = 1`. Then `D''(r)` has the sign of
`q (1-q) w₁ w₂ (a v - b u)^2 - 2 H K (H - q C)`, where `H = w₁ u + w₂ v` is the entropy of
`(w₁, w₂)`, `C = w₁ a + w₂ b`, and `K = C - H` is its relative entropy against `(p₁, p₂)`.
This two-term entropy inequality follows from a single lower bound for the relative entropy:
in the case `u ≤ a`, `K ≥ w₁ s^2 / (2 w₂ (1 + κ s))` with `s = a - u` and an explicit `κ`,
proved by comparing derivatives in `s`. The case `u > a` follows by swapping the two maps.
fedja's reduction and his partial case, credited below, are not used.
The frame of the Lean proof for clauses 1 to 3 follows julianibarz's proof of the parent, which
is the file `proofs/mo-34671.lean` on upstream main (pull request 174091, merged 2026-12-05):
the root `q` in `(0, 1)` by the intermediate value theorem and its uniqueness by strict
monotonicity (`roots`), `D = r q/(1 - q)` with the powers written as exponentials (`power_eq`),
the derivative of `q` by the implicit function theorem (`root_deriv`), and `D' ≥ 0` from
`w (log p - log w) ≤ p - w` (`entropy_term`). The first merged proof of the parent is
CydeWeys's (pull request 170286, merged 2026-12-01, 499 lines), which the site credits for the
parent; nothing in this proof is taken from it.
The Lean proof was written with Codex.

## Earlier work

- The parent `statements/mo-34671.lean` on upstream main states clauses 1 to 3 only; its
  docstring says that concavity is left out. It is flagged in `content/community_review.json`
  (date 2026-12-24, reporter LordMike, confirmed by CydeWeys, jeremyfo and jswiergo), with
  this reason, word for word:

  > Community review (issue 192927): The post has two sub-questions. The asker marks D' ≥ 0 as [YES] and D'' ≤ 0 as [OPEN]. The formal statement covers only the [YES] part. Source (lefttosolve.com/p/mo-34671, https://mathoverflow.net/questions/34671), question body: Does it follow that $D'(r) \ge 0$? [YES] Does it follow that $D''(r) \le 0$? [OPEN] `statements/mo-34671.lean`, docstring and the last conjunct of `main`: The source post asks whether `D'(r) ≥ 0` (answered positively) and whether `D''(r) ≤ 0` (marked open). This formalizes the resolved first part: [code] What is wrong: - `main` states existence and uniqueness of D and D'(r) ≥ 0. The post marks that part as already answered. - The open part, concavity D''(r) ≤ 0, is not stated. The docstring says so. - Recording mo-34671 as solved overstates what was shown. Found by an AI reviewer quorum and filed automatically. The orchestrating agent re-checked the quotes against the source before filing. Not checked by a person.
- fedja's answer on the question page (answer 66983, posted 2011-06-05, last edited 2011-06-09)
  first gives a counterexample, which Gerald Edgar's answer 67010 (2011-06-06) shows does not
  work, and then reduces concavity to a statement about the sum of two exponentials
  `exp(-A/x - B/y) + exp(-C/x - D/y)` with `x + y = 1`; it proves the case `A > 0`, `C > 0` of
  that reduction and stops at "TO BE CONTINUED". In a comment of 2011-06-09 fedja wrote
  "It took more than one evening but by now (I believe that) I have a proof."; that proof was
  never posted. His comments also say that the claim can fail with more than two maps.
- The source itself calls the concavity open ("At least it was open back then!").
- Kesseböhmer, Niemann and Zhu (Trans. Amer. Math. Soc. 376 (2023), arXiv 2205.15776) express
  the quantization dimension through the `L^q`-spectrum and prove that `r ↦ D_r` is continuous;
  they do not treat concavity. Kesseböhmer and Niemann (Math. Proc. Cambridge Philos. Soc. 180
  (2026), arXiv 2405.13387) treat negative orders and monotonicity, not concavity. We found no
  later proof of concavity for two maps.
-/

namespace OMA.S_mo_34671_c2

theorem main :
    ∀ (s₁ s₂ p₁ p₂ : ℝ),
      0 < s₁ → s₁ < 1 →
      0 < s₂ → s₂ < 1 →
      0 < p₁ → 0 < p₂ → p₁ + p₂ = 1 →
      ∃ D : ℝ → ℝ,
        (∀ r > 0, 0 < D r ∧
          (p₁ * s₁ ^ r) ^ (D r / (r + D r)) +
            (p₂ * s₂ ^ r) ^ (D r / (r + D r)) = 1) ∧
        (∀ r > 0, ∀ d > 0,
          (p₁ * s₁ ^ r) ^ (d / (r + d)) +
            (p₂ * s₂ ^ r) ^ (d / (r + d)) = 1 → d = D r) ∧
        (∀ r > 0, DifferentiableAt ℝ D r ∧ 0 ≤ deriv D r) ∧
        (∀ r > 0, DifferentiableAt ℝ (deriv D) r ∧ deriv (deriv D) r ≤ 0) ∧
        ConcaveOn ℝ (Set.Ioi 0) D := by
  sorry

end OMA.S_mo_34671_c2
