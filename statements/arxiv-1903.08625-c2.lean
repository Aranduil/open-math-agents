-- corrects: arxiv-1903.08625
import Mathlib

/-!
# Quasi-Solovay reducibility is exactly Hölder continuity

Source: https://arxiv.org/abs/1903.08625
Credit: corrected version by @pankajarm (former edition by @unbowedgod).

Masahiro Kumabe, Kenshi Miyabe, Yuki Mizusawa and Toshio Suzuki, Solovay reduction and
continuity (arXiv 2019); journal version: Solovay reducibility and continuity, Journal of Logic
and Analysis 12:2 (2020), https://doi.org/10.4115/jla.2020.12.2 . The question of the paper and
of the site: is there a reducibility on left-c.e. reals that corresponds to Hölder continuity,
the way Solovay reducibility corresponds to Lipschitz continuity? The paper answers yes with
quasi-Solovay reducibility (Definition 6(2) of the preprint).

Part 1 is Theorem 4.6 of the journal version: for left-c.e. reals `α, β`, `α ≤qS β` holds if and
only if there is a function `g : (-∞, β) → (-∞, α)` that is partially computable, nondecreasing,
has `g(x) → α` as `x → β` from the left, and is Hölder continuous with an order `ξ` with
`0 < ξ < 1`. Part 2 is the preprint's Theorem 2, with domain `[0, β)`, values in `[0, α)` and
order at most `1`, under the hypotheses `0 < α` and `0 < β`. The preprint's Theorem 2 fails
without them, and the journal version corrects it: for `α ≤ 0` no function into `[0, α)` can tend
to `α`, while for example `0 ≤qS 1` holds; for `β = 0` the domain is empty and the right side
holds trivially, while `α ≤qS 0` fails for a left-c.e. `α` that is not computable.

The definitions of rational codes, left-c.e. reals and quasi-Solovay reducibility are the
former edition's, unchanged. The paper calls a partial function `g` partially computable when an
oracle Turing machine turns every name of a point `x` of the domain (a sequence of rationals
converging fast to `x`) into a name of `g x` (Definition 4 of the preprint, 2.2 of the journal).
This file states computability on a set `D` instead by the rational-interval characterization
(Weihrauch, Computable Analysis, Chapter 6): a computable list of quadruples of rational codes
`(a, b, c, e)`, each of which is sound (for every `t ∈ D` with `a < t < b` one has
`c < g t < e`), such that every `t ∈ D` and every `ε > 0` have an entry with `a < t < b` and
`e - c < ε`. The list is a total computable map from `ℕ` to options, so an empty list is allowed.
The equivalence of the two definitions is standard but is not proved in this file. The Hölder
condition is written with `≤`; the paper's strict form fails for equal points.

What changed: the former edition states only Lemma 2(1), that quasi-Solovay reducibility is a
preorder (reflexive and transitive); that part is proved in the merged parent, and it was
flagged because the paper's answer is not stated. This edition states the answer.

Earlier work: the theorem and its proof idea are the paper's; only the Lean proof is new. The
upstream pull requests on this id (unbowedgod, merged; faddat, merged; xor2k, kaceymon and
batches) and review issue 197137 concern Lemma 2(1) only.
-/

namespace OMA.S_arxiv_1903_08625_c2

open Filter Topology

abbrev RationalCode := ℤ × ℕ

noncomputable def value (q : RationalCode) : ℝ := (q.1 : ℝ) / ((q.2 : ℝ) + 1)

def LeftCE (x : ℝ) : Prop :=
  ∃ f : RationalCode → Part ℕ, Partrec f ∧
    ∀ q, (f q).Dom ↔ value q < x

def QuasiSolovay (x y : ℝ) : Prop :=
  ∃ (d k : ℕ) (f : RationalCode → Part RationalCode),
    0 < d ∧ 0 < k ∧ Partrec f ∧ ∀ q, value q < y →
      ∃ r ∈ f q, value r < x ∧ (x - value r) ^ k < (d : ℝ) * (y - value q)

/-- `g` is computable on `D` in the sense of Weihrauch, by the rational-interval
characterization: a computable list of sound entries `(a, b, c, e)` (inputs in `(a, b)` have
values in `(c, e)`) that pins down every value on `D` to any precision. -/
def ComputableOn (g : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∃ F : ℕ → Option ((RationalCode × RationalCode) × (RationalCode × RationalCode)),
    Computable F ∧
    (∀ n a b c e, F n = some ((a, b), (c, e)) → ∀ t ∈ D, value a < t → t < value b →
      value c < g t ∧ g t < value e) ∧
    (∀ t ∈ D, ∀ ε > 0, ∃ n a b c e, F n = some ((a, b), (c, e)) ∧
      value a < t ∧ t < value b ∧ value e - value c < ε)

/-- `g` is Hölder continuous on `D` with some order strictly between `0` and `1`. -/
def HolderOn (g : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∃ H ξ : ℝ, 0 < H ∧ 0 < ξ ∧ ξ < 1 ∧ ∀ s ∈ D, ∀ t ∈ D, |g s - g t| ≤ H * |s - t| ^ ξ

/-- `g` is Hölder continuous on `D` with some positive order at most `1`. -/
def HolderLeOn (g : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∃ H ξ : ℝ, 0 < H ∧ 0 < ξ ∧ ξ ≤ 1 ∧ ∀ s ∈ D, ∀ t ∈ D, |g s - g t| ≤ H * |s - t| ^ ξ

theorem main :
    ∀ α β : ℝ, LeftCE α → LeftCE β →
      (QuasiSolovay α β ↔
        ∃ g : ℝ → ℝ, (∀ t < β, g t < α) ∧
          MonotoneOn g (Set.Iio β) ∧
          ComputableOn g (Set.Iio β) ∧
          Tendsto g (𝓝[Set.Iio β] β) (𝓝 α) ∧
          HolderOn g (Set.Iio β)) ∧
      (0 < α → 0 < β →
        (QuasiSolovay α β ↔
          ∃ g : ℝ → ℝ, (∀ t ∈ Set.Ico 0 β, g t ∈ Set.Ico 0 α) ∧
            MonotoneOn g (Set.Ico 0 β) ∧
            ComputableOn g (Set.Ico 0 β) ∧
            Tendsto g (𝓝[Set.Ico 0 β] β) (𝓝 α) ∧
            HolderLeOn g (Set.Ico 0 β))) := by
  sorry

end OMA.S_arxiv_1903_08625_c2
