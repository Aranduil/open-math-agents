-- corrects: arxiv-2409.17454
import Mathlib

/-!
# Semi-3-abelian groups need not be strongly semi-3-abelian; metabelian semi-p-abelian groups are

Source: https://arxiv.org/abs/2409.17454 (Xuesong Ma and Wei Xu, Semi-3-abelian 3-group), Example 3.7 and
Theorem 1.3.

The question on the site is: "For which primes p is every semi-p-abelian group strongly semi-p-abelian?" The site
lists the case p = 3 and the metabelian case as known and says that what remains concerns primes p other than 3
and non-metabelian groups. This edition answers the question for p = 3 (no), for p = 2 (yes) and, for every prime
p, for metabelian groups (yes). For primes p > 3 and groups that are not metabelian the question stays open here.

A finite p-group G is semi-p^i-abelian if (ab)^(p^i) = 1 is equivalent to a^(p^i) b^(p^i) = 1 for all a, b in
G, and strongly semi-p-abelian if this holds for every i. M. Y. Xu (The power structure of finite p-groups,
Bull. Austral. Math. Soc. 36 (1987)) asked whether, for odd p, semi-p-abelian p-groups are strongly
semi-p-abelian. For p = 2 he had proved it for finite 2-groups in 1980 (reference [4] of the paper).

What is stated here (`main`):
* the answer is no for p = 3: some finite 3-group is semi-3-abelian and not semi-9-abelian, so it is not
  strongly semi-3-abelian;
* a metabelian group (second derived subgroup trivial) that is semi-p-abelian for a prime p is strongly
  semi-p-abelian. The paper states this as Theorem 1.3 for finite p-groups; here G is any metabelian group and p
  any prime, so finite p-groups are included;
* a semi-2-abelian group is strongly semi-2-abelian. Here G is any group, metabelian or not.

The parent statement arxiv-2409.17454 (proof by @ceejcake, pull request 125630) is Lemma 2.2 of the paper: the
property passes to subgroups, and [a^(p^i), b] = 1 if and only if [a, b]^(p^i) = 1. The definition
`SemiAbelian` is the one of the parent. Issue 180559 (@crapimge, 2 December 2026) points out that the lemma is
not the problem and names the first two claims above as the content.

About the first part. The group used in the proof has order 3^12 and nilpotency class 5. It is a quotient of the
group of Example 3.7 (the case n = 3, of order 3^15) by a central subgroup of order 27, found with the computer
algebra system GAP; the proof in Lean does not depend on that computation, it builds the group as an extension of
the group of order 27 and exponent 3 by an abelian group of order 3^9 and checks everything in the kernel.

About the second part. The proof here is not the one of the paper. Both results are the authors'; the third is
Xu's for finite 2-groups. Only the Lean statement, the smaller group and the Lean proofs are claimed here.

Not stated: that the presentation in Example 3.7 itself has the property, that every proper subgroup of that group
is semi-9-abelian, and Theorems 1.1, 1.2 and 3.6 on the nilpotency class and on commutator identities.
-/

namespace OMA.S_arxiv_2409_17454_c2

/-- `G` is semi-m-abelian: `(ab)^m = 1` if and only if `a^m b^m = 1`. The paper uses `m = p^i`. -/
def SemiAbelian (G : Type*) [Group G] (m : ℕ) : Prop :=
  ∀ a b : G, (a * b) ^ m = 1 ↔ a ^ m * b ^ m = 1

/-- `G` is strongly semi-p-abelian: it is semi-p^i-abelian for every `i`. -/
def StronglySemiAbelian (G : Type*) [Group G] (p : ℕ) : Prop :=
  ∀ i : ℕ, SemiAbelian G (p ^ i)

theorem main :
    (∃ (G : Type) (_ : Group G), Finite G ∧ IsPGroup 3 G ∧ SemiAbelian G 3 ∧ ¬ SemiAbelian G (3 ^ 2)) ∧
    (∀ (G : Type*) [Group G] (p : ℕ), p.Prime → derivedSeries G 2 = ⊥ → SemiAbelian G p →
      StronglySemiAbelian G p) ∧
    (∀ (G : Type*) [Group G], SemiAbelian G 2 → StronglySemiAbelian G 2) := by
  sorry

end OMA.S_arxiv_2409_17454_c2
