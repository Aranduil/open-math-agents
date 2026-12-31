-- corrects: arxiv-2301.06347
import Mathlib

/-!
# The normalizer chain in the Sylow p-subgroup of Sym(p ^ n) and the idealizer chain, p odd

Source: Riccardo Aragona, Roberto Civino and Norberto Gavioli, *A modular idealizer chain and
unrefinability of partitions with repeated parts*, arXiv:2301.06347, https://arxiv.org/abs/2301.06347.
Abstract: "we conjecture that the idealizer chain grows as the normalizer chain in the symmetric group".
Section 1.1: "We conjecture that Theorem 2.15 is the p-analog of the chain of normalizers in Sym(p^n),
where m = p is odd."

`main` says for every odd prime `p` and `1 <= i <= n - 1` that in both chains the `(i - 1)`-th term lies in
the `i`-th and has the index `p ^ (t_1 + ... + t_(i + 1))` in it, where `t_j` is the number of partitions of
`j` into at least two parts, each part repeated at most `p - 1` times. So the two chains grow in the same
way.

The normalizer chain, formula (1) of the source. The `p ^ n` letters are the words of length `n` over
`ZMod p`. `Sigma` is the `n`-fold iterated wreath product of the group of order `p`: the permutations `e` for
which the `i`-th letter of `e x` is the `i`-th letter of `x` plus a value that depends only on the letters
of `x` before the `i`-th. It has order `p ^ (1 + p + ... + p ^ (n - 1))`, the order of a Sylow p-subgroup of
`Sym(p ^ n)`. `T` is the group of translations, `N_0 = N_Sigma(T)` and `N_i = N_Sigma(N_(i - 1))`. The
normalizers are taken in `Sigma`, as in formula (1); for odd `p` the normalizer in the whole symmetric group
also contains scalings of the letters, of order prime to `p`.

The idealizer chain, Sections 2.2 and 2.3 of the source for `m = p`. The Lie ring `L` is the free `ZMod p`
module on the elements `x^A d_k`, where `d_k` is the partial derivative by `x_k` and `x^A` is a monomial in
the variables before `x_k` with all exponents at most `p - 1`. Its bracket is
`[x^A d_k, x^B d_j] = d_j(x^A) x^B d_k - x^A d_k(x^B) d_j`, formula (3), where monomials with an exponent `p`
or more are zero. The chain starts with the idealizer in `L` of the span of `d_1, ..., d_n`, and each further
term is the idealizer in `L` of the term before (Definition 2.7).

Earlier work: the growth of the idealizer chain is Theorem 2.15 of the source, by Aragona, Civino and
Gavioli. The growth of the normalizer chain, and with it the conjecture, is a theorem of Riccardo Aragona,
Norberto Gavioli and Giuseppe Nozzi, *Normality conditions in the Sylow p-subgroup of Sym(p^n) and its
associated Lie algebra*, arXiv:2504.05256 (April 2025), Theorem 6.8. Only the Lean proof is claimed. The
flagged parent (leyanpan) is Proposition 4.2 of the source, on refinements of partitions; Orpheon pointed out
in review issue 182786 (2 December 2026) that this is a result of the paper. The case `p = 2` has other
indices and is due to Aragona, Civino, Gavioli and Scoppola, arXiv:2009.11149; our edition
arxiv-2008.13423-c2 is about it.

Credit: @pankajarm
-/

namespace OMA.S_arxiv_2301_06347_c2

open Finset

/-- The letters on which the groups act: words of length `n` over `ZMod p`. -/
abbrev Word (p n : ℕ) := Fin n → ZMod p

/-- `Sigma`: the `i`-th letter is changed by adding a function of the letters before it. -/
def sylow (p n : ℕ) : Subgroup (Equiv.Perm (Word p n)) where
  carrier := {e | ∀ (i : Fin n) (x y : Word p n), (∀ j < i, x j = y j) → e x i - x i = e y i - y i}
  one_mem' := fun i x y _ => by simp
  mul_mem' := by
    intro a b ha hb i x y h
    have h1 : ∀ j < i, b x j = b y j := fun j hj => by
      have := hb j x y fun k hk => h k (hk.trans hj)
      rwa [h j hj, sub_left_inj] at this
    have h2 := ha i (b x) (b y) h1
    have h3 := hb i x y h
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← sub_add_sub_cancel _ (b x i), h2, h3,
      sub_add_sub_cancel]
  inv_mem' := by
    intro e he i x y h
    have h1 : ∀ m : ℕ, ∀ j : Fin n, j.val < m → j < i → e⁻¹ x j = e⁻¹ y j := by
      intro m
      induction m with
      | zero => exact fun j hj => absurd hj (Nat.not_lt_zero _)
      | succ m ih =>
        intro j hj hji
        have h2 := he j (e⁻¹ x) (e⁻¹ y) fun k hk =>
          ih k (lt_of_lt_of_le hk (Nat.lt_succ_iff.1 hj)) (hk.trans hji)
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
          Equiv.Perm.one_apply, h j hji] at h2
        exact sub_right_injective h2
    have h2 := he i (e⁻¹ x) (e⁻¹ y) fun j hj => h1 _ j (Nat.lt_succ_self _) hj
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply,
      Equiv.Perm.one_apply] at h2
    rw [← neg_sub, h2, neg_sub]

/-- `T`: the translations. -/
def translations (p n : ℕ) : Subgroup (Equiv.Perm (Word p n)) where
  carrier := {e | ∃ a : Word p n, ∀ x, e x = x + a}
  one_mem' := ⟨0, fun x => (add_zero x).symm⟩
  mul_mem' := by
    rintro e f ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b + a, fun x => by rw [Equiv.Perm.mul_apply, ha, hb, add_assoc]⟩
  inv_mem' := by
    rintro e ⟨a, ha⟩
    exact ⟨-a, fun x => by rw [Equiv.Perm.inv_eq_iff_eq, ha, neg_add_cancel_right]⟩

/-- The chain of normalizers of `T` in `Sigma`, formula (1) of the source. -/
def chain (p n : ℕ) : ℕ → Subgroup (Equiv.Perm (Word p n))
  | 0 => Subgroup.normalizer (translations p n : Set (Equiv.Perm (Word p n))) ⊓ sylow p n
  | k + 1 => Subgroup.normalizer (chain p n k : Set (Equiv.Perm (Word p n))) ⊓ sylow p n

/-- The basis of the Lie ring `L`: the pair `(A, k)` stands for `x^A d_k`, with only variables before
`x_k` in `x^A` and all exponents at most `p - 1`. -/
abbrev LieBasis (p n : ℕ) := {b : (Fin n → Fin p) × Fin n // ∀ j, (b.1 j).val ≠ 0 → j < b.2}

/-- The Lie ring `L`, as a module: the coefficients with respect to the basis. -/
abbrev LieMod (p n : ℕ) := LieBasis p n → ZMod p

/-- The coefficient of `x^C` in `d_j(x^A) x^B`. The product is `A j` times the monomial with exponents
`A - (one at j) + B`, and it is zero when one of these exponents is `p` or more. -/
def derivCoeff {p n : ℕ} (j : Fin n) (A B C : Fin n → Fin p) : ZMod p :=
  if ∀ i, (C i).val = ((A i).val - if i = j then 1 else 0) + (B i).val then ((A j).val : ZMod p) else 0

/-- The coefficient of the basis element `c` in the bracket of the basis elements `a` and `b`, formula (3)
of the source: `[x^A d_k, x^B d_j] = d_j(x^A) x^B d_k - x^A d_k(x^B) d_j`. -/
def structCoeff {p n : ℕ} (a b c : LieBasis p n) : ZMod p :=
  (if c.1.2 = a.1.2 then derivCoeff b.1.2 a.1.1 b.1.1 c.1.1 else 0) -
    if c.1.2 = b.1.2 then derivCoeff a.1.2 b.1.1 a.1.1 c.1.1 else 0

/-- The bracket of `L`, by bilinearity. -/
def bracket {p n : ℕ} (f g : LieMod p n) : LieMod p n :=
  fun c => ∑ a, ∑ b, f a * g b * structCoeff a b c

/-- The span of `d_1, ..., d_n`. -/
def lieT (p n : ℕ) : Submodule (ZMod p) (LieMod p n) where
  carrier := {f | ∀ b : LieBasis p n, (∃ j, (b.1.1 j).val ≠ 0) → f b = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} hf hg b h => by rw [Pi.add_apply, hf b h, hg b h, add_zero]
  smul_mem' := fun c f hf b h => by rw [Pi.smul_apply, hf b h, smul_zero]

/-- The idealizer of `H` in `L`. -/
def idealizer {p n : ℕ} (H : Submodule (ZMod p) (LieMod p n)) : Submodule (ZMod p) (LieMod p n) where
  carrier := {z | ∀ h ∈ H, bracket z h ∈ H}
  zero_mem' := by
    intro h _
    have : bracket 0 h = 0 := by ext c; simp [bracket]
    rw [this]; exact H.zero_mem
  add_mem' := by
    intro y z hy hz h hh
    have : bracket (y + z) h = bracket y h + bracket z h := by
      ext c; simp [bracket, add_mul, sum_add_distrib]
    rw [this]; exact H.add_mem (hy h hh) (hz h hh)
  smul_mem' := by
    intro r z hz h hh
    have : bracket (r • z) h = r • bracket z h := by
      ext c; simp [bracket, mul_sum, mul_assoc]
    rw [this]; exact H.smul_mem r (hz h hh)

/-- The chain of idealizers (Definition 2.7 of the source). -/
def lieChain (p n : ℕ) : ℕ → Submodule (ZMod p) (LieMod p n)
  | 0 => idealizer (lieT p n)
  | k + 1 => idealizer (lieChain p n k)

/-- The number of partitions of `j` into at least two parts, each repeated at most `p - 1` times. -/
def t (p j : ℕ) : ℕ :=
  (univ.filter fun q : Nat.Partition j => 2 ≤ q.parts.card ∧ ∀ a ∈ q.parts, q.parts.count a ≤ p - 1).card

theorem main : ∀ p n i : ℕ, p.Prime → p ≠ 2 → 1 ≤ i → i ≤ n - 1 →
    (chain p n (i - 1) ≤ chain p n i ∧
      (chain p n (i - 1)).relIndex (chain p n i) = p ^ ∑ j ∈ Icc 1 (i + 1), t p j) ∧
    (lieChain p n (i - 1) ≤ lieChain p n i ∧
      (lieChain p n (i - 1)).toAddSubgroup.relIndex (lieChain p n i).toAddSubgroup =
        p ^ ∑ j ∈ Icc 1 (i + 1), t p j) := by
  sorry

end OMA.S_arxiv_2301_06347_c2
