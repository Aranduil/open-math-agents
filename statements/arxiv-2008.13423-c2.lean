-- corrects: arxiv-2008.13423
import Mathlib

/-!
# The normalizer chain in the Sylow 2-subgroup of Sym(2 ^ n)

Source: Riccardo Aragona, Roberto Civino, Norberto Gavioli and Carlo Maria Scoppola, *A chain of
normalizers in the Sylow 2-subgroups of the symmetric group on 2^n letters*, arXiv:2008.13423,
https://arxiv.org/abs/2008.13423, Definition 3.1 and Conjecture 1.

`Sigma_n` is the Sylow 2-subgroup of `Sym(2 ^ n)` that keeps a chain of partitions into blocks of sizes
`2 ^ n, ..., 2, 1`, and `T_n` is the regular elementary abelian subgroup of `Sigma_n` whose elements act
as translations. The normalizer chain is `N_0 = N_Sigma(T_n)`, which is a Sylow 2-subgroup of
`AGL(n, 2)`, and `N_k = N_Sym(N_(k - 1))` for `k >= 1`.

Conjecture 1: for `n >= k + 2 >= 3` the number `log_2 |N_k : N_(k - 1)|` does not depend on `n` and
equals `b_1 + ... + b_(k + 2)`, where `b_j` is the number of partitions of `j` into at least two
distinct parts. The paper proves this for `k <= 4`. `main` is the conjecture for all `k`.

How the terms are read. The `2 ^ n` letters are the binary words of length `n`, the first letter being
the leading binary digit. The blocks of the `m`-th partition are the words with the same first `m`
letters, so `Sigma_n` consists of the permutations for which two words agree in the first `m` letters
exactly when their images do, for every `m`. The generator `t_i` of `T_n` in the paper changes letter
`n + 1 - i` of every word, so `T_n` is the group of translations of `(ZMod 2) ^ n`.

Earlier work: the conjecture is a theorem of the same authors, *Rigid commutators and a normalizer
chain*, arXiv:2009.11149 (September 2020), Corollary 18. The proof here uses their description of the
terms of the chain. Only the Lean proof is claimed. The flagged parent (rtflynn) is Lemma 4.1 of the
source, a general fact on normalizers in semidirect products; CydeWeys pointed out in review issue
267034 (12 December 2026) that this is not the conjecture.

Credit: @pankajarm
-/

namespace OMA.S_arxiv_2008_13423_c2

open Finset

/-- The letters on which the groups act: binary words of length `n`. -/
abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- The words `x` and `y` agree in their first `m` letters. -/
def Agree {n : ℕ} (m : ℕ) (x y : Word n) : Prop := ∀ i : Fin n, i.val < m → x i = y i

/-- `Sigma_n`: the permutations that keep the partitions by the first `m` letters, for all `m`. -/
def sylow (n : ℕ) : Subgroup (Equiv.Perm (Word n)) where
  carrier := {e | ∀ m x y, Agree m (e x) (e y) ↔ Agree m x y}
  one_mem' := fun _ _ _ => Iff.rfl
  mul_mem' := fun {a b} ha hb m x y => (ha m (b x) (b y)).trans (hb m x y)
  inv_mem' := by
    intro e he m x y
    have := he m (e⁻¹ x) (e⁻¹ y)
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel] at this
    exact this.symm

/-- `T_n`: the translations. -/
def translations (n : ℕ) : Subgroup (Equiv.Perm (Word n)) where
  carrier := {e | ∃ a : Word n, ∀ x, e x = x + a}
  one_mem' := ⟨0, fun x => (add_zero x).symm⟩
  mul_mem' := by
    rintro e f ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨b + a, fun x => by rw [Equiv.Perm.mul_apply, ha, hb, add_assoc]⟩
  inv_mem' := by
    rintro e ⟨a, ha⟩
    exact ⟨-a, fun x => by rw [Equiv.Perm.inv_eq_iff_eq, ha, neg_add_cancel_right]⟩

/-- The normalizer chain of `T_n` (Definition 3.1 of the source). -/
def chain (n : ℕ) : ℕ → Subgroup (Equiv.Perm (Word n))
  | 0 => Subgroup.normalizer (translations n : Set (Equiv.Perm (Word n))) ⊓ sylow n
  | k + 1 => Subgroup.normalizer (chain n k : Set (Equiv.Perm (Word n)))

/-- The number of partitions of `j` into at least two distinct parts. -/
def b (j : ℕ) : ℕ := ((Nat.Partition.distincts j).filter fun p => 2 ≤ p.parts.card).card

theorem main : ∀ n k : ℕ, 1 ≤ k → k + 2 ≤ n →
    chain n (k - 1) ≤ chain n k ∧
    (chain n (k - 1)).relIndex (chain n k) = 2 ^ ∑ j ∈ Icc 1 (k + 2), b j := by
  sorry

end OMA.S_arxiv_2008_13423_c2
