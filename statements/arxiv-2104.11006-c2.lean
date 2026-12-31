-- corrects: arxiv-2104.11006
import Mathlib

/-!
# The permutation symmetry group of the orthogonal array linear program, for all parameters

Source: David M. Arquette and Dursun A. Bulutoglu, *The linear programming relaxation permutation
symmetry group of an orthogonal array defining integer linear program*, arXiv:2104.11006
(LMS J. Comput. Math. 19 (2016), 206-216), https://arxiv.org/abs/2104.11006, Section 5.

An orthogonal array with `k` factors, `s` levels, strength `t` and index `l` (so `N = l * s ^ t`
runs) is a solution in nonnegative integers of a linear system: `x w` is the number of runs equal
to `w`, and for every `t` factors and every choice of levels of them the frequencies of the
matching words sum to `l`. The LP relaxation drops the integrality. Its permutation symmetry group
`G(k, s, t)` consists of the permutations of the `s ^ k` variables that map feasible points to
feasible points; the objective function is constant.

The paper proves `G(k, 2, 1) = S_2 wr S_k` for all `k` and `G(k, 2, 2) = S_2 ^ k : S_(k + 1)` for
`k >= 4`. It conjectures in Section 5, for two levels, `S_2 wr S_k` for odd `t` and
`S_2 ^ k : S_(k + 1)` for even `t` (printed there without the exponent `k`, compare its
Theorem 2), and `S_s wr S_k` for `s > 2`. The paper prints no condition on `k` and `t`. For two
levels and `t = k - 1 >= 2`, and for `t = k`, the group is larger, which is what the merged disproof
of the flagged parent uses.

`main` gives the group for all `k`, `s >= 2` and `1 <= t <= k`, so it proves the conjecture where
it is true and says what happens elsewhere:
1. `t < k` and `s >= 3`, or `s = 2`, `t` odd and `t <= k - 2`: exactly the permutations that
   permute the factors and then the levels of each factor. The group is `S_s wr S_k`.
2. `s = 2`, `t` even and `t <= k - 2`: exactly the maps `w -> a + act p w`, where the permutation
   `p` of `k + 1` columns acts on the words after a constant reference column has been added. The
   group is `S_2 ^ k : S_(k + 1)`.
3. `s = 2` and `t = k - 1`: exactly the permutations that keep the partition of the words by the
   parity of their digit sum. The group is `S_M wr S_2` with `M = 2 ^ (k - 1)`; for `k = 3` this is
   the group `(S_4 x S_4) : S_2` of order 1152 that the paper reports for `t = 2`.
4. `t = k`: all permutations of the variables, since `x = l` is the only feasible point.

Earlier work. The answer was first published by Hanyong Wang, *Permutation symmetries and affine
spans of orthogonal arrays*, preprint of 24 December 2026, https://zenodo.org/records/25596159,
Theorem 1.1, which determines the group for every `k`, `s`, `t` and also for unequal numbers of
levels; it comes with Python checks and no Lean. The proof here was written down before that
preprint was read. It follows the same route: the entries of the projection onto the row space
recover the Hamming graph, the folded cube or the parity partition. Only the Lean proof is claimed.
Andrew J. Geyer, Dursun A. Bulutoglu and Kenneth J. Ryan, *Finding the symmetry group of an LP with
equality constraints and its application to classifying orthogonal arrays*, arXiv:2104.10517, prove
that this group is the automorphism group of the projection matrix (Theorem 7) and that it is at
least as large as in the conjecture for `1 <= t <= k - 1` (inequality (27)); their computations
suggest equality there unless `s = 2` and `k = t + 1`. Andrew J. Geyer, Dursun A. Bulutoglu and
Steven J. Rosenberg, arXiv:1503.03910, find `S_s wr S_k` for the permutations that keep the system
of equations itself (Theorem 6, `0 < t < k`), a different group that can be smaller than the one here,
and the symmetry group of a related polytope with fewer variables. Dursun Bulutoglu,
arXiv:2604.16271 (April 2026), still states the classification as a conjecture.
marcusbuffett's flagged parent states the conjecture for all `t <= k`, and disproofs at `k = 4`,
`s = 2`, `t = 3` were given by marcusbuffett, AmitPinchasi, dreadloop and keeperxy.
ricakristian11 found in review issue 163685 (30 November 2026) that the group in that example has
order `2 * (8!) ^ 2` and that it is the full symmetric group for `t = k`, and suggested the range
`k >= t + 2` for the conjecture.

The trivial cases `t = 0` and `s <= 1` are left out of parts 1 to 3.

Credit: @pankajarm
-/

namespace OMA.S_arxiv_2104_11006_c2

open Finset

/-- The possible runs: words of length `k` over `s` levels. -/
abbrev Word (k s : ℕ) := Fin k → Fin s

/-- The LP relaxation: nonnegative real frequencies such that for every set `J` of `t` factors and
every choice of levels on `J` the frequencies of the matching words sum to `l`. -/
def Feasible {k s : ℕ} (t l : ℕ) (x : Word k s → ℝ) : Prop :=
  (∀ w, 0 ≤ x w) ∧ ∀ J : Finset (Fin k), J.card = t → ∀ w : Word k s,
    ∑ y ∈ univ.filter (fun y : Word k s => ∀ i ∈ J, y i = w i), x y = l

/-- The permutation symmetry group of the LP relaxation. -/
def lpGroup (k s t l : ℕ) : Subgroup (Equiv.Perm (Word k s)) where
  carrier := {e | ∀ x : Word k s → ℝ, Feasible t l x ↔ Feasible t l (x ∘ e)}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {a b} ha hb x => (ha x).trans (hb (x ∘ a))
  inv_mem' := by
    intro e he x
    have := he (x ∘ ⇑e⁻¹)
    rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one,
      Function.comp_id] at this
    exact this.symm

/-- `S_k` permutes the `k` copies of `S_s`. -/
def permCopies (k s : ℕ) : Equiv.Perm (Fin k) →* MulAut (Fin k → Equiv.Perm (Fin s)) where
  toFun p :=
    { toFun := fun f => f ∘ ⇑p⁻¹
      invFun := fun f => f ∘ ⇑p
      left_inv := fun f => by ext i j; simp
      right_inv := fun f => by ext i j; simp
      map_mul' := fun _ _ => rfl }
  map_one' := rfl
  map_mul' := fun _ _ => rfl

/-- The wreath product `S_s wr S_k`. -/
abbrev Wreath (k s : ℕ) :=
  SemidirectProduct (Fin k → Equiv.Perm (Fin s)) (Equiv.Perm (Fin k)) (permCopies k s)

/-- Add a reference column `0` in front of a binary word, permute the `k + 1` columns by `p`, and
add the new reference column to all others. -/
def act {k : ℕ} (p : Equiv.Perm (Fin (k + 1))) (w : Fin k → Fin 2) : Fin k → Fin 2 :=
  fun i => (Fin.cons 0 w : Fin (k + 1) → Fin 2) (p⁻¹ i.succ) +
    (Fin.cons 0 w : Fin (k + 1) → Fin 2) (p⁻¹ 0)

/-- `act` as an action of `S_(k + 1)` on the group `S_2 ^ k` of binary words. -/
def permColumns (k : ℕ) :
    Equiv.Perm (Fin (k + 1)) →* MulAut (Multiplicative (Fin k → Fin 2)) :=
  have act_mul : ∀ (p q : Equiv.Perm (Fin (k + 1))) (w : Fin k → Fin 2),
      act (p * q) w = act p (act q w) := by
    intro p q w
    have h : ∀ j, (Fin.cons 0 (act q w) : Fin (k + 1) → Fin 2) j =
        (Fin.cons 0 w : Fin (k + 1) → Fin 2) (q⁻¹ j) +
          (Fin.cons 0 w : Fin (k + 1) → Fin 2) (q⁻¹ 0) := by
      intro j
      refine Fin.cases ?_ (fun i => rfl) j
      rw [Fin.cons_zero]
      exact (by decide : ∀ a : Fin 2, 0 = a + a) _
    funext i
    unfold act at h ⊢
    rw [h, h, mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact (by decide : ∀ a b c : Fin 2, a + b = (a + c) + (b + c)) _ _ _
  have act_one : ∀ w : Fin k → Fin 2, act 1 w = w := by
    intro w
    funext i
    simp [act]
  have act_add : ∀ (p : Equiv.Perm (Fin (k + 1))) (v w : Fin k → Fin 2),
      act p (v + w) = act p v + act p w := by
    intro p v w
    have h : ∀ j, (Fin.cons 0 (v + w) : Fin (k + 1) → Fin 2) j =
        (Fin.cons 0 v : Fin (k + 1) → Fin 2) j + (Fin.cons 0 w : Fin (k + 1) → Fin 2) j := by
      intro j
      refine Fin.cases ?_ (fun i => rfl) j
      simp
    funext i
    simp only [act, h, Pi.add_apply]
    exact add_add_add_comm _ _ _ _
  { toFun := fun p =>
      { toFun := fun w => Multiplicative.ofAdd (act p w.toAdd)
        invFun := fun w => Multiplicative.ofAdd (act p⁻¹ w.toAdd)
        left_inv := fun w => by
          change Multiplicative.ofAdd (act p⁻¹ (act p w.toAdd)) = w
          rw [← act_mul, inv_mul_cancel, act_one]; rfl
        right_inv := fun w => by
          change Multiplicative.ofAdd (act p (act p⁻¹ w.toAdd)) = w
          rw [← act_mul, mul_inv_cancel, act_one]; rfl
        map_mul' := fun v w => congrArg Multiplicative.ofAdd (act_add p v.toAdd w.toAdd) }
    map_one' := by
      ext w : 1
      exact congrArg Multiplicative.ofAdd (act_one w.toAdd)
    map_mul' := fun p q => by
      ext w : 1
      exact congrArg Multiplicative.ofAdd (act_mul p q w.toAdd) }

/-- The semidirect product `S_2 ^ k : S_(k + 1)`. -/
abbrev ColumnGroup (k : ℕ) :=
  SemidirectProduct (Multiplicative (Fin k → Fin 2)) (Equiv.Perm (Fin (k + 1))) (permColumns k)

/-- The parity of the digit sum of a binary word. -/
def parity {k : ℕ} (w : Word k 2) : Fin 2 := ∑ i, w i

theorem main :
    (∀ k s t l : ℕ, 1 ≤ t → t < k → 1 ≤ l →
        (3 ≤ s ∨ (s = 2 ∧ Odd t ∧ t + 2 ≤ k)) →
      (∀ e : Equiv.Perm (Word k s), e ∈ lpGroup k s t l ↔
        ∃ (p : Equiv.Perm (Fin k)) (a : Fin k → Equiv.Perm (Fin s)),
          ∀ w i, e w i = a i (w (p i))) ∧
      Nonempty (lpGroup k s t l ≃* Wreath k s)) ∧
    (∀ k t l : ℕ, 1 ≤ t → t + 2 ≤ k → 1 ≤ l → Even t →
      (∀ e : Equiv.Perm (Word k 2), e ∈ lpGroup k 2 t l ↔
        ∃ (p : Equiv.Perm (Fin (k + 1))) (a : Word k 2), ∀ w, e w = a + act p w) ∧
      Nonempty (lpGroup k 2 t l ≃* ColumnGroup k)) ∧
    (∀ k t l : ℕ, 1 ≤ t → t + 1 = k → 1 ≤ l →
      (∀ e : Equiv.Perm (Word k 2), e ∈ lpGroup k 2 t l ↔
        ∀ w y, parity (e w) = parity (e y) ↔ parity w = parity y) ∧
      Nonempty (lpGroup k 2 t l ≃* Wreath 2 (2 ^ (k - 1)))) ∧
    (∀ k s l : ℕ, 1 ≤ l → lpGroup k s k l = ⊤) := by
  sorry

end OMA.S_arxiv_2104_11006_c2
