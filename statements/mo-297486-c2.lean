-- corrects: mo-297486
import Mathlib

/-!
# Order, Sylow property, and rank-2 elementary abelian subgroups of `U_n(Z/pZ)` (corrected edition)

Source: https://mathoverflow.net/questions/297486
Credit: @yhay81

Correction of `mo-297486` (originally submitted by @Genbox): the original statement only computed
the cardinality of the upper-unitriangular matrices `U_n(Z/pZ)` for `n, p ∈ {2, 3}`, omitting the
general `n`, prime `p`, the Sylow `p`-subgroup property in `GL_n(Z/pZ)`, and the rank-2 elementary
abelian subgroup count from the score-2 answer.

This corrected edition formalizes:
1. For every `n : ℕ` and prime `p`, `unitriangular n p` is a subgroup of `GL (Fin n) (ZMod p)` of
   cardinality `p ^ (n * (n - 1) / 2)` and is a Sylow `p`-subgroup of `GL (Fin n) (ZMod p)`
   (its cardinality equals `p ^ padicValNat p (Nat.card (GL (Fin n) (ZMod p)))`).
2. For every prime `p` and `n < p`, the number of subgroups `H` of `unitriangular n p` isomorphic
   to `(ZMod p) × (ZMod p)` (elementary abelian of rank 2) equals
   `(|U| * k(U) - 1 - ((|U| - 1) / (p - 1)) * (p^2 - 1)) / ((p^2 - 1) * (p^2 - p))`,
   where `k(U) = Nat.card (ConjClasses (unitriangular n p))` is the number of conjugacy classes
   of `U` (from the score-2 MathOverflow answer).

Note: the MathOverflow answer shows this counts the rank-2 elementary abelian subgroups of `U`
(not conjugacy classes of them) and notes that determining `k(U)` itself is Higman's conjecture.
-/

namespace OMA.S_mo_297486_c2

/-- The subgroup of upper-unitriangular `n × n` matrices in `GL_n(ZMod p)`. -/
def unitriangular (n p : ℕ) [Fact p.Prime] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) (ZMod p)) where
  carrier := { g | (∀ i, (g.val : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1) ∧
                   ∀ i j, j < i → (g.val : Matrix (Fin n) (Fin n) (ZMod p)) i j = 0 }
  one_mem' := ⟨fun i => by simp, fun i j h => by simp [ne_of_gt h]⟩
  mul_mem' := by
    intro a b ha hb
    constructor
    · intro i
      change (a.val * b.val) i i = 1
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp [ha.1 i, hb.1 i]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · simp [ha.2 i k hlt]
        · simp [hb.2 k i hgt]
      · intro h; exact absurd (Finset.mem_univ i) h
    · intro i j hij
      change (a.val * b.val) i j = 0
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k < i
      · simp [ha.2 i k hki]
      · simp [hb.2 k j (lt_of_lt_of_le hij (not_lt.mp hki))]
  inv_mem' := by
    intro g hg
    set M : Matrix (Fin n) (Fin n) (ZMod p) := 1 - g.val
    have hstr : ∀ k : ℕ, ∀ i j : Fin n, j.val < i.val + k → (M ^ k) i j = 0 := by
      intro k
      induction k with
      | zero =>
        intro i j hij
        simp only [pow_zero, Matrix.one_apply, add_zero] at hij ⊢
        simp [show i ≠ j from fun h => by subst h; omega]
      | succ k ih =>
        intro i j hij
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ => ?_
        by_cases hm : m.val < i.val + k
        · rw [ih i m hm, zero_mul]
        · have hmj : j.val ≤ m.val := by omega
          have h0 : M m j = 0 := by
            by_cases he : m = j
            · subst he; simp [M, hg.1 m]
            · simp [M, Matrix.sub_apply, he, hg.2 m j (Fin.lt_def.mpr (by omega))]
          rw [h0, mul_zero]
    have hMn : M ^ n = 0 := by
      ext i j; exact hstr n i j (by omega)
    have hinv_eq : (g⁻¹.val : Matrix (Fin n) (Fin n) (ZMod p)) =
        ∑ k ∈ Finset.range n, M ^ k := by
      have hmul : g.val * ∑ k ∈ Finset.range n, M ^ k = 1 := by
        have hgeom : ∀ m : ℕ, (1 - M) * ∑ k ∈ Finset.range m, M ^ k = 1 - M ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
            abel
        have h1 : 1 - M = (g.val : Matrix (Fin n) (Fin n) (ZMod p)) := by simp [M]
        rw [← h1, hgeom n, hMn, sub_zero]
      calc (g⁻¹.val : Matrix (Fin n) (Fin n) (ZMod p))
          = g⁻¹.val * (g.val * ∑ k ∈ Finset.range n, M ^ k) := by rw [hmul, mul_one]
        _ = (g⁻¹.val * g.val) * ∑ k ∈ Finset.range n, M ^ k := by rw [mul_assoc]
        _ = ∑ k ∈ Finset.range n, M ^ k := by
            have : (g⁻¹.val * g.val : Matrix (Fin n) (Fin n) (ZMod p)) = 1 :=
              congrArg Units.val (inv_mul_cancel g)
            rw [this, one_mul]
    change (∀ i, (g⁻¹.val : Matrix (Fin n) (Fin n) (ZMod p)) i i = 1) ∧
      ∀ i j, j < i → (g⁻¹.val : Matrix (Fin n) (Fin n) (ZMod p)) i j = 0
    rw [hinv_eq]
    constructor
    · intro i
      rw [Matrix.sum_apply]
      by_cases hn0 : n = 0
      · exact Fin.elim0 (hn0 ▸ i)
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        exact hstr k i i (by omega)
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn0)) h
    · intro i j hij
      rw [Matrix.sum_apply]
      exact Finset.sum_eq_zero fun k _ => hstr k i j (by omega)

theorem main :
    ∀ (p n : ℕ) [Fact p.Prime],
      Nat.card (unitriangular n p) = p ^ (n * (n - 1) / 2) ∧
      (∃ P : Sylow p (Matrix.GeneralLinearGroup (Fin n) (ZMod p)),
        P.toSubgroup = unitriangular n p) ∧
      (n < p →
        let U := unitriangular n p
        (Nat.card { H : Subgroup U // Nonempty (H ≃* Multiplicative (ZMod p × ZMod p)) } : ℚ) =
          ((Nat.card U : ℚ) * (Nat.card (ConjClasses U) : ℚ) - 1 -
            ((Nat.card U : ℚ) - 1) / ((p : ℚ) - 1) * ((p : ℚ) ^ 2 - 1)) /
            (((p : ℚ) ^ 2 - 1) * ((p : ℚ) ^ 2 - (p : ℚ)))) := by sorry

end OMA.S_mo_297486_c2
