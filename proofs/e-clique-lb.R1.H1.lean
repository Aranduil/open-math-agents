import OMAReductions.R_e_clique_lb_R1
import Mathlib

-- Proof of e-clique-lb.R1.H1
-- Credit: @iKzN with OpenAI Codex
-- Number the nodes of the height-w binary tree from zero.
-- Its nodes, not just its leaves, are all the available messages.
open OMA.S_e_clique_lb Matrix Finset

theorem OMA.solution : OMA.R_e_clique_lb_R1.H1 := by
  classical
  intro X _ w f size
  let code : Bits → ℕ := fun x => x.foldr (fun b n => 2*n + if b then 2 else 1) 0
  have inj : Function.Injective code := by
    intro x
    induction x with
    | nil =>
      intro y eq
      cases y with
      | nil => rfl
      | cons c cs =>
        change 0 = 2 * code cs + (if c then 2 else 1) at eq
        split at eq <;> omega
    | cons b bs ih =>
      intro y eq
      cases y with
      | nil =>
        change 2 * code bs + (if b then 2 else 1) = 0 at eq
        split at eq <;> omega
      | cons c cs =>
        change 2 * code bs + (if b then 2 else 1) = 2 * code cs + (if c then 2 else 1) at eq
        cases b <;> cases c <;> simp only [Bool.false_eq_true,if_false,if_true] at eq <;>
          first | omega | exact congrArg _ (ih (by omega))
  have small (x : Bits) : code x + 1 < 2^(x.length+1) := by
    induction x with
    | nil => decide
    | cons b bs ih =>
      rw [List.length_cons, pow_succ]
      change 2 * code bs + (if b then 2 else 1) + 1 < _
      split <;> omega
  let q := 2^(w+1) - 1
  let idx : X → Fin q := fun x => ⟨code (f x), by
    have le : 2^((f x).length+1) ≤ 2^(w+1) :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (size x))
    have := small (f x)
    unfold q
    omega⟩
  let A : Matrix X (Fin q) ℝ := Matrix.of fun x i => if idx x = i then 1 else 0
  let K : Matrix X X ℝ := Matrix.of fun x y => if f x = f y then 1 else 0
  have gram : K = A * Aᴴ := by
    ext x y
    have same : idx y = idx x ↔ f x = f y := by
      constructor
      · intro e
        exact inj (congrArg Fin.val e.symm)
      · intro e
        exact Fin.ext (congrArg code e.symm)
    simp [K,Matrix.mul_apply, A, same, eq_comm]
  change K.PosSemidef ∧ K.rank < 2^(w+1)
  rw [gram]
  refine ⟨Matrix.posSemidef_self_mul_conjTranspose A,?_⟩
  apply lt_of_le_of_lt ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width A))
  rw [Fintype.card_fin]
  exact Nat.sub_lt (by positivity) (by decide)
