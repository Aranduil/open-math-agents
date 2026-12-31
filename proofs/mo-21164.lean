import OMAStatements.S_mo_21164
import Mathlib
open Finset

open OMA.S_mo_21164

private theorem strips {R : Type} [Fintype R] [DecidableEq R] (T : Matrix R R ℝ) (k : ℕ) (u v : R) : (∑ t : Fin k → R, path T u (List.ofFn t) v) = (T ^ (k+1)) u v := by
  classical
  induction k generalizing u with
  | zero => simp [path]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => R)).sum_comp, Fintype.sum_prod_type]
    rw [pow_succ', Matrix.mul_apply]
    apply sum_congr rfl
    intro r hr
    rw [← ih r, mul_sum]
    apply sum_congr rfl
    intro rs hrs
    change path T u (List.ofFn (Fin.cons r rs)) v = _
    simp [List.ofFn_succ, path]

theorem OMA.solution : type_of% @OMA.S_mo_21164.main := by
  classical
  intro m n hm hn A hA hdec W
  constructor
  swap
  · dsimp only
    exact ⟨strips _, fun k => sum_congr rfl (fun u _ => strips _ k u u)⟩
  let V := Site m n
  let L := Leg m n
  let c : L → V := fun l => corner l.1 l.2
  let F : (L → A) → ℝ := fun x => ∏ f : V, W (fun k => x (f,k))
  let D (x : L → A) (v : V) (a : A) : ℝ :=
    ∏ l ∈ univ.filter (fun l : L => c l = v), copyLeg a (x l)
  have hv (x : L → A) : (∏ v : V, ∑ a : A, D x v a) =
      ∑ s : V → A, ∏ v : V, D x v (s v) := by
    exact Fintype.prod_sum _
  have hd (x : L → A) (s : V → A) : (∏ v : V, D x v (s v)) =
      if x = s ∘ c then 1 else 0 := by
    by_cases h : x = s ∘ c
    · subst x
      rw [if_pos rfl]
      apply prod_eq_one
      intro v hv
      apply prod_eq_one
      intro l hl
      have he := (mem_filter.mp hl).2
      simp [copyLeg, he]
    · rw [if_neg h]
      obtain ⟨l, hl⟩ : ∃ l, x l ≠ s (c l) := by
        by_contra! hh
        exact h (funext hh)
      apply prod_eq_zero (mem_univ (c l))
      have hmem : l ∈ univ.filter (fun j : L => c j = c l) := by simp
      exact prod_eq_zero hmem (f := fun j => copyLeg (s (c l)) (x j))
        (if_neg (Ne.symm hl))
  change (∑ s : V → A, F (s ∘ c)) = ∑ x : L → A, F x * ∏ v : V, ∑ a : A, D x v a
  simp_rw [hv, mul_sum, hd]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [sum_eq_single (s ∘ c)]
  · simp
  · intro x hx hn
    simp [hn]
  · simp
