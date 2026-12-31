import OMAStatements.S_bb6_walk_four_thirds

-- Reduction bb6-walk-four-thirds.R1 of A 4/3-Collatz walk that must hit zero in the wrong residue
-- Credit: @thatoneguy006
-- Walk of @mxdys, formalized by @drdedge. Thanks to @isturiz for boundary
-- checks and @perturbedmuffin for the residue-frequency discussion.

namespace OMA.R_bb6_walk_four_thirds_R1

open OMA.S_bb6_walk_four_thirds

/-- More than a quarter of the first n windows have two upward moves. -/
def H1 : Prop :=
  let f := fun x : ℕ => 4*(x/3) + if x%3 = 0 then 4 else if x%3 = 1 then 5 else 8
  ∀ n : ℕ, 0 < n → n < 4 * ∑ i ∈ Finset.range n,
    let r := f^[i] 0 % 9
    if r = 0 ∨ r = 4 ∨ r = 6 ∨ r = 7 then 1 else 0

/-- At most a quarter of those windows have two downward moves. -/
def H2 : Prop :=
  let f := fun x : ℕ => 4*(x/3) + if x%3 = 0 then 4 else if x%3 = 1 then 5 else 8
  ∀ n : ℕ, 0 < n → 4 * ∑ i ∈ Finset.range n,
    (if f^[i] 0 % 9 = 2 then 1 else 0) ≤ n

-- If d marks downward moves, then UU - DD = 1 - d(x) - d(f(x)).
-- The current residue modulo nine sees both letters of the window.
lemma window (x : ℕ) :
    let f := fun a : ℕ => 4*(a/3) + if a%3 = 0 then 4 else if a%3 = 1 then 5 else 8
    let d := fun a : ℕ => if a%3 = 2 then 1 else 0
    d x + d (f x) + (if x%9 = 0 ∨ x%9 = 4 ∨ x%9 = 6 ∨ x%9 = 7 then 1 else 0) =
      1 + (if x%9 = 2 then 1 else 0) := by
  dsimp
  split_ifs <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_bb6_walk_four_thirds.main := by
  intro h₁ h₂
  let f := fun a : ℕ => 4*(a/3) + if a%3 = 0 then 4 else if a%3 = 1 then 5 else 8
  let x := fun i : ℕ => f^[i] 0
  let d := fun a : ℕ => if a%3 = 2 then 1 else 0
  let up := fun a : ℕ => if a%9 = 0 ∨ a%9 = 4 ∨ a%9 = 6 ∨ a%9 = 7 then 1 else 0
  let down := fun a : ℕ => if a%9 = 2 then 1 else 0
  let U := fun n : ℕ => ∑ i ∈ Finset.range n, up (x i)
  let D := fun n : ℕ => ∑ i ∈ Finset.range n, down (x i)
  change ∀ n : ℕ, 0 < n → n < 4 * U n at h₁
  change ∀ n : ℕ, 0 < n → 4 * D n ≤ n at h₂
  -- Each window starts at i<n and ends at i+1. The endpoint correction
  -- d(x n) accounts for the last letter, which has not been executed yet.
  have live (n : ℕ) : ∃ y : ℕ, run n = some (x n,y) ∧ U n + d (x n) ≤ y + D n := by
    induction n with
    | zero => exact ⟨0, rfl, by simp [U, D, x, d]⟩
    | succ n ih =>
      obtain ⟨y, he, hb⟩ := ih
      have hx : x (n+1) = f (x n) := Function.iterate_succ_apply' f n 0
      have hy : x n % 3 = 1 → y ≠ 0 := by
        intro hr
        have hn : 0 < n := by
          by_contra! hn
          have : n = 0 := by omega
          subst n
          simp [x] at hr
        have hu := h₁ n hn
        have hd := h₂ n hn
        omega
      let y' := if x n % 3 = 2 then y-1 else y+1
      refine ⟨y', ?_, ?_⟩
      · have hr : run (n+1) = (run n).bind step :=
          Function.iterate_succ_apply' (fun o : Option (ℕ × ℕ) => o.bind step) n (some (0,0))
        rw [hr, he, hx]
        change step (x n,y) = some (f (x n),y')
        by_cases h : x n % 3 = 0
        · have h' : x n % 3 ≠ 2 := by omega
          simp [step, f, y', h, h']
        by_cases h' : x n % 3 = 1
        · have h'' : x n % 3 ≠ 2 := by omega
          simp [step, f, y', h, h', h'', hy h']
        have h'' : x n % 3 = 2 := by omega
        simp [step, f, y', h, h', h'']
      · have hw : d (x n) + d (x (n+1)) + up (x n) = 1 + down (x n) := by
          rw [hx]
          exact window (x n)
        have hu : U (n+1) = U n + up (x n) := Finset.sum_range_succ _ _
        have hd : D (n+1) = D n + down (x n) := Finset.sum_range_succ _ _
        -- Truncating subtraction at zero only improves the lower bound.
        have hstep : y + 1 ≤ y' + 2 * d (x n) := by
          dsimp [y', d]
          split <;> omega
        omega
  intro n
  obtain ⟨y, he, _⟩ := live n
  rw [he]
  exact Option.some_ne_none _

end OMA.R_bb6_walk_four_thirds_R1
