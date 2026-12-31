import OMAStatements.S_e_reach_sc
import Mathlib

-- Reduction e-reach-sc.R1
-- Credit: @iKzN with OpenAI Codex
-- Directed reachability, TCS500 TCS-6817. For background on one-way
-- resistors see arXiv:2009.14316. Here all rows are linear and the
-- nonnegative variables include one slack per ordered vertex pair.

namespace OMA.R_e_reach_sc_R1

open OMA.S_e_reach_sc Finset

/-- A unit flow supported on fewer than n distinct arcs, with all
nonzero flows equal to one. The identity ranges over all potentials. -/
def H1 : Prop :=
  ∀ (n : ℕ) (g : Fin n → Fin n → Bool) (s t : Fin n),
    Relation.ReflTransGen (fun i j => g i j = true) s t →
      ∃ E : Finset (Fin n × Fin n), E.card < n ∧
        (∀ e ∈ E, g e.1 e.2 = true) ∧
        ∀ x : Fin n → ℝ, (∑ e ∈ E, (x e.1 - x e.2)) = x s - x t

/-- Gap nonnegative least squares on the original bit input.
The matrix has full column rank and at most three nonzeros per row.
The residuals for the two terminals and the pairs are scaled by (n+1)^2.
Accept if some encoding has squared error at least (n+1)^3 everywhere.
Accept only if some encoding has squared error at least n+1 everywhere.
In particular, malformed inputs must be rejected. -/
def H2 : Prop :=
  ∃ (M : Machine) (a k c : ℕ), ∀ u : Bits, ∃ (b : Bool) (space : ℕ),
    run M u ((c + 1) * (u.length + 2) ^ (a + 1)) = some (b, space) ∧
    space ≤ (c + 1) * ((u.length + 1).log2 + 1) ^ (k + 1) ∧
    let high := fun (f : ℝ → ℝ) =>
      ∃ (n : ℕ) (g : Fin n → Fin n → Bool) (s t : Fin n),
        u = encodeGraph g s t ∧
        ∀ (x : Fin n → ℝ) (y : Fin n × Fin n → ℝ),
          (∀ i, 0 ≤ x i) → (∀ e, 0 ≤ y e) →
          f n ≤ (∑ i, x i ^ 2) + ((n : ℝ) + 1) ^ 4 *
            ((1 - x s) ^ 2 + x t ^ 2 +
              ∑ e : Fin n × Fin n,
                ((if g e.1 e.2 then x e.1 - x e.2 else 0) + y e) ^ 2)
    (high (fun m => (m + 1) ^ 3) → b = true) ∧
    (b = true → high (fun m => m + 1))

/-- Complete the square for each arc of the unit flow and the two
terminal rows. There are at most n+1 such rows in total. -/
theorem highBound {n : ℕ} (g : Fin n → Fin n → Bool) (s t : Fin n)
    (E : Finset (Fin n × Fin n)) (hc : E.card < n)
    (he : ∀ e ∈ E, g e.1 e.2 = true)
    (flow : ∀ x : Fin n → ℝ, (∑ e ∈ E, (x e.1 - x e.2)) = x s - x t)
    (x : Fin n → ℝ) (y : Fin n × Fin n → ℝ) (hy : ∀ e, 0 ≤ y e) :
    ((n : ℝ) + 1) ^ 3 ≤
      (∑ i, x i ^ 2) + ((n : ℝ) + 1) ^ 4 *
            ((1 - x s) ^ 2 + x t ^ 2 +
              ∑ e : Fin n × Fin n,
                ((if g e.1 e.2 then x e.1 - x e.2 else 0) + y e) ^ 2) := by
  let d : ℝ := n + 1
  let cost := fun e : Fin n × Fin n =>
    ((if g e.1 e.2 then x e.1 - x e.2 else 0) + y e) ^ 2
  have hd : 0 ≤ d := by unfold d; positivity
  have bound (z : ℝ) : 2 * d * z ≤ d ^ 2 * z ^ 2 + 1 := by
    nlinarith only [sq_nonneg (d * z - 1)]
  have edges : 2 * d * (∑ e ∈ E, (x e.1 - x e.2)) ≤
      d ^ 2 * (∑ e ∈ E, cost e) + E.card := by
    rw [mul_sum, mul_sum]
    calc
      _ ≤ ∑ e ∈ E, (d ^ 2 * cost e + 1) := by
        apply sum_le_sum
        intro e h
        dsimp only [cost]
        rw [if_pos (he e h)]
        exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hy e))
          (by positivity)) (bound _)
      _ = _ := by simp [sum_add_distrib]
  rw [flow] at edges
  have incl : ∑ e ∈ E, cost e ≤ ∑ e, cost e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ E) (fun _ _ _ => sq_nonneg _)
  have size : (E.card : ℝ) + 2 ≤ d := by
    unfold d
    exact_mod_cast (show E.card + 2 ≤ n + 1 by omega)
  have gap : d ≤ d ^ 2 * ((1 - x s) ^ 2 + x t ^ 2 + ∑ e, cost e) := by
    linarith only [bound (1 - x s), bound (x t), edges, size,
      mul_le_mul_of_nonneg_left incl (sq_nonneg d)]
  have nn : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  change d ^ 3 ≤ (∑ i, x i ^ 2) + d ^ 4 * ((1 - x s) ^ 2 + x t ^ 2 + ∑ e, cost e)
  linarith only [mul_le_mul_of_nonneg_left gap (sq_nonneg d), nn]

/-- A cut gives a Boolean point. The slacks cancel every pair residual,
including arcs entering the cut from the other side. -/
theorem lowBound {n : ℕ} (g : Fin n → Fin n → Bool) (s t : Fin n)
    (h : ¬ Relation.ReflTransGen (fun i j => g i j = true) s t) :
    ∃ (x : Fin n → ℝ) (y : Fin n × Fin n → ℝ),
      (∀ i, 0 ≤ x i) ∧ (∀ e, 0 ≤ y e) ∧
      (∑ i, x i ^ 2) + ((n : ℝ) + 1) ^ 4 *
            ((1 - x s) ^ 2 + x t ^ 2 +
              ∑ e : Fin n × Fin n,
                ((if g e.1 e.2 then x e.1 - x e.2 else 0) + y e) ^ 2) ≤ n := by
  classical
  let R := Relation.ReflTransGen (fun i j => g i j = true) s
  let x := fun i => if R i then (1 : ℝ) else 0
  let y := fun e : Fin n × Fin n => -(if g e.1 e.2 then x e.1 - x e.2 else 0)
  have xs : x s = 1 := if_pos Relation.ReflTransGen.refl
  have xt : x t = 0 := if_neg h
  refine ⟨x, y, ?_, ?_, ?_⟩
  · intro i
    unfold x
    split <;> norm_num
  · intro e
    unfold y
    split
    · rename_i he
      by_cases hr : R e.1
      · have hj : R e.2 := Relation.ReflTransGen.tail hr he
        simp [x, hr, hj]
      · simp only [x, if_neg hr]
        split <;> norm_num
    · simp
  · have total : (∑ i, x i ^ 2) ≤ ∑ _i : Fin n, (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      unfold x
      split <;> norm_num
    simpa [y, xs, xt] using total

theorem main : H1 → H2 → type_of% @OMA.S_e_reach_sc.main := by
  rintro h ⟨M, a, k, c, alg⟩
  refine ⟨M, a, k, c, ?_⟩
  intro u
  obtain ⟨b, space, runOk, small, accept, sound⟩ := alg u
  refine ⟨b, space, runOk, small, ?_⟩
  constructor
  · intro hb
    obtain ⟨n, g, s, t, code, lower⟩ := sound hb
    refine ⟨n, g, s, t, code, ?_⟩
    by_contra hn
    obtain ⟨x, y, hx, hy, upper⟩ := lowBound g s t hn
    have impossible := (lower x y hx hy).trans upper
    exact (not_le_of_gt (lt_add_one (n : ℝ))) impossible
  · rintro ⟨n, g, s, t, code, path⟩
    obtain ⟨E, hc, he, flow⟩ := h n g s t path
    exact accept ⟨n, g, s, t, code, fun x y _ hy => highBound g s t E hc he flow x y hy⟩

end OMA.R_e_reach_sc_R1
