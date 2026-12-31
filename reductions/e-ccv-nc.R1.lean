import OMAStatements.S_e_ccv_nc
import Mathlib

-- Reduction e-ccv-nc.R1
-- Credit: @iKzN with OpenAI Codex
-- Compare two linear objectives on the same fractional routing polytope.
-- Source for CCV: Cook, Filmus and Lê, arXiv:1208.2721, Definition 1.

namespace OMA.R_e_ccv_nc_R1

open OMA.S_e_ccv_nc Finset

/-- One step. Charge the mass on false wires to the score lost at that step
plus twice the previous mass on false wires. No integrality assumption on x or y. -/
def H1 : Prop :=
  ∀ (n : ℕ) (b : Fin n → Bool) (g : Fin n × Fin n) (x y : Fin n → ℝ),
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∀ i, 0 ≤ y i ∧ y i ≤ 1) →
    y g.1 + y g.2 = x g.1 + x g.2 →
    (∀ i, i ≠ g.1 → i ≠ g.2 → y i = x i) →
    (∑ i, if compareWires b g i then (0 : ℝ) else y i) + y g.2 ≤
      2 * (∑ i, if b i then (0 : ℝ) else x i) + (if compareWires b g g.2 then 1 else 0)

/-- Does a unit terminal bonus increase the optimal score by at least one?
Only times 0 through the gate count occur. Each pair can be redistributed
arbitrarily subject to conservation and box constraints, with no sorting rule. -/
def H2 : Prop :=
  InNC (fun w => ∃ a : Instance, a.encode = w ∧
    let feasible := fun (x : ℕ → Fin a.wires → ℝ) (s : ℕ → ℝ) =>
      (∀ i, x 0 i = if a.input i then 1 else 0) ∧ s 0 = 0 ∧
      (∀ t ≤ a.gates.length, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1) ∧
      ∀ (t : ℕ) (ht : t < a.gates.length),
        let g := a.gates[t]
        x (t+1) g.1 + x (t+1) g.2 = x t g.1 + x t g.2 ∧
        (∀ i, i ≠ g.1 → i ≠ g.2 → x (t+1) i = x t i) ∧
        s (t+1) = 2 * s t + x (t+1) g.2
    ∃ x s, feasible x s ∧ ∀ y r, feasible y r →
      r a.gates.length + 1 ≤ s a.gates.length + x a.gates.length a.target)

/-- A single feasible routing simultaneously maximizes the unmodified score
and the score with any one output bonus. Its terminal state is Boolean. -/
lemma joint_optimum (step : H1) (a : Instance) :
    let feasible := fun (x : ℕ → Fin a.wires → ℝ) (s : ℕ → ℝ) =>
      (∀ i, x 0 i = if a.input i then 1 else 0) ∧ s 0 = 0 ∧
      (∀ t ≤ a.gates.length, ∀ i, 0 ≤ x t i ∧ x t i ≤ 1) ∧
      ∀ (t : ℕ) (ht : t < a.gates.length),
        let g := a.gates[t]
        x (t+1) g.1 + x (t+1) g.2 = x t g.1 + x t g.2 ∧
        (∀ i, i ≠ g.1 → i ≠ g.2 → x (t+1) i = x t i) ∧
        s (t+1) = 2 * s t + x (t+1) g.2
    let m := a.gates.length
    ∃ z score, feasible z score ∧
      (∀ i, z m i = if a.gates.foldl compareWires a.input i then (1 : ℝ) else 0) ∧
      ∀ x s, feasible x s → s m ≤ score m ∧
        ∀ i, s m + x m i ≤ score m + z m i := by
  intro feasible m
  -- The actual execution and the score of its prefixes.
  let b := fun t : ℕ => (a.gates.take t).foldl compareWires a.input
  let z := fun (t : ℕ) (i : Fin a.wires) => if b t i then (1 : ℝ) else 0
  let gate := fun t : ℕ => a.gates[t]?.getD (a.target, a.target)
  let score : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) 0
    (fun t r => 2 * r + z (t+1) (gate t).2)
  have update (t : ℕ) (ht : t < m) : b (t+1) = compareWires (b t) a.gates[t] := by
    simp only [b, List.take_succ_eq_append_getElem ht, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  have valid : feasible z score := by
    refine ⟨by intro i; cases hi : a.input i <;> simp [b, z, hi], rfl, ?_, ?_⟩
    · intro t _ i
      unfold z
      split <;> norm_num
    intro t ht
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · simp only [z, update t ht]
      generalize a.gates[t] = g
      rcases g with ⟨i, j⟩
      by_cases h : i = j
      · subst j
        simp [compareWires]
      · cases hi : b t i <;> cases hj : b t j <;> norm_num [compareWires, h, hi, hj]
    · intro i hi hj
      simp [z, update t ht, compareWires, hi, hj]
    · change 2 * score t + z (t+1) (gate t).2 = _
      rw [show gate t = a.gates[t] by simp [gate, List.getElem?_eq_getElem ht]]
  -- Any competing trajectory must pay for its entire excess on false wires.
  have gap (x s) (h : feasible x s) (t : ℕ) (ht : t ≤ m) :
      (∑ i, if b t i then (0 : ℝ) else x t i) + s t ≤ score t := by
    induction t with
    | zero =>
      have hz : score 0 = 0 := rfl
      have clear (i) : (if b 0 i then (0 : ℝ) else x 0 i) = 0 := by
        cases hi : a.input i <;> simp [b, h.1, hi]
      simp only [clear, sum_const_zero, h.2.1, hz, zero_add, le_rfl]
    | succ t ih =>
      have lt : t < m := ht
      obtain ⟨mass, idle, cost⟩ := h.2.2.2 t lt
      have inc := step _ (b t) a.gates[t] (x t) (x (t+1))
        (h.2.2.1 _ lt.le) (h.2.2.1 _ ht) mass idle
      rw [← update t lt] at inc
      have inc' := (valid.2.2.2 t lt).2.2
      simp only [z] at inc'
      linarith only [inc, ih lt.le, cost, inc']
  refine ⟨z, score, valid, ?_, ?_⟩
  · intro i
    simp only [z, b, m, List.take_length]
  intro x s h
  have pointwise (i : Fin a.wires) (_ : i ∈ univ) :
      0 ≤ (if b m i then (0 : ℝ) else x m i) := by
    split
    · exact le_rfl
    · exact (h.2.2.1 m le_rfl i).1
  have base : s m ≤ score m := by
    linarith only [gap x s h m le_rfl, sum_nonneg pointwise]
  refine ⟨base, fun i => ?_⟩
  by_cases hi : b m i = true
  · rw [show z m i = 1 by simp [z, hi]]
    exact add_le_add base (h.2.2.1 m le_rfl i).2
  · have point := single_le_sum pointwise (mem_univ i)
    rw [if_neg hi] at point
    rw [show z m i = 0 by simp [z, hi]]
    linarith only [gap x s h m le_rfl, point]

theorem main : H1 → H2 → type_of% @OMA.S_e_ccv_nc.main := by
  intro step parallel
  unfold H2 at parallel
  convert parallel using 1
  funext w
  apply propext
  unfold CCV
  refine exists_congr fun a => and_congr_right fun _ => ?_
  obtain ⟨z, score, valid, final, best⟩ := joint_optimum step a
  have out : z a.gates.length a.target = (if a.value then (1 : ℝ) else 0) := final a.target
  constructor
  · intro yes
    refine ⟨z, score, valid, fun y r hy => ?_⟩
    rw [out, if_pos yes]
    exact add_le_add (best y r hy).1 le_rfl
  · rintro ⟨x, s, h, win⟩
    by_contra hn
    have hu := (best x s h).2 a.target
    rw [out, if_neg hn] at hu
    linarith only [hu, win z score valid]

end OMA.R_e_ccv_nc_R1
