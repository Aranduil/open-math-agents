import OMAReductions.R_arxiv_2611_12152_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
-- A coefficientwise inequality for a product with nonpositive roots.
-- The correction term below satisfies a product rule with positive factors.

open Polynomial

noncomputable section
namespace PairedZeroProduct

def nn (P : ℝ[X]) : Prop := ∀ i, 0 ≤ P.coeff i

theorem nn_add {P Q : ℝ[X]} (h : nn P) (k : nn Q) : nn (P+Q) := by
  intro i
  rw [coeff_add]
  exact add_nonneg (h _) (k _)

theorem nn_mul {P Q : ℝ[X]} (h : nn P) (k : nn Q) : nn (P*Q) := by
  intro i
  rw [coeff_mul]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (h _) (k _)

theorem nn_const {a : ℝ} (h : 0 ≤ a) : nn (C a) := by
  intro i
  rw [coeff_C]
  split
  · exact h
  · exact le_rfl

theorem nn_X : nn (X : ℝ[X]) := by
  intro i
  rw [coeff_X]
  split <;> norm_num

def correction (v : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C (P.eval v) * (C v + X) * derivative P - C (v * (derivative P).eval v) * P

theorem product_rule (v : ℝ) (P Q : ℝ[X]) :
    correction v (P*Q) =
      C (Q.eval v) * Q * correction v P + C (P.eval v) * P * correction v Q := by
  simp only [correction,derivative_mul,eval_add,eval_mul,map_mul,map_add]
  ring

theorem linear_rule (v a : ℝ) :
    correction v (X + C a) = C (v^2) + C a * X := by
  simp only [correction,derivative_X,derivative_C,add_zero,
    eval_one,eval_add,eval_X,eval_C,map_add,map_mul,map_pow,map_one]
  ring

def good (v : ℝ) (P : ℝ[X]) := 0 < P.eval v ∧ nn P ∧ nn (correction v P)

theorem good_mul {v : ℝ} {P Q : ℝ[X]} (h : good v P) (k : good v Q) : good v (P*Q) := by
  refine ⟨by rw [eval_mul];exact mul_pos h.1 k.1,nn_mul h.2.1 k.2.1,?_⟩
  rw [product_rule]
  exact nn_add (nn_mul (nn_mul (nn_const k.1.le) k.2.1) h.2.2)
    (nn_mul (nn_mul (nn_const h.1.le) h.2.1) k.2.2)

theorem good_const {v c : ℝ} (hc : 0 < c) : good v (C c) := by
  refine ⟨by simpa only [eval_C] using hc,nn_const hc.le,?_⟩
  intro i
  simp [correction]

theorem good_linear {v a : ℝ} (hv : 0 < v) (ha : 0 ≤ a) : good v (X+C a) := by
  refine ⟨by rw [eval_add,eval_X,eval_C];exact add_pos_of_pos_of_nonneg hv ha,
    nn_add nn_X (nn_const ha),?_⟩
  rw [linear_rule]
  exact nn_add (nn_const (sq_nonneg v)) (nn_mul (nn_const ha) nn_X)

theorem many (v : ℝ) (hv : 0 < v) (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a) :
    good v (l.map fun a => X + C a).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    simpa only [map_one] using (good_const (v := v) (c := 1) one_pos)
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons]
    exact good_mul (good_linear hv (hl a (List.mem_cons_self ..)))
      (ih fun b h => hl b (List.mem_cons_of_mem a h))

end PairedZeroProduct

open PairedZeroProduct

theorem OMA.solution : OMA.R_arxiv_2611_12152_R1_H2_R1_H1_R1.H2 := by
  intro v c l hv hc hl
  exact good_mul (good_const hc) (many v hv l hl)
