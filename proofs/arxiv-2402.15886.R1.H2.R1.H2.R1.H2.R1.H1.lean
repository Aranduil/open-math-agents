import OMAReductions.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @BAIPIAOKER
-- The coefficient conventions and comparison through compareG are adapted from
-- the Gaussian section of the ancestor reduction, including its two-index descent.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b7f29382212a021f47117b94c762801b7b3ccdc2/reductions/arxiv-2402.15886.R1.H2.R1.H2.R1.lean
-- We use the public Pascal identities of @iKzN from the target reduction.

namespace OMA.P_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1

open OMA.S_arxiv_2402_15886 Polynomial
open OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1 (outside pas backwards)

variable (G : ℤ → ℤ → ℤ → ℤ)
  (hg : ∀ L r d, G L r d = if d < 0 then 0 else (gaussianAt L.toNat r).coeff d.toNat)

include hg

private lemma out (L r d : ℤ) (hL : 0 ≤ L) (hr : r < 0 ∨ L < r) : G L r d = 0 := by
  rw [hg, outside (L:=L.toNat) (r:=r) (by omega)]
  simp

private lemma shift (L r d e : ℤ) (hL : 0 ≤ L) (he : 0 ≤ e ∨ r < 0 ∨ L < r) :
    G L r (d-e) = if d < 0 then 0 else
      (X ^ e.toNat * gaussianAt L.toNat r).coeff d.toNat := by
  rw [hg]
  rcases he with he | he
  · rw [coeff_X_pow_mul']
    split_ifs <;> first | omega | (congr 1; omega)
  · rw [outside (L:=L.toNat) (r:=r) (by omega)]
    simp

private lemma left (L r d : ℤ) (h : 1 ≤ L) :
    G L r d = G (L-1) r d + G (L-1) (r-1) (d-(L-r)) := by
  rw [shift G hg _ _ _ _ (by omega) (by omega), hg, hg, show L.toNat = (L-1).toNat+1 by omega,
    pas, show ((L-1).toNat:ℤ)+1-r = L-r by omega, coeff_add]
  split <;> simp

private lemma right (L r d : ℤ) (h : 1 ≤ L) :
    G L r d = G (L-1) (r-1) d + G (L-1) r (d-r) := by
  rw [shift G hg _ _ _ _ (by omega) (by omega), hg, hg, show L.toNat = (L-1).toNat+1 by omega,
    backwards, coeff_add]
  split <;> simp

private lemma sym (L r d : ℤ) (h : 0 ≤ L) : G L r d = G L (L-r) d := by
  by_cases h0 : L = 0
  · by_cases hr : r = 0
    · simp [h0, hr]
    rw [out G hg L r d h (by omega), out G hg L (L-r) d h (by omega)]
  rw [left G hg L r d (by omega), right G hg L (L-r) d (by omega),
    sym (L-1) r d (by omega), sym (L-1) (r-1) (d-(L-r)) (by omega)]
  ring_nf
termination_by L.toNat
decreasing_by all_goals omega

private lemma pos (L r d : ℤ) (h : 0 ≤ L) : 0 ≤ G L r d := by
  by_cases h0 : L = 0
  · by_cases hr : r = 0
    · subst r; subst L
      have h1 : gaussianAt 0 0 = 1 := rfl
      simp only [hg, Int.toNat_zero, h1, coeff_one]
      split_ifs <;> omega
    rw [out G hg L r d h (by omega)]
  rw [left G hg L r d (by omega)]
  exact add_nonneg (pos _ _ _ (by omega)) (pos _ _ _ (by omega))
termination_by L.toNat
decreasing_by all_goals omega

-- A direct two-index comparison: the distances m-r stay fixed in both children.
private lemma compareG (L r m d e : ℤ) (hr : r ≤ m) (hm : m+r ≤ L)
    (hl : 0 ≤ L) (he : 0 ≤ e) (ht : e ≤ (m-r)*(L-m-r)) :
    G L r (d-e) ≤ G L m d := by
  by_cases ho : r < 0
  · rw [out G hg L r _ hl (Or.inl ho)]
    exact pos G hg _ _ _ hl
  by_cases heq : m+r = L
  · rw [show e = 0 by rw [show L-m-r = 0 by omega, mul_zero] at ht; omega,
      sub_zero, sym G hg L r d hl, show L-r = m by omega]
  have h : 1 ≤ L := by omega
  by_cases he' : e < m-r
  · rw [sym G hg L m d hl, left G hg L r _ h, left G hg L (L-m) _ h,
      show d-e-(L-r) = d-(L-(L-m))-(e+(L-m-r)) by ring]
    have hh : e ≤ (L-m-r)*(m-r-1) := by
      nlinarith [mul_nonneg (show 0 ≤ L-m-r-1 by omega) (show 0 ≤ m-r-1 by omega)]
    exact add_le_add (compareG _ r (L-m) _ e (by omega) (by omega) (by omega) he
      (by nlinarith only [hh]))
      (compareG _ (r-1) (L-m-1) _ (e+(L-m-r)) (by omega) (by omega) (by omega)
        (by omega) (by nlinarith only [ht]))
  · have he' : 0 ≤ e-(m-r) := by omega
    rw [right G hg L r _ h, right G hg L m _ h,
      show d-e-r = d-m-(e-(m-r)) by ring]
    exact add_le_add (compareG _ (r-1) (m-1) _ e (by omega) (by omega) (by omega)
      he (by nlinarith only [ht, hr]))
      (compareG _ r m _ (e-(m-r)) hr (by omega) (by omega) he' (by nlinarith only [ht]))
termination_by L.toNat
decreasing_by all_goals omega

private lemma emptyRow (L d : ℤ) :
    G L 0 d = if d = 0 then 1 else 0 := by
  have one : gaussianAt L.toNat 0 = 1 := by cases L.toNat <;> rfl
  rw [hg, one, coeff_one]
  split_ifs <;> omega

-- Before the width bound, reverse Pascal splits a first difference
-- into first differences for smaller rectangles. At height two every
-- even degree gives a gain. Height three also covers odd degrees ≥ 3.
private lemma rise (L r d : ℤ) (hr : 1 ≤ r) (hL : r ≤ L) (hd : d ≤ L-r) :
    G L r (d-1) ≤ G L r d ∧
    ((d = 0 ∨ (2 ≤ r ∧ 2 ≤ d ∧ (d % 2 = 0 ∨ 3 ≤ r))) →
      G L r (d-1) < G L r d) := by
  by_cases hn : d < 0
  · rw [hg, hg, if_pos (by omega), if_pos hn]
    omega
  by_cases hz : d = 0
  · have h := compareG G hg L 0 r d 0 (by omega) (by omega) (by omega) (by omega)
      (by simpa using mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ L-r by omega))
    rw [emptyRow G hg, if_pos (by omega)] at h
    have z : G L r (d-1) = 0 := by rw [hg, if_pos (by omega)]
    omega
  rw [right G hg L r (d-1) (by omega), right G hg L r d (by omega),
      show d-1-r = d-r-1 by ring]
  have b := rise (L-1) r (d-r) hr (by omega) (by omega)
  by_cases h : r = 1
  · rw [show r-1 = 0 by omega, emptyRow G hg, emptyRow G hg]
    split_ifs <;> omega
  have a := rise (L-1) (r-1) d (by omega) (by omega) (by omega)
  omega
termination_by L.toNat
decreasing_by all_goals omega

-- Use ordinary shifted dominance away from the chosen degree. At that
-- degree move the comparison down by one and retain the strict gain.
private lemma reserve (L r m d e z : ℤ) (hr : 0 ≤ r) (hm : m+r < L)
    (he : 0 < e) (hs : r+e < m) (hz : 0 < z) (hw : m+z < L) (hp : 2 < e+z) :
    G L r (d-e) + (if d = z then 1 else 0) ≤ G L m d := by
  have cap : e ≤ (m-r)*(L-m-r) := by
    nlinarith [mul_nonneg (show 0 ≤ m-r by omega) (show 0 ≤ L-m-r-1 by omega)]
  split
  next eq =>
    subst d
    by_cases ok : 3 ≤ m ∧ 2 ≤ z
    · have a := compareG G hg L r m (z-1) (e-1) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      rw [show z-1-(e-1) = z-e by ring] at a
      have b := (rise G hg L m z (by omega) (by omega) (by omega)).2 (by omega)
      omega
    have small : G L r (z-e) = 0 := by
      by_cases low : z < e
      · rw [hg, if_pos (by omega)]
      rw [show r = 0 by omega, emptyRow G hg, if_neg (by omega)]
    have a := compareG G hg L 0 m z z (by omega) (by omega) (by omega) (by omega)
      (by nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ L-m by omega)])
    rw [emptyRow G hg, if_pos (by omega)] at a
    omega
  next =>
    rw [add_zero]
    exact compareG G hg L r m d e (by omega) (by omega) (by omega) (by omega) cap

omit hg in
theorem finish : OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro L m r e z hL he hs hz hw hp d
  let C := fun L r d : ℤ => if d < 0 then 0 else (gaussianAt L.toNat r).coeff d.toNat
  have h := reserve C (fun _ _ _ => rfl) L r m d e z
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [shift C (fun _ _ _ => rfl) L r d e (by omega) (by omega)] at h
  rw [coeff_sub, coeff_sub, coeff_X_pow]
  simp [C] at h
  split_ifs at * <;> omega

end OMA.P_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_arxiv_2402_15886_R1_H2_R1_H2_R1_H2_R1.finish
